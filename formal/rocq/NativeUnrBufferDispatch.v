(* Dispatch must not forge a constructor or destructor call. For methods
   the role is checked on the actual overload, for a table entry on its
   actual number, and for a span variant on every possible entry code. *)
From Stdlib Require Import String List ZArith Bool Arith Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxOrder NativeKernelProgram NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferCalls
  NativeUnrBufferPrograms NativeUnrBufferTableScope NativeUnrBufferBindings NativeUnrCalls NativeUnrScope
  NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferInput
  NativeUnrBufferOperands NativeUnrBufferReserve.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Section Inspection.
Context {review : traversal} {watch : monitor}.

(* A scope with no marked name also has no conversion digit. This
   treats the source and the prepared parameter units together. *)
Lemma none_listed : forall A (eqb : A -> A -> bool) sc v (xs : list (scope * A)),
  existsb (fun row => scope_eqb sc (fst row)) xs = false -> listed eqb sc v xs = false.
Proof.
  intros A eqb sc v xs. induction xs as [|[s x] xs Tail]; [reflexivity|].
  cbn [existsb fst listed]. intro NoneHere. apply orb_false_iff in NoneHere as [Now Later].
  rewrite Now. destruct (eqb v x); exact (Tail Later).
Qed.

Lemma no_dispatch : forall sc, plain_scope sc = true ->
  (forall env a, Text.object_class marks sc env a = None) /\
  (forall e, table_here marks sc e = false) /\ (forall e, iterator_here marks sc e = false) /\
  (forall x, given_here marks sc x = false).
Proof.
  intros sc Plain. unfold plain_scope in Plain. apply negb_true_iff in Plain.
  apply orb_false_iff in Plain as [Plain Given]. apply orb_false_iff in Plain as [Plain Iter].
  apply orb_false_iff in Plain as [Objects Tabs].
  split.
  - intros env a. destruct a; try reflexivity. cbn [Text.object_class].
    destruct (assoc _ _) as [[| | | |]|]; try reflexivity.
    all: unfold declared_class; revert Objects; generalize (mk_objects marks); intros objects;
      induction objects as [|[[s0 x] c] rest Tail]; [reflexivity|];
      cbn [existsb fst declared_in]; intro Absent; apply orb_false_iff in Absent as [Gone Later];
      rewrite Gone, andb_false_r; exact (Tail Later).
  - split; [intro e; unfold table_here; destruct (path_of e); [apply none_listed; exact Tabs|reflexivity]|].
    split; [intro e; destruct e; try reflexivity; match goal with |- iterator_here _ _ (EId _ ?ts) = _ => destruct ts end; [apply none_listed; exact Iter|reflexivity]|].
    intro. apply none_listed. exact Given.
Qed.

Lemma plain_code : forall sc env i es, valid_scope sc -> valid_code (Text.handed marks sc env i es).
Proof.
  intros sc env i es Scope Client. pose proof (proj1 (no_dispatch sc (Scope Client)) env) as Names.
  unfold Text.handed. generalize (spans_of marks i). generalize (filter (fun a => negb (Text.drops_self env a)) es).
  intros xs. induction xs as [|a xs IH]; intros [|b bs]; try reflexivity.
  cbn [encode]. rewrite Names. destruct b; cbn [encode]; rewrite IH, N.mul_0_r; reflexivity.
Qed.

Lemma plain_units : forall sc env i es, valid_scope sc ->
  valid_units (Text.conversion_code marks sc env i es).
Proof.
  intros * Scope. unfold Text.conversion_code. destruct (existsb _ _); [apply plain_code; exact Scope|exact I].
Qed.

Lemma method_name : forall sc env a c, valid_scope sc ->
  Text.object_class marks sc env a = Some c -> client_only = false.
Proof.
  intros * Scope Selected. destruct client_only eqn:Client; [|reflexivity].
  rewrite (proj1 (no_dispatch _ (Scope Client))) in Selected. discriminate.
Qed.

Definition table_put u :=
  match u with Calls m => put_method m | _ => false end.

Lemma table_choice : forall u forms i, client_only = false ->
  table_entry marks u forms = Some i ->
  call_number i = true \/ (tracking_updates = true /\ put_number i = true /\ table_put u = true).
Proof.
  intros u forms i Client Look. pose proof (table_entry_found _ _ _ _ Look) as At.
  assert (Test : forallb (fun x => call_number (fst x) ||
    (tracking_updates && put_number (fst x))) (tb_members (mk_tables marks)) = true).
  { unfold call_number, included. rewrite Client. destruct review; try discriminate Client; vm_compute; reflexivity. }
  assert (Check : call_number i || (tracking_updates && put_number i) = true).
  { unfold table_at in At. revert Test At. generalize (tb_members (mk_tables marks)) as ms.
    intros ms Test At. destruct (table_lookup i ms) as [m|] eqn:Found; [|discriminate At].
    exact (proj1 (forallb_forall _ _) Test (i,m) (lookup_in _ _ _ _ Found)). }
  apply orb_prop in Check as [Good|Put];[now left|right].
  apply andb_prop in Put as [Mode Id]. split;[exact Mode|]. split;[exact Id|].
  apply orb_prop in Id as [Eq|Eq];apply Pos.eqb_eq in Eq;subst i;
    injection At as <-;reflexivity.
Qed.

Lemma table_number : forall u forms i, client_only = false -> table_entry marks u forms = Some i ->
  (tracking_updates = true -> table_put u = false) -> call_number i = true.
Proof.
  intros * Client At Apart. destruct (table_choice _ _ _ Client At) as [Good|[Mode [_ Put]]];[exact Good|].
  rewrite (Apart Mode) in Put. discriminate.
Qed.

Lemma chosen_number : forall c r forms i,
  r <> Constructs -> r <> Destroys -> chosen marks c r forms = Some i -> ordinary i = true.
Proof.
  intros c r forms i NoC NoD Found.
  destruct (chosen_found _ _ _ _ _ Found) as (mk & Mark & _ & Role).
  unfold ordinary, mark_begins. rewrite Mark, Role.
  assert (D : Pos.eqb i 88 = false).
  { apply Pos.eqb_neq. intro H. subst i.
    apply marked_in in Mark. unfold mark_table in Mark. cbn [In] in Mark.
    repeat (destruct Mark as [Mark|Mark]; [try discriminate Mark|]); try contradiction.
    injection Mark as <-. exfalso. apply NoD. symmetry. exact Role. }
  rewrite D. destruct r; try contradiction; reflexivity.
Qed.

Lemma marked_included : forall j mk, client_only = false -> mark_at marks j = Some mk -> included j = true.
Proof.
  intros j mk Client H. unfold included. rewrite Client. apply marked_in in H. unfold mark_table in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as <- <-; reflexivity|]). contradiction.
Qed.

Lemma entry_variant_number : forall i code,
  entry_number (variant (mk_limit marks) i code) = entry_number i.
Proof.
  intros i [|c]; [reflexivity|]. unfold entry_number, entry_of.
  change (Npos (variant (mk_limit marks) i (Npos c))) with (Npos i + Npos (mk_limit marks) * Npos c)%N.
  rewrite N.mul_comm, N.Div0.mod_add. destruct (Npos i mod Npos (mk_limit marks))%N; reflexivity.
Qed.

Lemma variant_number : forall i code, valid_code code -> call_number i = true ->
  call_number (variant (mk_limit marks) i code) = true.
Proof.
  intros i [|c] Valid H; [exact H|].
  assert (Out : client_only = false).
  { unfold valid_code in Valid. destruct client_only; [specialize (Valid eq_refl); discriminate|reflexivity]. }
  assert (N : mark_at marks (variant (mk_limit marks) i (Npos c)) = None)
    by (exact (variant_unmarked marked_classes kernel_functions i c)).
  unfold call_number in H |- *. apply andb_prop in H as [_ Included].
  unfold ordinary, mark_begins, pushing. rewrite N.
  assert (D : variant (mk_limit marks) i (Npos c) <> 88%positive).
  { intro Eq. rewrite Eq in N.
    assert (SomeMark : mark_at marks 88 <> None) by (vm_compute; discriminate).
    exact (SomeMark N). }
  assert (R : variant (mk_limit marks) i (Npos c) <> 95%positive).
  { intro Eq. rewrite Eq in N.
    assert (SomeMark : mark_at marks 95 <> None) by (vm_compute; discriminate).
    exact (SomeMark N). }
  rewrite (proj2 (Pos.eqb_neq _ _) D), (proj2 (Pos.eqb_neq _ _) R). unfold included in Included |- *. rewrite Out in Included |- *. rewrite entry_variant_number. exact Included.
Qed.

Lemma table_call_scope : forall here u r args library, (client_only = true -> here = false) ->
  (tracking_updates = true -> table_put u = false) -> respects library ->
  respects (Text.table_call marks here u r args library).
Proof.
  intros [|] u r args library Scope Apart H; [|exact H]. unfold Text.table_call.
  assert (Out : client_only = false) by (destruct client_only; [specialize (Scope eq_refl); discriminate|reflexivity]).
  destruct (table_entry _ _ _) eqn:E; [apply ordinary_call; exact (table_number _ _ _ Out E Apart)|exact H].
Qed.

Lemma any_method_scope : forall la m r args, respects (L.call_method la m r args).
Proof.
  intros la m r args. destruct m;
    try solve [apply method_scope; cbn [In]; tauto];
    try solve [apply traversal_scope; cbn [In]; tauto].
  all: try solve [destruct args as [|a [|b [|c cs]]]; cbn [L.call_method];
    scope_steps ltac:(fun _ => unfold L.observe; leaf_scopes)].
  destruct args; [|apply fault_scope]. cbn [L.call_method].
  apply located_scope. intros p K k Ret old. apply receiver_peek. intro. destruct old; try exact I.
  left. split; [|apply Ret]. eapply Replacing; [|apply checked_store; [discriminate|apply ResetShared]|split;[intros before after Eq; discriminate Eq|intros Bad;discriminate]]. now split.
Qed.

Lemma library_scope : forall la m r args,
  respects (Text.library_method la (functors kernel_tables) m r args).
Proof.
  intros. unfold Text.library_method. destruct (NativeCxxParser.member_of _ _); [apply map_scope|].
  destruct (assoc _ _); [apply any_method_scope|apply fault_scope].
Qed.

Lemma selected_use : forall la c m r args, client_only = false ->
  (tracing = true -> m <> "reserve") ->
  (inspect_code = true -> m = "push_back" -> push_args (r :: args)) ->
  respects (Text.marked_method la kernel_tables marks c m r args).
Proof.
  intros la c m r args Client No H. unfold Text.marked_method. destruct (chosen _ _ _ _) eqn:E; [|apply library_scope].
  apply guarded_use; [refine (chosen_number _ _ _ _ _ _ E); discriminate| | |].
  { destruct (chosen_found _ _ _ _ _ E) as (mk & Mark & _). exact (marked_included _ _ Client Mark). }
  all: destruct (chosen_found _ _ _ _ _ E) as (mk & Mark & _ & Role).
  2: { unfold pushing. rewrite Mark, Role. intros On P. apply H; [exact On|apply String.eqb_eq; exact P]. }
  intros T Eq. subst. rewrite reserve_marked in Mark. injection Mark as <-. apply (No T). cbn [reserve_mark mark_role] in Role. now injection Role.
Qed.

Lemma selected_index_scope : forall la c r i, client_only = false -> respects (Text.marked_index la kernel_tables marks c r i).
Proof.
  intros la c r i Client. unfold Text.marked_index. destruct (chosen _ _ _ _) eqn:E; [|apply index_scope].
  apply guarded_use; [refine (chosen_number _ _ _ _ _ _ E); discriminate| | |].
  { destruct (chosen_found _ _ _ _ _ E) as (mk & Mark & _). exact (marked_included _ _ Client Mark). }
  all: destruct (chosen_found _ _ _ _ _ E) as (mk & Mark & _ & Role).
  2: { unfold pushing. rewrite Mark, Role. intros _. discriminate. }
  intros _ Eq. subst. rewrite reserve_marked in Mark. injection Mark as <-. discriminate.
Qed.

Lemma explicit_scope : forall c i r args, call_number i = true -> respects (Text.call_member c i r args).
Proof.
  intros c i r args Ord. unfold Text.call_member. scope_steps ltac:(fun _ => apply ordinary_call; exact Ord).
Qed.

Lemma field_scope : forall ref f r, respects (Text.field_access ref f r).
Proof. intros. unfold Text.field_access. leaf_scopes. Qed.

Lemma variable_scope : forall sc env x, respects (Text.variable_named kernel_names kernel_global kernel_tables sc env x).
Proof. intros. unfold Text.variable_named. scope_steps ltac:(fun _ => apply field_scope). Qed.

Definition exchange_operand r :=
  match r with RLoc p => swap_target p | _ => True end.

Lemma swap_scope : forall a b, exchange_operand a -> exchange_operand b -> respects (L.swap a b).
Proof.
  intros [|p|] [|q|] Left Right; try apply fault_scope. intros K k Ret x.
  apply ordinary_operand, ordinary_read. intro y. apply ordinary_operand, ordinary_read.
  right. exists q,x,(k (RVal VUnit)). split; [now split|]. split; [reflexivity|].
  split; [exact Left|]. split; [reflexivity|]. left. split; [apply Second; [now split|exact Right]|apply Ret].
Qed.

Lemma overflow_scope : forall op a b out, respects (L.overflowing op a b out).
Proof.
  intros op a b out. destruct a; try apply fault_scope. destruct b; try apply fault_scope.
  destruct out; try apply fault_scope.
  match goal with o : option place |- _ => destruct o as [p|]; [|apply fault_scope] end.
  intros K kont Ret old. apply receiver_peek. intro. destruct old; try exact I.
  all: left; split; [|apply Ret]; eapply Replacing; [split; reflexivity|apply checked_store; [discriminate|first [apply Computed|apply Initialized]]|split;[intros before after Eq; discriminate Eq|intros Bad;discriminate]].
Qed.

Lemma free_scope : forall la f ts args,
  (f = "std::swap" -> Forall exchange_operand args) ->
  respects (Text.library_function la f ts args).
Proof.
  intros la f ts args Args. unfold Text.library_function.
  destruct args as [|a [|b [|c rest]]].
  3: { destruct (String.eqb f "std::swap") eqn:Op.
       - specialize (Args (proj1 (String.eqb_eq _ _) Op)).
         scope_steps ltac:(fun _ => first
           [apply swap_scope; [exact (Forall_inv Args)|exact (Forall_inv (Forall_inv_tail Args))]
           |unfold L.extremum; leaf_scopes]).
       - scope_steps ltac:(fun _ => unfold L.extremum; leaf_scopes). }
  all: scope_steps ltac:(fun _ =>
    first [apply overflow_scope|
      unfold L.holds, L.get_if, L.get_alternative, L.to_string, L.make_unique, L.bit_width,
        L.ordering, L.extremum, L.make_shared, L.limit_max; leaf_scopes]).
Qed.

Lemma values_scope : forall args, respects
  ((fix go (rs : list rv) : L.prog (list value) := match rs with
    | [] => L.done []
    | r :: rs => L.sequel (L.obtain r) (fun v =>
        L.sequel (go rs) (fun vs => L.done (v :: vs))) end) args).
Proof. induction args; cbn beta iota; leaf_scopes. Qed.

Lemma constructed_scope : forall la t b args, respects (Text.constructed la kernel_tables t b args).
Proof.
  intros la t b args. unfold Text.constructed. destruct (aggregate _ _ _); [|apply fault_scope].
  destruct args as [|a [|v vs]].
  - apply given_scope.
  - destruct b, t; cbn [Text.construct]; leaf_scopes.
  - unfold Text.construct. apply bind_scope; [apply (values_scope (a :: v :: vs))|intro; apply initialize_scope].
Qed.

Lemma arm_scope : forall rule how m, respects m -> respects (Text.take_arm rule how m).
Proof. intros rule how m M. destruct rule, how; unfold Text.take_arm; leaf_scopes. Qed.

Lemma type_args_scope : forall A sc env ts (k : list (option rty) -> L.prog A),
  (forall us, respects (k us)) -> respects (Text.type_arguments kernel_names sc env ts k).
Proof.
  intros A sc env ts. induction ts as [|t ts IH]; intros k Ret; [apply Ret|].
  cbn [Text.type_arguments]. destruct (match t with TyName n [] => assoc n env | _ => None end)
    as [[| | | |]|]; try (apply IH; intro; apply Ret).
  apply bind_scope; [apply peek_scope|]. intro. apply IH. intro. apply Ret.
Qed.

Definition instance_ok (e : expr) :=
  match e with ELambda _ _ _ body => checked_text body = true | _ => True end.

Lemma visit_scope : forall sc env es r, valid_scope sc -> linked env -> Forall instance_ok es ->
  respects (Text.visit_instances (map (Text.instance kernel_names sc env) es) r).
Proof.
  intros sc env es r Scope Env Test. unfold Text.visit_instances. apply located_scope. intro.
  apply bind_scope; [apply load_scope|]. intro v. destruct v; try apply fault_scope.
  rewrite nth_error_map. destruct (nth_error _ _) as [e|] eqn:At; [|apply fault_scope].
  apply bind_scope; [intros ? ? R g; apply R|]. intro.
  pose proof (proj1 (Forall_forall _ _) Test e (nth_error_In _ _ At)) as Good.
  destruct e; cbn [Text.instance]; try apply fault_scope.
  destruct (Text.lambda_result _ _ _); [|apply fault_scope].
  intros ? ? Ret. apply applying_checked; [intro; constructor; assumption|exact Ret].
Qed.

Lemma merged_scope : forall n less p q i j xs ys,
  (forall a b, respects (less a b)) -> respects (L.merged n less p q i j xs ys).
Proof.
  induction n as [|n IH]; intros less p q i j xs ys C; [apply fault_scope|].
  cbn [L.merged]. destruct xs, ys; try apply done_scope.
  scope_steps ltac:(fun _ => first [apply C|apply IH; exact C]).
Qed.

Lemma push_all_scope : forall p xs, respects (L.push_all p xs).
Proof. intros p xs. induction xs; cbn [L.push_all]; leaf_scopes. Qed.

Lemma merge_scope : forall less a b out, (forall p q, respects (less p q)) ->
  respects (L.merge less a b out).
Proof.
  intros less a b out C. unfold L.merge.
  scope_steps ltac:(fun _ => lazymatch goal with
    | |- respects (L.inspect_range _ _ _) => intros ? ? H; exact (fun _ => H tt)
    | |- respects (L.merged _ _ _ _ _ _ _ _) => apply merged_scope; exact C
    | |- respects (L.push_all _ _) => apply push_all_scope
    end).
Qed.

End Inspection.

Lemma selected_checked : forall {review : traversal} la c m r args, client_only = false ->
  (inspect_code = true -> m = "push_back" -> push_args (r :: args)) ->
  respects (Text.marked_method la kernel_tables marks c m r args).
Proof.
  intros rev la c m r args Client. apply selected_use; [exact Client|]. unfold tracing.
  cbn [records record_sizes unobserved]. rewrite andb_false_r. discriminate.
Qed.

Lemma selected_scope : forall la c m r args,
  respects (Text.marked_method la kernel_tables marks c m r args).
Proof. intros. apply selected_checked; [reflexivity|discriminate]. Qed.
