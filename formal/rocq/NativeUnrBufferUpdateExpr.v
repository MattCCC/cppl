(* The assignment takes its right operand first. A whole pointer cannot
   be redirected by an integer result, a null literal, or a store into
   a proper field. Only a binding selected by its lexical name remains. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxInduction NativeCxxParser
  NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeCxxTyping NativeCxxOperands
  NativeCxxOrder NativeKernelProgram NativeKernelSourceDispatch NativeKernelLinearState NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferReview NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferTableScope
  NativeUnrBufferBindings NativeUnrBufferOperands NativeUnrBufferDispatch NativeUnrBufferExpressions
  NativeUnrBufferControl NativeUnrBufferStatements NativeUnrBufferDirect NativeUnrBufferDestinations.
From CppL Require NativeUnrArgumentPositions NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).

Section Assignments.
Variables (writable : updates) (test : stmt -> bool) (base : nat + (place -> value -> Prop)).
Local Instance focus : traversal := TraceUpdates writable test.
Local Instance record : monitor := update_watch base.

Definition key_place p := p = at_cell (root p) /\ key_at writable (root p).

Definition local_names xs env :=
  linked env /\ forall x, In x xs -> forall p, binding_at env x p ->
    assignment_site p /\ (x = "key" -> key_place p).

Lemma field_site : forall q f, plain_update_field f = true ->
  assignment_site (NativeCxxValue.member q f).
Proof.
  intros * Plain. split.
  - intro Whole. exact (False_rect _ (O.inner_place _ _ _ _ Whole)).
  - intro. right. exists (NativeCxxValue.path q),f. exact (conj eq_refl Plain).
Qed.

Definition target_field (write : bool) f :=
  if write then plain_update_field f else negb (Pos.eqb f F_values_).

Definition target_site (write : bool) p :=
  if write then assignment_site p else NativeCxxValue.path p <> [PField F_values_].

Lemma target_assignment : forall write p, assignment_site p -> target_site write p.
Proof.
  intros [] p Site;[exact Site|]. intro Eq. destruct (proj2 Site eq_refl) as [Whole|(pre & f & Field & Plain)].
  - congruence.
  - rewrite Eq in Field. destruct pre as [|st pre].
    + injection Field as <-. discriminate Plain.
    + injection Field as _ Bad. destruct pre;discriminate Bad.
Qed.

Lemma target_member : forall write q f, target_field write f = true ->
  target_site write (NativeCxxValue.member q f).
Proof.
  intros [] q f Test;[exact (field_site _ _ Test)|].
  intro Eq. unfold NativeCxxValue.member in Eq.
  cbn [NativeCxxValue.path] in Eq. destruct (NativeCxxValue.path q) as [|st pre].
  - injection Eq as ->. discriminate Test.
  - injection Eq as _ Bad. destruct pre;discriminate Bad.
Qed.

Definition plain_name write (x : string) :=
  match intern kernel_names x with Some f => target_field write f | _ => true end.

Definition member_target sc e :=
  match e with
  | EArrow (EId x [] as a) f =>
      negb (String.eqb x "std::is_same_v" || iterator_here marks sc a) &&
      match field_slot f with Some s => plain_update_field s | _ => false end
  | _ => false end.

Definition safe_target write sc xs e :=
  match named_slot e with
  | Some (x,None) => existsb (String.eqb x) xs && negb (member_of x (reference_fields kernel_tables)) && plain_name write x
  | Some (_,Some f) => target_field write f
  | None => member_target sc e
  end.

Definition plain_value e :=
  match e with
  | ENull | EInt _ _ | EBool _ | EUn UNot _ => true
  | EBin BDiv _ _ | EBin BRem _ _ | EBin BOr _ _ => true
  | _ => false end.

Definition update_site sc xs a b :=
  numbers a && numbers b && (safe_target true sc xs a || plain_value b).

Lemma member_at : forall sc a env K k, member_target sc a = true ->
  (forall r, (forall p, r = RLoc p -> assignment_site p) -> scoped K closed (k r)) ->
  scoped K closed (evaluate sc env a k).
Proof.
  intros * Site Ret. unfold member_target in Site.
  repeat lazymatch type of Site with
  | (match ?s with _ => _ end) = _ => destruct s; try discriminate Site end.
  apply andb_prop in Site as [Plain Field]. apply negb_true_iff in Plain.
  apply orb_false_iff in Plain as [Var Iter]. unfold field_slot in Field.
  destruct (member_of _ _) eqn:Ref; [discriminate|].
  destruct (intern _ _) as [f|] eqn:Tag; [|discriminate].
  cbn [Text.eval]. rewrite Var,Iter,Tag,Ref. unfold L.sequel.
  apply variable_scope. intros r. apply arrow_result. intro q.
  apply Ret. intros p Eq. injection Eq as <-. now apply field_site.
Qed.

Lemma assign_target : forall write sc xs a env K k, local_names xs env -> safe_target write sc xs a = true ->
  (forall r, (forall p, r = RLoc p -> target_site write p) -> scoped K closed (k r)) ->
  scoped K closed (evaluate sc env a k).
Proof.
  intros * [Links Known] Site Ret. unfold safe_target in Site.
  destruct (named_slot a) as [[x slot]|] eqn:Name.
  - destruct a; try discriminate Name.
    + match goal with args : list cty |- _ => destruct args; [|discriminate Name] end.
      cbn [named_slot] in Name. destruct (String.eqb _ _) eqn:Var; [discriminate|].
      injection Name as -> <-. apply andb_prop in Site as [Check Safe].
      apply andb_prop in Check as [Here Ref].
      cbn [Text.eval]. rewrite Var. apply variable_origin. intros r Result.
      apply Ret. intros p ->. destruct (Result (proj1 (negb_true_iff _) Ref)) as [Bound|(q & f & Field & ->)].
      * apply existsb_exists in Here as (n & InList & Eq). apply String.eqb_eq in Eq. subst.
        apply target_assignment. exact (proj1 (Known _ InList p Bound)).
      * unfold plain_name in Safe. rewrite Field in Safe. now apply target_member.
    + destruct a; try discriminate Name.
      match goal with args : list cty |- _ => destruct args; [|discriminate Name] end.
      cbn [named_slot] in Name. unfold field_slot in Name.
      destruct (member_of _ _) eqn:Ref; [discriminate|].
      destruct (intern _ _) as [f|] eqn:Tag; [|discriminate].
      destruct (String.eqb _ _) eqn:Var; [discriminate|].
      cbn [Text.eval]. rewrite Var,Tag,Ref. unfold L.sequel.
      injection Name as _ <-. apply variable_result. intros r Result. apply (value_field_path _ _ _ _ _ _ Result).
      intros z Inner. apply Ret. intros p Eq. destruct (Inner p Eq) as [q ->]. now apply target_member.
  - apply member_at; [exact Site|]. intros r T. apply Ret. intros p Eq. apply target_assignment. exact (T _ Eq).
Qed.


Definition cache_call xs m es :=
  String.eqb m "emplace" && existsb (String.eqb "key") xs &&
  match es with
  | e :: [_] => match e with EId x [] => String.eqb x "key" | _ => false end
  | _ => false end.

Definition insert_expression xs e :=
  match e with
  | ECall (EMember a m) es =>
      put_method m && numbers a && forallb numbers es &&
      (namedb a && safe_target false check_scope xs a || cache_call xs m es)
  | _ => false end.

Lemma insert_call : forall i r args,
  put_number i = true -> put_arguments writable i (r :: args) ->
  respects (Text.call i (r :: args)).
Proof.
  intros * Put Allowed K k Ret. apply orb_prop in Put as [Eq|Eq];
    apply Pos.eqb_eq in Eq;subst i;cbn [Text.call scoped].
  all: split;[discriminate|split;[discriminate|]].
  all: split;[intro;exact Allowed|split;[discriminate|split;[intros;discriminate|exact Ret]]].
Qed.

Definition first_key r := forall q, r = RLoc q -> key_place q.

Lemma key_name : forall sc xs env K k,
  local_names xs env -> In "key" xs ->
  (forall r, first_key r -> scoped K closed (k r)) ->
  scoped K closed (evaluate sc env (EId "key" []) k).
Proof.
  intros * [_ Names] Key Ret. cbn [Text.eval]. apply variable_origin.
  intros r At. apply Ret. intros q ->.
  destruct (At eq_refl) as [Here|[p [f [Bad _]]]].
  - exact (proj2 (Names _ Key _ Here) eq_refl).
  - change (None = Some f) in Bad. discriminate.
Qed.

Lemma key_call : forall sc xs env here r m es,
  local_names xs env -> cache_call xs m es = true -> forallb numbers es = true ->
  respects (L.operands false (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
    (evaluate sc env) es) (Text.table_method kernel_layout kernel_tables marks here m r)).
Proof.
  intros * Env Test N K k Ret.
  apply andb_prop in Test as [C Args]. apply andb_prop in C as [Name Key].
  apply String.eqb_eq in Name. subst m.
  apply existsb_exists in Key as (x & InList & Eq). apply String.eqb_eq in Eq. subst x.
  destruct es as [|e [|d [|b es]]];try discriminate Args.
  assert (Head : e = EId "key" []).
  { destruct e; try discriminate Args.
    match goal with us : list cty |- _ => destruct us;[|discriminate Args] end.
    apply String.eqb_eq in Args. now subst. }
  subst e.
  refine (NativeUnrArgumentPositions.argument_position kernel_layout marks None None rv (scoped K closed)
      0 first_key (Text.drops_self env)
      (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
      (evaluate sc env) [EId "key" [];d] _ k I (fun _ H => H) (fun _ H => H)
      (fun _ _ _ => eq_refl) _ _ _).
  - intros i e At h Next. apply nth_error_In in At. apply filter_In in At as [InList' _].
    apply (@eval_scope focus record e (proj1 (forallb_forall _ _) N e InList') sc env ltac:(discriminate 1) (proj1 Env)).
    exact Next.
  - intros e At h Next. injection At as <-. exact (key_name _ _ _ _ _ Env InList Next).
  - intros rs Len Good. unfold Text.table_method, Text.table_call.
    destruct here;[|apply library_scope;exact Ret].
    destruct (table_entry _ _ _) as [i|] eqn:Call;[|apply library_scope;exact Ret].
    destruct (@table_choice focus record _ _ _ eq_refl Call) as [Usual|[_ [Put _]]].
    + apply ordinary_call;[exact Usual|exact Ret].
    + assert (Id : i = 137%positive).
      { apply orb_prop in Put as [Eq|Eq];apply Pos.eqb_eq in Eq;[|exact Eq].
        pose proof (table_entry_found _ _ _ _ Call) as At. rewrite Eq in At.
        change (Some (Calls "try_emplace") = Some (Calls "emplace")) in At. discriminate. }
      subst i. apply insert_call;[reflexivity| |exact Ret].
      destruct r as [v|p|p];try exact I. intros _. split;[reflexivity|].
      intros q rest ->. destruct rest as [|v [|w rest]].
      * change (None = Some 137%positive) in Call. discriminate.
      * exact (Good eq_refl (RLoc q) eq_refl q eq_refl).
      * exact (False_rect _ (Nat.nle_succ_diag_l 2 (Nat.le_trans _ _ _ (le_n_S _ _ (le_n_S _ _ (le_n_S _ _ (Nat.le_0_l _)))) Len))).
Qed.

Lemma insert_plain : forall sc env a m es xs, local_names xs env ->
  numbers a = true -> forallb numbers es = true ->
  (namedb a && safe_target false check_scope xs a || cache_call xs m es) = true ->
  respects (L.sequel (evaluate sc env a) (fun r =>
    L.operands false (Text.roles_in (Text.drops_self env)
      (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
      (evaluate sc env) es) (Text.table_method kernel_layout kernel_tables marks
        (table_here marks sc a) m r))).
Proof.
  intros * Env N All Target. apply orb_prop in Target as [Ordinary|Key].
  - apply andb_prop in Ordinary as [Name Safe].
    assert (Site : safe_target false sc xs a = true).
    { unfold namedb in Name. unfold safe_target in *. destruct (named_slot a);[exact Safe|discriminate]. }
    intros K k Ret. unfold L.sequel. apply (assign_target false _ _ _ _ _ _ Env Site).
    intros r Where. apply actual_scope;[discriminate 1|exact (proj1 Env)|exact (list_scope_checked _ All)| |exact Ret].
    intro args. unfold Text.table_method, Text.table_call.
    destruct (table_here _ _ _);[|apply library_scope].
    destruct (table_entry _ _ _) as [i|] eqn:Call;[|apply library_scope].
    destruct (@table_choice focus record _ _ _ eq_refl Call) as [Usual|[_ [Put _]]].
    + now apply ordinary_call.
    + apply insert_call;[exact Put|]. destruct r as [v|p|p];try exact I.
      intro Eq. exact (False_rect _ (Where p eq_refl Eq)).
  - apply bind_scope;[exact (@eval_scope focus record _ N sc env ltac:(discriminate 1) (proj1 Env))|].
    intro r. exact (key_call _ _ _ _ _ _ _ Env Key All).
Qed.

Theorem insert_expr : forall sc xs env e,
  local_names xs env -> insert_expression xs e = true -> respects (evaluate sc env e).
Proof.
  intros * Env Test. destruct e;try discriminate Test. destruct e;try discriminate Test.
  cbn [insert_expression] in Test. apply andb_prop in Test as [C Target].
  apply andb_prop in C as [C All]. apply andb_prop in C as [Method N].
  cbn [Text.eval]. destruct (Text.object_class _ _ _ _) as [c|] eqn:Class.
  - apply bind_scope;[exact (@eval_scope focus record _ N sc env ltac:(discriminate 1) (proj1 Env))|].
    intro r. eapply marked_uses;[discriminate 1|exact Class| | |exact (proj1 Env)| |exact All].
    + apply orb_prop in Method as [Eq|Eq];apply String.eqb_eq in Eq;subst;destruct e;reflexivity.
    + unfold record. destruct base;reflexivity.
    + apply Forall_forall. intros. apply numbers_sound.
  - exact (insert_plain _ _ _ _ _ _ Env N All Target).
Qed.

Definition scalar_result r := match r with RVal v => ~ needs_site v | _ => False end.

Lemma binary_value_at : forall op a b sc env K k, linked env ->
  numbers a = true -> numbers b = true ->
  plain_value (EBin op a b) = true ->
  (forall r, scalar_result r -> scoped K closed (k r)) ->
  scoped K closed (evaluate sc env (EBin op a b) k).
Proof.
  intros * Links A B Op Ret.
  pose proof (eval_scope a A sc env ltac:(discriminate 1) Links) as Left.
  pose proof (eval_scope b B sc env ltac:(discriminate 1) Links) as Right.
  assert (Bin : forall op x y, scoped K closed (L.binary op x y (fun v => k (RVal v)))).
  { intros. apply binary_scoped. intros v Kind. apply Ret. intros p.
    destruct v; contradiction. }
  destruct op; try discriminate Op; cbn [Text.eval]; try match goal with |- context [if ?c then _ else _] => destruct c end.

  all: try solve [unfold L.sequel; apply Left; intro; apply read_scope; intro;
    apply Right; intro; apply read_scope; intro; apply Bin].
  all: refine (NativeUnrArgumentPositions.operand_positions (fun _ _ => True) (scoped K closed)
      _ _ _ _ _ I (fun _ H => H) (fun _ H => H) _ _).
  all: try solve [intros [|r [|q [|z rs]]] Len _; try discriminate Len;
      unfold L.sequel; apply read_scope; intro; apply read_scope; intro; apply Bin].
  all: intros i u Here; apply indexed_in in Here as [_ At]; apply nth_error_In in At;
    cbn [map In] in At; destruct At as [<-|[<-|[]]]; intros cont Done.
  all: apply operator_slot_scope; [cbn [Text.operand_of L.act]; assumption|intros; apply Done; exact I].
Qed.

Lemma permitted_rhs : forall b sc env K k, linked env ->
  numbers b = true -> plain_value b = true ->
  (forall r, scalar_result r -> scoped K closed (k r)) ->
  scoped K closed (evaluate sc env b k).
Proof.
  intros * Links Numbers Plain Ret. destruct b; try discriminate Plain.
  - cbn [Text.eval]. unfold L.sequel. destruct (literal_value _ _) as [v|] eqn:Val; [|exact I].
    unfold literal_value in Val.
    repeat lazymatch type of Val with
    | (match ?s with _ => _ end) = _ => destruct s; try discriminate Val
    | (if ?s then _ else _) = _ => destruct s; try discriminate Val end.
    all: injection Val as <-; apply Ret; intro;contradiction.
  - apply Ret. intro. contradiction.
  - apply Ret. intro. contradiction.
  - destruct u; try discriminate Plain. cbn [Text.eval]. unfold L.sequel.
    cbn [numbers] in Numbers. apply (@eval_scope focus record b Numbers sc env ltac:(discriminate 1) Links). intro. apply truth_scope.
    intro. apply Ret. intro. contradiction.
  - cbn [numbers] in Numbers. apply andb_prop in Numbers as [A B].
    exact (binary_value_at _ _ _ _ _ _ _ Links A B Plain Ret).
Qed.

Theorem update_expr : forall sc xs env a b, local_names xs env -> update_site sc xs a b = true ->
  respects (evaluate sc env (EAssign a b)).
Proof.
  intros * Env Test K k Ret. unfold update_site in Test.
  apply andb_prop in Test as [N Check]. apply andb_prop in N as [A B].
  cbn [Text.eval]. unfold L.sequel. apply orb_prop in Check as [Target|Value].
  - apply (eval_scope _ B sc env ltac:(discriminate 1) (proj1 Env)). intro r.
    apply (assign_target true _ _ _ _ _ _ Env Target). intros [v|p|p] Place; [exact I| |exact I].
    apply assign_at; [|exact Ret]. destruct r; cbn [allowed_source];[intro| | ];exact (Place p eq_refl).
  - apply (permitted_rhs _ _ _ _ _ (proj1 Env) B Value). intros r Scalar.
    apply (eval_scope _ A sc env ltac:(discriminate 1) (proj1 Env)). intros [v|p|p]; [exact I| |exact I].
    apply assign_at; [|exact Ret]. destruct r as [v|q|q].
    + intro Large. exact (False_rect _ (Scalar Large)).
    + contradiction.
    + contradiction.
Qed.
End Assignments.
