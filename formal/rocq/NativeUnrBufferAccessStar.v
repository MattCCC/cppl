(* Dereferencing an xvalue can request a move from a different root.
   Determine which value categories the captured operands produce. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrScope NativeUnrMarks
  NativeUnrBufferJoin NativeUnrBufferReview NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessDispatch NativeUnrBufferAccessOperands
  NativeUnrBufferAccessControl NativeUnrBufferAccessSteps NativeUnrBufferAccessArithmetic
  NativeUnrBufferAccessLibrary NativeUnrBufferAccessMaps
  NativeUnrBufferAccessPlans NativeUnrBufferAccessNames.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).

Definition star_shape j e :=
  let plain x := negb (member_of x (reference_fields kernel_tables)) in
  match e with
  | EThis | EArrow (EId _ []) _ => true
  | EId x [] | EUn UDeref (EId x []) | EMember (EId x []) _ => plain x
  | EMember (EIndex (EArrow (EId x []) fld) (EId y [])) g =>
      Pos.eqb j 468 && String.eqb x "arithmetic" && String.eqb fld "facts" &&
      String.eqb y "index" && String.eqb g "evidence"
  | _ => false end.

Lemma star_sites : forallb (fun jf => forallb (fun e =>
    match e with EUn UDeref obj => star_shape (fst jf) obj | _ => true end)
    (function_expressions (snd jf))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem captured_star : forall j f obj, kernel_function j = Some f ->
  In (EUn UDeref obj) (function_expressions f) -> star_shape j obj = true.
Proof.
  intros * Found Here.
  pose proof (proj1 (forallb_forall _ _) star_sites _ (proj1 (W.function_uses _ _ Found))) as All.
  exact (proj1 (forallb_forall _ _) All _ Here).
Qed.

Section Shape.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation plain := (key_right i a).

Lemma plain_star : forall r, plain r -> star_receiver i a n r.
Proof.
  intros [v|p|p] Good; try contradiction Good; (split; [exact Good|intros; discriminate]).
Qed.

Lemma located_field : forall reference f r, read_reference i a r ->
  runs (Text.field_access reference f r) (read_reference i a).
Proof.
  intros reference f [v|q|q] Q; try contradiction Q.
  pose proof (part_read i a q 0 (PField f) (proj1 Q)) as Child.
  cbn [Text.field_access]. destruct reference; [|apply done_result; exact Child].
  eapply bind_result; [apply peek_result; exact Child|].
  intros w Value. apply done_result. destruct w; try exact Child.
  apply member_read. exact (Value _ (O.nodes_self _)).
Qed.

Lemma borrowed_plain : forall r, read_reference i a r -> plain r.
Proof. intros [] Read; first [exact Read|contradiction]. Qed.

Lemma plain_field : forall reference f r, plain r ->
  runs (Text.field_access reference f r) plain.
Proof.
  intros reference f [v|p|p] Good; [| |contradiction].
  - destruct v; try apply fault_result. cbn [Text.field_access].
    destruct (field_get f _) as [w|] eqn:Found; [|apply fault_result].
    assert (Value : permitted_value i a w).
    { intros z Here. apply Good. right. exact (O.nodes_field_get _ _ _ Found z Here). }
    destruct w; apply done_result; try exact Value.
    apply member_read. exact (Value _ (O.nodes_self _)).
  - eapply widen_result; [apply located_field; exact Good|exact borrowed_plain].
Qed.

(* Equality of the programs for every continuation makes the RMove
   branch unreachable. The substitution preserves the entire execution. *)
Lemma no_move : forall m, runs m gives ->
  (forall k, m (fun r => match r with RMove _ => Stuck Control | _ => k r end) = m k) ->
  runs m plain.
Proof.
  intros * Get Same K k Catch Ret. rewrite <- (Same k).
  apply Get; [exact Catch|]. intros [] Good; first [apply protect_fault|apply Ret; exact Good].
Qed.

Lemma plain_identifier : forall sc env x, member_of x (reference_fields kernel_tables) = false ->
  runs (evaluate sc env (EId x [])) gives -> runs (evaluate sc env (EId x [])) plain.
Proof.
  intros * Ordinary Get. apply no_move; [exact Get|]. intro k.
  cbn [Text.eval]. destruct (String.eqb _ _); [reflexivity|]. unfold Text.variable_named.
  destruct (assoc x env) as [[| | | |]|]; try reflexivity.
  destruct (existsb _ _).
  - destruct (Text.this_place _); [|reflexivity]. destruct (intern _ _); [|reflexivity].
    now rewrite Ordinary.
  - destruct (enumerator _ _ _); [|destruct (scoped_lookup _ _ _)]; reflexivity.
Qed.

Lemma arrow_projection : forall sc env obj name R, runs (evaluate sc env obj) gives ->
  (forall p f, reads p -> intern kernel_names name = Some f ->
    runs (Text.field_access (member_of name (reference_fields kernel_tables)) f (RLoc p)) R) ->
  runs (evaluate sc env (EArrow obj name)) R.
Proof.
  intros * Get Field. cbn [Text.eval]. eapply bind_result; [exact Get|]. intros r Good.
  eapply bind_result with (P := read_reference i a).
  - apply table_choice; [now apply arrow_reference|]. intros. reflexivity.
  - intros [v|q|q] Q; try contradiction Q.
    destruct (intern _ _) as [f|] eqn:Found; [exact (Field q f Q eq_refl)|apply fault_result].
Qed.

Lemma nested_star : forall r, plain r ->
  runs (Text.dereference (stars kernel_tables) r) plain.
Proof.
  intros r Good. pose proof (proj1 (plain_star r Good)) as R.
  apply star_dispatch; [exact R|intros p Read; exact Read| |].
  - intros p Eq. subst r. contradiction.
  - eapply widen_result; [exact (box_operator i a n 15 r (or_introl eq_refl) R
      (fun m _ => box_star i a m))|].
    intros [] Read; first [exact Read|contradiction].
Qed.

(* Keep the category of the final result of operator[]. In particular
   a table insert returns the second field of a row by reference. *)
Lemma row_key : forall p j, reads p ->
  runs (L.sequel (L.part p (PRow j)) (fun q =>
    L.done (RLoc (NativeCxxValue.member q s_second)))) plain.
Proof. intros * Read. apply no_move; [now apply mapped_place|reflexivity]. Qed.

Lemma map_key : forall less p k, orders i a n less -> write_place i a p -> permitted_value i a k ->
  runs (L.map_subscript kernel_layout less p k) plain.
Proof.
  intros * Order Place Key. unfold L.map_subscript.
  pose proof (writable_read _ _ _ Place) as Read.
  eapply bind_result; [now apply as_map_result|]. intros [[[o t] u] rows] All.
  eapply bind_result; [now apply conversion_result|]. intros x X.
  eapply bind_result; [apply position_result; assumption|]. intros at_ _.
  eapply bind_result with (P := fun _ => True); [|intros; now apply row_key].
  destruct (snd at_); [apply done_result; exact I|].
  eapply bind_result; [apply blank_result|]. intros v V.
  eapply bind_result; [apply acquire_result|]. intros _ _. now apply insert_result.
Qed.

Lemma sequence_key : forall p index, reads p -> runs (L.subscript (RLoc p) index) plain.
Proof.
  intros * Good. unfold L.subscript.
  eapply bind_result with (P := fun _ => True); [apply given_result; intros; exact I|].
  intros j _. eapply bind_result; [now apply load_result|].
  intros v Value. pose proof (Value _ (O.nodes_self _)) as Node. destruct v; try apply fault_result.
  - apply no_move; [apply text_subscript|intro; destruct (String.get _ _); reflexivity].
  - apply no_move; [destruct (j <? _); [apply location_result; exact (proj1 Good)|apply fault_result]|
      intro; destruct (j <? _); reflexivity].
  - apply no_move; [now apply span_subscript|intro; destruct (j <? _); reflexivity].
Qed.

Lemma index_key : forall p key, index_receiver i a n (RLoc p) -> gives key ->
  runs (Text.index_any kernel_layout (functors kernel_tables) (RLoc p) key) plain.
Proof.
  intros * [Read Shape] Key.
  assert (Sequence : runs (L.sequel (L.read key) (L.subscript (RLoc p))) plain).
  { eapply bind_result; [apply read_result; exact Key|]. intros. now apply sequence_key. }
  unfold Text.index_any. eapply bind_result; [exact Shape|]. intros v V.
  destruct v; try exact Sequence. destruct V as [Target Calls].
  pose proof (Target p eq_refl) as Place. destruct order as [c|].
  - destruct key; try apply fault_result.
    all: eapply bind_result;
      [apply compared_emplace_result; [now apply compare_result|exact Place|exact Key|apply blank_result]|];
      intros pair Pair; destruct (map_iter_position pair) as [[q j]|] eqn:At; [|apply fault_result];
      apply row_key; exact (map_position_read _ _ _ _ _ Pair At).
  - eapply bind_result; [apply obtain_result; exact Key|]. intros x X.
    unfold Text.with_order. eapply bind_result; [now apply as_map_result|].
    intros table _. apply map_key; [now apply map_order_result|exact Place|exact X].
Qed.
End Shape.

Section Captured.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation plain := (key_right i a).

(* The only index here is the facts field in function 468. Use the
   ordinary index rule solely for the actual projected receiver. *)
Lemma indexed_facts : forall sc env obj key,
  runs (evaluate sc env obj) gives -> runs (evaluate sc env key) gives ->
  (forall p, reads (NativeCxxValue.member p F_facts) ->
    index_receiver i a n (RLoc (NativeCxxValue.member p F_facts))) ->
  runs (evaluate sc env (EIndex (EArrow obj "facts") key)) plain.
Proof.
  intros * Get Key Index.
  assert (Field : runs (evaluate sc env (EArrow obj "facts"))
    (fun r => exists p, r = RLoc (NativeCxxValue.member p F_facts) /\
      reads (NativeCxxValue.member p F_facts))).
  { eapply arrow_projection; [exact Get|]. intros p f Read Found.
    assert (Exact : intern kernel_names "facts" = Some F_facts /\
      member_of "facts" (reference_fields kernel_tables) = false) by (vm_compute; now split).
    rewrite (proj1 Exact) in Found. injection Found as <-. rewrite (proj2 Exact).
    apply done_result. exists p. split; [reflexivity|].
    exact (part_read i a p 0 (PField F_facts) (proj1 Read)). }
  cbn [Text.eval Text.object_class].
  eapply bind_result; [exact Field|]. intros r (p & -> & Good).
  eapply bind_result; [exact Key|]. intros k K. apply table_choice; [|intros; reflexivity].
  exact (index_key i a n _ k (Index p Good) K).
Qed.

Lemma member_plain : forall sc env obj name, runs (evaluate sc env obj) plain ->
  runs (evaluate sc env (EMember obj name)) plain.
Proof.
  intros * Get. cbn [Text.eval]. eapply bind_result; [exact Get|]. intros r Good.
  destruct (intern _ _); [now apply plain_field|apply fault_result].
Qed.

Theorem star_operand : forall j f sc env obj,
  kernel_function j = Some f -> In (EUn UDeref obj) (function_expressions f) ->
  locals z i a sc env -> W.expression sc obj = true ->
  (j = 468%positive -> forall p, reads (NativeCxxValue.member p F_facts) ->
    index_receiver i a n (RLoc (NativeCxxValue.member p F_facts))) ->
  runs (evaluate sc env obj) (star_receiver i a n).
Proof.
  intros * Found Here Env Ordinary Index.
  assert (Name : forall x, negb (W.named sc x) = true -> runs (evaluate sc env (EId x [])) gives).
  { intros x H. apply identifier_result; [exact Env|now apply negb_true_iff]. }
  assert (Simple : forall x, negb (W.named sc x) = true ->
      negb (member_of x (reference_fields kernel_tables)) = true ->
      runs (evaluate sc env (EId x [])) plain).
  { intros * H Plain. apply plain_identifier; [now apply negb_true_iff|now apply Name]. }
  eapply widen_result with (P:=plain); [|exact (plain_star i a n)].
  pose proof (captured_star _ _ _ Found Here) as Site. unfold star_shape in Site.
  repeat lazymatch type of Site with
  | (match ?t with _ => _ end) = true => destruct t; try discriminate Site
  end.
  - apply no_move; [now apply this_result|]. intro. cbn [Text.eval].
    destruct (Text.this_place _); reflexivity.
  - exact (Simple _ Ordinary Site).
  - apply member_plain. exact (Simple _ Ordinary Site).
  - apply andb_prop in Ordinary as [Obj Key]. cbn [W.direct] in Obj. rewrite orb_false_r in Obj.
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end.
    match goal with F : String.eqb ?fld "facts" = true |- _ => apply String.eqb_eq in F; subst fld end.
    apply member_plain, indexed_facts; [exact (Name _ Obj)|exact (Name _ Key)|].
    apply Index. now apply Pos.eqb_eq.
  - eapply widen_result with (P:=read_reference i a); [|exact (borrowed_plain i a)].
    apply arrow_projection; [exact (Name _ Ordinary)|].
    intros p field Read _. apply located_field. exact Read.
  - cbn [Text.eval]. eapply bind_result; [exact (Simple _ Ordinary Site)|exact (nested_star i a n)].
Qed.
End Captured.
