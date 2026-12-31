From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation FMapPositive.
From CppL Require NativeCxxUnits NativeCxxUnitRules NativeCxxOrderBridge.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Independent factories may allocate. Their absolute counters can
   differ between orders. They must preserve the caller heap on
   success and failure, and report only a storage failure. *)
Definition supply E sc env M n e r :=
  drops_self env e = false /\ moved_names e = [] /\
  argument_contract M n only_allocation (fact_arg E sc env e) (eq r).

Definition supplies E sc env M n := Forall2 (supply E sc env M n).

Lemma supplied_arguments : forall E sc env M n es rs,
  supplies E sc env M n es rs ->
  let us := fact_args E sc env es in
  contracts M n only_allocation us (map (@eq rv) rs) /\ all_spent us = [].
Proof.
  intros * Ready. unfold supplies in Ready. unfold fact_args,call_roles.
  induction Ready as [|e r es rs [Keep [NoMove Good]] Tail [Cs Spent]].
  - split; constructor.
  - cbn [roles_in]. rewrite Keep. split.
    + now constructor.
    + unfold argument_role in Spent |- *. cbn [all_spent operand_of spent]. now rewrite NoMove,Spent.
Qed.

Lemma supplied_call_moves : forall E sc env M n es rs i,
  supplies E sc env M n es rs ->
  moved_names (ECall (EFunction i) es) = [].
Proof.
  intros * Ready. unfold supplies in Ready.
  induction Ready as [|e r es rs [_ [NoMove _]] Tail IH]; [reflexivity|].
  cbn [moved_names] in *. rewrite NoMove. exact IH.
Qed.

Definition factory E M n i rs r := forall m, n <= m ->
  pure (kernel E i rs) M m (eq r) only_allocation.

Lemma contracted_factory : forall E M n us rs i r,
  contracts M n only_allocation us (map (@eq rv) rs) -> all_spent us = [] ->
  factory E M n i rs r ->
  forall m, n <= m ->
  let Q := returns M m (eq r) in
  let X := returns M m only_allocation in
  wp (operands E false us (kernel E i)) Q X (State M m) /\
    all_orders us (kernel E i) Q X (State M m).
Proof.
  intros E M n us rs i r Cs Spent Body m Le Q X.
  assert (Later : contracts M m only_allocation us (map (@eq rv) rs)).
  { clear Body Spent. induction Cs; constructor; auto.
    intros j Ge. apply H. lia. }
  eapply argument_orders; [exact Later|exact Spent| |].
  - intros j xs Ge Values. apply argument_values in Values. subst xs.
    eapply wp_pure; [apply Body; lia| |];
      intros k a Bound H; (split; [reflexivity|split; [cbn; lia|exact H]]).
  - intros j x Ge Fail. exact (conj eq_refl (conj Ge Fail)).
Qed.

Lemma factory_orders : forall E sc env M n es rs i r,
  supplies E sc env M n es rs -> factory E M n i rs r ->
  forall m, n <= m ->
  let us := fact_args E sc env es in
  let Q := returns M m (eq r) in
  let X := returns M m only_allocation in
  wp (operands E false us (kernel E i)) Q X (State M m) /\
    all_orders us (kernel E i) Q X (State M m).
Proof.
  intros E sc env M n es rs i r Args Body.
  destruct (supplied_arguments _ _ _ _ _ _ _ Args) as [Cs Spent].
  exact (contracted_factory _ _ _ _ _ _ _ Cs Spent Body).
Qed.

(* At the operand interface, before the call's own parameter units. *)
Theorem raw_factory_supplies : forall E sc env M n es rs i r,
  supplies E sc env M n es rs -> factory E M n i rs r ->
  drops_self env (ECall (EFunction i) es) = false /\
  moved_names (ECall (EFunction i) es) = [] /\
  forall m, n <= m -> pure
    (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables
       (kernel E) sc env None i es) M m (eq r) only_allocation.
Proof.
  intros E sc env M n es rs i r Args Body. split; [reflexivity|].
  split; [exact (supplied_call_moves _ _ _ _ _ _ _ i Args)|].
  intros m Le. exact (proj1 (factory_orders _ _ _ _ _ _ _ _ _ Args Body m Le)).
Qed.

(* An EList operand can only supply a braced value. This matters for a
   reference parameter, where that syntax initializes a temporary. *)
Definition possible (e : expr) (x : rv) : Prop :=
  forall body, e = EList body -> exists vs, x = RVal (VInit vs).
Lemma supplied_shape : forall E sc env e x s t,
  ends (act (fact_arg E sc env e)) s (Returned t x) -> possible e x.
Proof.
  intros * [d Run] body ->. specialize (Run d (le_n d)).
  unfold fact_arg, argument_role in Run. cbn [operand_of act] in Run.
  rewrite eval_list in Run. unfold chain, NativeCxxMachine.ret in Run.
  match type of Run with context [match ?o with _ => _ end] =>
    destruct o as [[a w|a ex| |]|]; try discriminate Run end.
  injection Run as _ <-. eexists. reflexivity.
Qed.

Definition delivery E M n (p : bool * option rty) x y :=
  forall e, possible e x -> forall m, n <= m ->
    let mode := argument_mode (p,e) in
    pure (if pending_view mode x then NativeCxxMachine.ret x else NativeCxxUnits.settle E kernel_layout mode x)
      M m (eq y) only_allocation.
Fixpoint deliveries E M n (ps : list (bool * option rty)) xs ys : Prop :=
  match ps,xs,ys with
  | [],_,_ => xs = ys
  | _,[],[] => True
  | p :: ps, x :: xs, y :: ys => delivery E M n p x y /\ deliveries E M n ps xs ys
  | _,_,_ => False
  end.

Definition factory_units E M n i rs r :=
  factory E M n i rs r /\
  match PositiveMap.find i (param_kinds kernel_tables) with
  | Some ps => exists ys, deliveries E M n ps rs ys /\ factory E M n i ys r
  | None => True
  end.

Lemma delivery_ref : forall E M n t r,
  (forall vs, r <> RVal (VInit vs)) -> delivery E M n (true,t) r r.
Proof.
  intros E M n t r NotList e Shape j Le.
  assert (Mode : argument_mode (true,t,e) = NativeCxxUnits.ByReference).
  { destruct t as [t|]; [|reflexivity]. destruct e; try reflexivity.
    destruct (Shape _ eq_refl) as [vs Eq]. contradiction (NotList vs). }
  cbv zeta. rewrite Mode. apply wp_ret. split; [reflexivity|]. split; [apply le_n|reflexivity].
Qed.

Lemma delivery_plain : forall E M n t v w, t <> RSpan ->
  (forall vs, v <> VInit vs) ->
  coerce kernel_layout conversion_depth t v = Some w ->
  delivery E M n (false,Some t) (RVal v) (RVal w).
Proof.
  intros E M n t v w Nt Kind C e _ j _.
  assert (Now : pending_view (NativeCxxUnits.ByValue t) (RVal v) = false)
    by (destruct t; first [reflexivity|contradiction]).
  cbv zeta. cbn [argument_mode]. rewrite Now.
  exact (NativeCxxUnitRules.wp_unit_constant E kernel_layout t v w Name []
    (returns M j (eq (RVal w))) (returns M j only_allocation) (State M j)
    Kind C (conj eq_refl (conj (le_n j) eq_refl))).
Qed.

Lemma delivery_cell : forall E M n t p v, t <> RSpan ->
  fetch M p = Some v -> proper v = true -> copying v = CopyOk ->
  NativeCxxUnitRules.settled kernel_layout t v ->
  delivery E M n (false,Some t) (RLoc p) (RVal v).
Proof.
  intros E M n t p v Nt Read Proper Copy Fixed e _ j _.
  assert (Now : pending_view (NativeCxxUnits.ByValue t) (RLoc p) = false)
    by (destruct t; reflexivity).
  cbv zeta. cbn [argument_mode]. rewrite Now.
  apply (NativeCxxUnitRules.wp_unit_read E kernel_layout t p v M M Name []
    (returns M j (eq (RVal v))) (returns M j only_allocation) j Nt eq_refl Read Proper Copy Fixed).
  - split; [reflexivity|]. split; [cbn [next]; destruct (owns_storage v); lia | reflexivity].
  - intros x X. exact (conj eq_refl (conj (Nat.le_succ_diag_r j) X)).
Qed.

Lemma delivery_cons : forall E M n p ps x xs y ys,
  delivery E M n p x y -> deliveries E M n ps xs ys ->
  deliveries E M n (p :: ps) (x :: xs) (y :: ys).
Proof. intros. split; assumption. Qed.

Lemma delivery_nil : forall E M n, deliveries E M n [] [] [].
Proof. reflexivity. Qed.

Lemma delivery_vector : forall E M n t vs,
  initialize E kernel_layout (RVec t) (VInit vs) =
    (match vs with [] => NativeCxxMachine.ret (VVec t []) | _ => copy E (VVec t vs) end) ->
  copying (VVec t vs) = CopyOk ->
  delivery E M n (false,Some (RVec t)) (RVal (VInit vs)) (RVal (VVec t vs)).
Proof.
  intros * Init Copies e _ j _. cbn [argument_mode pending_view NativeCxxUnits.settle].
  apply wp_chain. cbn [into obtain]. apply wp_chain_ret. cbv beta. rewrite Init.
  destruct vs.
  - apply wp_ret, wp_ret. leave. reflexivity.
  - apply wp_copy_once; [exact Copies| |].
    + intros. apply wp_ret. leave. reflexivity.
    + intros. leave. assumption.
Qed.

Lemma delivery_given : forall E M n t r v, t <> RSpan ->
  gives M r v -> proper v = true -> copying v = CopyOk ->
  NativeCxxUnitRules.settled kernel_layout t v ->
  delivery E M n (false,Some t) r (RVal v).
Proof.
  intros E M n t [w|p|p] v Nt Read Proper Copy Fixed; cbn [gives] in Read; [subst w | |contradiction].
  - apply delivery_plain; [assumption | apply Fixed | apply Fixed].
  - apply delivery_cell; assumption.
Qed.

Lemma delivery_wide : forall E M n k z, fits_wide z ->
  delivery E M n (false, Some (RInt (KI 128))) (RVal (VInt k z)) (RVal (VInt (KI 128) z)).
Proof.
  intros * B. apply delivery_plain; [discriminate | intros;discriminate|].
  change (Some (VInt (KI 128) (convert (KI 128) z)) = Some (VInt (KI 128) z)).
  rewrite convert_in_kind; [reflexivity|]. unfold fits_wide in B. range.
Qed.

Ltac ready_arguments :=
  repeat lazymatch goal with
    | |- deliveries _ _ _ [] [] _ => apply delivery_nil
    | |- deliveries _ _ _ (_ :: _) (_ :: _) _ =>
        eapply delivery_cons;
        [ first [eapply delivery_ref; intros; discriminate
                | apply delivery_wide; first [assumption | unfold fits_wide; lia]
                | eapply delivery_vector; [reflexivity | first [reflexivity | copying_tac]]
                | eapply delivery_plain; [discriminate | intros; discriminate | reflexivity]
                | eapply delivery_given; [discriminate
                    | first [eassumption | gives_tac]
                    | reflexivity | first [reflexivity | copying_tac]
                    | split; [intros; discriminate | reflexivity]]]
        | ]
  end.

Ltac factory_body :=
  lazymatch goal with |- factory_units ?E ?M ?n ?i ?rs ?r =>
    let plan := eval vm_compute in (PositiveMap.find i (param_kinds kernel_tables)) in
    lazymatch plan with Some ?ps =>
      change (factory E M n i rs r /\ exists ys, deliveries E M n ps rs ys /\ factory E M n i ys r);
      split; [idtac | eexists; split; [solve [ready_arguments]|]]
    end
  end.

Lemma delivered : forall E sc env M n e p x y,
  supply E sc env M n e x -> delivery E M n p x y ->
  argument_contract M n only_allocation
    (value_unit E kernel_layout (fact_arg E sc env e) (argument_mode (p,e))) (eq y).
Proof.
  intros E sc env M n e p x y [_ [_ A]] D m Le.
  rewrite unit_shape. cbn [act]. apply wp_chain.
  destruct (A m Le) as [[t r|t err| |] [Run Post]]; try contradiction.
  - destruct t as [N j]. destruct Post as [H [J Eq]]. cbn [memory next] in *. subst N r.
    exists (Returned (State M j) x). split; [exact Run |].
    eapply wp_pure; [exact (D e (supplied_shape _ _ _ _ _ _ _ Run) j ltac:(lia))| |];
      intros k a Bound H; (split; [reflexivity|split; [cbn; lia|exact H]]).
  - exists (Raised t err). exact (conj Run Post).
Qed.

Lemma delivered_arguments : forall E sc env M n ps es xs ys,
  supplies E sc env M n es xs -> deliveries E M n ps xs ys ->
  let us := prepared (value_unit E kernel_layout) (map argument_mode (combine ps es))
              (fact_args E sc env es) in
  contracts M n only_allocation us (map (@eq rv) ys) /\ all_spent us = [].
Proof.
  intros E sc env M n ps es xs ys Args. revert ps ys.
  induction Args as [|e x es xs Head Args IH]; intros [|p ps] [|y ys] D;
    cbn [deliveries] in D; try contradiction; try discriminate.
  - split; constructor.
  - split; constructor.
  - injection D as -> ->. apply supplied_arguments. now constructor.
  - destruct D as [One Rest]. destruct (IH ps ys Rest) as [Cs Spent].
    unfold fact_args, call_roles in *. cbn [combine map roles_in]. rewrite (proj1 Head).
    cbn [prepared]. split.
    + constructor; [exact (delivered _ _ _ _ _ _ _ _ _ Head One) | exact Cs].
    + rewrite unit_shape. cbn [all_spent spent argument_role operand_of]. now rewrite (proj1 (proj2 Head)), Spent.
Qed.

Theorem factory_supplies : forall E sc env M n es rs i r,
  supplies E sc env M n es rs -> factory_units E M n i rs r ->
  supply E sc env M n (ECall (EFunction i) es) r.
Proof.
  intros E sc env M n es rs i r Args [Body Units].
  destruct (raw_factory_supplies _ _ _ _ _ _ _ _ _ Args Body) as [Keep [Sp Raw]].
  split; [exact Keep | split; [exact Sp|]]. intros m Le.
  unfold fact_arg, argument_role. cbn [operand_of act]. rewrite eval_function.
  assert (Kept : filter (fun e => negb (drops_self env e)) es = es).
  { clear Keep Sp Raw Body Units. induction Args as [|e x es xs [K _] _ IH]; [reflexivity|].
    cbn [filter]. rewrite K. cbn [negb]. now rewrite IH. }
  rewrite Kept. destruct (modes_for (param_kinds kernel_tables) i es) as [ms|] eqn:Modes;
    [|exact (Raw m Le)].
  assert (Plans : exists ps, PositiveMap.find i (param_kinds kernel_tables) = Some ps /\
        ms = map argument_mode (combine ps es)).
  { unfold modes_for in Modes. destruct es as [|a [|b es]]; try discriminate.
    destruct (PositiveMap.find i _) as [ps|] eqn:P; [|discriminate].
    destruct (existsb _ _) eqn:T; [|discriminate]. injection Modes as <-. exists ps. auto. }
  destruct Plans as [ps [P ->]]. rewrite P in Units.
  destruct Units as [ys [D Ready]].
  destruct (delivered_arguments _ _ _ _ _ _ _ _ _ Args D) as [Cs Spent].
  change (pure (argument_units E kernel_layout (Some (map argument_mode (combine ps es)))
           (fact_args E sc env es) (kernel E i)) M m (eq r) only_allocation).
  unfold argument_units. rewrite (proj2 (NativeCxxOrderBridge.free_unspent _) Spent).
  exact (proj1 (contracted_factory _ _ _ _ _ _ _ Cs Spent Ready m Le)).
Qed.

Theorem supplied_permutations : forall E sc env M n es rs,
  supplies E sc env M n es rs ->
  argument_guarantee (fact_args E sc env es) E M n.
Proof.
  intros * Ready. right. exists rs.
  destruct (supplied_arguments _ _ _ _ _ _ _ Ready) as [Cs Spent].
  eapply argument_orders; [exact Cs|exact Spent| |].
  - intros j xs Le R. apply wp_ret. exact (conj eq_refl (conj Le (argument_values _ _ R))).
  - intros j x Le Fail. exact (conj eq_refl (conj Le Fail)).
Qed.
