(* Start at two actual argument reads and the containing owner image.
   The captured run needs no node capacity hypothesis. Only its
   comparison with the heap projection checks the donor Node layout. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeKernelLinear NativeKernelOrderedTable
  NativeKernelOrderedTableHistory NativeKernelOrderedTableCopy NativeKernelSubtractCopy
  NativeKernelSubtractAgreement NativeKernelImageStorage NativeKernelExpressionImage
  NativeKernelImageNodes NativeKernelSubtractDecision NativeKernelCallerHistory
  NativeKernelExpressionRead NativeKernelExpressionExit NativeKernelImageExecution.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Theorem observed_subtraction : forall start E low under pre post im M n a b t u
    V m R D x y lhs rhs,
  history (State [] start) (State V m) ->
  read_image E low under (pre ++ enc_expression D y :: post) im = true ->
  In (enc_expression R x) (pre ++ enc_expression D y :: post) ->
  inspect_expression V lhs = Some (R,x) -> inspect_expression V rhs = Some (D,y) ->
  table_holds index_domain index_less M a t -> table_holds index_domain index_less M b u ->
  below n M -> rows t = enc_terms R -> rows u = enc_terms D ->
  exists o, ends (builder_subtract E lhs rhs) (State V m) o /\
    (forall depth z, builder_subtract E lhs rhs depth (State V m) = Some z -> z = o) /\
    subtraction_exit E lhs rhs R D x y (State V m) o /\
    (forall returned payload, o = Returned returned (expression_success payload) ->
      payload = enc_expression (subtract_rows D R) (x-y) /\
      (forall valuation, Linear.eval_e valuation (Linear.mkE (subtract_rows D R) (x-y)) =
        (Linear.eval_e valuation (Linear.mkE R x) - Linear.eval_e valuation (Linear.mkE D y))%Z) /\
      forall sc env, forallb (accommodates E) (donor_blocks pre im D) = true ->
      wp (copy_local E a)
        (fun s r => exists t',
          r = RVal (VObj s_table [(s_root,owner_of t')]) /\ copy_of t t' /\ rows t' = enc_terms R /\
          compared_copy E pre im sc env b u V m R D x y payload s t')
        (fun s e => memory s = M /\ only_allocation e) (State M n)).
Proof.
  intros start E low under pre post im M n a b t u V m R D x y lhs rhs
    History Read Left L H T U B Rows Donor.
  pose proof (live_increasing _ _ _ _ T Rows) as I.
  pose proof (live_increasing _ _ _ _ U Donor) as J.
  destruct (image_storage _ _ _ _ _ Read) as [W _]. rewrite Forall_forall in W.
  destruct (expression_written _ _ _ _ (W _ Left)) as [FR X].
  destruct (expression_image _ _ _ _ _ _ _ _ Read) as [FD [Y _]].
  destruct (subtraction_execution _ _ _ E _ _ _ _ _ _ History L H FR I X FD J Y)
    as (o & End & Unique & Exit).
  exists o. split; [exact End|]. split; [exact Unique|]. split; [exact Exit|].
  intros returned payload ->. apply inspect_expression_exact in L, H.
  pose proof (proj1 (proj2 (caller_clock _ _ History))) as Bound.
  split.
  - exact (proj1 (proj2 (proj2 (captured_result _ _ _ _ _ _ _ _ _ _ _
      Bound L H FR I X FD J Y End)))).
  - split; [exact (difference_value _ _ x y I J)|]. intros sc env Ready.
    exact (proj2 (proj2 (proj2 (successful_image_subtraction E low under pre post im sc env
      M n a b t u V m R D x y lhs rhs E returned payload
      Read Left Ready T U B Rows Donor Bound L H End)))).
Qed.

Lemma no_undefined_subtraction : forall E lhs rhs R D x y s o,
  subtraction_exit E lhs rhs R D x y s o -> o <> Undefined /\ o <> Terminated.
Proof. intros E lhs rhs R D x y s o H. split; intros ->; exact H. Qed.

Theorem successful_results_identical : forall E F lhs rhs R D x y s t u p q,
  subtraction_exit E lhs rhs R D x y s (Returned t (expression_success p)) ->
  subtraction_exit F lhs rhs R D x y s (Returned u (expression_success q)) ->
  p = q /\ memory t = memory u.
Proof.
  intros E F lhs rhs R D x y s t u p q [[M _] [[P _]|[err [Bad _]]]]
    [[N _] [[Q _]|[err' [Bad' _]]]]; try discriminate Bad; try discriminate Bad'.
  split; [unfold expression_success in P,Q; congruence|congruence].
Qed.
