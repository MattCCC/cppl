(* Compare the heap traversal with the actual captured Builder method
   under checker primitives. A Wide overflow cannot be hidden by a later
   cancellation because the donor visits each variable only once. *)
From Stdlib Require Import List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop NativeKernelSubtractExits.
Import ListNotations.
Local Open Scope nat_scope.

Local Open Scope exec_scope.

From CppL Require Import Linear NativeKernelInterface NativeKernelLinearConstraints NativeKernelLogic.

Lemma coeff_member : forall R v x, increasing R -> In (v,x) R -> coeff R v = x.
Proof.
  induction R as [|[k y] R IH]; intros v x Inc H; [contradiction|].
  apply StronglySorted_inv in Inc as [I Above]. rewrite coeff_cons. cbn [fst snd].
  destruct H as [E|H].
  - injection E as -> ->. rewrite Nat.eqb_refl, coeff_above by exact Above. lia.
  - pose proof (proj1 (Forall_forall _ _) Above _ H) as Lt. cbn [fst] in Lt.
    rewrite (proj2 (Nat.eqb_neq k v)) by lia. rewrite (IH v x I H). lia.
Qed.

Lemma coeff_fits : forall R v, increasing R -> rows_fit R -> fits_wide (coeff R v).
Proof.
  induction R as [|[k x] R IH]; intros v I Fit.
  - rewrite coeff_nil. unfold fits_wide. lia.
  - destruct Fit as [[_ Fx] Tail]. destruct (Nat.eqb_spec k v) as [H|H].
    + subst. rewrite (coeff_member _ _ x I (or_introl eq_refl)). exact Fx.
    + rewrite coeff_cons. cbn [fst snd]. rewrite (proj2 (Nat.eqb_neq _ _) H).
      apply StronglySorted_inv in I. exact (IH v (proj1 I) Tail).
Qed.

Lemma absent_coeff : forall R v, has_key v R = false -> coeff R v = 0%Z.
Proof.
  induction R as [|[k x] R IH]; intros v Absent; [apply coeff_nil|].
  unfold has_key in Absent. cbn [existsb fst] in Absent.
  apply Bool.orb_false_iff in Absent as [K Tail].
  rewrite coeff_cons. cbn [fst]. rewrite K, (IH v Tail). reflexivity.
Qed.

Lemma opened_coeff : forall R v x,
  increasing R -> nth_error (opened_rows R v) (below_count v R) = Some (v,x) ->
  coeff R v = x.
Proof.
  intros R v x I At. unfold opened_rows in At. destruct (has_key v R) eqn:Found.
  - apply coeff_member; [exact I|exact (nth_error_In _ _ At)].
  - rewrite nth_insert_at in At by apply below_count_le. injection At as <-.
    now apply absent_coeff.
Qed.

Lemma final_coefficient : forall R prefix v y tail x,
  increasing R -> increasing (prefix ++ (v,y) :: tail) ->
  nth_error (opened_rows (subtract_rows prefix R) v) (below_count v (subtract_rows prefix R)) = Some (v,x) ->
  coeff (subtract_rows (prefix ++ (v,y) :: tail) R) v = (x-y)%Z.
Proof.
  intros R prefix v y tail x I Donor X.
  rewrite coeff_subtract_rows, (coeff_member _ _ y Donor) by (apply in_or_app; right; now left).
  pose proof (opened_coeff _ _ _ (increasing_subtract_rows prefix R I) X) as Old.
  rewrite coeff_subtract_rows in Old.
  assert (Absent : coeff prefix v = 0%Z).
  { clear Old X. induction prefix as [|[k z] pre IH]; [apply coeff_nil|].
    apply StronglySorted_inv in Donor as [S F].
    apply Forall_forall with (x := (v,y)) in F; [|apply in_or_app; right; now left].
    cbn [fst] in F. rewrite coeff_cons. cbn [fst]. rewrite (proj2 (Nat.eqb_neq k v)) by lia.
    rewrite IH by assumption. lia. }
  lia.
Qed.

Theorem overflow_excludes_result : forall E a c b d h u R D steps s w x y how,
  increasing R -> increasing D ->
  walk_result E a c b d h u R D steps s w how ->
  after_constant x y how = Overflow ->
  ~ (rows_fit (subtract_rows D R) /\ fits_wide (x-y)).
Proof.
  intros E a c b d h u R D steps s w x y [| |e] I J Post Stop [Fit W]; [| |discriminate].
  - cbn [after_constant] in Stop. rewrite (proj2 (wide_in_kind _) W) in Stop. discriminate.
  - destruct Post as (pre & v & z & tail & -> & _ & _ & f & g & t & _ & old & At & Bad & _).
    pose proof (coeff_fits _ v (increasing_subtract_rows _ _ I) Fit) as Bound.
    rewrite (final_coefficient _ _ _ _ _ _ I J At) in Bound.
    rewrite (proj2 (wide_in_kind _) Bound) in Bad. discriminate.
Qed.

From Stdlib Require Import String.
Local Open Scope string_scope.
Definition builder_subtract E lhs rhs :=
  kernel E (ltac:(function_number "kernel/src/linear.cpp" "Builder::subtract" 0%nat)) [lhs;rhs].

(* No success premise about the projection or its allocator. The
   interpreter and the projection can make different requests. *)
Theorem builder_difference : forall E a c b d h u R D steps s w x y how P Q
    F lhs rhs M n,
  expr_equiv R x P -> expr_equiv D y Q ->
  rows_fit R -> rows_fit D -> fits_wide x -> fits_wide y ->
  walk_result E a c b d h u R D steps s w how ->
  below n M -> gives M lhs (enc_expression R x) -> gives M rhs (enc_expression D y) ->
  pure (builder_subtract F lhs rhs) M n
    (expects (RClass C_Expression) (fun e => enc_expression (fst e) (snd e))
      (fun e => expr_equiv (fst e) (snd e) (esub P Q) /\
        ((after_constant x y how = Continue /\
          exists f g t, term_pair E f a c b d g h t u s w /\
            rows t = enc_terms (fst e) /\ snd e = (x-y)%Z) \/
         exists err, how = Failed err /\ only_allocation err))) only_allocation.
Proof.
  intros E a c b d h u R D steps s w x y how P Q F lhs rhs M n L Rhs FR FD X Y Post B Left Right.
  eapply wp_pure; [exact (subtract_spec F lhs rhs R x D y M n B Left Right FR (proj1 L) X FD (proj1 Rhs) Y)| |].
  2: intros m e Le Fail; exact (conj eq_refl (conj Le Fail)).
  intros m r Le Verdict. split; [reflexivity|]. split; [exact Le|].
  destruct Verdict as [[obj [Ret [Terms [Constant [_ [Fit Bound]]]]]]|Error]; [|now right].
  left. exists obj. split; [exact Ret|]. rewrite Terms, Constant in *.
  split; [exact (equiv_subtract _ _ _ _ _ _ L Rhs)|].
  pose proof (overflow_excludes_result _ _ _ _ _ _ _ _ _ _ _ _ x y _ (proj1 L) (proj1 Rhs) Post) as No.
  destruct how.
  - left. split.
    + cbn [after_constant]. rewrite (proj2 (wide_in_kind _) Bound). reflexivity.
    + destruct Post as (_ & _ & f & g & t & Pair & Output & _). exists f,g,t. auto.
  - exfalso. apply (No eq_refl). auto.
  - destruct Post as (? & ? & ? & ? & _ & _ & Kind & _). right. eexists. auto.
Qed.

Local Close Scope string_scope.
Local Open Scope nat_scope.
From CppL Require Import LinearCanonical.

(* The ordering facts follow from the two live tables. *)
Lemma live_increasing : forall M a t R,
  table_holds index_domain index_less M a t -> rows t = enc_terms R -> increasing R.
Proof.
  intros M a t R T Rows.
  pose proof (sorted_strongly _ _ _ _ index_order (table_keys _ _ _ _ _ T)
    (table_sorted _ _ _ _ _ T)) as Sorted.
  rewrite Rows in Sorted. clear Rows T. induction R as [|[k x] tail IH]; [constructor|].
  cbn [enc_terms map] in Sorted. apply StronglySorted_inv in Sorted as [Rest Keys].
  constructor; [exact (IH Rest)|]. apply Forall_forall. intros [v y] InTail.
  rewrite Forall_map in Keys. apply Forall_forall with (x := (v,y)) in Keys; [|exact InTail].
  cbn [NativeKernelOrderedTable.before index_less fst snd] in Keys. apply Z.ltb_lt in Keys.
  cbn [fst]. lia.
Qed.

Lemma equivalent_values : forall R x P, expr_equiv R x P ->
  forall valuation, eval_e valuation (mkE R x) = eval_e valuation P.
Proof.
  intros R x P [Inc [Coeffs ->]] valuation. unfold eval_e. cbn [eterms econst].
  rewrite <- (linear_canon valuation R), <- (linear_canon valuation (eterms P)).
  rewrite <- (canon_of_totals R R Inc ltac:(auto)), <- (canon_of_totals R _ Inc Coeffs).
  reflexivity.
Qed.

Theorem difference_value : forall R D x y, increasing R -> increasing D ->
  forall valuation, eval_e valuation (mkE (subtract_rows D R) (x-y)) =
    (eval_e valuation (mkE R x) - eval_e valuation (mkE D y))%Z.
Proof.
  intros R D x y I J valuation. rewrite <- eval_esub.
  apply equivalent_values, equiv_subtract; repeat split; auto.
Qed.

(* Same input expressions, arbitrary platforms and arbitrary proposals.
   A successful captured call agrees on the coefficients and constant
   unless the table traversal itself encountered an allocation error. *)
Theorem subtract_composed : forall E address f a c b d g h t u M n V m R D x y,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> rows_fit R ->
  rows u = enc_terms D -> rows_fit D -> fits_wide x -> fits_wide y ->
  exists steps pre view how s w,
    intervals m n steps /\ Forall (routed (replay_policy E steps)) steps /\
    (exists k, n <= k /\ sourced E address a c b d h u 0 (State M k) (State V m) steps) /\
    walk_result E a c b d h u R D steps pre view how /\
    ends (complete_terms E x y (release_terms a) (source_loop E a b steps)) (State M n)
      (exit_at s (after_constant x y how)) /\
    ends (complete_terms E x y (free_cell c) (checker_loop E (replay_policy E steps) c d h))
      (State V m) (exit_at w (after_constant x y how)) /\
    exits E a c b d h u R D x y s w (after_constant x y how) /\
    (forall valuation, eval_e valuation (mkE (subtract_rows D R) (x-y)) =
      (eval_e valuation (mkE R x) - eval_e valuation (mkE D y))%Z) /\
    forall F lhs rhs H k,
      below k H -> gives H lhs (enc_expression R x) -> gives H rhs (enc_expression D y) ->
      pure (builder_subtract F lhs rhs) H k
        (expects (RClass C_Expression) (fun e => enc_expression (fst e) (snd e))
          (fun e => expr_equiv (fst e) (snd e) (esub (mkE R x) (mkE D y)) /\
            ((after_constant x y how = Continue /\
              exists f' g' t', term_pair E f' a c b d g' h t' u pre view /\
                rows t' = enc_terms (fst e) /\ snd e = (x-y)%Z) \/
             exists err, how = Failed err /\ only_allocation err))) only_allocation.
Proof.
  intros E address f a c b d g h t u M n V m R D x y Pair BV Rows Fit Donor Good X Y.
  pose proof Pair as [_ [_ [_ [[T _ _ _] [U _ _ _]]]]].
  pose proof (live_increasing _ _ _ _ T Rows) as I.
  pose proof (live_increasing _ _ _ _ U Donor) as J.
  destruct (subtract_exits E address _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair BV Rows I Fit Donor Good X Y)
    as (steps & pre & view & how & s & w & Times & Policy & Src & Walk & Left & Right & Post).
  exists steps,pre,view,how,s,w.
  split; [exact Times|]. split; [exact Policy|]. split; [exact Src|]. split; [exact Walk|].
  split; [exact Left|]. split; [exact Right|]. split; [exact Post|].
  split; [exact (difference_value R D x y I J)|].
  intros F lhs rhs H k B L RightH.
  eapply builder_difference; [| |exact Fit|exact Good|exact X|exact Y|exact Walk|exact B|exact L|exact RightH].
  all: repeat split; auto.
Qed.
