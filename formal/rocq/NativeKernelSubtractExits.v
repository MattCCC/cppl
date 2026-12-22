(* The terms and the two scalar fields are separate projections of
   Expression. Materialize the two Wide fields only after the row loop.
   The final subtraction has no row allocation. On any non-success
   destroy the current local terms, never the caller's donor. *)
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
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop.
Import ListNotations.
Local Open Scope nat_scope.

Local Open Scope exec_scope.

Definition last_difference E x y : exec bool :=
  with_cell (wide x) (fun into =>
    with_cell (wide y) (fun rhs =>
      value <- read_wide rhs ;
      r <- run_subtract E into value ;
      match r with RVal (VInt KBool b) => ret (negb (Z.eqb b 0)) | _ => undefined end)).

Lemma last_difference_exact : forall E x y M n,
  below n M -> fits_wide y ->
  ends (last_difference E x y) (State M n)
    (Returned (State M (S (S (S (S n))))) (in_kind (KI 128) (x-y))).
Proof.
  intros E x y M n B Y.
  pose (H := (S n,Cell 0 (wide y)) :: (n,Cell 0 (wide x)) :: M).
  pose (N := (S n,Cell 0 (wide y)) :: (n,Cell 0 (wide (convert (KI 128) (x-y)))) :: M).
  assert (BH : below (S (S n)) H) by
    (apply below_cons; [apply below_cons; [eapply below_le; [exact B|lia]|lia]|lia]).
  assert (F : fetch H (at_cell n) = Some (wide x)).
  { unfold H. rewrite fetch_cons_other by (cbn; lia). exact (fetch_cell _ _ _ _ (lookup_cons_eq _ _ _)). }
  assert (A : assign false H (at_cell n) (wide (convert (KI 128) (x-y))) = Some N).
  { apply assign_there; [cbn; lia|apply assign_cell_here]. }
  destruct (subtract_reference E H _ _ x y N (proj2 (wide_in_kind _) Y) BH F A)
    as [[t r| | |] [[k Run] Post]]; try contradiction.
  destruct Post as [-> ->].
  pose proof (loaded_wide (State H (S (S n))) (at_cell (S n)) y
    (fetch_cell _ _ _ _ (lookup_cons_eq _ _ _))) as Read.
  destruct Read as [j Load]. exists (j+k). intros d Enough.
  unfold last_difference, with_cell, chain. cbn [memory next].
  unfold H in Load, Run. rewrite Load, Run by lia.
  unfold N, release, ret. destruct (in_kind (KI 128) (x-y));
    cbn [memory next VBool Z.b2z Z.eqb negb]; rewrite Nat.eqb_refl; cbn [memory next]; rewrite Nat.eqb_refl; reflexivity.
Qed.

Definition after_constant x y how :=
  match how with
  | Continue => if in_kind (KI 128) (x-y) then Continue else Overflow
  | _ => how
  end.

Definition finish_terms E x y (body : exec bool) :=
  ok <- body ; if ok then last_difference E x y else ret false.

Definition complete_terms E x y cleanup body :=
  discard_on_error cleanup (finish_terms E x y body).

Definition after_clock how n :=
  match how with Continue => S (S (S (S n))) | _ => n end.

Lemma final_field : forall E x y body initial M n how,
  below n M -> fits_wide y ->
  ends body initial (exit_at (State M n) how) ->
  ends (finish_terms E x y body) initial
    (exit_at (State M (after_clock how n)) (after_constant x y how)).
Proof.
  intros E x y body initial M n [| |e] B Y Run.
  - eapply completed_chain; [exact Run|].
    pose proof (last_difference_exact E x y M n B Y) as Done.
    cbn [after_clock after_constant]. destruct (in_kind (KI 128) (x-y)); exact Done.
  - eapply completed_chain; [exact Run|exists 0; reflexivity].
  - eapply interrupted_chain. exact Run.
Qed.

Lemma kept_result : forall body cleanup s t,
  ends body s (Returned t true) ->
  ends (discard_on_error cleanup body) s (Returned t true).
Proof.
  intros body cleanup s t [k Run]. exists k. intros d H.
  unfold discard_on_error, unwinding, chain. rewrite Run by lia. reflexivity.
Qed.

Definition exits E a c b d h u R D x y (s w : state) how :=
  match how with
  | Continue =>
      fits_wide (x-y) /\ rows_fit (subtract_rows D R) /\
      exists f g t, term_pair E f a c b d g h t u s w /\ rows t = enc_terms (subtract_rows D R)
  | _ =>
      table_holds index_domain index_less (memory s) b u /\
      lookup d (memory w) = Some (Cell h (VMap None (RInt (KU 32)) (RInt (KI 128)) (rows u))) /\
      match how with Failed e => only_allocation e | _ => True end
  end.

Theorem subtract_exits : forall E address f a c b d g h t u M n V m R D x y,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> increasing R -> rows_fit R ->
  rows u = enc_terms D -> rows_fit D -> fits_wide x -> fits_wide y ->
  exists steps pre view how s w,
    intervals m n steps /\ Forall (routed (replay_policy E steps)) steps /\
    (exists k, n <= k /\ sourced E address a c b d h u 0 (State M k) (State V m) steps) /\
    walk_result E a c b d h u R D steps pre view how /\
    ends (complete_terms E x y (release_terms a) (source_loop E a b steps)) (State M n)
      (exit_at s (after_constant x y how)) /\
    ends (complete_terms E x y (free_cell c) (checker_loop E (replay_policy E steps) c d h))
      (State V m) (exit_at w (after_constant x y how)) /\
    exits E a c b d h u R D x y s w (after_constant x y how).
Proof.
  intros E address f a c b d g h t u M n V m R D x y Pair BV Rows Inc Fit Donor Good X Y.
  destruct (subtract_loop E address _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pair BV Rows Inc Fit Donor Good)
    as (steps & [N j] & [W k] & how & Times & Policy & Src & Left & Right & Post).
  exists steps,(State N j),(State W k),how.
  destruct (failed_pair _ _ _ _ _ _ _ _ _ _ _ _ _ Post) as (p & r & last & Final).
  pose proof Final as [_ [_ [_ [[T B _ _] _]]]].
  assert (BW : below k W).
  { destruct how.
    - exact (proj1 (proj2 Post)).
    - destruct Post as (? & ? & ? & ? & _ & _ & Bound & _). exact Bound.
    - destruct Post as (? & ? & ? & ? & _ & _ & _ & _ & Bound & _). exact Bound. }
  pose proof (final_field E x y _ _ N j how B Y Left) as LS.
  pose proof (final_field E x y _ _ W k how BW Y Right) as RS.
  assert (Later : term_pair E p a c b d r h last u
    (State N (after_clock how j)) (State W (after_clock how k))).
  { destruct how; [apply paired_advance, paired_advance, paired_advance, paired_advance| |]; exact Final. }
  destruct (after_constant x y how) as [| |e] eqn:Decision.
  { destruct how; try discriminate. cbn [after_constant] in Decision.
    destruct (in_kind (KI 128) (x-y)) eqn:Ok; [|discriminate].
    exists (State N (after_clock Continue j)),(State W (after_clock Continue k)).
    split; [exact Times|]. split; [exact Policy|]. split; [exact Src|]. split; [exact Post|].
    split; [now apply kept_result|]. split; [now apply kept_result|].
    destruct Post as (_ & _ & f' & g' & t' & P & Output & Fit').
    split; [now apply wide_in_kind|]. split; [exact Fit'|].
    exists f',g',t'. split; [apply paired_advance, paired_advance, paired_advance, paired_advance; exact P|exact Output]. }
  all: destruct (release_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ Later) as (Clean & Free & Kept & Map & _).
  all: exists (State (drop a (dropped last N)) (after_clock how j)),(State (drop c W) (after_clock how k)).
  all: split; [exact Times|]; split; [exact Policy|]; split; [exact Src|]; split; [exact Post|].
  all: split; [eapply clean_exit; [discriminate|exact LS|exact Clean]|].
  all: split; [eapply clean_exit; [discriminate|exact RS|exact Free]|].
  all: split; [exact Kept|]; split; [exact Map|].
  - exact I.
  - destruct how; cbn [after_constant] in Decision; try discriminate.
    + destruct (in_kind (KI 128) (x-y)); discriminate.
    + injection Decision as ->. destruct Post as (? & ? & ? & ? & _ & _ & Kind & _). exact Kind.
Qed.
