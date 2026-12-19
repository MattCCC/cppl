(* Range-based subtraction. The source cursor follows the captured
   successor, including its parent walk. The replay indexes the donor
   map. Never continue from a failed allocation or a false Wide result. *)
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
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule.
Import ListNotations.
Local Open Scope nat_scope.

Local Open Scope exec_scope.

Definition term_method E := table_run E (RInt (KU 32)) (RInt (KI 128)) natural_order.
Definition successor E z := term_method E tb_successor [RVal (VPtr (Some (at_cell z)))].

Fixpoint source_rows E a (steps : list trial) (cursor : option place) : exec bool :=
  match cursor, steps with
  | None, [] => ret true
  | Some p, step :: tail =>
      ok <- source_entry E (allocator step) a (root p) ;
      if ok then
        r <- successor E (root p) ;
        match r with
        | RVal (VPtr next) => source_rows E a tail next
        | _ => undefined
        end
      else ret false
  | _, _ => undefined
  end.

Fixpoint checker_rows E F c d h i count : exec bool :=
  match count with
  | 0 => ret true
  | S k => ok <- map_entry E F c d h i ;
           if ok then checker_rows E F c d h (S i) k else ret false
  end.

Definition clock_pair E f a c b d g h t u M n w :=
  term_pair E f a c b d g h t u (State M n) w.

Lemma later_pair : forall E f a c b d g h t u M n w n',
  clock_pair E f a c b d g h t u M n w -> n <= n' ->
  clock_pair E f a c b d g h t u M n' w.
Proof.
  intros E f a c b d g h t u M n w n' [A [B [L [[T N X V] [U _ Y W]]]]] Time.
  assert (Bound : below n' M) by (eapply below_le; [exact N|exact Time]).
  split; [exact A|]. split; [exact B|]. split; [exact L|].
  split; constructor; assumption.
Qed.

(* The length of the log locates a failure, even when keys repeat or
   the zero erased on this turn was inserted on the very same turn. *)
Definition walk_result E a c b d h u R work (steps : list trial) s w how :=
  match how with
  | Continue =>
      length steps = length work /\ below (next w) (memory w) /\
      exists f g t, term_pair E f a c b d g h t u s w /\
        rows t = enc_terms (subtract_rows work R) /\ rows_fit (subtract_rows work R)
  | _ =>
      exists prefix v y tail,
        work = prefix ++ (v,y) :: tail /\ length steps = S (length prefix) /\
        match how with
        | Failed e =>
            only_allocation e /\ has_key v (subtract_rows prefix R) = false /\
            below (next w) (memory w) /\
            exists f g t, term_pair E f a c b d g h t u s w /\
              rows t = enc_terms (subtract_rows prefix R) /\
              exists front A m j, steps = front ++ [Trial A (Some (m,j))] /\
                serves_node A j = Some e /\ next w = S m /\ j < next s
        | _ => after_entry E a c b d h u (subtract_rows prefix R) v y s w false
        end
  end.

Lemma extend_walk : forall E a c b d h u R v y work step steps s w how,
  walk_result E a c b d h u (subtract_row v y R) work steps s w how ->
  walk_result E a c b d h u R ((v,y) :: work) (step :: steps) s w how.
Proof.
  intros E a c b d h u R v y work step steps s w [| |e] Post.
  - destruct Post as [Size H]. split; [cbn [length]; now rewrite Size|exact H].
  - destruct Post as (prefix & k & x & tail & -> & Len & After).
    exists ((v,y)::prefix),k,x,tail. split; [reflexivity|]. split; [cbn [length]; now rewrite Len|exact After].
  - destruct Post as (prefix & k & x & tail & -> & Len & Kind & Miss & Bound & f & g & t &
      Pair & Rows & front & A & m & j & -> & End).
    exists ((v,y)::prefix),k,x,tail. split; [reflexivity|]. split; [cbn [length]; now rewrite Len|].
    split; [exact Kind|]. split; [exact Miss|]. split; [exact Bound|].
    exists f,g,t. split; [exact Pair|]. split; [exact Rows|]. exists (step::front),A,m,j. auto.
Qed.

(* Each source policy is calculated from the actual live pair before
   the operation. The captured successor supplies the next cursor. *)
Definition placement_strategy := list block -> nat -> Z.
Definition prior_strategy (address : nat -> Z) : placement_strategy := fun _ => address.
Definition next_address (choose : placement_strategy) f t u :=
  choose (map f (cells t ++ cells u)).

Fixpoint managed E (choose : placement_strategy) a c b d h u i s w (steps : list trial) : Prop :=
  match steps with
  | [] => nth_error (cells u) i = None
  | step :: tail =>
      exists f g t z,
        term_pair E f a c b d g h t u s w /\ nth_error (cells u) i = Some z /\
        allocator step = terms_policy E (next_address choose f t u) f t u /\
        match tail with
        | [] => True
        | _ => exists M n n' w',
            ends (source_entry E (allocator step) a z) s (Returned (State M n) true) /\
            ends (successor E z) (State M n)
              (Returned (State M n') (RVal (VPtr (option_map at_cell (nth_error (cells u) (S i)))))) /\
            managed E choose a c b d h u (S i) (State M n') w' tail
        end
  end.

Definition sourced E address a c b d h u i s w steps :=
  managed E (prior_strategy address) a c b d h u i s w steps.

Lemma advance_intervals : forall step tail m n s w n',
  advances m n s w (request_at step) -> next s <= n' ->
  intervals (next w) n' tail -> intervals m n (step :: tail).
Proof.
  intros [A [[i j]|]] tail m n s w n' Time Later Rest.
  all: cbn [advances request_at intervals] in *; destruct Time as [L R].
  - split; [lia|]. split; [lia|]. eapply earlier_intervals; [exact Rest|lia|lia].
  - eapply earlier_intervals; [exact Rest|lia|lia].
Qed.

(* No row request consumes either counter at which a later diagnostic
   starts. Hits advance both counters even though the log skips them. *)
Definition before_exit m n (step : trial) :=
  match request_at step with
  | Some (i,j) => i < m /\ j < n
  | None => True
  end.

Definition bounded_log m n k l steps :=
  m <= k /\ n <= l /\ Forall (before_exit k l) steps.

Lemma extend_log : forall step tail m n s w n' k l,
  advances m n s w (request_at step) -> next s <= n' ->
  bounded_log (next w) n' k l tail ->
  bounded_log m n k l (step :: tail).
Proof.
  intros step tail m n s w n' k l Time Later [M [N Rest]].
  unfold bounded_log.
  destruct (request_at step) as [[i j]|] eqn:Ev; cbn [advances] in Time.
  all: split; [lia|]; split; [lia|]; constructor; [unfold before_exit; rewrite Ev; auto; lia|exact Rest].
Qed.

Definition managed_walk E choose a c b d h u i R work s w :=
  exists steps s' w' how,
    intervals (next w) (next s) steps /\
    bounded_log (next w) (next s) (next w') (next s') steps /\
    managed E choose a c b d h u i s w steps /\
    ends (source_rows E a steps (option_map at_cell (nth_error (cells u) i))) s (exit_at s' how) /\
    (forall F, Forall (routed F) steps ->
       ends (checker_rows E F c d h i (length work)) w (exit_at w' how)) /\
    walk_result E a c b d h u R work steps s' w' how.

Definition walk E address := managed_walk E (prior_strategy address).

Lemma managed_rows : forall work E choose f a c b d g h t u M n V m i R,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> increasing R -> rows_fit R ->
  skipn i (rows u) = enc_terms work -> rows_fit work ->
  managed_walk E choose a c b d h u i R work (State M n) (State V m).
Proof.
  induction work as [|[v y] work IH]; intros E choose f a c b d g h t u M n V m i R Pair BV Rows Inc Fit Suffix Good.
  - assert (Last : nth_error (cells u) i = None).
    { apply nth_error_None. rewrite cells_length.
      pose proof (f_equal (@length _) Suffix) as Len. rewrite length_skipn, length_terms in Len.
      cbn [length] in Len. lia. }
    exists [],(State M n),(State V m),Continue. rewrite Last.
    split; [exact I|]. split; [repeat constructor|]. split; [exact Last|]. split; [exists 0; reflexivity|].
    split; [intros; exists 0; reflexivity|].
    split; [reflexivity|]. split; [exact BV|]. exists f,g,t. auto.
  - assert (Donor : nth_error (rows u) i = Some (V_index v,wide y)).
    { rewrite <- (Nat.add_0_r i), <- nth_error_skipn. rewrite Suffix. reflexivity. }
    assert (Rest : skipn (S i) (rows u) = enc_terms work).
    { replace (S i) with (1+i) by lia. rewrite <- skipn_skipn, Suffix. reflexivity. }
    destruct (nth_error (cells u) i) as [z|] eqn:C.
    2: { apply nth_error_None in C. rewrite cells_length in C.
         rewrite (proj2 (nth_error_None _ _) C) in Donor. discriminate. }
    destruct Good as [[Iv Y] Good].
    pose (A := terms_policy E (next_address choose f t u) f t u).
    destruct (run_entry E (next_address choose f t u) f a c b d g h t u M n V m R i z v y Pair BV Rows Inc Fit C Donor Iv Y)
      as (event & [M' n'] & [V' m'] & how & Time & Run & Replay & Exit & Error).
    pose (step := Trial A event).
    assert (Head : forall tail,
      (match tail with
       | [] => True
       | _ => exists n2,
           ends (source_entry E A a z) (State M n) (Returned (State M' n') true) /\
           ends (successor E z) (State M' n')
             (Returned (State M' n2) (RVal (VPtr (option_map at_cell (nth_error (cells u) (S i)))))) /\
           managed E choose a c b d h u (S i) (State M' n2) (State V' m') tail
       end) ->
      managed E choose a c b d h u i (State M n) (State V m) (step::tail)).
    { intros tail Tail. exists f,g,t,z. split; [exact Pair|]. split; [exact C|]. split; [reflexivity|].
      destruct tail; [exact I|]. destruct Tail as [k [X [Z W]]].
      exists M',n',k,(State V' m'). auto. }
    destruct how as [| |e].
    + destruct Exit as [Bound [f' [g' [t' [After [Rows' Fit']]]]]].
      pose proof After as [_ [_ [_ [_ [U B _ _]]]]].
      destruct (successor_clock E (RInt (KU 32)) (RInt (KI 128)) _ index_steady M' n' b u _ _ i z U B C)
        as [[[N n2] r| | |] [Next Post]]; try contradiction.
      destruct Post as [Mem [Later ->]]. cbn [memory next] in Mem, Later. subst N.
      destruct (IH E choose f' a c b d g' h t' u M' n2 V' m' (S i) (subtract_row v y R)
        (later_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ After Later) Bound Rows'
        (increasing_subtract_row _ _ _ Inc) Fit' Rest Good)
        as (steps & out & check & how & Times & Bounds & Src & Runs & Replays & Result).
      exists (step::steps),out,check,how.
      split; [eapply advance_intervals; [exact Time|exact Later|exact Times]|].
      split; [eapply extend_log; [exact Time|exact Later|exact Bounds]|].
      split; [apply Head; destruct steps; [exact I|exists n2; auto]|].
      split.
      * rewrite C. cbn [option_map source_rows root at_cell].
        eapply completed_chain; [exact Run|]. eapply completed_chain; [exact Next|exact Runs].
      * split; [|exact (extend_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Result)].
        intros F Policy. apply Forall_cons_iff in Policy as [Use Tail].
        cbn [checker_rows length]. eapply completed_chain; [exact (Replay F Use)|now apply Replays].
    + exists [step],(State M' n'),(State V' m'),Overflow.
      split; [eapply advance_intervals; [exact Time|apply Nat.le_refl|exact I]|].
      split; [eapply extend_log; [exact Time|apply Nat.le_refl|repeat constructor]|].
      split; [apply Head; exact I|]. split.
      * rewrite C. cbn [option_map source_rows root at_cell].
        eapply completed_chain; [exact Run|exists 0; reflexivity].
      * split.
        -- intros F Policy. cbn [length checker_rows].
           eapply completed_chain; [exact (Replay F (Forall_inv Policy))|exists 0; reflexivity].
        -- exists [],v,y,work. split; [reflexivity|]. split; [reflexivity|exact Exit].
    + destruct Error as [Keep [Eq [j [Ev Fail]]]].
      cbn [memory] in Keep. injection Eq as -> ->. subst M'.
      exists [step],(State M n'),(State V (S m)),(Failed e).
      split; [eapply advance_intervals; [exact Time|apply Nat.le_refl|exact I]|].
      split; [eapply extend_log; [exact Time|apply Nat.le_refl|repeat constructor]|].
      split; [apply Head; exact I|]. split.
      * rewrite C. cbn [option_map source_rows root at_cell]. eapply interrupted_chain. exact Run.
      * split.
        -- intros F Policy. cbn [length checker_rows]. eapply interrupted_chain. exact (Replay F (Forall_inv Policy)).
        -- exists [],v,y,work. split; [reflexivity|]. split; [reflexivity|].
           destruct Exit as [Storage Miss]. split; [exact Storage|]. split; [exact Miss|].
           split; [eapply below_le; [exact BV|cbn; lia]|].
           rewrite Ev in Time. cbn [advances next] in Time.
           exists f,g,t. split.
           ++ destruct Pair as [AB [CD [L [[T B X Map] [U _ Y' Right]]]]].
              assert (B' : below n' M) by (eapply below_le; [exact B|cbn [next]; lia]).
              split; [exact AB|]. split; [exact CD|]. split; [exact L|]. split; constructor; assumption.
           ++ split; [exact Rows|]. exists [],A,m,j. unfold step. rewrite Ev. repeat split; auto; cbn; lia.
Qed.

Lemma rows_walk : forall work E address f a c b d g h t u M n V m i R,
  term_pair E f a c b d g h t u (State M n) (State V m) ->
  below m V -> rows t = enc_terms R -> increasing R -> rows_fit R ->
  skipn i (rows u) = enc_terms work -> rows_fit work ->
  walk E address a c b d h u i R work (State M n) (State V m).
Proof. intros work E address. exact (managed_rows work E (prior_strategy address)). Qed.
