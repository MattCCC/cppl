(* An implicit move at the caller's place. The source machine marks
   the object moved from. The written constructor leaves an empty
   object with no ownership. The original owner is the result. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxOperands NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLent NativeKernelLentPlaces NativeKernelLentCalls
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableLogic NativeUnrTableNames NativeUnrSpecialLibrary NativeUnrSpecialSource
  NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialStores NativeUnrSpecialCode
  NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialContext
  NativeUnrSpecialAcceptanceStorage NativeUnrSpecialAcceptance.
From CppL Require NativeObligations NativeKernelDefine NativeUnrMachine NativeUnrLibrary
  NativeUnrLentMachine NativeUnrContextPlace.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition moved_at s p v M :=
  assign false (memory s) p (moved_from v) = Some M /\ fetch M p = Some (moved_from v) /\
  (forall q, NativeObligations.apart q p -> fetch M q = fetch (memory s) q) /\
  forall E enter open k K, A.comes E enter open
    (A.Running (L.obtain (RMove p) k) K s)
    (A.Running (k v) K (State M (next s))).

Lemma obtain_at : forall s p v, fetch (memory s) p = Some v ->
  proper v = true -> is_scalar v = false -> (forall x y, v <> VPair x y) -> exists M, moved_at s p v M.
Proof.
  intros s p v F Ok Scalar Pair.
  destruct (NativeKernelDefine.assign_some false _ _ _ (moved_from v) F Pair) as [c As].
  eexists. split; [exact As|]. split; [exact (written_place _ _ _ _ _ F Pair As)|].
  split; [intros q; exact (apart_reads_as_before _ _ _ q _ As)|].
  intros E enter open k K. eapply A.comes_step with (e := Action Access)
    (y := A.Running (A.Write false p (moved_from v) (k v)) K s).
  - intros pick. cbn [A.step A.perform L.obtain L.load L.sequel]. rewrite F, Scalar.
    destruct v; try discriminate Ok; reflexivity.
  - eapply A.comes_one. intros pick. cbn [A.step A.perform].
    rewrite As. reflexivity.
Qed.

(* Used for both a bare Acceptance and the active expected arm. No fresh
   address, top-level cell or separate ownership premise for the source. *)
Theorem acceptance_transfer : forall s q P r b wrapper p h where_ points cells E batch,
  let v := wrapped wrapper (payload P r b) in
  let w := wrapped wrapper (C.acceptance_object p r b) in
  fetch (memory s) q = Some v -> settled_at h (Raw where_) w ->
  stands points (memory (blocks h)) v w cells ->
  exists M, moved_at s q v M /\
    twp E kernel_special (moving batch (Raw where_)) h (delivered points h where_ v w cells wrapper).
Proof.
  intros s q P r b wrapper p h l points cells E batch v w F S Rep.
  destruct (obtain_at _ _ _ F ltac:(destruct wrapper; reflexivity)
    ltac:(destruct wrapper; reflexivity) ltac:(destruct wrapper; discriminate)) as [M Get].
  exists M. split; [exact Get|exact (acceptance_obtained E batch h l P p r b wrapper points cells S Rep)].
Qed.

Definition lent_store h v :=
  HStore (with_loan (client h) v) (autos h) (blocks h) (operation h) (asked h).

Lemma context_transferred : forall E batch h ds r,
  let v := enc_context ds r in
  let q := at_cell (next (client h)) in
  twp E kernel_special (moving batch (Raw q)) (lent_store h v) (fun ns t x =>
    ns = [] /\ x = Normal v /\ blocks t = blocks h /\
    next (client t) = S (next (client h)) /\
    exists g, memory (client t) =
      (next (client h), Cell g (enc_context [] None)) :: memory (client h)).
Proof.
  intros E batch h ds r v q.
  pose proof (inline_stands _ (inline_context ds r) eq (memory (blocks h))) as Rep.
  assert (S : settled_at (lent_store h v) (Raw q) v) by (apply (raw_cell _ _ 0); apply lookup_cons_eq).
  unfold moving. cbn [NativeUnrSpecialLibrary.obtain].
  eapply twp_have; [exact S|reflexivity|].
  pose proof (lies_takeable _ _ _ _ _ (stands_lies _ _ _ _ _ Rep) eq_refl) as Tk.
  eapply twp_mono; [exact (take_does E v Tk _ _ S)|].
  intros ns t x (-> & -> & Ls).
  split; [reflexivity|]. split; [reflexivity|].
  pose proof (proj1 (proj2 (proj2 (leaves_clocks _ _ _ _ Ls)))) as Time.
  destruct Ls as (n & k & y & Put & ->).
  destruct (putting_some _ _ _ _ _ Put) as (M & R & ->).
  split; [reflexivity|]. split; [exact Time|].
  change (rewritten n q (enc_context [] None) (memory (with_loan (client h) v)) = Some M) in R.
  rewrite (rewritten_intro n q _ _ 0 v (enc_context [] None) (loan_there (client h) v) eq_refl eq_refl) in R.
  injection R as <-. exists (n + 0). cbn [q with_loan at_cell root memory with_heap later kind client].
  apply update_cons_eq.
Qed.

Definition returned_empty beyond s p f v t :=
  exists name M,
    fetch M p = Some (under name (enc_context [] None)) /\
    ((name = f /\ M = memory s /\ v = under f (enc_context [] None)) \/
      (name = renewed beyond f /\
       NativeUnrContextPlace.retained (memory s) M p f (under name (enc_context [] None)))) /\
    forall E enter open k K, A.comes E enter open
      (A.Running (NativeUnrLentMachine.restore beyond p f v (at_cell (next s))
          (fun g => A.Leave (k g))) (A.Automatic (next s) :: K) t)
      (A.Running (k name) K (State M (S (next s)))).

Lemma return_empty : forall beyond s p f ds r t g,
  let v := under f (enc_context ds r) in
  below (next s) (memory s) -> fetch (memory s) p = Some v -> kept_under v = Some f ->
  next t = S (next s) -> memory t = (next s, Cell g (enc_context [] None)) :: memory s ->
  returned_empty beyond s p f v t.
Proof.
  intros beyond s p f ds r t g v B F K N T.
  assert (Exit : forall M u, give_back beyond p f v (at_cell (next s)) 0 t =
    Some (Returned (State ((next s, Cell g (enc_context [] None)) :: M) (next t)) u) ->
    forall E enter open k stack, A.comes E enter open
      (A.Running (NativeUnrLentMachine.restore beyond p f v (at_cell (next s))
          (fun a => A.Leave (k a))) (A.Automatic (next s) :: stack) t)
      (A.Running (k u) stack (State M (S (next s))))).
  { intros M u Back E enter open k stack.
    pose proof (NativeUnrLentMachine.restored E enter open 0 beyond p f v (at_cell (next s)) t) as Step.
    rewrite Back in Step. eapply A.comes_trans; [exact (Step (fun a => A.Leave (k a)) _)|].
    eapply A.comes_one. intros pick. cbn [A.step A.perform release memory next]. rewrite Nat.eqb_refl, N. reflexivity. }
  destruct (Nat.eqb g 0 && value_same (enc_context [] None) (under F_definitions v)) eqn:Same.
  - exists f, (memory s). apply andb_true_iff in Same as [Zero Same]. apply value_same_iff in Same.
    assert (Empty : v = under f (enc_context [] None)) by (rewrite Same; reflexivity).
    split; [now rewrite <- Empty|]. split; [left; auto|].
    apply Exit. unfold give_back. rewrite T. cbn [root at_cell lookup]. rewrite Nat.eqb_refl.
    cbn [generation contents]. rewrite Zero, (proj2 (value_same_iff _ _) Same).
    destruct t as [M n]. cbn [memory] in T. subst M. reflexivity.
  - set (w := under (renewed beyond f) (enc_context [] None)).
    destruct (NativeKernelDefine.assign_some false _ _ _ w F ltac:(discriminate)) as [c As].
    exists (renewed beyond f), (update (root p) c (memory s)).
    split; [exact (written_place _ _ _ _ _ F ltac:(discriminate) As)|].
    split; [right; split; [reflexivity|exact (NativeUnrContextPlace.grow_retains beyond _ _ _ _ _ (enc_context [] None) F K eq_refl As)]|].
    apply Exit. eapply object_back; [exact (Nat.lt_neq _ _ (fetch_root _ _ _ _ F B))|exact T| |exact As].
    destruct (Nat.eq_dec g 0) as [->|Ne]; [right|now left]. intro Eq.
    rewrite (proj2 (value_same_iff _ _) Eq) in Same. discriminate.
Qed.

Theorem context_transfer : forall beyond h p f ds r,
  let s := client h in let v := under f (enc_context ds r) in
  below (next s) (memory s) -> fetch (memory s) p = Some v -> kept_under v = Some f ->
  exists M, moved_at s p v M /\ first_named (RVal v) = RVal (enc_context ds r) /\
    forall E batch, twp E kernel_special (moving batch (Raw (at_cell (next s))))
      (lent_store h v) (fun ns t x =>
        ns = [] /\ x = Normal (enc_context ds r) /\ blocks t = blocks h /\
        (forall points, stands points (memory (blocks t)) (moved_from v) (enc_context [] None) []) /\
        returned_empty beyond s p f v (client t)).
Proof.
  intros beyond h p f ds r s v B F K.
  destruct (obtain_at _ _ _ F eq_refl eq_refl ltac:(discriminate)) as [M Get].
  exists M. split; [exact Get|]. split; [unfold first_named; rewrite K; reflexivity|].
  intros E batch. eapply twp_mono; [exact (context_transferred E batch h ds r)|].
  intros ns t x (-> & -> & Bl & N & g & Lc).
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Bl|]. split.
  - intro points. exact (left_goal_holds _ _ _ _ _
      (inline_stands _ (inline_context ds r) points (memory (blocks h))) eq_refl _).
  - exact (return_empty beyond s p f ds r (client t) g B F K N Lc).
Qed.
