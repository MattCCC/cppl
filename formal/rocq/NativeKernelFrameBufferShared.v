(* Several live FrameBuffers in the same source heap and several vectors
   in the same checker heap. The receivers may have different element types.
   Their array addresses are recovered from the current heap after each call. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Record description := Buffer {
  vector_cell : nat;
  element_type : rty;
  elements : list value;
  space : nat
}.
Definition buffers := nat -> option description.
Definition represents E s u a b :=
  buffer_rep E (element_type b) a (vector_cell b) s u (elements b) (space b).

Definition together E s u (bs : buffers) :=
  (forall a b, bs a = Some b -> represents E s u a b) /\
  (forall a b i j, bs a = Some b -> bs i = Some j -> a <> i ->
    vector_cell b <> vector_cell j /\ separate (memory s) a i).

Definition replace_buffer (bs : buffers) a b : buffers :=
  fun i => if Nat.eq_dec i a then Some b else bs i.

Lemma other_buffer : forall E M n V m bs a b N p W l,
  together E (State M n) (State V m) bs -> bs a = Some b ->
  confined M n a N -> (forall z, z <> vector_cell b -> lookup z W = lookup z V) ->
  forall i j, bs i = Some j -> a <> i ->
    represents E (State N p) (State W l) i j /\
    (forall d, points N i d -> points M i d).
Proof.
  intros E M n V m bs a b N p W l [Rep Sep] A C Keep i j I Ne.
  destruct (Rep _ _ A) as [_ [[x H] _]]. destruct (Rep _ _ I) as [Fit [[y K] [g L]]].
  destruct (Sep _ _ _ _ A I Ne) as [D S]. cbn [memory] in H, K, L, S.
  pose proof (untouched _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H C Ne S K) as T.
  split.
  - split; [exact Fit|]. split; [now exists y|]. exists g.
    cbn [memory]. rewrite Keep by congruence. exact L.
  - intros d P. rewrite <- (points_unique _ _ _ _ (owner _ _ _ _ _ _ _ T) P).
    eapply owner; exact K.
Qed.

Lemma shared_update : forall E M n V m bs a b N p W l ys size,
  below n M -> together E (State M n) (State V m) bs -> bs a = Some b ->
  buffer_rep E (element_type b) a (vector_cell b) (State N p) (State W l) ys size ->
  confined M n a N -> (forall z, z <> vector_cell b -> lookup z W = lookup z V) ->
  together E (State N p) (State W l)
    (replace_buffer bs a (Buffer (vector_cell b) (element_type b) ys size)).
Proof.
  intros E M n V m bs a b N p W l ys size B All A New C Keep.
  pose proof (other_buffer E M n V m bs a b N p W l All A C Keep) as Other.
  destruct All as [Rep Sep].
  assert (Away : forall i j, bs i = Some j -> a <> i ->
    vector_cell b <> vector_cell j /\ separate N a i).
  { intros i j I Ne. destruct (Sep _ _ _ _ A I Ne) as [D S]. split; [exact D|].
    destruct (Rep _ _ I) as [_ [[y K] _]]. destruct (Rep _ _ A) as [_ [[x H] _]].
    eapply separate_kept; [exact B|exact C|exact S|exact K|].
    eapply untouched; [exact H|exact C|exact Ne|exact S|exact K]. }
  unfold together, replace_buffer. split.
  - intros i j. destruct (Nat.eq_dec i a) as [->|Ne].
    + intros Eq. injection Eq as <-. exact New.
    + intros I. exact (proj1 (Other i j I (not_eq_sym Ne))).
  - intros i j k h. destruct (Nat.eq_dec i a) as [->|L], (Nat.eq_dec k a) as [->|R];
      intros I K Ne; [contradiction| | |].
    + injection I as <-. exact (Away _ _ K Ne).
    + injection K as <-. destruct (Away _ _ I (not_eq_sym Ne)) as [D S].
      split; [exact (not_eq_sym D)|now apply separate_swap].
    + destruct (Sep _ _ _ _ I K Ne) as [D S]. split; [exact D|].
      intros z P Q. apply (S z).
      * exact (proj2 (Other _ _ I (not_eq_sym L)) _ P).
      * exact (proj2 (Other _ _ K (not_eq_sym R)) _ Q).
Qed.

(* Each command names the actual source object and checker cell. The
   precondition checks these identities against the live objects. *)
Record command := CallBuffer {
  receiver : nat;
  counterpart : nat;
  kind : rty;
  action : edit
}.
Definition source_call E c := source_edit E (kind c) (receiver c) (action c).
Definition checker_call E f c := checker_edit E f (counterpart c) (action c).

Inductive dispatch (bs : buffers) : command -> buffers -> Prop :=
| issue a b op ys size : bs a = Some b -> changes (elements b) (space b) op ys size ->
    dispatch bs (CallBuffer a (vector_cell b) (element_type b) op)
      (replace_buffer bs a (Buffer (vector_cell b) (element_type b) ys size)).

Definition outside (bs : buffers) z :=
  forall a b, bs a = Some b -> z <> vector_cell b.

Definition preserved bs V W :=
  forall z, outside bs z -> lookup z W = lookup z V.

Lemma same_outside : forall bs c ds,
  dispatch bs c ds -> forall z, outside bs z -> outside ds z.
Proof.
  intros bs c ds [a b op ys size A Step] z Z i j.
  unfold replace_buffer. destruct (Nat.eq_dec i a).
  - intros Eq. injection Eq as <-. exact (Z _ _ A).
  - exact (Z i j).
Qed.

Lemma preserve_next : forall bs c ds V W U,
  dispatch bs c ds -> preserved bs V W -> preserved ds W U -> preserved bs V U.
Proof.
  intros bs c ds V W U Step First Rest z Z.
  rewrite (Rest z (same_outside _ _ _ Step _ Z)). exact (First z Z).
Qed.

Theorem shared_step : forall E M n V m bs c ds,
  below n M -> together E (State M n) (State V m) bs -> dispatch bs c ds ->
  wp (source_call E c)
    (fun s r => r = RVal VUnit /\ below (next s) (memory s) /\
      exists es W, chronological n (next s) es /\ together E s (State W (m + length es)) ds /\
        preserved bs V W /\
        forall f, covers f m es -> wp (checker_call E f c)
          (fun u w => u = State W (m + length es) /\ w = r) (fun _ _ => False) (State V m))
    (failed E (counterpart c) M n V m (action c)) (State M n).
Proof.
  intros E M n V m bs c ds B Rep [a b op ys size A Step].
  eapply wp_mono; [exact (edit_step E _ M n a V m _ _ _ op ys size B (proj1 Rep a b A) Step)| |intros ? ? X; exact X].
  intros [N p] r [R [Bound [es [W [Order [Next [[C Keep] Check]]]]]]].
  split; [exact R|]. split; [exact Bound|]. exists es, W. split; [exact Order|].
  split; [exact (shared_update E M n V m bs a b N p W _ ys size B Rep A Next C Keep)|].
  split; [intros z Z; apply Keep; exact (Z _ _ A)|exact Check].
Qed.

Inductive interleaving : buffers -> list command -> buffers -> Prop :=
| finished bs : interleaving bs [] bs
| invoke bs c ds cs last : dispatch bs c ds -> interleaving ds cs last ->
    interleaving bs (c :: cs) last.

Definition success E bs cs last n V m s :=
  below (next s) (memory s) /\ exists events, chronological n (next s) events /\
    forall f, covers f m events ->
    wp (run_edits (checker_call E f) cs)
      (fun u _ => next u = m + length events /\ preserved bs V (memory u) /\ together E s u last)
      (fun _ _ => False) (State V m).

(* The failed call is legal for the actual prefix and the rest of the
   plan is legal for its intended result. Neither side executes that rest. *)
Definition stopped E bs cs last n V m s e :=
  below (next s) (memory s) /\
  exists prefix bad rest before after events,
    cs = prefix ++ bad :: rest /\ interleaving bs prefix before /\
    dispatch before bad after /\ interleaving after rest last /\ can_throw (action bad) /\
    0 < length events /\ chronological n (next s) events /\
    forall f, covers f m events ->
    wp (run_edits (checker_call E f) cs) (fun _ _ => False)
      (fun u d => next u = m + length events /\ same_allocation (Some e) (Some d) /\
        preserved bs V (memory u) /\ together E s u before) (State V m).

Theorem shared_history : forall E bs cs last,
  interleaving bs cs last -> forall M n V m,
  below n M -> together E (State M n) (State V m) bs ->
  wp (run_edits (source_call E) cs)
    (fun s _ => success E bs cs last n V m s)
    (stopped E bs cs last n V m) (State M n).
Proof.
  intros E bs cs last Path.
  induction Path as [bs|bs c ds cs last Step Path IH]; intros M n V m B Rep.
  - apply wp_ret. split; [exact B|]. exists []. split; [apply Nat.le_refl|].
    intros f _. apply wp_ret. rewrite Nat.add_0_r. split; [reflexivity|]. split; [intros z _; reflexivity|exact Rep].
  - cbn [run_edits]. apply wp_chain. eapply wp_mono;
      [exact (shared_step E M n V m bs c ds B Rep Step)| |].
    + intros [N p] v [_ [Bound [es [W [Order [Next [Keep Check]]]]]]].
      eapply wp_mono; [exact (IH N p W _ Bound Next)| |].
      * intros s u [Bs [fs [Time Run]]]. split; [exact Bs|].
        exists (es ++ fs). split; [eapply chronological_app; eauto|].
        intros f Cov. destruct (covers_app _ _ _ _ Cov) as [F Tail].
        apply wp_chain. eapply wp_mono; [exact (Check f F)| |intros ? ? []].
        intros z w [-> _]. rewrite length_app, Nat.add_assoc.
        eapply wp_mono; [exact (Run f Tail)| |intros ? ? []].
        intros u' _ [Eq [Rest R]]. split; [exact Eq|].
        split; [exact (preserve_next _ _ _ _ _ _ Step Keep Rest)|exact R].
      * intros s e [Bs [prefix [bad [rest [before [after [fs [Cut [Steps [Fault [Remain More]]]]]]]]]]].
        destruct More as [Throws [Count [Time Run]]]. split; [exact Bs|].
        exists (c :: prefix), bad, rest, before, after, (es ++ fs).
        split; [cbn; now rewrite Cut|]. split; [eapply invoke; eauto|].
        split; [exact Fault|]. split; [exact Remain|]. split; [exact Throws|].
        split; [rewrite length_app; lia|]. split; [eapply chronological_app; eauto|].
        intros f Cov. destruct (covers_app _ _ _ _ Cov) as [F Tail].
        apply wp_chain. eapply wp_mono; [exact (Check f F)| |intros ? ? []].
        intros z w [-> _]. rewrite length_app, Nat.add_assoc.
        eapply wp_mono; [exact (Run f Tail)|intros ? ? []|].
        intros u' d [Eq [D [Rest R]]]. split; [exact Eq|]. split; [exact D|].
        split; [exact (preserve_next _ _ _ _ _ _ Step Keep Rest)|exact R].
    + intros [N p] e [Throws [Same [events [Count [Time Check]]]]]. cbn [memory next] in Same, Time. subst N.
      pose proof (chronological_bounds _ _ _ Time) as Later.
      split; [eapply below_later; [exact B|exact Later]|].
      exists [], c, cs, bs, ds, events. split; [reflexivity|]. split; [constructor|].
      split; [exact Step|]. split; [exact Path|]. split; [exact Throws|].
      split; [exact Count|]. split; [exact Time|].
      intros f F. apply wp_chain. eapply wp_mono; [exact (Check f F)|intros ? ? []|].
      intros u d [-> D]. split; [reflexivity|]. split; [exact D|].
      split; [intros z _; reflexivity|exact Rep].
Qed.
