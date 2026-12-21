(* The next invocation starts at the exit clock, including after an
   exception. The argument references are reused without a caller edit.
   Every step can choose a fresh allocation policy and evaluation plan. *)
From Stdlib Require Import List Arith Bool.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelEncoding KernelEntry NativeObligations
  NativeKernelRepresentation NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelCallerLifetime NativeKernelArgumentOwners NativeKernelMemoryEntry
  NativeKernelUniversalPublication NativeKernelFrameBufferHistory
  NativeKernelAllocationReplay NativeKernelStackGuards NativeKernelPublicStack
  NativeKernelStackFamily NativeKernelStackExecution NativeKernelInputIdentity
  NativeKernelInputPublication NativeKernelPublicationEntry.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque public_entry execute_from_bytes.

Definition retry c s f :=
  Call (scheduled (machine c) f) (low_byte_first c) (depth c) s
    (definitions c) (revision c) (model_context c) (goal c) (evidence c) (limits c)
    (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c).

Lemma image_policy : forall E f low under owners im,
  read_image (scheduled E f) low under owners im = read_image E low under owners im.
Proof. reflexivity. Qed.

Lemma retry_check : forall c im s f,
  entry_check c im = true -> memory s = memory (before c) -> next (before c) <= next s ->
  entry_check (retry c s f) im = true.
Proof.
  intros c im s f Hit Same Clock.
  unfold entry_check in Hit |- *. apply andb_true_iff in Hit as [Ready Rows].
  apply andb_true_iff. split;[|exact Rows].
  unfold check_caller. cbn [retry machine low_byte_first before]. rewrite image_policy.
  exact (check_after_clock c im (before c) s Ready Same Clock).
Qed.

(* This relation has no admission, memory preservation or success
   premise. It includes every finite prefix of a sequence of calls. *)
Inductive reachable (c : call) : state -> Prop :=
| Initial : reachable c (before c)
| Again s f p o :
    reachable c s -> ends (execute_from_bytes p (retry c s f)) s o ->
    reachable c (exit_state s o).

Lemma retry_state : forall c im s, entry_check c im = true -> reachable c s ->
  memory s = memory (before c) /\ advances_store (before c) s.
Proof.
  intros c im s Hit Reach.
  pose proof (proj1 (proj1 (caller_exact c im) (proj1 (proj1 (andb_true_iff _ _) Hit)))) as Live.
  induction Reach as [|s f p o Path [Same Time] End].
  - exact (conj eq_refl (same_store _ _ Live eq_refl (le_n _))).
  - destruct (image_execution _ _ (retry_check _ _ _ f Hit Same (proj1 Time)) p)
      as [_ Post].
    destruct (proj1 (Post o End)) as [(Exit & _ & _ & Progress & _) _].
    assert (Keep : memory (exit_state s o) = memory s).
    { destruct o;try contradiction;exact (proj1 (proj1 Exit)). }
    split;[now rewrite Keep|exact (store_trans _ _ _ Time Progress)].
Qed.

Theorem retry_execution : forall c im s, entry_check c im = true -> reachable c s ->
  identified_inputs c s /\ (forall q, expired (before c) q -> expired s q) /\
  forall f p,
    let d := retry c s f in
    (exists! o, ends (execute_from_bytes p d) s o) /\
    forall o, ends (execute_from_bytes p d) s o ->
      entry_post d p o /\ reachable c (exit_state s o) /\
      (forall q, expired s q -> expired (exit_state s o) q) /\
      forall t r v, o = Returned t r -> verdict_of r = Publishes v ->
        r = acceptance_value c /\ v = enc_prop (goal c).
Proof.
  intros c im s Hit Reach.
  destruct (retry_state _ _ _ Hit Reach) as [Same Time].
  pose proof (caller_supplied c im (proj1 (proj1 (andb_true_iff _ _) Hit))) as Ready.
  split;[exact (inputs_identified _ _ Ready Same)|].
  split;[intros q;exact (expired_later _ _ q Time)|].
  intros f p d. destruct (image_execution _ _ (retry_check _ _ _ f Hit Same (proj1 Time)) p)
    as [Total Post].
  split;[exact Total|]. intros o End. pose proof (proj1 (Post _ End)) as Checked.
  split;[exact Checked|]. split;[exact (Again c s f p o Reach End)|].
  destruct Checked as [(Exit & _ & _ & _ & Expired & _ & Publish) _].
  split;[exact Expired|]. intros t r v Eq Verdict.
  destruct (Publish t r v Eq Verdict) as (_ & Result & Value & _). exact (conj Result Value).
Qed.

Theorem divergent_publications_impossible : forall c im s u f g p q t w r a v z,
  entry_check c im = true -> reachable c s -> reachable c u ->
  ends (execute_from_bytes p (retry c s f)) s (Returned t r) ->
  ends (execute_from_bytes q (retry c u g)) u (Returned w a) ->
  verdict_of r = Publishes v -> verdict_of a = Publishes z -> r = a /\ v = z.
Proof.
  intros * Hit S U Run Other Pub Verdict.
  destruct (proj2 (proj2 (proj2 (retry_execution _ _ _ Hit S)) f p) _ Run) as (_ & _ & _ & One).
  destruct (proj2 (proj2 (proj2 (retry_execution _ _ _ Hit U)) g q) _ Other) as (_ & _ & _ & Two).
  destruct (One t r v eq_refl Pub) as [-> ->]. destruct (Two w a z eq_refl Verdict) as [-> ->].
  auto.
Qed.
