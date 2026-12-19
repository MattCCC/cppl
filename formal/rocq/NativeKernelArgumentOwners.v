(* A supplied place can be a nested subobject. The starting owner
   can itself be a field of a partially initialized object. Several
   borrows can project from a single occurrence in the backing store. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeCxxLogic NativeCxxFrames NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation NativeObligations NativeKernelSoundness NativeKernelOwnerStorage
  NativeKernelCallerLifetime NativeKernelCallerHistory.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition borrow (M : heap) (owners : list value) p w :=
  exists c prefix suffix v,
    lookup (root p) M = Some c /\ current p c = true /\
    path p = prefix ++ suffix /\ path_get prefix (contents c) = Some v /\
    In v owners /\ path_get suffix v = Some w.

Definition exposes M owners r w :=
  match r with
  | RVal v => v = w /\ In v owners
  | RLoc p | RMove p => borrow M owners p w
  end.

Lemma borrow_fetch : forall M owners p w,
  borrow M owners p w -> fetch M p = Some w.
Proof.
  intros M owners p w (c & prefix & suffix & v & Read & Current & Path & Owner & _ & Projection).
  unfold fetch. now rewrite Read, Current, Path, path_get_app, Owner.
Qed.

Lemma borrow_valid : forall s owners p w, borrow (memory s) owners p w -> ~ expired s p.
Proof.
  intros s owners p w H Bad. pose proof (borrow_fetch _ _ _ _ H).
  pose proof (proj1 (expired_unreadable _ _ Bad)). congruence.
Qed.

Lemma borrow_extends : forall M N owners p w,
  borrow M owners p w -> extends M N -> borrow N owners p w.
Proof.
  intros M N owners p w (c & prefix & suffix & v & R & Rest) X.
  exists c,prefix,suffix,v. split; [exact (X _ _ R)|exact Rest].
Qed.

Lemma borrow_native : forall E low U M owners p w,
  native E low U owners -> borrow M owners p w -> native E low U [w].
Proof.
  intros E low U M owners p w N (_ & _ & suffix & v & _ & _ & _ & _ & Owner & Projection).
  exact (native_path E low U owners v suffix w N Owner Projection).
Qed.

Lemma exposed_native : forall E low U M owners r w,
  native E low U owners -> exposes M owners r w -> native E low U [w].
Proof.
  intros E low U M owners [v|p|p] w N H.
  - destruct H as [-> Member]. exact (native_path E low U owners w [] w N Member eq_refl).
  - exact (borrow_native _ _ _ _ _ _ _ N H).
  - exact (borrow_native _ _ _ _ _ _ _ N H).
Qed.

Lemma read_borrow : forall E low U s owners p w,
  native E low U owners -> borrow (memory s) owners p w ->
  forall d, load p d s = Some (Returned s w).
Proof.
  intros E low U s owners p w N H d. unfold load. rewrite (borrow_fetch _ _ _ _ H).
  pose proof (Forall_inv (proj1 (borrow_native _ _ _ _ _ _ _ N H))) as W.
  destruct w; try reflexivity; contradiction.
Qed.

Lemma read_exposed : forall E low U s owners r w,
  native E low U owners -> exposes (memory s) owners r w ->
  argument_is s w r.
Proof.
  intros E low U s owners [v|p|p] w N H.
  - destruct H as [-> _]. intros d. reflexivity.
  - exact (read_borrow _ _ _ _ _ _ _ N H).
  - exact (read_borrow _ _ _ _ _ _ _ N H).
Qed.

(* This is a joint storage condition. The list ranges over the owners,
   not the references. In particular it need not contain four objects. *)
Definition backed c owners :=
  native (machine c) (low_byte_first c) kernel_underlying owners /\
  exposes (memory (before c)) owners (context_argument c) (enc_context (definitions c) (revision c)) /\
  exposes (memory (before c)) owners (goal_argument c) (enc_prop (goal c)) /\
  exposes (memory (before c)) owners (evidence_argument c) (enc_evid (evidence c)) /\
  exposes (memory (before c)) owners (limits_argument c) (enc_limits (limits c)).

(* Context compatibility is needed to interpret an accepted proposition
   in a particular model. Store safety and termination need no model. *)
Definition supplied c :=
  below (next (before c)) (memory (before c)) /\
  argument_is (before c) (enc_context (definitions c) (revision c)) (context_argument c) /\
  argument_is (before c) (enc_prop (goal c)) (goal_argument c) /\
  argument_is (before c) (enc_evid (evidence c)) (evidence_argument c) /\
  argument_is (before c) (enc_limits (limits c)) (limits_argument c) /\
  lies c (enc_context (definitions c) (revision c)) /\ lies c (enc_prop (goal c)) /\
  lies c (enc_evid (evidence c)) /\ lies c (enc_limits (limits c)).

Lemma split_call : forall c,
  callable c <-> supplied c /\ context_of (definitions c) (model_context c).
Proof.
  intros c. split.
  - intros [B [C Rest]]. exact (conj (conj B Rest) C).
  - intros [[B Rest] C]. exact (conj B (conj C Rest)).
Qed.

Theorem from_owners : forall c owners,
  live (before c) -> backed c owners -> supplied c.
Proof.
  intros c owners L (N & A & B & C & D).
  split; [exact (stacked_below _ _ L)|].
  split; [exact (read_exposed _ _ _ _ _ _ _ N A)|].
  split; [exact (read_exposed _ _ _ _ _ _ _ N B)|].
  split; [exact (read_exposed _ _ _ _ _ _ _ N C)|].
  split; [exact (read_exposed _ _ _ _ _ _ _ N D)|].
  split; [exact (exposed_native _ _ _ _ _ _ _ N A)|].
  split; [exact (exposed_native _ _ _ _ _ _ _ N B)|].
  split; [exact (exposed_native _ _ _ _ _ _ _ N C)|].
  exact (exposed_native _ _ _ _ _ _ _ N D).
Qed.

Theorem enter_from_history : forall n c owners,
  history (State [] n) (before c) -> backed c owners ->
  context_of (definitions c) (model_context c) -> callable c.
Proof.
  intros n c owners H B C. apply split_call.
  exact (conj (from_owners _ _ (proj1 (caller_clock _ _ H)) B) C).
Qed.

Lemma retain_supplied : forall c t, supplied c -> memory t = memory (before c) -> caller_intact c t.
Proof.
  intros c t (_ & A & B & C & D & E & F & G & H) Store.
  split; [exact Store|]. symmetry in Store.
  split; [exact (argument_retained c t _ _ Store A E)|].
  split; [exact (argument_retained c t _ _ Store B F)|].
  split; [exact (argument_retained c t _ _ Store C G)|].
  exact (argument_retained c t _ _ Store D H).
Qed.
