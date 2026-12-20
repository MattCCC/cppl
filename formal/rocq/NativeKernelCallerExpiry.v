(* Invalidation in a successful caller replay can be read from its
   commands alone, for a reference that is current at entry. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
Import ListNotations.
Local Open Scope nat_scope.

Definition invalidates p op :=
  match op with
  | LeaveScope key => Nat.eqb (root p) key
  | _ => match version p with Some _ => rewrites_root (root p) op | None => false end
  end.

Definition loses_borrow p ops := existsb (invalidates p) ops.

Lemma revisions_positive : forall a ops, 0 < revisions a ops <->
  exists op, In op ops /\ rewrites_root a op = true.
Proof.
  intros a ops. unfold revisions. split.
  - intros Pos. destruct (filter (rewrites_root a) ops) as [|op tail] eqn:Found; [inversion Pos|].
    exists op. apply filter_In. rewrite Found. now left.
  - intros [op Hit]. apply filter_In in Hit.
    destruct (filter (rewrites_root a) ops); [contradiction|cbn [length];lia].
Qed.

Theorem invalidation_event : forall p op, invalidates p op = true <->
  op = LeaveScope (root p) \/
  ((exists g, version p = Some g) /\ rewrites_root (root p) op = true).
Proof.
  intros [a [g|] path] [v|key|b q v|E ds answer];
    cbn [invalidates root version rewrites_root]; rewrite ?Nat.eqb_eq;
    split; try (intros [Eq|[[n At] Hit]];congruence); try (intro;discriminate).
  all: intro Eq; first [left;congruence | right;split;[eauto|exact Eq]].
Qed.

Theorem loses_exact : forall p ops, loses_borrow p ops = true <->
  In (LeaveScope (root p)) ops \/
  ((exists g, version p = Some g) /\ 0 < revisions (root p) ops).
Proof.
  intros. unfold loses_borrow. rewrite existsb_exists,revisions_positive. split.
  - intros [op [Hit Cause]]. apply invalidation_event in Cause as [->|[Stamped Write]].
    + now left.
    + right. split; [exact Stamped|now exists op].
  - intros [Release|[Stamped (op & Hit & Write)]].
    + exists (LeaveScope (root p)). split;[exact Release|apply invalidation_event;now left].
    + exists op. split; [exact Hit|]. apply invalidation_event. right. now split.
Qed.

Theorem expiry_exact : forall s ops t p c,
  live s -> replay_caller s ops = Some t ->
  lookup (root p) (memory s) = Some c -> current p c = true ->
  (expired t p <-> loses_borrow p ops = true).
Proof.
  intros * Live Run At Current. rewrite loses_exact.
  pose proof (stacked_below _ _ Live _ _ At) as Below.
  pose proof (proj1 (caller_totals _ _ _ Run)) as Time.
  pose proof (root_gone_exact _ _ _ _ _ Live Run At) as Gone.
  unfold expired,current in *. destruct (lookup (root p) (memory t)) as [d|] eqn:End.
  - pose proof (root_generation_exact _ _ _ _ _ _ Live Run At End) as Gen.
    destruct (version p) as [g|] eqn:Version.
    + apply Nat.eqb_eq in Current. split.
      * intros [_ (h & Eq & Older)]. injection Eq as <-.
        right. split; [now exists g|lia].
      * intros [Released|[_ Pos]].
        -- apply Gone in Released. discriminate.
        -- split;[lia|]. exists g. split;[reflexivity|lia].
    + split.
      * intros [_ (g & Bad & _)]. discriminate.
      * intros [Released|[[g Bad] _]]; [apply Gone in Released|]; discriminate.
  - split;[intro;left;now apply Gone|]. intro. split;[lia|exact I].
Qed.

Theorem current_after_replay : forall s ops t p c,
  live s -> replay_caller s ops = Some t ->
  lookup (root p) (memory s) = Some c -> current p c = true ->
  (loses_borrow p ops = false <->
    exists d, lookup (root p) (memory t) = Some d /\ current p d = true).
Proof.
  intros * Live Run At Current. rewrite <- not_true_iff_false,<- (expiry_exact _ _ _ _ _ Live Run At Current).
  pose proof (stacked_below _ _ Live _ _ At) as B.
  pose proof (proj1 (caller_totals _ _ _ Run)) as Clock.
  unfold expired. destruct (lookup (root p) (memory t)) as [d|] eqn:End.
  - split.
    + intros Fresh. exists d. split;[reflexivity|]. unfold current in *.
      destruct (version p) as [g|];[|reflexivity].
      apply Nat.eqb_eq in Current. apply Nat.eqb_eq.
      pose proof (root_generation_exact _ _ _ _ _ _ Live Run At End) as Gen.
      destruct (Nat.eq_dec g (generation d));[assumption|].
      exfalso. apply Fresh. split; [lia|]. exists g. split; [reflexivity|lia].
    + intros (x & Eq & Now) [_ (g & Ver & Old)]. injection Eq as <-.
      unfold current in Now. rewrite Ver,Nat.eqb_eq in Now. lia.
  - split; [intro Not;exfalso;apply Not;split;[lia|exact I]|].
    intros (d & Bad & _). discriminate.
Qed.

Theorem invalidated_access : forall s ops t p c,
  live s -> replay_caller s ops = Some t ->
  lookup (root p) (memory s) = Some c -> current p c = true ->
  loses_borrow p ops = true ->
  fetch (memory t) p = None /\ forall structural w, assign structural (memory t) p w = None.
Proof.
  intros * Live Run At Current Lost. apply expired_unreadable.
  exact (proj2 (expiry_exact _ _ _ _ _ Live Run At Current) Lost).
Qed.

Theorem expiry_persistent : forall p ops tail, loses_borrow p ops = true ->
  loses_borrow p (ops ++ tail) = true.
Proof. intros. unfold loses_borrow in *. now rewrite existsb_app,H. Qed.

Theorem unversioned_loss : forall p ops, version p = None ->
  (loses_borrow p ops = true <-> In (LeaveScope (root p)) ops).
Proof.
  intros * Raw. rewrite loses_exact,Raw. split; [|tauto].
  intros [Hit|[[g Bad] _]];[exact Hit|discriminate].
Qed.
