(* The extent belongs to the allocation. Writes through a client's
   place and changes to a live sequence keep its type and slot count. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelProgram NativeKernelFrameBuffer NativeKernelBufferPointers NativeKernelBufferRange
  NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferContracts NativeUnrBufferClient
  NativeUnrTableNames.
Import ListNotations.
Local Open Scope nat_scope.

Definition extent_at E (f : nat -> block) b t n :=
  exists p, f b = array_region E t p n /\ live_array E t p n.
Definition sized E f M :=
  forall b cl, lookup b M = Some cl ->
  exists t xs, contents cl = VVec t xs /\ extent_at E f b t (length xs).
Definition backed E f h := sized E f (memory (blocks h)).

Lemma located : forall E f h t a g b xs cap,
  backed E f h -> buffer_at E t a g (Some b) xs cap h -> extent_at E f b t cap.
Proof.
  intros * Fits (_ & Le & _ & _ & _ & gb & Read).
  destruct (Fits _ _ Read) as (u & vs & Same & At).
  destruct (NativeKernelFrameBuffer.slots_length t _ _ Le) as (ys & Slots & Len).
  change (slots t xs cap = VVec u vs) in Same. rewrite Slots in Same.
  injection Same as <- <-. now rewrite Len in At.
Qed.

Lemma fresh : forall E f M b g t xs n,
  sized E f M -> length xs <= n -> extent_at E f b t n ->
  sized E f ((b, Cell g (slots t xs n)) :: M).
Proof.
  intros * Fits Le Here a cl At. cbn [lookup] in At. destruct (Nat.eqb_spec a b) as [->|].
  - injection At as <-. destruct (NativeKernelFrameBuffer.slots_length t _ _ Le) as (ys & Slots & Len).
    exists t,ys. split; [exact Slots|now rewrite Len].
  - exact (Fits _ _ At).
Qed.

Lemma without : forall E f M b N, sized E f M ->
  remove_cell b M = Some N -> lookup b N = None -> sized E f N.
Proof.
  intros * Fits Gone No a cl Read. destruct (Nat.eq_dec a b) as [->|Ne]; [congruence|].
  apply Fits. rewrite <- (lookup_drop_other b a M Ne).
  now rewrite <- (remove_cell_is _ _ _ Gone).
Qed.

Lemma changed : forall E f h u t a g g' b xs ys cap,
  backed E f h -> buffer_at E t a g (Some b) xs cap h ->
  buffer_at E t a g' (Some b) ys cap u ->
  (forall c, c <> b -> lookup c (memory (blocks u)) = lookup c (memory (blocks h))) ->
  backed E f u.
Proof.
  intros * Fits At (_ & Le & _ & _ & _ & gen & New) Other c cl Read.
  destruct (Nat.eq_dec c b) as [->|Ne].
  - rewrite New in Read. injection Read as <-.
    destruct (NativeKernelFrameBuffer.slots_length t _ _ Le) as (vs & Slots & Size).
    exists t,vs. split; [exact Slots|]. rewrite Size. exact (located _ _ _ _ _ _ _ _ _ Fits At).
  - apply Fits. now rewrite <- Other.
Qed.

Local Lemma inside : forall E f M p x N,
  sized E f M -> NativeCxxValue.path p <> [] ->
  assign false M p x = Some N -> sized E f N.
Proof.
  intros E f M [b ver path] x N Fits Sub PutCell.
  unfold assign in PutCell. cbn [root NativeCxxValue.path] in Sub,PutCell.
  destruct (lookup b M) as [old|] eqn:Here; [|discriminate].
  destruct (current _ old); [|discriminate].
  destruct (Fits _ _ Here) as (t & vs & Vec & Word). rewrite Vec in PutCell.
  destruct path as [|st tail]; [contradiction|]. destruct st; try discriminate.
  cbn [path_set step_get step_set] in PutCell.
  destruct (nth_error vs _) as [v|]; [|discriminate].
  destruct (path_set tail x v) as [w|]; [|discriminate].
  destruct (list_set _ w vs) as [ws|] eqn:Put; [|discriminate]. injection PutCell as <-.
  intros a cl Read. destruct (Nat.eq_dec a b) as [->|Ne].
  - rewrite (lookup_update_same _ _ _ _ Here) in Read. injection Read as <-.
    exists t,ws. split; [reflexivity|]. now rewrite (list_set_length _ _ _ _ _ Put).
  - rewrite lookup_update_other in Read by exact Ne. exact (Fits _ _ Read).
Qed.

Local Lemma client_slot : forall own h p q,
  resolve kernel_anatomy own h p = Some (Slot q) -> NativeCxxValue.path q <> [].
Proof.
  intros * R. unfold resolve in R.
  repeat lazymatch type of R with
  | (match ?v with _ => _ end = _) => destruct v
  | (Some (Slot _) = _) => injection R as <-; discriminate
  | _ => discriminate
  end.
Qed.

Lemma assign_at : forall E f own b h p x u,
  assigned own b h p x = Some u -> backed E f h -> backed E f u.
Proof.
  intros * PutCell Fits. unfold assigned in PutCell.
  destruct (resolve kernel_anatomy own h p) as [[q|q|q|q]|] eqn:Where; try discriminate PutCell.
  - cbn [spot_assign] in PutCell.
    destruct (assign false (memory (blocks h)) q x) as [M|] eqn:Write; [|discriminate].
    pose proof (inside _ _ _ _ _ _ Fits (client_slot _ _ _ _ Where) Write) as Keep.
    destruct b; [|injection PutCell as <-; exact Keep]. unfold renewed in PutCell.
    destruct (lookup _ _); [|discriminate]. cbn [spot_assign] in PutCell.
    match type of PutCell with context [assign ?s ?B ?a ?v] =>
      destruct (assign s B a v) end; [|discriminate]. injection PutCell as <-. exact Keep.
  - destruct (own (root p)); [discriminate|]. cbn [spot_assign] in PutCell.
    destruct (assign _ _ _ _); [|discriminate]. injection PutCell as <-. exact Fits.
Qed.
