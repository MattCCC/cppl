(* The member machine keeps headers and backing allocations in separate
   arenas. Project one header above the live block names for the existing
   layout proofs. No address or slot of the backing heap is renamed. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelProgram NativeKernelFrameBuffer NativeKernelFrameBufferSteps
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeKernelBufferPointers
  NativeKernelBufferIndex NativeKernelBufferSource NativeKernelBufferRange
  NativeKernelBufferHeader NativeKernelBufferResident NativeKernelBufferAccess
  NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferContracts NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope nat_scope.

Definition projected h g data (xs : list value) cap :=
  (next (blocks h),Cell g (frame data (length xs) cap)) :: memory (blocks h).

Local Lemma projected_holds : forall E h a g t data xs cap,
  buffer_at E t a g data xs cap h ->
  holds t (object_size E t) (projected h g data xs cap) (next (blocks h)) data xs cap.
Proof.
  intros * (_ & Size & Bound & Types & Data). constructor.
  - exists g. apply lookup_cons_eq.
  - exact Size.
  - exact (Z.le_trans _ _ _ (existing_length E t _ Bound) (frame_limit E t)).
  - exact Types.
  - destruct data as [b|]; [|exact Data].
    destruct Data as (Old & gen & At). split; [lia|].
    exists gen. unfold projected. rewrite lookup_cons_ne by lia. exact At.
Qed.

(* One buffer always fits on its own. In a larger memory the result
   below applies at every placement with the required separation. *)
Local Lemma alone : forall E t (data : option nat) cap,
  (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  (data = None -> cap = 0) ->
  exists p, array_state E t 8 data cap [] p.
Proof.
  intros E t [b|] cap Bound Empty.
  2: { exists 0%Z. split; [reflexivity|]. split; [exact (Empty eq_refl)|].
       exists [header_region 8]. split; [reflexivity|].
       vm_compute. repeat split; discriminate. }
  set (w := object_size E t).
  set (p := if (40 <=? w)%Z then w else (40 * w)%Z).
  assert (Range : (40 <= p <= difference_max)%Z).
  { pose proof (object_positive E t). pose proof (object_bounded E t).
    unfold p,w. destruct (Z.leb_spec 40 (object_size E t)); [lia|].
    change (40 <= 40 * object_size E t <= 9223372036854775807)%Z. lia. }
  assert (Aligned : (object_alignment E t | p)%Z).
  { unfold p,w. destruct (40 <=? object_size E t)%Z; [apply object_multiple|].
    apply Z.divide_mul_r. apply object_multiple. }
  assert (Span : (0 <= stride E t cap <= difference_max)%Z)
    by (split; [apply stride_nonnegative|exact Bound]).
  assert (End : (p + stride E t cap <= size_max)%Z).
  { unfold difference_max,size_bits in Range,Span. unfold size_max,size_bits. lia. }
  exists p. apply array_check_exact. split.
  - split; [lia|]. exact (conj Aligned (conj Bound End)).
  - exists [header_region 8;array_region E t p cap]. split; [apply perm_swap|].
    change (0 <= 8 /\ 0 <= 32 <= difference_max /\ 40 <= p /\
      0 <= stride E t cap <= difference_max /\ p + stride E t cap <= size_max + 1)%Z.
    split; [lia|]. split; [unfold difference_max,size_bits; lia|]. split; [lia|].
    split; [exact Span|lia].
Qed.

Definition indexed own h a g t data (xs : list value) cap i :=
  forall ver rest, let q := Place a ver (PIdx i :: rest) in
    resolve kernel_anatomy own h q =
      if current q (Cell g (header kernel_anatomy t data (length xs) cap)) then
        match data with
        | Some b => if i <? length xs then Some (Slot (Place b None (PIdx i :: rest))) else None
        | None => None end
      else None.

Local Lemma through_header : forall E own h a g t data xs cap,
  own a = true -> buffer_at E t a g data xs cap h ->
  forall i, indexed own h a g t data xs cap i.
Proof.
  intros E own h a g t data xs cap Own (At & Size & _ & _ & Back) i ver rest q.
  unfold q, resolve. cbn [root NativeCxxValue.path]. rewrite At, Own. cbn [contents].
  rewrite sequence_header, header_parts_header, Nat2Z.id.
  destruct data as [b|]; [|reflexivity].
  destruct Back as (_ & gen & Read). rewrite Read. reflexivity.
Qed.

Definition contents_at E h t data xs cap u p bs m :=
  forall i,
    (i < length xs -> exists b,
      safe_slot E t (memory (blocks h)) data xs cap u p bs m i b (element_at E t p i)) /\
    (length xs <= i -> checked_slot E t m u i = None /\
      (i < cap -> exists b, data = Some b /\
        fetch (memory (blocks h)) (NativeCxxHeap.slot b i) = Some vacant /\
        read_live E t p xs (element_at E t p i) = None)).

Local Lemma at_address : forall E h a g t data xs cap u p bs m,
  buffer_at E t a g data xs cap h ->
  resident_buffer E t (projected h g data xs cap) (next (blocks h)) data xs cap u p bs m ->
  contents_at E h t data xs cap u p bs m.
Proof.
  intros * (_ & _ & _ & _ & Back) Image i. split.
  - intro Live. destruct (resident_access _ _ _ _ _ _ _ _ _ _ _ _ Image Live)
      as (b & addr & Good).
    destruct (proj1 (checked_slot_exact _ _ _ _ _ _ _ _ _ _ _ _ _ Image) (proj1 (proj2 Good)))
      as [_ ->].
    destruct Good as (-> & Check & Word & Align & Low & High & Apart & v & Read & Get & Typed).
    unfold projected in Get. rewrite fetch_there in Get by (exact (Nat.lt_neq _ _ (proj1 Back))).
    exists b. split; [reflexivity|]. split; [exact Check|]. split; [exact Word|].
    split; [exact Align|]. split; [exact Low|]. split; [exact High|]. split; [exact Apart|].
    exists v. exact (conj Read (conj Get Typed)).
  - intro Past. split; [exact (proj2 (checked_slot_invalid _ _ _ _ _ _ _ _ _ _ _ _ Image) Past)|].
    intro Spare. destruct data as [b|]; [|lia]. exists b. split; [reflexivity|].
    destruct (vacant_slot_read E t _ _ b xs cap p i (proj1 Image) (conj Past Spare)) as [Get Read].
    unfold projected in Get. rewrite fetch_there in Get by (exact (Nat.lt_neq _ _ (proj1 Back))).
    exact (conj Get Read).
Qed.

Definition images E own h :=
  forall a cl, lookup a (memory (client h)) = Some cl -> own a = true ->
  exists t data xs cap, let g := generation cl in
    buffer_at E t a g data xs cap h /\
    (forall i, indexed own h a g t data xs cap i) /\
    (exists p, header_fits 8 /\ array_state E t 8 data cap [] p) /\
    forall u p bs m, header_fits u -> array_state E t u data cap bs p -> data_words m ->
      let n := header_set m u p (length xs) cap in
      resident_buffer E t (projected h g data xs cap) (next (blocks h)) data xs cap u p bs n /\
      contents_at E h t data xs cap u p bs n /\
      (forall z, (z < u \/ u + 32 <= z)%Z -> n z = m z) /\
      (forall b, data = Some b -> forall z, (p <= z < element_at E t p cap)%Z -> n z = m z).

Theorem represented : forall E own h, kept E own h -> images E own h.
Proof.
  intros E own h (_ & _ & Repr & _) a cl At Own.
  destruct (Repr _ _ (lookup_in _ _ _ At) Own) as (t & data & xs & cap & Here).
  exists t,data,xs,cap. cbv zeta. split; [exact Here|].
  split; [exact (through_header _ _ _ _ _ _ _ _ _ Own Here)|]. split.
  - destruct Here as (_ & _ & Bound & _ & Back).
    destruct (alone E t data cap Bound) as [p Placed].
    + intro Eq. now subst data.
    + exists p. split; [|exact Placed].
      unfold header_fits,radix. split; [lia|]. split; [lia|exists 1%Z; reflexivity].
  - intros u p bs m Fits Placed Words.
    pose proof (projected_holds _ _ _ _ _ _ _ _ Here) as H.
    assert (Image : resident_buffer E t (projected h (generation cl) data xs cap) (next (blocks h)) data xs cap u p bs (header_set m u p (length xs) cap)).
    { refine (conj H (conj Fits (conj Placed (conj _ (header_installed _ _ _ _ _ Fits))))).
      exact (header_words _ _ _ _ _ _ _ _ _ _ H (proj1 (array_pointer _ _ _ _ _ _ _ Placed)) Words). }
    split; [exact Image|]. split; [exact (at_address _ _ _ _ _ _ _ _ _ _ _ _ Here Image)|].
    split; [intros z Outside; apply header_other; lia|].
    intros b Eq. subst data. intros z InBlock. exact (header_no_clobber _ _ _ _ _ _ _ _ _ Placed InBlock).
Qed.
