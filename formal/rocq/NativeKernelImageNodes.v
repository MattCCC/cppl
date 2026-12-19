(* Check that a block for a map row also fits the captured Node.
   A platform's row layout alone need not accommodate its tree links.
   The lookup uses in-order cell identifiers, never integer addresses
   fabricated from a cell number. *)
From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxRepresentation NativeKernelOrderedTable
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps
  NativeKernelSubscriptReplay NativeKernelNodeSearch NativeKernelPhysicalNodes
  NativeKernelOwnerStorage NativeKernelImageStorage NativeKernelExpressionImage
  NativeKernelObjects NativeKernelLinearState.
Import ListNotations.
Local Open Scope list_scope.

Definition accommodates E b :=
  ((node_members E (RInt (KU 32)) (RInt (KI 128)) <=? bytes (node_request E)) &&
   (bytes (node_request E) <=? extent b) &&
   divisible (aligned (node_request E)) (base b))%Z.

Lemma accommodates_exact : forall E b, accommodates E b = true <->
  (node_members E (RInt (KU 32)) (RInt (KI 128)) <= bytes (node_request E) <= extent b)%Z /\
  (aligned (node_request E) | base b)%Z.
Proof.
  intros. unfold accommodates. now rewrite !andb_true_iff, !Z.leb_le, divisible_exact.
Qed.

Lemma short_node_rejected : forall E b bs, In b bs ->
  (extent b < bytes (node_request E))%Z -> forallb (accommodates E) bs = false.
Proof.
  intros E b bs Member Small. destruct (forallb _ _) eqn:Check; [|reflexivity].
  rewrite forallb_forall in Check. specialize (Check _ Member). apply accommodates_exact in Check. lia.
Qed.

Lemma unaligned_node_rejected : forall E b bs, In b bs ->
  ~ (aligned (node_request E) | base b)%Z -> forallb (accommodates E) bs = false.
Proof.
  intros E b bs Member Bad. destruct (forallb _ _) eqn:Check; [|reflexivity].
  rewrite forallb_forall in Check. apply Check in Member. apply accommodates_exact in Member. tauto.
Qed.

Definition owner_block ids bs i :=
  Block (addresses ids (map base bs) i) (addresses ids (map extent bs) i).

Lemma recover_blocks : forall ids bs, NoDup ids -> length bs = length ids ->
  map (owner_block ids bs) ids = bs.
Proof.
  intros ids bs U Len.
  assert (Zip : forall (xs : list nat) (p q : nat -> Z),
    map (fun i => Block (p i) (q i)) xs =
      map (fun pair => Block (fst pair) (snd pair)) (combine (map p xs) (map q xs))).
  { induction xs; intros; cbn; [reflexivity|now rewrite IHxs]. }
  unfold owner_block. rewrite Zip, !address_list by (auto || now rewrite length_map).
  clear U Len. induction bs as [|[p k] bs IH]; cbn; [reflexivity|now rewrite IH].
Qed.

Definition donor_blocks pre im D := window (allocations im) (preceding pre) (length (A:=nat * Z) D).
Definition enclosing pre im D := remainder_blocks (allocations im) (preceding pre) (length (A:=nat * Z) D).
Definition donor_map pre im D u := owner_block (cells u) (donor_blocks pre im D).

Theorem donor_resident : forall E low under pre post im D y u,
  read_image E low under (pre ++ enc_expression D y :: post) im = true ->
  forallb (accommodates E) (donor_blocks pre im D) = true ->
  NoDup (cells u) -> rows u = enc_terms D ->
  let f := donor_map pre im D u in
  let reserve := enclosing pre im D in
  map f (cells u) = donor_blocks pre im D /\
  resident E (RInt (KU 32)) (RInt (KI 128)) f (cells u) /\
  Permutation (map f (cells u) ++ reserve) (allocations im) /\
  disjoint (map f (cells u) ++ reserve).
Proof.
  intros E low under pre post im D y u Read Ready Unique Rows f reserve.
  destruct (expression_image _ _ _ _ _ _ _ _ Read) as (_ & _ & Len & _ & _ & P & All).
  assert (Same : map f (cells u) = donor_blocks pre im D).
  { apply recover_blocks; [exact Unique|]. rewrite cells_length, Rows.
    unfold enc_terms. rewrite length_map. exact Len. }
  split; [exact Same|]. unfold resident. rewrite Same. split; [|exact (conj P All)].
  split.
  - apply (middle_blocks [] _ reserve). exact All.
  - rewrite Forall_forall. intros b Member. rewrite forallb_forall in Ready.
    specialize (Ready _ Member). apply accommodates_exact in Ready. lia.
Qed.
