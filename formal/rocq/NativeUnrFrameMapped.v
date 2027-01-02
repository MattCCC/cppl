(* The address in a resident header is obtained from the allocation's
   name. All other regions, including other headers, remain reserved. *)
From Stdlib Require Import List ZArith Arith Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeX86Linear NativeKernelAllocationCoverage NativeKernelFrameBuffer
  NativeKernelBufferPointers NativeKernelBufferRange NativeKernelBufferHeader
  NativeKernelBufferResident NativeUnrBufferMachine NativeUnrBufferContracts.
From CppL Require NativeUnrFrameBlocks NativeUnrFrameHistory NativeUnrFramePlacement
  NativeUnrFrameRepresentation NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module V := NativeUnrFrameBlocks.
Module R := NativeUnrFrameHistory.
Module M := NativeUnrFramePlacement.
Module P := NativeUnrFrameRepresentation.
Definition pointer (f : nat -> block) (data : option nat) :=
  match data with None => 0%Z | Some b => base (f b) end.
Definition together (f : nat -> block) data (u : Z) rest :=
  let others := header_region u :: rest in
  match data with None => others | Some b => f b :: others end.

Local Lemma pull : forall A (l : list A) a, In a l -> exists r, Permutation l (a :: r).
Proof.
  intros * Member. apply in_split in Member as (before & after & ->).
  exists (before ++ after). apply Permutation_sym. apply Permutation_middle.
Qed.

Local Lemma place : forall bs f E h t a g data xs cap u,
  V.backed E f h -> buffer_at E t a g data xs cap h ->
  disjoint (M.regions bs f h) -> In (header_region u) bs ->
  exists rest,
    Permutation (M.regions bs f h) (together f data u rest) /\
    array_state E t u data cap rest (pointer f data).
Proof.
  intros * Fits At Clear Region.
  destruct (pull _ (M.regions bs f h) (header_region u) (in_or_app _ _ _ (or_intror Region))) as (env & Header).
  destruct data as [b|].
  - destruct (V.located _ _ _ _ _ _ _ _ _ Fits At) as (p & Addr & Live).
    destruct At as (_ & _ & _ & _ & _ & gen & Get).
    assert (InKeys : In b (R.keys h)).
    { apply in_map_iff. eexists. split; [|exact (NativeUnrBufferAgreement.lookup_in _ _ _ Get)]. reflexivity. }
    destruct (pull _ _ _ (in_map f _ _ InKeys)) as (other & Data).
    destruct (pull _ (other ++ bs) (header_region u) (in_or_app _ _ _ (or_intror Region))) as (tail & Reserved).
    assert (Together : Permutation (M.regions bs f h) (together f (Some b) u tail)).
    { eapply Permutation_trans; [exact (Permutation_app_tail bs Data)|].
      exact (perm_skip _ Reserved). }
    exists tail. split; [exact Together|].
    pose proof (disjoint_transport _ _ Clear Together) as All.
    cbn [together] in All. rewrite Addr in All.
    change (array_check E t (base (f b)) cap (header_region u :: tail) = true).
    rewrite Addr. apply array_check_exact. exact (conj Live All).
  - exists env. split; [exact Header|]. split; [reflexivity|].
    exact (conj (proj2 (proj2 (proj2 (proj2 At)))) (disjoint_transport _ _ Clear Header)).
Qed.

Definition mapped bs f E own h :=
  forall a cl, lookup a (memory (client h)) = Some cl -> own a = true ->
  exists t data xs cap, let g := generation cl in let p := pointer f data in
    buffer_at E t a g data xs cap h /\ (forall i, P.indexed own h a g t data xs cap i) /\
    forall u, header_fits u -> In (header_region u) bs ->
    exists rest, Permutation (M.regions bs f h) (together f data u rest) /\
      array_state E t u data cap rest p /\
      forall m, data_words m ->
      let n := header_set m u p (length xs) cap in
      resident_buffer E t (P.projected h g data xs cap) (next (blocks h)) data xs cap u p rest n /\
      P.contents_at E h t data xs cap u p rest n /\
      (forall z, (z < u \/ u + 32 <= z)%Z -> n z = m z) /\
      (forall b, data = Some b -> forall z, (p <= z < element_at E t p cap)%Z -> n z = m z).

Lemma resident : forall bs f E own h,
  V.backed E f h -> P.images E own h -> disjoint (M.regions bs f h) -> mapped bs f E own h.
Proof.
  intros * Fits Images Clear a cl Read Own.
  destruct (Images _ _ Read Own) as (t & data & xs & cap & At & Indexed & _ & Image).
  exists t,data,xs,cap. split; [exact At|]. split; [exact Indexed|].
  intros u Good Region.
  destruct (place _ _ _ _ _ _ _ _ _ _ _ Fits At Clear Region) as (rest & All & Given).
  exists rest. split; [exact All|]. split; [exact Given|].
  intros m Words. exact (Image u _ rest m Good Given Words).
Qed.
