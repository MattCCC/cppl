(* Storage requests of the kernel stay below what an allocator can hold.

   An object of the caller lives in memory, so none of its containers has more
   elements than an x86-64 user address space has bytes (2^47): an element takes
   at least one. The machine asks for a size only when a vector grows by one
   element, to one more than its length; reserve and copies ask the allocator
   for storage without a size. A vector built from the caller's objects is no
   longer than they are, so a growth request stays far below 2^61 elements,
   and the run fails only when the allocator refuses such a request. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic.
Import ListNotations.

Definition address_space : Z := 2 ^ 47.

(* Every container reachable in v has fewer elements than the address space has bytes. *)
Fixpoint realizable (v : value) : Prop :=
  let all := fix all (xs : list value) : Prop := match xs with [] => True | x :: xs => realizable x /\ all xs end in
  match v with
  | VStr s => (Z.of_nat (String.length s) < address_space)%Z
  | VObj _ fs => (fix fields (fs : list (sym * value)) : Prop :=
                   match fs with [] => True | (_, x) :: fs => realizable x /\ fields fs end) fs
  | VVec _ xs => (Z.of_nat (List.length xs) < address_space)%Z /\ all xs
  | VInit xs => all xs
  | VMap _ _ _ rows => (Z.of_nat (List.length rows) < address_space)%Z /\
      (fix pairs (rs : list (value * value)) : Prop :=
         match rs with [] => True | (a, b) :: rs => realizable a /\ realizable b /\ pairs rs end) rows
  | VOpt _ (Some x) | VExp _ _ _ x | VUnexpected x | VAlt _ x | VUniq (Some x) => realizable x
  | _ => True
  end.

(* The only exception: an allocation of a size storage can hold, which the
   allocator refused. *)
Definition refused_request (refuse : nat -> nat -> bool) (x : exception_kind) : Prop :=
  x = AllocationFailure /\ exists n k, (Z.of_nat k < max_elements)%Z /\ refuse n k = true.

Lemma refused_request_allocation : forall refuse x, refused_request refuse x -> only_allocation x.
Proof. intros refuse x [H _]. exact H. Qed.

(* A vector of the caller's size, grown by one, asks for less than the bound. *)
Lemma growth_holdable : forall k, (Z.of_nat k < address_space)%Z -> (Z.of_nat (S k) < max_elements)%Z.
Proof. intros k H. unfold address_space, max_elements in *. lia. Qed.

(* The allocation steps, failing only by a refusal of a holdable request. *)
Lemma wp_allocate_refused : forall refuse (Q : state -> unit -> Prop) (E : state -> exception_kind -> Prop) M n,
  Q (State M (S n)) tt -> (refused_request refuse AllocationFailure -> E (State M (S n)) AllocationFailure) ->
  wp (allocate refuse) Q E (State M n).
Proof.
  intros refuse Q E M n HQ HE. destruct (refuse n 0) eqn:R.
  - apply (wp_now_raises _ _ (State M (S n)) AllocationFailure); [|apply HE; split; [reflexivity|]].
    + intros d. unfold allocate. cbn [memory next]. rewrite R. reflexivity.
    + exists n, 0. split; [unfold max_elements; lia | exact R].
  - apply (wp_now _ _ (State M (S n)) tt); [|exact HQ]. intros d. unfold allocate. cbn [memory next]. rewrite R. reflexivity.
Qed.
Lemma wp_grow_refused : forall refuse m (Q : state -> unit -> Prop) (E : state -> exception_kind -> Prop) M n,
  (Z.of_nat m < max_elements)%Z -> Q (State M (S n)) tt ->
  (refused_request refuse AllocationFailure -> E (State M (S n)) AllocationFailure) ->
  wp (grow refuse m) Q E (State M n).
Proof.
  intros refuse m Q E M n L HQ HE. destruct (refuse n m) eqn:R.
  - apply (wp_now_raises _ _ (State M (S n)) AllocationFailure); [|apply HE; split; [reflexivity|]].
    + intros d. unfold grow. cbn [memory next]. rewrite R. reflexivity.
    + exists n, m. split; [exact L | exact R].
  - apply (wp_now _ _ (State M (S n)) tt); [|exact HQ]. intros d. unfold grow. cbn [memory next]. rewrite R.
    apply Z.ltb_lt in L. rewrite L. reflexivity.
Qed.

(* A push onto a vector no longer than the caller's objects. *)
Lemma wp_grow_bounded : forall refuse (xs : list value) (Q : state -> unit -> Prop) (E : state -> exception_kind -> Prop) M n,
  (Z.of_nat (List.length xs) < address_space)%Z -> Q (State M (S n)) tt ->
  (refused_request refuse AllocationFailure -> E (State M (S n)) AllocationFailure) ->
  wp (grow refuse (S (List.length xs))) Q E (State M n).
Proof. intros. apply wp_grow_refused; [apply growth_holdable|..]; assumption. Qed.
