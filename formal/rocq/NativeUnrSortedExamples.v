(* The witnesses of NativeCxxSortedMerge at the transitions of the
   guarded machine. The comparison reads both elements in their places. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrWithin NativeUnrHost NativeUnrSortedHost.
From CppL Require NativeCxxSortedMerge NativeUnrLibrary.
Import ListNotations.
Local Open Scope nat_scope.
Module M := NativeCxxSortedMerge.
Module L := NativeUnrLibrary.

Definition numbers (r : Z -> Z -> bool) (a b : place) : L.prog bool :=
  L.sequel (L.load a) (fun x => L.sequel (L.load b) (fun y =>
    match x, y with VInt _ u, VInt _ v => L.done (r u v) | _, _ => L.fault Library end)).
Definition costly (r : Z -> Z -> bool) (a b : place) :=
  L.sequel (L.acquire [Text 16]) (fun _ => numbers r a b).
Section Examples.
Variable d : dispatch.
Variable sigma : nat -> nat.
Definition merging E xs ys less :=
  here d E sigma [] (State (M.two_ranges xs ys) 3) 0
    (L.merge less (RLoc (at_cell 0)) (RLoc (at_cell 1)) (RVal (VPtr (Some (at_cell 2)))) Return).
Definition faulted xs ys r :=
  NativeUnrTarget.path sorted_host (merging plain_platform xs ys (numbers r))
    [Action Access; Action Access; Action Access; Fault Library] (At d plain_platform sigma 4 (Stopped Undefined)).

Ltac load_three := do 3 (eapply More; [apply vector_step; reflexivity|]).
Ltac out_of_order a b :=
  eapply More;
  [apply inspection_fault;
   [eapply inverted_pair with (i := a) (j := b); [cbn; lia|cbn; lia|];
    do 5 (eapply Next with (pick := 0); [reflexivity|]); constructor | split; reflexivity]
  |constructor].
Theorem unsorted_undefined : faulted [2; 1]%Z [3]%Z Z.ltb.
Proof. unfold faulted. load_three. out_of_order 0 1. Qed.
Theorem distant_pair_undefined : faulted [3; 5; 1]%Z [] M.one_before_three.
Proof. unfold faulted. load_three. out_of_order 0 2. Qed.
Theorem reflexive_pair_undefined : faulted [1]%Z [] Z.leb.
Proof. unfold faulted. load_three. out_of_order 0 0. Qed.
Theorem second_unsorted_undefined :
  NativeUnrTarget.path sorted_host (merging plain_platform [] [2; 1]%Z (numbers Z.ltb))
    [Action Access; Action Access; Action Access; Action Access; Fault Library]
    (At d plain_platform sigma 5 (Stopped Undefined)).
Proof.
  load_three. eapply More; [apply inspection_passes; intros i j I J; cbn in J; lia|]. out_of_order 0 1.
Qed.
(* The counter advances exactly once, on the comparison in the merge's
   body. The hypothetical comparisons obtain the same refusal in their
   own state, with no request or unwinding on the caller's trace. *)
Local Abbreviation E := (example_platform true).
Lemma costly_realized : forall a b,
  realizes_in E (entered d) (opened d) 0 0 (M.costly E Z.ltb a b) (costly Z.ltb a b).
Proof.
  intros a b. unfold M.costly, costly. apply realizes_sequel; [apply realizes_acquire; reflexivity|].
  intros []. unfold M.by_numbers, numbers. apply realizes_sequel; [apply realizes_load|intro x].
  apply realizes_sequel; [apply realizes_load|intro y]. destruct x, y; first [apply realizes_undefined|apply realizes_ret].
Qed.
Lemma refusal_passes : forall p n s, sorted_range (M.costly E Z.ltb) p n 0 s = Some (Returned s tt) ->
  range_ok d E s (costly Z.ltb) p n.
Proof.
  intros p n s Pass. exact (proj1 (NativeUnrRealize.checked_range E (entered d) (opened d)
    (costly Z.ltb) p n (fun _ => Return (RVal VUnit)) [] s)
    (realizes_checked E (entered d) (opened d) 0 0 _ _ _ _ _ _ _ costly_realized Pass)).
Qed.
Theorem refused_comparison_unexamined :
  NativeUnrTarget.path sorted_host (merging E [2; 1]%Z [3]%Z (costly Z.ltb))
    [Action Access; Action Access; Action Access; Action Access; Action Access;
     Action Access; Action Access; RequestAt 3 0 [Text 16]; Action Unwind]
    (At d E sigma 9 (Stopped (Raised (State (M.two_ranges [2; 1]%Z [3]%Z) 4) AllocationFailure))).
Proof.
  load_three. do 2 (eapply More; [apply inspection_passes; apply refusal_passes; reflexivity|]).
  do 4 (eapply More; [left; split; [exact I|eexists; split; reflexivity]|]). constructor.
Qed.
End Examples.
