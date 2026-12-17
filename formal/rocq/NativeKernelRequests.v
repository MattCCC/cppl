(* Storage for a copy of a native argument. The library's element and text
   limits already held for the source, including its nested objects. The
   chosen capacity can still be too large in bytes, or the allocator can
   refuse an actual request. Keep the operation, part and size together. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation.
Import ListNotations.
Local Open Scope Z_scope.

Definition copy_failure (E : platform) (op : nat) (ds : list need) (e : exception_kind) : Prop :=
  exists d r, In d ds /\ demand_of E op d = Ask r /\
    ((e = AllocationFailure /\ valid_request r /\ exists part, refuses E op part r = true) \/
     (e = ArrayLengthFailure (Some (bytes r, difference_max)) /\ difference_max < bytes r)).

Lemma serve_copy_failure : forall E op ds part e,
  Forall (fun d => forall a l, demand_of E op d <> Invalid a l) ds ->
  serve E op part ds = Some e -> copy_failure E op ds e.
Proof.
  intros E op ds part e H. revert part.
  induction H as [|d ds Hd _ IH]; intros part S; cbn [serve] in S; [discriminate|].
  assert (next_need : forall i, serve E op i ds = Some e -> copy_failure E op (d :: ds) e).
  { intros i D. destruct (IH i D) as (x & r & I & A & X).
    exists x, r. split; [right; exact I | split; assumption]. }
  destruct (demand_of E op d) as [a l| |r] eqn:D.
  - contradiction (Hd a l eq_refl).
  - exact (next_need _ S).
  - destruct (Z.ltb_spec difference_max (bytes r)) as [B|B].
    + injection S as <-. exists d, r. split; [left; reflexivity|]. split; [exact D|]. right. auto.
    + destruct (refuses E op part r) eqn:R; [|exact (next_need _ S)].
      injection S as <-. exists d, r. split; [left; reflexivity|]. split; [exact D|].
      left. split; [reflexivity|]. split; [|exists part; exact R].
      destruct (demand_sized E op d r D) as [[L _] A]. split; [split; assumption | exact A].
Qed.

Theorem argument_copy_failure : forall E low underlying v op part e,
  native E low underlying [v] -> serve E op part (copy_needs v) = Some e ->
  copy_failure E op (copy_needs v) e.
Proof.
  intros E low underlying v op part e H S.
  pose proof (native_copy_length E low underlying [v] op H) as L.
  cbn [flat_map] in L. rewrite app_nil_r in L. exact (serve_copy_failure _ _ _ _ _ L S).
Qed.
