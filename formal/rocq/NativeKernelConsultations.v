From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxRepresentation NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelSubscriptAllocation NativeKernelRequestService.
Import ListNotations.

(* Trace only requests where serve calls the refusal policy. A length
   failure, a request for more bytes than any object can have, an inline
   value and a suffix after refusal are unobserved. *)
Fixpoint consultations E op i ds : list (nat * request) :=
  match ds with
  | [] => []
  | d :: tail =>
    match demand_of E op d with
    | Invalid _ _ => []
    | Enough => consultations E op i tail
    | Ask r =>
      if Z.ltb difference_max (bytes r) then []
      else (i,r) :: if refuses E op i r then [] else consultations E op (S i) tail
    end
  end.

Definition agrees_on E op i ds deny :=
  forall j r, In (j,r) (consultations E op i ds) -> deny op j r = refuses E op j r.

Lemma policy_demand : forall E deny op d,
  demand_of (allocation_policy E deny) op d = demand_of E op d.
Proof. intros. destruct d; reflexivity. Qed.

Lemma policy_index : forall E deny op ds i,
  final_ask (allocation_policy E deny) op i ds = final_ask E op i ds.
Proof.
  intros E deny op ds. induction ds; intros i; [reflexivity|].
  cbn [final_ask]. unfold next_ask. rewrite policy_demand. apply IHds.
Qed.

Lemma consultation_append : forall E op pre tail i,
  consultations E op i (pre ++ tail) = consultations E op i pre ++
    match serve E op i pre with
    | None => consultations E op (final_ask E op i pre) tail
    | Some _ => []
    end.
Proof.
  intros E op pre. induction pre as [|d pre IH]; intros tail i; [reflexivity|].
  cbn [app consultations serve final_ask]. unfold next_ask.
  destruct (demand_of E op d) as [a l| |r]; try reflexivity; try apply IH.
  destruct (Z.ltb difference_max (bytes r)); [reflexivity|].
  destruct (refuses E op i r); [reflexivity|]. cbn [app]. now rewrite IH.
Qed.

Lemma consultation_order : forall E op ds i j r,
  nth_error (consultations E op i ds) j = Some r -> fst r = i + j.
Proof.
  intros E op ds. induction ds as [|d ds IH]; intros i j x Read.
  - destruct j; discriminate.
  - cbn [consultations] in Read.
    destruct (demand_of E op d) as [a l| |r] eqn:D; try solve [destruct j; discriminate | eapply IH; exact Read].
    destruct (Z.ltb difference_max (bytes r)); [destruct j; discriminate|].
    destruct j as [|j]; cbn [nth_error] in Read.
    + injection Read as <-. cbn. lia.
    + destruct (refuses E op i r); [destruct j; discriminate|].
      specialize (IH (S i) _ _ Read). lia.
Qed.

Theorem consulted_policy : forall E op ds i deny,
  agrees_on E op i ds deny ->
  serve (allocation_policy E deny) op i ds = serve E op i ds /\
  consultations (allocation_policy E deny) op i ds = consultations E op i ds.
Proof.
  intros E op ds. induction ds as [|d ds IH]; intros i deny Agree; [split; reflexivity|].
  unfold agrees_on in Agree. cbn [consultations] in Agree.
  cbn [serve consultations]. rewrite policy_demand.
  destruct (demand_of E op d) as [a l| |r] eqn:D.
  - split; reflexivity.
  - exact (IH _ _ Agree).
  - destruct (Z.ltb difference_max (bytes r)); [split; reflexivity|].
    change (refuses (allocation_policy E deny) op i r) with (deny op i r).
    rewrite (Agree i r (or_introl eq_refl)).
    destruct (refuses E op i r); [split; reflexivity|].
    destruct (IH (S i) deny (fun j q InQ => Agree j q (or_intror InQ))) as [Same Trace].
    now rewrite Same, Trace.
Qed.
