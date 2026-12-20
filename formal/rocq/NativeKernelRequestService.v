From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxRepresentation NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelCopyDemands.
Import ListNotations.

Local Open Scope Z_scope.

(* The platform can grow a string beyond the bytes used by its characters.
   Compare the actual request to the corresponding block. Unallocated needs
   keep their place in the stream but do not advance the refusal index. *)
Definition meets_request E op d b :=
  match demand_of E op d with
  | Invalid _ _ => false
  | Enough => true
  | Ask r => (bytes r <=? extent b) && divisible (aligned r) (base b)
  end.

Definition fits_request E op d b : Prop :=
  match demand_of E op d with
  | Invalid _ _ => False
  | Enough => True
  | Ask r => bytes r <= extent b /\ (aligned r | base b)
  end.

Lemma meets_request_exact : forall E op d b,
  meets_request E op d b = true <-> fits_request E op d b.
Proof.
  intros. unfold meets_request, fits_request. destruct (demand_of E op d);
    try (split; auto; discriminate); try tauto.
  now rewrite andb_true_iff, Z.leb_le, divisible_exact.
Qed.

Definition next_ask E op i d :=
  match demand_of E op d with Ask _ => S i | _ => i end.

Fixpoint final_ask E op i ds :=
  match ds with
  | [] => i
  | d :: rest => final_ask E op (next_ask E op i d) rest
  end.

Lemma final_ask_bounds : forall E op ds i,
  (i <= final_ask E op i ds <= i + length ds)%nat.
Proof.
  intros E op ds. induction ds as [|d ds IH]; intro i; cbn [final_ask length]; [lia|].
  specialize (IH (next_ask E op i d)). unfold next_ask in *.
  destruct (demand_of E op d); lia.
Qed.

Lemma final_ask_append : forall E op xs ys i,
  final_ask E op i (xs ++ ys) = final_ask E op (final_ask E op i xs) ys.
Proof.
  intros E op xs ys. induction xs; intros; cbn [app final_ask]; auto.
Qed.

Lemma serve_split : forall E op xs ys i,
  serve E op i (xs ++ ys) =
    match serve E op i xs with
    | Some e => Some e
    | None => serve E op (final_ask E op i xs) ys
    end.
Proof.
  intros E op xs ys. induction xs as [|d xs IH]; intro i; [reflexivity|].
  cbn [app serve final_ask]. unfold next_ask.
  destruct (demand_of E op d) as [a b| |r]; try reflexivity; try apply IH.
  destruct (difference_max <? bytes r); [reflexivity|].
  destruct (refuses E op i r); [reflexivity|apply IH].
Qed.

Lemma first_refusal : forall E op ds i e, serve E op i ds = Some e ->
  exists pre d rest,
    ds = pre ++ d::rest /\ serve E op i pre = None /\
    serve E op (final_ask E op i pre) [d] = Some e.
Proof.
  intros E op ds. induction ds as [|d ds IH]; intros i e Run; [discriminate|].
  change (serve E op i ([d] ++ ds) = Some e) in Run. rewrite serve_split in Run.
  destruct (serve E op i [d]) as [err|] eqn:H.
  - injection Run as ->. exists [], d, ds. auto.
  - destruct (IH _ _ Run) as [pre [next [rest [Eq [Ok Fail]]]]].
    exists ([d] ++ pre), next, rest. rewrite serve_split, H, final_ask_append, Eq. auto.
Qed.

Lemma serve_prefix : forall E op xs ys i,
  serve E op i (xs ++ ys) = None ->
  serve E op i xs = None /\ serve E op (final_ask E op i xs) ys = None.
Proof.
  intros * Run. rewrite serve_split in Run. destruct (serve E op i xs); [discriminate|auto].
Qed.

Lemma fitting_service : forall E op d b i,
  fits_request E op d b -> extent b <= difference_max ->
  serve E op i [d] =
    match demand_of E op d with
    | Ask r => if refuses E op i r then Some AllocationFailure else None
    | _ => None
    end.
Proof.
  intros * Fit Bound. unfold fits_request in Fit. cbn [serve].
  destruct (demand_of E op d) as [a l| |r]; try contradiction; try reflexivity.
  now rewrite (proj2 (Z.ltb_ge difference_max (bytes r)) ltac:(lia)).
Qed.
