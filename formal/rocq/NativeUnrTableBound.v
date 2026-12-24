(* The bound on the height of a table that the theorems of insert and remove
   take as a premise (depth t < 2^28), proved for a table whose keys are
   distinct integers of one kind of at most 32 bits: there are then at most
   2^32 rows, and an AVL tree of that many rows is lower than 68
   (NativeOrderedBalance.avl_height_bounded).

   Those are the tables under std::less with uint32_t keys (`coefficients`,
   `terms` and `ranges_` of the kernel): the keys are distinct because the
   rows are in the order of the integers. For an order of the program the
   machine does not number the keys, and the number of rows is bounded only by
   what the client can ask for; there the premise stays with a host, as a
   clause of its `strays`.

   Place under the M7 theorem: this takes the premise away from the natural
   tables; nothing here is about the machine. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeCxxValue NativeKernelOrderedTable NativeKernelOrderedTableHeights.
Import ListNotations.
Local Open Scope list_scope.

Local Abbreviation tshape := NativeKernelOrderedTableHeights.shape.

(* Distinct integers of a range are no more than the range holds. *)
Lemma distinct_in_range : forall (zs : list Z) lo (n : nat), NoDup zs ->
  Forall (fun z => (lo <= z < lo + Z.of_nat n)%Z) zs -> List.length zs <= n.
Proof.
  intros zs lo n ND F.
  apply (Nat.le_trans _ (List.length (map (fun i => (lo + Z.of_nat i)%Z) (seq 0 n)))).
  - apply NoDup_incl_length; [exact ND|]. intros z Hz. rewrite Forall_forall in F. specialize (F z Hz).
    apply in_map_iff. exists (Z.to_nat (z - lo)). split; [lia|]. apply in_seq. lia.
  - rewrite length_map, length_seq. apply le_n.
Qed.
(* A function that is one to one on a list keeps it free of repetitions. *)
Lemma nodup_map_on : forall A B (f : A -> B) l, (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  NoDup l -> NoDup (map f l).
Proof.
  intros A B f l Inj ND. induction ND as [|x l Hx ND IH]; cbn [map]; constructor.
  - intros Hin. apply in_map_iff in Hin. destruct Hin as (y & Ey & Hy).
    apply Hx. rewrite (Inj x y (or_introl eq_refl) (or_intror Hy) (eq_sym Ey)). exact Hy.
  - apply IH. intros a b Ha Hb. apply Inj; right; assumption.
Qed.

(* The rows of a table whose keys are distinct integers of one kind, each in a range of 2^bits. *)
Theorem natural_rows_bounded : forall t c lo bits,
  Forall (fun row => exists z, fst row = VInt c z /\ (lo <= z < lo + 2 ^ Z.of_nat bits)%Z) (rows t) ->
  NoDup (map fst (rows t)) -> List.length (rows t) <= 2 ^ bits.
Proof.
  intros t c lo bits F ND.
  pose (zof := fun v : value => match v with VInt _ z => z | _ => lo end).
  assert (Keys : forall v, In v (map fst (rows t)) ->
            exists z, v = VInt c z /\ (lo <= z < lo + 2 ^ Z.of_nat bits)%Z).
  { intros v Hv. apply in_map_iff in Hv. destruct Hv as (row & <- & Hr).
    rewrite Forall_forall in F. exact (F row Hr). }
  rewrite <- (length_map fst (rows t)), <- (length_map zof (map fst (rows t))).
  apply (distinct_in_range _ lo (2 ^ bits)).
  - apply nodup_map_on; [|exact ND]. intros x y Hx Hy Exy.
    destruct (Keys x Hx) as (zx & -> & _). destruct (Keys y Hy) as (zy & -> & _).
    unfold zof in Exy. rewrite Exy. reflexivity.
  - apply Forall_forall. intros z Hz. apply in_map_iff in Hz. destruct Hz as (v & <- & Hv).
    destruct (Keys v Hv) as (zv & -> & Rg). unfold zof. rewrite Nat2Z.inj_pow. exact Rg.
Qed.

(* An AVL tree of at most 2^bits rows with its heights right is lower than 2 * (bits + 2). *)
Theorem depth_bounded : forall t bits, heights_ok t -> avl_balanced (tshape t) ->
  List.length (rows t) <= 2 ^ bits -> (depth t < 2 * Z.of_nat (bits + 2))%Z.
Proof.
  intros t bits Hh Av Len. rewrite (depth_height t Hh).
  assert (H : tree_height (tshape t) < 2 * (bits + 2)).
  { apply avl_height_bounded; [exact Av|]. rewrite rows_shape.
    replace (bits + 2) with (S (S bits)) by lia. rewrite !Nat.pow_succ_r'.
    pose proof (Nat.pow_nonzero 2 bits ltac:(lia)). lia. }
  lia.
Qed.

(* The premise of insert and remove, for keys that are distinct integers of at most 32 bits. *)
Corollary natural_depth : forall t c lo, heights_ok t -> avl_balanced (tshape t) ->
  Forall (fun row => exists z, fst row = VInt c z /\ (lo <= z < lo + 2 ^ 32)%Z) (rows t) ->
  NoDup (map fst (rows t)) -> (depth t < 2 ^ 28)%Z.
Proof.
  intros t c lo Hh Av F ND.
  pose proof (depth_bounded t 32 Hh Av (natural_rows_bounded t c lo 32 F ND)) as H.
  assert (S68 : (2 * Z.of_nat (32 + 2) < 2 ^ 28)%Z) by reflexivity.
  clear - H S68. lia.
Qed.
