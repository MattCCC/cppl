(* The position of a key in the rows of a map under std::less, from what the
   search of the tree found.

   The library looks for a key in the rows of a map from the left
   (NativeUnrLibrary.position): it passes the rows that are before the key
   and says at the first that is not whether the key is before it. The text
   goes down a tree. Where the rows are in the order of their keys the two
   end at the same rank with the same answer: NativeUnrTableRank says what
   the search of the tree ends at (`descent_natural`), and here that is
   shown to be what `position` computes (`position_natural`), so
   `descent_position` gives the library's result from the record of the
   text's search.

   Place under the M7 theorem: the agreement of find, emplace, try_emplace,
   [] and erase of a table under std::less with the map operations of the
   library begins with this equation. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeCxxValue NativeKernelOrderedTable NativeUnrTableLogic NativeUnrTableTree
  NativeUnrTableRank.
From CppL Require NativeUnrLibrary NativeUnrTableInsert.
Import ListNotations.
Local Open Scope list_scope.

Lemma ikind_same : forall c, ikind_eqb c c = true.
Proof. destruct c; cbn [ikind_eqb]; rewrite ?Z.eqb_refl; reflexivity. Qed.
(* The library's std::less of two integers of one kind. *)
Lemma natural_order_ints : forall c x y,
  NativeUnrLibrary.natural_order (VInt c x) (VInt c y) = NativeUnrLibrary.done (Z.ltb x y).
Proof. intros c x y. unfold NativeUnrLibrary.natural_order. rewrite ikind_same. reflexivity. Qed.

(* The rank i with the rows before it less than the key, and either the key
   at the rank (b) or the rows from the rank on greater: what `position`
   gives, counted from j. *)
Theorem position_natural : forall c z (L : list (value * value)) i (b : bool) j,
  Forall (fun row => exists zk, fst row = VInt c zk) L ->
  Forall (fun row => (key_of row < z)%Z) (firstn i L) -> i <= List.length L ->
  (if b then exists v, nth_error L i = Some (VInt c z, v)
   else Forall (fun row => (z < key_of row)%Z) (skipn i L)) ->
  NativeUnrLibrary.position NativeUnrLibrary.natural_order (VInt c z) L j = NativeUnrLibrary.done (j + i, b).
Proof.
  intros c z L. induction L as [|[k v] L IH]; intros i b j Kd Before Le After.
  - cbn [List.length] in Le. assert (Ei : i = 0) by lia. subst i. rewrite Nat.add_0_r.
    destruct b; [destruct After as [v0 Nv]; discriminate Nv | reflexivity].
  - apply Forall_cons_iff in Kd. destruct Kd as [[zk Ek] Kd]. cbn [fst] in Ek. subst k.
    cbn [NativeUnrLibrary.position]. rewrite !natural_order_ints.
    destruct i as [|i].
    + rewrite Nat.add_0_r. destruct b.
      * destruct After as [v0 Nv]. cbn [nth_error] in Nv. injection Nv as Ez Ev. subst zk.
        rewrite Z.ltb_irrefl. reflexivity.
      * cbn [skipn] in After. apply Forall_inv in After. cbn [key_of fst] in After.
        rewrite (proj2 (Z.ltb_ge zk z)) by lia. rewrite (proj2 (Z.ltb_lt z zk) After). reflexivity.
    + cbn [firstn] in Before. apply Forall_cons_iff in Before. destruct Before as [Lt Before].
      cbn [key_of fst] in Lt. rewrite (proj2 (Z.ltb_lt zk z) Lt).
      assert (After' : if b then exists v0, nth_error L i = Some (VInt c z, v0)
                       else Forall (fun row => (z < key_of row)%Z) (skipn i L)) by (destruct b; exact After).
      cbn [List.length] in Le.
      transitivity (NativeUnrLibrary.position NativeUnrLibrary.natural_order (VInt c z) L (S j)); [reflexivity|].
      rewrite (IH i b (S j) Kd Before ltac:(lia) After'). rewrite Nat.add_succ_r. reflexivity.
Qed.

(* The search of the text and the library's, of a table under std::less. *)
Corollary descent_position : forall ks c z t ms i f,
  descent ks (fun o => o = Some (VInt c z)) t ms i f -> natural ms -> kinded c t -> keys_rise (rows t) ->
  NativeUnrLibrary.position NativeUnrLibrary.natural_order (VInt c z) (rows t) 0
  = NativeUnrLibrary.done (i, match f with Some _ => true | None => false end).
Proof.
  intros ks c z t ms i f D Nat Kd Rs. destruct (descent_natural ks c z t ms i f D Nat Kd Rs) as [Before After].
  apply (position_natural c z (rows t) i (match f with Some _ => true | None => false end) 0).
  - exact Kd.
  - exact Before.
  - rewrite NativeUnrTableInsert.rows_cells. exact (descent_within _ _ _ _ _ _ D).
  - destruct f as [a|]; [destruct After as [_ H]; exact H | exact After].
Qed.
