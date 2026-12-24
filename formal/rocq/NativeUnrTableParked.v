(* The rows the kernel puts into the tables that TypedTermOrder sorts, made
   from the text where the member stands with the storage of the row granted.

   Under an order of the program emplace and try_emplace hand their run over
   at that point (NativeUnrTableMembers.puts, the case Park), since client
   code has run in the comparisons and may have left its part of the store in
   any state. The kernel has three such calls:
   - `variables_.emplace(std::move(key), index)`: the key is moved out of the
     caller's object and the index copied (`variables_parked`);
   - `divisions_.try_emplace(TypedTerm{type, quotient_term}, true)`: the key
     is moved out of the temporary of the call (`divisions_parked`);
   - `values_.emplace(key, expression)`: the key and the Expression are
     copied, each as one operation at the client's clock; the table of the
     Expression is copied by its own copy constructor (`values_parked`).
   Each theorem goes from there to the end of the member. Its premises are
   what the places of the two arguments hold in the store there is then, and
   for a move the store after the write to the key's place, which is the
   write the library makes at the same place. A host has the first because the
   order function writes no object of its caller (NativeUnrTableUses), the
   second from the run of the library.

   What is left at the end is said by `put_end`: the exception of a refused
   copy with the storage the copy left, or the answer of the member and the
   table with the row at the rank where the search ended, its node named. For
   values_ the store after the row is `expression_taken`: the new tree lies in
   fresh cells, and where a request was refused no node of it is left.

   Place under the M7 theorem: with NativeUnrTableSites this discharges the
   row of every call of the kernel, so that a host carries no premise about
   rows; NativeUnrTableAgreement compares the ends with the library's. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemovePure NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals
  NativeUnrTableInsert NativeUnrTableMembers NativeUnrTableClone NativeUnrTableValues NativeUnrTableStored
  NativeUnrTableSites.
Import ListNotations.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* A write to an object of the caller. *)

(* A spot that is not in the storage of the containers. *)
Fixpoint off_storage (l : spot) : Prop := match l with Slot _ => False | Seen l => off_storage l | _ => True end.
Lemma assign_behind : forall n (J A M : list (nat * cell)) p v, root p < n -> Forall (fun a : nat * cell => n <= fst a) J ->
  assign false (J ++ A) p v = Some M -> exists A2, M = J ++ A2 /\ assign false A p v = Some A2.
Proof.
  intros n J A M p v Lt HJ H. unfold assign in *.
  assert (La : lookup (root p) (J ++ A) = lookup (root p) A).
  { clear H. induction HJ as [|[j c] J Hj HJ IH]; [reflexivity|]. cbn [app fst] in *. rewrite lookup_cons_ne by lia. exact IH. }
  rewrite La in H. destruct (lookup (root p) A) as [c|]; [|discriminate H]. destruct (current p c); [|discriminate H].
  destruct (path_set (NativeCxxValue.path p) v (contents c)) as [w|]; [|discriminate H]. injection H as <-. eexists. split; [|reflexivity].
  clear La. induction HJ as [|[j d] J Hj HJ IH]; [reflexivity|]. cbn [app fst] in *. rewrite update_cons_ne by lia. rewrite IH. reflexivity.
Qed.
Lemma assigned_off : forall C A J n1 Bs op q n l v h2, off_storage l -> outer n l ->
  Forall (fun a : nat * cell => n <= fst a) J ->
  spot_assign false (HStore C (State (J ++ A) n1) Bs op q) l v = Some h2 ->
  exists C2 A2, h2 = HStore C2 (State (J ++ A2) n1) Bs op q /\ next C2 = next C /\
    spot_assign false (HStore C (State A n) Bs op q) l v = Some (HStore C2 (State A2 n) Bs op q).
Proof.
  intros C A J n1 Bs op q n l v h2. induction l as [p|p|p|l IH]; intros Off Out HJ H; cbn [off_storage outer] in *.
  - cbn [spot_assign autos memory next client blocks operation asked] in *.
    destruct (assign false (J ++ A) p v) as [M|] eqn:Ea; [|discriminate H]. injection H as <-.
    destruct (assign_behind n J A M p v Out HJ Ea) as (A2 & -> & Eb). exists C, A2. rewrite Eb. repeat split.
  - contradiction.
  - cbn [spot_assign autos memory next client blocks operation asked] in *.
    destruct (assign false (memory C) p v) as [M|] eqn:Ea; [|discriminate H]. injection H as <-.
    exists (State M (next C)), A. repeat split.
  - exact (IH Off Out HJ H).
Qed.

(* ------------------------------------------------------------------------ *)
(* The end of a member that has put a row, or failed to make it, from the store the row was made in. *)
Definition put_end (ans : nat -> hrv) (cq gq : nat) (t : tree) (J A2 : list (nat * cell)) (n1 i : nat) (h2 : hstore)
    (x : ending (value * value)) (h' : hstore) (r : ending hrv) : Prop :=
  client h' = client h2 /\ memory (autos h') = J ++ A2 /\ n1 <= next (autos h') /\
  below (next (blocks h')) (memory (blocks h')) /\
  match x with
  | Thrown e => r = Thrown e /\ blocks h' = blocks h2
  | Normal row =>
      let b := next (blocks h2) in
      r = Normal (ans b) /\ next (blocks h') = S b /\
      map fst (memory (blocks h')) = b :: map fst (memory (blocks h2)) /\
      touches (b :: cq :: cells t) (memory (blocks h2)) (memory (blocks h')) /\
      exists t', table_in (memory (blocks h')) cq gq t' /\
        rows t' = insert_at i row (rows t) /\ cells t' = insert_at i b (cells t)
  end.

Section Parked.
Variable E : platform.
Local Abbreviation does := (twp E kernel_table).

Lemma parked_closes : forall T ans B cq gq t J n1 i k K J1 n2 k1 K1 (row : tprog value) h1
    (Q : list note -> hstore -> ending value -> Prop) (R : list mark -> tconfig -> Prop),
  ascends E T ans B cq gq s_table [] [] s_root None t J n1 i k K J1 n2 k1 K1 -> table_in B cq gq t ->
  does row h1 Q ->
  (forall ns h2 r, Q ns h2 r -> exists A2 (x : ending (value * value)),
     r = match x with Normal e => Normal (VPair (fst e) (snd e)) | Thrown e => Thrown e end /\
     memory (autos h2) = J1 ++ A2 /\ n2 <= next (autos h2) /\
     (forall a, In a (cq :: cells t) -> lookup a (memory (blocks h2)) = lookup a B) /\
     below (next (blocks h2)) (memory (blocks h2)) /\
     forall h' r', put_end ans cq gq t J A2 n1 i h2 x h' r' ->
       opens E kernel_table T (lands k K h' r') (fun ms' => R (noting ns ++ ms'))) ->
  opens E kernel_table T (TRunning (row k1) K1 h1) R.
Proof.
  intros T ans B cq gq t J n1 i k K J1 n2 k1 K1 row h1 Q R G Tb W Post.
  eapply ascends_row; [exact G | apply twp_otwp; exact W |].
  intros ms h2 r (ns & -> & HQ). destruct (Post ns h2 r HQ) as (A2 & x & Er & Ea & Le & Fr & Bl & Next).
  exists A2, x. repeat (split; [assumption|]). intros h' r' Gr. apply Next. unfold grown in Gr. unfold put_end.
  destruct Gr as (Ec & _ & _ & Em & Ln & Gr). split; [exact Ec|]. split; [exact Em|]. split; [exact Ln|].
  destruct x as [row0|e].
  - destruct Gr as (-> & Nx & Nm & To & t' & Lq' & Nt' & Rw & Cl & Hh' & Av' & _).
    assert (Tb2 : table_in (memory (blocks h2)) cq gq t).
    { destruct Tb as (Lq & Nt & Rest). split; [rewrite (Fr cq (or_introl eq_refl)); exact Lq|]. split; [|exact Rest].
      eapply nodes_in_frame; [|exact Nt]. intros c Ic. exact (Fr c (or_intror Ic)). }
    split.
    + intros a cl La. rewrite Nx. destruct (in_dec Nat.eq_dec a (next (blocks h2) :: cq :: cells t)) as [I0|O0].
      * destruct Tb2 as (Lq & Nt & _). destruct I0 as [E0|[E0|I0]]; [subst a; lia | |].
        -- subst a. pose proof (Bl _ _ Lq). lia.
        -- destruct (nodes_in_cells _ _ _ _ Nt I0) as [y Ly]. pose proof (Bl _ _ Ly). lia.
      * rewrite (To a O0) in La. pose proof (Bl _ _ La). lia.
    + split; [reflexivity|]. split; [exact Nx|]. split; [exact Nm|]. split; [exact To|]. exists t'.
      split; [exact (table_grown _ _ cq gq t t' _ i Tb2 Bl Lq' Nt' Hh' Av' Cl) | split; assumption].
  - destruct Gr as (-> & Eb). split; [rewrite Eb; exact Bl | split; [reflexivity | exact Eb]].
Qed.

(* ------------------------------------------------------------------------ *)
(* A key that is moved out of its place: variables_ and divisions_. *)
Definition key_taken (ks : spot) (kv : value) : list note := looked ks kv ++ wrote false ks (moved_from kv).
Lemma moved_key_row : forall T h h1 ks w s u rest x ns2, i_key T = RClass C_TypedTerm ->
  spot_fetch h ks = Some (enc_typed w s u) -> spot_assign false h ks (moved_from (enc_typed w s u)) = Some h1 ->
  does (mapped false T rest) h1 (fun ns h' r => ns = ns2 /\ h' = h1 /\ r = Normal x) ->
  does (row_of false T (HMove ks) rest) h (fun ns h' r =>
    ns = key_taken ks (enc_typed w s u) ++ ns2 /\ h' = h1 /\ r = Normal (VPair (enc_typed w s u) x)).
Proof.
  intros T h h1 ks w s u rest x ns2 Ek Fe As W. set (kv := enc_typed w s u) in *.
  apply (row_made E T (HMove ks) rest h (fun ns h' r => ns = key_taken ks kv /\ h' = h1 /\ r = Normal kv)).
  - rewrite Ek. eapply twp_mono; [exact (into_moved E _ kv ks h (typed_key w s u) (whole_typed w s u) Fe (fun _ => ex_intro _ h1 As))|].
    intros ns h' r (-> & Hm). change (is_scalar kv) with false in Hm. cbv iota in Hm. destruct Hm as (-> & Eh).
    rewrite As in Eh. injection Eh as <-. repeat split.
  - intros ns h2 v (-> & -> & Ev). injection Ev as ->. split; [exact (whole_inert E kv (whole_typed w s u))|].
    eapply twp_mono; [exact W|]. intros ns3 h3 r (-> & -> & ->). repeat split.
  - intros ns h2 e (_ & _ & Er). discriminate Er.
Qed.
Lemma index_mapped : forall T h vs i, i_value T = RInt (KU 32) -> fits_index i -> spot_fetch h vs = Some (V_index i) ->
  does (mapped false T [HLoc vs]) h (fun ns h' r => ns = looked vs (V_index i) /\ h' = h /\ r = Normal (V_index i)).
Proof.
  intros T h vs i Ev Fi Fe. destruct (simple_index i Fi) as (Ty & Wh & Ow & _). unfold mapped. rewrite Ev.
  eapply twp_mono; [exact (into_object E _ _ vs h Ty Wh Fe)|]. intros ns h' r (ns' & -> & C). unfold copied in C. rewrite Ow in C.
  destruct C as (-> & -> & ->). rewrite app_nil_r. repeat split.
Qed.

Lemma moved_key_parked : forall T ans B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q ks w s u rest x ns2 h2
    (R : list mark -> tconfig -> Prop),
  ascends E T ans B cq gq s_table [] [] s_root None t J n1 i k K J1 n2 k1 K1 -> table_in B cq gq t -> below m B ->
  i_key T = RClass C_TypedTerm -> Forall (fun a : nat * cell => n <= fst a) J1 -> outer n ks -> off_storage ks ->
  let h := HStore C (State (J1 ++ A) n2) (State B m) op q in
  spot_fetch h ks = Some (enc_typed w s u) -> spot_assign false h ks (moved_from (enc_typed w s u)) = Some h2 ->
  does (mapped false T rest) h2 (fun ns h' r => ns = ns2 /\ h' = h2 /\ r = Normal x) ->
  (forall A2 h' r', memory (autos h2) = J1 ++ A2 -> put_end ans cq gq t J A2 n1 i h2 (Normal (enc_typed w s u, x)) h' r' ->
     opens E kernel_table T (lands k K h' r') (fun ms' => R (noting (key_taken ks (enc_typed w s u) ++ ns2) ++ ms'))) ->
  opens E kernel_table T (TRunning (row_of false T (HMove ks) rest k1) K1 h) R.
Proof.
  intros T ans B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q ks w s u rest x ns2 h2 R G Tb Bl Ek HJ Out Off h Fe As W Next.
  apply (parked_closes T ans B cq gq t J n1 i k K J1 n2 k1 K1 _ h _ R G Tb (moved_key_row T h h2 ks w s u rest x ns2 Ek Fe As W)).
  intros ns h3 r (-> & -> & ->). destruct (assigned_off C A J1 n2 (State B m) op q n ks _ h2 Off Out HJ As) as (C2 & A2 & E2 & Nx & _).
  exists A2, (Normal (enc_typed w s u, x)). split; [reflexivity|]. rewrite E2. cbn [autos memory next blocks].
  split; [reflexivity|]. split; [apply le_n|]. split; [reflexivity|]. split; [exact Bl|].
  intros h' r' Pe. rewrite <- E2 in Pe. apply (Next A2 h' r'); [rewrite E2; reflexivity | exact Pe].
Qed.

(* variables_.emplace(std::move(key), index). *)
Theorem variables_parked : forall ans B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q ks vs w s u x h2
    (R : list mark -> tconfig -> Prop),
  ascends E T_variables ans B cq gq s_table [] [] s_root None t J n1 i k K J1 n2 k1 K1 -> table_in B cq gq t -> below m B ->
  Forall (fun a : nat * cell => n <= fst a) J1 -> outer n ks -> off_storage ks ->
  let h := HStore C (State (J1 ++ A) n2) (State B m) op q in
  spot_fetch h ks = Some (enc_typed w s u) -> spot_assign false h ks (moved_from (enc_typed w s u)) = Some h2 ->
  spot_fetch h2 vs = Some (V_index x) -> fits_index x ->
  (forall A2 h' r', memory (autos h2) = J1 ++ A2 -> put_end ans cq gq t J A2 n1 i h2 (Normal (var_row (w, s, u, x))) h' r' ->
     opens E kernel_table T_variables (lands k K h' r')
       (fun ms' => R (noting (key_taken ks (enc_typed w s u) ++ looked vs (V_index x)) ++ ms'))) ->
  opens E kernel_table T_variables (TRunning (row_of false T_variables (HMove ks) [HLoc vs] k1) K1 h) R.
Proof.
  intros ans B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q ks vs w s u x h2 R G Tb Bl HJ Out Off h Fe As Fv Fx Next.
  exact (moved_key_parked T_variables ans B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q ks w s u [HLoc vs] (V_index x) _ h2 R
           G Tb Bl eq_refl HJ Out Off Fe As (index_mapped T_variables h2 vs x eq_refl Fx Fv) Next).
Qed.
(* divisions_.try_emplace(TypedTerm{type, quotient_term}, true): the key is the temporary n of the call. *)
Theorem divisions_parked : forall ans B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q g w s u
    (R : list mark -> tconfig -> Prop),
  ascends E T_divisions ans B cq gq s_table [] [] s_root None t J n1 i k K J1 n2 k1 K1 -> table_in B cq gq t -> below m B ->
  Forall (fun a : nat * cell => S n <= fst a) J1 ->
  let h := HStore C (State (J1 ++ (n, Cell g (enc_typed w s u)) :: A) n2) (State B m) op q in
  let h2 := HStore C (State (J1 ++ (n, Cell g (moved_from (enc_typed w s u))) :: A) n2) (State B m) op q in
  (forall h' r', put_end ans cq gq t J ((n, Cell g (moved_from (enc_typed w s u))) :: A) n1 i h2
                   (Normal (division_row (w, s, u))) h' r' ->
     opens E kernel_table T_divisions (lands k K h' r') R) ->
  opens E kernel_table T_divisions
    (TRunning (row_of false T_divisions (HMove (Auto (at_cell n))) [HVal (VBool true)] k1) K1 h) R.
Proof.
  intros ans B m cq gq t J n1 i k K J1 n n2 k1 K1 C A op q g w s u R G Tb Bl HJ h h2 Next.
  assert (La : forall v, lookup n (J1 ++ (n, Cell g v) :: A) = Some (Cell g v)).
  { intros v. clear - HJ. induction HJ as [|[j c] J1 Hj HJ IH]; [apply lookup_cons_eq|]. cbn [app fst] in *.
    rewrite lookup_cons_ne by lia. exact IH. }
  assert (As : spot_assign false h (Auto (at_cell n)) (moved_from (enc_typed w s u)) = Some h2).
  { unfold h, h2. generalize (moved_from (enc_typed w s u)). intros gone.
    cbn [spot_assign autos memory next client blocks operation asked]. rewrite (assign_cell _ _ _ _ gone (La _)).
    replace (update n (Cell g gone) (J1 ++ (n, Cell g (enc_typed w s u)) :: A))
      with (J1 ++ (n, Cell g gone) :: A); [reflexivity|].
    clear - HJ. induction HJ as [|[j c] J1 Hj HJ IH]; [symmetry; apply update_cons_eq|]. cbn [app fst] in *.
    rewrite update_cons_ne by lia. rewrite <- IH. reflexivity. }
  apply (moved_key_parked T_divisions ans B m cq gq t J n1 i k K J1 (S n) n2 k1 K1 C _ op q (Auto (at_cell n)) w s u
           [HVal (VBool true)] (VBool true) [] h2 R G Tb Bl eq_refl HJ (Nat.lt_succ_diag_r n) I
           (fetch_cell _ _ _ _ (La _)) As).
  - exact (into_value E (RInt KBool) (VBool true) h2 (typed_int KBool 1 eq_refl)).
  - intros A2 h' r' Ea Pe. apply (opens_mono E kernel_table T_divisions _ R); [|intros ms y H; exact H].
    apply Next. unfold h2 in Ea. cbn [autos memory] in Ea. apply app_inv_head in Ea. subst A2. exact Pe.
Qed.

(* ------------------------------------------------------------------------ *)
(* A key and an Expression that are copied: values_. *)

(* The copy of an Expression at the client's clock: nothing is asked for one
   without terms; otherwise the operation begins at the clock, which moves,
   and the storage of a row is asked for each term. *)
Definition expression_taken (t : tree) (rs : list (nat * Z)) (k : Z) (h : hstore) (ns : list note) (h' : hstore)
    (r : ending value) : Prop :=
  let c := next (client h) in let v := enc_expression rs k in
  ns = (if owns_storage v then Acquired c [] None :: each_asked E c 0 (copy_needs v) else []) /\
  client h' = State (memory (client h)) (if owns_storage v then S c else c) /\
  memory (autos h') = memory (autos h) /\ next (autos h) <= next (autos h') /\ expression_left E t rs k h c 0 h' r.
Lemma typed_expression : forall t k, typed (RClass C_Expression) (expression_at t k).
Proof. intros t k. apply typed_of; [discriminate | reflexivity]. Qed.
Theorem expression_object : forall h vs t rs k, spot_fetch h vs = Some (expression_at t k) ->
  holds_terms (memory (blocks h)) t rs -> below (next (blocks h)) (memory (blocks h)) ->
  does (into kernel_shape kernel_layout false (RClass C_Expression) (HLoc vs)) h (fun ns h' r =>
    exists ns', ns = looked vs (expression_at t k) ++ ns' /\ expression_taken t rs k h ns' h' r).
Proof.
  intros h vs t rs k Fe Ht Bl. pose proof (typed_expression t k) as Ty.
  rewrite (into_is_obtain _ _ (proj1 Ty)). intros kk K. unfold sequel, obtain, load.
  eapply reach_load; [exact Fe | reflexivity |].
  assert (Ec : copy kernel_shape false (expression_at t k) = if stores (expression_at t k)
                 then fun k0 => TOpen (duplicate kernel_shape (expression_at t k) k0) else done (expression_at t k)) by reflexivity.
  unfold sequel. rewrite Ec, expression_stores.
  destruct t as [|l a kv v hh r].
  - unfold done. cbv beta iota. rewrite (proj2 Ty). apply reach_here. exists h, (Normal (expression_at Leaf k)). split; [reflexivity|]. exists [].
    split; [reflexivity|]. pose proof Ht as (_ & _ & _ & Er & _). destruct rs as [|r0 rs]; [|discriminate Er].
    unfold expression_taken. cbn [enc_expression owns_storage enc_terms map]. destruct h as [[M c] [A n] [B m] op q].
    cbn [client autos blocks memory next operation asked]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [apply le_n|]. unfold expression_left. rewrite expression_needs. cbn [List.length List.repeat serve].
    exists Leaf, []. cbn [blocks memory next cells List.length preorder app rev map seq]. repeat split; try exact (proj1 Ht); try lia;
      destruct Ht as (? & ? & ? & ? & ? & ?); assumption.
  - pose proof Ht as (_ & _ & _ & Er & _). assert (Ow : owns_storage (enc_expression rs k) = true).
    { rewrite expression_owns. destruct rs as [|r0 rs]; [cbn [rows] in Er; destruct (rows l); discriminate Er | reflexivity]. }
    eapply reach_step; [reflexivity | exact I |]. cbn [tnoted].
    apply (reach_twp E kernel_table _ _ _ _ _ _ _ (expression_copied E (started h) (Branch l a kv v hh r) rs k Ht Bl)).
    intros ns h' x (-> & Ec' & Em & Le & Lf). unfold expression_left in Lf. cbn [started operation asked blocks autos client] in *.
    destruct (serve E (next (client h)) 0 (copy_needs (enc_expression rs k))) as [e|] eqn:Sv.
    + destruct Lf as (-> & Eb & Lb). cbn [lands]. apply reach_here. exists h', (Thrown e). split; [reflexivity|].
      eexists. split; [rewrite app_nil_r; reflexivity|]. unfold expression_taken. rewrite Ow. split; [reflexivity|].
      split; [exact Ec'|]. split; [exact Em|]. split; [exact Le|]. unfold expression_left. rewrite Sv. repeat split; assumption.
    + destruct Lf as (t' & L & -> & Rest). cbn [lands]. rewrite (proj2 (typed_expression t' k)).
      apply reach_here. exists h', (Normal (expression_at t' k)). split; [reflexivity|].
      eexists. split; [rewrite app_nil_r; reflexivity|]. unfold expression_taken. rewrite Ow. split; [reflexivity|].
      split; [exact Ec'|]. split; [exact Em|]. split; [exact Le|]. unfold expression_left. rewrite Sv. exists t', L.
      split; [reflexivity | exact Rest].
Qed.

(* The row: the copy of the key, then that of the Expression. *)
Definition values_made (ks vs : spot) (w : nat) (s : bool) (u : Syntax.term) (t : tree) (rs : list (nat * Z)) (k : Z) (h : hstore)
    (ns : list note) (h' : hstore) (r : ending value) : Prop :=
  exists ns1 h1 r1, copied E (enc_typed w s u) h ns1 h1 r1 /\
  match r1 with
  | Thrown e => ns = looked ks (enc_typed w s u) ++ ns1 /\ h' = h1 /\ r = Thrown e
  | Normal _ => exists ns2 r2, ns = (looked ks (enc_typed w s u) ++ ns1) ++ looked vs (expression_at t k) ++ ns2 /\
      expression_taken t rs k h1 ns2 h' r2 /\
      r = match r2 with Normal v => Normal (VPair (enc_typed w s u) v) | Thrown e => Thrown e end
  end.
Theorem values_row : forall h ks vs w s u t rs k, spot_fetch h ks = Some (enc_typed w s u) ->
  spot_fetch h vs = Some (expression_at t k) -> holds_terms (memory (blocks h)) t rs ->
  below (next (blocks h)) (memory (blocks h)) ->
  does (row_of false T_values (HLoc ks) [HLoc vs]) h (values_made ks vs w s u t rs k h).
Proof.
  intros h ks vs w s u t rs k Fk Fv Ht Bl. set (kv := enc_typed w s u) in *.
  apply (row_made E T_values (HLoc ks) [HLoc vs] h (fun ns h' r => exists ns', ns = looked ks kv ++ ns' /\ copied E kv h ns' h' r)).
  - exact (into_object E (RClass C_TypedTerm) kv ks h (typed_key w s u) (whole_typed w s u) Fk).
  - intros ns h1 x (ns1 & -> & C1). destruct (copied_keeps E _ _ _ _ _ C1) as (Ea & Eb & Em & Nx & Er).
    assert (Ex : x = kv).
    { destruct (if owns_storage kv then serve E (next (client h)) 0 (copy_needs kv) else None); [discriminate Er|].
      injection Er as ->. reflexivity. }
    subst x. split; [exact (whole_inert E kv (whole_typed w s u))|].
    assert (Fv1 : spot_fetch h1 vs = Some (expression_at t k)).
    { rewrite <- Fv. clear - Ea Eb Em. induction vs as [p|p|p|l IH]; cbn [spot_fetch]; congruence. }
    rewrite <- Eb in Ht, Bl.
    eapply twp_mono; [exact (expression_object h1 vs t rs k Fv1 Ht Bl)|].
    intros ns2 h2 r2 (ns3 & -> & Tk). exists ns1, h1, (Normal kv). split; [exact C1|]. exists ns3, r2.
    split; [reflexivity|]. split; [exact Tk | reflexivity].
  - intros ns h1 e (ns1 & -> & C1). exists ns1, h1, (Thrown e). split; [exact C1|]. repeat split.
Qed.

(* values_.emplace(key, expression). *)
Theorem values_parked : forall ans B m cq gq t J n1 i k K J1 n2 k1 K1 C A op q ks vs w s u te rs x
    (R : list mark -> tconfig -> Prop),
  ascends E T_values ans B cq gq s_table [] [] s_root None t J n1 i k K J1 n2 k1 K1 -> table_in B cq gq t -> below m B ->
  let h := HStore C (State (J1 ++ A) n2) (State B m) op q in
  spot_fetch h ks = Some (enc_typed w s u) -> spot_fetch h vs = Some (expression_at te x) -> holds_terms B te rs ->
  (forall ns h2 h' r' (e : ending (value * value)),
     values_made ks vs w s u te rs x h ns h2 (match e with Normal p => Normal (VPair (fst p) (snd p)) | Thrown d => Thrown d end) ->
     put_end ans cq gq t J A n1 i h2 e h' r' ->
     opens E kernel_table T_values (lands k K h' r') (fun ms' => R (noting ns ++ ms'))) ->
  opens E kernel_table T_values (TRunning (row_of false T_values (HLoc ks) [HLoc vs] k1) K1 h) R.
Proof.
  intros ans B m cq gq t J n1 i k K J1 n2 k1 K1 C A op q ks vs w s u te rs x R G Tb Bl h Fk Fv Ht Next.
  apply (parked_closes T_values ans B cq gq t J n1 i k K J1 n2 k1 K1 _ h _ R G Tb (values_row h ks vs w s u te rs x Fk Fv Ht Bl)).
  intros ns h2 r Hm. pose proof Hm as Hm0. destruct Hm as (ns1 & h1 & r1 & C1 & Hr).
  destruct (copied_keeps E _ _ _ _ _ C1) as (Ea & Eb & Em & Nx & Er1).
  destruct r1 as [v1|e].
  - destruct Hr as (ns2 & r2 & -> & (_ & _ & Ea2 & Le2 & Lf) & ->). unfold expression_left in Lf.
    rewrite Ea, Eb in *. cbn [h autos blocks memory next] in Ea2, Le2, Lf.
    destruct (serve E (next (client h1)) 0 (copy_needs (enc_expression rs x))) as [e|].
    + destruct Lf as (-> & Eb2 & Lb). exists A, (Thrown e). split; [reflexivity|]. split; [exact Ea2|]. split; [exact Le2|].
      rewrite Eb2. split; [reflexivity|]. split; [exact (below_le _ _ _ Bl Lb)|].
      intros h' r' Pe. exact (Next _ h2 h' r' (Thrown e) Hm0 Pe).
    + destruct Lf as (t' & L & -> & Co & Ht' & Eb2 & Nm & Pre & Nx2). exists A, (Normal (enc_typed w s u, expression_at t' x)).
      split; [reflexivity|]. split; [exact Ea2|]. split; [exact Le2|]. rewrite Eb2, Nx2. rewrite Pre in Nm.
      assert (Up : forall c, In c (map fst L) -> m <= c < m + List.length (cells te)) by (intros c; exact (named L m _ c Nm)).
      split; [|split].
      * intros a Ia. apply lookup_over. intros Il. pose proof (Up a Il) as Ua. destruct Tb as (Lq & Nd & _).
        destruct Ia as [<-|Ia]; [pose proof (Bl _ _ Lq); lia|].
        destruct (nodes_in_cells _ _ _ _ Nd Ia) as [y Ly]. pose proof (Bl _ _ Ly). lia.
      * apply (below_over m); [exact Bl | lia | intros c Ic; pose proof (Up c Ic); lia].
      * intros h' r' Pe. exact (Next _ h2 h' r' (Normal (enc_typed w s u, expression_at t' x)) Hm0 Pe).
  - destruct Hr as (-> & -> & ->). exists A, (Thrown e). rewrite Ea, Eb. split; [reflexivity|].
    split; [reflexivity|]. split; [apply le_n|]. split; [reflexivity|]. split; [exact Bl|].
    intros h' r' Pe. exact (Next _ h1 h' r' (Thrown e) Hm0 Pe).
Qed.
End Parked.
