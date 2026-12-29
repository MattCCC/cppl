From Stdlib Require Import List ZArith Arith Bool Sorting.Sorted Lia ConstructiveEpsilon.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelLinearState NativeKernelObjects NativeOrderedTable NativeKernelOrderedTable
  NativeKernelOrderedTableHeights NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableProjection NativeUnrTableTree NativeUnrTableStored
  NativeUnrTableSites NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrSpecialSource NativeUnrTableStorage.
From CppL Require NativeUnrBufferAgreement NativeCxxLogic NativeUnrTableSubtractRelease
  NativeKernelOrderedTableRotate NativeKernelOrderedTableCopy LinearCanonical.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma reads_owners : forall M n parent v t, read_nodes M n parent v = Some t ->
  v = owner_of t /\ nodes_in M parent t.
Proof.
  intros M n. induction n as [|n IH];intros parent v t Read;
  cbn [read_nodes] in Read;
  repeat lazymatch type of Read with
  | match lookup ?a ?B with _ => _ end = _ =>
    destruct (lookup a B) as [[g val]|] eqn:Found;[|discriminate]
  | match ?x with _ => _ end = _ => is_var x;destruct x;try discriminate
  end;try solve [injection Read as <-;split;[reflexivity|exact I]].
  match type of Read with
  | context [if ?flag then _ else _] => destruct flag eqn:Ok;[|discriminate]
  end.
  repeat rewrite andb_true_iff in Ok.
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H; subst
  end.
  match type of Read with
  | context [match read_nodes M n ?p ?l with _ => _ end] =>
    destruct (read_nodes M n p l) as [left|] eqn:Left;[|discriminate];
    destruct (IH _ _ _ Left) as [-> L]
  end.
  match type of Read with
  | context [match read_nodes M n ?p ?r with _ => _ end] =>
    destruct (read_nodes M n p r) as [right|] eqn:Right;[|discriminate];
    destruct (IH _ _ _ Right) as [-> R]
  end.
  injection Read as <-.
  match goal with H : parent_is parent ?p = true |- _ =>
    assert (Pa : p = option_map at_cell parent) by
      (destruct parent as [b|],p as [[a [j|] [|x xs]]|];try discriminate;try reflexivity;
       cbn [parent_is] in H;apply Nat.eqb_eq in H;subst;reflexivity);
    rewrite Pa in Found
  end.
  split;[reflexivity|]. split;[exists g;exact Found|exact (conj L R)].
Qed.

Local Definition both (P Q : Prop) (p : {P}+{~P}) (q : {Q}+{~Q}) : {P /\ Q}+{~ (P /\ Q)}.
Proof. destruct p,q;[left;now split|right;intros [_ H];contradiction|right;intros [H _];contradiction|right;intros [H _];contradiction]. Defined.

Local Definition height_dec t : {heights_ok t}+{~ heights_ok t}.
Proof.
  induction t as [|l L a k v h r R];[left;exact I|].
  exact (both _ _ L (both _ _ R (Z.eq_dec h (NativeKernelOrderedTableRotate.refreshed l r)))).
Defined.
Local Definition balance_dec {A} (t : ordered_tree A) : {avl_balanced t}+{~ avl_balanced t}.
Proof.
  induction t as [|l L x r R];[left;exact I|].
  exact (both _ _ L (both _ _ R (both _ _ (le_dec (tree_height l) (tree_height r+1))
    (le_dec (tree_height r) (tree_height l+1))))).
Defined.
Local Definition fit_dec rs : {rows_fit rs}+{~ rows_fit rs}.
Proof.
  induction rs as [|[a z] rs IH];[left;exact I|].
  exact (both _ _ (both _ _ (Z_lt_dec (Z.of_nat a) (2^32))
    (both _ _ (Z_le_dec (-2^127) z) (Z_lt_dec z (2^127)))) IH).
Defined.
Local Definition ordered_dec rs : {LinearCanonical.increasing rs}+{~ LinearCanonical.increasing rs}.
Proof.
  unfold LinearCanonical.increasing. induction rs as [|x rs IH];[left;constructor|].
  destruct IH as [Tail|No].
  - destruct (Forall_dec (fun y : nat * Z => fst x < fst y) (fun y => lt_dec _ _) rs) as [Less|Bad].
    + left. now constructor.
    + right. intro All. exact (Bad (proj2 (StronglySorted_inv All))).
  - right. intro All. exact (No (proj1 (StronglySorted_inv All))).
Defined.

Fixpoint coefficients (rows : list (value * value)) :=
  match rows with
  | [] => Some []
  | (VInt (KU 32) j,VInt (KI 128) z) :: xs =>
    if (0 <=? j)%Z then option_map (cons (Z.to_nat j,z)) (coefficients xs) else None
  | _ => None end.

Lemma coefficients_encode : forall rs, coefficients (enc_terms rs) = Some rs.
Proof.
  induction rs as [|[a z] rs IH];[reflexivity|]. unfold enc_terms in *. cbn [map fst snd coefficients].
  rewrite (proj2 (Z.leb_le _ _) (Nat2Z.is_nonneg _)),Nat2Z.id,IH. reflexivity.
Qed.
Lemma coefficients_exact : forall xs rs, coefficients xs = Some rs -> xs = enc_terms rs.
Proof.
  induction xs as [|[k v] xs IH]; intros rs Eq;[now injection Eq as <-|].
  cbn [coefficients] in Eq.
  repeat lazymatch type of Eq with
  | match ?x with _ => _ end = _ => is_var x;destruct x;try discriminate
  end.
  match type of Eq with context [Z.leb 0 ?j] =>
    destruct (Z.leb 0 j) eqn:Pos;[|discriminate];apply Z.leb_le in Pos end.
  destruct (coefficients xs) as [ys|] eqn:Tail;[|discriminate].
  injection Eq as <-. cbn [enc_terms map fst snd]. rewrite Z2Nat.id by assumption.
  f_equal. exact (IH ys eq_refl).
Qed.

Lemma names_below : forall M m, NativeCxxLogic.below m M <->
  Forall (fun entry => fst entry < m) M.
Proof.
  intros *;split.
  - intros Small. apply Forall_forall. intros [a cl] Seen.
    assert (Found : exists c, lookup a M = Some c).
    { clear Small. induction M as [|[b v] M IH];[contradiction|].
      cbn [lookup]. destruct (Nat.eqb a b) eqn:Eq;[eexists;reflexivity|].
      destruct Seen as [Same|Rest];[injection Same as -> ->;rewrite Nat.eqb_refl in Eq;discriminate|auto]. }
    destruct Found as [c Get]. exact (Small a c Get).
  - intros All a cl At. exact (proj1 (Forall_forall _ _) All (a,cl)
      (NativeUnrBufferAgreement.lookup_in _ _ _ At)).
Qed.

Definition usable B m t rs :=
  NativeCxxLogic.below m B /\ heights_ok t /\ avl_balanced (NativeKernelOrderedTableHeights.shape t) /\
  rows_fit rs /\ LinearCanonical.increasing rs.
Definition usable_dec B m t rs : {usable B m t rs}+{~ usable B m t rs}.
Proof.
  unfold usable. apply both.
  - destruct (Forall_dec (fun entry : nat * cell => fst entry < m) (fun y => lt_dec _ _) B) as [Ok|Bad].
    + left. now apply names_below.
    + right. intro Ok. exact (Bad (proj1 (names_below _ _) Ok)).
  - exact (both _ _ (height_dec _) (both _ _ (balance_dec _) (both _ _ (fit_dec _) (ordered_dec _)))).
Defined.

Definition donor (B : state) root :=
  match read_nodes (memory B) (List.length (memory B)) None root with
  | Some t =>
    match coefficients (rows t) with
    | Some rs => if usable_dec (memory B) (next B) t rs then Some (t,rs) else None
    | None => None end
  | None => None end.

Lemma donor_valid : forall B root t rs, donor B root = Some (t,rs) ->
  root = owner_of t /\ holds_terms (memory B) t rs /\ NativeCxxLogic.below (next B) (memory B).
Proof.
  intros * Get. unfold donor in Get. destruct (read_nodes _ _ _ _) as [u|] eqn:Read;[|discriminate].
  destruct (coefficients _) as [rows'|] eqn:Rows;[|discriminate].
  destruct (usable_dec _ _ _ _) as [(Small & Height & Balanced & Fit & Sorted)|];[|discriminate].
  injection Get as -> ->. destruct (reads_owners _ _ _ _ _ Read) as [Eq Nodes].
  exact (conj Eq (conj (conj Nodes (conj Height (conj Balanced
    (conj (coefficients_exact _ _ Rows) (conj Fit Sorted))))) Small)).
Qed.

Lemma donor_complete : forall B t rs, holds_terms (memory B) t rs ->
  NativeCxxLogic.below (next B) (memory B) -> donor B (owner_of t) = Some (t,rs).
Proof.
  intros * Held Small. pose proof (unique_terms _ _ _ Held) as Unique.
  destruct Held as (Nodes & Height & Balanced & Rows & Fit & Sorted).
  assert (Names : incl (cells t) (map fst (memory B))).
  { intros a In. destruct (NativeKernelOrderedTableRotate.nodes_in_cells _ _ _ a Nodes In) as (cl & Look).
    exact (in_map fst _ (a,cl) (NativeUnrBufferAgreement.lookup_in _ _ _ Look)). }
  pose proof (NoDup_incl_length Unique Names) as Len. rewrite length_map in Len.
  unfold donor. rewrite (read_nodes_exact _ _ _ Nodes _ Len),Rows,coefficients_encode.
  destruct (usable_dec _ _ _ _);[reflexivity|]. exfalso.
  exact (n (conj Small (conj Height (conj Balanced (conj Fit Sorted))))).
Qed.

Definition argument (h : hstore) l :=
  match spot_fetch h l with
  | Some (VObj c [(f,VMap None (RInt (KU 32)) (RInt (KI 128)) [(u,VUnit)]);(k,VInt (KI 128) z)]) =>
    if Pos.eqb c C_Expression && Pos.eqb f F_terms && Pos.eqb k F_constant then
      option_map (fun pair => (fst pair,snd pair,z)) (donor (blocks h) u)
    else None
  | _ => None end.

Lemma argument_valid : forall h l t rs x, argument h l = Some (t,rs,x) ->
  spot_fetch h l = Some (expression_at t x) /\ holds_terms (memory (blocks h)) t rs /\
  NativeCxxLogic.below (next (blocks h)) (memory (blocks h)).
Proof.
  intros * Read. unfold argument in Read. destruct (spot_fetch h l) as [v|] eqn:Look;[|discriminate].
  repeat lazymatch type of Read with
  | match ?s with _ => _ end = _ => is_var s;destruct s;try discriminate
  end.
  match type of Read with
  | context [if ?flag then _ else _] => destruct flag eqn:Ok;[|discriminate]
  end.
  repeat rewrite andb_true_iff in Ok.
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H; subst
  end.
  destruct (donor _ _) as [[u ys]|] eqn:Get;[|discriminate].
  injection Read as -> -> ->. destruct (donor_valid _ _ _ _ Get) as [-> Rest].
  exact (conj eq_refl Rest).
Qed.

Lemma argument_exact : forall h l t rs x,
  spot_fetch h l = Some (expression_at t x) -> holds_terms (memory (blocks h)) t rs ->
  NativeCxxLogic.below (next (blocks h)) (memory (blocks h)) -> argument h l = Some (t,rs,x).
Proof.
  intros * Get Held Small. unfold argument. rewrite Get.
  change (option_map (fun pair => (fst pair,snd pair,x)) (donor (blocks h) (owner_of t)) = Some (t,rs,x)).
  rewrite (donor_complete _ _ _ Held Small). reflexivity.
Qed.

Definition advance E y :=
  match tstep E kernel_special y with Some (_,z) => z | None => y end.
Definition over E y :=
  match tstep E kernel_special y with Some _ => False | None => True end.
Definition over_dec E y : {over E y} + {~over E y}.
Proof. unfold over. destruct (tstep _ _ _);[right|left];auto. Defined.

Lemma number_of_steps : forall E x es ns y, truns E kernel_special x es ns y ->
  Nat.iter (List.length es) (advance E) x = y.
Proof.
  intros * Run. induction Run as [x|x e y es ns z Step Rest IH];[reflexivity|].
  rewrite length_cons,Nat.iter_succ_r. unfold advance at 2. rewrite Step. exact IH.
Qed.
Lemma no_more : forall E x n, over E x -> Nat.iter n (advance E) x = x.
Proof.
  intros * End. induction n;[reflexivity|]. change (advance E (Nat.iter n (advance E) x) = x). rewrite IHn.
  unfold over in End. unfold advance. destruct (tstep _ _ _);[contradiction|reflexivity].
Qed.
Definition finished E x := exists n, over E (Nat.iter n (advance E) x).
Definition last_state E x (Ends : finished E x) :=
  let n := proj1_sig (constructive_indefinite_ground_description_nat
    (fun n => over E (Nat.iter n (advance E) x)) (fun _ => over_dec E _) Ends) in
  Nat.iter n (advance E) x.

Lemma last_state_exact : forall E x es ns y, truns E kernel_special x es ns y ->
  over E y -> forall Ends, last_state E x Ends = y.
Proof.
  intros * Run End Ends. unfold last_state.
  destruct (constructive_indefinite_ground_description_nat _ _ Ends) as [n Done].
  cbn [proj1_sig]. pose proof (number_of_steps _ _ _ _ _ Run) as Count.
  transitivity (Nat.iter (List.length es+n) (advance E) x).
  - rewrite Nat.iter_add. symmetry. exact (no_more _ _ _ Done).
  - rewrite Nat.add_comm,Nat.iter_add,Count. exact (no_more _ _ _ End).
Qed.

Definition complete (y : tconfig) :=
  match y with
  | TRunning (TReturn v) [] h => TStopped (Returned h v)
  | TUnwound e [] h => TStopped (Raised h e)
  | _ => y end.

Lemma ends_after_copy : forall E h l t rs x y, copied_to E h l t rs x y ->
  exists events notes, truns E kernel_special (copy_start h l) events notes (complete y) /\ over E (complete y).
Proof.
  intros * (es & ns & Run & _ & _ & Case).
  destruct (copy_refusal _ _ _ _) as [e|].
  - destruct Case as (kept & -> & _).
    exists (es ++ [Action Unwind]),(ns ++ []). split;[|exact I].
    eapply truns_trans;[exact Run|]. refine (TNext _ _ _ _ _ [] [] _ _ _);[reflexivity|constructor].
  - destruct Case as (kept & q & fresh & -> & _).
    exists (es ++ [Action Control]),(ns ++ []). split;[|exact I].
    eapply truns_trans;[exact Run|]. refine (TNext _ _ _ _ _ [] [] _ _ _);[reflexivity|constructor].
Qed.
Lemma copy_finishes : forall E h l t rs x, argument h l = Some (t,rs,x) -> finished E (copy_start h l).
Proof.
  intros * Good. destruct (argument_valid _ _ _ _ _ Good) as (Read & Held & Low).
  destruct (copy_result E h l t rs x Read Held Low) as [y Done].
  destruct (ends_after_copy _ _ _ _ _ _ _ Done) as (es & ns & Run & End).
  exists (List.length es). rewrite (number_of_steps _ _ _ _ _ Run). exact End.
Qed.

(* Choose a number of steps constructively from termination of the
   actual copy. Every such count gives the same stopped state. *)
Definition evaluate_as E h l result :=
  match result as r return argument h l = r -> option tconfig with
  | Some (t,rs,x) => fun Eq => Some (last_state E (copy_start h l) (copy_finishes E h l t rs x Eq))
  | None => fun _ => None end.
Definition evaluate E h l := evaluate_as E h l (argument h l) eq_refl.

Theorem evaluates : forall E h l t rs x, spot_fetch h l = Some (expression_at t x) ->
  holds_terms (memory (blocks h)) t rs -> NativeCxxLogic.below (next (blocks h)) (memory (blocks h)) ->
  exists y, copied_to E h l t rs x y /\ evaluate E h l = Some (complete y).
Proof.
  intros * Read Held Low. destruct (copy_result E h l t rs x Read Held Low) as [y Done].
  exists y. split;[exact Done|].
  destruct (ends_after_copy _ _ _ _ _ _ _ Done) as (es & ns & Run & End).
  pose proof (argument_exact _ _ _ _ _ Read Held Low) as Ok.
  unfold evaluate. generalize (eq_refl (argument h l)).
  generalize (argument h l) at 2 3. intros parsed Eq.
  destruct parsed as [[[u rows] z]|];[|congruence]. cbn [evaluate_as]. f_equal.
  exact (last_state_exact _ _ _ _ _ Run End _).
Qed.

(* The successful constructor has already installed a unique owner in
   a fresh header. Keep the actual owner during return. On failure the
   constructor's unwind has already reclaimed every partial node. *)
Definition taken (r : heap) (y : tconfig) :=
  match y with
  | TStopped (Returned full (HLoc (Slot (Place q None [])))) =>
    let B := blocks full in
    match read_table (memory B) q with
    | Some t =>
      Some (Heap (headers r) (blocks (NativeUnrTableSubtractRelease.shed_header q full))
        (operation full) (asked full) (Some t))
    | None => None end
  | TStopped (Raised saved _) =>
    Some (Heap (headers r) (blocks saved) (operation saved) (asked saved) None)
  | _ => None end.
Definition copied E r h l :=
  match evaluate E h l with Some y => taken r y | None => None end.

Theorem carried_copy : forall E r h l t rs x, spot_fetch h l = Some (expression_at t x) ->
  holds_terms (memory (blocks h)) t rs -> NativeCxxLogic.below (next (blocks h)) (memory (blocks h)) ->
  exists y after, copied_to E h l t rs x y /\ copied E r h l = Some after /\
    match copy_refusal E (next (client h)) rs x with
    | Some e => exists saved, y = TUnwound e [] saved /\ memory (space after) = memory (blocks h) /\ outgoing after = None
    | None => exists full q fresh,
        y = ready_header full q /\ outgoing after = Some fresh /\
        NativeKernelOrderedTableCopy.copy_of t fresh /\ rows fresh = enc_terms rs /\
        space after = blocks (NativeUnrTableSubtractRelease.shed_header q full) /\
        NativeUnrTableSubtractRelease.transferred E full q fresh rs x
    end.
Proof.
  intros * Get Held Low. destruct (evaluates E h l t rs x Get Held Low) as [y [Done Last]].
  pose proof Done as (_ & _ & _ & _ & _ & Case).
  unfold copied. rewrite Last.
  destruct (copy_refusal _ _ _ _) as [e|] eqn:Decision.
  - destruct Case as (saved & -> & _ & Mem). eexists. eexists. split;[exact Done|].
    split;[reflexivity|]. exists saved. exact (conj eq_refl (conj Mem eq_refl)).
  - destruct Case as (full & q & fresh & -> & _ & Copy & Table & Rows).
    cbn [complete ready_header taken at_cell]. rewrite (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Table)))).
    eexists. eexists. split;[exact Done|]. split;[reflexivity|].
    exists full,q,fresh. split;[reflexivity|]. split;[reflexivity|]. split;[exact Copy|].
    split;[exact Rows|]. split;[reflexivity|].
    apply (NativeUnrTableSubtractRelease.transfer_result _ _ _ _ _ _ _ Table).
    destruct Held as (_ & _ & _ & _ & Fit & _). exact (held_table _ _ _ _ _ _ Table Rows Fit).
Qed.
