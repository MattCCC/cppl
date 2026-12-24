(* What the kernel keeps in its tables, and the premises of the contracts of
   ordered_table.hpp on it.

   The kernel declares six tables, instances of five types: `coefficients` of
   certificate.cpp and `terms` of an Expression (T_terms), and of the Builder
   ranges_ (T_ranges), variables_ (T_variables), divisions_ (T_divisions) and
   values_ (T_values). `member_tables` reads the four types of the members and
   that of `terms` off the declarations in the parsed text.

   The rows are the ones NativeKernelLinearState writes the state of the
   linear procedure with: `enc_terms`, `range_row`, `var_row`, `division_row`
   and `value_row`. Of them the contracts ask
   - that the end of a row frees no node (`inert`: remove, delete, clone);
   - that a copy of a row asks for nothing (`plain_rows`: clone);
   - under std::less that the keys are integers of one kind (`kinded`), in the
     order of the rows (`keys_rise`) and few enough for the depth
     (`depth t < 2 ^ 28`).
   Each is proved for the tables it is true of: the first of all but values_,
   the second of T_terms, the only tables the kernel copies
   (NativeUnrTableUses), the third of the two under std::less. For the tables
   an order of the program sorts the depth follows from a count of rows up to
   2 ^ 62 (`compared_depth`); nothing in the text bounds that count, so it
   stays a premise of their contracts and a host has to give it.

   values_ maps to an Expression, which holds a table. The end of such a row
   frees the nodes of that table: `value_row_owns` shows that `inert` is false
   of it, so the contracts that ask for `inert` say nothing about values_. The
   kernel erases no row of it and copies it nowhere (NativeUnrTableUses), and
   its end has a theorem of its own (NativeUnrTableEnds.values_end).

   An Expression is copied as a whole. In this machine its `terms` is planted
   (`expression_at`), and its copy runs the copy constructor of the table:
   `expression_copied` says that it asks exactly what the library's copy of
   the same Expression asks, one need after the other, makes a tree with the
   same rows in fresh nodes, and leaves no node behind where it is refused.
   The one member after the table is an integer, so no later part of the copy
   can fail.

   Place under the M7 theorem: these discharge the premises of
   NativeUnrTableGoals, NativeUnrTableRead and NativeUnrTableMembers at the
   uses in the kernel; NativeUnrTableSites puts them together. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation Sorted.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelLinearState
  NativeKernelOrderedTable NativeKernelOrderedTableHeights NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals
  NativeUnrTableRank NativeUnrTableBound NativeUnrTableClone NativeUnrTableValues.
From CppL Require Syntax NativeKernelLinear NativeUnrBufferLogic.
Import ListNotations.
Local Open Scope list_scope.

Local Abbreviation tshape := NativeKernelOrderedTableHeights.shape.

(* ------------------------------------------------------------------------ *)
(* The tables. *)
Definition T_terms : instance := Instance (RInt (KU 32)) (RInt (KI 128)) None.
Definition T_ranges : instance := Instance (RInt (KU 32)) (RPair (RInt (KI 128)) (RInt (KI 128))) None.
Definition T_variables : instance := Instance (RClass C_TypedTerm) (RInt (KU 32)) (Some C_TypedTermOrder).
Definition T_divisions : instance := Instance (RClass C_TypedTerm) (RInt KBool) (Some C_TypedTermOrder).
Definition T_values : instance := Instance (RClass C_TypedTerm) (RClass C_Expression) (Some C_TypedTermOrder).

(* The type a table is declared with. *)
Definition table_type (T : instance) : rty := RMap (i_order T) (i_key T) (i_value T).
(* The members of a class that are tables, with their types. *)
Definition tables_of (c : sym) : list (sym * rty) :=
  match kernel_layout c with
  | Some fs => flat_map (fun f => match snd (fst f) with RMap _ _ _ => [(fst (fst f), snd (fst f))] | _ => [] end) fs
  | None => []
  end.
Theorem member_tables :
  tables_of C_Expression = [(F_terms, table_type T_terms)] /\
  tables_of C_Builder = [(F_variables_, table_type T_variables); (F_values_, table_type T_values);
                         (F_divisions_, table_type T_divisions); (F_ranges_, table_type T_ranges)].
Proof. split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* Terms are whole: strings, integers, vectors and variants of them. *)
Lemma whole_encoded : forall A (enc : A -> value) l, Forall (fun a => whole (enc a) = true) l ->
  forallb whole (map enc l) = true.
Proof. intros A enc l H. apply forallb_forall. intros v I0. apply in_map_iff in I0 as (a & <- & Ia). rewrite Forall_forall in H. auto. Qed.
Ltac whole_parts known :=
  repeat first
    [ reflexivity | known
    | rewrite whole_object; cbn [forallb snd map]; rewrite ?andb_true_iff; repeat split
    | rewrite whole_vector; cbn [forallb map]; rewrite ?andb_true_iff; repeat split
    | match goal with |- whole (VAlt _ ?v) = true => change (whole v = true) end
    | apply whole_encoded ].
Lemma whole_type : forall T, whole (enc_ty T) = true.
Proof.
  induction T using Syntax.ty_ind'; try reflexivity; rewrite ?enc_ty_value, ?enc_ty_indexed; whole_parts ltac:(assumption).
Qed.
Lemma whole_term : forall t, whole (enc_of_term t) = true.
Proof.
  induction t using Syntax.term_ind'; try reflexivity;
    rewrite ?enc_term_call, ?enc_term_prim, ?enc_term_proj, ?enc_term_elem, ?enc_term_fprim;
    whole_parts ltac:(first [assumption | apply whole_type]).
Qed.
Lemma whole_typed : forall w s t, whole (enc_typed w s t) = true.
Proof. intros w s t. unfold enc_typed. rewrite whole_object. cbn [forallb snd]. rewrite whole_term. reflexivity. Qed.

(* A value that converts to its own type as itself. *)
Lemma typed_of : forall t v, t <> RSpan -> coerce kernel_layout conversion_depth t v = Some v -> typed t v.
Proof.
  intros t v N H. split; [exact N|]. intros batch k.
  assert (G : given Construct (coerce kernel_layout conversion_depth t v) k = k v) by (rewrite H; reflexivity).
  destruct t; try exact G; destruct v; try exact G.
  - destruct xs as [|[] [|[] [|]]]; try exact G; destruct i; exact G.
  - destruct (listed_vector kernel_layout 11 t xs H).
Qed.
Lemma index_kind : forall n, fits_index n -> in_kind (KU 32) (Z.of_nat n) = true.
Proof. intros n H. unfold in_kind, fits_index in *. apply andb_true_iff. rewrite Z.leb_le, Z.ltb_lt. lia. Qed.
Lemma coerce_int : forall c z, in_kind c z = true -> coerce kernel_layout conversion_depth (RInt c) (VInt c z) = Some (VInt c z).
Proof. intros c z H. change (Some (VInt c (convert c z)) = Some (VInt c z)). rewrite (convert_in_kind _ _ H). reflexivity. Qed.
Lemma typed_int : forall c z, in_kind c z = true -> typed (RInt c) (VInt c z).
Proof. intros c z H. apply typed_of; [discriminate | exact (coerce_int c z H)]. Qed.
Lemma typed_range : forall a b, typed (RPair (RInt (KI 128)) (RInt (KI 128))) (VPair (V_wide a) (V_wide b)).
Proof. intros a b. apply typed_of; [discriminate | reflexivity]. Qed.
Lemma typed_key : forall w s t, typed (RClass C_TypedTerm) (enc_typed w s t).
Proof. intros w s t. apply typed_of; [discriminate | reflexivity]. Qed.

(* ------------------------------------------------------------------------ *)
Section Rows.
Variable E : platform.

Definition rows_inert (t : tree) : Prop := Forall (fun row => inert E (fst row) /\ inert E (snd row)) (rows t).
Lemma inert_int : forall c z, inert E (VInt c z).
Proof. intros c z. apply whole_inert. reflexivity. Qed.
Lemma inert_encoded : forall A (row : A -> value * value) t l, rows t = map row l ->
  (forall a, whole (fst (row a)) = true /\ whole (snd (row a)) = true) -> rows_inert t.
Proof.
  intros A row t l Er W. unfold rows_inert. rewrite Er. apply Forall_map. apply Forall_forall. intros a _.
  destruct (W a). split; apply whole_inert; assumption.
Qed.

(* The tables under std::less. *)
Theorem terms_inert : forall t rs, rows t = enc_terms rs -> rows_inert t.
Proof. intros t rs Er. apply (inert_encoded _ _ t rs Er). intros a. split; reflexivity. Qed.
Theorem ranges_inert : forall t rt, rows t = map range_row rt -> rows_inert t.
Proof. intros t rt Er. apply (inert_encoded _ _ t rt Er). intros a. split; reflexivity. Qed.
(* Those an order of the program sorts. *)
Theorem variables_inert : forall t vt, rows t = map var_row vt -> rows_inert t.
Proof. intros t vt Er. apply (inert_encoded _ _ t vt Er). intros [[[w s] u] i]. split; [apply whole_typed | reflexivity]. Qed.
Theorem divisions_inert : forall t dt, rows t = map division_row dt -> rows_inert t.
Proof. intros t dt Er. apply (inert_encoded _ _ t dt Er). intros [[w s] u]. split; [apply whole_typed | reflexivity]. Qed.

(* The one instance that is copied. *)
Theorem terms_plain : forall t rs, rows t = enc_terms rs -> rows_fit rs -> plain_rows E T_terms t.
Proof.
  intros t rs Er Fit. unfold plain_rows. split; [discriminate|]. split; [discriminate|]. rewrite Er.
  unfold rows_fit in Fit. rewrite every_forall in Fit. unfold enc_terms. apply Forall_map.
  eapply Forall_impl; [|exact Fit]. intros [v z] [Fv Fz]. cbn [fst snd] in Fv, Fz |- *.
  split; [intros k; reflexivity|]. split; [intros k; reflexivity|].
  split; [exact (coerce_int _ _ (index_kind _ Fv))|].
  split; [exact (coerce_int _ _ (proj2 (NativeKernelLinear.wide_in_kind z) Fz))|].
  split; [reflexivity|]. split; [reflexivity|]. split; apply inert_int.
Qed.
End Rows.

(* Keys under std::less. *)
Definition indexed (t : tree) (ns : list nat) : Prop := map fst (rows t) = map (fun n => V_index n) ns.
Lemma terms_indexed : forall t rs, rows t = enc_terms rs -> indexed t (map fst rs).
Proof. intros t rs Er. unfold indexed, enc_terms in *. rewrite Er, !map_map. reflexivity. Qed.
Lemma ranges_indexed : forall t rt, rows t = map range_row rt -> indexed t (map fst rt).
Proof. intros t rt Er. unfold indexed. rewrite Er, !map_map. reflexivity. Qed.
Theorem indexed_kinded : forall t ns, indexed t ns -> kinded (KU 32) t.
Proof.
  intros t ns H. unfold kinded. apply Forall_forall. intros row I0. pose proof (in_map fst _ _ I0) as Ik.
  unfold indexed in H. rewrite H in Ik. apply in_map_iff in Ik as (n & <- & _). exists (Z.of_nat n). reflexivity.
Qed.
Lemma sorted_mapped : forall A B (f : A -> B) (P : A -> A -> Prop) (Q : B -> B -> Prop) l,
  (forall a b, P a b <-> Q (f a) (f b)) -> StronglySorted P l <-> StronglySorted Q (map f l).
Proof.
  intros A B f P Q l Iff. induction l as [|a l IH]; [split; constructor|]. cbn [map]. split; intros S; inversion S as [|x xs Sl Fa]; subst.
  - constructor; [exact (proj1 IH Sl)|]. apply Forall_map. eapply Forall_impl; [|exact Fa]. intros b. apply Iff.
  - constructor; [exact (proj2 IH Sl)|]. rewrite Forall_map in Fa. eapply Forall_impl; [|exact Fa]. intros b. apply Iff.
Qed.
Theorem indexed_rise : forall t ns, indexed t ns -> StronglySorted lt ns -> keys_rise (rows t).
Proof.
  intros t ns H S. unfold keys_rise. pose (num := fun v : value => match v with VInt _ z => z | _ => 0%Z end).
  apply (sorted_mapped _ _ fst _ (fun x y => (num x < num y)%Z)); [intros a b; reflexivity|].
  unfold indexed in H. rewrite H. apply (sorted_mapped _ _ (fun n => V_index n) lt); [|exact S]. intros a b. cbn [num]. lia.
Qed.
Theorem indexed_depth : forall t ns, heights_ok t -> avl_balanced (tshape t) -> indexed t ns ->
  StronglySorted lt ns -> Forall fits_index ns -> (depth t < 2 ^ 28)%Z.
Proof.
  intros t ns Hh Av H S Fit. apply (natural_depth t (KU 32) 0 Hh Av).
  - apply Forall_forall. intros row I0. pose proof (in_map fst _ _ I0) as Ik. unfold indexed in H. rewrite H in Ik.
    apply in_map_iff in Ik as (n & <- & In). rewrite Forall_forall in Fit. pose proof (Fit n In) as Fn. unfold fits_index in Fn.
    exists (Z.of_nat n). split; [reflexivity | lia].
  - unfold indexed in H. rewrite H. apply nodup_map_on.
    + intros a b _ _ Eab. injection Eab as Eab. apply Nat2Z.inj. exact Eab.
    + clear - S. induction S as [|a l S IH F]; constructor; [|exact IH]. intros I0. rewrite Forall_forall in F.
      pose proof (F a I0). lia.
Qed.
(* An order of the program: nothing bounds the rows but their number. *)
Theorem compared_depth : forall t, heights_ok t -> avl_balanced (tshape t) ->
  (Z.of_nat (List.length (rows t)) <= 2 ^ 62)%Z -> (depth t < 2 ^ 28)%Z.
Proof.
  intros t Hh Av Len. pose proof (depth_bounded t 62 Hh Av) as D.
  assert (L62 : List.length (rows t) <= 2 ^ 62).
  { apply Nat2Z.inj_le. rewrite Nat2Z.inj_pow. exact Len. }
  specialize (D L62). assert (S64 : (2 * Z.of_nat (62 + 2) < 2 ^ 28)%Z) by reflexivity. clear - D S64. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* An Expression: its table is in the nodes of the tree t. *)
Definition expression_at (t : tree) (k : Z) : value :=
  VObj C_Expression [(F_terms, planted (i_order T_terms) (i_key T_terms) (i_value T_terms) (owner_of t)); (F_constant, V_wide k)].

(* What the library's copy of the same Expression asks: the storage of a row for each term. *)
Lemma expression_needs : forall rs k,
  copy_needs (enc_expression rs k) = List.repeat (Row (i_key T_terms) (i_value T_terms)) (List.length rs).
Proof.
  intros rs k. unfold copy_needs, enc_expression. cbn [copy_demands]. unfold and_then at 1.
  match goal with |- fst (if snd ?d then _ else _) = _ =>
    assert (D : d = (List.repeat (Row (i_key T_terms) (i_value T_terms)) (List.length rs), true)) end.
  { induction rs as [|[v z] rs IH]; [reflexivity|]. cbn [enc_terms map List.length List.repeat fst snd].
    unfold and_then at 1. cbn [snd fst]. unfold and_then at 1. cbn [snd fst copy_demands]. unfold and_then at 1.
    cbn [snd fst app]. fold (enc_terms rs). rewrite IH. reflexivity. }
  rewrite D. cbn [snd fst]. unfold and_then. cbn. rewrite app_nil_r. reflexivity.
Qed.
Lemma expression_owns : forall rs k, owns_storage (enc_expression rs k) = match rs with [] => false | _ => true end.
Proof. intros [|r rs] k; reflexivity. Qed.
Lemma expression_copies : forall rs k, copying (enc_expression rs k) = CopyOk.
Proof.
  intros rs k. unfold enc_expression. cbn [copying].
  assert (D : forall l, (fix rows (rs : list (value * value)) := match rs with
      | [] => CopyOk | (a, b) :: rs => match copying a with
        | CopyOk => match copying b with CopyOk => rows rs | r => r end | r => r end end) (enc_terms l) = CopyOk).
  { induction l as [|[v z] l IH]; [reflexivity | exact IH]. }
  rewrite D. reflexivity.
Qed.
Lemma expression_stores : forall t k, stores (expression_at t k) = match t with Leaf => false | Branch _ _ _ _ _ _ => true end.
Proof. intros [|l a kk v h r] k; reflexivity. Qed.

(* The counterexample to `inert` for the rows of values_. *)
Lemma reach_inv : forall (E : platform) x (P : tconfig -> Prop), reach E kernel_table x (fun _ => P) ->
  P x \/ exists e y, tstep E kernel_table x = Some (e, y) /\ defined e /\ reach E kernel_table y (fun _ => P).
Proof.
  intros E x P (es & ns & y & Run & Def & H). inversion Run as [w|w e z es' ns' w' S Run']; subst; [left; exact H|].
  right. inversion Def as [|e0 l De Des]; subst. exists e, z. split; [exact S|]. split; [exact De|].
  exists es', ns', y. auto.
Qed.
Theorem value_row_owns : forall (E : platform) t k, t <> Leaf -> ~ inert E (expression_at t k).
Proof.
  intros E t k N H. destruct t as [|l a kk v h r]; [contradiction N; reflexivity|].
  pose (h0 := HStore (State [] 0) (State [] 0) (State [] 0) 0 0).
  specialize (H TResume [] h0 (fun _ y => y = TRunning TResume [] h0)
                (reach_here E kernel_table (TRunning TResume [] h0) (fun _ y => y = TRunning TResume [] h0) eq_refl)).
  repeat (apply reach_inv in H; destruct H as [H|(e & y & S & De & H)];
          [discriminate H | cbn in S; unfold twrong in S; injection S as <- <-; first [contradiction De | clear De]]).
Qed.

(* ------------------------------------------------------------------------ *)
(* The copy of an Expression. *)
Section Copy.
Variable E : platform.
Local Abbreviation does := (twp E kernel_table).

(* What is on record of a run was answered by the platform. *)
Lemma twp_answered : forall A (m : tprog A) h (Q : list note -> hstore -> ending A -> Prop), does m h Q ->
  does m h (fun ns h' r => Q ns h' r /\ Forall (tanswered E) ns).
Proof.
  intros A m h Q W k K. destruct (W k K) as (es & ns & y & Run & Def & (h' & r & -> & HQ)).
  exists es, ns, (lands k K h' r). split; [exact Run|]. split; [exact Def|]. exists h', r. split; [reflexivity|].
  split; [exact HQ | exact (truns_answered E kernel_table _ _ _ _ Run)].
Qed.

(* The requests of clone are the needs of the copy, one by one. *)
Lemma claims_each : forall T op step n q, step = asks E op [Row (i_key T) (i_value T)] ->
  Forall (tanswered E) (claims T op q step n) ->
  each_asked E op q (List.repeat (Row (i_key T) (i_value T)) n) = claims T op q step n /\
  each_counts E op q (List.repeat (Row (i_key T) (i_value T)) n) = n * step /\
  serve E op q (List.repeat (Row (i_key T) (i_value T)) n) = None.
Proof.
  intros T op step n q Es. revert q. induction n as [|n IH]; intros q H; [repeat split|].
  rewrite claims_S in H |- *. apply Forall_cons_iff in H as [Hd Tl]. cbn [tanswered] in Hd. destruct (IH _ Tl) as (I1 & I2 & I3).
  cbn [List.repeat each_asked each_counts]. rewrite <- Hd, <- Es, I1, I2.
  split; [reflexivity|]. split; [reflexivity|].
  change (Row (i_key T) (i_value T) :: List.repeat (Row (i_key T) (i_value T)) n)
    with ([Row (i_key T) (i_value T)] ++ List.repeat (Row (i_key T) (i_value T)) n).
  rewrite serve_app, <- Hd, <- Es. exact I3.
Qed.
Lemma refusal_each : forall T op step n j q e, step = asks E op [Row (i_key T) (i_value T)] -> j < n ->
  Forall (tanswered E) (claims T op q step j ++ [Claimed op (q + j * step) [Row (i_key T) (i_value T)] (Some e)]) ->
  each_asked E op q (List.repeat (Row (i_key T) (i_value T)) n)
    = claims T op q step j ++ [Claimed op (q + j * step) [Row (i_key T) (i_value T)] (Some e)] /\
  each_counts E op q (List.repeat (Row (i_key T) (i_value T)) n) = S j * step /\
  serve E op q (List.repeat (Row (i_key T) (i_value T)) n) = Some e.
Proof.
  intros T op step n j q e Es Lt H.
  replace n with (j + S (n - S j)) by lia. rewrite repeat_app. apply Forall_app in H as [H1 H2].
  destruct (claims_each T op _ j q Es H1) as (I1 & I2 & I3).
  apply Forall_cons_iff in H2 as [Hd _]. cbn [tanswered] in Hd.
  assert (As : asks E op (List.repeat (Row (i_key T) (i_value T)) j) = j * step).
  { rewrite <- I2. symmetry. apply each_counts_all. exact I3. }
  rewrite each_asked_app, each_counts_app, serve_app, I1, I2, I3, As. cbn [List.repeat each_asked each_counts].
  change (Row (i_key T) (i_value T) :: List.repeat (Row (i_key T) (i_value T)) (n - S j))
    with ([Row (i_key T) (i_value T)] ++ List.repeat (Row (i_key T) (i_value T)) (n - S j)).
  rewrite serve_app, <- Hd, <- Es. split; [reflexivity|]. split; [lia | reflexivity].
Qed.

(* The tree in the storage that an Expression of the kernel holds. *)
Definition holds_terms (M : list (nat * cell)) (t : tree) (rs : list (nat * Z)) : Prop :=
  nodes_in M None t /\ heights_ok t /\ avl_balanced (tshape t) /\ rows t = enc_terms rs /\
  rows_fit rs /\ LinearCanonical.increasing rs.
Lemma holds_depth : forall M t rs, holds_terms M t rs -> (depth t < 2 ^ 28)%Z.
Proof.
  intros M t rs (_ & Hh & Av & Er & Fit & Inc). apply (indexed_depth t (map fst rs) Hh Av (terms_indexed t rs Er)).
  - apply (sorted_mapped _ _ fst (fun a b => (fst a < fst b)%nat)); [reflexivity | exact Inc].
  - unfold rows_fit in Fit. rewrite every_forall in Fit. apply Forall_map. eapply Forall_impl; [|exact Fit]. intros r [H _]. exact H.
Qed.

Definition expression_left (t : tree) (rs : list (nat * Z)) (k : Z) (h : hstore) (op q : nat) (h' : hstore) (r : ending value) : Prop :=
  match serve E op q (copy_needs (enc_expression rs k)) with
  | None => exists t' L, r = Normal (expression_at t' k) /\ copy_of t t' /\ holds_terms (memory (blocks h')) t' rs /\
      memory (blocks h') = L ++ memory (blocks h) /\ map fst L = rev (preorder t') /\
      preorder t' = seq (next (blocks h)) (List.length (cells t)) /\
      next (blocks h') = next (blocks h) + List.length (cells t)
  | Some e => r = Thrown e /\ memory (blocks h') = memory (blocks h) /\ next (blocks h) <= next (blocks h')
  end.
Theorem expression_copied : forall h t rs k, holds_terms (memory (blocks h)) t rs ->
  below (next (blocks h)) (memory (blocks h)) ->
  does (duplicate kernel_shape (expression_at t k)) h (fun ns h' r =>
    ns = each_asked E (operation h) (asked h) (copy_needs (enc_expression rs k)) /\ client h' = client h /\
    memory (autos h') = memory (autos h) /\ next (autos h) <= next (autos h') /\
    expression_left t rs k h (operation h) (asked h) h' r).
Proof.
  intros [C [A n] [B m] op q] t rs k Ht Bl. pose proof (holds_depth _ _ _ Ht) as Dp.
  destruct Ht as (Nt & Hh & Av & Er & Fit & Inc). cbn [blocks memory autos next operation asked client] in *.
  assert (Len : List.length (cells t) = List.length rs).
  { rewrite <- NativeUnrTableInsert.rows_cells, Er. unfold enc_terms. apply length_map. }
  unfold expression_at. rewrite duplicate_object. cbn [duplicate_fields]. intros kk K. unfold sequel.
  change (duplicate kernel_shape (planted (i_order T_terms) (i_key T_terms) (i_value T_terms) (owner_of t))) with
    (with_auto (VObj (table_class kernel_shape) [(root_field kernel_shape, owner_of t)]) (fun l =>
       (r <- call true T_terms (copy_constructor kernel_shape) [HLoc l] ; x <- read r ;
        match x with VObj _ [(_, fresh)] => done (planted (i_order T_terms) (i_key T_terms) (i_value T_terms) fresh)
                   | _ => fault Construct end)%tprog)).
  unfold with_auto, sequel, call. apply reach_begin. cbv beta iota delta [pushed]. cbn [autos next memory client blocks operation asked].
  assert (Low : (depth t < 2 ^ 31)%Z) by (assert (P : (2 ^ 28 < 2 ^ 31)%Z) by reflexivity; lia).
  pose proof (copy_construct_goal_holds E T_terms
    (HStore C (State ((n, Cell 0 (table_object t)) :: A) (S n)) (State B m) op q) (Auto (at_cell n)) t None
    (NativeUnrBufferLogic.fetch_auto_top _ _ _ _) (le_n (S n)) eq_refl Nt Bl Hh Low (terms_plain E t rs Er Fit)) as W.
  eapply reach_called; [apply enters_128 | exact (twp_answered _ _ _ _ W) |].
  intros ns h' x (Cl & Ans). unfold cloned in Cl. cbn [blocks memory autos next operation asked client] in Cl.
  destruct h' as [C' [A' n'] [B' m'] op' q']. cbn [blocks memory autos next operation asked client] in Cl.
  destruct Cl as (-> & -> & -> & Le & Cl). unfold expression_left. rewrite expression_needs. rewrite Len in Cl.
  destruct x as [r|e]; cbn [lands].
  - destruct Cl as (t' & L & -> & Co & -> & -> & -> & Nm & Pre & -> & Nt').
    destruct (claims_each T_terms op _ (List.length rs) q eq_refl Ans) as (Ea & Ec & Sv).
    unfold table_object, read, done. eapply reach_leave_auto; [apply NativeUnrBufferLogic.popped_top|].
    change (duplicate kernel_shape (V_wide k)) with (done (V_wide k)). unfold done.
    apply reach_here. eexists _, (Normal _). split; [reflexivity|]. cbn [blocks memory autos next operation asked client].
    rewrite Ea, app_nil_r. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. rewrite Sv.
    exists t', L. split; [reflexivity|]. split; [exact Co|]. split.
    { split; [exact Nt'|]. split; [exact (proj1 (copy_depth t t' Co Hh))|]. destruct (copy_rows t t' Co) as [Rw Sh].
      split; [rewrite Sh; exact Av|]. split; [rewrite Rw; exact Er|]. split; [exact Fit | exact Inc]. }
    split; [reflexivity|]. split; [exact Nm|]. split; [rewrite Len; exact Pre | rewrite Len; reflexivity].
  - destruct Cl as (j & Lt & -> & -> & -> & Le2).
    destruct (refusal_each T_terms op _ (List.length rs) j q e eq_refl Lt Ans) as (Ea & Ec & Sv).
    eapply reach_unwind_auto; [apply NativeUnrBufferLogic.popped_top|].
    apply reach_here. eexists _, (Thrown e). split; [reflexivity|]. cbn [blocks memory autos next operation asked client].
    rewrite Ea, app_nil_r. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. rewrite Sv.
    split; [reflexivity|]. split; [reflexivity | exact Le2].
Qed.
End Copy.
