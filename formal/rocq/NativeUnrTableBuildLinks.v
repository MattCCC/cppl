(* Canonical rows transport the actual Builder tables through the
   callee's mathematical postcondition. Expression rows are ordered
   permutations, so even stored zero coefficients are preserved. *)
From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted Sorting.Permutation.
From CppL Require Import NativeCxxValue NativeCxxSemantics NativeKernelEncoding NativeKernelInterface
  NativeKernelObjects NativeKernelLinearState NativeKernelLinearValues.
From CppL Require Linear Syntax NativeKernelLinear NativeKernelLinearMembers
  NativeKernelLinearVariable NativeKernelLinearConversion Normalize Typing LinearConsistency.
Import ListNotations.
Local Open Scope nat_scope.

Lemma ordered_ext : forall {A} (lt : A -> A -> Prop),
  (forall x y, lt x y -> ~ lt y x) ->
  forall xs ys, StronglySorted lt xs -> StronglySorted lt ys ->
  (forall x, In x xs <-> In x ys) -> xs = ys.
Proof.
  intros A lt Asym xs. induction xs as [|x xs IH]; intros [|y ys] Left Right Same; [reflexivity| | |].
  - exact (False_rect _ (proj2 (Same y) (or_introl eq_refl))).
  - exact (False_rect _ (proj1 (Same x) (or_introl eq_refl))).
  - destruct (StronglySorted_inv Left) as [L Smaller].
    destruct (StronglySorted_inv Right) as [R Greater].
    rewrite Forall_forall in Smaller,Greater.
    assert (Eq : x = y).
    { destruct (proj1 (Same x) (or_introl eq_refl)) as [E|InY]; [now symmetry|].
      destruct (proj2 (Same y) (or_introl eq_refl)) as [E|InX]; [exact E|].
      exact (False_rect _ (Asym _ _ (Smaller _ InX) (Greater _ InY))). }
    subst y. f_equal. apply IH; [exact L|exact R|].
    intro a. split; intro Inside.
    + destruct (proj1 (Same a) (or_intror Inside)) as [->|H]; [|exact H].
      exact (False_rect _ (Asym _ _ (Smaller _ Inside) (Smaller _ Inside))).
    + destruct (proj2 (Same a) (or_intror Inside)) as [->|H]; [|exact H].
      exact (False_rect _ (Asym _ _ (Greater _ Inside) (Greater _ Inside))).
Qed.

Lemma expression_unique : forall rs z ys x e,
  expr_same rs z e -> expr_same ys x e -> (rs,z) = (ys,x).
Proof.
  intros * (Left & One & ->) (Right & Two & ->).
  f_equal. refine (ordered_ext _ _ _ _ Left Right _).
  - intros a b Less. exact (Nat.lt_asymm _ _ Less).
  - intro a. split; eapply Permutation_in; [exact (Permutation_trans One (Permutation_sym Two))|
      exact (Permutation_trans Two (Permutation_sym One))].
Qed.

Lemma values_row : forall xt S w s t rs z,
  value_table xt S ->
  (In (w,s,t,(rs,z)) xt <-> exists e, Linear.find_value (Linear.svalues S) w s t = Some e /\ expr_same rs z e).
Proof.
  intros * (_ & Read & Stored). split; [apply Read|].
  intros (e & Get & Shape).
  destruct (Stored _ _ _ _ Get) as (ys & x & Inside).
  destruct (Read _ _ _ _ _ Inside) as (other & Eq & Same).
  rewrite Get in Eq. injection Eq as <-.
  rewrite (expression_unique _ _ _ _ _ Shape Same). exact Inside.
Qed.

Lemma ordered_keys : forall {A} (xs ys : list (nat * bool * Syntax.term * A)),
  keys_increasing xs -> keys_increasing ys -> (forall x, In x xs <-> In x ys) -> xs = ys.
Proof.
  intros A xs ys L R H.
  exact (ordered_ext (fun x y => key_lt (key_of x) (key_of y))
    (fun x y => key_lt_asym _ _) _ _ L R H).
Qed.

Lemma same_builder_rows : forall U V vt xt dt vt' xt' dt',
  Linear.svarmap U = Linear.svarmap V -> Linear.svalues U = Linear.svalues V ->
  Linear.sdivs U = Linear.sdivs V ->
  var_table vt U -> value_table xt U -> division_table dt U ->
  var_table vt' V -> value_table xt' V -> division_table dt' V ->
  vt = vt' /\ xt = xt' /\ dt = dt'.
Proof.
  intros * Var Cache Div [OldV One] OldX [OldD Has] [NewV Two] NewX [NewD Other].
  split.
  - apply ordered_keys; [exact OldV|exact NewV|].
    intros [[[w s] t] j]. now rewrite One,Two,Var.
  - split.
    + apply ordered_keys; [exact (proj1 OldX)|exact (proj1 NewX)|].
      intros [[[w s] t] [rs z]].
      now rewrite (values_row _ _ _ _ _ _ _ OldX),(values_row _ _ _ _ _ _ _ NewX),Cache.
    + refine (ordered_ext key_lt key_lt_asym _ _ OldD NewD _).
      intros [[w s] t]. now rewrite Has,Other,Div.
Qed.

Lemma same_builder_ranges : forall U V rt rt',
  Linear.sranges U = Linear.sranges V -> range_table rt U -> range_table rt' V -> rt = rt'.
Proof.
  intros * Ranges [L One] [R Two]. refine (ordered_ext _ _ _ _ L R _).
  - intros x y Less. exact (Nat.lt_asymm _ _ Less).
  - intros [j v]. now rewrite One,Two,Ranges.
Qed.

Lemma builder_tables : forall L M a ds limits G r b U V {ds' limits' G'},
  NativeKernelLinear.builder_at L a ds limits G r U ->
  NativeKernelLinear.builder_at M a ds' limits' G' b V ->
  Linear.svarmap U = Linear.svarmap V -> Linear.svalues U = Linear.svalues V ->
  Linear.sdivs U = Linear.sdivs V ->
  fetch M (member (at_cell a) F_variables_) = fetch L (member (at_cell a) F_variables_) /\
  fetch M (member (at_cell a) F_values_) = fetch L (member (at_cell a) F_values_) /\
  fetch M (member (at_cell a) F_divisions_) = fetch L (member (at_cell a) F_divisions_).
Proof.
  intros * Before After Var Cache Div.
  destruct (builder_at_parts _ _ _ _ _ _ _ Before) as
    (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & (_ & Var1 & Cache1 & Div1 & _) & _).
  destruct (builder_at_parts _ _ _ _ _ _ _ After) as
    (g' & pc' & pl' & lv' & hints' & vt' & xt' & dt' & rt' & Read & (_ & Var2 & Cache2 & Div2 & _) & _).
  destruct (same_builder_rows _ _ _ _ _ _ _ _ Var Cache Div Var1 Cache1 Div1 Var2 Cache2 Div2)
    as (-> & -> & ->).
  unfold fetch. cbn [root member at_cell]. rewrite Look,Read.
  exact (conj eq_refl (conj eq_refl eq_refl)).
Qed.

Lemma builder_ranges : forall L M a ds limits G r b U V,
  NativeKernelLinear.builder_at L a ds limits G r U ->
  NativeKernelLinear.builder_at M a ds limits G b V ->
  Linear.sranges U = Linear.sranges V ->
  fetch M (member (at_cell a) F_ranges_) = fetch L (member (at_cell a) F_ranges_).
Proof.
  intros * Before After Ranges.
  destruct (builder_at_parts _ _ _ _ _ _ _ Before) as
    (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & (_ & _ & _ & _ & R1 & _) & _).
  destruct (builder_at_parts _ _ _ _ _ _ _ After) as
    (g' & pc' & pl' & lv' & hints' & vt' & xt' & dt' & rt' & Read & (_ & _ & _ & _ & R2 & _) & _).
  pose proof (same_builder_ranges _ _ _ _ Ranges R1 R2) as ->.
  unfold fetch. cbn [root member at_cell]. now rewrite Look,Read.
Qed.

Lemma converted_state : forall ds limits G St w s x fw fs v U V ix,
  let t := Syntax.Prim Syntax.OConvert w s [x] in
  let R := NativeKernelLinearVariable.variable_registered St w s t in
  let sig := signature_of ds in let body := body_of ds in let nf := S (max_term_depth limits) in
  Linear.find_var (Linear.svarmap St) w s t = None ->
  Typing.type_of sig G x = Some (Syntax.TInt fw fs) ->
  NativeKernelLinearMembers.value_good ds limits G R x fw fs v U ->
  NativeKernelLinear.eventually (fun fuel => Linear.variable sig body G nf fuel St w s [t]) (V,ix) ->
  ix = List.length (Linear.svars St) /\
  exists e, V = NativeKernelLinearConversion.converted U ix w s x fw fs e.
Proof.
  intros * Miss Ty (_ & rows & z & e & _ & _ & _ & _ & j & Value) (l & Result).
  set (b := Nat.max j l).
  specialize (Result (S (S b)) ltac:(unfold b;lia)).
  rewrite (NativeKernelLinearVariable.variable_new_model sig body G nf (S b) St w s [t] t eq_refl Miss)
    in Result.
  unfold t in Result. rewrite Nat.eqb_refl, Bool.eqb_reflx in Result.
  pose proof (NativeKernelLinearConversion.conversion_model sig body G nf b R (List.length (Linear.svars St))
    w s x fw fs U e Ty (Value b (Nat.le_max_l _ _))) as Def.
  unfold R,t in Def. rewrite Def in Result.
  injection Result as State Index. split; [now symmetry|exists e; congruence].
Qed.

From CppL Require Import NativeUnrTableBuildConvertReturn NativeUnrTablePathRanges
  NativeUnrTablePathConvertTarget NativeUnrTablePathConvertMachine
  NativeUnrTablePathFind NativeUnrTableValueLookup NativeUnrTableBuilder NativeUnrTableRegistrationNext
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSites NativeUnrTableCode
  NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableRegistrationFlow NativeKernelOrderedTable.
From CppL Require NativeCxxLogic Semantics.

Lemma converted_fields : forall U ix w s x fw fs e,
  let V := NativeKernelLinearConversion.converted U ix w s x fw fs e in
  Linear.svarmap U = Linear.svarmap V /\ Linear.svalues U = Linear.svalues V /\
  Linear.sdivs U = Linear.sdivs V /\
  Linear.sranges (if conversion_install w s fw fs
    then Linear.with_range U ix (lo_bound fw fs,hi_bound fw fs) else U) = Linear.sranges V.
Proof.
  intros *.
  unfold V, NativeKernelLinearConversion.converted, conversion_install, machine_install,
    covers_min, covers_max, lo_bound, hi_bound.
  destruct fw as [|fw], w as [|w]; try exact (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))).
  destruct ((Semantics.min_int (S w) s <=? Semantics.min_int (S fw) fs) &&
    (Semantics.max_int (S fw) fs <=? Semantics.max_int (S w) s))%Z;
    exact (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))).
Qed.

Definition builder_links a M slot gen cq gq xc xg rc rg :=
  exists D m vt B tree X mx xt C mc ct,
    variable_link a M D m slot gen vt /\ table_in (memory B) cq gq tree /\
    NativeCxxLogic.below (next B) (memory B) /\
    fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)) /\
    cache_link a M X mx xc xg xt /\ range_link a M C mc rc rg ct.

(* The variable WP gives the post-state. Recover the actual trees used
   for the recursive operand, replacing only the range tree on insertion. *)
Lemma converted_links : forall ds limits G St w s x fw fs v U V ix j a L M r b
    slot gen cq gq xc xg rc rg,
  let t := Syntax.Prim Syntax.OConvert w s [x] in
  let R := NativeKernelLinearVariable.variable_registered St w s t in
  ix = List.length (Linear.svars St) ->
  Linear.find_var (Linear.svarmap St) w s t = None ->
  Typing.type_of (signature_of ds) G x = Some (Syntax.TInt fw fs) ->
  NativeKernelLinearMembers.value_good ds limits G R x fw fs v U ->
  NativeKernelLinear.builder_at L a ds limits G r U ->
  builder_links a L slot gen cq gq xc xg rc rg ->
  (if conversion_install w s fw fs then installed_range a ds limits G r U ix fw fs rc rg else True) ->
  NativeKernelLinear.builder_at M a ds limits G b V ->
  NativeKernelLinear.eventually (fun fuel =>
    Linear.variable (signature_of ds) (body_of ds) G (S (max_term_depth limits)) fuel St w s [t]) (V,j) ->
  builder_links a M slot gen cq gq xc xg rc rg.
Proof.
  intros * Id Miss Ty Value Old
    (D & m & vt & B & tree & X & mx & xt & C & mc & ct & Var & T & Low & Div & Cache & Range)
    Added New Event.
  destruct (converted_state _ _ _ _ _ _ _ _ _ _ _ _ _ Miss Ty Value Event) as (Index & e & ->).
  rewrite <- Id in Index. subst j.
  destruct (converted_fields U ix w s x fw fs e) as (Vars & Values & Divs & Ranges).
  destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Old New Vars Values Divs) as (FV & FX & FD).
  exists D,m,vt,B,tree,X,mx,xt.
  assert (Kept : variable_link a M D m slot gen vt).
  { unfold variable_link. unfold vars. now rewrite FV. }
  assert (Hit : cache_link a M X mx xc xg xt).
  { unfold cache_link. unfold values_field. now rewrite FX. }
  unfold divisions_field. rewrite FD.
  destruct (conversion_install w s fw fs).
  - destruct Added as (N & A & n & t' & Built & Link).
    exists A,n,t'. refine (conj Kept (conj T (conj Low (conj Div (conj Hit _))))).
    unfold range_link,ranges. now rewrite (builder_ranges _ _ _ _ _ _ _ _ _ _ Built New Ranges).
  - exists C,mc,ct. refine (conj Kept (conj T (conj Low (conj Div (conj Hit _))))).
    unfold range_link,ranges. now rewrite (builder_ranges _ _ _ _ _ _ _ _ _ _ Old New Ranges).
Qed.
