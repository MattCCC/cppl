(* A successful descent to an empty link determines the insertion
   rank of the typed key in the Builder's logical map. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearFactors
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion NativeKernelLinearTranslation.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma key_chain : forall x y z, ordered_key x y -> ordered_key y z -> ordered_key x z.
Proof.
  intros * (a & b & -> & -> & A & B & L) (b' & c & Eq & -> & B' & C & R).
  pose proof (encoded_key_identity _ _ B B' Eq) as Same. subst b'.
  exists a,c. split; [reflexivity|]. split; [reflexivity|].
  exact (conj A (conj C (Keys.key_lt_trans _ _ _ L R))).
Qed.

Lemma empty_position : forall ks kv t ms i,
  descent ks (eq (Some kv)) t ms i None ->
  Forall typed_mark ms -> StronglySorted ordered_key (map fst (rows t)) ->
  exists left right,
    map fst (rows t) = left ++ right /\ List.length left = i /\
    Forall (fun v => ordered_key v kv) left /\ Forall (ordered_key kv) right.
Proof.
  intros * Search. remember (@None nat) as miss eqn:Miss.
  induction Search as [|l a k v h r x ms i f Hx D IH|l a k v h r x x' ms i f Hx Hx' D IH|
      l a k v h r x x' Hx Hx']; intros Marks Sorted; try discriminate Miss.
  { exists [],[]. repeat split; constructor. }
  all: cbn [rows] in Sorted |- *; rewrite map_app in Sorted |- *; cbn [map fst] in Sorted |- *.
  all: destruct (key_parts _ _ _ Sorted) as (Left & Right & Before & After).
  - subst x. apply Forall_cons_iff in Marks as [Smaller Tail].
    apply marked_lt in Smaller.
    destruct (IH Miss Tail Left) as (xs & ys & Eq & Size & Prior & Later).
    exists xs,(ys ++ k :: map fst (rows r)).
    split; [now rewrite Eq,app_assoc|]. split; [exact Size|]. split; [exact Prior|].
    apply Forall_app. split; [exact Later|]. constructor; [exact Smaller|].
    eapply Forall_impl; [|exact After]. intros z R. exact (key_chain _ _ _ Smaller R).
  - subst x x'. apply Forall_cons_iff in Marks as [_ Tail].
    apply Forall_cons_iff in Tail as [Larger Rest]. apply marked_lt in Larger.
    destruct (IH Miss Rest Right) as (xs & ys & Eq & Size & Prior & Later).
    exists (map fst (rows l) ++ k :: xs),ys.
    split; [rewrite Eq,<- app_assoc; reflexivity|]. split.
    { rewrite length_app,length_map,NativeUnrTableInsert.rows_cells. cbn [List.length]. lia. }
    split; [|exact Later]. apply Forall_app. split.
    + eapply Forall_impl; [|exact Before]. intros z L. exact (key_chain _ _ _ L Larger).
    + constructor; assumption.
Qed.

Lemma typed_order : forall k l,
  Keys.key_fits k -> Keys.key_fits l ->
  ordered_key (Keys.enc_key k) (Keys.enc_key l) -> Keys.key_lt k l.
Proof.
  intros * Fit Fit' (a & b & A & B & Fa & Fb & Order).
  rewrite (encoded_key_identity k a Fit Fa A),(encoded_key_identity l b Fit' Fb B).
  exact Order.
Qed.

Lemma count_prefix : forall k left right keys,
  map Keys.enc_key keys = left ++ right ->
  Keys.key_fits k -> every Keys.key_fits keys ->
  Forall (fun v => ordered_key v (Keys.enc_key k)) left ->
  Forall (ordered_key (Keys.enc_key k)) right ->
  Keys.keys_below k keys = List.length left.
Proof.
  intros k left. induction left as [|x left IH]; intros right keys Eq Fit All Prior After.
  - cbn [app] in Eq. subst right. rewrite Forall_map in After.
    apply every_forall in All. refine (proj1 (Keys.keys_above_none k keys _)).
    apply Forall_forall. intros key InList.
    exact (typed_order _ _ Fit (proj1 (Forall_forall _ _) All key InList)
      (proj1 (Forall_forall _ _) After key InList)).
  - destruct keys as [|key keys]; [discriminate Eq|]. cbn [map app] in Eq.
    injection Eq as <- Eq. destruct All as [First Rest].
    apply Forall_cons_iff in Prior as [Below More].
    pose proof (proj2 (Keys.key_ltb_lt _ _) (typed_order _ _ First Fit Below)) as Smaller.
    specialize (IH right keys Eq Fit Rest More After).
    unfold Keys.keys_below in *. cbn [filter]. rewrite Smaller. cbn [List.length]. now rewrite IH.
Qed.

Theorem typed_rank : forall ks k t ms j keys,
  descent ks (eq (Some (Keys.enc_key k))) t ms j None ->
  Forall typed_mark ms -> map fst (rows t) = map Keys.enc_key keys ->
  Keys.key_fits k -> every Keys.key_fits keys -> StronglySorted Keys.key_lt keys ->
  Keys.keys_below k keys = j.
Proof.
  intros * Empty Marks Rows Fit All Sorted.
  pose proof (sorted_keys keys All Sorted) as Order. rewrite <- Rows in Order.
  destruct (empty_position _ _ _ _ _ Empty Marks Order) as (xs & ys & Eq & Size & Left & Right).
  rewrite Rows in Eq. rewrite <- Size. exact (count_prefix _ _ _ _ Eq Fit All Left Right).
Qed.

Definition pushed_state St w s u :=
  Linear.with_var St (Linear.mkV Linear.RValue w s u (Linear.enone 0)).
Definition indexed_state St w s u :=
  Linear.with_varmap (pushed_state St w s u) w s u (List.length (Linear.svars St)).

(* The index comes from the actual vector, including when that vector
   contains variables which have no row in the TypedTerm table. *)
Lemma pushed_builder : forall M N a ds L G budget St xs w s u,
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M (variables_at a) = Some (variables xs) ->
  assign true M (variables_at a) (appended xs (variable_fields w s u)) = Some N ->
  fits_index (List.length xs) -> Syntax.int_ty_ok w s = true ->
  Keys.key_fits (w,s,u) ->
  List.length xs = List.length (Linear.svars St) /\
  NativeKernelLinear.builder_at N a ds L G budget (pushed_state St w s u).
Proof.
  intros * Builder Read Put Fit OK Good.
  destruct (Keys.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & At & Parts & Keep).
  unfold fetch in Read. change (root (variables_at a)) with a in Read. rewrite At in Read.
  change (Some (variables (Keys.enc_vars (Linear.svars St) hints)) = Some (variables xs)) in Read.
  injection Read as <-.
  pose proof (Keys.enc_vars_length _ _ (proj1 Parts)) as Size.
  split; [exact Size|]. rewrite Size in Fit.
  assert (Room : (Z.of_nat (S (List.length (Linear.svars St))) <= 2 ^ 32)%Z).
  { unfold fits_index in Fit. lia. }
  set (v := Linear.mkV Linear.RValue w s u (Linear.enone 0)).
  pose proof (Keys.parts_var _ _ _ _ _ _ _ v (0%Z,0%Z) Parts Good OK
    ltac:(split; unfold fits_wide; cbn; lia) Room) as Added.
  pose proof (Keep (S g) _ _ _ _ _ _ _ Added) as After.
  rewrite (Keys.enc_vars_snoc _ _ _ _ (proj1 Parts)) in After.
  unfold assign in Put. change (root (variables_at a)) with a in Put. rewrite At in Put.
  change (Some (update a (Cell (S g) (enc_builder pc pl lv budget
    (Keys.enc_vars (Linear.svars St) hints ++ [enc_avar v (0%Z,0%Z)]) (Linear.with_var St v)
    vt xt dt rt)) M) = Some N) in Put.
  injection Put as <-. exact After.
Qed.

(* A move of the temporary key is visible to the caller. The Builder
   and all of the cells on which its interpretation depends are older. *)
Lemma move_after_builder : forall M P a ds L G budget St addr v,
  NativeKernelLinear.builder_at M a ds L G budget St -> a < addr ->
  assign false M (at_cell addr) v = Some P ->
  NativeKernelLinear.builder_at P a ds L G budget St.
Proof.
  intros * (g & b & pc & pl & lv & revision & q & first & t & before & after &
    At & Obj & Pc & Ctx & Fits & Pl & Lim & Limits & Env & Q & Size & Read & Rest) Later Put.
  assert (Same : forall p, root p < a -> fetch P p = fetch M p).
  { intros p Old. unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ (root p)
      Put ltac:(change (root p <> addr); lia)). reflexivity. }
  exists g,b,pc,pl,lv,revision,q,first,t,before,after.
  rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ a Put ltac:(change (a <> addr); lia)),
    (Same _ Pc),(Same _ Pl),(Same _ Q).
  exact (conj At (conj Obj (conj Pc (conj Ctx (conj Fits (conj Pl (conj Lim (conj Limits
    (conj Env (conj Q (conj Size (conj Read Rest)))))))))))).
Qed.

Lemma store_at_rank : forall M N a ds L G budget St t w s u ms j ks,
  NativeKernelLinear.builder_at M a ds L G budget (pushed_state St w s u) ->
  fetch M (vars a) = Some (map_value T_variables (rows t)) ->
  Linear.find_var (Linear.svarmap St) w s u = None ->
  fits_index (List.length (Linear.svars St)) -> Keys.key_fits (w,s,u) ->
  descent ks (eq (Some (enc_typed w s u))) t ms j None ->
  Forall typed_mark ms ->
  assign true M (vars a) (map_value T_variables
    (insert_at j (enc_typed w s u,V_index (List.length (Linear.svars St))) (rows t))) = Some N ->
  NativeKernelLinear.builder_at N a ds L G budget (indexed_state St w s u).
Proof.
  intros * Builder Vars Missing Fit Good Walk Marks Put.
  destruct (Keys.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & At & Parts & Keep).
  assert (Rows : rows t = map var_row vt).
  { unfold fetch in Vars. change (root (vars a)) with a in Vars. rewrite At in Vars.
    change (Some (map_value T_variables (map var_row vt)) =
            Some (map_value T_variables (rows t))) in Vars.
    injection Vars as Eq. exact (eq_sym Eq). }
  pose proof Parts as (_ & Order & _ & _ & _ & _ & Tables & _).
  assert (KeysOf : map fst (rows t) = map Keys.enc_key (map key_of vt))
    by (rewrite Rows; apply Keys.var_rows_keys).
  pose proof (typed_rank ks (w,s,u) t ms j _ Walk Marks KeysOf Good
    (Keys.var_keys_fit _ _ _ _ Tables) (Keys.sorted_rows _ _ (proj1 Order))) as Rank.
  set (v := Linear.mkV Linear.RValue w s u (Linear.enone 0)).
  pose proof (Keys.parts_varmap _ _ _ _ _ _ _ w s u (List.length (Linear.svars St)) v
    Parts Missing (proj1 Good) (proj2 Good) Fit
    ltac:(cbn [pushed_state Linear.svars Linear.with_var];
          rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity)
    eq_refl eq_refl eq_refl eq_refl) as Indexed.
  pose proof (Keep (S g) _ _ _ _ _ _ _ Indexed) as After.
  rewrite Rank in After.
  unfold assign in Put. change (root (vars a)) with a in Put. rewrite At,Rows in Put.
  unfold enc_builder in After. rewrite NativeCxxMaps.map_insert_at in After.
  injection Put as <-. exact After.
Qed.

Theorem builder_after_emplace : forall E M N a ds L G budget St t w s u ks ms res
    addr ix g d extra f value,
  NativeKernelLinear.builder_at M a ds L G budget (pushed_state St w s u) ->
  fetch M (vars a) = Some (map_value T_variables (rows t)) ->
  Linear.find_var (Linear.svarmap St) w s u = None ->
  ix = List.length (Linear.svars St) -> a < addr -> fits_index ix -> Keys.key_fits (w,s,u) ->
  search_result ks (eq (Some (enc_typed w s u))) t ms res -> Forall typed_mark ms ->
  variable_result E M a addr t (enc_typed w s u) ix g res d extra N f (Normal value) ->
  NativeKernelLinear.builder_at N a ds L G budget (indexed_state St w s u).
Proof.
  intros * Builder Vars Missing -> Older Fit Good Search Marks Written.
  destruct res as [[j [|]]|err].
  - pose proof (variable_position _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Builder Vars Good Search eq_refl Marks)
      as Position.
    destruct Search as (node & Found).
    assert (InRange : j < List.length (rows t)).
    { rewrite NativeUnrTableInsert.rows_cells. apply nth_error_Some.
      rewrite (descent_here _ _ _ _ _ _ Found). discriminate. }
    rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ InRange)) in Position.
    destruct Position as (ix & ptr & Match & _).
    change (Linear.find_var (Linear.svarmap St) w s u = Some ix) in Match.
    rewrite Missing in Match. discriminate Match.
  - destruct Written as [_ Changed]. destruct (serve E d 0 _) as [err|].
    { destruct Changed as (_ & _ & Bad). discriminate Bad. }
    destruct Changed as (_ & _ & P & Move & Store).
    pose proof (move_after_builder _ _ _ _ _ _ _ _ _ _ Builder Older Move) as New.
    assert (Kept : fetch P (vars a) = Some (map_value T_variables (rows t))).
    { unfold fetch. change (root (vars a)) with a.
      rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ a Move ltac:(change (a <> addr); lia)).
      exact Vars. }
    exact (store_at_rank _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ New Kept Missing Fit Good Search Marks Store).
  - destruct Written as (_ & _ & _ & Bad). discriminate Bad.
Qed.
