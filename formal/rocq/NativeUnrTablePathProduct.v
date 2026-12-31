(* The physical variable map at Builder::value, for every monomial. *)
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
  NativeCxxOrderBridge NativeKernelLinearVariable NativeKernelLinearValueModel Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require NativeUnrTablePathValue.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).

Module V := NativeUnrTablePathValue.

(* A borrowed monomial may have any nonempty list of factors. Use the
   rendering WP on this client's clock and carry the concrete call stack. *)
Definition factor_vector fs := VVec (RClass C_Term) (map enc_of_term fs).

Local Ltac first_command :=
  lazymatch goal with |- paired ?c ?K ?s ?last ?F ?u =>
    let cmd := eval hnf in c in change (paired cmd K s last F u)
  end.

Lemma factors_entry : forall a ty q k K M n w s fs rest,
  kernel_function 443 = Some (variable_method rest) ->
  fetch M ty = Some (type_value w s) ->
  exists read,
    paired (borrow_call a ty q k) K (State M n)
      (Peek q read) (Caller k :: K) (State M n) /\
    read (factor_vector fs) = variable_body a (borrowed ty q) rest.
Proof.
  intros * Site Ty.
  pose proof (NativeUnrRunWithin.entered_function _ _ 0%N [RLoc (at_cell a);RLoc ty;RLoc q] Site) as Entry.
  cbn [NativeUnrMarks.variant] in Entry.
  eexists. split.
  - first_command. refine (paired_step _ _ _ (Action Control) _ _ _ _ _ _ _ _ eq_refl _);
      [split; [reflexivity|intros; split; first [exact I|reflexivity]]|intros E pick; reflexivity|].
    rewrite Entry. first_command. eapply paired_peek; [exact Ty|intros; discriminate|].
    first_command. apply paired_rest.
  - reflexivity.
Qed.

Lemma factors_client : forall i origin plan history sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s fs,
  carrying i origin plan history sigma own h (borrow_call a ty q k) K M n
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  fetch M ty = Some (type_value w s) -> fetch M q = Some (factor_vector fs) ->
  NativeCxxValue.path q <> [] ->
  exists rest es saved,
    kernel_function 443 = Some (variable_method rest) /\ requests es = [] /\
    let cmd := variable_body a (borrowed ty q) rest in
    host_walk (at_host i sigma own h (borrow_call a ty q k) K) es
      (at_host i sigma own saved cmd (Caller k :: K)) /\
    carrying i origin plan (history ++ es) sigma own saved cmd (Caller k :: K) M n
      a 0 D m slot gen vt cq gq t dt g A B method j.
Proof.
  intros * (Run & At & Link & Count & Live) Ty Get Path.
  destruct variable_method_site as [rest Site].
  destruct (factors_entry a ty q k K M n w s fs rest Site Ty) as (read & Start & Bind).
  destruct (Start i sigma own h At) as (es & saved & Cost & Walk & Steps & Seen).
  assert (Free : NativeUnrBufferHost.whole own q = false).
  { unfold NativeUnrBufferHost.whole. destruct (NativeCxxValue.path q); [contradiction|apply andb_false_r]. }
  destruct (fresh_peek i sigma own saved q read (Caller k :: K) (State M n) _ Get Free Seen)
    as (Step & Ready & More).
  rewrite Bind in Step,Ready,More.
  exists rest,(es ++ [Action Access]),saved. split; [exact Site|]. split.
  { unfold requests in *. rewrite flat_map_app,Cost. reflexivity. }
  split; [eapply walks_together; [exact Walk|econstructor; [exact More|constructor]]|].
  split.
  { apply keep_course; [|intros [Bad|Bad]; discriminate].
    eapply course_app; [exact (proj1 Run)|]. eapply course_app; [exact (Steps _)|].
    econstructor; [exact (Step _)|constructor]. }
  split; [exact Ready|]. split; [|exact (conj Count Live)].
  pose proof (projected_view i sigma (fun _ => borrow_call a ty q k) K own h M n (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct At as ([_ Reader] & _); inversion Reader; assumption).
  exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Ready
    (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View)).
Qed.

Lemma render_factors_return : forall i origin plan history sigma own h k K M n ty q w s fs
    a D m slot gen vt cq gq t dt g A B method j,
  let u := Normalize.rfactors w s fs in
  carrying i origin plan history sigma own h (call_render ty q k) K M n
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  fetch M ty = Some (type_value w s) -> fetch M q = Some (factor_vector fs) ->
  Syntax.int_ty_ok w s = true -> fs <> [] -> fits_size (List.length fs) ->
  every NativeKernelTrees.term_fits fs ->
  client_exit i origin \/
  exists es tau f, n <= f /\ NativeKernelLinearValues.key_fits (w,s,u) /\
    carrying i origin plan (history ++ es) tau own (at_clock h f)
      (k (RVal (enc_of_term u))) K M f a 0 D m slot gen vt cq gq t dt g A B method j.
Proof.
  intros * Active Ty Get OK Nonempty Size Fit.
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Active))) as Low.
  set (E := NativeCxxOrderBridge.turning (actual i) plan).
  pose proof (NativeKernelLinearFactors.render_factors_refines_holds
    (NativeUnrRun.choosing_as E) (RLoc ty) (RLoc q) w s fs M n Low Ty Get
    OK Nonempty Size Fit) as WP.
  destruct WP as ([[P f] v|[P f] e| |] & (depth & Stop) & Post); try contradiction.
  - destruct Post as (Same & Later & Value & Good).
    cbn [memory] in Same. subst P. subst v.
    pose proof (evaluated_report E 311 [RLoc ty; RLoc q] depth (State M n)
      (State M f) (Normal (RVal (enc_of_term u))) (Stop _ (le_n _))) as Report.
    destruct (member_read i origin history plan sigma own h 311 [RLoc ty;RLoc q] k K M n
      a 0 D m slot gen vt cq gq t dt g A B method j _ f _ plan Active (fun _ _ => eq_refl) Later Report)
      as (es & tau & _ & _ & Back).
    right. exists es,tau,f. split; [exact Later|]. split; [|exact Back].
    exact (conj (NativeKernelLinearValues.int_ty_ok_width _ _ OK) Good).
  - destruct Post as (Same & Later & _). cbn [memory] in Same. subst P.
    pose proof (evaluated_report E 311 [RLoc ty; RLoc q] depth (State M n)
      (State M f) (Thrown e) (Stop _ (le_n _))) as Report.
    destruct (member_read i origin history plan sigma own h 311 [RLoc ty;RLoc q] k K M n
      a 0 D m slot gen vt cq gq t dt g A B method j _ f _ plan Active (fun _ _ => eq_refl) Later Report)
      as (es & tau & _ & _ & Run & Seen & _).
    left. eapply client_thrown; [exact Run|exact Seen].
Qed.

Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).

(* Rendering can consume an arbitrary number of choices. The client
   has the actual residual stream and allocation clock of its return. *)
Definition rendered_key i origin plan own k K a n ty q D m slot gen vt cq gq t dt g A B method j
    w s fs ds limits G St :=
  exists past tau h L r f tail,
    let u := Normalize.rfactors w s fs in
    let N := (f,Cell 0 (enc_typed w s u)) :: frame_heap a L n in
    let arg := borrowed ty q in
    let call := find_call a f (found_after a arg n tail w s u f) in
    kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) /\
    a < n /\ n < f /\ NativeKernelLinear.level_at L a r /\
    NativeKernelLinear.builder_at N a ds limits G r St /\
    NativeKernelLinearValues.key_fits (w,s,u) /\
    fetch N ty = Some (type_value w s) /\ root ty <> f /\
    fetch N q = Some (factor_vector fs) /\ root q <> f /\
    carrying i origin plan past tau own h call (Automatic f :: short_stack n (Caller k :: K))
      N (S f) a 0 D m slot gen vt cq gq t dt g A B method j.

Lemma factors_to_key : forall i origin plan history sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s parts ds limits G fuel St,
  carrying i origin plan history sigma own h (borrow_call a ty q k) K M n
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  NativeKernelLinear.builder_at M a ds limits G fuel St ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M q = Some (factor_vector parts) -> root q <> a -> NativeCxxValue.path q <> [] ->
  Syntax.int_ty_ok w s = true -> parts <> [] -> fits_size (List.length parts) ->
  every NativeKernelTrees.term_fits parts ->
  client_exit i origin \/
  rendered_key i origin plan own k K a n ty q D m slot gen vt cq gq t dt g A B method j
    w s parts ds limits G St.
Proof.
  intros * Current Builder Ty Apart Get Away Path OK Nonempty Size Fit.
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder) as (Value & _ & Bound).
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Current))) as Low.
  assert (Earlier : a < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Value Low).
  assert (Small : (Z.of_nat fuel < 4294967296)%Z) by (change (fuel <= 4096) in Bound; lia).
  destruct (factors_client i origin plan history sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s parts Current Ty Get Path)
    as (rest & es & saved & Site & _ & _ & Entry).
  set (arg := borrowed ty q).
  destruct (client_scope_at i origin plan (history ++ es) sigma own saved arg rest (Caller k :: K) M n
    a 0 D m slot gen vt cq gq t dt g A B method j fuel Entry Value Small)
    as (L & fs & held & cmd & Put & _ & _ & Active & Case).
  destruct fuel as [|r].
  { destruct Case as [fail ->]. destruct Active as (Run & At & _).
    left. right. do 8 eexists; exact (conj Run At). }
  subst cmd.
  change (assign false M (NativeKernelLinearRanges.fuel_place a) (V_index r) = Some L) in Put.
  pose proof (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put)) as Level.
  destruct (NativeKernelLinearRanges.builder_fuel_set _ _ _ _ _ _ _ r L Builder ltac:(lia) Put)
    as [After _].
  assert (LowL : NativeCxxLogic.below n L).
  { intros addr v Read. destruct (Nat.eq_dec addr a) as [->|Other]; [exact Earlier|].
    rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Other) in Read.
    exact (Low _ _ Read). }
  set (P := frame_heap a L n). set (b := S (S n)).
  assert (Extend : NativeCxxLogic.extends L P).
  { unfold P,frame_at. cbn [born memory next].
    eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact LowL|lia]. }
  assert (Keep : forall p v, root p <> a -> fetch M p = Some v -> fetch P p = Some v).
  { intros * Other Read. eapply NativeCxxLogic.fetch_extends; [|exact Extend].
    unfold fetch. now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Other). }
  pose proof (Keep _ _ Apart Ty) as TyP. pose proof (Keep _ _ Away Get) as GetP.
  destruct (find_stmt_site _ Site) as (tail & Suffix). subst rest.
  destruct (begin_variable a arg n (SSeq find_stmt tail)) as [ret Call].
  rewrite Call in Active.
  set (F := short_stack n (Caller k :: K)). set (u := Normalize.rfactors w s parts).
  destruct (render_factors_return i origin plan ((history ++ es) ++ fs) sigma own held ret F P b ty q w s parts
    a D m slot gen vt cq gq t dt g A B method j Active TyP GetP OK Nonempty Size Fit)
    as [Early|(pre & tau & f & Later & Good & Through & At & Link & Count & Live)].
  { now left. }
  destruct (resolve_key a arg n tail w s u f ret Call) as [search Resume].
  pose proof (found_with _ _ _ _ _ _ _ _ _ _ Call Resume) as Search. subst search.
  set (after := found_after a arg n tail w s u f).
  destruct (install_key a ty w s u P f ret after F Resume TyP i tau own (at_clock held f) At)
    as (more & final & _ & _ & Steps & Seen).
  set (kv := enc_typed w s u). set (N := (f,Cell 0 kv) :: P).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Fresh : NativeCxxLogic.extends P N).
  { unfold N. eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Below|apply le_n]. }
  assert (Still : NativeKernelLinear.builder_at N a ds limits G r St).
  { eapply NativeKernelLinearConstraints.builder_at_extends; [exact After|].
    eapply NativeCxxLogic.extends_trans; eassumption. }
  set (past := ((history ++ es) ++ fs) ++ pre).
  right. exists (past ++ more),tau,final,L,r,f,tail.
  split; [exact Site|]. split; [exact Earlier|]. split; [unfold b in Later; lia|].
  split; [exact Level|]. split; [exact Still|]. split; [exact Good|].
  split; [exact (NativeCxxLogic.fetch_extends _ _ _ _ TyP Fresh)|].
  split; [exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ TyP Below))|].
  split; [exact (NativeCxxLogic.fetch_extends _ _ _ _ GetP Fresh)|].
  split; [exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ GetP Below))|].
  refine (fresh_client i origin plan past tau own (at_clock held f) F P f (ret (RVal (enc_of_term u)))
    a 0 D m slot gen vt cq gq t dt g A B method j more tau final (find_call a f after)
    (Automatic f :: F) f kv At Link Count Live (le_n _) _ Seen).
  apply keep_course; [|intros [Bad|Bad]; discriminate].
  eapply course_app; [exact (proj1 Through)|exact (Steps _)].
Qed.

(* A typed-key search must agree with the variable map of the
   represented solver. Use the actual comparison marks, including
   the two opposite comparisons at a successful node. *)
Module Keys := NativeKernelLinearValues.

Definition ordered_key (x y : value) := exists k l,
  x = Keys.enc_key k /\ y = Keys.enc_key l /\
  Keys.key_fits k /\ Keys.key_fits l /\ Keys.key_lt k l.

Lemma marked_lt : forall a b x y,
  typed_mark (Asked a b (Some x) (Some y) true) -> ordered_key x y.
Proof.
  intros * (k & l & X & Y & Fit & Fit' & Less).
  injection X as X. injection Y as Y. exists k,l.
  exact (conj X (conj Y (conj Fit (conj Fit' (proj1 (Keys.key_ltb_lt _ _) (eq_sym Less)))))).
Qed.

Lemma ordered_asym : forall x y, ordered_key x y -> ~ ordered_key y x.
Proof.
  intros x y (k & l & -> & -> & Fit & Fit' & Lt) (l' & k' & L & K & F & F' & Gt).
  apply encoded_key_identity in L,K; try assumption.
  subst k' l'. exact (Keys.key_lt_asym _ _ Lt Gt).
Qed.

Lemma sorted_keys : forall ks,
  every Keys.key_fits ks -> StronglySorted Keys.key_lt ks ->
  StronglySorted ordered_key (map Keys.enc_key ks).
Proof.
  intros ks Fit Sorted. induction Sorted as [|k ks Sorted IH Larger]; [constructor|].
  destruct Fit as [First Rest]. constructor; [exact (IH Rest)|].
  apply Forall_map. apply every_forall in Rest.
  rewrite Forall_forall in *. intros l InList. exists k,l.
  exact (conj eq_refl (conj eq_refl (conj First (conj (Rest l InList) (Larger l InList))))).
Qed.

Lemma key_parts : forall xs y zs, StronglySorted ordered_key (xs ++ y :: zs) ->
  StronglySorted ordered_key xs /\ StronglySorted ordered_key zs /\
  Forall (fun x => ordered_key x y) xs /\ Forall (ordered_key y) zs.
Proof.
  induction xs as [|x xs IH]; intros y zs Sorted.
  - destruct (StronglySorted_inv Sorted) as [Right After]. split; [constructor|].
    split; [exact Right|]. split; [constructor|exact After].
  - destruct (StronglySorted_inv Sorted) as [Tail Larger].
    apply Forall_app in Larger as [First Last].
    destruct (IH _ _ Tail) as (Left & Right & Before & After).
    split; [constructor; assumption|]. split; [exact Right|].
    split; [constructor; [exact (Forall_inv Last)|exact Before]|exact After].
Qed.

Lemma typed_position : forall ks kv t ms i found,
  descent ks (eq (Some kv)) t ms i found ->
  Forall typed_mark ms -> StronglySorted ordered_key (map fst (rows t)) ->
  match found with
  | Some a => nth_error (map fst (rows t)) i = Some kv
  | None => ~ In kv (map fst (rows t))
  end.
Proof.
  intros * Search.
  induction Search as [|l a k v h r x ms i f Hx D IH|l a k v h r x x' ms i f Hx Hx' D IH|
      l a k v h r x x' Hx Hx']; intros Marks Sorted.
  { intros No. exact No. }
  all: cbn [rows] in Sorted |- *; rewrite map_app in Sorted |- *; cbn [map fst] in Sorted |- *.
  all: destruct (key_parts _ _ _ Sorted) as (Left & Right & Before & After).
  - subst x. apply Forall_cons_iff in Marks as [Smaller Tail].
    apply marked_lt in Smaller. specialize (IH Tail Left). destruct f as [node|].
    + rewrite nth_error_app1; [exact IH|apply nth_error_Some; rewrite IH; discriminate].
    + intro Member. apply in_app_or in Member as [Inside|[Same|Rest]]; [exact (IH Inside)| |].
      * subst k. exact (ordered_asym _ _ Smaller Smaller).
      * exact (ordered_asym _ _ Smaller (proj1 (Forall_forall _ _) After kv Rest)).
  - subst x x'. apply Forall_cons_iff in Marks as [_ Tail].
    apply Forall_cons_iff in Tail as [Larger Rest]. apply marked_lt in Larger.
    specialize (IH Rest Right). destruct f as [node|].
    + rewrite nth_error_app2 by (rewrite length_map, NativeUnrTableInsert.rows_cells; lia).
      rewrite length_map, NativeUnrTableInsert.rows_cells.
      replace (S (List.length (cells l)) + i - List.length (cells l)) with (S i) by lia.
      exact IH.
    + intro Member. apply in_app_or in Member as [Inside|[Same|Tail]].
      * exact (ordered_asym _ _ Larger (proj1 (Forall_forall _ _) Before kv Inside)).
      * subst k. exact (ordered_asym _ _ Larger Larger).
      * exact (IH Tail).
  - subst x x'. apply Forall_cons_iff in Marks as [P Q].
    pose proof (two_answers _ _ _ _ P (Forall_inv Q)) as E. subst k.
    rewrite nth_error_app2 by (rewrite length_map, NativeUnrTableInsert.rows_cells; lia).
    rewrite length_map, NativeUnrTableInsert.rows_cells, Nat.sub_diag. reflexivity.
Qed.

Theorem variable_position_by_keys : forall M a ds L G budget St vt rs ks w s u ms z res,
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M (vars a) = Some (map_value T_variables rs) -> map fst (rows vt) = map fst rs ->
  Keys.key_fits (w,s,u) ->
  search_result ks (eq (Some (enc_typed w s u))) vt ms res ->
  location vt res = Normal z -> Forall typed_mark ms ->
  if Nat.eqb z (List.length rs)
  then Linear.find_var (Linear.svarmap St) w s u = None
  else exists ix node, Linear.find_var (Linear.svarmap St) w s u = Some ix /\
       nth_error rs z = Some (enc_typed w s u,V_index ix) /\
       nth_error (cells vt) z = Some node.
Proof.
  intros * Builder Vars Order Fit Search Place Marks.
  destruct (Keys.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & v & x & d & r & Look & (_ & V & _ & _ & _ & _ & Tables & _) & _).
  assert (Names : rs = map var_row v).
  { unfold fetch in Vars. change (root (vars a)) with a in Vars. rewrite Look in Vars.
    change (Some (map_value T_variables (map var_row v)) =
            Some (map_value T_variables rs)) in Vars.
    injection Vars as Eq. exact (eq_sym Eq). }
  pose proof (Keys.var_keys_fit _ _ _ _ Tables) as Good.
  assert (Sorted : StronglySorted ordered_key (map fst (rows vt))).
  { rewrite Order,Names,Keys.var_rows_keys.
    exact (sorted_keys _ Good (Keys.sorted_rows _ _ (proj1 V))). }
  destruct res as [[j [|]]|e]; [| |discriminate].
  - injection Place as ->. destruct Search as [node Walk].
    pose proof (descent_here _ _ _ _ _ _ Walk) as Chosen.
    pose proof (typed_position _ _ _ _ _ _ Walk Marks Sorted) as Key.
    assert (Length : List.length rs = List.length (cells vt)).
    { rewrite <- (length_map fst rs),<- Order,length_map. apply NativeUnrTableInsert.rows_cells. }
    assert (Earlier : z < List.length rs).
    { rewrite Length. apply nth_error_Some. rewrite Chosen. discriminate. }
    rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Earlier)).
    rewrite Order,Names,Keys.var_rows_keys,nth_error_map,nth_error_map in Key.
    destruct (nth_error v z) as [[[[w' s'] t] ix]|] eqn:Here; [|discriminate].
    assert (Row : nth_error (map key_of v) z = Some (w',s',t))
      by (rewrite nth_error_map,Here; reflexivity).
    assert (Same : Keys.enc_key (w',s',t) = Keys.enc_key (w,s,u))
      by exact (f_equal (fun x => match x with Some v => v | None => VUnit end) Key).
    apply encoded_key_identity in Same; [|exact (every_nth _ _ _ _ _ Good Row)|exact Fit].
    injection Same as -> -> ->. exists ix,node. split.
    + exact (proj1 (proj2 V _ _ _ _) (nth_error_In _ _ Here)).
    + split; [rewrite Names,nth_error_map,Here; reflexivity|exact Chosen].
  - injection Place as <-.
    rewrite <- (NativeUnrTableInsert.rows_cells vt),<- (length_map fst (rows vt)),Order,length_map,Nat.eqb_refl.
    pose proof (typed_position _ _ _ _ _ _ Search Marks Sorted) as Missing.
    destruct (Linear.find_var _ _ _ _) as [ix|] eqn:Found; [|reflexivity].
    exfalso. apply Missing. rewrite Order,Names,Keys.var_rows_keys.
    apply in_map_iff. exists (w,s,u). split; [reflexivity|].
    apply in_map_iff. exists (w,s,u,ix). split; [reflexivity|].
    exact (proj2 (proj2 V _ _ _ _) Found).
Qed.

Theorem variable_position : forall M a ds L G budget St vt ks w s u ms z res,
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M (vars a) = Some (map_value T_variables (rows vt)) ->
  Keys.key_fits (w,s,u) ->
  search_result ks (eq (Some (enc_typed w s u))) vt ms res ->
  location vt res = Normal z -> Forall typed_mark ms ->
  if Nat.eqb z (List.length (rows vt))
  then Linear.find_var (Linear.svarmap St) w s u = None
  else exists ix node, Linear.find_var (Linear.svarmap St) w s u = Some ix /\
       nth_error (rows vt) z = Some (enc_typed w s u,V_index ix) /\
       nth_error (cells vt) z = Some node.
Proof.
  intros * Builder Vars Fit Search Place Marks.
  exact (variable_position_by_keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Builder Vars eq_refl Fit Search Place Marks).
Qed.

(* Both key.term copies use the represented Term's storage test.
   A non-owning term does not consult the allocator on either copy. *)
Definition copy_before v c := if owns_storage v then Acquire (copy_needs v) c else c.

Lemma register_prefix : forall M n K a index key frame t ty factors k xs con dis w s u,
  fetch M (NativeCxxValue.member (at_cell a) F_system_) = Some (enc_system xs con dis) ->
  fetch M ty = Some (type_value w s) ->
  fetch M (NativeCxxValue.member key F_term) = Some (enc_of_term u) ->
  NativeKernelTrees.term_fits u ->
  paired (register_code a index key frame t ty factors k) K (State M n)
    (copy_before (enc_of_term u) (variable_push a (variable_fields w s u) k)) K (State M n).
Proof.
  intros * System Ty Term Fit.
  assert (Steps : exists h f g,
      register_code a index key frame t ty factors k = Peek (NativeCxxValue.member (at_cell a) F_system_) h /\
      h (enc_system xs con dis) = Load ty f /\
      f (type_value w s) = Load (NativeCxxValue.member key F_term) g /\
      g (enc_of_term u) = copy_before (enc_of_term u) (variable_push a (variable_fields w s u) k)).
  { do 3 eexists.
    do 3 (split; [lazymatch goal with |- ?x = _ => let c := eval hnf in x in change x with c end;
                  reflexivity|]).
    cbv beta. unfold copy at 1. rewrite (NativeKernelTrees.tree_copies _ Fit).
    unfold copy_before. destruct (owns_storage (enc_of_term u)); reflexivity. }
  destruct Steps as (h & f & g & Start & Read & Fields & Copy).
  rewrite Start. eapply paired_peek; [exact System|intros; discriminate|].
  rewrite Read. eapply paired_load; [exact Ty|reflexivity|intros; discriminate|].
  rewrite Fields. eapply paired_load; [exact Term|reflexivity|intros; discriminate|].
  rewrite Copy. apply paired_rest.
Qed.

Lemma local_prefix : forall M n K a index key frame t ty factors kind cur cont ret u,
  let c := after_register a index key frame t ty factors kind cur cont ret in
  let k := term_live a index key frame t ty factors cont ret in
  fetch M (NativeCxxValue.member key F_term) = Some (enc_of_term u) ->
  NativeKernelTrees.term_fits u ->
  paired c K (State M n)
    (copy_before (enc_of_term u) (Begin (enc_of_term u) k)) K (State M n).
Proof.
  intros * Read Fit.
  assert (Steps : exists h, c = Load (NativeCxxValue.member key F_term) h /\
    h (enc_of_term u) = copy_before (enc_of_term u) (Begin (enc_of_term u) k)).
  { eexists. split.
    - lazymatch goal with |- ?x = _ => let cmd := eval hnf in x in change x with cmd end. reflexivity.
    - cbv beta. unfold copy at 1. rewrite (NativeKernelTrees.tree_copies _ Fit).
      unfold copy_before. destruct (owns_storage (enc_of_term u)); reflexivity. }
  destruct Steps as (h & Get & Copy). rewrite Get.
  eapply paired_load; [exact Read|reflexivity|intros; discriminate|]. rewrite Copy. apply paired_rest.
Qed.

(* These steps precede #137 and issue no comparisons. Their source
   events remain valid for the policy selected by the subsequent descent. *)
Definition joint_prefix i origin initial d p :=
  exists es, host_walk initial es p /\
    (forall base, source i (table_reply i base) origin es d) /\ client_at i p d.

Lemma joint_step : forall i origin initial d p z y es,
  joint_prefix i origin initial d p ->
  host_walk p es y -> (forall base, source i (table_reply i base) d es z) ->
  client_at i y z -> joint_prefix i origin initial z y.
Proof.
  intros * (fs & Before & Earlier & _) Walk Step At.
  exists (fs ++ es). split; [eapply walks_together; eassumption|].
  split; [intros; eapply course_app; [apply Earlier|apply Step]|exact At].
Qed.

Definition raised_during i origin initial :=
  exists tau own h K s e, joint_prefix i origin initial (tau,Unwound e K s)
    ((actual i,(tau,NativeUnrBufferHost.PUnwound e K own h)) : NativeUnrBufferEndpoint.point).

Definition raised_on i origin initial K :=
  exists tau own h s e, joint_prefix i origin initial (tau,Unwound e K s)
    ((actual i,(tau,NativeUnrBufferHost.PUnwound e K own h)) : NativeUnrBufferEndpoint.point).

Lemma joint_copy_on_exact : forall i origin initial sigma own h c K M n v k,
  joint_prefix i origin initial (sigma,Running c K (State M n)) (at_host i sigma own h c K) ->
  paired c K (State M n) (copy_before v k) K (State M n) ->
  (exists e entry, NativeCxxLogic.only_allocation e /\ joint_prefix i origin initial (sigma,Unwound e K (State M (S n)))
    ((actual i,(sigma,NativeUnrBufferHost.PUnwound e K own entry)) : NativeUnrBufferEndpoint.point)) \/
  exists f saved, joint_prefix i origin initial (sigma,Running k K (State M f)) (at_host i sigma own saved k K).
Proof.
  intros * Prior Ready. pose proof Prior as (_ & _ & _ & Client).
  destruct (Ready i sigma own h Client) as (es & saved & _ & Walk & Steps & End).
  pose proof (joint_step _ _ _ _ _ _ _ _ Prior Walk (fun b => Steps (table_reply i b)) End) as Next.
  unfold copy_before in Next, End. destruct (owns_storage v).
  2: { right. now exists n,saved. }
  destruct (paying_copy _ _ _ _ _ _ _ _ _ End) as (Paid & Source & After).
  assert (Move : forall b, source i (table_reply i b) (sigma,Running (Acquire (copy_needs v) k) K (State M n))
    [RequestAt n 0 (copy_needs v)] (sigma,ends (fun _ => k) K (State M (S n)) (granted i n (copy_needs v)))).
  { intros b. econstructor; [exact (Source _)|constructor]. }
  pose proof (joint_step _ _ _ _ _ _ _ _ Next
    (walk_last _ _ _ ltac:(constructor) _ _ Paid) Move After) as Final.
  destruct (granted i n (copy_needs v)) as [r|e] eqn:Grant.
  - right. exists (S n),(ticked saved). exact Final.
  - left. exists e,(ticked saved). split; [|exact Final].
    unfold granted in Grant.
    destruct (serve (actual i) n 0 (copy_needs v)) eqn:Denied; [|discriminate].
    injection Grant as ->. exact (serve_kind _ _ _ _ _ Denied).
Qed.

Lemma joint_copy_on : forall i origin initial sigma own h c K M n v k,
  joint_prefix i origin initial (sigma,Running c K (State M n)) (at_host i sigma own h c K) ->
  paired c K (State M n) (copy_before v k) K (State M n) ->
  raised_on i origin initial K \/
  exists f saved, joint_prefix i origin initial (sigma,Running k K (State M f)) (at_host i sigma own saved k K).
Proof.
  intros * Prior Ready.
  destruct (joint_copy_on_exact i origin initial sigma own h c K M n v k Prior Ready)
    as [(e & entry & _ & Failed)|Completed].
  - left. exists sigma,own,entry,(State M (S n)),e. exact Failed.
  - now right.
Qed.

Lemma joint_copy : forall i origin initial sigma own h c K M n v k,
  joint_prefix i origin initial (sigma,Running c K (State M n)) (at_host i sigma own h c K) ->
  paired c K (State M n) (copy_before v k) K (State M n) ->
  raised_during i origin initial \/
  exists f saved, joint_prefix i origin initial (sigma,Running k K (State M f)) (at_host i sigma own saved k K).
Proof.
  intros * Prior Ready.
  destruct (joint_copy_on i origin initial sigma own h c K M n v k Prior Ready)
    as [(tau & other & saved & s & e & Raised)|Next].
  - left. exists tau,other,saved,K,s,e. exact Raised.
  - now right.
Qed.

Lemma joint_push : forall i origin initial sigma own h k K M n a fields t,
  let c := variable_push a fields k in
  joint_prefix i origin initial (sigma,Running c K (State M n)) (at_host i sigma own h c K) ->
  registered a t M 0 ->
  raised_during i origin initial \/
  exists xs N saved,
    assign true M (variables_at a) (appended xs fields) = Some N /\
    joint_prefix i origin initial (sigma,Running (k (RVal VUnit)) K (State N (S n)))
      (at_host i sigma own saved (k (RVal VUnit)) K).
Proof.
  intros * Before Count. pose proof Before as (_ & _ & _ & Seen).
  destruct (register_step _ _ _ _ _ _ _ _ _ _ _ _ Seen Count)
    as (xs & N & saved & Read & Walk & Call & Back & _ & Changed).
  pose proof (joint_step _ _ _ _ _ _ _ _ Before Walk (fun b => proj1 (Call b)) Back) as Next.
  unfold granted in Next,Changed.
  destruct (serve (actual i) n 0 (variable_cost xs)) as [err|].
  - left. do 6 eexists. exact Next.
  - right. exists xs,N,saved. exact (conj (proj1 Changed) Next).
Qed.

Lemma attempted_raise : forall i origin initial a D m action part slot gen vt addr idx w s u ix,
  raised_during i origin initial ->
  variable_attempt i origin [] initial a [] D m action part slot gen vt
    TReturn [] addr idx w s u ix.
Proof.
  intros * (tau & own & h & K & s0 & e & trail & Walk & Run & At).
  left. exists trail,(turn (actual i)),tau,own,h,K,s0,e.
  split; [exact Walk|]. split; [|exact At].
  apply keep_course; [apply Run|intros [Bad|Bad]; discriminate].
Qed.

(* Issue the physical insertion only at the reached command. No
   preselected search, result, or clock is supplied by the caller. *)
Lemma joint_attempt : forall i origin initial sigma own h k K M c
    a D m action part slot gen vt addr idx w s u ix fields budget,
  let key := at_cell addr in let index := at_cell idx in let kv := enc_typed w s u in
  let cmd := vars_call a index key k in
  joint_prefix i origin initial (sigma,Running cmd K (State M c)) (at_host i sigma own h cmd K) ->
  variable_link a M D m slot gen vt ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> fetch M key = Some kv ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  variable_budget vt budget -> NativeKernelLinearValues.key_fits (w,s,u) ->
  variable_attempt i origin [] initial a [] D m action part slot gen vt
    TReturn [] addr idx w s u ix.
Proof.
  intros * (trail & Before & Reach & At) (Table & _ & Vars) Have Key Ix Fit Budget Good.
  pose proof (budget_depth _ _ _ _ _ Table Budget) as Depth.
  destruct Budget as (names & Rows & FitKeys & _).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  destruct (NativeUnrTableStable.current_map T_variables (rows vt) (State M c) (vars a) eq_refl)
    as [[vg Map]|Gone]; [|contradiction].
  destruct (variable_search (actual i) [] M c D m action part slot gen vt names w s u a addr index vg TReturn []
    Table Depth Rows FitKeys Good Below Key Map)
    as (marks & stop & End & Walk & earlier & notes & res & d & Split & Result & Done & Search).
  destruct (variables_policy (actual i) M c a addr idx ix fields w s u vt vg (Auto key)
    (eq (Some kv)) earlier res d (turn (actual i)) Have Key Ix Fit Map Result Search)
    as (policy & qs & last & extra & N & f & r & Out & Le & Script & Taken & Quiet & Change & Paid & Run).
  pose proof (result_writes _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as Put.
  rewrite <- (reply_table i policy) in Run.
  pose proof (NativeUnrTableStack.invoke_body _ _ _ _ _ _ _ _ _ (Run Return [])) as Lead.
  destruct (leads_course _ _ _ _ _ Lead sigma) as (ns & tau & Body & _).
  destruct (scheduled_invocation _ _ _ _ _ _ _ _ _ _ Body (fun _ => k) K) as [Invoke Restore].
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (T & Same & Tags & G & Led & Accounts).
  destruct (record_client _ _ _ _ _ _ _ _ _ _ _ _ _ T Same Tags Have Key Put Le)
    as (saved & Written & Ready & New & Marked).
  pose proof (returning _ _ _ _ _ _ _ _ _ Ready New Marked (Restore own G Led Accounts)) as Back.
  right. exists trail,policy,sigma,own,h,k,K,M,c,fields,vg,marks,stop,earlier,notes,res,d,qs,last,
    extra,N,f,r,(Action Control :: ns),tau,saved.
  split; [exact Before|]. split.
  { apply keep_course; [exact (Reach policy)|intros [Bad|Bad]; discriminate]. }
  split; [exact At|]. split; [exact Table|]. split; [exact Map|].
  split; [exact Have|]. split; [exact Key|]. split; [exact Ix|]. split; [exact Fit|].
  split; [exact End|]. split; [exact Walk|]. split; [exact (conj Split (conj Result Done))|].
  split; [exact Script|]. split; [exact Taken|]. split; [exact Quiet|].
  split; [exists ns; exact (conj eq_refl Body)|]. split; [exact Change|].
  split; [exact Written|]. split; [exact Invoke|]. split; [|exact Back].
  apply keep_course; [eapply course_app; [exact (Reach policy)|exact (proj1 Invoke)]|].
  destruct r; intros [Bad|Bad]; discriminate.
Qed.

(* The fresh Term and the argument-order digit are the two steps
   between the second copy and variables_.emplace. *)
Lemma joint_local : forall i origin initial sigma own h M b K
    a idx addr frame t ty factors kind cur tail cont ret w s u ix
    D m action part slot gen vt fields budget,
  let key := at_cell addr in let index := at_cell idx in
  let v := enc_of_term u in
  let live := term_live a index key frame t ty factors (variable_tail kind cur tail cont) ret in
  let cmd := Begin v live in
  joint_prefix i origin initial (sigma,Running cmd K (State M b)) (at_host i sigma own h cmd K) ->
  variable_link a M D m slot gen vt ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> fetch M key = Some (enc_typed w s u) ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  variable_budget vt budget -> NativeKernelLinearValues.key_fits (w,s,u) ->
  variable_attempt i origin [] initial a [] D m action part slot gen vt
    TReturn [] addr idx w s u ix.
Proof.
  intros * Before (Table & Bound & Vars) Builder Key Ix Fit Budget Good.
  pose proof Before as (_ & _ & _ & Client).
  destruct (declares_cell _ _ _ _ _ _ _ _ _ Client) as (Step & BeginStep & Seen).
  set (L := (b,Cell 0 v) :: M). set (F := Automatic b :: K).
  set (entry := NativeUnrBufferClient.declared v h).
  set (after := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b)).
  destruct (NativeUnrTableRegistrationHost.variable_client i sigma own entry a index key frame t ty factors
    kind cur tail cont ret (at_cell b) F (State L (S b)) Seen) as (Arranged & Shift & Placed).
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Low.
  assert (Safe : forall q val, fetch M q = Some val -> fetch L q = Some val).
  { intros q val Get. unfold L. rewrite NativeCxxLogic.fetch_there; [exact Get|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Low)). }
  eapply (joint_attempt i origin initial (fun z => sigma (S z)) own entry after F L (S b)
    a D m action part slot gen vt addr idx w s u ix fields budget).
  - eapply joint_step with (es := [BeginCell v;Action Control]); [exact Before| | |exact Placed].
    + econstructor; [exact Step|]. econstructor; [exact Arranged|constructor].
    + intros policy. econstructor; [exact (BeginStep _)|]. econstructor; [exact (Shift _)|constructor].
  - exact (conj Table (conj Bound (Safe _ _ Vars))).
  - exact (Safe _ _ Builder).
  - exact (Safe _ _ Key).
  - exact (Safe _ _ Ix).
  - exact Fit.
  - exact Budget.
  - exact Good.
Qed.

Theorem register_factors : forall i sigma own h M c K
    a idx addr frame t ty factors kind cur tail cont ret w s u ix
    D m action part slot gen vt ds L G budget St tree,
  let key := at_cell addr in let index := at_cell idx in
  let next := variable_tail kind cur tail cont in
  let local := after_register a index key frame t ty factors kind cur next ret in
  let code := register_code a index key frame t ty factors (fun _ => local) in
  let start := (sigma,Running code K (State M c)) in
  let initial := at_host i sigma own h code K in
  client_at i initial start -> registered a tree M 0 ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  variable_link a M D m slot gen vt ->
  fetch M ty = Some (type_value w s) -> fetch M key = Some (enc_typed w s u) ->
  fetch M index = Some (V_index ix) -> fits_index ix -> NativeKernelLinearValues.key_fits (w,s,u) ->
  registered_variable i start [] initial a D m action part slot gen vt addr idx w s u ix.
Proof.
  intros * At Count Builder Link Ty Key Ix Fit Good.
  apply NativeUnrTablePathWrite.registration_write; [exact (proj1 (proj2 Link))|].
  pose proof (builder_budget _ _ _ _ _ _ _ _ Builder (proj2 (proj2 Link))) as Budget.
  destruct (builder_variables _ _ _ _ _ _ _ _ Builder (proj2 (proj2 Link)))
    as (xs & names & fields & Old & System & _).
  assert (First : joint_prefix i start initial start initial).
  { exists []. split; [constructor|]. split; [intro; constructor|exact At]. }
  pose proof (NativeCxxLogic.fetch_member _ _ F_term _ (enc_of_term u) Key eq_refl) as Term.
  set (push := variable_push a (variable_fields w s u) (fun _ => local)).
  destruct (joint_copy i start initial sigma own h code K M c (enc_of_term u) push First
    (register_prefix M c K a index key frame t ty factors (fun _ => local) xs _ _ w s u
      System Ty Term (proj2 Good))) as [Raised|(n & entry & Before)].
  { now apply attempted_raise. }
  destruct (joint_push i start initial sigma own entry (fun _ => local) K M n a
    (variable_fields w s u) tree Before Count) as [Raised|(ys & N & saved & Put & Written)].
  { now apply attempted_raise. }
  unfold key in Term. rewrite <- (registered_key _ _ _ addr _ Put) in Term.
  set (decl := Begin (enc_of_term u) (term_live a index key frame t ty factors next ret)).
  destruct (joint_copy i start initial sigma own saved local K N (S n) (enc_of_term u) decl Written
    (local_prefix N (S n) K a index key frame t ty factors kind cur next ret u Term (proj2 Good)))
    as [Raised|(b & ready & Open)].
  { now apply attempted_raise. }
  destruct (registered_layout _ _ _ _ _ _ _ _ _ Builder Put) as ((g & layout & cs & New) & _).
  destruct (registered_variables _ _ _ _ Put) as [Spared Outside].
  assert (KeyOther : root key <> a).
  { change (addr <> a). intros ->. unfold key in Key. rewrite Old in Key. discriminate. }
  assert (IxOther : root index <> a).
  { change (idx <> a). intros ->. unfold index in Ix. rewrite Old in Ix. discriminate. }
  destruct Link as (Table & Low & Vars).
  rewrite <- Spared in Vars.
  rewrite <- (Outside _ KeyOther) in Key. rewrite <- (Outside _ IxOther) in Ix.
  exact (joint_local i start initial sigma own ready N b K a idx addr frame t ty factors kind cur
    tail cont ret w s u ix D m action part slot gen vt _ budget Open (conj Table (conj Low Vars))
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ New) Key Ix Fit Budget Good).
Qed.

(* A hit reads this TypedTerm's index. A miss first commits the
   variable, before conversion, division, or plain return. *)
Lemma factor_miss : forall i origin plan history sigma own h K M c
    a D m slot gen vt cq gq t dt g A B method j ty q n f tail
    w s u ds L G budget St,
  let arg := borrowed ty q in
  let cmd := on_miss a arg n f (index_code tail) in
  carrying i origin plan history sigma own h cmd K M c a 0 D m slot gen vt cq gq t dt g A B method j ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt (index_code tail))) ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M (at_cell f) = Some (enc_typed w s u) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinearValues.key_fits (w,s,u) ->
  delivered i origin full_message \/ borrowed_insertion i origin a D m slot gen vt cq gq t w s u.
Proof.
  intros * Current Site Builder Key Ty Good.
  destruct (proj1 (proj2 (proj2 (proj2 Current)))) as (xs & Get & _).
  set (ix := S c). set (N := new_local M ix xs). set (F := Automatic ix :: K).
  set (charge := registered_at a arg n f tail ix).
  destruct (index_prefix i origin plan history sigma own h K M c
    a 0 D m slot gen vt cq gq t dt g A B method j arg n f tail xs charge
    Current Get (fun _ => resting _ _))
    as [Full|(Fits & _ & es & events & saved & Quiet & Free & Prefix & Live)].
  { left. now apply finish_full. }
  destruct (reached_registration a arg n f tail ix Site) as (cv & res & yes & no & rest & Code).
  unfold charge in Live,Prefix. rewrite Code in Live,Prefix.
  set (reg := registration_command a arg n f ix cv res yes no rest).
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Current))) as Low.
  assert (Extend : NativeCxxLogic.extends M N).
  { unfold N,new_local. eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Low|lia]. }
  assert (Still : NativeKernelLinear.builder_at N a ds L G budget St)
    by (eapply NativeKernelLinearConstraints.builder_at_extends; eassumption).
  right.
  exists plan,history,sigma,own,h,K,M,c,ty,q,n,f,tail,dt,g,A,B,method,j,xs,es,events,saved,cv,res,yes,no,rest.
  split; [exact Current|]. split; [exact Get|]. split; [exact Fits|]. split; [exact Quiet|].
  split; [exact Free|]. split; [exact Prefix|]. split; [exact Live|].
  eapply registered_from; [exact (proj1 Live)|].
  destruct Live as (_ & Seen & _ & Paid & Vars).
  exact (register_factors i sigma own saved N (S ix) F a ix f (at_cell (S n)) (RClass 9%positive)
    ty q variable_kind None (SSeq (division_selection cv res yes no) SSkip)
    (after_selected a arg n f rest ix) (index_exit Return n) w s u (List.length xs)
    D m method j slot gen vt ds L G budget St t Seen Paid Still Vars
    (NativeCxxLogic.fetch_extends _ _ _ _ Ty Extend)
    (NativeCxxLogic.fetch_extends _ _ _ _ Key Extend)
    (NativeCxxLogic.fetch_here _ _ _ [] _) Fits Good).
Qed.

Definition physical_lookup i origin a D m slot gen vt cq gq t w s fs St :=
  let u := Normalize.rfactors w s fs in
  ended_early i origin \/
  match Linear.find_var (Linear.svarmap St) w s u with
  | Some ix =>
      (exists z node, nth_error (rows vt) z = Some (enc_typed w s u,V_index ix) /\
        nth_error (cells vt) z = Some node /\ reads_index (actual i) D m node ix) /\
      V.hit_continuation i origin a D m slot gen vt cq gq t
  | None => delivered i origin full_message \/
      borrowed_insertion i origin a D m slot gen vt cq gq t w s u
  end.

Theorem factor_registration : forall i origin plan history sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s parts ds limits G fuel St,
  owed i -> covered vt t ->
  carrying i origin plan history sigma own h (borrow_call a ty q k) K M n
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  NativeKernelLinear.builder_at M a ds limits G fuel St ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M q = Some (factor_vector parts) -> root q <> a -> NativeCxxValue.path q <> [] ->
  Syntax.int_ty_ok w s = true -> parts <> [] -> fits_size (List.length parts) ->
  every NativeKernelTrees.term_fits parts ->
  physical_lookup i origin a D m slot gen vt cq gq t w s parts St.
Proof.
  intros * Ow Names Current Builder Ty Apart Get Away Path OK Nonempty Size Fit.
  destruct (factors_to_key i origin plan history sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s parts ds limits G fuel St
    Current Builder Ty Apart Get Away Path OK Nonempty Size Fit)
    as [Early|(past & tau & held & L & r & f & tail & Site & Low & Higher & Level & Still &
       Good & Read & _ & _ & _ & Called)].
  { left. now apply finish_exit. }
  set (arg := borrowed ty q). set (u := Normalize.rfactors w s parts).
  set (N := (f,Cell 0 (enc_typed w s u)) :: memory (frame_at a L n true)).
  set (F := Automatic f :: short_stack n (Caller k :: K)).
  pose proof (proj2 (proj2 (proj2 (proj2 Called)))) as Link.
  pose proof (proj2 (proj2 Link)) as Vars.
  destruct (builder_budget _ _ _ _ _ _ _ _ Still Vars) as (keys & Rows & Fitted & _).
  assert (Listed : lookup_keys vt).
  { exists (map key_of keys). split; [rewrite Rows; apply NativeKernelLinearValues.var_rows_keys|exact Fitted]. }
  destruct (test_lookup i origin plan past tau own held F N a 0 D m slot gen vt cq gq t
    dt g A B method j arg n f tail w s u N method j (fun _ flag => TReturn flag) []
    Listed Good Called (NativeCxxLogic.fetch_here _ _ _ [] _))
    as [Early|(policy & vg & z & v & ms & full & final & res & qs & last & es & Earlier & Blocks &
       Autos & Age & Map & Found & Loc & Match & Script & Charge & Finish & Client)].
  { left. now apply finish_exit. }
  pose proof (variable_position _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Still Vars Good Found Loc
    (walk_marks _ _ _ _ _ _ _ _ _ _ _ Finish)) as Correct.
  set (d := next (client full)).
  right. unfold chosen_at in Client. destruct (Nat.eqb z (List.length (rows vt))) eqn:Test.
  - rewrite Correct.
    destruct (index_site tail Site) as (cv & result & yes & no & rest & Tail). subst tail.
    destruct Client as (before & rho & saved & Before).
    exact (factor_miss i origin policy before rho own saved F N (S (S d)) a D m slot gen vt cq gq t dt g
      A B method j ty q n f (SSeq (division_selection cv result yes no) rest)
      w s u ds limits G r St Before Site Still (NativeCxxLogic.fetch_here _ _ _ [] _) Read Good).
  - destruct Client as (before & rho & saved & further & Next & Before).
    destruct Correct as (ix & node & Known & Row & Here). rewrite Known.
    destruct Link as ((Slot & Nodes & Balanced) & Below & _).
    split.
    + destruct (handed_reads T_variables D vt vg (State N (S f)) (vars a) z node Nodes Map Here)
        as (kv & value & Chosen & Physical & _).
      rewrite Row in Chosen. injection Chosen as <- <-.
      exists z,node. split; [exact Row|]. split; [exact Here|].
      exact (index_reads _ _ _ _ _ Below
        (NativeCxxLogic.fetch_member _ _ F_second _ (V_index ix) Physical eq_refl)).
    + assert (Valid : z < List.length (cells vt)) by (apply nth_error_Some; rewrite Here; discriminate).
      destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Still) as (_ & _ & Bound).
      change (r <= 4096) in Bound.
      destruct (borrow_hit i origin policy before rho own saved k K a n L r f (enc_typed w s u) d z vg further
        D m slot gen vt cq gq t dt g A B method j Ow Names Low Higher Earlier Level ltac:(lia)
        Valid (ex_intro _ keys Rows) Next (map_clock _ _ _ _ _ d Map) Before) as [Hit After].
      exact (V.after_arrow _ _ _ _ _ _ _ _ _ _ _ Ow Names Hit).
Qed.

(* When registration succeeds, identify the continuation selected by
   the model. In particular a multi-factor product, or an operation
   whose type or arity differs, takes the ordinary bounded result. *)
Definition registration_route sig body G nf St w s fs U ix :=
  let u := Normalize.rfactors w s fs in
  match Linear.find_var (Linear.svarmap St) w s u with
  | Some old => ix = old /\ U = St
  | None =>
    ix = List.length (Linear.svars St) /\
    let T := NativeKernelLinearVariable.variable_registered St w s u in
    match fs with
    | [term] => match term with
    | Syntax.Prim Syntax.OConvert w' s' [x] =>
        if Nat.eqb w' w && Bool.eqb s' s
        then NativeKernelLinear.eventually (fun l =>
          Linear.define_conversion sig body G nf l T ix w s x) U
        else U = T
    | Syntax.Prim op w' s' [x;y] =>
        if Linear.is_division op && Nat.eqb w' w && Bool.eqb s' s
        then NativeKernelLinear.eventually (fun l =>
          Linear.define_division sig body G nf l T w s x y) U
        else U = T
    | _ => U = T
    end
    | _ => U = T
    end
  end.

Lemma registered_result : forall sig body G nf St w s fs U ix,
  NativeKernelLinear.eventually (fun l => Linear.variable sig body G nf l St w s fs) (U,ix) ->
  registration_route sig body G nf St w s fs U ix.
Proof.
  intros * [l Run]. unfold registration_route.
  destruct (Linear.find_var _ _ _ _) as [old|] eqn:Find.
  - specialize (Run (S l) (Nat.le_succ_diag_r _)).
    rewrite (Keys.variable_found_model _ _ _ _ _ _ _ _ _ _ Find) in Run.
    injection Run as <- <-. now split.
  - assert (All : forall d, l <= d ->
      Linear.variable sig body G nf (S d) St w s fs = Some (U,ix)).
    { intros. apply Run. lia. }
    clear Run. set (u := Normalize.rfactors w s fs) in *.
    pose proof (fun d => NativeKernelLinearVariable.variable_new_model sig body G nf d St w s fs u eq_refl Find) as New.
    set (T := NativeKernelLinearVariable.variable_registered St w s u) in *.
    assert (Plain : (forall d, Linear.variable sig body G nf (S d) St w s fs =
        Some (T,List.length (Linear.svars St))) -> ix = List.length (Linear.svars St) /\ U = T).
    { intros Cons. specialize (All _ (le_n _)). rewrite Cons in All. injection All as <- <-. now split. }
    assert (Define : forall f : nat -> option Linear.state,
      (forall d, Linear.variable sig body G nf (S d) St w s fs =
        match f d with Some R => Some (R,List.length (Linear.svars St)) | None => None end) ->
      ix = List.length (Linear.svars St) /\ NativeKernelLinear.eventually f U).
    { intros f Enter. assert (Every : forall d, l <= d -> ix = List.length (Linear.svars St) /\ f d = Some U).
      { intros d Later. specialize (All _ Later). rewrite Enter in All.
        destruct (f d); [|discriminate]. injection All as <- <-. now split. }
      split; [exact (proj1 (Every _ (le_n _)))|]. exists l. intros. apply Every. assumption. }
    clear All. unfold u in New.
    destruct fs as [|x [|y fs]]; [exact (Plain New)| |exact (Plain New)].
    cbn [Normalize.rfactors Normalize.rmul] in New.
    destruct x as [| | |op w' s' args| | | |]; try exact (Plain New).
    destruct op; destruct args as [|x [|y [|z args]]]; try exact (Plain New).
    all: cbn [Linear.is_division andb] in New |- *.
    all: destruct (Nat.eqb w' w && Bool.eqb s' s) eqn:Test; [|exact (Plain New)].
    all: lazymatch goal with
    | |- _ /\ NativeKernelLinear.eventually (fun d =>
        Linear.define_conversion _ _ _ _ d _ _ _ _ _) _ =>
        pose proof (Define (fun d => Linear.define_conversion sig body G nf d T
          (List.length (Linear.svars St)) w s x) New) as [-> Done]; now split
    | |- _ /\ NativeKernelLinear.eventually (fun d =>
        Linear.define_division _ _ _ _ d _ _ _ _ _) _ =>
        exact (Define (fun d => Linear.define_division sig body G nf d T w s x y) New)
    end.
Qed.

(* Both the front path and the two range loops reuse the actual
   variable call and enclosing return proof in value_registration. *)
Theorem value_product : forall i origin plan history sigma own h route
    a ty term frame un u key kv b g expr tag constant ft nt rt kind current tail ret K
    N lower c ds L G prior w s poly normalized index St ts terms fs cf budget
    D m slot gen vt cq gq t A B method j,
  let M := V.value_heap N un u key kv b g (V.read_object w s poly) expr tag terms constant in
  let env := V.value_env a ty term frame (at_cell un) (at_cell key) (at_cell b) (at_cell expr) ft nt rt in
  let code := V.value_entry route env kind current tail ret b g index in
  let start := (sigma,Running code K (State M c)) in
  owed i -> through_call i origin (table_reply i plan) history start ->
  client_at i (at_host i sigma own h code K) start ->
  NativeCxxLogic.below lower N -> lower <= un -> un < key -> key < b -> b < expr ->
  NativeKernelLinear.builder_at N a ds L G budget St ->
  fetch N ty = Some (type_value w s) -> root ty <> a ->
  accounted prior -> poly = Normalize.read w s normalized ->
  NativeKernelLinear.polynomial_fits w s poly -> Syntax.int_ty_ok w s = true ->
  V.value_branch route ds L G prior w s poly index St ts terms fs cf ->
  variable_link a N D m slot gen vt ->
  table_in (memory B) cq gq t -> NativeCxxLogic.below (next B) (memory B) ->
  fetch N (divisions_field a) = Some (map_value T_divisions (rows t)) ->
  exists k es events saved dt vg,
    let monomial := V.item_at b g index in
    let cmd := borrow_call a ty (factor_slot monomial) k in
    let d := V.entry_clock route c in
    let site := (sigma,Running cmd K (State M d)) in
    requests es = [] /\ requests events = [] /\
    host_walk (at_host i sigma own h code K) events (at_host i sigma own saved cmd K) /\
    carrying i origin plan (history ++ es) sigma own saved cmd K M d
      a 0 D m slot gen vt cq gq t dt vg A B method j /\
    (forall policy, exists qs tau N' d' r,
      let result := State (V.value_heap N' un u key kv b g (V.read_object w s poly)
        expr tag terms constant) d' in
      through_call i origin (table_reply i (combine_turns site plan policy))
        ((history ++ es) ++ qs) (tau,ends k K result r) /\
      NativeCxxLogic.below lower N' /\ NativeKernelLinearMembers.away a N N' /\
      V.variable_result i ds L G budget St prior w s (fst poly) index fs cf ts terms
        a N d qs (State N' d') r /\
      (forall v, r = Normal (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) true v)) ->
        exists ix U, v = V_index ix /\ NativeKernelLinear.builder_at N' a ds L G budget U /\
          registration_route (signature_of ds) (body_of ds) G (S (max_term_depth L)) St w s fs U ix)) /\
    physical_lookup i origin a D m slot gen vt cq gq t w s fs St /\
    V.physical_factor i origin a D m slot gen vt cq gq t w s fs.
Proof.
  intros * Ow Run At Low U Key Fresh Older Builder Ty Away Before Poly Fit OK Branch
    Vars Nodes Space Divs.
  destruct (V.value_registration i origin plan history sigma own h route
    a ty term frame un u key kv b g expr tag constant ft nt rt kind current tail ret K
    N lower c ds L G prior w s poly normalized index St ts terms fs cf budget
    D m slot gen vt cq gq t A B method j Ow Run At Low U Key Fresh Older Builder Ty Away
    Before Poly Fit OK Branch Vars Nodes Space Divs)
    as (k & es & events & saved & dt & vg & Quiet & Free & Walk & Current & WP & Division).
  exists k,es,events,saved,dt,vg.
  split; [exact Quiet|]. split; [exact Free|]. split; [exact Walk|]. split; [exact Current|].
  split.
  - intros policy. destruct (WP policy) as (qs & tau & N' & d' & r & Done & Bound & Kept & Post).
    exists qs,tau,N',d',r.
    split; [exact Done|]. split; [exact Bound|]. split; [exact Kept|]. split; [exact Post|].
    intros v ->. destruct Post as (_ & _ & [(ix & Next & Return & Live & _ & _ & _ & Fits & Step & _)
      |(err & Bad & _)]); [|discriminate].
    exists ix,Next. split.
    + unfold as_index in Return. rewrite (NativeKernelLinearMembers.convert_index _ Fits) in Return.
      now injection Return.
    + exact (conj Live (registered_result _ _ _ _ _ _ _ _ _ _ Step)).
  - split; [|exact Division].
    destruct (V.value_locals N lower un u key kv b g (V.read_object w s poly) expr tag terms constant
      Low U Key Fresh Older) as [Ext Read].
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier.
    change (a < lower) in Earlier.
    destruct (V.value_entry_text (actual i) route a ty term frame (at_cell un) (at_cell key) b
      (at_cell expr) ft nt rt kind current tail ret K M c fields g ds L G prior w s poly
      index St ts terms fs cf (NativeCxxLogic.fetch_extends _ _ _ _ Obj Ext) Read Branch)
      as (Past & Position & _).
    destruct (proj1 Past) as [l Steps].
    pose proof (accounted_each _ _ _ _ l w s _ _ _ _ (Steps l (le_n l)) Before) as After.
    pose proof (proj1 (proj2 (builder_accounts _ _ _ _ _ _ _ _ _ Builder After
      (proj2 (proj2 Vars)) Divs))) as Names.
    pose proof (V.read_item _ _ _ _ _ _ _ _ Read Position) as Item.
    set (p := V.item_at b g index).
    assert (Proper : NativeCxxValue.path (factor_slot p) <> []).
    { unfold factor_slot, NativeCxxValue.member. cbn [NativeCxxValue.path].
      destruct (NativeCxxValue.path p); discriminate. }
    assert (Arg : fetch M (factor_slot p) = Some (factor_vector fs))
      by (eapply NativeCxxLogic.fetch_member; [exact Item|reflexivity]).
    assert (Nonempty : fs <> []).
    { apply (NativeKernelLinearValueModel.read_monomial w s normalized fs cf).
      rewrite <- Poly. exact (nth_error_In _ _ Position). }
    destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Fit))) Position) as (Size & Good & _).
    exact (factor_registration i origin plan (history ++ es) sigma own saved k K M (V.entry_clock route c)
      a D m slot gen vt cq gq t dt vg A B method j ty (factor_slot p) w s fs ds L G budget St
      Ow Names Current (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Builder Ext)
      (NativeCxxLogic.fetch_extends _ _ _ _ Ty Ext) Away Arg ltac:(change (b <> a); lia)
      Proper OK Nonempty Size Good).
Qed.
