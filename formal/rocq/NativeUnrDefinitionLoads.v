(* A caller may store arbitrary expressions in unrelated cells. Track
   values visible from its inputs and fresh cells across each client
   transition. A definition or an early refusal cannot supply the source
   of an Expression copy, even through optional and expected wrappers. *)
From Stdlib Require Import List String Bool Arith ZArith Lia FMapPositive.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxHeapLogic NativeCxxOperands NativeKernelSelectorReplacement
  NativeKernelPathReplacement NativeKernelEncoding NativeKernelSourceDispatch NativeKernelLinearState NativeKernelProgram
  NativeCxxSyntax NativeCxxInduction NativeCxxTyping NativeCxxParser NativeCxxSemantics NativeCxxOrder
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferDefinitions NativeUnrBufferUnwind NativeUnrBufferVisible.
From CppL Require NativeKernelSlotReplacement NativeKernelInterface NativeKernelLinearSystemMain NativeKernelLinearValues.
From CppL Require NativeUnrBufferTags NativeUnrBufferEvidence NativeKernelTokens NativeUnrBufferLinks.
From CppL Require Import NativeTypeAdmission NativeKernelObjects NativeKernelOpenObjects
  NativeKernelReachedTokens NativeKernelArgumentOwners NativeObligations.
From CppL Require NativeKernelArithmeticReads NativeUnrRun NativeCxxTokens NativeCxxProgramTokens
  NativeUnrBufferPremiseText NativeUnrBufferWholeUses NativeUnrBufferUpdateDeclaration.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrMarks NativeUnrArgumentPositions
  NativeCxxUnits NativeUnrBufferReview NativeUnrBufferAccessFlow NativeUnrCalls.
From CppL Require Import NativeKernelBoxes NativeKernelRepresentation NativeKernelOpenCoverage
  NativeKernelObjectMatch NativeKernelImageStorage NativeKernelObservedInputs NativeKernelArgumentImage NativeKernelPublicStack
  NativeKernelOpenCaller NativeKernelOpenRefusal NativeKernelSoundness NativeKernelAcceptance.
From CppL Require NativeUnrCheckDispatch NativeUnrTableSurvey KernelEntry NativeKernelGuardEntry NativeUnrTableSorted
  NativeUnrTableChecking NativeUnrTableClientCalls NativeUnrBufferClosures NativeUnrTableRouting NativeUnrTablePickedHost.
From CppL Require NativeUnrBufferFactSource NativeUnrBufferSimple NativeUnrTableSystemResume NativeUnrTableBuildSystemCall.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The early phases exclude linear objects. Across the complete invocation
   their values are allowed, while pointers, spans, references and iterators
   must still point under an argument or into newly allocated storage. *)
Inductive object_policy := EarlyValues | AllValues.
Existing Class object_policy.
#[global] Instance early_values : object_policy | 100 := EarlyValues.

Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Module Args := NativeUnrArgumentPositions.
Module U := NativeCxxUnits.

Section Locations.
Context {coverage : object_policy}.
Definition all_values := match coverage with EarlyValues => false | AllValues => true end.

(* A polymorphic conversion can use the type stored in a vector or an
   expected. Retain the same exclusion there as at a class constructor. *)
Fixpoint admissible (t : rty) : bool :=
 match t with
 | RClass c => negb (Pos.eqb c C_Expression || Pos.eqb c C_Builder) || all_values
 | RPair a b | RExp a b | RMap _ a b => admissible a && admissible b
 | RVec a | ROpt a | RUniq a => admissible a
 | RVariant ts => forallb admissible ts
 | _ => true end.

Definition object_fields c names :=
  admissible (RClass c) &&
  if Pos.eqb c C_Expression then
    match names with
    | [a;b] => Pos.eqb a F_terms && Pos.eqb b F_constant
    | _ => false end
  else true.

Definition declared_fields (fs : list (sym * rty * option value)) :=
  map (fun f => fst (fst f)) fs.

Lemma layout_names : forall c fs, admissible (RClass c) = true ->
  kernel_layout c = Some fs -> object_fields c (declared_fields fs) = true.
Proof.
  intros * Allowed Layout. unfold object_fields. rewrite Allowed.
  destruct (Pos.eqb c C_Expression) eqn:Eq;[|reflexivity].
  apply Pos.eqb_eq in Eq. subst c. vm_compute in Layout. injection Layout as <-. reflexivity.
Qed.

Definition local_node i v :=
  match v with
  | VObj c fs => object_fields c (map fst fs) = true
  | VVec t _ | VOpt t _ => admissible t = true
  | VExp t e _ _ | VMap _ t e _ => admissible t = true /\ admissible e = true
  | _ => points i v
  end.
Definition local_value i := O.every (local_node i).
Definition local_rv i r :=
  match r with RVal v => local_value i v | RLoc p | RMove p => visible i p end.

Lemma local_pair : forall i a b, local_node i (VPair a b).
Proof. reflexivity. Qed.

Lemma local_update : forall i st w v u,
  step_set st w v = Some u -> local_node i v -> local_node i u.
Proof.
  intros * Put Ok.
  destruct st; destruct v; cbn [step_set] in Put; try discriminate;
    repeat match type of Put with
    | context [option_map _ ?r] => destruct r eqn:?; cbn [option_map] in Put
    | context [match ?r with _ => _ end] => destruct r end;
    try discriminate; injection Put as <-; try exact Ok.
  cbn [local_node]. erewrite NativeKernelSlotReplacement.field_names_preserved;[exact Ok|eassumption].
Qed.

Lemma local_get : forall i q v u,
  path_get q v = Some u -> local_value i v -> local_value i u.
Proof. intros. eapply O.every_path_get; [apply local_pair|eassumption|assumption]. Qed.

Lemma local_set : forall i q w v u,
  path_set q w v = Some u -> local_value i w -> local_value i v -> local_value i u.
Proof. intros. eapply O.every_path_set; [apply local_pair|apply local_update|eassumption|assumption|assumption]. Qed.

Lemma updated_projection : forall i st v, local_value i v -> local_value i (projected_write st v).
Proof.
  intros * V. destruct st; try exact V. destruct v; try exact V.
  destruct fields as [|[f a] [|[g b] [|extra fs]]]; try exact V.
  intros x [<-|Here]; [apply local_pair|]. exact (V x (or_intror Here)).
Qed.

(* Inputs can share both the root and arbitrary enclosing objects.
   Update precisely the observed path, including projection of a pair. *)
Lemma overlap : forall i route w v u, path_set route w v = Some u -> local_value i w ->
  forall q y, path_get q u = Some y ->
    (forall x, path_get q v = Some x -> local_value i x) -> local_value i y.
Proof.
  intros i route. induction route as [|st tail IH]; intros w v u Put A q y Read Old.
  - injection Put as <-. exact (local_get _ _ _ _ Read A).
  - destruct q as [|b q].
    + injection Read as <-. exact (local_set _ _ _ _ _ Put A (Old _ eq_refl)).
    + apply path_write_parts in Put as (x & z & Get & SetAt & Put).
      cbn [path_get] in Read, Old. destruct (step_same b st) eqn:S.
      * apply step_same_iff in S. subst b. rewrite Get in Old.
        destruct tail as [|h tail].
        -- injection SetAt as <-. rewrite (selector_readback _ _ _ _ Put) in Read.
           exact (local_get _ _ _ _ Read (updated_projection _ st _ A)).
        -- rewrite (written_child st v x (h::tail) w z u (ltac:(discriminate)) Get SetAt Put) in Read.
           exact (IH _ _ _ SetAt A _ _ Read Old).
      * rewrite (selector_sibling _ _ _ _ Put _) in Read; [exact (Old _ Read)|].
        intros Eq. rewrite (proj2 (step_same_iff _ _) Eq) in S. discriminate.
Qed.

Definition local_cells i := NativeUnrBufferTags.tagged_with
  (fun _ c => local_value i (contents c)) (Nat.leb (next (store_at i))).
Definition local_heap i M := local_cells i M /\ on_inputs i (fun _ => local_value i) M.

Lemma get_local : forall i M p v,
  local_heap i M -> visible i p -> fetch M p = Some v -> local_value i v.
Proof.
  intros * [Fresh Args] [New|Under] Read; [|exact (Args _ _ Under Read)].
  unfold fetch in Read. destruct (lookup _ M) as [c|] eqn:Found; [|discriminate].
  destruct (current p c); [|discriminate].
  exact (local_get _ _ _ _ Read (Fresh _ _ (O.lookup_in _ _ _ Found) (proj2 (Nat.leb_le _ _) New))).
Qed.

Lemma assign_local : forall i M b p w N,
  local_heap i M -> assign b M p w = Some N -> local_value i w -> local_heap i N.
Proof.
  intros * [New Args] Put A. split.
  2: { refine (inputs_written _ _ _ _ _ _ _ Args Put _).
       intros * Write. exact (overlap _ _ _ _ _ Write A). }
  unfold assign in Put.
  destruct (lookup _ M) as [cl|] eqn:Found; [|discriminate].
  destruct (current _ _); [|discriminate].
  destruct (path_set _ _ _) as [u|] eqn:Write; [|discriminate]. injection Put as <-.
  intros a c Here Fresh.
  destruct (update_member _ _ _ _ Here) as [Eq|Old]; [|exact (New _ _ Old Fresh)].
  injection Eq as <- <-. exact (local_set _ _ _ _ _ Write A (New _ _ (O.lookup_in _ _ _ Found) Fresh)).
Qed.

Lemma begin_local : forall i s v,
  local_heap i (memory s) -> local_value i v -> local_heap i (memory (born v s)).
Proof.
  intros * [New Args] Val. split.
  - intros a c [Eq|Old] Fresh; [injection Eq as <- <-; exact Val|exact (New _ _ Old Fresh)].
  - intros q y Under Read. unfold fetch in Read. cbn [born memory lookup fst snd] in Read.
    destruct (Nat.eqb (root q) (next s)); [|exact (Args q y Under Read)].
    destruct (current q _); [exact (local_get _ _ _ _ Read Val)|discriminate].
Qed.

Lemma release_local : forall i a s t,
  next (store_at i) <= a -> local_heap i (memory s) ->
  release a s = Some t -> local_heap i (memory t).
Proof.
  intros * Bound [New Args] Drop.
  pose proof (NativeUnrBufferTags.preserve_release _ _ _ _ _ New Drop) as Fresh. split; [exact Fresh|].
  intros p v Under Read. unfold fetch in Read.
  destruct (Nat.eq_dec (root p) a) as [Eq|Diff].
  - destruct (lookup _ _) as [cl|] eqn:Find; [|discriminate].
    destruct (current p _); [|discriminate].
    rewrite <- Eq in Bound.
    exact (local_get _ _ _ _ Read (Fresh _ _ (O.lookup_in _ _ _ Find) (proj2 (Nat.leb_le _ _) Bound))).
  - apply (Args p v Under). rewrite (NativeUnrBufferEvidence.release_spares _ _ _ _ Drop Diff) in Read.
    exact Read.
Qed.

Definition local_control i c := match c with CReturn r => local_rv i r | _ => True end.

(* For a definition, ClientRegion already checks the dispatch graph.
   During the guard the same heap traversal also checks every synthetic
   dispatch against the actual marks. *)
(* Public checks can first enter the arithmetic subsystem through
   the system constructor or the certificate checker. A marked
   FrameBuffer operation is handled separately at each dispatch. *)
Definition checker_number j :=
  NativeUnrCheckDispatch.public j || Pos.eqb j KernelEntry.entry_point.
Definition ordinary (w : bool) j :=
  if w then checker_number j else NativeUnrCheckDispatch.helper j.
Local Open Scope string_scope.
Local Open Scope list_scope.
Definition linear_name x :=
  String.eqb x "context" || String.eqb x "facts" || String.eqb x "proposition" ||
  String.eqb x "limits" || String.eqb x "locals".
Definition binding (env : links) x p :=
  exists t, assoc x env = Some (LObj t p) \/ assoc x env = Some (LRef t p).
Definition named_slots env := forall x f, assoc x env = Some (LFun f) -> linear_name x = false.
Local Abbreviation translated_id := NativeUnrTableBuildSystemCall.system_variant.
Definition span_value r := exists q f n, r = RVal (VSpan q f n).
Definition current_check i :=
  match i with Check ctx _ => negb (NativeKernelGuardEntry.full_depth (limits ctx)) | _ => false end.
Definition system_arguments (checked : bool) j rs :=
  j = translated_id /\ exists pc rows goal pl locals,
    rs = [RLoc pc; rows; RLoc goal; RLoc pl; locals] /\
    (checked = true -> span_value rows /\ span_value locals).
Definition returned_kind (j : positive) r := if Pos.eqb j 15 then exists p, r = RLoc p else span_value r.
Definition checker_arguments (check : bool) j rs :=
  j = 318%positive /\ exists sys p pl, rs = [sys; RLoc (NativeCxxValue.member p F_certificate); RLoc pl] /\ (check = true -> exists q, sys = RLoc q).
Definition certificate_function (j : positive) :=
  NativeUnrCheckDispatch.helper j || (Pos.leb 314 j && Pos.leb j 318).

(* The certificate checker also admits the two marked table operations
   on coefficients. Track their selected code without authorizing any
   Builder call. The original modes keep their exact dispatch tests. *)
Section Capture.
Variable coefficients : bool.
Variable initial_only : bool.
Variable allow_linear : bool.
Definition reachable_call j := if coefficients then
    if all_values then NativeUnrTableSurvey.untabled j else certificate_function j
  else ordinary allow_linear j.
Definition admissible_call j := NativeUnrTableSurvey.untabled j &&
  Pos.ltb j (NativeUnrMarks.mk_limit NativeUnrRun.kernel_marks) && reachable_call j.

Variable watch : bool.
Definition monitoring := coefficients || watch.
Definition plain_only := negb coefficients && watch.
Definition away_in j := monitoring = true ->
  if coefficients then
    NativeUnrMarks.table_at NativeUnrRun.kernel_marks j = None ->
    NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j = None ->
    reachable_call (NativeUnrBufferReview.entry_number j) = true
  else
  NativeUnrMarks.table_at NativeUnrRun.kernel_marks j = None /\
  (NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j = None ->
   reachable_call (NativeUnrBufferReview.entry_number j) = true).
Definition checked i := allow_linear && watch && current_check i.
Definition converting i j args :=
  checked i && (Pos.eqb j 92 || Pos.eqb j 15) && match args with [RLoc _] => true | _ => false end.
(* The marked guard mode ends at the Builder constructor. It also
   retains the public cut at arithmetic_system. *)
Definition guard_mode := coefficients && initial_only.
Definition permitted_entry j :=
  if guard_mode then away_in j \/ NativeUnrBufferReview.entry_number j = 434%positive
  else away_in j.
Definition at_cut j :=
  if guard_mode then j = translated_id \/ NativeUnrBufferReview.entry_number j = 434%positive
  else j = translated_id.
Lemma regular_entry : forall j, away_in j -> permitted_entry j.
Proof. unfold permitted_entry. destruct guard_mode;auto. Qed.
Lemma translated_cut : forall j, j = translated_id -> at_cut j.
Proof. unfold at_cut. destruct guard_mode;auto. Qed.
Definition permitted_call_in i j rs := permitted_entry j \/
  (allow_linear = true /\ (system_arguments (checked i) j rs \/ (initial_only = false /\ checker_arguments (checked i) j rs))).
Lemma untabled_call_in : forall i j rs, permitted_call_in i j rs -> plain_only = true ->
  NativeUnrMarks.table_at NativeUnrRun.kernel_marks j = None.
Proof.
  intros * [Off|[_ [[-> _]|[_ [-> _]]]]] W;[|reflexivity|reflexivity].
  unfold permitted_entry,guard_mode,away_in,monitoring in Off. unfold plain_only in W. destruct coefficients;[discriminate|exact (proj1 (Off W))].
Qed.
Definition operators us := forall c j, for_class c us = Some j -> away_in j.
Lemma reviewed : forall us, (forall row, In row us ->
  In row (functors kernel_tables ++ stars kernel_tables ++ arrows kernel_tables ++ casts kernel_tables ++ destructors kernel_tables)) ->
  operators us.
Proof.
  intros us InUs c j Get _.
  pose proof (InUs _ (NativeKernelTokens.table_lookup_in _ _ _ _ Get)) as Here.
  assert (Test : forallb (fun row => reachable_call (NativeUnrBufferReview.entry_number (snd row)))
    (functors kernel_tables ++ stars kernel_tables ++ arrows kernel_tables ++ casts kernel_tables ++ destructors kernel_tables) = true)
    by (vm_compute;destruct coverage,coefficients,allow_linear;reflexivity).
  pose proof (proj1 (forallb_forall _ _) Test _ Here) as Ok.
  destruct coefficients;[intros;exact Ok|].
  split; [exact (NativeUnrTableSurvey.operators_untabled c j Here)|intros;exact Ok].
Qed.
Lemma on_marks : forall j mk, NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j = Some mk -> away_in j.
Proof.
  intros * Mark _. destruct coefficients; [intros;congruence|]. split; [|congruence]. unfold NativeUnrMarks.table_at.
  destruct (table_lookup _ _) as [m|] eqn:Here; [|reflexivity].
  pose proof (proj1 (forallb_forall _ _) NativeUnrRun.kernel_apart _
    (NativeUnrMarks.lookup_in _ _ _ _ Here)) as Absent.
  cbn [fst] in Absent. rewrite Mark in Absent. discriminate.
Qed.

Lemma marked_table : forall m u fs j, (monitoring = true -> m = NativeUnrRun.kernel_marks) ->
  (plain_only = true -> False) -> NativeUnrMarks.table_entry m u fs = Some j -> away_in j.
Proof.
  intros * Same Free Entry W. rewrite (Same W) in Entry.
  pose proof (NativeUnrMarks.table_entry_found _ _ _ _ Entry).
  unfold monitoring in W. unfold plain_only in Free.
  destruct coefficients; [intros;congruence|exact (False_rect _ (Free W))].
Qed.

Section Commands.
Variable i : invocation.
Variable closure : lambda -> Prop.

(* Every operand order and each exceptional continuation shares the
   actual set of caller arguments. Automatic addresses can only grow. *)
Fixpoint scoped_in c :=
  match c with
  | Load p k | Peek p k => visible i p /\ forall v, local_value i v -> scoped_in (k v)
  | Write _ _ v k => local_value i v /\ scoped_in k
  | Part p _ k | Anchor p k => visible i p /\ forall q, visible i q -> scoped_in (k q)
  | Acquire _ k | Unchanged _ k | Leave k => scoped_in k
  | Issue k | Choose k | Arrange k => forall n, scoped_in (k n)
  | Inspect k _ => forall M, scoped_in (k M)
  | Begin v k => local_value i v /\ forall p, visible i p -> scoped_in (k p)
  | Enter f k => saved f /\ scoped_in k
  | Loop turn k => scoped_in turn /\ forall u, local_control i u -> scoped_in (k u)
  | Turn (Some u) => local_control i u
  | Invoke j args k => Forall (local_rv i) args /\ permitted_call_in i j args /\
      forall r, local_rv i r -> ((converting i j args = true -> returned_kind j r) /\
        (at_cut j -> initial_only = false)) -> scoped_in (k r)
  | Apply f args k => closure f /\ Forall (local_rv i) args /\ forall r, local_rv i r -> scoped_in (k r)
  | Return r => local_rv i r
  | _ => True
  end
with saved f :=
  match f with
  | Automatic a => next (store_at i) <= a
  | Handler h => forall e, match h e with Some c => scoped_in c | None => True end
  | Destructor last => scoped_in last
  | Turns turn k => scoped_in turn /\ forall u, local_control i u -> scoped_in (k u)
  | Caller k => forall r, local_rv i r -> scoped_in (k r)
  | _ => True
  end.

(* A reference-returning member can forward a nested call. Keep both
   callers together until the nested result is converted to an lvalue.
   An exception discards both callers by the ordinary unwind rule. *)
Fixpoint forward_in (exit : rv -> command) c :=
  match c with
  | Peek p k => visible i p /\ forall v, local_value i v -> forward_in exit (k v)
  | Invoke j rs k => j = 18%positive /\ Forall (local_rv i) rs /\
      forall r, local_rv i r -> forward_in exit (k r)
  | Return (RLoc p) => visible i p /\ scoped_in (exit (RLoc p))
  | Stuck _ => True
  | _ => False
  end.
Inductive stacked : list frame -> Prop :=
| Empty : stacked []
| Push : forall f K, saved f -> stacked K -> stacked (f :: K)
| Forward_in : forall k exit K, checked i = true ->
    (forall r, local_rv i r -> forward_in exit (k r)) -> stacked K ->
    stacked (Caller k :: Caller exit :: K).

Lemma unstack : forall f K, stacked (f :: K) ->
  saved f /\ stacked K \/
  exists k exit tail, f = Caller k /\ K = Caller exit :: tail /\ checked i = true /\
    (forall r, local_rv i r -> forward_in exit (k r)) /\ stacked tail.
Proof.
  intros * Stack. inversion Stack; subst;[left;now split|].
  right. do 3 eexists. split;[reflexivity|]. split;[reflexivity|]. split;[assumption|]. split;assumption.
Qed.
Lemma ordinary_top : forall f K, stacked (f :: K) ->
  (forall k, f <> Caller k) -> saved f /\ stacked K.
Proof.
  intros * Stack Other. destruct (unstack _ _ Stack) as [Pair|(k & ex & tail & Eq & _)];[exact Pair|].
  exact (False_rect _ (Other k Eq)).
Qed.

Definition resident_in K s :=
  next (store_at i) <= next s /\ local_heap i (memory s) /\ stacked K.
Definition relayed_in x :=
  checked i = true /\
  match x with
  | Running c (Caller k::K) s => forward_in k c /\ resident_in K s
  | Unwound _ (Caller _::K) s => resident_in K s
  | _ => False
  end.
Definition retained_at_in x :=
  match x with
  | Running c K s => scoped_in c /\ resident_in K s
  | Unwound _ K s => resident_in K s
  | Stopped _ => True
  end.
Definition enters_in x :=
  match x with
  | Running (Invoke j args _) _ _ => converting i j args = false /\
      (at_cut j -> initial_only = false) /\ scoped_in (NativeUnrHost.entered captured j args)
  | Running (Apply f args _) _ _ => scoped_in (NativeUnrHost.opened captured f args)
  | _ => True
  end.

Lemma drop : forall a K s t,
  resident_in (Automatic a :: K) s -> release a s = Some t -> resident_in K t.
Proof.
  intros * [Bound [Heap Frames]] Pop. destruct (ordinary_top _ _ Frames ltac:(discriminate)) as [Held Rest].
  refine (conj _ (conj (release_local _ _ _ _ Held Heap Pop) Rest)).
  destruct s as [[|[b cl] M] n]; [discriminate|]. cbn [release memory] in Pop.
  destruct (Nat.eqb _ _); [now injection Pop as <-|discriminate].
Qed.

Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Lemma unwind : forall E pick ex K s ev y, resident_in K s ->
  NativeUnrMachine.step E enter open pick (Unwound ex K s) = Some (ev,y) -> retained_at_in y \/ relayed_in y.
Proof.
  intros E pick ex [|f K] s ev y Stay One; [injection One as _ <-; left; exact I|].
  pose proof Stay as [Bound [Heap Stack]].
  destruct (unstack _ _ Stack) as [[Top More]|(k & exit & tail & -> & -> & On & Next & More)].
  2: { injection One as _ <-. right. exact (conj On (conj Bound (conj Heap More))). }
  left. destruct f; cbn [NativeUnrMachine.step NativeUnrMachine.unwind] in One;
    repeat match type of One with context [match ?r with _ => _ end] => destruct r eqn:? end;
    injection One as _ <-; cbn [retained_at_in]; try exact I;
    try exact (conj Bound (conj Heap More)).
  all: try solve [eapply drop; eassumption].
  all: try solve [specialize (Top ex); cbn [saved] in Top; rewrite Heqo in Top; exact (conj Top (conj Bound (conj Heap More)))].
  all: exact (conj Top (conj Bound (conj Heap (Push (Unwinding ex) _ I More)))).
Qed.

Lemma projection_place : forall p t, visible i p ->
  visible i (Place (root p) t (NativeCxxValue.path p)).
Proof.
  intros * Vis. eapply NativeUnrBufferLinks.visible_part; [|exact Vis].
  split; [reflexivity|exists []; now rewrite app_nil_r].
Qed.
Lemma project : forall p g st, visible i p -> visible i (extend g p st).
Proof.
  intros * Vis. eapply NativeUnrBufferLinks.visible_part; [|exact Vis].
  split; [reflexivity|exists [st]; reflexivity].
Qed.

Lemma preserved_or_forwarded_in : forall E pick x ev y, retained_at_in x -> enters_in x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> retained_at_in y \/ relayed_in y.
Proof.
  intros E pick [c K s|ex K s|o] ev y Now Body One;
    [|exact (unwind _ _ _ _ _ _ _ Now One)|discriminate].
  destruct Now as [Code Stay]. pose proof Stay as [Bound [Heap Stack]].
  assert (Ticked : resident_in K (tick s)) by exact (conj (Nat.le_trans _ _ _ Bound (Nat.le_succ_diag_r _)) (conj Heap Stack)).
  destruct c; cbn [NativeUnrMachine.step NativeUnrMachine.perform] in One;
    cbn [scoped_in] in Code; cbn [enters_in] in Body.
  all: lazymatch goal with C : local_rv _ _ |- _ => idtac | _ => left end.
  - destruct (fetch _ _) as [v|] eqn:Read; [|injection One as _ <-; exact I].
    pose proof (proj2 Code _ (get_local _ _ _ _ Heap (proj1 Code) Read)) as Next.
    destruct v; injection One as _ <-; first [exact I|exact (conj Next Stay)].
  - destruct (fetch _ _) as [v|] eqn:Read; injection One as _ <-; [|exact I].
    exact (conj (proj2 Code _ (get_local _ _ _ _ Heap (proj1 Code) Read)) Stay).
  - destruct (assign _ _ _ _) as [M|] eqn:Put; injection One as _ <-; [|exact I].
    exact (conj (proj2 Code) (conj Bound (conj (assign_local _ _ _ _ _ _ Heap Put (proj1 Code)) Stack))).
  - destruct (lookup _ _) as [cl|]; [destruct (current p cl)|]; injection One as _ <-; try exact I.
    exact (conj (proj2 Code _ (project _ _ _ (proj1 Code))) Stay).
  - destruct (lookup _ _) as [cl|]; [destruct (current p cl)|]; injection One as _ <-; try exact I.
    exact (conj (proj2 Code _ (projection_place _ _ (proj1 Code))) Stay).
  - destruct (serve _ _ _ _); injection One as _ <-; [exact Ticked|exact (conj Code Ticked)].
  - injection One as _ <-. exact (conj (Code _) Ticked).
  - injection One as _ <-. exact (conj (Code _) Ticked).
  - injection One as _ <-. exact (conj (Code _) Stay).
  - injection One as _ <-. exact (conj (Code _) Stay).
  - destruct (heap_same _ _); injection One as _ <-; [exact (conj Code Stay)|exact I].
  - injection One as _ <-. refine (conj (proj2 Code (at_cell (next s)) (or_introl Bound)) _).
    exact (conj (proj1 Ticked) (conj (begin_local _ _ _ Heap (proj1 Code)) (Push (Automatic (next s)) _ Bound Stack))).
  - injection One as _ <-. exact (conj (proj2 Code) (conj Bound (conj Heap (Push _ _ (proj1 Code) Stack)))).
  - destruct K as [|f K]; [injection One as _ <-; exact I|].
    destruct f;try solve [injection One as _ <-; exact I];
      destruct (ordinary_top _ _ Stack ltac:(discriminate)) as [Top More];
      try solve [injection One as _ <-; first [exact I|exact (conj Code (conj Bound (conj Heap More)))]].
    destruct (release _ _) as [t|] eqn:Pop; injection One as _ <-; [exact (conj Code (drop _ _ _ _ Stay Pop))|exact I].
  - destruct K as [|[] K]; injection One as _ <-; try exact I.
    exact (conj Bound (conj Heap (proj2 (ordinary_top _ _ Stack ltac:(discriminate))))).
  - injection One as _ <-. exact (conj (proj1 Code) (conj Bound (conj Heap (Push (Turns c k) _ Code Stack)))).
  - destruct K as [|[] K]; try solve [injection One as _ <-; exact I].
    destruct (ordinary_top _ _ Stack ltac:(discriminate)) as [[First Next] More].
    match goal with V : option control |- _ => destruct V end; injection One as _ <-;
      [exact (conj (Next _ Code) (conj Bound (conj Heap More)))|exact (conj First Stay)].
  - injection One as _ <-. destruct Body as [Free [Gate Entered]].
    refine (conj Entered (conj Bound (conj Heap (Push (Caller k) _ _ Stack)))).
    intros r R. apply (proj2 (proj2 Code) r R). split; [congruence|exact Gate].
  - injection One as _ <-. exact (conj Body (conj Bound (conj Heap (Push (Caller k) _ (proj2 (proj2 Code)) Stack)))).
  - destruct K as [|[] K]; injection One as _ <-; try (left;exact I).
    destruct (unstack _ _ Stack) as [[Next More]|(f & ret & tail & Eq & -> & On & Reply & More)].
    + left. exact (conj (Next _ Code) (conj Bound (conj Heap More))).
    + injection Eq as <-. right. exact (conj On (conj (Reply _ Code) (conj Bound (conj Heap More)))).
  - injection One as _ <-. exact Stay.
  - injection One as _ <-. exact I.
Qed.
Lemma preserved_in : forall E pick x ev y, checked i = false -> retained_at_in x -> enters_in x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> retained_at_in y.
Proof.
  intros * Off H In Step. destruct (preserved_or_forwarded_in _ _ _ _ _ H In Step) as [Done|[On _]];[exact Done|congruence].
Qed.
End Commands.

Section DefinitionInputs.
Variable i : invocation.

Lemma local_alt : forall n v, local_value i v -> local_value i (VAlt n v).
Proof. intros n v V x [<-|Sub]; [exact I|exact (V _ Sub)]. Qed.

Local Ltac encoded :=
  repeat first [assumption | progress fold (local_value i) | apply local_alt |
    lazymatch goal with
    | |- local_value i (VObj _ _) =>
        apply O.every_obj; [reflexivity|];
        repeat (apply Forall_cons; [cbn [snd]|]); try apply Forall_nil
    | |- local_value i (VVec _ (map _ _)) =>
        apply O.every_vec; [reflexivity|]; apply Forall_map
    | |- local_value i (enc_int _ _) => unfold enc_int
    | |- local_value i VValueless => unfold VValueless
    | |- local_value _ _ => solve [apply O.every_leaf; [reflexivity|exact I]]
    end].

Lemma local_types : forall T, local_value i (enc_type_node T) /\ local_value i (enc_any_type_node T).
Proof.
  induction T using raw_type_ind'; split; cbn [enc_type_node enc_any_type_node]; encoded.
  all: eapply Forall_impl; [|eassumption]; intros item [A B]; encoded.
Qed.

Lemma local_terms : forall t, local_value i (enc_term_node t).
Proof.
  induction t using native_term_ind'; cbn [enc_term_node]; encoded.
  all: first [unfold enc_type; encoded; apply local_types |
    eapply Forall_impl; [|eassumption]; intros item Inner; encoded].
Qed.

Lemma local_open_terms : forall t, local_value i (enc_any_term_node t).
Proof.
  induction t using any_term_ind'; cbn [enc_any_term_node]; encoded.
  all: first [unfold enc_any_type; encoded; apply local_types |
    eapply Forall_impl; [|eassumption]; intros item Inner; encoded].
Qed.

Lemma context : forall ds token, local_value i (enc_context ds token).
Proof.
  intros *; unfold enc_context; encoded. apply Forall_forall. intros d _.
  unfold enc_definition, enc_ty, enc_of_term, enc_type, enc_term. encoded.
  - apply Forall_forall. intros T _. encoded. apply local_types.
  - apply local_types.
  - apply local_terms.
Qed.

Lemma local_constraint : forall c, local_value i (NativeKernelInterface.enc_constraint c).
Proof.
  intro c. unfold NativeKernelInterface.enc_constraint. encoded.
  apply Forall_forall. intros row _. unfold enc_row,VPair. encoded.
Qed.

Lemma local_emitted : forall sys v,
  NativeKernelLinearSystemMain.emitted_system sys v -> local_value i v.
Proof.
  intros * [_ (vars & hints & _ & ->)].
  unfold enc_system, NativeKernelLinearValues.enc_vars. encoded.
  - apply Forall_forall. intros [var hint] _.
    unfold enc_avar, enc_of_term, enc_term. encoded. apply local_terms.
  - apply Forall_forall. intros c _. apply local_constraint.
  - apply Forall_forall. intros pair _. unfold NativeKernelInterface.enc_disjunction.
    apply O.every_vec; [reflexivity|]. constructor;[apply local_constraint|].
    constructor; [apply local_constraint|constructor].
Qed.

Lemma supplied : forall x, local_value i (given_definition x).
Proof.
  intro x. unfold given_definition, definition_object, enc_type, enc_term. encoded.
  - apply Forall_forall. intros T _. encoded. apply local_types.
  - apply local_types.
  - apply local_terms.
Qed.

Lemma with_gap : forall d, local_value i (enc_any_definition d).
Proof.
  intro d. unfold enc_any_definition, enc_any_type, enc_any_term. encoded.
  - apply Forall_forall. intros T _. encoded. apply local_types.
  - apply local_types.
  - apply local_open_terms.
Qed.


Lemma local_box : forall v, local_value i v -> local_value i (box v).
Proof.
  intros v Good. apply O.every_obj; [reflexivity|]. constructor;[|constructor].
  intros y [<-|H];[exact I|exact (Good _ H)].
Qed.
Local Ltac objects :=
  repeat first [assumption | apply local_open_terms | apply (proj2 (local_types _)) |
    lazymatch goal with
    | |- local_value i (box _) => apply local_box
    | |- local_value i empty_box => unfold empty_box
    | |- local_value i (match ?o with Some _ => _ | None => _ end) =>
        destruct o;cbn [in_box] in *
    | |- local_value i (enc_any_type _) => unfold enc_any_type
    | |- local_value i (enc_any_term _) => unfold enc_any_term
    | |- local_value i (VPair _ _) => unfold VPair
    | |- local_value i (VBool _) => unfold VBool
    end | progress encoded].
Lemma local_proposition : forall p, local_value i (enc_any_prop_node p).
Proof. induction p using any_prop_ind';cbn [enc_any_prop_node];objects. Qed.
Lemma local_certificate : forall c, local_value i (enc_any_certificate_node c).
Proof.
  induction c using any_certificate_ind';cbn [enc_any_certificate_node];objects.
  all: apply Forall_forall;intros row _;unfold enc_row;objects.
Qed.
Lemma local_evidence : forall e, local_value i (enc_any_evid_node e).
Proof.
  induction e using any_evid_ind';cbn [enc_any_evid_node].
  all: unfold enc_any_prop,enc_any_certificate;repeat first [apply local_proposition|apply local_certificate|progress objects].
  all: first [solve [apply Forall_forall;intros T _;objects]|
    eapply Forall_impl;[|eassumption];intros [p subproof] Inner;cbn [fst snd] in *;
    repeat first [apply local_proposition|progress objects]].
Qed.
Lemma local_limits : forall l, local_value i (enc_limits l).
Proof. intro. unfold enc_limits. objects. Qed.

End DefinitionInputs.

Definition argument i r :=
  exists owners v, exposes (memory (store_at i)) owners r v /\ local_value i v.
Lemma arguments_enter : forall i, definition_call i -> owed i ->
  below (next (store_at i)) (memory (store_at i)) /\ Forall (argument i) (arguments i).
Proof.
  intros [c im|x|c im|x]; [contradiction| |contradiction|].
  - intros _ [Bound [_ (owners & im & _ & Receiver & Input)]]. split; [exact Bound|].
    constructor; [|constructor;[|constructor]].
    + do 2 eexists. exact (conj Receiver (context _ _ _)).
    + do 2 eexists. exact (conj Input (supplied _ _)).
  - intros _ [Bound [_ [_ (owners & im & _ & Receiver & Input)]]]. split; [exact Bound|].
    constructor; [|constructor;[|constructor]].
    + do 2 eexists. exact (conj Receiver (context _ _ _)).
    + do 2 eexists. exact (conj Input (with_gap _ _)).
Qed.


Lemma object_argument : forall i r v,
  matches_argument (memory (store_at i)) r v = true -> local_value i v -> argument i r.
Proof.
  intros i r v Read Good. exists (owners_of (memory (store_at i)) [r]),v. split;[|exact Good].
  apply inspect_exact. exact (proj1 (NativeKernelArgumentImage.argument_slot _ [r] r v (or_introl eq_refl)) Read).
Qed.

Lemma check_inputs : forall i, checking i -> owed i ->
  below (next (store_at i)) (memory (store_at i)) /\ Forall (argument i) (arguments i).
Proof.
  intros i Check Ow. pose proof (checking_ready _ Check Ow) as Ready.
  destruct i as [c im| |c im|];try contradiction.
  - destruct Ready as (B & _ & _ & _ & _ & _ & R2 & R3 & _).
    destruct Ow as [Read _]. unfold check_caller,check_slots in Read.
    rewrite !andb_true_iff in Read. destruct Read as [[_ [[[A P] E] L]] _].
    apply lies_representable, prop_fits' in R2. apply lies_representable, evidence_fits in R3.
    split;[exact B|]. repeat (apply Forall_cons;[|]);[| | | |constructor].
    + refine (object_argument (NativeUnrTarget.Check c im) _ _ A _). apply context.
    + refine (object_argument (NativeUnrTarget.Check c im) _ _ P _). rewrite <- (proj2 (prop_is_open _ R2)).
      unfold enc_any_prop. apply O.every_obj; [reflexivity|]. constructor;[apply local_proposition|constructor].
    + refine (object_argument (NativeUnrTarget.Check c im) _ _ E _). rewrite <- (proj2 (evid_is_open _ R3)).
      unfold enc_any_evid. apply O.every_obj; [reflexivity|]. constructor;[apply local_evidence|constructor].
    + refine (object_argument (NativeUnrTarget.Check c im) _ _ L _). apply local_limits.
  - destruct Ready as [[B _] _].
    destruct Ow as [Read _]. destruct (open_caller_live _ _ _ Read) as [_ Slots].
    unfold open_slots in Slots. rewrite !andb_true_iff in Slots. destruct Slots as [[[A P] E] L].
    split;[exact B|]. repeat (apply Forall_cons;[|]);[| | | |constructor].
    + refine (object_argument (CheckGap c im) _ _ A _). apply context.
    + refine (object_argument (CheckGap c im) _ _ P _). unfold enc_any_prop.
      apply O.every_obj;[reflexivity|]. constructor;[apply local_proposition|constructor].
    + refine (object_argument (CheckGap c im) _ _ E _). unfold enc_any_evid.
      apply O.every_obj;[reflexivity|]. constructor;[apply local_evidence|constructor].
    + refine (object_argument (CheckGap c im) _ _ L _). apply local_limits.
Qed.

(* Computing the layout test once handles recursive data classes. It
   checks declared fields and their actual captured initializers. *)
Definition inert_node v :=
  match v with
  | VObj c fs => object_fields c (map fst fs)
  | VOpt t _ | VVec t _ => admissible t
  | VExp t e _ _ | VMap _ t e _ => admissible t && admissible e
  | VPtr (Some _) | VSpan _ _ _ | VRef _ | VIter _ _ => false
  | _ => true
  end.
Definition inert v := forallb inert_node (O.nodes v).
Definition field_ok (x : sym * rty * option value) :=
  admissible (snd (fst x)) && match snd x with Some v => inert v | None => true end.
Lemma layout_checked :
  forallb (fun row => if admissible (RClass (fst row)) then
    forallb field_ok (snd row) else true) kernel_layouts = true.
Proof. vm_compute;destruct coverage;reflexivity. Qed.

Section Construction.
Variable i : invocation.
Lemma inert_local : forall v, inert v = true -> local_value i v.
Proof.
  intros v Test q Here. specialize (proj1 (forallb_forall _ _) Test _ Here) as Ok.
  destruct q; cbn [inert_node] in Ok; try discriminate; try exact Ok; try exact I;
    try exact (proj1 (andb_true_iff _ _) Ok). destruct p; [discriminate|exact I].
Qed.
Definition field_safe (x : sym * rty * option value) :=
  admissible (snd (fst x)) = true /\ match snd x with Some v => local_value i v | None => True end.
Lemma layout_safe : forall c fs, admissible (RClass c) = true ->
  kernel_layout c = Some fs -> Forall field_safe fs.
Proof.
  intros * Kind Get. apply NativeKernelTokens.table_lookup_in in Get.
  pose proof (proj1 (forallb_forall _ _) layout_checked _ Get) as All.
  cbn [fst snd] in All. rewrite Kind in All.
  apply Forall_forall. intros [[f t] d] InF.
  pose proof (proj1 (forallb_forall _ _) All _ InF) as Check.
  unfold field_ok in Check. apply andb_prop in Check as [TypeOk Def].
  split; [exact TypeOk|]. destruct d; [exact (inert_local _ Def)|exact I].
Qed.

Definition built_fields (build : rty -> option value) :=
  fix fields (fs : list (sym * rty * option value)) :=
    match fs with
    | [] => Some []
    | (f,t,d)::fs =>
        match match d with Some v => Some v | None => build t end, fields fs with
        | Some v, Some vs => Some ((f,v)::vs)
        | _,_ => None
        end
    end.
Lemma built_names : forall build fs vs, built_fields build fs = Some vs ->
  map fst vs = declared_fields fs.
Proof.
  intros build fs. induction fs as [|[[f t] d] fs IH]; intros vs Done;
    cbn [built_fields] in Done; [injection Done as <-;reflexivity|].
  destruct (match d with Some v => Some v | None => build t end); [|discriminate].
  fold (built_fields build) in Done.
  destruct (built_fields _ _) as [xs|] eqn:More;[|discriminate]. injection Done as <-.
  cbn [map]. now rewrite (IH _ eq_refl).
Qed.

Lemma fields_built : forall build,
  (forall t v, admissible t = true -> build t = Some v -> local_value i v) ->
  forall fs vs, Forall field_safe fs -> built_fields build fs = Some vs ->
  Forall (fun q => local_value i (snd q)) vs.
Proof.
  intros build Check fs. induction fs as [|[[f t] d] fs IH]; intros vs Fields Done;
    cbn [built_fields] in Done; [injection Done as <-; constructor|].
  apply Forall_cons_iff in Fields as [[Ty Default] Tail]. cbn [snd fst] in Ty, Default.
  destruct (match d with Some v => Some v | None => build t end) as [v|] eqn:Value; [|discriminate].
  fold (built_fields build) in Done.
  destruct (built_fields build fs) as [ws|] eqn:Rest; [|discriminate]. injection Done as <-.
  constructor; [|exact (IH _ Tail eq_refl)]. destruct d; [now injection Value as <-|exact (Check _ _ Ty Value)].
Qed.

Lemma local_pair_value : forall a b, local_value i a -> local_value i b -> local_value i (VPair a b).
Proof. intros. apply O.every_obj; [apply local_pair|repeat constructor; assumption]. Qed.
Lemma local_expected : forall t e b w, admissible t = true -> admissible e = true ->
  local_value i w -> local_value i (VExp t e b w).
Proof. intros * T E W y [<-|Sub]; [exact (conj T E)|exact (W _ Sub)]. Qed.
Lemma local_opt : forall t w, admissible t = true -> local_value i w -> local_value i (VOpt t (Some w)).
Proof. intros * T W y [<-|Sub]; [exact T|exact (W _ Sub)]. Qed.

Local Ltac local_leaf :=
  apply O.every_leaf; [reflexivity|first [exact I|assumption|split; assumption]].
Lemma local_blank : forall fuel t v,
  admissible t = true -> blank kernel_layout fuel t = Some v -> local_value i v.
Proof.
  induction fuel as [|fuel IH]; intros t v Ty Done; [discriminate|].
  destruct t as [k|e| |c|a b|u|u|u e|ts|o a b| | |u| | | |];
    cbn [blank] in Done; try discriminate Done; try apply andb_prop in Ty;
    try solve [injection Done as <-; local_leaf].
  - destruct (kernel_layout c) as [fs|] eqn:Layout; [|discriminate].
    change (option_map (VObj c) (built_fields (blank kernel_layout fuel) fs) = Some v) in Done.
    destruct (built_fields _ _) as [xs|] eqn:Build; [|discriminate]. injection Done as <-.
    apply O.every_obj; [|exact (fields_built _ IH _ _ (layout_safe _ _ Ty Layout) Build)].
    cbn [local_node]. rewrite (built_names _ _ _ Build). exact (layout_names _ _ Ty Layout).
  - destruct Ty as [A B]. destruct (blank _ _ a) as [x|] eqn:X; [|discriminate].
    destruct (blank _ _ b) as [y|] eqn:Y; [|discriminate]. injection Done as <-.
    exact (local_pair_value _ _ (IH _ _ A X) (IH _ _ B Y)).
  - destruct Ty as [T E]. destruct (blank _ _ u) as [w|] eqn:Value; [|discriminate].
    injection Done as <-. exact (local_expected _ _ _ _ T E (IH _ _ T Value)).
  - destruct ts as [|u ts]; [discriminate|]. destruct (blank _ _ u) as [w|] eqn:Value; [|discriminate].
    injection Done as <-. exact (local_alt _ _ _ (IH _ _ (proj1 (andb_prop _ _ Ty)) Value)).
Qed.

Lemma local_fresh : forall fuel t v,
  admissible t = true -> fresh kernel_layout fuel t = Some v -> local_value i v.
Proof.
  induction fuel as [|fuel IH]; intros t v Ty Done; [discriminate|].
  destruct t as [k|e| |c|a b|u|u|u e|ts|o a b| | |u| | | |];
    try exact (local_blank (S fuel) _ _ Ty Done); cbn [fresh] in Done.
  - injection Done as <-. local_leaf.
  - destruct (kernel_layout c) as [fs|] eqn:Layout; [|discriminate].
    change (option_map (VObj c) (built_fields (fresh kernel_layout fuel) fs) = Some v) in Done.
    destruct (built_fields _ _) as [xs|] eqn:Build; [|discriminate]. injection Done as <-.
    apply O.every_obj; [|exact (fields_built _ IH _ _ (layout_safe _ _ Ty Layout) Build)].
    cbn [local_node]. rewrite (built_names _ _ _ Build). exact (layout_names _ _ Ty Layout).
Qed.
End Construction.

Section Conversions.
Variable i : invocation.

Lemma children : forall v, local_value i (VInit v) <-> Forall (local_value i) v.
Proof.
  intro v. split.
  - intros All. apply Forall_forall. intros x Here y Sub. apply All. right.
    apply in_flat_map. exists x. now split.
  - intros All y [<-|Sub]; [exact I|]. apply in_flat_map in Sub.
    destruct Sub as [x [Here InX]]. exact (proj1 (Forall_forall _ _) All _ Here y InX).
Qed.
Lemma node : forall v, local_value i v -> local_node i v.
Proof. intros v H. exact (H _ (O.nodes_self _)). Qed.

Definition converted fuel := forall t v w, admissible t = true -> local_value i v ->
  coerce kernel_layout fuel t v = Some w -> local_value i w.

Lemma converted_elements : forall n, converted n -> forall t vs w, admissible t = true ->
  local_value i (VInit vs) ->
  coerce kernel_layout (S n) (RVec t) (VInit vs) = Some w -> local_value i w.
Proof.
  intros n Prior t vs w T V Done. cbn [coerce] in Done. apply children in V.
  match type of Done with option_map _ ?xs = _ => destruct xs as [ys|] eqn:Out; [|discriminate] end.
  injection Done as <-. apply O.every_vec; [exact T|]. revert ys Out.
  induction V as [|x xs X Rest IH]; intros ys Out; cbv beta iota zeta in Out.
  - injection Out as <-. constructor.
  - destruct (coerce _ _ _ _) as [v|] eqn:Init; [|discriminate].
    match type of Out with match ?r with _ => _ end = _ => destruct r as [l|] eqn:More; [|discriminate] end.
    injection Out as <-. constructor; [exact (Prior _ _ _ T X Init)|exact (IH _ eq_refl)].
Qed.

Lemma aggregate : forall n, converted n -> forall c vs w, admissible (RClass c) = true ->
  local_value i (VInit vs) ->
  coerce kernel_layout (S n) (RClass c) (VInit vs) = Some w -> local_value i w.
Proof.
  intros n Prior c vs w C V Done. cbn [coerce] in Done. apply children in V.
  match type of Done with context [option_map (VObj c) (?fields _ _)] =>
    assert (Build : forall us r, Forall (local_value i) us ->
      match kernel_layout c with
      | Some fs => option_map (VObj c) (fields fs us)
      | None => None end = Some r -> local_value i r) end.
  { intros us r All Out. destruct (kernel_layout c) as [fs|] eqn:Layout; [|discriminate].
    pose proof (layout_safe i c fs C Layout) as Fields.
    match type of Out with option_map _ ?xs = _ => destruct xs as [ys|] eqn:Values; [|discriminate] end.
    injection Out as <-. apply O.every_obj.
    { cbn [local_node]. enough (Names : map fst ys = declared_fields fs) by
        (rewrite Names;exact (layout_names c fs C Layout)).
      clear Layout Done V Fields All. revert us ys Values.
      induction fs as [|[[f t] d] fs IH]; intros [|x xs] ys Values;
        cbv beta iota zeta in Values; try discriminate; [injection Values as <-;reflexivity| |].
      - destruct (match d with Some y => Some y | None => blank kernel_layout 8 t end);[|discriminate].
        match type of Values with match ?r with _ => _ end = _ => destruct r as [l|] eqn:More;[|discriminate] end.
        injection Values as <-. cbn [map declared_fields]. f_equal. exact (IH [] _ More).
      - destruct (coerce _ _ _ _);[|discriminate].
        match type of Values with match ?r with _ => _ end = _ => destruct r as [l|] eqn:More;[|discriminate] end.
        injection Values as <-. cbn [map declared_fields]. f_equal. exact (IH xs _ More). }
    clear Layout Done V. revert us ys All Values.
    induction fs as [|[[f t] d] fs IH]; intros [|x xs] ys All Values;
      cbv beta iota zeta in Values; try discriminate; [injection Values as <-; constructor| |];
      apply Forall_cons_iff in Fields as [[T D] Rest].
    - destruct (match d with Some y => Some y | None => blank kernel_layout 8 t end) as [y|] eqn:Init;
        [|discriminate].
      match type of Values with match ?r with _ => _ end = _ => destruct r as [l|] eqn:More; [|discriminate] end.
      injection Values as <-. constructor; [|exact (IH Rest _ _ All More)].
      destruct d; [injection Init as <-; exact D|exact (local_blank i _ _ _ T Init)].
    - apply Forall_cons_iff in All as [X Tail].
      destruct (coerce _ _ _ _) as [y|] eqn:Init; [|discriminate].
      match type of Values with match ?r with _ => _ end = _ => destruct r as [l|] eqn:More; [|discriminate] end.
      injection Values as <-. constructor; [exact (Prior _ _ _ T X Init)|exact (IH Rest _ _ Tail More)]. }
  destruct vs as [|a [|b vs]]; try exact (Build _ _ V Done).
  destruct (has_type (RClass c) a); [injection Done as <-; exact (Forall_inv V)|exact (Build _ _ V Done)].
Qed.

Local Ltac descend :=
  match goal with
  | Ac : local_value i (VUnexpected ?x) |- local_value i ?x =>
      intros u H; exact (Ac u (or_intror H))
  | Ac : local_value i (VExp _ _ _ ?x) |- local_value i ?x =>
      intros u H; exact (Ac u (or_intror H))
  | Ac : local_value i (VOpt _ (Some ?x)) |- local_value i ?x =>
      intros u H; exact (Ac u (or_intror H))
  | Ac : local_value i (VInit (?x :: _)) |- local_value i ?x =>
      exact (Forall_inv (proj1 (children _) Ac))
  | Ac : local_value i (VInit (_ :: ?x :: _)) |- local_value i ?x =>
      exact (Forall_inv (Forall_inv_tail (proj1 (children _) Ac)))
  end.
Local Ltac leaf :=
  apply O.every_leaf; [reflexivity|first [exact I|assumption|split; assumption]].
Local Ltac nested IH :=
  match goal with
  | A : coerce _ _ ?t ?v = Some ?w |- local_value _ ?w =>
      exact (IH t v w ltac:(assumption) ltac:(first [assumption | descend]) A)
  end.

Local Ltac result Eq :=
  repeat lazymatch type of Eq with
  | Some _ = Some _ => injection Eq as <-
  | None = Some _ => discriminate Eq
  | option_map _ ?o = Some _ => destruct o eqn:?; cbn [option_map] in Eq
  | match ?x with _ => _ end = Some _ => destruct x eqn:?
  end.
Lemma conversion : forall n, converted n.
Proof.
  induction n as [|n IH]; intros t v w Ty Val Out; [discriminate|].
  destruct t, v;
    try solve [match type of Out with
      | coerce _ _ (RVec ?t) (VInit ?xs) = _ => exact (converted_elements _ IH t xs _ Ty Val Out)
      | coerce _ _ (RClass ?c) (VInit ?xs) = _ => exact (aggregate _ IH c xs _ Ty Val Out)
      end];
    cbn [coerce] in Out; result Out; try exact Val; try apply andb_prop in Ty;
    try solve [leaf|descend|apply local_alt; assumption].
  all: try solve [apply local_opt; [exact Ty|nested IH]].
  all: try solve [apply local_expected; destruct Ty as [T E];
    [exact T|exact E|first [descend|nested IH]]].
  all: try solve [apply local_pair_value; destruct Ty as [A B]; nested IH].
  all: try solve [match goal with |- local_value i (VOpt _ ?o) => destruct o;
    [apply local_opt; [exact Ty|descend]|leaf] end].
  all: try solve [match type of Out with blank _ ?n ?t = _ =>
      exact (local_blank i n t _ (proj2 (andb_true_iff _ _) Ty) Out) end].
Qed.

Lemma adaptation : forall v w u, local_value i v -> local_value i w ->
  adapt kernel_layout v w = Some u -> local_value i u.
Proof.
  intros * V W Out. pose proof (node _ V) as Ty. unfold adapt in Out.
  destruct v, w; result Out; try exact W; try solve [leaf].
  all: eapply conversion; [|exact W|exact Out].
  all: try exact Ty.
  all: try solve [apply andb_true_iff; exact Ty].
  all: cbn [local_node] in Ty;unfold object_fields in Ty;apply andb_prop in Ty as [Ty _].
  all: destruct (Pos.eqb _ _); [reflexivity|exact Ty].
Qed.
End Conversions.



Local Opaque conversion_depth kernel_layout.
Section Operands.
Variable i : invocation.
Variable closure : lambda -> Prop.
Local Abbreviation body := (scoped_in i closure).
Local Abbreviation val := (local_value i).
Local Abbreviation rv_ok := (local_rv i).
Local Abbreviation loc := (visible i).

(* Keep the actual continuation of the client. A call or an exceptional
   exit resumes in a saved frame satisfying the same invariant. *)
Definition gives {A} (P : A -> Prop) (m : L.prog A) :=
  forall k, (forall v, P v -> body (k v)) -> body (m k).
Definition any {A} (_ : A) := True.

Lemma composed : forall A B (P : A -> Prop) (Q : B -> Prop) m f,
  gives P m -> (forall v, P v -> gives Q (f v)) -> gives Q (L.sequel m f).
Proof. intros * Input Next k After. apply Input. intros x X. exact (Next x X _ After). Qed.
Lemma cell : forall A (P : A -> Prop) v k,
  val v -> (forall p, loc p -> gives P (k p)) -> gives P (L.with_cell v k).
Proof.
  intros * V K h Tail. split; [exact V|].
  intros p Here. apply K; [exact Here|]. exact Tail.
Qed.
Lemma located : forall A (P : A -> Prop) r k,
  rv_ok r -> (forall p, loc p -> gives P (k p)) -> gives P (L.located r k).
Proof. intros A P [v|p|p] * R K; [apply cell; assumption|exact (K _ R)|exact (K _ R)]. Qed.
Lemma observe : forall r, rv_ok r -> gives val (L.read r).
Proof. intros [v|p|p] R k Tail; [apply Tail; exact R|exact (conj R Tail)|exact (conj R Tail)]. Qed.

Lemma field : forall p f, loc p -> loc (NativeCxxValue.member p f).
Proof.
  intros * Vis. eapply NativeUnrBufferLinks.visible_part; [|exact Vis].
  split; [reflexivity|exists [PField f]; reflexivity].
Qed.
Lemma children_vec : forall t xs, val (VVec t xs) -> Forall val xs.
Proof.
  intros * All. apply Forall_forall. intros x Here y Sub. apply All. right.
  apply in_flat_map. exists x. now split.
Qed.
Lemma children_map : forall o k t rows, val (VMap o k t rows) ->
  Forall (fun r => val (fst r) /\ val (snd r)) rows.
Proof.
  intros * All. apply Forall_forall. intros x Here. split; intros y Sub; apply All; right;
    apply in_flat_map; exists x; split; [exact Here|apply in_or_app; now left|exact Here|apply in_or_app; now right].
Qed.

Local Ltac scalar := apply O.every_leaf; [reflexivity|first [exact I|assumption]].
Lemma moved : forall v, val v -> val (moved_from v).
Proof.
  fix rec 1. intros [| | |c fs| |t [x|]| | | | | | | | | | | | | | |] H;
    pose proof (node _ _ H) as Root; cbn [moved_from option_map is_scalar]; try exact H; try scalar.
  1: { destruct (Pos.eqb c s_pair) eqn:Pair; [|scalar]. apply Pos.eqb_eq in Pair. subst c.
    apply O.every_obj; [reflexivity|].
    assert (All : Forall (fun f => val (snd f)) fs).
    { apply Forall_forall. intros f InF y Here. apply H. right. apply in_flat_map. now exists f. }
    clear H Root. induction fs as [|[f x] fs IH]; [constructor|].
    apply Forall_cons_iff in All as [X F]. constructor; [exact (rec x X)|exact (IH F)]. }
  all: intros y [<-|Sub]; [exact Root|].
  all: lazymatch type of Sub with In _ (O.nodes (moved_from ?w)) =>
    exact (rec w (fun z Z => H z (or_intror Z)) y Sub) end.
Qed.

Lemma copied : forall v, val v -> gives val (L.copy v).
Proof.
  intros v V k Tail. unfold L.copy.
  destruct (copying v); [destruct (owns_storage v); exact (Tail _ V)|exact I|exact I].
Qed.
Lemma taken : forall r, rv_ok r -> gives val (L.obtain r).
Proof.
  intros [v|p|p] R k Tail; [apply Tail; exact R| |].
  - split; [exact R|]. intros v V. exact (copied _ V _ Tail).
  - split; [exact R|]. intros v V. destruct (is_scalar v);
      [exact (Tail _ V)|exact (conj (moved _ V) (Tail _ V))].
Qed.

Lemma coerce_value : forall t v, admissible t = true -> val v ->
  gives val (L.given Construct (coerce kernel_layout conversion_depth t v)).
Proof.
  intros * Ty V k Tail. destruct (coerce _ _ _ _) as [w|] eqn:Out;
    [exact (Tail _ (conversion i _ _ _ _ Ty V Out))|exact I].
Qed.
Local Ltac initialize_case :=
  lazymatch goal with
  | |- gives val (L.given _ _) => apply coerce_value; assumption
  | |- gives val (L.sequel (L.given _ _) _) =>
      eapply composed; [apply coerce_value; assumption|apply copied]
  | |- gives val (L.sequel (L.load _) _) => idtac
  | |- gives val (match ?x with _ => _ end) => destruct x; initialize_case
  end.
Lemma initialize : forall t v, admissible t = true -> val v ->
  gives val (L.initialize kernel_layout t v).
Proof.
  intros t v Ty V. unfold L.initialize. initialize_case.
  all: intros k Tail; split; [exact (node _ _ (Forall_inv (proj1 (children _ _) V)))|];
    intros w W; destruct w; try exact I.
  all: try solve [apply Tail; scalar].
  all: apply copied; [apply O.every_vec; [exact Ty|]|exact Tail].
  all: first [exact (children_vec _ _ W)|
    apply Forall_map; eapply Forall_impl; [|exact (children_map _ _ _ _ W)];
    intros [a b] [A B]; exact (local_pair_value _ _ _ A B)].
Qed.

Lemma into : forall t r, admissible t = true -> rv_ok r ->
  gives val (L.into kernel_layout t r).
Proof.
  intros * T R. destruct t,r;
    try solve [eapply composed; [apply taken; exact R|intros; apply initialize; assumption]].
  all: intros k Tail; split; [exact R|]; intros v V; destruct v; try exact I;
    try exact (Tail _ V).
  all: split; [exact R|]; intros q _; apply Tail; apply O.every_leaf;
    [reflexivity|exact (projection_place i _ _ R)].
Qed.
Lemma reference : forall A (P : A -> Prop) t r f, admissible t = true -> rv_ok r ->
  (forall p, loc p -> gives P (f p)) -> gives P (L.bind_reference kernel_layout t r f).
Proof.
  intros A P t [v|p|p] f T R F.
  1: { eapply composed; [apply initialize; [exact T|exact R]|].
       intros w W. apply cell; assumption. }
  all: destruct t; try exact (F p R).
  all: intros ret Tail; split; [exact R|]; intros v _; cbn [L.sequel];
    destruct (has_type _ _ || _); [exact (F _ R _ Tail)|exact I].
Qed.
Lemma assign_into : forall p w, loc p -> val w ->
  gives any (L.store_converted kernel_layout p w).
Proof.
  intros * Here W k Tail. split; [exact Here|]. intros v V.
  destruct (adapt _ _ _) as [x|] eqn:Out; [|exact I].
  exact (conj (adaptation i _ _ _ V W Out) (Tail tt I)).
Qed.
Lemma assigned : forall p r, loc p -> rv_ok r ->
  gives rv_ok (L.assign_from kernel_layout p r).
Proof.
  intros * Here R. unfold L.assign_from. eapply composed; [apply taken; exact R|].
  intros w W k Tail. destruct (owner_temporary r).
  - split; [exact Here|]. intros v V. destruct (has_type (RUniq RAny) v).
    + exact (conj W (Tail (RLoc p) Here)).
    + destruct (adapt _ _ _) as [x|] eqn:Out; [|exact I].
      exact (conj (adaptation i _ _ _ V W Out) (Tail (RLoc p) Here)).
  - apply assign_into; [exact Here|exact W|]. intros _ _. exact (Tail (RLoc p) Here).
Qed.

Lemma loaded : forall p, loc p -> gives val (L.load p).
Proof. intros * P k Tail. exact (conj P Tail). Qed.
Lemma peeked : forall p, loc p -> gives val (L.peek p).
Proof. intros * P k Tail. exact (conj P Tail). Qed.
Lemma part : forall p st, loc p -> gives loc (L.part p st).
Proof. intros * P k Tail. exact (conj P Tail). Qed.
Lemma anchor : forall p, loc p -> gives loc (L.anchor p).
Proof. intros * P k Tail. exact (conj P Tail). Qed.
Lemma put : forall b p v, val v -> gives any (L.store b p v).
Proof. intros * V k Tail. exact (conj V (Tail _ I)). Qed.
Lemma produce : forall A (P : A -> Prop) a, P a -> gives P (L.done a).
Proof. intros * V k Tail. exact (Tail _ V). Qed.
Lemma invoke : forall id args, away_in id -> Forall rv_ok args -> gives rv_ok (T.call id args).
Proof. intros * Off Args k Tail. exact (conj Args (conj (or_introl (regular_entry _ Off)) (fun r H _ => Tail r H))). Qed.
Lemma fault : forall A (P : A -> Prop) op, gives P (L.fault op).
Proof. intros * k Tail. exact I. Qed.
Lemma thrown : forall A (P : A -> Prop) ex, gives P (L.throw ex).
Proof. intros * k Tail. exact I. Qed.
Lemma given_any : forall A op (a : option A), gives any (L.given op a).
Proof. intros A op [x|] k Tail; [exact (Tail _ I)|exact I]. Qed.
Lemma grant : forall ds, gives any (L.acquire ds).
Proof. intros * k Tail. exact (Tail _ I). Qed.
Lemma numerical : forall v, gives val (L.integer v).
Proof. intros [[l z]|] k Tail; [apply Tail; scalar|exact I]. Qed.

Local Ltac here :=
  first [assumption | exact I |
    lazymatch goal with
    | |- loc (NativeCxxValue.member ?p ?f) => apply field; here
    | |- loc ?p =>
      match goal with
      | H : val (VPtr (Some p)) |- _ => exact (node i _ H)
      | H : val (VRef p) |- _ => exact (node i _ H)
      | H : val (VSpan p _ _) |- _ => exact (node i _ H)
      | H : val (VIter p _) |- _ => exact (node i _ H)
      end
    | |- rv_ok (RVal _) => cbn [local_rv]; here
    | |- rv_ok (RLoc _) => cbn [local_rv]; here
    | |- rv_ok (RMove _) => cbn [local_rv]; here
    | |- val (VPair _ _) => apply local_pair_value; here
    | |- val _ => first [apply O.every_leaf; [reflexivity|cbn [local_node points]; here] |
        match goal with H : val ?v |- val ?w =>
          lazymatch v with
          | VExp _ _ _ w => exact (fun y Y => H y (or_intror Y))
          | VAlt _ w => exact (fun y Y => H y (or_intror Y))
          | VUnexpected w => exact (fun y Y => H y (or_intror Y)) end end]
    | |- Forall _ [] => constructor
    | |- Forall _ (_ :: _) => constructor; here
    end].

Local Ltac primitive :=
  lazymatch goal with
  | |- gives _ (L.fault _) => apply fault
  | |- gives _ (L.throw _) => apply thrown
  | |- gives _ (L.done _) => apply produce; here
  | |- gives _ (L.read _) => apply observe; here
  | |- gives _ (L.load _) => apply loaded; here
  | |- gives _ (L.peek _) => apply peeked; here
  | |- gives _ (L.part _ _) => apply part; here
  | |- gives _ (L.anchor _) => apply anchor; here
  | |- gives _ (L.obtain _) => apply taken; here
  | |- gives _ (L.into _ _ _) => apply into; here
  | |- gives _ (L.store _ _ _) => apply put; here
  | |- gives _ (L.store_converted _ _ _) => apply assign_into; here
  | |- gives _ (L.acquire _) => apply grant
  | |- gives _ (L.given _ (coerce _ _ _ _)) => apply coerce_value; here
  | |- gives _ (L.given _ _) => apply given_any
  | |- gives _ (L.integer _) => apply numerical
  | |- gives _ (T.call _ _) => apply invoke; [first [assumption|match goal with
    | H : operators ?us, E : for_class ?c ?us = Some ?id |- away_in ?id => exact (H _ _ E) end]|here]
  end.
Local Ltac chain :=
  lazymatch goal with
  | |- gives _ (L.sequel _ _) => eapply composed; [chain|intros ? ?; chain]
  | |- gives _ (match ?x with _ => _ end) => destruct x; chain
  | _ => primitive
  end.

Lemma truthy : forall v, gives any (L.truthy v).
Proof. intros v. unfold L.truthy. chain. Qed.
Lemma same_pointer : forall p q, val (VPtr p) -> val (VPtr q) -> gives any (L.same_pointer p q).
Proof. intros * P Q. unfold L.same_pointer. chain. Qed.
Lemma equality : forall x y, val x -> val y -> gives any (L.equality x y).
Proof.
  intros * X Y. unfold L.equality. destruct x, y;
    first [apply same_pointer; assumption|chain].
Qed.
Lemma order : forall k x l y, gives val (L.order_int k x l y).
Proof. intros. unfold L.order_int. chain. Qed.
Lemma pointee : forall r, rv_ok r -> gives loc (L.pointee r).
Proof. intros * R. unfold L.pointee. chain. Qed.
Lemma subscript : forall r x, rv_ok r -> gives rv_ok (L.subscript r x).
Proof. intros * R. unfold L.subscript. destruct r; cbn [local_rv] in R; chain. Qed.
Lemma get : forall t r, rv_ok r -> gives rv_ok (L.get_if t r).
Proof. intros * R. unfold L.get_if. chain. Qed.
Lemma variant : forall t r, rv_ok r -> gives rv_ok (L.get_alternative t r).
Proof. intros * R. unfold L.get_alternative. chain. Qed.

Lemma binary : forall op x y, val x -> val y -> gives val (L.binary op x y).
Proof.
  intros * X Y. unfold L.binary. destruct op;
    try solve [eapply composed; [apply equality; assumption|intros; chain]].
  all: intros k0 Tail; cbv beta iota zeta;
    repeat lazymatch goal with
    | |- body (match ?r with _ => _ end) => destruct r
    | |- body (match ?r with _ => _ end _) => destruct r
    end; first [exact I|apply numerical; exact Tail|apply order; exact Tail|
      apply Tail; scalar].
Qed.
Lemma compound : forall op p r, loc p -> rv_ok r -> gives rv_ok (L.compound kernel_layout op p r).
Proof.
  intros * P R. unfold L.compound.
  eapply composed; [primitive|]. intros y Y. eapply composed; [primitive|]. intros x X.
  eapply composed; [apply binary; assumption|]. intros z Z. chain.
Qed.

Local Ltac elementary :=
  lazymatch goal with
  | |- gives _ (match for_class ?c ?us with _ => _ end) => destruct (for_class c us) eqn:?; elementary
  | |- gives _ (L.sequel _ _) => eapply composed; [elementary|intros ? ?; elementary]
  | |- gives _ (match ?x with _ => _ end) => destruct x; elementary
  | |- gives _ (L.truthy _) => apply truthy
  | |- gives _ (L.pointee _) => apply pointee; here
  | |- gives _ (L.subscript _ _) => apply subscript; here
  | |- gives _ (L.done (match ?x with _ => _ end)) => destruct x; primitive
  | _ => primitive
  end.
Lemma test : forall us r, operators us -> rv_ok r -> gives any (T.truth us r).
Proof. intros * Ops R. unfold T.truth. elementary. Qed.
Lemma dereference : forall us r, operators us -> rv_ok r -> gives rv_ok (T.dereference us r).
Proof. intros * Ops R. unfold T.dereference. elementary. Qed.
Lemma arrow_place : forall us r, operators us -> local_rv i r ->
  gives (fun a => exists p, a = RLoc p /\ visible i p) (T.arrow us r).
Proof.
  intros * Ops R. unfold T.arrow. eapply composed;[apply observe;exact R|].
  intros v V.
  assert (There : forall z, local_rv i z -> gives
    (fun a => exists p, a = RLoc p /\ visible i p) (L.sequel (L.pointee z) (fun p => L.done (RLoc p)))).
  { intros * Z. eapply composed;[apply pointee;exact Z|]. intros p P. apply produce. now exists p. }
  destruct v; try exact (There r R).
  destruct (for_class _ us) as [j|] eqn:Call;[|apply fault].
  eapply composed;[apply invoke;[exact (Ops _ _ Call)|constructor;[exact R|constructor]]|exact There].
Qed.
Lemma arrow : forall us r, operators us -> rv_ok r -> gives rv_ok (T.arrow us r).
Proof.
  intros * Ops R k Next. apply arrow_place;[exact Ops|exact R|].
  intros a [p [-> V]]. exact (Next (RLoc p) V).
Qed.
Lemma method : forall c j r args, away_in j -> rv_ok r -> Forall rv_ok args ->
  gives rv_ok (T.call_member c j r args).
Proof.
  intros c j [v|p|p] args Ok R Tail; unfold T.call_member.
  - intros k Ret. unfold L.sequel,L.done. cbv beta iota. destruct v; try exact I. destruct (Pos.eqb c c0); [|exact I].
    exact (conj (Forall_cons (RVal (VObj c0 fields)) R Tail) (conj (or_introl (regular_entry _ Ok)) (fun r H _ => Ret r H))).
  - elementary.
  - elementary.
Qed.
Lemma selection : forall ref f r, rv_ok r -> gives rv_ok (T.field_access ref f r).
Proof.
  intros ref f [v|p|p] R; cbn [local_rv] in R; unfold T.field_access.
  - destruct v; try apply fault. destruct (field_get f fields) as [v|] eqn:Read; [|apply fault].
    assert (Good : val v).
    { eapply (O.every_step_get _ (local_pair i) (PField f)); [|exact R]. exact Read. }
    destruct v; primitive.
  - elementary.
  - elementary.
Qed.
Lemma cast : forall t v, gives val (L.cast t v).
Proof. intros. unfold L.cast. chain. Qed.
Lemma unary : forall op v, gives val (L.prefix_unary op v).
Proof. intros. unfold L.prefix_unary. elementary. Qed.
Lemma unique : forall t r, admissible t = true -> rv_ok r ->
  gives val (L.make_unique kernel_layout t r).
Proof.
  intros * T R k Tail.
  assert (Made : forall ty, body (L.acquire [Object ty] (fun _ =>
    L.into kernel_layout t r (fun v => k (VUniq (Some v)))))).
  { intros ty. apply into; [exact T|exact R|]. intros v V. apply Tail.
    intros x [<-|Sub]; [exact I|exact (V _ Sub)]. }
  destruct t; try apply Made. intros M. apply Made.
Qed.
Lemma swap : forall a b, rv_ok a -> rv_ok b -> gives rv_ok (L.swap a b).
Proof. intros * A B. unfold L.swap. chain. Qed.
Lemma overflow : forall op a b out, val out -> gives val (L.overflowing op a b out).
Proof. intros * H. unfold L.overflowing. chain. Qed.

(* Both the ordinary map comparator and a call operator receive their
   two keys at the client's actual places, in the chosen order. *)
Definition row_ok r := val (fst r) /\ val (snd r).
Lemma rows_ok : forall o k t rows, admissible k = true -> admissible t = true ->
  Forall row_ok rows -> val (VMap o k t rows).
Proof.
  intros * K T All y [<-|Sub]; [exact (conj K T)|].
  apply in_flat_map in Sub as (r & At & Here).
  destruct (proj1 (Forall_forall _ _) All _ At) as [A B].
  apply in_app_or in Here as [Lft|Rgt]; [exact (A _ Lft)|exact (B _ Rgt)].
Qed.
Lemma inserted : forall n a b rows, val a -> val b -> Forall row_ok rows ->
  Forall row_ok (insert_at n (a,b) rows).
Proof.
  intros * A B Rows. apply Forall_app. split; [apply NativeCxxTokens.forall_firstn; exact Rows|].
  constructor; [exact (conj A B)|apply NativeCxxTokens.forall_skipn; exact Rows].
Qed.
Lemma removed : forall n rows, Forall row_ok rows -> Forall row_ok (remove_at n rows).
Proof.
  intros * Rows. apply Forall_app. split;
    [apply NativeCxxTokens.forall_firstn|apply NativeCxxTokens.forall_skipn]; exact Rows.
Qed.

Lemma as_map : forall A (P : A -> Prop) p f, loc p ->
  (forall o k t rows, admissible k = true -> admissible t = true ->
    Forall row_ok rows -> gives P (f (o,k,t,rows))) ->
  gives P (L.sequel (L.as_map p) f).
Proof.
  intros * Here Next k0 Tail. split; [exact Here|]. intros v V. destruct v; try exact I.
  destruct (node _ _ V) as [K T]. exact (Next _ _ _ _ K T (children_map _ _ _ _ V) _ Tail).
Qed.
Lemma iterator : forall p n, loc p -> gives val (L.iterator p n).
Proof. intros. unfold L.iterator. chain. Qed.
Lemma iterator_visible : forall r p n, rv_ok r ->
  map_iter_position r = Some (p,n) -> loc p.
Proof.
  intros [v|x|x] p n R Hit; try discriminate. destruct v; try discriminate.
  - destruct fields as [|[f x] tail]; [discriminate|].
    destruct x as [| | | | | | | | | | | | | | |q j| | | | |]; try discriminate.
    destruct tail as [|[g y] rest]; [discriminate|].
    destruct y; try discriminate. destruct k; try discriminate.
    destruct rest; [|discriminate]. cbn [map_iter_position] in Hit.
    match type of Hit with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    injection Hit as <- <-.
    apply (node i (VIter q j)). intros w H. apply R. right.
    apply in_flat_map. exists (f,VIter q j). split; [now left|exact H].
  - injection Hit as <- <-. exact (node _ _ R).
Qed.

Local Abbreviation functors_of := (functors kernel_tables).
Lemma comparison_class : forall c j, for_class c functors_of = Some j ->
  val (VObj c []).
Proof.
  intros * Find. apply O.every_leaf; [reflexivity|].
  apply (NativeKernelTokens.table_lookup_in _ _ functors_of) in Find.
  assert (Test : forallb (fun kv => object_fields (fst kv) []) functors_of = true)
    by (vm_compute; reflexivity).
  exact (proj1 (forallb_forall _ _) Test _ Find).
Qed.
Definition orders (less : L.precedes) := forall a b, val a -> val b -> gives any (less a b).
Definition compares (less : L.precedes_at) := forall a b, rv_ok a -> rv_ok b -> gives any (less a b).
Lemma natural : orders L.natural_order.
Proof. intros a b A B. unfold L.natural_order. chain. Qed.
Lemma comparison : forall c, compares (T.map_compare functors_of c).
Proof.
  intros c a b A B. unfold T.map_compare. destruct (for_class _ _) eqn:Find; [|apply fault].
  pose proof (comparison_class _ _ Find).
  assert (Ops : operators functors_of) by (apply reviewed; intros; apply in_or_app; now left).
  pose proof (Ops _ _ Find). elementary.
Qed.
Lemma ordered : forall o, orders (T.map_order functors_of o).
Proof.
  intros [c|]; [|exact natural]. intros a b A B.
  unfold T.map_order. destruct (for_class _ _) eqn:Find; [|apply fault].
  pose proof (comparison_class _ _ Find).
  assert (Ops : operators functors_of) by (apply reviewed; intros; apply in_or_app; now left).
  pose proof (Ops _ _ Find). elementary.
Qed.
Lemma position : forall less k rows n, orders less -> val k -> Forall row_ok rows ->
  gives any (L.position less k rows n).
Proof.
  intros less k rows. induction rows as [|[a b] rows IH]; intros n O K All; cbn [L.position]; [primitive|].
  apply Forall_cons_iff in All as [[A B] Tail].
  eapply composed; [apply O; assumption|]. intros [|] _; [apply IH; assumption|].
  eapply composed; [apply O; assumption|]. intros x H. primitive.
Qed.
Lemma turn_number : forall n x, gives any (L.turn_number n x).
Proof.
  induction n; intros x k Tail; [exact (Tail _ I)|intros c; exact (IHn _ _ Tail)].
Qed.
Lemma directed : forall rows ask fuel spare b, (forall q, gives any (ask q)) ->
  gives any (L.directed rows ask fuel spare b).
Proof.
  intros rows ask fuel. induction fuel as [|fuel IH]; intros spare b Ask; cbn [L.directed]; [apply fault|].
  destruct (inconsistent b); [apply fault|]. eapply composed; [apply turn_number|].
  intros c _. destruct (question_of rows c); repeat match goal with
    | |- gives _ (match ?x with _ => _ end) => destruct x
    end; first [primitive|eapply composed; [apply Ask|intros; apply IH; exact Ask]].
Qed.
Lemma asking : forall less p key q, compares less -> loc p -> rv_ok key ->
  gives any (L.ask_row less p key q).
Proof.
  intros * O P K. unfold L.ask_row. eapply composed; [primitive|]. intros r R.
  destruct q; apply O; here.
Qed.
Lemma search : forall less p key n, compares less -> loc p -> rv_ok key ->
  gives any (L.find_row less p key n).
Proof.
  intros * O P K. unfold L.find_row,L.sought. eapply (composed _ _ any); [|intros; primitive].
  destruct (Nat.eqb n 0); [primitive|]. apply directed. intros. apply asking; assumption.
Qed.
Lemma search_again : forall less p key n b, compares less -> loc p -> rv_ok key ->
  gives any (L.again n (L.ask_row less p key) b).
Proof.
  intros * O P K. unfold L.again. destruct (Nat.eqb n 0); [primitive|].
  apply directed. intros. apply asking; assumption.
Qed.
Lemma keyed : forall A (P : A -> Prop) t a f, admissible t = true -> rv_ok a ->
  (forall r p, rv_ok r -> loc p -> gives P (f r p)) ->
  gives P (L.keyed kernel_layout t a f).
Proof.
  intros A P t [v|p|p] f T R F; cbn [L.keyed].
  1: { eapply composed; [apply coerce_value; assumption|]. intros w W.
       apply cell; [exact W|]. intros q Q. apply F; exact Q. }
  all: eapply composed; [apply loaded; exact R|]; intros v V; destruct (has_type t v);
    [apply F; exact R|apply fault].
Qed.

Lemma blank : forall t, admissible t = true ->
  gives val (L.given Construct (NativeCxxMachine.blank kernel_layout 8 t)).
Proof.
  intros * T k Tail. destruct (NativeCxxMachine.blank _ _ _) as [x|] eqn:Out;
    [exact (Tail _ (local_blank i _ _ _ T Out))|exact I].
Qed.
Local Ltac search_steps :=
  lazymatch goal with
  | |- gives _ (L.sequel (L.as_map _) _) =>
      apply as_map; [here|intros ? ? ? ? ? ? ?; search_steps]
  | |- gives _ (L.keyed _ _ _ _) =>
      apply keyed; [assumption|here|intros ? ? ? ?; search_steps]
  | |- gives _ (L.sequel (if ?b then _ else _) _) => destruct b; search_steps
  | |- gives _ (L.sequel (L.done tt) _) =>
      eapply (composed _ _ any); [primitive|intros; search_steps]
  | |- gives _ (L.sequel _ _) => eapply composed; [search_steps|intros ? ?; search_steps]
  | |- gives _ (L.find_row _ _ _ _) => apply search; here
  | |- gives _ (L.again _ _ _) => apply search_again; here
  | |- gives _ (L.position _ _ _ _) => apply position; here
  | |- gives _ (L.iterator _ _) => apply iterator; here
  | |- gives _ (L.given _ (NativeCxxMachine.blank _ _ _)) => apply blank; assumption
  | |- gives _ (L.store _ _ (VMap _ _ _ (insert_at _ _ _))) =>
      apply put,rows_ok; [assumption|assumption|apply inserted; here]
  | |- gives _ (L.store _ _ (VMap _ _ _ (remove_at _ _))) =>
      apply put,rows_ok; [assumption|assumption|apply removed; assumption]
  | |- gives _ (match ?x with _ => _ end) => destruct x; search_steps
  | _ => first [primitive|eassumption]
  end.
Lemma map_emplace : forall less p k row, orders less -> loc p -> val k -> gives val row ->
  gives rv_ok (L.map_emplace kernel_layout less p k row).
Proof. intros * C P K R. unfold L.map_emplace. search_steps. Qed.
Lemma map_erase : forall less p x, orders less -> loc p -> val x ->
  gives rv_ok (L.map_erase kernel_layout less p x).
Proof. intros * C P X. unfold L.map_erase. search_steps. Qed.
Lemma map_subscript : forall less p k, orders less -> loc p -> val k ->
  gives rv_ok (L.map_subscript kernel_layout less p k).
Proof. intros * C P K. unfold L.map_subscript. search_steps. Qed.
Lemma map_find : forall less p k, orders less -> loc p -> val k ->
  gives rv_ok (L.map_find kernel_layout less p k).
Proof. intros * C P K. unfold L.map_find. search_steps. Qed.
Lemma compared_emplace : forall less p a row, compares less -> loc p -> rv_ok a -> gives val row ->
  gives rv_ok (L.compared_emplace kernel_layout less p a row).
Proof. intros * C P A R. unfold L.compared_emplace. search_steps. Qed.
Lemma compared_find : forall less p a, compares less -> loc p -> rv_ok a ->
  gives rv_ok (L.compared_find kernel_layout less p a).
Proof. intros * C P A. unfold L.compared_find. search_steps. Qed.

Lemma collected : forall vs, Forall val vs -> val (VInit vs).
Proof.
  intros * All y [<-|Sub]; [exact I|]. apply in_flat_map in Sub as (x & At & Here).
  exact (proj1 (Forall_forall _ _) All _ At _ Here).
Qed.
Local Ltac map_steps :=
  lazymatch goal with
  | |- gives _ (L.sequel (L.as_map _) _) =>
      apply as_map; [here|intros ? ? ? ? ? ? ?; map_steps]
  | |- gives _ (L.sequel _ _) => eapply composed; [map_steps|intros ? ?; map_steps]
  | |- gives _ (L.done (VInit _)) => apply produce, collected; here
  | |- gives _ (L.done _) => primitive
  | |- gives _ (L.subscript _ _) => apply subscript; here
  | |- gives _ (T.with_order _ _ _) => unfold T.with_order; map_steps
  | |- gives _ (L.map_emplace _ _ _ _ _) =>
      apply map_emplace; [apply ordered|here|here|map_steps]
  | |- gives _ (L.map_find _ _ _ _) => apply map_find; [apply ordered|here|here]
  | |- gives _ (L.map_subscript _ _ _ _) => apply map_subscript; [apply ordered|here|here]
  | |- gives _ (L.map_erase _ _ _ _) =>
      apply map_erase; [first [apply natural|apply ordered]|here|here]
  | |- gives _ (L.compared_find _ _ _ _) => apply compared_find; here
  | |- gives _ (L.compared_emplace _ _ _ _ _) =>
      apply compared_emplace; [first [apply comparison|assumption]|here|here|map_steps]
  | |- gives _ (L.given _ (NativeCxxMachine.blank _ _ _)) => apply blank; assumption
  | |- gives _ (match map_iter_position ?r with _ => _ end) =>
      let Seen := fresh "Seen" in destruct (map_iter_position r) as [[? ?]|] eqn:Seen;
      [pose proof (iterator_visible r _ _ ltac:(here) Seen); map_steps|apply fault]
  | |- gives _ (match ?x with _ => _ end) => destruct x; map_steps
  | _ => primitive
  end.
Lemma index : forall r a, rv_ok r -> rv_ok a -> gives rv_ok (T.index_any kernel_layout functors_of r a).
Proof.
  intros * R A. unfold T.index_any. eapply composed; [apply observe; exact R|].
  intros v V. destruct v; try solve [eapply composed; [apply observe; exact A|intros; apply subscript; exact R]].
  destruct (node _ _ V) as [K W]. destruct r; cbn [local_rv] in R; map_steps.
Qed.
Lemma compared_method : forall less m p args, compares less -> loc p -> Forall rv_ok args ->
  gives rv_ok (T.compared_method kernel_layout less m p args).
Proof.
  intros * C P All. destruct args as [|a [|b [|c [|x xs]]]]; try apply fault;
    repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H as [? ?] end;
    cbn [T.compared_method]; map_steps.
Qed.
Lemma map_method : forall m r args, rv_ok r -> Forall rv_ok args ->
  gives rv_ok (T.map_method kernel_layout functors_of m r args).
Proof.
  intros * R All. unfold T.map_method,T.by_order. apply located; [exact R|]. intros p P.
  apply as_map; [exact P|]. intros [c|] k t rows K T Rows; [apply compared_method; [apply comparison|assumption|assumption]|].
  cbn [fst]. destruct args as [|a [|b [|c [|x xs]]]]; try apply fault;
    repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H as [? ?] end; map_steps.
Qed.

Lemma append : forall p row, loc p -> (forall t, admissible t = true -> gives val (row t)) ->
  gives rv_ok (L.append p row).
Proof.
  intros * P Row. unfold L.append. eapply composed; [primitive|]. intros v V.
  destruct v; try apply fault.
  - eapply composed; [apply Row; reflexivity|]. intros x _. chain.
  - eapply composed; [primitive|]. intros _ _. eapply composed; [apply Row; exact (node _ _ V)|].
    intros x X. eapply composed; [apply put,O.every_vec; [exact (node _ _ V)|apply Forall_app]|intros; primitive].
    split; [exact (children_vec _ _ V)|here].
Qed.
Lemma pop : forall t x xs, val (VVec t (x::xs)) -> val (VVec t (removelast (x::xs))).
Proof.
  intros * V. apply O.every_vec; [exact (node _ _ V)|apply NativeCxxTokens.forall_removelast].
  exact (children_vec _ _ V).
Qed.
Lemma observation : forall m v, gives val (L.observe m v).
Proof. intros. unfold L.observe. chain. Qed.

Local Ltac method_steps :=
  lazymatch goal with
  | |- gives _ (L.sequel _ _) => eapply composed; [method_steps|intros ? ?; method_steps]
  | |- gives _ (L.located _ _) => apply located; [here|intros ? ?; method_steps]
  | |- gives _ (L.observe _ _) => apply observation
  | |- gives _ (L.append _ _) => apply append; [here|intros ? ?; method_steps]
  | |- gives _ (L.initialize _ _ (VInit _)) => apply initialize; [here|apply collected; here]
  | |- gives _ (L.iterator _ _) => apply iterator; here
  | |- gives _ (L.subscript _ _) => apply subscript; here
  | |- gives _ (L.store _ _ (VMap ?o ?k ?t [])) =>
      match goal with H : val (VMap o k t _) |- _ => destruct (node _ _ H); apply put,rows_ok; here end
  | |- gives _ (L.store _ _ (VVec ?t [])) =>
      match goal with H : val (VVec t _) |- _ => apply put, O.every_vec; [exact (node _ _ H)|constructor] end
  | |- gives _ (L.store _ _ (VVec _ (removelast _))) => apply put,pop; here
  | |- gives _ (match ?x with _ => _ end) => destruct x; method_steps
  | _ => primitive
  end.
Lemma library_call : forall m r args, rv_ok r -> Forall rv_ok args ->
  gives rv_ok (L.call_method kernel_layout m r args).
Proof.
  intros * R All. destruct args as [|a [|b [|c xs]]];
    repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H as [? ?] end;
    destruct m; cbn [L.call_method]; try apply fault; method_steps.
Qed.
Lemma library_method : forall m r args, rv_ok r -> Forall rv_ok args ->
  gives rv_ok (T.library_method kernel_layout functors_of m r args).
Proof.
  intros * R All. unfold T.library_method. match goal with |- gives _ (if ?b then _ else _) => destruct b end; [now apply map_method|].
  match goal with |- gives _ (match ?q with _ => _ end) => destruct q end; [now apply library_call|apply fault].
Qed.

Definition compares_at less := forall p q, loc p -> loc q -> gives (@any bool) (less p q).
Lemma merged : forall n less p q j k xs ys, compares_at less -> loc p -> loc q ->
  Forall val xs -> Forall val ys -> gives (Forall val) (L.merged n less p q j k xs ys).
Proof.
  induction n; intros * C P Q X Y; [apply fault|]. cbn [L.merged].
  destruct xs as [|x xs], ys as [|y ys]; try solve [primitive].
  eapply composed; [primitive|]. intros a A. eapply composed; [primitive|]. intros b B.
  eapply composed; [apply C; assumption|]. intros [|] _.
  - apply Forall_cons_iff in Y as [V Rest]. eapply composed; [apply IHn; assumption|]. intros; primitive.
  - apply Forall_cons_iff in X as [V Rest]. eapply composed; [apply IHn; assumption|]. intros; primitive.
Qed.
Lemma pushed : forall p xs, loc p -> Forall val xs -> gives any (L.push_all p xs).
Proof.
  intros p xs P V. induction V as [|x xs X Rest IH]; cbn [L.push_all]; [primitive|].
  eapply composed; [apply append; [exact P|intros; apply copied; exact X]|intros; exact IH].
Qed.
Lemma inspect : forall less p n, gives any (L.inspect_range less p n).
Proof. intros * k Tail M. exact (Tail _ I). Qed.
Lemma merge : forall less a b out, compares_at less -> rv_ok a -> rv_ok b -> rv_ok out ->
  gives rv_ok (L.merge less a b out).
Proof.
  intros * C A B O. destruct a,b,out; try apply fault.
  destruct v; try apply fault. match goal with ptr : option place |- _ => destruct ptr; [|apply fault] end.
  cbn [local_rv] in O. cbn [L.merge]. eapply composed; [primitive|]. intros x X.
  eapply composed; [primitive|]. intros y Y. eapply composed; [primitive|]. intros z Z.
  destruct x; try apply fault. destruct y; try apply fault. destruct z; try apply fault.
  eapply composed; [apply inspect|]. intros _ _. eapply composed; [apply inspect|]. intros _ _.
  eapply composed; [apply merged; [exact C|exact A|exact B|exact (children_vec _ _ X)|exact (children_vec _ _ Y)]|].
  intros r R. eapply composed; [apply pushed; here|intros; primitive].
Qed.
Lemma visit : forall fs r, rv_ok r ->
  Forall (fun f => forall q, loc q -> gives rv_ok (f q)) fs ->
  gives rv_ok (T.visit_instances fs r).
Proof.
  intros * R F. unfold T.visit_instances. apply located; [exact R|]. intros p P.
  eapply composed; [primitive|]. intros x X. destruct x; try apply fault.
  destruct (nth_error _ _) as [f|] eqn:At; [|apply fault].
  eapply composed; [primitive|]. intros q Q. exact (proj1 (Forall_forall _ _) F _ (nth_error_In _ _ At) _ Q).
Qed.

Definition valid_type (u : option rty) := match u with Some t => admissible t = true | None => True end.
Definition type_list := Forall valid_type.
Lemma result_error : forall v, val v -> val (VUnexpected v).
Proof. intros * V y [<-|Sub]; [exact I|exact (V _ Sub)]. Qed.
Lemma shared : gives val L.make_shared.
Proof. intros k Tail u. apply Tail. scalar. Qed.
Lemma string_of : forall v, gives val (L.to_string v).
Proof. intros. unfold L.to_string. chain. Qed.
Lemma holds : forall t r, rv_ok r -> gives any (L.holds t r).
Proof. intros * R. unfold L.holds. chain. Qed.
Lemma bits : forall v, gives val (L.bit_width v).
Proof. intros. unfold L.bit_width. chain. Qed.
Lemma limit : forall t, gives val (L.limit_max t).
Proof. intros. unfold L.limit_max. chain. Qed.
Lemma ordering : forall f v, gives val (L.ordering f v).
Proof. intros. unfold L.ordering. chain. Qed.
Lemma extrema : forall larger a b, gives val (L.extremum larger a b).
Proof. intros. unfold L.extremum. chain. Qed.

Local Ltac builtin :=
  lazymatch goal with
  | |- gives _ (L.sequel _ _) => eapply composed; [builtin|intros ? ?; builtin]
  | |- gives _ (L.done (VUnexpected _)) => apply produce,result_error; here
  | |- gives _ (L.done (match ?r with _ => _ end)) => destruct r; primitive
  | |- gives _ L.make_shared => apply shared
  | |- gives _ (L.make_unique _ _ _) => apply unique; here
  | |- gives _ (L.to_string _) => apply string_of
  | |- gives _ (L.bit_width _) => apply bits
  | |- gives _ (L.ordering _ _) => apply ordering
  | |- gives _ (L.limit_max _) => apply limit
  | |- gives _ (L.extremum _ _ _) => apply extrema
  | |- gives _ (L.get_if _ _) => apply get; here
  | |- gives _ (L.get_alternative _ _) => apply variant; here
  | |- gives _ (L.holds _ _) => apply holds; here
  | |- gives _ (L.swap _ _) => apply swap; here
  | |- gives _ (L.overflowing _ _ _ _) => apply overflow; here
  | |- gives _ (match ?x with _ => _ end) =>
      lazymatch type of x with
      | list (option rty) =>
          destruct x as [|[t|] [|u vs]];
            try match goal with H : type_list (Some _ :: _) |- _ => pose proof (Forall_inv H) end; builtin
      | _ => destruct x; builtin
      end
  | _ => primitive
  end.
Lemma library_function : forall f ts args, type_list ts -> Forall rv_ok args ->
  gives rv_ok (T.library_function kernel_layout f ts args).
Proof.
  intros * Types All. destruct args as [|a [|b [|c [|x xs]]]]; try apply fault;
    repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H as [? ?] end;
    cbn [T.library_function]; builtin.
Qed.

Definition same_marks m := monitoring = true -> m = NativeUnrRun.kernel_marks.
Lemma chosen_ok : forall m c r fs j, same_marks m ->
  NativeUnrMarks.chosen m c r fs = Some j -> away_in j.
Proof.
  intros * Same Pick W. rewrite (Same W) in Pick.
  destruct (NativeUnrMarks.chosen_found _ _ _ _ _ Pick) as (mk & At & _).
  exact (on_marks _ _ At W).
Qed.
Lemma marked_method : forall marks c m r args, same_marks marks -> rv_ok r -> Forall rv_ok args ->
  gives rv_ok (T.marked_method kernel_layout kernel_tables marks c m r args).
Proof.
  intros * Same R All. unfold T.marked_method. destruct (NativeUnrMarks.chosen _ _ _ _) eqn:Pick;
    [|now apply library_method].
  pose proof (chosen_ok _ _ _ _ _ Same Pick). primitive.
Qed.
Lemma marked_index : forall marks c r a, same_marks marks -> rv_ok r -> rv_ok a ->
  gives rv_ok (T.marked_index kernel_layout kernel_tables marks c r a).
Proof.
  intros * Same R A. unfold T.marked_index. destruct (NativeUnrMarks.chosen _ _ _ _) eqn:Pick; [|now apply index].
  pose proof (chosen_ok _ _ _ _ _ Same Pick). primitive.
Qed.
Lemma table_call : forall marks (at_ : bool) u r args library,
  same_marks marks -> (plain_only = true -> at_ = false) -> rv_ok r -> Forall rv_ok args -> gives rv_ok library ->
  gives rv_ok (T.table_call marks at_ u r args library).
Proof.
  intros * Same Off R All Safe. unfold T.table_call. destruct at_; [|exact Safe].
  destruct (NativeUnrMarks.table_entry _ _ _) as [j|] eqn:Entry; [|exact Safe].
  assert (away_in j) by (eapply marked_table; [exact Same|intros W;discriminate (Off W)|exact Entry]). primitive.
Qed.
Fixpoint obtain_all (args : list rv) : L.prog (list value) :=
  match args with
  | [] => L.done []
  | r :: rs => L.sequel (L.obtain r) (fun v =>
      L.sequel (obtain_all rs) (fun vs => L.done (v :: vs)))
  end.
Lemma obtained : forall args, Forall rv_ok args -> gives (Forall val) (obtain_all args).
Proof.
  intros args All. induction All; cbn [obtain_all]; [primitive|].
  eapply composed; [primitive|]. intros x0 X. eapply composed; [eassumption|]. intros; primitive.
Qed.
Lemma constructed : forall t braces args, admissible t = true -> Forall rv_ok args ->
  gives val (T.constructed kernel_layout kernel_tables t braces args).
Proof.
  intros * Ty All. unfold T.constructed. destruct (NativeCxxSemantics.aggregate _ _ _); [|apply fault].
  destruct args as [|a [|b rest]]; cbn [T.construct]; [now apply blank| |].
  - pose proof (Forall_inv All) as A. destruct braces; [destruct t|]; try solve [apply into; assumption].
    all: eapply composed; [primitive|]; intros x X; apply initialize; [exact Ty|apply collected; here].
  - eapply composed; [exact (obtained _ All)|]. intros vs Values. now apply initialize; [|apply collected].
Qed.
End Operands.

Local Opaque resolved kernel_names kernel_tables.

Definition accepts_kind u :=
  match u with U.ByReference => True | U.ByValue t => admissible t = true end.
Definition parameters_ok (j : positive) :=
  match PositiveMap.find j (param_kinds kernel_tables) with
  | Some ps => forallb (fun p => match snd p with Some t => admissible t | None => true end) ps
  | None => true end.
Lemma modes_valid : forall j es, parameters_ok j = true ->
  forall ms, modes_for (param_kinds kernel_tables) j es = Some ms -> Forall accepts_kind ms.
Proof.
  intros j es. unfold modes_for,parameters_ok. destruct es as [|a [|b rest]]; try discriminate.
  destruct (PositiveMap.find _ _) as [ps|]; [|discriminate].
  destruct (existsb needs_unit _); [|discriminate]. intros Ok ms Eq. injection Eq as <-.
  apply Forall_map, Forall_forall. intros [[ref [t|]] e] At;
    pose proof (proj1 (forallb_forall _ _) Ok _ (in_combine_l _ _ _ _ At)) as Test.
  all: destruct ref,e; first [exact Test|exact I].
Qed.

Definition internal o := match o with Some j => away_in j | None => True end.
Lemma authorized_span : forall m code i, same_marks m -> internal (NativeUnrMarks.spanning m code i).
Proof.
  intros * Same. destruct (NativeUnrMarks.spanning _ _ _) as [j|] eqn:Span; [|exact I].
  destruct (NativeUnrMarks.spanning_found _ _ _ _ Span) as (mk & Mark & _).
  intros W. rewrite (Same W) in Mark. exact (on_marks _ _ Mark W).
Qed.

Section Units.
Variable i : invocation.
Variable closure : lambda -> Prop.
Local Abbreviation body := (scoped_in i closure).
Local Abbreviation val := (local_value i).
Local Abbreviation rv_ok := (local_rv i).
Local Abbreviation loc := (visible i).
Local Abbreviation use := (gives i closure).

Lemma role : forall skip still one es,
  (forall e, In e es -> use rv_ok (one e)) ->
  Forall (fun u => use rv_ok (L.act u)) (T.roles_in skip still one es).
Proof.
  intros * Run. induction es as [|e es IH]; [constructor|].
  cbn [T.roles_in]. specialize (IH (fun a H => Run a (or_intror H))).
  destruct (skip e); [exact IH|]. constructor; [exact (Run e (or_introl eq_refl))|exact IH].
Qed.
Lemma positioned : forall rs, Args.positions (fun _ => rv_ok) 0 rs -> Forall rv_ok rs.
Proof.
  intros rs At. apply Forall_forall. intros r Here.
  destruct (In_nth_error _ _ Here) as (n & Found). exact (Args.at_position _ _ _ _ _ At Found).
Qed.
Lemma operands : forall A (P : A -> Prop) braces us f,
  Forall (fun u => use rv_ok (L.act u)) us ->
  (forall rs, Forall rv_ok rs -> use P (f rs)) -> use P (L.operands braces us f).
Proof.
  intros * Inputs Finish k Ret. apply (Args.operand_positions (fun _ => rv_ok) body);
    [exact I|trivial|trivial| |].
  - intros d u Here. apply indexed_in in Here as [_ At].
    exact (proj1 (Forall_forall _ _) Inputs _ (nth_error_In _ _ At)).
  - intros rs _ Values. exact (Finish rs (positioned _ Values) _ Ret).
Qed.
Lemma on_hand : forall m o r, internal o -> accepts_kind m -> rv_ok r ->
  use rv_ok (T.on_hand kernel_layout o m r).
Proof.
  intros [|t] o r Off M R; [apply produce; exact R|].
  destruct t; try solve [eapply composed; [apply into; assumption|intros v V; apply produce; exact V]].
  cbn [T.on_hand]. destruct (temporary_view r); [apply produce; exact R|].
  destruct o,r; first [apply invoke; [exact Off|]; constructor; [exact R|constructor]|
    eapply composed; [apply into; [reflexivity|exact R]|intros w W; apply produce; exact W]].
Qed.
Lemma units : forall A (P : A -> Prop) marks j code es us f,
  same_marks marks -> parameters_ok j = true -> Forall (fun u => use rv_ok (L.act u)) us ->
  (forall rs, Forall rv_ok rs -> use P (f rs)) ->
  use P (T.parameter_units kernel_layout marks code (modes_for (param_kinds kernel_tables) j es) us f).
Proof.
  intros * Same Good Inputs Finish k Ret. apply (Args.unit_positions (fun _ => rv_ok) body);
    [exact I|trivial|trivial| |].
  - intros d u Here h Next. apply (proj1 (Forall_forall _ _) Inputs _ (nth_error_In _ _ Here)).
    intros r R. unfold Args.passing. destruct (modes_for _ _ _) as [ms|] eqn:Modes; [|exact (Next _ R)].
    destruct (nth_error ms d) as [m|] eqn:At; [|exact (Next _ R)].
    apply on_hand; [destruct code; [now apply authorized_span|exact I]| |exact R|exact Next].
    exact (proj1 (Forall_forall _ _) (modes_valid j es Good ms Modes) _ (nth_error_In _ _ At)).
  - intros rs _ Values. exact (Finish rs (positioned _ Values) _ Ret).
Qed.
Lemma argument_list : forall one es, (forall e, In e es -> use rv_ok (one e)) ->
  use (Forall val) (T.argument_list one es).
Proof.
  intros * Run. induction es as [|e es IH]; cbn [T.argument_list].
  - apply produce; constructor.
  - eapply composed; [apply Run; now left|]. intros r R.
    eapply composed; [apply taken; exact R|]. intros v V.
    eapply composed; [apply IH; intros; apply Run; now right|]. intros vs Values.
    apply produce. now constructor.
Qed.
End Units.

Definition typed sc t :=
  match resolved kernel_names sc t with Some u => admissible u | None => true end.
Definition outputs (r : option result_kind) :=
  match r with Some (ByValue t) => admissible t | _ => true end.
Definition allowed_params sc ps := forallb (fun p => typed sc (par_type p)) ps.
Local Abbreviation under_scope := NativeUnrBufferFactSource.under_scope.
Local Abbreviation texts := NativeUnrTableSystemResume.system_operands.
Definition check_operands :=
  [EUn UDeref (EId "system" []); EArrow (EId "arithmetic" []) "certificate"; EId "limits" []].
Definition linear_site (sc : NativeCxxSemantics.scope) j es :=
  NativeUnrMarks.scope_eqb sc under_scope &&
  match es with
  | [EId a []; EId b []; EId c []; EId d []; EId e []] => Pos.eqb j 465 &&
      String.eqb a "context" && String.eqb b "facts" && String.eqb c "proposition" &&
      String.eqb d "limits" && String.eqb e "locals"
  | [EUn UDeref (EId a []); EArrow (EId b []) c; EId d []] => Pos.eqb j 318 &&
      String.eqb a "system" && String.eqb b "arithmetic" && String.eqb c "certificate" && String.eqb d "limits"
  | _ => false end.

Lemma at_linear_site : forall sc j es, linear_site sc j es = true ->
  sc = under_scope /\ ((j = 465%positive /\ es = texts) \/ (j = 318%positive /\ es = check_operands)).
Proof.
  intros sc j es Test. apply andb_prop in Test as [InCheck Fixed]. split.
  - destruct sc as [ns cls file ts]. unfold NativeUnrMarks.scope_eqb,under_scope in InCheck.
    cbn [sc_enclosing sc_class sc_file sc_templates] in InCheck.
    apply andb_prop in InCheck as [S T]. apply andb_prop in S as [S F].
    apply andb_prop in S as [S C]. apply String.eqb_eq in C,F.
    destruct ts; [|discriminate T]. destruct ns as [|n [|m ns]]; [discriminate S| |].
    2: { cbn [NativeUnrMarks.strings_eqb] in S. rewrite andb_false_r in S. discriminate S. }
    cbn [NativeUnrMarks.strings_eqb] in S. apply andb_prop in S as [E _]. apply String.eqb_eq in E.
    subst. reflexivity.
  - repeat lazymatch type of Fixed with
    | context [match ?r with _ => _ end] => destruct r;try discriminate Fixed
    end.
    all: repeat (let Named := fresh "Named" in apply andb_prop in Fixed as [Fixed Named]; apply String.eqb_eq in Named).
    all: apply Pos.eqb_eq in Fixed;subst;first [left;split;reflexivity|right;split;reflexivity].
Qed.

(* Stop the first search at the system declaration. The following
   branch, including refutes, needs this exact call to have returned. *)
Definition declaration_cut (sc : NativeCxxSemantics.scope) (s : stmt) :=
  match s with
  | SDecl (TyConst TyAuto) name (IEq (ECall (EFunction j) es)) =>
      initial_only && allow_linear && Pos.eqb j 465 && linear_site sc j es
  | _ => false end.

Lemma at_declaration_cut : forall sc s, declaration_cut sc s = true ->
  initial_only = true /\ allow_linear = true /\ sc = under_scope /\
  exists name, s = SDecl (TyConst TyAuto) name (IEq NativeUnrTableSystemResume.translate_facts).
Proof.
  intros sc s Cut. unfold declaration_cut in Cut.
  repeat lazymatch type of Cut with
  | context [match ?r with _ => _ end] => destruct r; try discriminate Cut
  end.
  apply andb_prop in Cut as [Call Site]. apply andb_prop in Call as [Mode Id].
  apply andb_prop in Mode as [First Allowed]. apply Pos.eqb_eq in Id. rewrite Id in Site |- *.
  destruct (at_linear_site _ _ _ Site) as [-> [[_ ->]|[Bad _]]];[|discriminate Bad].
  split; [exact First|]. split;[exact Allowed|]. split;[reflexivity|]. eexists;reflexivity.
Qed.

Definition builder_cut (s : stmt) :=
  match s with
  | SDecl (TyName _ _) _ (IEq (ECall (EFunction j) [EId _ []; EId _ []; EId _ []])) =>
      guard_mode && Pos.eqb j 434
  | _ => false end.
Lemma at_builder_cut : forall s, builder_cut s = true ->
  guard_mode = true /\ exists t us name a b c,
    s = SDecl (TyName t us) name (IEq (ECall (EFunction 434) [EId a []; EId b []; EId c []])).
Proof.
  intros s Cut. unfold builder_cut in Cut.
  repeat lazymatch type of Cut with
  | context [match ?r with _ => _ end] => destruct r;try discriminate Cut
  end.
  apply andb_prop in Cut as [On Id]. apply Pos.eqb_eq in Id. subst.
  split;[exact On|]. do 6 eexists. reflexivity.
Qed.

Definition allowed_mark m := coefficients || negb m.
Lemma plain_mark : forall m, allowed_mark m = true -> plain_only = true -> m = false.
Proof. unfold allowed_mark,plain_only. destruct coefficients,m;cbn;congruence. Qed.

Definition call_types sc fn es :=
  match fn with
  | EFunction j => admissible_call j && parameters_ok j || (allow_linear && linear_site sc j es && negb (initial_only && Pos.eqb j 318))
  | EMethod _ _ _ j => admissible_call j && parameters_ok j
  | EMember a _ => allowed_mark (NativeUnrMarks.table_here NativeUnrRun.kernel_marks sc a)
  | EId x ts => typed sc (TyName x ts) && forallb (typed sc) ts
  | _ => true end.

(* A std::nullopt arm takes its type from the other arm. The source
   uses an ordinary call with a statically resolved optional result. *)
Definition optional_arm e other :=
  if is_nullopt e then
    match other with
    | ECall (EFunction j) _ | ECall (EMethod _ _ _ j) _ =>
        match call_type kernel_tables j with Some (ROpt t) => admissible t | _ => true end
    | _ => false end
  else true.

Fixpoint expression sc (e : expr) {struct e} : bool :=
  match e with
  | EArrow a _ => allowed_mark (NativeUnrMarks.iterator_here NativeUnrRun.kernel_marks sc a) && expression sc a
  | EMember a _ | EUn _ a | ECast _ a | EExpand a | EMethod a _ _ _ => expression sc a
  | EIndex a b => allowed_mark (NativeUnrMarks.table_here NativeUnrRun.kernel_marks sc a) && expression sc a && expression sc b
  | EBin _ a b | EAssign a b | EOpAssign _ a b => expression sc a && expression sc b
  | ECond c a b => (optional_arm a b && optional_arm b a) &&
      expression sc c && expression sc a && expression sc b
  | ECall fn es => call_types sc fn es && expression sc fn && forallb (fun e => expression sc e) es
  | EBraced t es => typed sc t && forallb (fun e => expression sc e) es
  | EList es => forallb (fun e => expression sc e) es
  | ELambda _ ps r s => outputs (T.lambda_result kernel_names sc r) &&
      allowed_params sc ps && statement sc s
  | _ => true end
with statement sc (s : stmt) {struct s} : bool :=
  match s with
  | SSeq a b => declaration_cut sc a || (builder_cut a || (statement sc a && statement sc b))
  | SBlock a => statement sc a
  | SDecl t x rhs => match rhs with IEq (ELambda _ _ _ _) => negb (linear_name x) | _ => true end &&
      typed sc t && initializer sc rhs
  | SUsing _ t => typed sc t
  | SExpr e | SBind _ _ e => expression sc e
  | SReturn (Some e) => match e with EId x _ => allowed_mark (NativeUnrMarks.given_here NativeUnrRun.kernel_marks sc x) | _ => true end && expression sc e
  | SReturnList es => forallb (fun e => expression sc e) es
  | SIf _ first c a b => statement sc first && condition_ok sc c && statement sc a && statement sc b
  | SWhile c a => condition_ok sc c && statement sc a
  | SFor first c e a => statement sc first && expression sc c && expression sc e && statement sc a
  | SForRange t _ e a => allowed_mark (NativeUnrMarks.table_here NativeUnrRun.kernel_marks sc e) && typed sc t && expression sc e && statement sc a
  | SSwitch e gs => expression sc e && forallb (fun p => statement sc (snd p)) gs
  | STry a hs => statement sc a && forallb (fun p => statement sc (snd p)) hs
  | _ => true end
with initializer sc (rhs : init) {struct rhs} : bool :=
  match rhs with
  | INone => true
  | IEq e => expression sc e
  | IParen es | IBrace es => forallb (fun e => expression sc e) es end
with condition_ok sc c {struct c} : bool :=
  match c with
  | CExpr e => expression sc e
  | CDecl t _ e => typed sc t && expression sc e end.

Definition init_ok sc field :=
  typed sc (fld_type field) && initializer sc (fld_init field).
Definition constructor_values fs :=
  map (fun x =>
    (match intern kernel_names (fld_name x) with Some y => y | None => 1%positive end, VMoved)) fs.
Definition class_ok sc cls :=
  match intern kernel_names cls with
  | Some c => object_fields c (map fst (constructor_values (fields_of_class kernel_names cls)))
  | _ => true end &&
  forallb (init_ok sc) (fields_of_class kernel_names cls).
Definition function_ok_in f :=
  let sc := scope_of f in
  outputs (kind_of kernel_names sc (fn_return f)) &&
  allowed_params sc (fn_params f) &&
  forallb (fun q => match q with Some e => expression sc e | _ => true end) (fn_defaults f) &&
  forallb (fun q => initializer sc (snd q)) (fn_inits f) &&
  match fn_body f with Some s => statement sc s | _ => true end &&
  (if String.eqb (fn_name f) (fn_class f ++ "::constructor")%string then class_ok sc (fn_class f) else true).
Definition client_ok d :=
  negb (reachable_call (fst d)) || function_ok_in (snd d).

Lemma client_checked : forallb client_ok kernel_functions = true.
Proof. vm_compute;destruct coverage,coefficients,initial_only,allow_linear;reflexivity. Qed.
Lemma caller_types_in : forall j f, reachable_call j = true ->
  kernel_function j = Some f -> function_ok_in f = true.
Proof.
  intros * Client Found. pose proof (proj1 (NativeUnrBufferWholeUses.function_uses _ _ Found)) as Member.
  pose proof (proj1 (forallb_forall _ _) client_checked _ Member) as Check.
  unfold client_ok in Check. cbn [snd fst] in Check. now rewrite Client in Check.
Qed.

Lemma client_types : forall j f, NativeUnrBufferReview.client_number j = true ->
  kernel_function j = Some f -> function_ok_in f = true.
Proof.
  intros * Ordinary. apply caller_types_in.
  unfold reachable_call,certificate_function,ordinary,checker_number,NativeUnrCheckDispatch.public,NativeUnrCheckDispatch.helper.
  rewrite Ordinary. unfold all_values. destruct coefficients,allow_linear,coverage;try reflexivity;
    unfold NativeUnrBufferReview.client_number in Ordinary;
    unfold NativeUnrTableSurvey.untabled;
    destruct (NativeUnrMarks.mark_at _ _), (NativeUnrMarks.table_at _ _); first [reflexivity|discriminate].
Qed.

Definition static m := forallb (fun p => inert (snd p)) (PositiveMap.elements m).
Lemma static_checked : static kernel_constants = true /\ static (nm_enumerators kernel_names) = true.
Proof. vm_compute. now split. Qed.

(* An apply takes the captured addresses, including the closure installed
   as self. A value alias supplies an admissible type to local_type. *)
Inductive captured_lambda_at_in (i : invocation) : lambda -> Prop :=
| Formed : forall self sc k ps s env, outputs (Some k) = true -> allowed_params sc ps = true ->
    statement sc s = true ->
    (forall x b, assoc x env = Some b -> match b with
      | LObj _ p | LRef _ p | LTypeOf p => visible i p
      | LType t => admissible t = true
      | LFun _ => linear_name x = false end) ->
    (forall x f, assoc x env = Some (LFun f) -> captured_lambda_at_in i f) ->
    captured_lambda_at_in i (Lambda self sc k ps s env).
Definition local_link i x b :=
  match b with
  | LObj _ p | LRef _ p | LTypeOf p => visible i p
  | LType t => admissible t = true
  | LFun f => linear_name x = false /\ captured_lambda_at_in i f end.
Definition locals i (env : links) := forall x b, assoc x env = Some b -> local_link i x b.

Section Bindings.
Variable i : invocation.
Local Abbreviation body := (scoped_in i (captured_lambda_at_in i)).
Local Abbreviation val := (local_value i).
Local Abbreviation rv_ok := (local_rv i).
Local Abbreviation loc := (visible i).
Local Abbreviation use := (gives i (captured_lambda_at_in i)).
Local Abbreviation safe := (locals i).

Lemma vacant : safe [].
Proof. intros x b At. discriminate. Qed.
Lemma joined : forall x b env, local_link i x b -> safe env -> safe ((x,b)::env).
Proof.
  intros * Good Rest y l At. cbn [assoc] in At.
  match type of At with (if String.eqb ?a ?b then _ else _) = _ => destruct (String.eqb_spec a b) as [->|] end.
  - now injection At as <-.
  - exact (Rest _ _ At).
Qed.
Lemma captured : forall self sc k ps s env, outputs (Some k) = true -> allowed_params sc ps = true ->
  statement sc s = true -> safe env -> captured_lambda_at_in i (Lambda self sc k ps s env).
Proof.
  intros * Out Args Code Safe. constructor; try assumption.
  - intros x b At. specialize (Safe x b At). destruct b; [exact Safe|exact Safe|exact (proj1 Safe)|exact Safe|exact Safe].
  - intros x f At. exact (proj2 (Safe _ _ At)).
Qed.
Lemma invoked_lambda : forall f args, captured_lambda_at_in i f -> Forall rv_ok args -> use rv_ok (T.apply f args).
Proof. intros * C A k Ret. exact (conj C (conj A Ret)). Qed.
Lemma scoped_constant : forall m sc x v, static m = true ->
  scoped_lookup (look m) sc x = Some v -> val v.
Proof.
  intros * Ok. unfold scoped_lookup. apply (NativeCxxProgramTokens.first_some_forall _ _ _ val).
  intros key u Get. apply inert_local. exact (proj1 (forallb_forall _ _) Ok _
    (NativeUnrBufferPremiseText.table_case _ _ _ _ Get)).
Qed.
Lemma this : forall env p, safe env -> T.this_place env = Some p -> loc p.
Proof.
  intros * Env. unfold T.this_place.
  destruct (assoc _ _) as [[| | | |]|] eqn:At; try discriminate. intros Eq. injection Eq as <-. exact (Env _ _ At).
Qed.
Lemma variable : forall sc env x, safe env ->
  use rv_ok (T.variable_named kernel_names kernel_global kernel_tables sc env x).
Proof.
  intros * Env. unfold T.variable_named. destruct (assoc _ _) as [[| | | |]|] eqn:At; try apply fault.
  - apply produce. exact (Env _ _ At).
  - apply produce. exact (Env _ _ At).
  - destruct (existsb _ _).
    + destruct (T.this_place _) as [p|] eqn:Here; [|apply fault].
      destruct (intern _ _); [apply selection; exact (this _ _ Env Here)|apply fault].
    + destruct (enumerator _ _ _) as [v|] eqn:E.
      * apply produce. exact (scoped_constant _ _ _ _ (proj2 static_checked) E).
      * destruct (scoped_lookup _ _ _) as [v|] eqn:G; [|apply fault].
        apply produce. exact (scoped_constant _ _ _ _ (proj1 static_checked) G).
Qed.

Lemma local_type_ok : forall sc env t u, safe env -> typed sc t = true ->
  local_type kernel_names sc (T.declared env) t = Some u -> admissible u = true.
Proof.
  unfold typed. generalize kernel_names as N. intros N sc env t u Env Ty. unfold local_type.
  assert (TyOf : forall v, resolved N sc t = Some v -> admissible v = true).
  { intros * Eq. now rewrite Eq in Ty. }
  destruct t; try apply TyOf. destruct l; [|apply TyOf].
  rewrite NativeUnrBufferUpdateDeclaration.declared_at.
  destruct (assoc _ _) as [[| | | |]|] eqn:At; try apply TyOf.
  - intros Eq. injection Eq as <-. exact (Env _ _ At).
  - intros Eq. injection Eq as <-. reflexivity.
Qed.
Lemma type_arguments : forall A (P : A -> Prop) sc env ts f,
  safe env -> forallb (typed sc) ts = true ->
  (forall us, type_list us -> use P (f us)) ->
  use P (T.type_arguments kernel_names sc env ts f).
Proof.
  unfold typed. generalize kernel_names as N. intros N A P sc env ts. induction ts as [|t ts IH]; intros f Env Types F; [apply F; constructor|].
  apply andb_prop in Types as [Head Rest]. cbn [T.type_arguments].
  assert (Direct : use P (T.type_arguments N sc env ts
    (fun us => f (resolved N sc t :: us)))).
  { apply IH; [exact Env|exact Rest|]. intros us Tys. apply F. constructor; [|exact Tys].
    destruct (resolved _ _ _); [exact Head|exact I]. }
  destruct t; try exact Direct. destruct l; [|exact Direct].
  destruct (assoc _ _) as [[| | | |]|] eqn:At; try exact Direct.
  - apply IH; [exact Env|exact Rest|]. intros us Tys. apply F. constructor; [exact (Env _ _ At)|exact Tys].
  - eapply composed; [apply peeked; exact (Env _ _ At)|]. intros v V.
    apply IH; [exact Env|exact Rest|]. intros us Tys. apply F. constructor; [|exact Tys].
    pose proof (node _ _ V) as Named. destruct v;try exact I;try exact Named.
    cbn [local_node] in Named. unfold object_fields in Named. now apply andb_prop in Named as [Named _].
Qed.
Lemma present : forall A (P : A -> Prop) t r f,
  admissible t = true -> rv_ok r -> (forall p, loc p -> use P (f p)) ->
  use P (T.bind_present kernel_layout t r f).
Proof.
  intros * Ty R F. destruct r; [now apply reference| |].
  all: destruct t; first [apply F; exact R|eapply composed; [apply anchor; exact R|intros; apply F; exact R]].
Qed.
Lemma spanned : forall A (P : A -> Prop) r f,
  rv_ok r -> (forall x, rv_ok x -> use P (f x)) -> use P (L.spanned r f).
Proof.
  intros A P [v|p|p] f R F; try exact (F _ R). destruct v; try exact (F _ R).
  apply cell; [exact R|]. intros p Here. apply F. exact Here.
Qed.
Lemma declare : forall A (P : A -> Prop) marks sc env t x r f,
  safe env -> typed sc t = true -> rv_ok r ->
  (forall ls, safe ls -> use P (f ls)) -> use P (T.declare kernel_names kernel_layout marks sc t x r env f).
Proof.
  unfold typed. generalize kernel_names as N. intros * Env Ty R F. unfold T.declare. destruct (resolved _ _ _) as [u|]; [|apply fault].
  destruct (is_reference t).
  - destruct (NativeUnrMarks.named_class _ _); [apply present|apply reference];
      [exact Ty|exact R| |exact Ty|exact R|]; intros p Here; apply F,joined;
      [exact Here|exact Env|exact Here|exact Env].
  - assert (Bind : forall a, rv_ok a -> use P (L.sequel (L.into kernel_layout u a)
      (fun v => L.with_cell v (fun p => f ((x,LObj u p)::env))))).
    { intros a Good. eapply composed; [apply into; assumption|]. intros v V.
      apply cell; [exact V|]. intros p Here. apply F,joined; [exact Here|exact Env]. }
    destruct u; first [exact (Bind _ R)|apply spanned; assumption].
Qed.
Lemma declare_handed : forall A (P : A -> Prop) marks sc env c t x r f,
  internal c -> safe env -> typed sc t = true -> rv_ok r ->
  (forall ls, safe ls -> use P (f ls)) -> use P (T.declare_handed kernel_names kernel_layout marks sc c t x r env f).
Proof.
  intros * Off Env Ty R F. pose proof (declare _ P marks sc env t x r f Env Ty R F) as Plain.
  unfold T.declare_handed. destruct c,r; try exact Plain.
  destruct (resolved _ _ _) as [[]|]; try exact Plain.
  destruct (is_reference _); [exact Plain|]. eapply composed; [apply invoke; [exact Off|]; constructor; [exact R|constructor]|].
  intros [v| |] V; try apply fault. apply cell; [exact V|]. intros q Q. apply F,joined; [exact Q|exact Env].
Qed.

Lemma params : forall A (P : A -> Prop) marks sc env ps args f,
  safe env -> allowed_params sc ps = true -> Forall rv_ok args ->
  (forall ls, safe ls -> use P (f ls)) -> use P (T.bind_params kernel_names kernel_layout marks sc ps args env f).
Proof.
  intros A P marks sc env ps. revert env. induction ps as [|p ps IH]; intros env [|a args] f E Types All F;
    [exact (F _ E)|apply fault|apply fault|].
  apply andb_prop in Types as [Head Tail]. apply Forall_cons_iff in All as [R Rest].
  cbn [T.bind_params]. apply declare; [exact E|exact Head|exact R|]. intros. apply IH; assumption.
Qed.
Lemma entry : forall A (P : A -> Prop) marks sc env code index ps args f,
  same_marks marks -> safe env -> allowed_params sc ps = true -> Forall rv_ok args ->
  (forall ls, safe ls -> use P (f ls)) ->
  use P (T.bind_entry kernel_names kernel_layout marks sc code index ps args env f).
Proof.
  intros A P marks sc env code j ps. revert env j. induction ps as [|p ps IH]; intros env j [|a args] f Same E Types All F;
    [exact (F _ E)|apply fault|apply fault|].
  apply andb_prop in Types as [Head Tail]. apply Forall_cons_iff in All as [R Rest].
  cbn [T.bind_entry]. apply declare_handed; [now apply authorized_span|exact E|exact Head|exact R|]. intros. apply IH; assumption.
Qed.
Lemma names : forall A (P : A -> Prop) xs ps env f,
  safe env -> Forall loc ps -> (forall ls, safe ls -> use P (f ls)) ->
  use P (T.bind_names xs ps env f).
Proof.
  intros A P xs. induction xs as [|x xs IH]; intros [|p ps] env f E All F;
    [exact (F _ E)|apply fault|apply fault|].
  apply Forall_cons_iff in All as [H Rest]. apply IH; [now apply joined|exact Rest|exact F].
Qed.
Lemma members : forall p, loc p -> use (Forall loc) (L.members_of p).
Proof.
  intros * Vis. unfold L.members_of. eapply composed; [apply loaded; exact Vis|].
  intros v V. destruct v; try apply fault. apply produce, Forall_map, Forall_forall. intros. now apply field.
Qed.
Lemma declare_names : forall A (P : A -> Prop) sc t xs r env f,
  safe env -> rv_ok r -> (forall ls, safe ls -> use P (f ls)) ->
  use P (T.declare_names kernel_layout sc t xs r env f).
Proof.
  intros * E R F. unfold T.declare_names. destruct (is_reference _).
  1: apply reference; [reflexivity|exact R|].
  2: eapply composed; [apply taken; exact R|intros v V; apply cell; [exact V|]].
  all: intros p Vis; eapply composed; [apply members; exact Vis|intros ps All; apply names; assumption].
Qed.
Lemma quiet : forall A (P : A -> Prop) m, use P m -> use P (L.quiet m).
Proof. intros * Run k After. split; [exact I|]. apply Run. exact After. Qed.
Lemma destroying : forall A (P : A -> Prop) last m,
  use any last -> use P m -> use P (L.destroying last m).
Proof.
  intros * Last Run k After. split; [apply Last; intros; exact I|].
  apply Run. intros a Good. exact (quiet _ any last Last (fun _ => k a) (fun _ _ => After a Good)).
Qed.
Lemma destructor_ok : forall m c t, same_marks m ->
  internal match destructor kernel_tables t with Some j => Some j | None => T.destructor_of m c end.
Proof.
  intros * Same. destruct (destructor kernel_tables t) eqn:Get.
  - destruct t;try discriminate. exact (reviewed _ (fun row H => in_or_app _ _ _ (or_intror
      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror H)))))))) _ _ Get).
  - destruct c; [|exact I]. unfold T.destructor_of.
    destruct (NativeUnrMarks.chosen _ _ _ _) eqn:Pick;[exact (chosen_ok _ _ _ _ _ Same Pick)|exact I].
Qed.
Lemma object : forall A (P : A -> Prop) marks c t v f, same_marks marks -> val v ->
  (forall p, loc p -> use P (f p)) -> use P (T.with_object kernel_tables marks c t v f).
Proof.
  intros * Same V F. unfold T.with_object. apply cell; [exact V|]. intros p Vis.
  pose proof (destructor_ok marks c t Same) as Off.
  destruct (T.constructor_of _ _) eqn:Ctor.
  1: eapply composed; [apply invoke; [destruct c; [exact (chosen_ok _ _ _ _ _ Same Ctor)|discriminate]|];
       constructor; [exact Vis|constructor]|intros r R].
  all: match goal with |- use _ (match ?q with _ => _ end) => destruct q end;
    [|exact (F p Vis)]; apply destroying; [|exact (F p Vis)];
    eapply composed; [apply invoke; [exact Off|]; constructor; [exact Vis|constructor]|intros; apply produce; exact I].
Qed.
End Bindings.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (T.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation initial := (T.init_value kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (T.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Lemma cast_names : operators (casts kernel_tables).
Proof. apply reviewed. intros. do 3 (apply in_or_app;right). apply in_or_app; now left. Qed.
Lemma star_names : operators (stars kernel_tables).
Proof. apply reviewed. intros. apply in_or_app;right. apply in_or_app; now left. Qed.
Lemma arrow_names : operators (arrows kernel_tables).
Proof. apply reviewed. intros. do 2 (apply in_or_app;right). apply in_or_app;now left. Qed.
Lemma untabled_variant : forall j code,
  admissible_call j = true -> away_in (NativeUnrMarks.variant (NativeUnrMarks.mk_limit marks) j code).
Proof.
  intros * Plain _. apply andb_prop in Plain as [Check Ok].
  apply andb_prop in Check as [Free Lt].
  apply Pos.ltb_lt in Lt. unfold NativeUnrBufferReview.entry_number.
  rewrite (NativeUnrMarks.entry_variant _ _ _ Lt). destruct coefficients;[intros;exact Ok|]. split.
  - destruct code as [|c].
    + exact (NativeUnrTableSurvey.untabled_true _ Free).
    + exact (NativeUnrMarks.variant_untabled kernel_names kernel_functions j c).
  - intros _. exact Ok.
Qed.

Section SourceArguments.
Local Transparent kernel_names kernel_tables kernel_layout.
Local Abbreviation evaluate_arg := (T.eval kernel_names kernel_global kernel_layout kernel_tables marks under_scope).
Local Abbreviation still env := (T.rests kernel_names kernel_global kernel_layout kernel_tables under_scope env).
Local Abbreviation arguments env := (T.roles_in (T.drops_self env) (still env) (evaluate_arg env)).
Local Abbreviation modes j es := (modes_for (param_kinds kernel_tables) j es).
Definition argument_number env j es :=
  NativeUnrMarks.variant (NativeUnrMarks.mk_limit marks) j (T.handed marks under_scope env j es).

Lemma undropped : forall env x, named_slots env -> linear_name x = true -> T.drops_self env (EId x []) = false.
Proof.
  intros * Names At. cbn [T.drops_self]. destruct (assoc x env) as [[| |f| |]|] eqn:H; try reflexivity.
  rewrite (Names _ _ H) in At. discriminate.
Qed.

Lemma unbound_name : forall env x k,
  In x ["context";"facts";"proposition";"limits";"locals";"system"] -> assoc x env = None ->
  evaluate_arg env (EId x []) k = Stuck Control.
Proof.
  intros * Names Free. cbn [T.eval]. unfold T.variable_named. rewrite Free.
  destruct Names as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity.
Qed.

Section Names.
Variables (i : invocation) (env : links).
Local Abbreviation body := (scoped_in i (captured_lambda_at_in i)).
Local Abbreviation rv_ok := (local_rv i).
Local Abbreviation use := (gives i (captured_lambda_at_in i)).
Lemma named_value : forall x, locals i env -> In x ["context";"facts";"proposition";"limits";"locals";"system"] ->
  use (fun r => exists p, r = RLoc p /\ binding env x p /\ visible i p) (evaluate_arg env (EId x [])).
Proof.
  intros * Safe Key k K.
  destruct (assoc x env) as [[t p|t p| | |]|] eqn:Here.
  6: { rewrite (unbound_name _ _ _ Key Here). exact I. }
  all: cbn [T.eval]; unfold T.variable_named;rewrite Here; destruct (String.eqb x "std::is_same_v"); try exact I.
  all: apply (K (RLoc p));exists p; split;[reflexivity|];split;[exists t;now auto|exact (Safe _ _ Here)].
Qed.
End Names.

Definition system_slot env i d r := local_rv i r /\
  match d with
  | 0 => exists p, r = RLoc p /\ binding env "context" p
  | 1 => (exists p, binding env "facts" p) /\
      (T.handed marks under_scope env 465 texts = 18%N -> checked i = true -> span_value r)
  | 2 => exists p, r = RLoc p /\ binding env "proposition" p
  | 3 => exists p, r = RLoc p /\ binding env "limits" p
  | 4 => (exists p, binding env "locals" p) /\
      (T.handed marks under_scope env 465 texts = 18%N -> checked i = true -> span_value r)
  | _ => False
  end.

Lemma full_views : forall env, named_slots env ->
  (exists a, binding env "facts" a) -> (exists b, binding env "locals" b) ->
  T.handed marks under_scope env 465 texts = 18%N.
Proof.
  intros * Names [a [t Bind]] [b [u Other]].
  unfold T.handed,NativeUnrTableSystemResume.system_operands.
  cbn [filter]. rewrite !undropped by (try exact Names;reflexivity).
  cbn [negb T.object_class].
  destruct Bind as [->| ->], Other as [->| ->]; reflexivity.
Qed.

Lemma system_values_for : forall i env f (P : rv -> Prop),
  locals i env -> named_slots env ->
  (forall j rs, system_arguments (checked i) j rs -> Forall (local_rv i) rs ->
    gives i (captured_lambda_at_in i) P (f j rs)) ->
  gives i (captured_lambda_at_in i) P
    (T.parameter_units kernel_layout marks (T.conversion_code marks under_scope env 465 texts)
      (modes 465 (filter (fun a => negb (T.drops_self env a)) texts))
      (arguments env texts) (f (argument_number env 465 texts))).
Proof.
  intros * Safe Names Run k Next.
  apply (Args.unit_positions (system_slot env i) (scoped_in i (captured_lambda_at_in i)));
    [exact I|trivial|trivial| |].
  - intros d operand At h Done.
    unfold NativeUnrTableSystemResume.system_operands in At |- *.
    cbn [T.roles_in] in At. rewrite !undropped in At by (try exact Names;reflexivity).
    cbn [filter]. rewrite !undropped by (try exact Names;reflexivity).
    cbn [negb].
    destruct d as [|[|[|[|[|d]]]]]; cbn [nth_error] in At; try (destruct d;discriminate); try discriminate;
      injection At as <-;
      lazymatch goal with |- scoped_in _ _
        (L.act (T.operand_of (EId ?x _) _ _) _) =>
         apply (named_value i env x Safe ltac:(repeat first [now left | right]))
      end;
      intros r [p [-> [B V]]].
    1,3,4: apply Done; split;[exact V|exists p; now split].
    all: lazymatch type of Done with forall v, system_slot _ _ ?n v -> _ =>
      change (scoped_in i (captured_lambda_at_in i) (T.on_hand kernel_layout
      (NativeUnrMarks.spanning marks (T.handed marks under_scope env 465 texts) n)
      (U.ByValue RSpan) (RLoc p) h)) end.
    all: destruct (N.eq_dec (T.handed marks under_scope env 465 texts) 18%N) as [Has|Not].
    2,4: apply on_hand;[apply authorized_span;intros _;reflexivity|reflexivity|exact V|
      intros r R;apply Done;split;[exact R|split;[now exists p|contradiction]]].
    all: rewrite Has;change (scoped_in i (captured_lambda_at_in i) (Invoke 92 [RLoc p] h));
      split;[constructor;[exact V|constructor]|].
    all: split;[left;apply regular_entry;eapply on_marks;exact (proj1 (NativeUnrBufferSimple.simple_marked _ _ _ NativeUnrBufferSimple.Span))|].
    all: intros r R Reply;apply Done;split;[exact R|split;[now exists p|]].
    all: intros _ Here;apply (proj1 Reply);unfold converting;now rewrite Here.
  - intros rs Length Pos.
    unfold NativeUnrTableSystemResume.system_operands in Length.
    cbn [T.roles_in] in Length. rewrite !undropped in Length by (try exact Names;reflexivity).
    destruct rs as [|a [|b [|c [|d [|e [|u us]]]]]];try discriminate.
    destruct Pos as [[A [pc [-> _]]] [[B [Rows Span1]] [[C [goal [-> _]]] [[D [pl [-> _]]] [[E [Locals Span2]] _]]]]].
    pose proof (full_views _ Names Rows Locals) as Code.
    apply Run;[|repeat (constructor; [assumption|]); constructor|exact Next].
    split;[unfold argument_number;now rewrite Code|].
    exists pc,b,goal,pl,e. split;[reflexivity|]. intros Yes. exact (conj (Span1 Code Yes) (Span2 Code Yes)).
Qed.
Lemma system_values : forall i env f,
  locals i env -> named_slots env ->
  (forall j rs, system_arguments (checked i) j rs -> Forall (local_rv i) rs ->
    gives i (captured_lambda_at_in i) (local_rv i) (f j rs)) ->
  gives i (captured_lambda_at_in i) (local_rv i)
    (T.parameter_units kernel_layout marks (T.conversion_code marks under_scope env 465 texts)
      (modes 465 (filter (fun a => negb (T.drops_self env a)) texts))
      (arguments env texts) (f (argument_number env 465 texts))).
Proof. intros * Safe Names Run. exact (system_values_for i env f _ Safe Names Run). Qed.
Lemma certificate_field : forall i env,
  locals i env -> gives i (captured_lambda_at_in i)
    (fun a => exists p, a = RLoc (NativeCxxValue.member p F_certificate) /\ visible i p)
    (evaluate_arg env (EArrow (EId "arithmetic" []) "certificate")).
Proof.
  intros * Env.
  change (gives i (captured_lambda_at_in i)
    (fun a => exists p, a = RLoc (NativeCxxValue.member p F_certificate) /\ visible i p)
    (L.sequel (T.variable_named kernel_names kernel_global kernel_tables under_scope env "arithmetic")
      (fun r => L.sequel (T.arrow (arrows kernel_tables) r)
        (T.field_access false F_certificate)))).
  eapply composed;[apply variable;exact Env|]. intros r R.
  eapply composed;[apply arrow_place;[apply arrow_names|exact R]|].
  intros _r [p [-> V]]. apply produce. now exists p.
Qed.

Lemma checked_system : forall i env,
  locals i env ->
  gives i (captured_lambda_at_in i)
    (fun r => local_rv i r /\ (checked i = true -> exists p, r = RLoc p))
    (evaluate_arg env (EUn UDeref (EId "system" []))).
Proof.
  intros * Safe.
  change (gives i (captured_lambda_at_in i)
    (fun r => local_rv i r /\ (checked i = true -> exists p, r = RLoc p))
    (L.sequel (T.variable_named kernel_names kernel_global kernel_tables under_scope env "system")
      (T.dereference (stars kernel_tables)))).
  eapply composed;[apply (named_value i env "system" Safe ltac:(do 5 right;now left))|].
  intros r [p [-> [_ V]]].
  assert (Direct : gives i (captured_lambda_at_in i)
    (fun r => local_rv i r /\ (checked i = true -> exists p, r = RLoc p))
    (L.sequel (L.pointee (RLoc p)) (fun q => L.done (RLoc q)))).
  { eapply composed;[apply pointee;exact V|].
    intros q P. apply produce. split;[exact P|intros;now exists q]. }
  unfold T.dereference. eapply composed;[apply observe;exact V|].
  intros v Value. destruct v; try exact Direct.
  change (stars kernel_tables) with [(7%positive,15%positive)].
  cbn [for_class]. destruct (Pos.eqb _ _);[|apply fault].
  intros k Next. split;[constructor;[exact V|constructor]|].
  split;[left;apply regular_entry;exact (star_names 7%positive 15%positive eq_refl)|].
  intros r R Kind. apply Next. split;[exact R|].
  intro On. apply (proj1 Kind). unfold converting. now rewrite On.
Qed.

Lemma checker_values : forall i env f,
  locals i env -> named_slots env ->
  (forall j rs, checker_arguments (checked i) j rs -> Forall (local_rv i) rs ->
    gives i (captured_lambda_at_in i) (local_rv i) (f j rs)) ->
  gives i (captured_lambda_at_in i) (local_rv i)
    (T.parameter_units kernel_layout marks (T.conversion_code marks under_scope env 318 check_operands)
      (modes 318 (filter (fun a => negb (T.drops_self env a)) check_operands))
      (arguments env check_operands) (f (argument_number env 318 check_operands))).
Proof.
  intros * Safe Names Run k Next.
  apply (Args.unit_positions (fun n r => local_rv i r /\
      (n = 0 -> checked i = true -> exists p, r = RLoc p) /\
      (n = 1 -> exists p, r = RLoc (NativeCxxValue.member p F_certificate)) /\
      (n = 2 -> exists p, r = RLoc p))
    (scoped_in i (captured_lambda_at_in i)));[exact I|trivial|trivial| |].
  - intros d operand At h Done.
    unfold check_operands in At |- *.
    cbn [T.roles_in] in At. rewrite !undropped in At by (try exact Names;reflexivity).
    cbn [filter]. rewrite !undropped by (try exact Names;reflexivity).
    cbn [negb].
    destruct d as [|[|[|d]]]; cbn [nth_error] in At;try (destruct d;discriminate); try discriminate;
      injection At as <-.
    + apply (checked_system i env Safe). intros r [R Ref]. apply Done. split;[exact R|].
      split;[intros;now apply Ref|split;discriminate].
    + apply (certificate_field i env Safe). intros r [p [-> V]]. apply Done.
      split;[apply field;exact V|split;[discriminate|split;[intros;now exists p|discriminate]]].
    + apply (named_value i env "limits" Safe ltac:(right;right;right;now left)).
      intros r [p [-> [B V]]]. apply Done. split;[exact V|split;[discriminate|split;[discriminate|intros;now exists p]]].
  - intros rs Length Pos.
    unfold check_operands in Length.
    cbn [T.roles_in] in Length. rewrite !undropped in Length by (try exact Names;reflexivity).
    destruct rs as [|a [|b [|c [|d rest]]]];try discriminate.
    destruct Pos as [[A [Ref _]] [[B [_ [Cert _]]] [[C [_ [_ Last]]] _]]].
    destruct (Cert eq_refl) as [p ->]. destruct (Last eq_refl) as [pl ->].
    apply Run;[split;[reflexivity|do 3 eexists;split;[reflexivity|exact (Ref eq_refl)]]|
      repeat (constructor; [assumption|]); constructor|exact Next].
Qed.
End SourceArguments.

Section Expressions.
Variable i : invocation.
Local Abbreviation body := (scoped_in i (captured_lambda_at_in i)).
Local Abbreviation val := (local_value i).
Local Abbreviation rv_ok := (local_rv i).
Local Abbreviation loc := (visible i).
Local Abbreviation use := (gives i (captured_lambda_at_in i)).
Local Abbreviation safe := (locals i).

Local Ltac scalar := apply O.every_leaf; [reflexivity|exact I].
Lemma arm_value : forall e t u v, is_nullopt e = false -> arm_rule_of e t u = ArmValue v -> val v.
Proof.
  intros * Plain. unfold arm_rule_of. rewrite Plain.
  repeat lazymatch goal with
    | |- ArmValue _ = _ -> _ => intros Eq; injection Eq as <-; scalar
    | |- (match ?s with _ => _ end) = _ -> _ => destruct s
    | _ => discriminate
    end.
Qed.
Lemma choose_arm : forall e t u how m, is_nullopt e = false -> use rv_ok m ->
  use rv_ok (T.take_arm (arm_rule_of e t u) how m).
Proof.
  intros * Plain Run. destruct (arm_rule_of _ _ _) eqn:Rule; cbn [T.take_arm].
  - destruct how; [exact Run| |]; eapply composed; [exact Run| |exact Run|].
    + intros r R. eapply composed; [apply taken; exact R|intros v V; apply produce; exact V].
    + intros [] R; first [apply produce; exact R|apply fault].
  - eapply composed; [exact Run|]. intros r R. eapply composed; [apply observe; exact R|].
    intros [] V; try apply fault. destruct (ikind_eqb _ _); [apply produce; scalar|apply fault].
  - apply produce. exact (arm_value _ _ _ _ Plain Rule).
  - eapply composed; [exact Run|]. intros r R.
    assert (Settle : use rv_ok
      (match how,r with
       | CopyNone,_ | CopyUnknown,RVal _ => L.done r
       | CopyValue,_ => L.sequel (L.obtain r) (fun v => L.done (RVal v))
       | CopyUnknown,_ => L.fault Construct end)).
    { destruct how; [apply produce; exact R| |destruct r; first [apply produce; exact R|apply fault]].
      eapply composed; [apply taken; exact R|intros v V; apply produce; exact V]. }
    eapply (composed _ _ _ _ val); [destruct r; first [apply produce; exact R|apply peeked; exact R]|].
    intros [] _; first [apply fault|exact Settle].
  - apply fault.
Qed.


Lemma conditional_arm : forall sc env e other u how m,
  optional_arm e other = true -> use rv_ok m ->
  use rv_ok (T.take_arm (arm_rule_of e
    (arm_type kernel_names kernel_global kernel_tables sc env e other) u) how m).
Proof.
  intros * Tag Run. unfold optional_arm in Tag. destruct (is_nullopt e) eqn:No;[|now apply choose_arm].
  unfold arm_type,converted_arm,arm_rule_of. rewrite No.
  destruct other;try discriminate. destruct other;try discriminate.
  all: cbn [static_type];match type of Tag with
    | context [call_type kernel_tables ?j] => destruct (call_type kernel_tables j) as [[]|] end;
    try apply fault;apply produce;apply O.every_leaf;[reflexivity|exact Tag].
Qed.


Lemma operator : forall calls u, use rv_ok (L.act u) -> use rv_ok (L.act (L.operator_operand calls u)).
Proof.
  intros [|] u Run.
  - cbn [L.operator_operand L.act]. eapply composed; [exact Run|]. intros r R.
    eapply composed; [apply observe; exact R|intros v V; apply produce; exact V].
  - unfold L.operator_operand,L.unsequenced. destruct (L.kind u); try exact Run.
    intros k Ret M. exact (Run (fun r => Unchanged M (k r)) Ret).
Qed.
Lemma two_values : forall op a b, rv_ok a -> rv_ok b ->
  use rv_ok (L.sequel (L.read a) (fun x => L.sequel (L.read b) (fun y =>
    L.sequel (L.binary op x y) (fun v => L.done (RVal v))))).
Proof.
  intros * A B. eapply composed; [apply observe; exact A|]. intros x X.
  eapply composed; [apply observe; exact B|]. intros y Y.
  eapply composed; [apply binary; assumption|intros v V; apply produce; exact V].
Qed.

Lemma infix_right : forall op x m, val x -> use rv_ok m ->
  use rv_ok (L.sequel m (fun r => L.sequel (L.read r) (fun y =>
    L.sequel (L.binary op x y) (fun v => L.done (RVal v))))).
Proof.
  intros * X M. eapply composed; [exact M|]. intros r R.
  eapply composed; [apply observe; exact R|]. intros y Y.
  eapply composed; [apply binary; assumption|intros v V; apply produce; exact V].
Qed.
Lemma ordered_infix : forall op m n, use rv_ok m -> use rv_ok n ->
  use rv_ok (L.sequel m (fun r => L.sequel (L.read r) (fun x =>
    L.sequel n (fun r => L.sequel (L.read r) (fun y =>
      L.sequel (L.binary op x y) (fun v => L.done (RVal v))))))).
Proof.
  intros * M N. eapply composed; [exact M|]. intros r R.
  eapply composed; [apply observe; exact R|]. intros x X. exact (infix_right _ _ _ X N).
Qed.
Lemma unordered_infix : forall op calls u v,
  use rv_ok (L.act u) -> use rv_ok (L.act v) ->
  use rv_ok (L.operands false (map (L.operator_operand calls) [u;v])
    (fun rs => match rs with
      | [a;b] => L.sequel (L.read a) (fun x => L.sequel (L.read b) (fun y =>
          L.sequel (L.binary op x y) (fun w => L.done (RVal w))))
      | _ => L.fault Control end)).
Proof.
  intros * U V. apply operands.
  - constructor; [now apply operator|constructor; [now apply operator|constructor]].
  - intros [|a [|b [|r rs]]] All; try apply fault. apply Forall_cons_iff in All as [A B].
    exact (two_values _ _ _ A (Forall_inv B)).
Qed.
Variable sc : scope.
Variable env : links.
Variable Env : safe env.
Local Abbreviation run := (evaluate sc env).
Definition checks e := expression sc e = true -> use rv_ok (run e).
Definition observed e := checks e /\
  match e with EMethod a _ _ _ | EMember a _ | EArrow a _ => checks a | _ => True end.
Definition each es := forall e, In e es -> use rv_ok (run e).
Lemma children_at : forall es, Forall observed es -> forallb (expression sc) es = true -> each es.
Proof.
  intros * Nodes Typed e Here. exact (proj1 (proj1 (Forall_forall _ _) Nodes _ Here)
    (proj1 (forallb_forall _ _) Typed _ Here)).
Qed.

Lemma identifier : forall x ts, use rv_ok (run (EId x ts)).
Proof.
  intros. cbn [T.eval]. destruct (String.eqb x "std::is_same_v"); [|now apply variable].
  destruct ts as [|t ts]; [apply fault|]. destruct t; try apply fault. destruct l; [|apply fault].
  destruct ts as [|u [|b rest]]; try apply fault.
  destruct (assoc s env) as [[| | | |p]|] eqn:Bound; try apply fault.
  destruct (resolved kernel_names sc u); [|apply fault].
  eapply composed; [apply peeked; exact (Env _ _ Bound)|]. intros. apply produce. scalar.
Qed.
Lemma instance_at : forall e, expression sc e = true ->
  forall q, loc q -> use rv_ok (T.instance kernel_names sc env e q).
Proof.
  intros * Code q Q. destruct e; try apply fault.
  apply andb_prop in Code as [Decl Block]. apply andb_prop in Decl as [Out Ps].
  cbn [T.instance]. destruct (T.lambda_result _ _ _) as [kind|] eqn:Kind; [|apply fault].
  apply invoked_lambda; [apply captured; [|exact Ps|exact Block|exact Env]|constructor; [exact Q|constructor]].
  exact Out.
Qed.
Lemma visit_call : forall es, each es -> forallb (expression sc) es = true ->
  use rv_ok (match es with
    | e :: fs => L.sequel (run e) (fun r => T.visit_instances (map (T.instance kernel_names sc env) fs) r)
    | [] => L.fault Library end).
Proof.
  intros [|e fs] Run Code; [apply fault|]. eapply composed; [apply Run; now left|].
  intros r R. apply visit; [exact R|]. apply Forall_map,Forall_forall.
  intros f H. apply instance_at. exact (proj1 (forallb_forall _ _) Code f (or_intror H)).
Qed.
Lemma comparison_block : forall ps s, allowed_params sc ps = true -> statement sc s = true ->
  compares_at i (captured_lambda_at_in i) (fun p q =>
    L.sequel (T.apply (Lambda false sc (ByValue (RInt KBool)) ps s env) [RLoc p;RLoc q])
      (T.truth (casts kernel_tables))).
Proof.
  intros * Ps Block p q P Q. eapply composed; [apply invoked_lambda|intros; apply test; [exact cast_names|assumption]].
  - apply captured; [reflexivity|exact Ps|exact Block|exact Env].
  - constructor; [exact P|constructor; [exact Q|constructor]].
Qed.

Lemma merge_at : forall es, each es -> forallb (expression sc) es = true ->
  use rv_ok (match es with
    | [a;b;c;ELambda _ ps _ s] =>
        L.sequel (run a) (fun x => L.sequel (run b) (fun y => L.sequel (run c) (fun z =>
        L.merge (fun p q => L.sequel (T.apply (Lambda false sc (ByValue (RInt KBool)) ps s env) [RLoc p;RLoc q])
          (T.truth (casts kernel_tables))) x y z)))
    | _ => L.fault Library end).
Proof.
  intros [|a [|b [|c [|fn [|d rest]]]]] Eval Code; try apply fault.
  2: { destruct fn; apply fault. }
  destruct fn; try apply fault.
  apply andb_prop in Code as [_ More]. apply andb_prop in More as [_ More].
  apply andb_prop in More as [_ More]. apply andb_prop in More as [Fn _].
  apply andb_prop in Fn as [Types Block]. apply andb_prop in Types as [_ Ps].
  eapply composed; [apply Eval; now left|]. intros x X.
  eapply composed; [apply Eval; right; now left|]. intros y Y.
  eapply composed; [apply Eval; right; right; now left|]. intros z Z.
  apply merge; [apply comparison_block; assumption|exact X|exact Y|exact Z].
Qed.
Local Abbreviation still := (T.rests kernel_names kernel_global kernel_layout kernel_tables sc env).
Local Abbreviation arguments := (T.roles_in (T.drops_self env) still run).
Lemma calls : forall es f, each es -> (forall rs, Forall rv_ok rs -> use rv_ok (f rs)) ->
  use rv_ok (L.operands false (arguments es) f).
Proof. intros * Eval F. apply operands; [now apply role|exact F]. Qed.
Lemma named : forall x ts es, call_types sc (EId x ts) es = true ->
  each es -> forallb (expression sc) es = true -> use rv_ok (run (ECall (EId x ts) es)).
Proof.
  intros * Types Eval Code. cbn [T.eval].
  destruct (assoc x env) as [[| |f| |]|] eqn:At; try apply fault.
  - apply calls; [exact Eval|]. intros rs Inputs. apply invoked_lambda; [exact (proj2 (Env _ _ At))|exact Inputs].
  - destruct (String.eqb x "std::visit"); [now apply visit_call|].
    destruct (String.eqb x "std::ranges::merge"); [now apply merge_at|].
    apply andb_prop in Types as [Object Ts].
    match goal with |- use _ (if ?b then _ else _) => destruct b end.
    + apply type_arguments; [exact Env|exact Ts|]. intros us U.
      apply calls; [exact Eval|]. intros rs Inputs. apply library_function; assumption.
    + unfold typed in Object.
      destruct (resolved _ _ _) as [t|]; [|apply fault].
      apply calls; [exact Eval|]. intros rs Inputs.
      eapply composed; [apply constructed; [exact Object|exact Inputs]|intros v V; apply produce; exact V].
Qed.
Lemma on_receiver : forall c j r es, admissible_call j && parameters_ok j = true -> rv_ok r -> each es ->
  use rv_ok (T.parameter_units kernel_layout marks None
    (modes_for (param_kinds kernel_tables) j (filter (fun a => negb (T.drops_self env a)) es))
    (arguments es) (T.call_member c j r)).
Proof.
  intros * Good R Eval. apply andb_prop in Good as [Off Types].
  apply units; [intros _;reflexivity|exact Types|now apply role|].
  intros. apply method; [exact (untabled_variant _ N0 Off)|assumption|assumption].
Qed.
Lemma called : forall fn es, observed fn -> Forall observed es -> checks (ECall fn es).
Proof.
  intros fn es [_ Obj] Children Check. apply andb_prop in Check as [Head Inputs].
  apply andb_prop in Head as [Types Base]. pose proof (children_at es Children Inputs) as Eval.
  destruct fn; try apply fault.
  - exact (named _ _ _ Types Eval Inputs).
  - cbn [T.eval]. eapply composed; [exact (Obj Base)|]. intros r R.
    destruct (T.object_class _ _ _ _) as [c|]; apply calls; try exact Eval.
    + intros. apply marked_method; [intros _;reflexivity|assumption|assumption].
    + intros rs All. unfold T.table_method. apply table_call; [intros _;reflexivity|exact (plain_mark _ Types)|exact R|exact All|now apply library_method].
  - apply andb_prop in Base as [_ Base]. cbn [T.eval]. eapply composed; [exact (Obj Base)|]. intros r R.
    eapply composed; [apply arrow; [exact arrow_names|exact R]|]. intros q Q. apply calls; [exact Eval|intros; now apply library_method].
  - apply orb_prop in Types as [Ordinary|Linear].
    + cbn [T.eval]. apply andb_prop in Ordinary as [Off Types].
      apply units; [intros _;reflexivity|exact Types|now apply role|].
      intros. apply invoke;[now apply untabled_variant|assumption].
    + apply andb_prop in Linear as [Linear Outside]. apply andb_prop in Linear as [Allowed Hit].
      assert (Names : named_slots env) by (intros x f At;exact (proj1 (Env x _ At))).
      unfold each in Eval. destruct (at_linear_site _ _ _ Hit) as [-> [[-> ->]|[-> ->]]].
      * apply (system_values i env T.call Env Names).
        intros j rs Form Values k Next. exact (conj Values (conj (or_intror (conj Allowed (or_introl Form))) (fun v H _ => Next v H))).
      * assert (Later : initial_only = false) by (destruct initial_only; [discriminate Outside|reflexivity]).
        apply (checker_values i env T.call Env Names).
        intros j rs Form Values k Next. exact (conj Values (conj (or_intror (conj Allowed (or_intror (conj Later Form)))) (fun v H _ => Next v H))).
  - cbn [T.eval]. eapply composed; [exact (Obj Base)|]. intros r R.
    match goal with |- use _ (if ?b then _ else _) => destruct b end.
    + eapply composed; [apply arrow; [exact arrow_names|exact R]|]. intros q Q. exact (on_receiver _ _ _ _ Types Q Eval).
    + exact (on_receiver _ _ _ _ Types R Eval).
Qed.

Local Ltac expr_steps :=
  first [eassumption|
  lazymatch goal with
  | |- use _ (L.sequel _ _) => eapply composed; [expr_steps|intros ? ?; expr_steps]
  | |- use _ (L.done (RVal (VPtr (Some _)))) =>
      apply produce, O.every_leaf; [reflexivity|assumption]
  | |- use _ (L.done _) => apply produce; first [assumption|scalar]
  | |- use _ (L.read _) => apply observe; assumption
  | |- use _ (L.compound _ _ _ _) => apply compound; [assumption|first [assumption|scalar]]
  | |- use _ (L.assign_from _ _ _) => apply assigned; assumption
  | |- use _ (T.truth _ _) => apply test; [exact cast_names|assumption]
  | |- use _ (T.dereference _ _) => apply dereference; [exact star_names|assumption]
  | |- use _ (L.prefix_unary _ _) => apply unary
  | |- use _ (L.cast _ _) => apply cast
  | |- use _ (L.fault _) => apply fault
  | |- use _ (match ?q with _ => _ end) => destruct q; expr_steps
  end].
Lemma infix_expression : forall op a b, use rv_ok (run a) -> use rv_ok (run b) ->
  use rv_ok (run (EBin op a b)).
Proof.
  intros * A B. destruct op; cbn [T.eval].
  all: first [apply ordered_infix; assumption|
    match goal with |- use _ (if ?q then _ else _) =>
      destruct q; [apply unordered_infix; assumption|apply ordered_infix; assumption] end|expr_steps].
Qed.
Lemma expression_result : forall e, observed e.
Proof.
  apply (expr_cases observed (fun _ => True) (fun _ => True) (fun _ => True)).
  all: try solve [intros; exact I].
  - intros z suf. split; [|exact I]. intro. cbn [T.eval].
    destruct (literal_value _ _) as [v|] eqn:Literal; [|apply fault].
    destruct (NativeKernelArithmeticReads.literal_integer _ _ _ Literal) as [k ->]. apply produce. scalar.
  - intros. split; [|exact I]. intro. apply produce. scalar.
  - intros. split; [|exact I]. intro. cbn [T.eval]. eapply composed; [apply grant|intros; apply produce; scalar].
  - intros. split; [|exact I]. intro. apply produce. scalar.
  - split; [|exact I]. intro. apply produce. scalar.
  - split; [|exact I]. intro. cbn [T.eval]. destruct (T.this_place _) as [p|] eqn:Here; [|apply fault].
    apply produce,O.every_leaf; [reflexivity|exact (this i _ _ Env Here)].
  - intros. split; [intro; apply identifier|exact I].
  - intros a f [Base _]. split; [|exact Base]. intro Ok. cbn [T.eval]. eapply composed; [exact (Base Ok)|].
    intros r R. destruct (intern _ _); [now apply selection|apply fault].
  - intros a f [Base _]. split; [|exact Base]. intro Ok. apply andb_prop in Ok as [Off Code].
    cbn [T.eval]. eapply composed; [exact (Base Code)|].
    intros r R. eapply composed; [apply table_call; [intros _;reflexivity|exact (plain_mark _ Off)|exact R|constructor|apply arrow;[exact arrow_names|exact R]]|].
    intros q Q. destruct (intern _ _); [now apply selection|apply fault].
  - intros a b [Base _] [Key _]. split; [|exact I]. intro Ok. apply andb_prop in Ok as [First Rgt].
    apply andb_prop in First as [Off Lft]. cbn [T.eval]. eapply composed; [exact (Base Lft)|]. intros r R. eapply composed; [exact (Key Rgt)|].
    intros k K. destruct (T.object_class _ _ _ _); [apply marked_index;[intros _;reflexivity|assumption|assumption]|].
    apply table_call; [intros _;reflexivity|exact (plain_mark _ Off)|exact R|constructor; [exact K|constructor]|now apply index].
  - intros. split; [now apply called|exact I].
  - intros t es Nodes. split; [|exact I]. intro Ok. apply andb_prop in Ok as [Ty All].
    unfold typed in Ty. cbn [T.eval]. destruct (resolved _ _ _) as [u|]; [|apply fault].
    apply operands; [apply role; exact (children_at _ Nodes All)|]. intros rs Inputs.
    eapply composed; [apply constructed; [exact Ty|exact Inputs]|intros v V; apply produce; exact V].
  - intros es Nodes. split; [|exact I]. intro Ok. cbn [T.eval].
    eapply composed; [apply argument_list; exact (children_at _ Nodes Ok)|].
    intros vs All. apply produce. exact (collected _ _ All).
  - intros u a [A _]. split; [|exact I]. intro Ok. specialize (A Ok).
    destruct u; cbn [T.eval]; expr_steps.
  - intros op a b [A _] [B _]. split; [|exact I]. intro Ok. apply andb_prop in Ok as [Lft Rgt].
    exact (infix_expression _ _ _ (A Lft) (B Rgt)).
  - intros a b [A _] [B _]. split; [|exact I]. intro Ok. apply andb_prop in Ok as [Lft Rgt].
    specialize (A Lft). specialize (B Rgt). cbn [T.eval]. expr_steps.
  - intros op a b [A _] [B _]. split; [|exact I]. intro Ok. apply andb_prop in Ok as [Lft Rgt].
    specialize (A Lft). specialize (B Rgt). cbn [T.eval]. expr_steps.
  - intros c a b [C _] [A _] [B _]. split; [|exact I]. intro Ok. apply andb_prop in Ok as [First Rgt].
    apply andb_prop in First as [Check Lft]. apply andb_prop in Check as [Plain Cond].
    apply andb_prop in Plain as [Yes No].
    cbn [T.eval]. eapply composed; [exact (C Cond)|]. intros r R. eapply composed; [apply test; [exact cast_names|exact R]|].
    intros [|] _; apply conditional_arm;[exact Yes|exact (A Lft)|exact No|exact (B Rgt)].
  - intros t a [A _]. split; [|exact I]. intro Ok. specialize (A Ok). cbn [T.eval]. expr_steps.
  - intros. split; [intro; apply fault|exact I].
  - intros. split; [intro; apply fault|exact I].
  - intros. split; [intro; apply fault|exact I].
  - intros a t c j [A _]. split; [intro; apply fault|exact A].
Qed.
End Expressions.

Local Opaque NativeUnrRun.kernel_marks.
Section Statements.
Variable i : invocation.
Local Abbreviation body := (scoped_in i (captured_lambda_at_in i)).
Local Abbreviation val := (local_value i).
Local Abbreviation rv_ok := (local_rv i).
Local Abbreviation loc := (visible i).
Local Abbreviation use := (gives i (captured_lambda_at_in i)).
Local Abbreviation safe := (locals i).

Local Abbreviation ctrl := (local_control i).
Local Abbreviation flow := (use ctrl).

Lemma read_expression : forall sc env e, safe env -> expression sc e = true -> use rv_ok (evaluate sc env e).
Proof. intros * Env E. exact (proj1 (expression_result i sc env Env e) E). Qed.
Lemma argument_values : forall sc env es, safe env -> forallb (expression sc) es = true ->
  forall e, In e es -> use rv_ok (evaluate sc env e).
Proof.
  intros * Env All e Here. apply read_expression; [exact Env|exact (proj1 (forallb_forall _ _) All _ Here)].
Qed.
Lemma initialized : forall sc env t rhs, safe env -> admissible t = true -> initializer sc rhs = true ->
  use val (initial sc env t rhs).
Proof.
  intros * Env Ty Code. destruct rhs; cbn [T.init_value].
  - destruct (NativeCxxSemantics.aggregate _ _ _); [|apply fault].
    intros k Ret. destruct (fresh _ _ _) as [v|] eqn:Out; [exact (Ret _ (local_fresh i _ _ _ Ty Out))|exact I].
  - eapply composed; [apply read_expression; [exact Env|exact Code]|]. intros r R. apply into; assumption.
  - apply operands; [apply role; exact (argument_values _ _ _ Env Code)|]. intros rs Inputs. now apply constructed.
  - apply operands; [apply role; exact (argument_values _ _ _ Env Code)|]. intros rs Inputs. now apply constructed.
Qed.
Lemma tests : forall sc env c f, safe env -> condition_ok sc c = true ->
  (forall ls, safe ls -> forall b, flow (f ls b)) ->
  flow (T.test kernel_names kernel_global kernel_layout kernel_tables marks sc env c f).
Proof.
  intros * Env Code F. destruct c; cbn [T.test].
  - eapply composed; [apply read_expression; [exact Env|exact Code]|]. intros r R.
    eapply composed; [apply test; [exact cast_names|exact R]|intros; apply F; exact Env].
  - apply andb_prop in Code as [Ty Good]. eapply composed; [apply read_expression; [exact Env|exact Good]|].
    intros r R. apply declare; [exact Env|exact Ty|exact R|].
    intros [|[x l] ls] E; [apply fault|]. destruct l; try apply fault.
    all: pose proof (E x _ ltac:(cbn [assoc]; now rewrite String.eqb_refl)) as H;
      eapply composed; [apply test; [exact cast_names|exact H]|intros; apply F; exact E].
Qed.
Lemma sequencing : forall a b, flow a -> flow b -> flow (L.then_ a b).
Proof.
  intros * A B. unfold L.then_. eapply composed; [exact A|].
  intros [] Good; first [exact B|apply produce; exact Good].
Qed.
Lemma looping : forall condition loop last, use any condition -> flow loop -> flow last ->
  flow (L.repeat condition loop last).
Proof.
  intros * Check Loop Last k Ret. split; [|exact Ret]. apply Check. intros [|] _; [|exact I].
  apply Loop. intros [] C; first [exact I|exact C|apply Last; intros; exact I].
Qed.
Lemma groups : forall gs, Forall flow gs -> flow (L.run_groups gs).
Proof.
  intros * Nodes. induction Nodes as [|m gs Run Rest IH]; [apply produce; exact I|].
  cbn [L.run_groups]. eapply composed; [exact Run|]. intros [] C; first [exact IH|apply produce; exact C|apply produce; exact I].
Qed.
Lemma switch : forall v sc gs one, (forall g, In g gs -> flow (one (snd g))) ->
  flow (L.switch v (T.switch_groups kernel_names sc one v gs)).
Proof.
  intros * Check. assert (All : Forall flow (map snd (T.switch_groups kernel_names sc one v gs))).
  { induction gs as [|[ls s] gs IH]; [constructor|]. constructor.
    - exact (Check (ls,s) (or_introl eq_refl)).
    - apply IH. intros. apply Check. now right. }
  pose proof (NativeUnrBufferAccessFlow.selected_groups _ v _ All) as Chosen.
  unfold L.switch. destruct (L.select v _); exact (groups _ Chosen).
Qed.
Lemma guarded : forall block hs run, flow block ->
  (forall e h, In h hs -> flow (run e (snd h))) ->
  flow (L.catching block (fun e => T.handler e (run e) hs)).
Proof.
  intros * Block All k Ret. split; [|apply Block; exact Ret].
  intros e. induction hs as [|[t s] hs IH]; [exact I|]. cbn [T.handler].
  destruct (catches t e); [exact (All e (t,s) (or_introl eq_refl) k Ret)|].
  apply IH. intros. apply All. now right.
Qed.

Lemma projection : forall p q (step : nat -> _) indices, loc p ->
  Forall loc (map (fun n => Place (root p) (version q) (NativeCxxValue.path p ++ [step n])) indices).
Proof.
  intros p q step indices Vis. apply Forall_map,Forall_forall. intros n _.
  eapply NativeUnrBufferLinks.visible_part; [|exact Vis]. split; [reflexivity|exists [step n]; reflexivity].
Qed.
Lemma span_places : forall p f n, loc p -> use (Forall loc) (L.span_places p f n).
Proof.
  intros * Vis. unfold L.span_places.
  assert (Regular : use (Forall loc) (L.sequel (L.part p (PIdx 0)) (fun q =>
      L.done (map (fun j => Place (root p) (version q) (NativeCxxValue.path p ++ [PIdx j])) (seq f n))))).
  { eapply composed; [apply part; exact Vis|]. intros q Q. apply produce. exact (projection p q PIdx _ Vis). }
  destruct (NativeCxxValue.path p) as [|s rest]; [exact Regular|]. destruct s; try exact Regular.
  destruct p as [[|a] [j|] [|step tail]]; try apply fault. destruct step; try apply fault.
  destruct tail,f,n; first [apply produce; constructor|apply fault].
Qed.
Lemma elements : forall r, rv_ok r -> use (Forall loc) (L.elements r).
Proof.
  intros [v|p|p] Good.
  1: { destruct v; try apply fault. apply span_places. exact (node _ _ Good). }
  all: cbn [L.elements]; eapply composed; [apply loaded; exact Good|]; intros v V;
    eapply composed; [apply part; exact Good|]; intros q Q; destruct v; try apply fault.
  all: first [apply produce; exact (projection p q PIdx _ Good)|
    apply produce; exact (projection p q PRow _ Good)|apply span_places; exact (node _ _ V)].
Qed.
Lemma for_each : forall ps f, Forall loc ps -> (forall p, loc p -> flow (f p)) -> flow (L.for_each ps f).
Proof.
  intros * All Run. induction All as [|p ps Vis Rest IH]; [apply produce; exact I|].
  cbn [L.for_each]. eapply composed; [apply Run; exact Vis|].
  intros [] Good; first [exact IH|apply produce; exact Good|apply produce; exact I].
Qed.
Lemma range_over : forall r f, rv_ok r -> (forall p, loc p -> flow (f p)) -> flow (T.range_over r f).
Proof.
  intros * R Run.
  assert (Over : forall x, rv_ok x -> flow (L.sequel (L.elements x) (fun ps => L.for_each ps f))).
  { intros * X. eapply composed; [apply elements; exact X|intros; apply for_each; assumption]. }
  destruct r as [v| |]; try exact (Over _ R).
  assert (Held : forall v, val v -> flow (L.with_cell v (fun p =>
      L.sequel (L.elements (RLoc p)) (fun ps => L.for_each ps f)))).
  { intros * V. apply cell; [exact V|intros p P; apply Over; exact P]. }
  destruct v; first [exact (Held _ R)|exact (Over _ R)|apply Held,O.every_vec;
    [reflexivity|exact (proj1 (children i _) R)]].
Qed.
Lemma turns : forall star advance n it last f, away_in star -> away_in advance -> rv_ok it -> rv_ok last ->
  (forall p, loc p -> flow (f p)) -> flow (T.turns_over star advance n it last f).
Proof.
  intros star advance n. induction n as [|n IH]; intros it last f Star Advance It End Run; cbn [T.turns_over];
    destruct (T.same_spot _ _); try solve [apply produce; exact I|apply fault].
  eapply composed; [apply invoke; [exact Star|]; constructor; [exact It|constructor]|]. intros [|q|] Q; try apply fault.
  eapply composed; [apply Run; exact Q|]. intros [] C; try solve [apply produce; first [exact I|exact C]].
  all: eapply composed; [apply invoke; [exact Advance|]; constructor; [exact It|constructor]|intros; apply IH; assumption].
Qed.
Lemma range_from : forall sc e r f, (plain_only = true -> NativeUnrMarks.table_here marks sc e = false) -> rv_ok r -> (forall p, loc p -> flow (f p)) ->
  flow (T.range_from marks sc e r f).
Proof.
  intros * Off R Run. unfold T.range_from. pose proof (range_over _ _ R Run) as Regular.
  destruct (NativeUnrMarks.table_here _ _ _); [|exact Regular].
  assert (Free : plain_only = true -> False) by (intros W;discriminate (Off W)).
  repeat match goal with
    | |- flow (match NativeUnrMarks.table_entry ?m ?u ?a with _ => _ end) =>
        let H := fresh in destruct (NativeUnrMarks.table_entry m u a) eqn:H; [|exact Regular];
        pose proof (marked_table _ _ _ _ (fun _ => eq_refl) Free H)
    end.
  destruct r; try exact Regular. eapply composed; [apply loaded; exact R|]. intros v V.
  destruct v; try exact Regular.
  eapply composed; [apply invoke; [assumption|]; constructor; [exact R|constructor]|]. intros it It.
  eapply composed; [apply invoke; [assumption|]; constructor; [exact R|constructor]|]. intros last Last.
  apply turns; assumption.
Qed.

Lemma finish : forall kind r, outputs (Some kind) = true -> rv_ok r ->
  flow (T.finish kernel_layout kind r).
Proof.
  intros [t|] r Ty R.
  - cbn [T.finish]. eapply composed; [apply into; [exact Ty|exact R]|intros v V; apply produce; exact V].
  - destruct r; first [apply produce; exact R|apply fault].
Qed.
Lemma returned : forall kind c, ctrl c -> use rv_ok (T.returned kind c).
Proof.
  intros kind [] V; cbn [T.returned]; try apply fault; try solve [apply produce; exact V].
  destruct kind as [t|]; [destruct t|]; first [apply fault|apply produce; apply O.every_leaf; [reflexivity|exact I]].
Qed.
Lemma leaving : forall sc x p, (plain_only = true -> NativeUnrMarks.given_here marks sc x = false) -> loc p -> use val (T.leaving marks sc x p).
Proof.
  intros * Off Vis. unfold T.leaving. destruct (NativeUnrMarks.given_here _ _ _); [|apply loaded; exact Vis].
  destruct (NativeUnrMarks.table_entry _ _ _) as [j|] eqn:Entry; [|apply loaded; exact Vis].
  eapply composed; [apply invoke; [exact (marked_table _ _ _ _ (fun _ => eq_refl) ltac:(intros W;discriminate (Off W)) Entry)|]; constructor; [exact Vis|constructor]|intros; apply observe; assumption].
Qed.
Definition more k := forall ls, safe ls -> flow (k ls).
Lemma next_statement : more (fun _ => L.done CNext).
Proof. intros ls E. apply produce. exact I. Qed.

Local Opaque T.eval T.declare T.init_value T.finish T.with_object T.constructed_class T.declared.
Variable sc : scope.
Variable kind : result_kind.
Variable Ty : outputs (Some kind) = true.
Definition runs s := statement sc s = true ->
  forall current env k, safe env -> more k -> flow (execute sc kind current env s k).
Local Abbreviation run := (evaluate sc).
Lemma return_expression : forall e, runs (SReturn (Some e)).
Proof.
  intros * Code cur env k Env K. apply andb_prop in Code as [Off Code].
  assert (Regular : flow (L.sequel (run env e) (T.finish kernel_layout kind))).
  { eapply composed; [apply read_expression; [exact Env|exact Code]|]. intros r R. apply finish; assumption. }
  destruct e; try exact Regular. destruct kind as [t|]; [|exact Regular].
  cbn [T.exec_stmt]. destruct (assoc s env) as [[ty p| | | |]|] eqn:At.
  2-6: exact Regular.
  eapply composed.
  - exact (leaving sc s p (plain_mark _ Off) (Env _ _ At)).
  - intros x X.
    eapply composed; [apply initialize; [exact Ty|exact X]|intros v V; apply produce; exact V].
Qed.
Lemma declaration : forall t x rhs, runs (SDecl t x rhs).
Proof.
  intros * Code cur env k Env K. apply andb_prop in Code as [Decl Init]. apply andb_prop in Decl as [NotName Decl].
  assert (Regular : flow
    (if is_reference t then
       match rhs with
       | IEq e => L.sequel (run env e) (fun r => T.declare kernel_names kernel_layout marks sc t x r env k)
       | _ => L.fault Construct end
     else match local_type kernel_names sc (T.declared env) t with
      | None => L.fault Construct
      | Some u => L.sequel (initial sc env u rhs) (fun v =>
          T.with_object kernel_tables marks (T.constructed_class marks t rhs) u v
            (fun p => k ((x, LObj (declared_type kernel_names kernel_global kernel_tables sc
              (T.declared env) u rhs) p) :: env))) end)).
  { destruct (is_reference t).
    - destruct rhs; try apply fault. eapply composed; [apply read_expression; [exact Env|exact Init]|].
      intros r R. apply declare; [exact Env|exact Decl|exact R|exact K].
    - destruct (local_type _ _ _ _) as [u|] eqn:Found; [|apply fault].
      eapply composed; [apply initialized; [exact Env|exact (local_type_ok i _ _ _ _ Env Decl Found)|exact Init]|].
      intros v V. apply object; [intros _;reflexivity|exact V|]. intros p Vis. apply K,joined; [exact Vis|exact Env]. }
  destruct rhs; try exact Regular. destruct e; try exact Regular.
  apply andb_prop in Init as [Head Block]. apply andb_prop in Head as [Out Ps].
  cbn [T.exec_stmt]. destruct (T.lambda_result _ _ _) as [rk|]; [|apply fault].
  destruct l0 as [|[t0 y] qs].
  - apply K,joined; [|exact Env]. split;[now apply negb_true_iff|apply captured;assumption].
  - destruct (String.eqb y "self"); apply K,joined; try exact Env; split; try now apply negb_true_iff.
    all: apply captured; try assumption.
    exact (proj2 (andb_prop _ _ Ps)).
Qed.
Lemma using_alias : forall x t, runs (SUsing x t).
Proof.
  intros * Code cur env k Env K. cbn [T.exec_stmt].
  destruct (declared_like _) as [y|].
  - destruct (assoc _ _) as [[| | | |]|] eqn:At; try apply fault;
      apply K,joined; [exact (Env _ _ At)|exact Env|exact (Env _ _ At)|exact Env].
  - change (typed sc t = true) in Code. unfold typed in Code.
    destruct (resolved _ _ _); [apply K,joined; [exact Code|exact Env]|apply fault].
Qed.

Lemma backwards : forall env e b, safe env -> expression sc e = true ->
  (forall p, loc p -> flow (b p)) -> flow (L.sequel (run env e) (fun r =>
    L.sequel (L.elements r) (fun ps => L.for_each (rev ps) b))).
Proof.
  intros * E Code B. eapply composed; [apply read_expression; assumption|]. intros r R.
  eapply composed; [apply elements; exact R|]. intros ps All. apply for_each; [apply Forall_rev; exact All|exact B].
Qed.
Lemma range : forall t xs e s, runs s -> runs (SForRange t xs e s).
Proof.
  intros * S Code cur env k Env K. apply andb_prop in Code as [Decl Block].
  apply andb_prop in Decl as [Tag Source]. apply andb_prop in Tag as [Off TypeOk].
  set (next_env := fun ls => execute sc kind cur ls s (fun _ => L.done CNext)).
  set (b := fun p => match xs with
    | [x] => T.declare kernel_names kernel_layout marks sc t x (RLoc p) env next_env
    | _ => T.declare_names kernel_layout sc t xs (RLoc p) env next_env end).
  assert (Body : forall p, loc p -> flow (b p)).
  { intros * Vis. assert (Cont : more next_env).
    { intros ls E. exact (S Block _ _ _ E next_statement). }
    unfold b. destruct xs as [|x [|y ys]]; first [apply declare;
       [exact Env|exact TypeOk|exact Vis|exact Cont]|apply declare_names;
       [exact Env|exact Vis|exact Cont]]. }
  cbn [T.exec_stmt]. apply sequencing; [|exact (K _ Env)].
  assert (Regular : flow (L.sequel (run env e) (fun r => T.range_from marks sc e r b))).
  { eapply composed; [apply read_expression; assumption|]. intros r R. apply range_from; [now apply plain_mark|assumption|assumption]. }
  destruct e; try exact Regular. destruct e; try exact Regular.
  destruct l as [|a [|v vs]]; try exact Regular.
  cbn [on_reversed]. destruct (String.eqb _ _); [|exact Regular].
  apply backwards; [exact Env| |exact Body].
  exact (proj1 (andb_prop _ _ (proj2 (andb_prop _ _ Source)))).
Qed.
Local Transparent T.eval T.init_value.
Lemma stops_at_system : forall current env k tail name,
  initial_only = true -> allow_linear = true -> safe env ->
  flow (execute under_scope kind current env
    (SSeq (SDecl (TyConst TyAuto) name (IEq NativeUnrTableSystemResume.translate_facts)) tail) k).
Proof.
  intros * First Allowed Env ret Next.
  assert (Names : named_slots env) by (intros x f At;exact (proj1 (Env x _ At))).
  assert (Reached : gives i (captured_lambda_at_in i) (fun _ : rv => False)
    (T.eval kernel_names kernel_global kernel_layout kernel_tables marks under_scope env
       NativeUnrTableSystemResume.translate_facts)).
  { apply (system_values_for i env T.call _ Env Names).
    intros j rs Form Values after Done. split;[exact Values|].
    split;[right;exact (conj Allowed (or_introl Form))|].
    intros r R [_ Gate]. discriminate (eq_trans (eq_sym First) (Gate (translated_cut _ (proj1 Form)))). }
  unfold NativeUnrTableSystemResume.translate_facts in Reached |- *.
  cbn [T.exec_stmt is_reference].
  destruct (local_type kernel_names under_scope (T.declared env) (TyConst TyAuto)); [|exact I].
  cbn [T.init_value].
  unfold L.sequel. cbv beta.
  refine (Reached _ (fun _ bad => False_rect _ bad)).
Qed.

Lemma stops_at_builder : forall current env k tail t us name a b c,
  guard_mode = true -> safe env ->
  flow (execute sc kind current env (SSeq
    (SDecl (TyName t us) name (IEq (ECall (EFunction 434) [EId a []; EId b []; EId c []]))) tail) k).
Proof.
  intros * Mode Env ret Next.
  assert (Reached : use (fun _ : rv => False)
    (evaluate sc env (ECall (EFunction 434) [EId a []; EId b []; EId c []]))).
  { cbn [T.eval].
    apply units;[intros _;reflexivity|vm_compute;reflexivity| |].
    - apply role. exact (argument_values sc env [EId a []; EId b []; EId c []] Env eq_refl).
    - intros rs Values after Done. split;[exact Values|].
      assert (Id : forall code, NativeUnrBufferReview.entry_number
          (NativeUnrMarks.variant (NativeUnrMarks.mk_limit marks) 434 code) = 434%positive).
      { intros. unfold NativeUnrBufferReview.entry_number.
        rewrite NativeUnrMarks.entry_variant;[reflexivity|vm_compute;reflexivity]. }
      split;[left;unfold permitted_entry;rewrite Mode;right;apply Id|].
      intros r R [_ Gate].
      assert (First : initial_only = true) by exact (proj2 (andb_prop _ _ Mode)).
      rewrite First in Gate. apply False_rect. apply Bool.diff_true_false. apply Gate.
      unfold at_cut. rewrite Mode. right. apply Id. }
  cbn [T.exec_stmt is_reference].
  destruct (local_type kernel_names sc (T.declared env) (TyName t us));[|exact I].
  cbn [T.init_value]. unfold L.sequel. cbv beta.
  refine (Reached _ (fun _ bad => False_rect _ bad)).
Qed.

Local Opaque T.eval T.init_value.
Lemma statement_result : forall s, runs s.
Proof.
  apply (stmt_cases (fun _ => True) runs (fun _ => True) (fun _ => True)).
  all: try solve [intros; exact I].
  - intros _ * E K. exact (K _ E).
  - intros a b A B Code cur env k E K. apply orb_prop in Code as [Cut|Code].
    { destruct (at_declaration_cut _ _ Cut) as (First & Allowed & -> & name & ->).
      exact (stops_at_system _ _ _ _ _ First Allowed E). }
    apply orb_prop in Code as [Cut|Code].
    { destruct (at_builder_cut _ Cut) as (On & t & us & name & x & y & z & ->).
      exact (stops_at_builder _ _ _ _ _ _ _ _ _ _ On E). }
    apply andb_prop in Code as [Lft Rgt].
    cbn [T.exec_stmt]. apply A; [exact Lft|exact E|]. intros ls Valid. exact (B Rgt _ _ _ Valid K).
  - intros s S Code cur env k E K. cbn [T.exec_stmt].
    apply sequencing; [exact (S Code _ _ _ E next_statement)|exact (K _ E)].
  - intros e _ Code cur env k E K. cbn [T.exec_stmt].
    eapply composed; [apply read_expression; [exact E|exact Code]|intros; exact (K _ E)].
  - intros. apply declaration.
  - intros t xs e _ Code cur env k E K. cbn [T.exec_stmt].
    eapply composed; [apply read_expression; [exact E|exact Code]|]. intros r R.
    apply declare_names; [exact E|exact R|exact K].
  - exact using_alias.
  - intros _ * E K. exact (K _ E).
  - intros [e|] _; [apply return_expression|]. intros _ * E K. apply produce.
    apply O.every_leaf; [reflexivity|exact I].
  - intros es _ Code cur env k E K. destruct kind as [t|]; [|apply fault].
    cbn [T.exec_stmt]. eapply composed; [apply argument_list; exact (argument_values _ _ _ E Code)|].
    intros vs All. eapply composed; [apply initialize; [exact Ty|exact (collected i _ All)]|].
    intros v V. apply produce. exact V.
  - intros mode first c a b First _ A B Code cur env k E K.
    apply andb_prop in Code as [FirstYes No]. apply andb_prop in FirstYes as [Head Yes].
    apply andb_prop in Head as [Opening Test]. cbn [T.exec_stmt].
    apply sequencing; [|exact (K _ E)]. apply First; [exact Opening|exact E|].
    intros ls H. apply tests; [exact H|exact Test|]. intros names V [|].
    + exact (A Yes _ _ _ V next_statement).
    + exact (B No _ _ _ V next_statement).
  - intros c s _ S Code cur env k E K. apply andb_prop in Code as [Test Block].
    destruct c; cbn [T.exec_stmt]; apply sequencing; [|exact (K _ E)| |exact (K _ E)].
    + apply looping; [|exact (S Block _ _ _ E next_statement)|apply produce; exact I].
      eapply composed; [apply read_expression; [exact E|exact Test]|intros; apply test; [exact cast_names|assumption]].
    + apply looping; [apply produce; exact I| |apply produce; exact I].
      apply tests; [exact E|exact Test|]. intros ls V [|]; [exact (S Block _ _ _ V next_statement)|apply produce; exact I].
  - intros first c e s First _ _ S Code cur env k E K.
    apply andb_prop in Code as [Start Block]. apply andb_prop in Start as [Head Last].
    apply andb_prop in Head as [Opening Test]. cbn [T.exec_stmt].
    apply sequencing; [|exact (K _ E)]. apply First; [exact Opening|exact E|].
    intros ls V. apply looping; [|exact (S Block _ _ _ V next_statement)|].
    + eapply composed; [apply read_expression; [exact V|exact Test]|intros; apply test; [exact cast_names|assumption]].
    + eapply composed; [apply read_expression; [exact V|exact Last]|intros; apply produce; exact I].
  - intros. now apply range.
  - intros e gs _ Nodes Code cur env k E K. apply andb_prop in Code as [Source Cases]. cbn [T.exec_stmt].
    eapply composed; [apply read_expression; [exact E|exact Source]|]. intros r R.
    eapply composed; [apply observe; exact R|]. intros v V. apply sequencing; [|exact (K _ E)].
    apply switch. intros g Here. exact (proj1 (Forall_forall _ _) Nodes g Here
      (proj1 (forallb_forall _ _) Cases _ Here) _ _ _ E next_statement).
  - intros _ * E K. apply produce. exact I.
  - intros _ * E K. apply produce. exact I.
  - intros [e|] _ Code cur env k E K; cbn [T.exec_stmt].
    + destruct e; try apply fault. destruct c; try apply fault. destruct l; [apply thrown|apply fault].
    + destruct cur; [apply thrown|apply fault].
  - intros s hs S Handlers Code cur env k E K. apply andb_prop in Code as [Block Cases]. cbn [T.exec_stmt].
    apply sequencing; [|exact (K _ E)]. apply guarded; [exact (S Block _ _ _ E next_statement)|].
    intros ex h Here. exact (proj1 (Forall_forall _ _) Handlers h Here
      (proj1 (forallb_forall _ _) Cases _ Here) _ _ _ E next_statement).
Qed.
End Statements.

Section Entries.
Variable i : invocation.
Local Abbreviation body := (scoped_in i (captured_lambda_at_in i)).
Local Abbreviation val := (local_value i).
Local Abbreviation rv_ok := (local_rv i).
Local Abbreviation loc := (visible i).
Local Abbreviation use := (gives i (captured_lambda_at_in i)).
Local Abbreviation safe := (locals i).
Local Abbreviation ctrl := (local_control i).
Local Abbreviation flow := (use ctrl).
Local Abbreviation run := (T.body_in kernel_names kernel_global kernel_layout kernel_tables marks).

Lemma body_result : forall sc k s env, outputs (Some k) = true -> statement sc s = true ->
  safe env -> use rv_ok (run sc k s env).
Proof.
  intros * Out Code Env. unfold T.body_in. eapply composed; [|intros c C; apply returned; exact C].
  exact (statement_result i sc k Out s Code None env _ Env (next_statement i)).
Qed.
Lemma completed : forall sc f args k, Forall rv_ok args ->
  forallb (fun q => match q with Some e => expression sc e | _ => true end) (fn_defaults f) = true ->
  (forall rs, Forall rv_ok rs -> use rv_ok (k rs)) ->
  use rv_ok (T.complete kernel_names kernel_global kernel_layout kernel_tables marks sc f args k).
Proof.
  intros sc f. unfold T.complete. generalize (fn_defaults f). intros ds.
  induction ds as [|d ds IH]; intros [|a args] k All Good K;
    [apply K; constructor|apply fault| |].
  - destruct d as [e|]; [|apply fault]. apply andb_prop in Good as [Head Rest].
    eapply composed; [apply read_expression; [apply vacant|exact Head]|]. intros r R.
    apply IH; [constructor|exact Rest|]. intros rs Inputs. apply K. now constructor.
  - apply Forall_cons_iff in All as [Head Rest]. apply andb_prop in Good as [_ Tail].
    destruct d; apply IH; [exact Rest|exact Tail| |exact Rest|exact Tail|]; intros rs Inputs; apply K; now constructor.
Qed.
Lemma initializer_at : forall sc (inits : list (string * init)) x t,
  forallb (fun p => initializer sc (snd p)) inits = true -> assoc x inits = Some t ->
  initializer sc t = true.
Proof.
  intros sc inits. induction inits as [|[y i0] inits IH]; intros x t All At; [discriminate|].
  apply andb_prop in All as [Head Rest]. cbn [assoc] in At.
  destruct (String.eqb x y); [now injection At as <-|exact (IH _ _ Rest At)].
Qed.

Local Opaque T.eval T.init_value T.bind_params T.complete T.exec_stmt.
Lemma constructor_initialization : forall sc env p pairs fs, safe env ->
  forallb (fun q => initializer sc (snd q)) pairs = true -> forallb (init_ok sc) fs = true ->
  use any (T.init_members kernel_names kernel_global kernel_layout kernel_tables marks sc env p pairs fs).
Proof.
  intros sc env p pairs fs E Inits.
  induction fs as [|f fs IH]; intros All; [apply produce; exact I|].
  apply andb_prop in All as [Head Tail]. apply andb_prop in Head as [Ty Def].
  cbn [T.init_members]. destruct (intern _ _) as [x|]; [|apply fault].
  unfold typed in Ty. destruct (resolved _ _ _) as [t|]; [|apply fault].
  eapply composed with (P := val).
  - destruct (assoc (fld_name f) pairs) as [rhs|] eqn:At.
    + pose proof (initializer_at _ _ _ _ Inits At) as Code.
      destruct (is_reference _); [|apply initialized; assumption].
      destruct rhs; try apply fault. destruct l as [|e [|u es]]; try apply fault.
      eapply composed; [apply read_expression; [exact E|exact (proj1 (andb_prop _ _ Code))]|].
      intros [|q|] R; try apply fault. apply produce, O.every_leaf; [reflexivity|exact R].
    + apply initialized; [apply vacant|exact Ty|exact Def].
  - intros v V. eapply composed; [apply put; exact V|intros; exact (IH Tail)].
Qed.
Lemma constructor_body : forall sc params0 pairs fs s args,
  allowed_params sc params0 = true -> forallb (fun q => initializer sc (snd q)) pairs = true ->
  forallb (init_ok sc) fs = true -> statement sc s = true -> Forall rv_ok args ->
  forall c, object_fields c (map fst (constructor_values fs)) = true ->
  use rv_ok (L.with_cell (VObj c (constructor_values fs))
      (fun p => T.bind_params kernel_names kernel_layout marks sc params0 args [("this"%string, LRef RAny p)]
        (fun env => L.sequel (T.init_members kernel_names kernel_global kernel_layout kernel_tables marks sc env p pairs fs)
          (fun _ => L.sequel (run sc (ByValue RUnit) s env)
            (fun _ => L.sequel (L.peek p) (fun v => L.done (RVal v))))))).
Proof.
  intros * Ps Inits All Code Inputs c Ty. apply cell.
  - apply O.every_obj; [exact Ty|]. unfold constructor_values. apply Forall_forall. intros x InX.
    apply in_map_iff in InX as [y [<- _]]. cbn [snd]. apply O.every_leaf; [reflexivity|exact I].
  - intros p Vis. apply params; [apply joined; [exact Vis|apply vacant]|exact Ps|exact Inputs|].
    intros env E. eapply composed; [apply constructor_initialization; assumption|]. intros _ _.
    eapply composed; [apply body_result; [reflexivity|exact Code|exact E]|]. intros _ _.
    eapply composed; [apply peeked; exact Vis|intros; apply produce; assumption].
Qed.

Local Abbreviation run_entry := (T.run_function kernel_names kernel_global kernel_layout kernel_tables marks).
Lemma guarded_by : forall (b : bool) m, use rv_ok m -> use rv_ok (if b then L.quiet m else m).
Proof. intros [] * Run; [now apply quiet|exact Run]. Qed.
Lemma function_at_in : forall code f args, function_ok_in f = true -> Forall rv_ok args ->
  use rv_ok (run_entry code f args).
Proof.
  intros code f args Good All. unfold function_ok_in in Good.
  apply andb_prop in Good as [Normal Class]. apply andb_prop in Normal as [Header Block].
  apply andb_prop in Header as [Signature Inits]. apply andb_prop in Signature as [Formal Defaults].
  apply andb_prop in Formal as [Out Ps]. unfold T.run_function.
  destruct (fn_body f) as [s|].
  - destruct (kind_of _ _ _) as [kind|]; [|apply fault].
    assert (Normal : forall env rs, safe env -> Forall rv_ok rs ->
      use rv_ok (T.complete kernel_names kernel_global kernel_layout kernel_tables marks (scope_of f) f rs
        (fun vs => T.bind_entry kernel_names kernel_layout marks (scope_of f) code 0 (fn_params f) vs env
          (run (scope_of f) kind s)))).
    { intros * E R. apply completed; [exact R|exact Defaults|]. intros vs V.
      apply entry; [intros _;reflexivity|exact E|exact Ps|exact V|intros; apply body_result; assumption]. }
    apply guarded_by.
    destruct (String.eqb _ _ || _); [apply Normal; [apply vacant|exact All]|].
    destruct (String.eqb _ _) eqn:Ctor.
    + apply andb_prop in Class as [Ty Fields]; destruct (intern _ _) as [c|]; [|apply fault];
         apply completed; [exact All|exact Defaults|]; intros; apply constructor_body; assumption.
    + destruct args as [|r rs]; [apply fault|]; apply Forall_cons_iff in All as [Head Tail];
         apply located; [exact Head|]; intros p Vis; apply Normal; [apply joined; [exact Vis|apply vacant]|exact Tail].
  - apply guarded_by.
    destruct (defaulted_constructor f); [|apply fault].
    destruct (parameter_types _ _) as [|[t mode] [|p ps]]; try apply fault.
    destruct args as [|r [|b rest]]; [destruct mode; apply fault| |destruct r, mode; apply fault].
    pose proof (Forall_inv All) as R; destruct r, mode;
      (eapply composed; [apply taken; exact R|intros w W; apply produce; exact W]).
    destruct mode; apply fault.
Qed.

Lemma function_result : forall f args, function_ok_in f = true -> Forall rv_ok args ->
  use rv_ok (run_entry 0%N f args).
Proof. exact (function_at_in 0%N). Qed.
Lemma invoked_in : forall j args, NativeUnrBufferReview.client_number j = true ->
  Forall rv_ok args -> body (NativeUnrHost.entered NativeKernelSourceDispatch.captured j args).
Proof.
  intros * Client All. pose proof Client as Select. unfold NativeUnrBufferReview.client_number in Select.
  destruct (NativeUnrMarks.mark_at _ _) eqn:Un; [discriminate|].
  destruct (NativeUnrMarks.table_at _ _) eqn:Free; [discriminate|].
  destruct (kernel_function j) as [f|] eqn:Found; [|discriminate].
  pose proof (proj2 (NativeUnrRun.kernel_function_entry _ _ 0 Found)) as Entry.
  cbn [NativeUnrMarks.variant] in Entry. rewrite NativeUnrCalls.same_entered.
  unfold NativeUnrRun.kernel_enter, T.function_body, T.function_program.
  rewrite Un,Free,Entry. cbn [fst snd]. rewrite Found.
  exact (function_result _ _ (client_types _ _ Client Found) All Return (fun _ R => R)).
Qed.
Lemma applied_in : forall f args, captured_lambda_at_in i f -> Forall rv_ok args ->
  body (NativeUnrHost.opened NativeKernelSourceDispatch.captured f args).
Proof.
  intros [self sc kind ps s env] args Closure All.
  inversion Closure as [? ? ? ? ? ? Out Ps Code From Funs]; subst.
  assert (Safe : safe env).
  { intros x b At. destruct b; first [exact (From _ _ At)|exact (conj (From _ _ At) (Funs _ _ At))]. }
  rewrite NativeUnrCalls.same_opened. unfold NativeUnrRun.kernel_open,T.lambda_body.
  assert (Run : use rv_ok (T.lambda_program kernel_names kernel_global kernel_layout kernel_tables marks
      (Lambda self sc kind ps s env) args)).
  { cbn [T.lambda_program]. apply params; [|exact Ps|exact All|].
    - destruct self; [apply joined; [split;[reflexivity|exact Closure]|exact Safe]|exact Safe].
    - intros ls E. apply body_result; assumption. }
  exact (Run Return (fun _ R => R)).
Qed.

Lemma buffer_member_in : forall j mk args, Forall rv_ok args ->
  use rv_ok (T.member_program kernel_layout kernel_tables marks j mk args).
Proof.
  intros * Inputs. unfold T.member_program. destruct (NativeUnrMarks.mark_role mk).
  1,2: destruct args as [|[| |] [|x tail]]; first [apply fault|apply produce;apply O.every_leaf;[reflexivity|exact I]].
  - destruct args as [|r args];[apply fault|]. apply Forall_cons_iff in Inputs as [R Rest].
    destruct (NativeUnrMarks.chosen _ _ _ _);[|apply fault].
    destruct (Pos.eqb _ _); [apply library_method;assumption|apply fault].
  - destruct args as [|r [|a [|b tail]]];try apply fault.
    apply Forall_cons_iff in Inputs as [R Rest]. exact (index _ _ _ _ R (Forall_inv Rest)).
  - destruct args as [|r [|a tail]];try apply fault.
    eapply composed;[apply into;[reflexivity|exact (Forall_inv Inputs)]|intros v V;apply produce;exact V].
Qed.
Lemma coefficient_member : forall j u args, Forall rv_ok args ->
  use rv_ok (T.table_program kernel_layout kernel_tables marks j u args).
Proof.
  intros * Inputs. unfold T.table_program. destruct u.
  - destruct args as [|r args];[apply fault|]. apply Forall_cons_iff in Inputs as [R Rest].
    destruct (NativeUnrMarks.table_entry _ _ _);[|apply fault].
    destruct (Pos.eqb _ _); [apply library_method;assumption|apply fault].
  - destruct args as [|r [|a [|b tail]]];try apply fault.
    apply Forall_cons_iff in Inputs as [R Rest]. exact (index _ _ _ _ R (Forall_inv Rest)).
  - destruct args as [|r [|a tail]];try apply fault.
    apply arrow;[apply arrow_names|exact (Forall_inv Inputs)].
  - destruct args as [|[v| |] [|a tail]]; try apply fault; destruct v; try apply fault.
    apply produce. eapply NativeUnrBufferLinks.visible_part;[|exact (node i _ (Forall_inv Inputs))].
    split; [reflexivity|eexists;reflexivity].
  - destruct args as [|[v| |] [|a tail]]; try apply fault; destruct v; try apply fault.
    apply produce. apply O.every_leaf;[reflexivity|exact (node i _ (Forall_inv Inputs))].
  - destruct args as [|[| |p] [|a tail]];try apply fault.
    eapply composed;[apply loaded;exact (Forall_inv Inputs)|intros v V;apply produce;exact V].
Qed.

End Entries.
End Capture.

Lemma launch_with : forall coefficients initial_only allow_linear watch i closure, below (next (store_at i)) (memory (store_at i)) ->
  Forall (argument i) (arguments i) ->
  permitted_call_in coefficients initial_only allow_linear watch i (symbol i) (arguments i) ->
  retained_at_in coefficients initial_only allow_linear watch i closure (launched i (symbol i)).
Proof.
  intros * Bound Inputs Entry.
  rewrite Forall_forall in Inputs.
  assert (Stored : forall p, In (RLoc p) (arguments i) \/ In (RMove p) (arguments i) ->
    exists v, fetch (memory (store_at i)) p = Some v /\ local_value i v).
  { intros p [Here|Here]; destruct (Inputs _ Here) as (owners & v & Read & Good);
      exact (ex_intro _ _ (conj (borrow_fetch _ _ _ _ Read) Good)). }
  split.
  - split; [|split; [exact Entry|exact (fun _ H _ => H)]].
    apply Forall_forall. intros [v|p|p] Here.
    + destruct (Inputs _ Here) as (owners & w & [-> _] & Good). exact Good.
    + right. exists p,[]. now rewrite app_nil_r; auto.
    + right. exists p,[]. now rewrite app_nil_r; auto.
  - split; [apply Nat.le_refl|]. split; [|constructor]. split.
    + intros a c InM New. apply Nat.leb_le in New. exfalso.
      destruct (NativeKernelReachedTokens.root_lookup a _ (in_map fst _ _ InM)) as [w Get].
      exact (proj1 (Nat.lt_nge _ _) (Bound _ _ Get) New).
    + intros q parent (p & suffix & Here & Root & Path) Read.
      destruct (Stored _ Here) as (v & Arg & Val).
      unfold fetch in Arg,Read. rewrite Root,Path in Read.
      destruct (lookup _ _) as [cl|]; [|discriminate].
      destruct (current p cl), (current q cl); try discriminate.
      rewrite path_get_app, Arg in Read. exact (local_get _ _ _ _ Read Val).
Qed.
End Locations.

Definition away := away_in false.
Definition permitted_call := permitted_call_in false.
Definition untabled_call := untabled_call_in false.
Definition scoped := scoped_in false.
Definition forward := forward_in false.
Definition Forward := Forward_in false.
Definition resident := resident_in false.
Definition relayed := relayed_in false.
Definition retained_at := retained_at_in false.
Definition enters := enters_in false.
Definition preserved_or_forwarded := preserved_or_forwarded_in false.
Definition preserved := preserved_in false.
Definition function_ok := function_ok_in false.
Definition caller_types := caller_types_in false.
Definition captured_lambda_at := captured_lambda_at_in false.
Definition function_at := function_at_in false.
Definition invoked := invoked_in false.
Definition applied := applied_in false.
Definition buffer_member := buffer_member_in false.

Definition retained := retained_at false.
Definition captured_lambda := captured_lambda_at false.

Section Begin.
Variable initial_only : bool.
Variable watch : bool.
Lemma launch : forall i closure, below (next (store_at i)) (memory (store_at i)) ->
  Forall (argument i) (arguments i) ->
  retained_at initial_only true watch i closure (launched i (symbol i)).
Proof.
  intros * Bound Inputs. refine (launch_with false initial_only true watch i closure Bound Inputs _).
  left. destruct i; unfold away_in; intros; split; intros; reflexivity.
Qed.

Lemma start_at : forall i closure, definition_call i -> owed i ->
  retained_at initial_only true watch i closure (launched i (symbol i)).
Proof. intros * Def Ow. destruct (arguments_enter i Def Ow). now apply launch. Qed.

End Begin.

Lemma start : forall watch i closure, definition_call i -> owed i ->
  retained true watch i closure (launched i (symbol i)).
Proof. exact (start_at false). Qed.

Lemma ordinary_types : forall j f, NativeUnrCheckDispatch.helper j = true \/ j = KernelEntry.entry_point ->
  kernel_function j = Some f -> function_ok false true f = true.
Proof.
  intros j f [Accept| ->];apply caller_types;[|reflexivity].
  unfold reachable_call,ordinary,checker_number,NativeUnrCheckDispatch.public. now rewrite Accept.
Qed.

Lemma guard_entry : forall i j args, NativeUnrCheckDispatch.allowed j = true ->
  permitted_call false true true i j args -> Forall (local_rv i) args ->
  scoped false true true i (captured_lambda true i) (NativeUnrHost.entered NativeKernelSourceDispatch.captured j args).
Proof.
  intros * Allowed Off Inputs. pose proof (untabled_call _ _ _ _ _ _ Off eq_refl) as Free. unfold NativeUnrCheckDispatch.allowed in Allowed.
  rewrite NativeUnrCalls.same_entered. unfold NativeUnrRun.kernel_enter,T.function_body,T.function_program.
  destruct (NativeUnrMarks.mark_at _ _) as [mk|] eqn:Is.
  - exact (buffer_member false true true i _ _ _ Inputs Return (fun _ H => H)).
  - rewrite Free in Allowed |- *.
    destruct (kernel_function _) as [f|] eqn:Found;[|exact I].
    refine (function_at false true true i _ _ _ (ordinary_types _ _ _ Found) Inputs Return (fun _ H => H)).
    apply orb_prop in Allowed as [Top|Normal]; [right|now left].
    apply Pos.eqb_eq in Top. subst j. reflexivity.
Qed.

Lemma at_guard : forall i G d, owed i -> checking i -> NativeUnrCheckDispatch.refused i ->
  led i G d -> NativeUnrCheckDispatch.accepts (snd d).
Proof.
  intros * Ow Check Stopped Run.
  destruct (led_reaches i G d (checking_ready _ Check Ow) Run) as (sigma & pi & Prefix).
  exact (NativeUnrCheckDispatch.legal _ _ (NativeUnrCheckDispatch.refused_calls i sigma pi d Ow Stopped Prefix)).
Qed.

Lemma carried_guard : forall i G d, owed i -> checking i -> NativeUnrCheckDispatch.refused i ->
  led i G d -> retained true true i (captured_lambda true i) (snd d).
Proof.
  intros * Ow Check Stopped Run. induction Run as [sigma|G d a e y Run IH Step].
  - destruct (check_inputs i Check Ow) as [Bound Inputs]. exact (launch false true i _ Bound Inputs).
  - unfold stepping,pace in Step.
    match type of Step with context [NativeUnrMachine.step ?r ?en ?op ?c ?x] =>
      destruct (NativeUnrMachine.step r en op c x) as [[ev y']|] eqn:One; [|discriminate] end.
    injection Step as <- <-.
    refine (preserved false true true _ _ _ _ _ _ _ _ IH _ One).
    { destruct i;try contradiction;[unfold checked,current_check;rewrite Stopped|];reflexivity. }
    pose proof (at_guard i G d Ow Check Stopped Run) as Allowed.
    destruct d as [tau [c K s| |]];[|exact I|exact I]. destruct c;try exact I.
    + split;[|split;[intros;reflexivity|exact (guard_entry i _ _ Allowed (proj1 (proj2 (proj1 IH))) (proj1 (proj1 IH)))]].
      destruct i;try contradiction;[unfold converting,checked,current_check;rewrite Stopped|];reflexivity.
    + exact (applied false true true i _ _ (proj1 (proj1 IH)) (proj1 (proj2 (proj1 IH)))).
Qed.

(* The existing client call graph supplies the entry number at each
   dispatch. Replay only the current step, including a return or unwind. *)
Lemma carried : forall i G d, owed i -> definition_call i -> led i G d ->
  retained true false i (captured_lambda true i) (snd d).
Proof.
  intros * Ow Def Run. induction Run as [sigma|G d a e y Run IH Step].
  - exact (start_at false false _ _ Def Ow).
  - unfold stepping,pace in Step.
    match type of Step with context [NativeUnrMachine.step ?r ?en ?op ?c ?x] =>
      destruct (NativeUnrMachine.step r en op c x) as [[ev y']|] eqn:One; [|discriminate] end.
    injection Step as <- <-.
    refine (preserved false true false _ _ _ _ _ _ _ eq_refl IH _ One).
    pose proof (NativeUnrBufferClosures.frames_from NativeUnrBufferReview.ClientRegion i Ow
      (NativeUnrTableChecking.definition_selected i Def) NativeUnrTableClientCalls.helper_body G d Run) as Frames.
    destruct d as [tau [c K s| |]]; [|exact I|exact I]. destruct c; try exact I.
    + split;[reflexivity|]. split;[intros;reflexivity|]. exact (invoked false true false i _ _ (NativeUnrTableClientCalls.local_invoke _ _ _ _ _ Frames)
        (proj1 (proj1 IH))).
    + exact (applied false true false i _ _ (proj1 (proj1 IH)) (proj1 (proj2 (proj1 IH)))).
Qed.

Lemma no_expression : forall i v p l x, local_value i v ->
  NativeUnrTableRouting.expression_load p v <> Some (l,x).
Proof.
  fix descend 2. intros i v p l x Shape Read.
  destruct v; cbn [NativeUnrTableRouting.expression_load] in Read; try discriminate.
  - destruct fields as [|[key val] fs]; try discriminate. destruct val; try discriminate.
    destruct fs as [|[f w] fs]; try discriminate. destruct w; try discriminate.
    destruct fs; [|discriminate].
    destruct (Pos.eqb c C_Expression) eqn:Eq; [|discriminate].
    apply Pos.eqb_eq in Eq. subst c. specialize (Shape _ (O.nodes_self _)). apply andb_prop in Shape as [Bad _]. discriminate.
  - destruct o; [|discriminate].
    eapply descend; [|exact Read]. eapply (local_get _ [PSome]); [|exact Shape]. reflexivity.
  - destruct good; [|discriminate].
    eapply descend; [|exact Read]. eapply (local_get _ [PSome]); [|exact Shape]. reflexivity.
Qed.

Theorem only_checks : forall i G tau cmd K s,
  owed i -> led i G (tau,Running cmd K s) ->
  forall init n R, NativeUnrTableSorted.requests_rows i init n R cmd s -> checking i.
Proof.
  intros * Ow Run init n R Demand. destruct (NativeUnrBufferDefinitions.split_call i) as [Def|Check]; [|exact Check].
  destruct cmd; cbn [NativeUnrTableSorted.requests_rows] in Demand; try contradiction; [|exact (proj1 (proj2 Demand))].
  destruct Demand as (v & l & x & ds & k1 & es & r & z & t & w & tick & own & h & stack & Read & Hit & _).
  destruct (carried _ _ _ Ow Def Run) as [[Seen _] [_ [Heap _]]].
  exact (False_rect _ (no_expression i _ _ _ _ (get_local _ _ _ _ Heap Seen Read) Hit)).
Qed.

Lemma no_rows_at : forall initial_only i cmd K s init n R, retained_at initial_only true true i (captured_lambda_at initial_only true i) (Running cmd K s) ->
  ~ NativeUnrTableSorted.requests_rows i init n R cmd s.
Proof.
  intros * Local Demand.
  destruct cmd;cbn [NativeUnrTableSorted.requests_rows] in Demand;try contradiction.
  - destruct Demand as (v & l & x & ds & k1 & es & r & z & t & w & tick & own & h & stack & Read & Hit & _).
    destruct Local as [[Seen _] [_ [Heap _]]].
    exact (no_expression i _ _ _ _ (get_local _ _ _ _ Heap Seen Read) Hit).
  - destruct Local as [[_ [Off _]] _]. pose proof (untabled_call _ _ _ _ _ _ Off eq_refl) as Free.
    destruct Demand as [Use _]. unfold NativeUnrTablePickedHost.table_member in Use.
    rewrite Free in Use. discriminate.
Qed.

Lemma no_rows : forall i cmd K s init n R, retained true true i (captured_lambda true i) (Running cmd K s) ->
  ~ NativeUnrTableSorted.requests_rows i init n R cmd s.
Proof. exact (no_rows_at false). Qed.

(* A gap or a saturated depth limit ends inside the guard. On these
   paths neither a table operation nor a copy of an Expression can be
   reached, even if an unrelated caller cell already contains one. *)
Theorem open_checks : forall i G tau cmd K s,
  owed i -> led i G (tau,Running cmd K s) ->
  forall init n R, NativeUnrTableSorted.requests_rows i init n R cmd s ->
  exists c im, i = Check c im /\ NativeKernelGuardEntry.full_depth (limits c) = false.
Proof.
  intros * Ow Run init n R Demand.
  pose proof (only_checks _ _ _ _ _ _ Ow Run _ _ _ Demand) as Valid.
  assert (Passed : ~ NativeUnrCheckDispatch.refused i).
  { intros Refusal.
    exact (no_rows _ _ _ _ _ _ _ (carried_guard i G _ Ow Valid Refusal Run) Demand). }
  destruct i as [c im| |c im|];try contradiction.
  exists c,im. split;[reflexivity|]. apply not_true_is_false. exact Passed.
Qed.
