(* A call with a particular physical heap and all its actual argument
   values. The test is independent of the evaluator fuel. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeKernelProgram NativeKernelInterface NativeKernelCheckTargets
  NativeUnrMachine NativeUnrCheckCaller NativeUnrCheckResume NativeUnrCheckMonitor.
From CppL Require NativeKernelLinearSystem NativeKernelLinearSystemMain NativeKernelCheckRefinement NativeKernelRefutes.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Lemma elsewhere : forall M j args E i xs N n P X,
  found M j args i xs N = false ->
  pure (kernel E i xs) N n P X -> pure (stopped_at M j args E i xs) N n P X.
Proof.
  intros * Off (o & (d & End) & Post). exists o. split;[|exact Post].
  exists d. intros k Le. unfold stopped_at. cbn [memory]. rewrite Off. exact (End k Le).
Qed.

Local Lemma spans : forall M p f n vs, shows M (RVal (VSpan p f n)) vs ->
  exists before after t,
    f = List.length before /\ n = List.length vs /\ fetch M p = Some (VVec t (before ++ vs ++ after)).
Proof.
  intros * [(t & Vector)|(q & start & t & before & after & Span & Prefix & Read)].
  - discriminate Vector.
  - cbn [gives] in Span. injection Span as <- <- <-. exists before,after,t. auto.
Qed.

Theorem guarded_contracts : forall M j args,
  bound_call M j args ->
  ~ (system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args)) ->
  calls_system (stopped_at M j args) /\ calls_checker (stopped_at M j args).
Proof.
  intros M j args Bound Missing. split.
  - intros E a b c d e ds Fs P L G N n Low C F Q Limits Loc Size Fit Valid.
    eapply elsewhere;[|exact (NativeKernelCheckRefinement.arithmetic_system_ok
      E a b c d e ds Fs P L G N n Low C F Q Limits Loc Size Fit Valid)].
    destruct (found M j args (linear_function "arithmetic_system"%string 0) [a;b;c;d;e] N)
      eqn:Here;[|reflexivity].
    apply found_exact in Here as (Code & Args & ->).
    change (465%positive = index j) in Code.
    destruct Bound as [[-> (pc & sp & first & facts & goal & pl & q & offset & binders & -> & _)]|[-> _]];
      [|vm_compute in Code;discriminate Code].
    injection Args as -> -> -> -> ->.
    destruct (spans _ _ _ _ _ F) as (before & rest & t & -> & -> & Read).
    destruct Loc as (Length & Types & Loc).
    destruct (spans _ _ _ _ _ Loc) as (pre & more & u & -> & -> & Window).
    exfalso. apply Missing. left. rewrite !length_map,length_rev.
    exists pc,pl,goal,ds,L,G,Fs,P,q,(List.length pre),sp,before,rest,
      (VVec t (before ++ map NativeKernelEncoding.enc_of_prop Fs ++ rest)),t.
    split;[reflexivity|]. split;[exact C|]. split;[exact Limits|]. split.
    + exists q,(List.length pre),u,pre,more. exact (conj eq_refl (conj eq_refl
        (conj Window (conj Length Types)))).
    + split;[now left|]. split;[left;reflexivity|].
      exact (conj Q (conj Valid (conj Size Fit))).
  - intros E a b c sys v cert L N n Low System Object Fit Cert Valid Limits.
    eapply elsewhere;[|exact (NativeKernelRefutes.refutes_spec
      E a b c sys v cert L N n Low System Object Fit Cert Valid Limits)].
    destruct (found M j args (certificate_function "refutes"%string 0) [a;b;c] N)
      eqn:Here;[|reflexivity].
    apply found_exact in Here as (Code & Args & ->).
    change (318%positive = index j) in Code.
    destruct Bound as [[-> _]|[-> (ps & p & pl & -> & _)]];[vm_compute in Code;discriminate Code|].
    injection Args as -> -> ->.
    exfalso. apply Missing. right.
    eexists ps,_,pl,sys,v,cert,L.
    exact (conj eq_refl (conj System (conj Object (conj Cert
      (conj (proj2 Limits) (conj Fit (conj Valid (proj1 Limits)))))))).
Qed.

From CppL Require Import NativeKernelChildCases NativeKernelSelectedGuard NativeKernelOrderedEntry
  NativeKernelRepresentation NativeKernelSoundness NativeKernelPublicStack NativeKernelAcceptance
  NativeKernelEvidence NativeKernelChecker NativeKernelCheckRefinement NativeKernelSourceDispatch
  NativeObligations NativeUnrTarget NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferDefinitions NativeUnrCheckMonitor.
From CppL Require NativeUnrAdaptive NativeUnrMarks NativeUnrRun.

From CppL Require Import NativeKernelChildCases NativeKernelCheckTargets NativeKernelCheckUnder
  NativeKernelFacts NativeKernelUndecodedRows NativeKernelCheckRefinement.

Local Lemma all_realized : forall M j args, linear (index j) = true ->
  forall E h, checked_child M j args E
    (checking_frames (NativeUnrRun.choosing_as E) (stopped_at M j args) h).
Proof.
  intros * Match E h. induction h as [|h IH].
  - intros d code xs. exact (NativeUnrRealize.realizes_diverge _ _ _ _ _ _).
  - exact (checking_step M j args Match E _ IH).
Qed.

Local Lemma start_frame : forall E external e, let h := S (native_evid_size e) in
  child_cases (checking_frames E external h) h ->
  at_zero (as_guard (checking_frames E external h)) e.
Proof.
  intros E external e h Frame ds L a l m q k d P N n Q X St G F A H I B OK Bad.
  unfold as_guard,h. cbn [checking_frames]. unfold checking_body.
  rewrite (under_from_zero type_of_ok describe_kind_holds check_under_holds E a (at_cell l) (at_cell m) q k d).
  exact (invoke_child _ _ Frame ds L [] [] (RLoc a) l m (RLoc q) (RLoc k) (RLoc d) 0 P e N n Q X
    (Nat.lt_succ_diag_r _) St G F A H I B ltac:(cbn;lia) OK Bad).
Qed.

Local Lemma check_clean : forall M j args, linear (index j) = true ->
  forall c im, owed (Check c im) ->
  forall E, let eval := NativeUnrRun.choosing_as E in let h := S (native_evid_size (evidence c)) in
  child_cases (checking_frames eval (stopped_at M j args) h) h ->
  clean M j args E (launched (Check c im) (symbol (Check c im))).
Proof.
  intros M j args Match c im Ow E eval h Frame.
  destruct (checking_ready _ (I : checking (Check c im)) Ow) as
    (Low & A & G & K & D & R1 & R2 & R3 & R4).
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  refine (entry_clean M j args Match E _ (all_realized M j args Match E h)
    (store_at (Check c im)) (arguments (Check c im)) _ _ _).
  cbn [store_at arguments]. destruct (before c) as [N n] eqn:Start.
  exact (entry_replayable type_of_ok describe_kind_holds _ eval _ _ _ _ _ (revision c) _ (evidence c)
    _ N n (start_frame _ _ _ Frame) Low R1 R2 R3 R4 A G K D).
Qed.

Theorem actual_inputs : forall c im init pi rho j args k K s,
  let i := Check c im in
  owed i -> NativeUnrAdaptive.reaches drawing reply event count (stepping i) pi (begun i init)
    (rho,Running (Invoke j args k) K s) ->
  bound_call (memory s) j args ->
  ~ ~ (system_inputs (memory s) (Invoke j args) \/ checker_inputs (memory s) (Invoke j args)).
Proof.
  intros * Ow Reached Bound Missing.
  assert (Gate : linear (index j) = true /\
    NativeUnrMarks.mark_at NativeUnrRun.kernel_marks j = None /\
    NativeUnrMarks.table_at NativeUnrRun.kernel_marks j = None).
  { destruct Bound as [[-> _]|[-> _]];vm_compute;repeat split;reflexivity. }
  destruct Gate as (Match & Plain & Free).
  destruct (guarded_contracts _ _ _ Bound Missing) as [System Checker].
  pose proof (check_clean _ _ _ Match c im Ow (replying (environment i) pi)
    (checking_children type_of_ok normalizer describe_kind_holds describe_in_context_holds
      float_row_refines_proof float_undecoded_ok int_row_refines_proof int_undecoded_ok _ _ System Checker _)) as Start.
  pose proof (reachable_clean _ _ _ i init pi _ Reached Start) as At.
  exact (not_sampled _ _ _ _ k K s Plain Free eq_refl At).
Qed.

From CppL Require NativeUnrTableSorted NativeUnrTablePickedHost NativeUnrTableBuildSystemCall
  NativeUnrTablePicks NativeUnrTableSearch NativeUnrTableAlive NativeUnrDefinitionLoads
  NativeUnrCheckReturns NativeUnrCheckSystem NativeUnrCheckDelivery NativeUnrCheckCache NativeUnrCheckSlots
  NativeUnrTableBuildSystemExit NativeUnrTableBufferFrame.
From CppL Require Import NativeUnrAdaptive NativeUnrTableLoan NativeUnrBufferHost NativeUnrKernelMembers NativeUnrTableLogic.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation runs := (walk Route.point event Route.stepP).
Local Abbreviation reached i init pi :=
  (reaches drawing reply event count (stepping i) pi (begun i init)).
Local Abbreviation kept i := (NativeUnrDefinitionLoads.retained true true i
  (NativeUnrDefinitionLoads.captured_lambda true i)).
Local Abbreviation system := NativeUnrTableBuildSystemCall.system_variant.
Local Abbreviation at_table := NativeUnrTablePickedHost.at_table.
Local Abbreviation before_table := (walk B.point event NativeUnrTablePickedHost.non_table_step).

From CppL Require NativeUnrTableExpressionFrame NativeUnrTableStable NativeUnrBufferAgreement
  NativeUnrTablePickedDivisions NativeUnrBufferClosures NativeUnrTableCheckRoot NativeUnrBufferFuel
  NativeUnrTableReceivers NativeUnrCheckLoads NativeUnrTablePathReturn.
From CppL Require Import NativeUnrBufferJoin NativeKernelLinearState.
From CppL Require NativeUnrOpaque NativeUnrRun NativeUnrRealize NativeUnrBufferEvidence.
From CppL Require Import NativeKernelObjects NativeKernelEncoding.
Local Abbreviation closing i := (NativeUnrDefinitionLoads.captured_lambda_at_in true false false i).
Local Abbreviation monitoring i := (NativeUnrDefinitionLoads.retained_at_in true false false false i (closing i)).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation outside_at := NativeUnrTableExpressionFrame.outside_at.
Local Abbreviation frame_store := NativeUnrOpaque.store_of.

From CppL Require NativeUnrBufferStack NativeUnrBufferReview
  NativeUnrBufferStoreSites NativeUnrBufferRepairShape
  NativeUnrTableBuilder NativeCxxHeapLogic.

Local Abbreviation apart_node v := (outside_at 0 v = true).
Definition apart_value := NativeUnrOpaque.every (fun v => apart_node v).
Local Abbreviation placed n := (@NativeUnrBufferClosures.in_frames
  (NativeUnrBufferReview.AfterPlacement n) (NativeUnrBufferReview.Inspect NativeUnrBufferReview.with_closures)).

Lemma apart_get : forall path v u, path_get path v = Some u ->
  apart_value v -> apart_value u.
Proof. intros. eapply NativeUnrOpaque.every_path_get; [intros;reflexivity|eassumption|assumption]. Qed.

Lemma apart_set : forall path w v u,
  path_set path w v = Some u -> apart_value w -> apart_value v -> apart_value u.
Proof.
  intros * Put A B. eapply NativeUnrOpaque.every_path_set; [intros;reflexivity| |exact Put|exact A|exact B].
  intros * SetAt Ok. destruct st; destruct v0; cbn [step_set] in SetAt; try discriminate;
    repeat match type of SetAt with
    | context [option_map _ ?r] => destruct r; cbn [option_map] in SetAt
    | context [match ?r with _ => _ end] => destruct r end;
    try discriminate; injection SetAt as <-; exact Ok.
Qed.

Lemma apart_leaf : forall w, NativeUnrBufferRepairShape.leaf w = true -> apart_value w.
Proof. destruct w;try discriminate;intros;apply NativeUnrOpaque.every_leaf;reflexivity. Qed.

Lemma apart_moved : forall v, apart_value v -> apart_value (moved_from v).
Proof.
  fix rec 1. intros [| | |c fs| |t [x|]| | | | | | | | | | | | | | |] H;
    pose proof (H _ (NativeUnrOpaque.nodes_self _)) as Root;
    cbn [moved_from option_map is_scalar]; try exact H;
    try solve [apply NativeUnrOpaque.every_leaf;reflexivity].
  1: { destruct (Pos.eqb c s_pair); [|apply NativeUnrOpaque.every_leaf;reflexivity].
    apply NativeUnrOpaque.every_obj; [exact Root|].
    assert (All : Forall (fun f => apart_value (snd f)) fs).
    { apply Forall_forall. intros f InF y Here. apply H. right. apply in_flat_map. now exists f. }
    clear H Root. induction fs as [|[f x] fs IH]; [constructor|].
    apply Forall_cons_iff in All as [X F]. constructor; [exact (rec x X)|exact (IH F)]. }
  all: intros y [<-|Sub]; [exact Root|].
  all: lazymatch type of Sub with In _ (NativeUnrOpaque.nodes (moved_from ?w)) =>
    exact (rec w (fun z Z => H z (or_intror Z)) y Sub) end.
Qed.

Lemma inherited_store : forall n s K p w k g v,
  placed n (Running (Write false p w k) K s) ->
  root p < n -> lookup (root p) (memory s) = Some (Cell g v) ->
  apart_value v -> apart_value w.
Proof.
  intros * Frame Old Prior Clean.
  assert (Get : forall q u, root p = root q -> fetch (memory s) q = Some u -> apart_value u).
  { intros q u Eq Read. unfold fetch in Read. rewrite <- Eq,Prior in Read.
    destruct (current _ _);[eapply apart_get;eassumption|discriminate]. }
  destruct (NativeUnrBufferStoreSites.classified_store _ _ _ _ _ _ _ Frame)
    as [[Bad _]|[(_ & _ & Fresh)|[(x & Read & Change)|[_ Exchange]]]];[discriminate| | |].
  - change (n <= root p) in Fresh. lia.
  - destruct (NativeUnrBufferStoreSites.nonstructural _ _ Change) as [[Leaf _]|[_ ->]].
    + exact (apart_leaf _ Leaf).
    + exact (apart_moved _ (Get _ _ eq_refl Read)).
  - destruct Exchange as [(q & x & r & Read & Flag & _)|[Flag _]].
    + unfold NativeUnrBufferStack.exchange_flag in Flag.
      destruct (is_scalar w) eqn:S.
      * exact (apart_leaf _ (NativeUnrBufferRepairShape.scalar_leaf _ S)).
      * cbn in Flag. symmetry in Flag. apply negb_false_iff,Nat.eqb_eq in Flag.
        exact (Get _ _ Flag Read).
    + symmetry in Flag. apply negb_false_iff in Flag.
      exact (apart_leaf _ (NativeUnrBufferRepairShape.scalar_leaf _ Flag)).
Qed.

Lemma inherited_course : forall n i pi d es z, via i pi d es z ->
  forall s t a g v, placed n (snd d) -> n <= count d ->
  frame_store (snd d) = Some s -> frame_store (snd z) = Some t ->
  a < n -> ~ In (EndCell a) es -> lookup a (memory t) = Some (Cell g v) ->
  exists h w, lookup a (memory s) = Some (Cell h w) /\ h <= g /\
    (h = g -> apart_value w -> apart_value v).
Proof.
  intros * Run. refine (NativeUnrCheckSlots.fixed_course n i (fun x => placed n (snd x))
    (fun w v => apart_value w -> apart_value v) (fun _ H => H)
    (fun _ _ _ Left Right H => Right (Left H)) _ _ _ _ _ _ Run).
  - intros [sigma x] ev y pick Frames Clock Step. cbn [snd] in Frames. change (n <= clock_of x) in Clock.
    unfold stepping,pace in Step. cbn [snd fst] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[e u]|] eqn:One; [|discriminate].
    injection Step as <- <-.
    refine (@NativeUnrBufferClosures.in_frames_if _ _ _ _ _ _ _ _ Frames
      (@NativeUnrBufferClosures.entry_reviewed _ _ Frames) One).
    intros v k K s ->. exact Clock.
  - intros * Frames Old Prior _ Write Obj. refine (apart_set _ _ _ _ Write _ Obj).
    exact (inherited_store _ _ _ _ _ _ _ _ Frames Old Prior Obj).
Qed.

Lemma placed_call : forall M n j args, bound_call M j args ->
  NativeUnrBufferStack.bounded (State M n) ->
  placed n (Running (Invoke j args Return) [] (State M n)).
Proof.
  intros * Bound Low. exists (NativeUnrOpaque.Ghost n [] []).
  apply NativeUnrBufferStack.running_closed.
  - split;[exact I|]. split;[eexists;reflexivity|]. split;[exact Low|intros a []].
  - destruct Bound as [[-> _]|[-> _]];split;[discriminate| |discriminate|];
      split;[discriminate| |discriminate|]; apply NativeUnrBufferReview.calling_valid;
      [reflexivity|intros;reflexivity|discriminate 2| |reflexivity|intros;reflexivity|discriminate 2|].
    all: split;[discriminate 2|intros;exact I].
Qed.

From CppL Require NativeUnrCalls.
Local Abbreviation suspend := NativeUnrTablePickedHost.under_caller.

Lemma reframe_load : forall i pi sigma j args u k K e es rest endpt here s,
  via i pi (sigma,Running (NativeUnrRun.kernel_enter j args) [] u) (es ++ rest) endpt ->
  ~ lost endpt ->
  via i pi (sigma,Running (Invoke j args k) K u) (e :: es) here ->
  frame_store (snd here) = Some s ->
  exists y, via i pi (sigma,Running (Invoke j args Return) [] u) (e::es) y /\
    frame_store (snd y) = Some s.
Proof.
  intros * Run Live Seen Heap.
  assert (Cut : forall d, via i pi d (es ++ rest) endpt ->
    exists x, via i pi d es x /\ via i pi x rest endpt).
  { clear Run Seen. induction es as [|a es IH];intros d During.
    - exists d. split;[constructor|exact During].
    - inversion During as [|? ev y ? ? Step Tail];subst.
      destruct (IH _ Tail) as (x & Before & After).
      exists x. split;[econstructor;eassumption|assumption]. }
  destruct (Cut _ Run) as (x & Before & After).
  pose proof (proj1 (NativeUnrTablePickedHost.course_interval _ _ _ _ _ After Live)) as Good.
  assert (Start : forall f F, via i pi (sigma,Running (Invoke j args f) F u)
     (Action Control :: es) (suspend f F x)).
  { intros f F. econstructor; [|exact (proj1
      (NativeUnrTablePickedHost.suspend_course _ _ _ _ _ Before Good f F))].
    unfold stepping. rewrite pace_on, NativeUnrCalls.same_entered, NativeUnrCalls.same_opened. reflexivity. }
  exists (suspend Return [] x).
  destruct (NativeUnrTablePathReturn.common_prefix _ _ _ _ _ (Start k K) _ _ Seen)
    as [(suffix & Eq & Tail)|(suffix & Eq & Tail)].
  all: assert (suffix = []) by (apply (f_equal (@List.length event)) in Eq;rewrite length_app in Eq;
    cbn [List.length] in Eq;apply length_zero_iff_nil;lia).
  all: subst suffix;rewrite app_nil_r in Eq;injection Eq as Same;subst e.
  all: inversion Tail;subst;split;[exact (Start _ _)|].
  all: destruct x as [rho [| |[| | |]]];exact Heap.
Qed.

Lemma local_apart : forall i v, NativeUnrDefinitionLoads.local_value i v -> apart_value v.
Proof.
  intros * Local u Node. specialize (Local u Node).
  destruct u;try reflexivity.
  cbn [NativeUnrDefinitionLoads.local_node] in Local. unfold NativeUnrDefinitionLoads.object_fields in Local.
  apply andb_prop in Local as [Local _].
  change ((negb (Pos.eqb c C_Expression || Pos.eqb c C_Builder) || false) = true) in Local.
  change (negb (Pos.eqb c C_Expression) = true).
  destruct (Pos.eqb _ C_Expression);[discriminate|reflexivity].
Qed.

Lemma apart_payload : forall depth v, apart_value v -> outside_at depth v = true.
Proof.
  induction depth as [|depth IH];intros v Local.
  - exact (Local _ (NativeUnrOpaque.nodes_self _)).
  - cbn [outside_at]. destruct (step_get PSome v) as [u|] eqn:Step;[|reflexivity].
    refine (IH _ (apart_get [PSome] _ _ _ Local)).
    cbn [path_get]. now rewrite Step.
Qed.

Lemma local_payload : forall i depth v, NativeUnrDefinitionLoads.local_value i v ->
  outside_at depth v = true.
Proof. intros. apply apart_payload. eapply local_apart;eassumption. Qed.

Lemma read_payload : forall path v u p l t,
  Forall (fun st => st = PSome) path -> path_get path v = Some u ->
  Route.expression_load p u = Some (l,t) -> exists depth, outside_at depth v = false.
Proof.
  intros * Parts Get Hit.
  destruct (NativeUnrCheckSlots.payload_projection _ _ _ _ _ _ Parts Get Hit) as (d & Bad & _).
  now exists d.
Qed.

(* The system report returns the original caller memory. No generation
   of a caller slot can increase and then return to its original value. *)
Lemma restored_payload : forall i pi sigma c K M n pre tau q f J s rest final G,
  let start := (sigma,Running c K (State M n)) in
  let now := (tau,Running (Load q f) J s) in
  owed i -> led i G start -> NativeUnrTablePickedHost.through_call i start pi pre now ->
  via i pi now rest final ->
  (exists d (k : rv -> command) F answer, snd final = NativeUnrTableSearch.ends k F (State M d) answer) ->
  NativeUnrDefinitionLoads.local_heap i M ->
  next (store_at i) <= root q -> root q < n ->
  (exists x y, via i pi x pre y /\ placed n (snd x) /\ n <= count x /\
    frame_store (snd x) = Some (State M n) /\ frame_store (snd y) = Some s) ->
  forall value l term, fetch (memory s) q = Some value ->
  Route.expression_load q value = Some (l,term) -> False.
Proof.
  intros * Ow Run Seen Later (d & k0 & F & answer & Eq) [Cells _] Fresh Old
    (x & y & Pre & Frames & Clock & Initial & Current) value l term Read Hit.
  unfold fetch in Read. destruct (lookup (root q) (memory s)) as [[g v]|] eqn:Here;[|discriminate].
  destruct (current _ _);[|discriminate]. cbn [contents] in Read.
  destruct (read_payload [] value value _ _ _ (Forall_nil _) eq_refl Hit) as [depth Bad].
  assert (Member : In (root q) (map fst (memory s)))
    by exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)).
  assert (Live : ~ In (EndCell (root q)) pre).
  { intro End. pose proof (NativeUnrTableStable.retired_along _ _ _ _ _ (proj1 Seen)
      G (root q) Ow Run (or_introl End)) as [_ Gone]. exact (Gone Member). }
  destruct (inherited_course n _ _ _ _ _ Pre
    (State M n) s (root q) g v Frames Clock Initial Current Old Live Here)
    as (h & prior & Lookup & First & Same).
  change (lookup (root q) M = Some (Cell h prior)) in Lookup.
  destruct (proj1 (proj2 Seen) G Run) as [H Visit].
  assert (Bound : root q < count now).
  { destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Visit)
      as (guard & (_ & _ & Low & _) & _). exact (Low _ Member). }
  assert (Keeps : ~ In (EndCell (root q)) rest).
  { intro End. pose proof (NativeUnrTableStable.retired_along _ _ _ _ _ Later
      H (root q) Ow Visit (or_introl End)) as Gone.
    assert (Present : In (root q) (map fst M))
      by exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Lookup)).
    rewrite Eq in Gone. destruct answer;exact (proj2 Gone Present). }
  assert (Back : frame_store (snd final) = Some (State M d)) by (rewrite Eq;destruct answer;reflexivity).
  destruct (NativeUnrTableExpressionFrame.expression_course depth _ _ _ _ _ Later
    H s (State M d) (root q) h prior Ow Visit eq_refl Back Bound Keeps Lookup)
    as (k & value' & Get & Second & _).
  rewrite Here in Get. injection Get as <- <-.
  pose proof (local_apart i prior (Cells _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Lookup)
    (proj2 (Nat.leb_le _ _) Fresh))) as Clear.
  pose proof (apart_get _ _ _ Read (Same ltac:(lia) Clear)) as FirstValue.
  rewrite (apart_payload depth _ FirstValue) in Bad. discriminate.
Qed.

Lemma checker_report : forall E M n ps q pl sys v cert L,
  NativeCxxLogic.below n M -> fetch M ps = Some v -> system_object sys v ->
  fetch M q = Some (enc_certificate cert) -> fetch M pl = Some (enc_limits L) ->
  system_fits sys -> fits_certificate cert -> limits_fit L ->
  exists d result, NativeUnrTablePickedDivisions.reports E (NativeUnrTableCheckRoot.refutes_call ps q pl)
    (State M n) (fun _ => True) (State M d) result.
Proof.
  intros * Low Sys Shape Cert Limit Size Valid Good.
  pose proof (NativeKernelRefutes.refutes_spec (NativeUnrRun.choosing_as E)
    (RLoc ps) (RLoc q) (RLoc pl) sys v cert L M n Low Sys Shape Size Cert Valid (conj Good Limit)) as Spec.
  destruct Spec as ([[N d] x|[N d] e| |] & (depth & Run) & Post);try contradiction.
  all: destruct Post as (Eq & _);change (N = M) in Eq;subst N;
    specialize (Run depth (le_n depth)).
  all: pose proof (NativeUnrRun.kernel_entered E depth depth 318 0%N [RLoc ps;RLoc q;RLoc pl]
    (State M n)) as Enter.
  all: change (NativeUnrRealize.reaches E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
    (kernel (NativeUnrRun.choosing_as E) 318 [RLoc ps;RLoc q;RLoc pl] depth (State M n))
    (NativeUnrTableCheckRoot.refutes_call ps q pl) (State M n)) in Enter.
  all: change (certificate_function "refutes"%string 0) with 318%positive in Run;rewrite Run in Enter.
  - exists d,(Normal x). intros k K. eapply leads_weaken;[exact (Enter k K)|intros;exact I].
  - exists d,(Thrown e). intros k K. eapply leads_weaken;[exact (Enter k K)|intros;exact I].
Qed.

Lemma source_bound : forall i init pi sigma j args k K s G,
  let c := Running (Invoke j args k) K s in
  owed i -> checking i -> reached i init pi (sigma,c) -> led i G (sigma,c) ->
  kept i c -> boundary j -> bound_call (memory s) j args.
Proof.
  intros * Ow Check Past Run Safe Hit.
  pose proof (reached_call false _ _ _ _ _ _ _ _ _ Ow Check Past Safe Hit) as Args.
  assert (Seen : NativeUnrBufferFuel.visited i c) by (exists G,sigma;exact Run).
  destruct Args as [[-> (pc & rows & first & facts & goal & pl & locals & offset & binders & ->)]|
                    [-> (q & arg & pl & ->)]].
  - left. split;[reflexivity|]. exists pc,rows,first,facts,goal,pl,locals,offset,binders.
    split;[reflexivity|]. exact (system_places _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Seen).
  - right. split;[reflexivity|]. exists q,arg,pl. split;[reflexivity|].
    exact (checker_places _ _ _ _ _ _ _ Check Ow Seen).
Qed.

Lemma local_report : forall i pi (sigma : nat -> nat) j args k K M n,
  let c := Running (Invoke j args k) K (State M n) in
  kept i c -> NativeCxxLogic.below n M ->
  system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) ->
  exists d result,
    NativeUnrTablePickedDivisions.reports (replying (environment i) pi) (Invoke j args)
      (State M n) (fun _ => True) (State M d) result /\
    (forall x, result = Normal x -> NativeUnrDefinitionLoads.local_rv i x).
Proof.
  intros i pi sigma j args k K M n c Safe Low Inputs. destruct Inputs as [SystemInputs|CheckInputs].
  - destruct SystemInputs as (pc & pl & goal & ds & limits & G & Fs & P &
      a & offset & sp & front & tail & v & t & Form & Context & Limits & Locals & Origin &
      Window & Goal & Valid & Size & Facts).
    rewrite Form.
    destruct (NativeUnrTableBuildSystemExit.arithmetic_report (replying (environment i) pi)
      M n pc pl goal ds limits G Fs P a offset sp front tail v t
      Low Context Limits Locals Origin Window Goal Valid Size Facts) as (d & result & Report & Good).
    exists d,result. split;[exact Report|]. intros x Eq.
    exact (emitted_value i ds limits G Fs P (Normal x) (Good x Eq) x eq_refl).
  - destruct CheckInputs as (ps & q & pl & sys & v & cert & L & Form & Sys & Shape & Cert & Limit & Size & Valid & Good).
    unfold c in Safe. rewrite Form in Safe |- *.
    destruct (checker_report (replying (environment i) pi) M n ps q pl sys v cert L
      Low Sys Shape Cert Limit Size Valid Good) as (d & result & Report).
    exists d,result. split;[exact Report|]. intros x Eq. subst result.
    destruct (NativeUnrTablePickedHost.invocation_body i pi 318%positive [RLoc ps;RLoc q;RLoc pl]
      (State M n) _ _ _ Report sigma Return []) as (fs & rho & _ & _ & Whole & _).
    assert (Start : monitoring i (NativeUnrTableCheckRoot.root_source ps q pl Return [] M n)).
    { destruct Safe as [[Args _] [Clock [Heap _]]].
      split.
      - split;[exact Args|]. split.
        + left. intros _ _ _. apply orb_true_iff;right;reflexivity.
        + intros r Local _. exact Local.
      - refine (conj Clock (conj Heap _)). constructor. }
    exact (proj1 (NativeUnrCheckLoads.coefficient_course _ _ _ _ _ (proj1 Whole) Start)).
Qed.

Lemma monitored_step : forall i x u e y, stable false i (snd x) ->
  stepping i u x = Some (e,y) -> stable false i (snd y) \/ arithmetic x.
Proof.
  intros * Before Pace. unfold stepping,pace in Pace.
  match type of Pace with context [NativeUnrMachine.step ?r ?en ?op ?c ?x] =>
    destruct (NativeUnrMachine.step r en op c x) as [[ev y']|] eqn:One;[|discriminate] end.
  injection Pace as <- <-.
  destruct Before as [Main|[Temp|Relay]];
    [|left;exact (resume_step false _ _ _ _ _ _ Temp One)|left;exact (relay_step false _ _ _ _ _ _ Relay One)].
  destruct (advances false true i _ _ _ _ _ Main One) as [[Ok|More]|Call];[left;now left|left;right;now right|].
  unfold arithmetic. destruct (snd x) as [c K s| |];try contradiction.
  destruct c;try contradiction. destruct Call as [_ [Hit|Temp]];[now right|left;right;now left].
Qed.

Lemma answered_call : forall i j args k K M n d result,
  kept i (Running (Invoke j args k) K (State M n)) ->
  bound_call M j args -> n <= d ->
  (forall v, result = Normal v -> NativeUnrDefinitionLoads.local_rv i v) ->
  kept i (NativeUnrTableSearch.ends k K (State M d) result).
Proof.
  intros * [[Values [_ Next]] [Clock [Heap Frames]]] Hit Time Good.
  change (next (store_at i) <= n) in Clock.
  destruct result as [v|e].
  - split.
    + apply Next;[exact (Good _ eq_refl)|]. split;[|intros;reflexivity].
      intro On. destruct (conversion_shape _ _ _ _ On) as [_ [[-> | ->] _]];
        destruct Hit as [[Bad _]|[Bad _]];discriminate.
    + exact (conj (Nat.le_trans _ _ _ Clock Time) (conj Heap Frames)).
  - exact (conj (Nat.le_trans _ _ _ Clock Time) (conj Heap Frames)).
Qed.

(* Follow the actual source policy, restarting the caller monitor at
   every completed arithmetic call. If the read is inside one of those
   calls, its verified exit puts back exactly the old caller cells. *)
Lemma no_caller_copy : forall ctx im init pi tau q f J s value l term n R,
  let i := Check ctx im in let now := (tau,Running (Load q f) J s) in
  ready i -> owed i -> NativeUnrTableSorted.requests_rows i init n R (Load q f) s ->
  fetch (memory s) q = Some value -> Route.expression_load q value = Some (l,term) ->
  next (store_at i) <= root q ->
  forall x es theta G, reached i init theta x -> led i G x -> stable false i (snd x) ->
  via i pi x es now -> root q < count x -> False.
Proof.
  intros * Ready Ow Request Get Hit Fresh x es.
  remember (List.length es) as size eqn:Length. revert x es Length.
  induction size as [size IH] using lt_wf_ind.
  intros x es Length theta G Past Led Safe Course Old.
  destruct es as [|e es].
  { inversion Course;subst. exact (stable_no_rows false i _ _ _ _ _ _ Safe Request). }
  inversion Course as [|? ev y ? ? Step Rest];subst ev.
  destruct (monitored_step i _ _ _ _ Safe Step) as [Next|Call].
  { assert (One : via i pi x [e] y) by (econstructor;[exact Step|constructor]).
    destruct (NativeUnrTableAlive.continued _ _ _ _ _ _ _ Ready Past One) as [Lt [choices At]].
    exact (IH (List.length es) ltac:(rewrite Length;cbn;lia) y es eq_refl choices _
      At (LedNext _ _ _ _ _ _ Led Step) Next Rest (Nat.lt_le_trans _ _ _ Old Lt)). }
  destruct x as [sigma [cmd K [M d]| |]];try contradiction. destruct cmd;try contradiction.
  change (boundary i0) in Call.
  pose proof (boundary_call false i i0 args k K (State M d) Safe Call) as Kept.
  pose proof (source_bound i init theta sigma i0 args k K (State M d) G Ow I Past Led Kept Call) as Bound.
  refine (actual_inputs ctx im init theta sigma i0 args k K (State M d) Ow Past Bound _).
  intro Input.
  assert (Low : NativeCxxLogic.below d M).
  { destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as (guard & (_ & _ & Below & _) & _).
    intros a cl Read. exact (Below _ (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read))). }
  destruct (local_report i pi sigma i0 args k K M d Kept Low Input) as (tick & result & Report & Good).
  destruct (NativeUnrTablePickedHost.invocation_body i pi i0 args (State M d) _ _ _ Report sigma k K)
    as (body & rho & _ & _ & Through & Body & _).
  destruct (NativeUnrTablePathReturn.common_prefix _ _ _ _ _ (proj1 Through) _ _ Course)
    as [(suffix & Cut & Tail)|(suffix & Cut & Tail)].
  - destruct (NativeUnrTableAlive.continued _ _ _ _ _ _ _ Ready Past (proj1 Through)) as [Lt [choices At]].
    destruct (proj1 (proj2 Through) G Led) as [After Visit].
    assert (Time : d <= tick) by (destruct result;exact Lt).
    refine (IH (List.length suffix) _ _ suffix eq_refl choices After At Visit
      (or_introl (answered_call i i0 args k K M d tick result Kept Bound Time Good))
      Tail (Nat.lt_le_trans _ _ _ Old Lt)).
    rewrite Length,Cut,length_app. cbn [List.length]. lia.
  - cbn [app] in Cut. injection Cut as Eff More. subst body.
    destruct (reframe_load _ _ _ _ _ _ k K _ es suffix _ _ s Body
      ltac:(intros [Bad|Bad];destruct result;discriminate) Course eq_refl) as (y0 & Trace & Now).
    refine (restored_payload i pi sigma (Invoke i0 args k) K M d (e::es) tau q f J s
      suffix _ G Ow Led (NativeUnrTablePickedHost.keep_course _ _ _ _ _ Course _) Tail _
      (proj1 (proj2 (proj2 Kept))) Fresh Old _ _ _ _ Get Hit).
    + intros [Bad|Bad];discriminate.
    + now exists tick,k,K,result.
    + destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as (guard & (_ & _ & Below & _) & _).
      eexists. exists y0. exact (conj Trace (conj (placed_call _ _ _ _ Bound Below)
        (conj (le_n d) (conj eq_refl Now)))).
Qed.

Definition entered_earlier i init es z q :=
  forall prefix x post path d,
    es = prefix ++ post -> runs (Route.initial i init) prefix x -> runs x post z ->
    reached i init path d -> P.observes i (snd x) d -> stable false i (snd d) ->
    next (store_at i) <= root q ->
    count d <= root q.

Definition caller_age i init es z :=
  exists tau q f J own h,
    let target := at_host i tau own h (Load q f) J in
    (exists site, snd (A.active (fst (snd z))) = NativeUnrTablePicks.AtClient site target) /\
    entered_earlier i init es z q.

Lemma entry_limit : forall ctx im init es R b site u tau q f K own h,
  let i := Check ctx im in let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) (Load q f) (src own h) ->
  entered_earlier i init es z q.
Proof.
  intros * Ready Ow Earlier Request.
  intros prefix x post path d Cut Start Rest Past Seen Stable Fresh.
  apply Nat.nlt_ge. intro Old.
  destruct (NativeUnrCheckLoads.route_course _ _ _ Ready Earlier x post z Rest prefix path d
    Start ltac:(now rewrite Cut,length_app) Past Seen)
    as (pi & fs & source & Through & Observed).
  assert (End : source = (tau,Running (Load q f) K (src own h))) by
    exact (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ (proj1 Observed)).
  subst source.
  pose proof Request as (value & l & term & ds & resume & more & r & w & op & a & sigma & held & mem & J &
    Read & Hit & _).
  destruct (NativeUnrTablePickedHost.prior_course _ _ _ _ Past) as [events Path].
  destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Path _ (LedFirst i init)) as [G Led].
  exact (no_caller_copy ctx im init pi tau q f K (src own h) value l term (List.length es) (fst R)
    Ready Ow Request Read Hit Fresh d fs path G Past Led Stable (proj1 Through) Old).
Qed.

Lemma copy_after_caller : forall ctx im init es R b site u tau q f K own h,
  let i := Check ctx im in let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) (Load q f) (src own h) ->
  caller_age i init es z.
Proof.
  intros * Ready Ow Earlier Request.
  exists tau,q,f,K,own,h. split;[now exists site|].
  exact (entry_limit ctx im init es R b site u tau q f K own h Ready Ow Earlier Request).
Qed.

From CppL Require NativeUnrTableCombination NativeUnrTableSumRequest NativeUnrTableFreshTerms.
Local Abbreviation routed_join := NativeUnrTableBufferFrame.routed_join.
Local Abbreviation system_cells := NativeUnrTableBuildSystemCall.system_cells.
Local Abbreviation born_with := NativeUnrTableBuilder.empty_builder.


Lemma active_store : forall i flag site tau own h cmd K digits d,
  P.observes i (A.outside flag site (at_host i tau own h cmd K),digits) d ->
  next (src own h) <= count d /\
  exists s, frame_store (snd d) = Some s /\ memory s = memory (src own h).
Proof.
  intros * Obs. split.
  - rewrite (P.on_time _ _ _ Obs), NativeUnrBufferHost.view_next.
    exact (Nat.le_add_r _ _).
  - destruct digits as [|m].
    + rewrite (NativeUnrTableReceivers.running_source i tau own h cmd K d (proj1 Obs)).
      eexists. now split.
    + destruct Obs as [_ (E & z & held & mem & op & frames & bits & Eq & End)].
      injection Eq as <- <- _ <- <- <-.
      rewrite (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ End).
      eexists. split;[reflexivity|]. rewrite NativeUnrTablePickedHost.digits_store. reflexivity.
Qed.

Lemma payload_since : forall i init es R b site u tau q f K own h,
  let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  forall prefix x post first owner k F M n j args,
  es = prefix ++ post -> runs (Route.initial i init) prefix x ->
  NativeUnrCheckDelivery.builder_born i first x post z owner k F M n j args ->
  bound_call M j args -> NativeCxxLogic.below n M ->
  exists a, NativeUnrCheckCache.cache_birth i init es z a /\
    forall v depth, n <= root q ->
     lookup (root q) (memory (src own h)) = Some (Cell 0 v) ->
     outside_at depth v = false -> a < root q.
Proof.
  intros * Ready Ow Fit Earlier. intros * Cut Prefix
    (pc & goal & pl & rows & locals & fs & mid & rho & base & J & context & limit & ps & target &
      facts & ret & v & u0 & total & d & setup & before & saved & after & suffix &
      Variant & Args & _ & Split & Start & _ & _ & _ & _ & _ & _ & Steps & [label Active] & View & Step &
      At & Here & Run & _) Bound Below.
  subst j args.
  destruct Bound as [[_ (c & r & f1 & f2 & g & l & vs & off & arity & Eq & _)]|[Bad _]];[|discriminate].
  injection Eq as Epc Rows Eg Epl Locals. subst rows locals.
  set (value := born_with context limit v u0 total).
  set (a := S (S (S (S d)))).
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ View) as Seen.
  assert (Root : a = next (src owner saved)).
  { now rewrite Seen. }
  destruct before as [[R0 mark] [[[armed st] c0 notes policy] digits]].
  cbn [snd fst A.active] in Active. subst st.
  pose proof (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Prefix Start) Steps) as Path.
  assert (Parts : es = ((prefix ++ fs) ++ setup) ++ BeginCell value :: suffix).
  { rewrite Cut,Split. now repeat rewrite app_assoc. }
  exists a. split.
  - do 5 eexists. refine (conj Parts (conj Path (conj Step (conj Run _)))).
    cbn [snd]. unfold value,born_with.
    exists armed,label,(actual i),rho,J,owner,saved. do 2 eexists. exact (conj eq_refl (conj Root eq_refl)).
  - intros val depth Low Found Bad. apply Nat.nle_gt. intro EarlierCell.
    assert (Beg : runs (Route.initial i init) (((prefix ++ fs) ++ setup) ++ [BeginCell value]) after).
    { refine (routed_join _ _ _ _ _ Path _). econstructor;[exact Step|constructor]. }
    assert (Len : List.length (((prefix ++ fs) ++ setup) ++ [BeginCell value]) +
      List.length suffix <= List.length es) by (rewrite Parts,!length_app;cbn [List.length];lia).
    destruct (NativeUnrTableAlive.live_path _ _ _ Ready Ow Earlier _ _ _ Beg [] (reply_at (actual i))
      (begun i init) (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
      (P.first _ _ _ Ow Fit)) as (psi & start & Past & Observed & _).
    destruct (NativeUnrTableSumRequest.client_state _ _ _ _ Beg _ At) as (arm & name & digits' & Loc).
    pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Here) as Heap.
    pose proof Observed as AtBuilder. rewrite Loc in AtBuilder.
    destruct (active_store _ _ _ _ _ _ _ _ _ _ AtBuilder) as (Clock & h0 & First & Raw).
    rewrite Heap in Clock,Raw.
    assert (Smaller : root q < count start).
    { exact (Nat.lt_le_trans _ _ _ (proj2 (Nat.lt_succ_r _ _) EarlierCell) Clock). }
    destruct (NativeUnrTableFreshTerms.expression_interval depth i init _ Ready Ow Earlier
      _ _ _ Run _ _ _ (root q) 0 (fun _ => True) Beg Len Past Observed Smaller)
      as (_ & st' & gen & w & Store & Get & Le & Same).
    + intros last End. rewrite (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ (proj1 End)).
      split;[|do 2 eexists;exact (conj eq_refl (conj Found Bad))].
      intros [_ NotIn]. exact (NotIn (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Found))).
    + intros. exact I.
    + rewrite First in Store. injection Store as <-. rewrite Raw in Get.
      pose proof (proj1 (Same ltac:(lia))) as Obj.
      change (lookup (root q) ((a,Cell 0 value)::(S n, Cell 0 (VSpan vs off arity))::
        (n,Cell 0 (VSpan r f1 f2))::M) = Some (Cell gen w)) in Get.
      cbn [lookup] in Get.
      destruct (Nat.eqb (root q) a) eqn:EqualA;[|destruct (Nat.eqb (root q) (S n)) eqn:T;
        [|destruct (Nat.eqb (root q) n) eqn:U]].
      1-3: injection Get as E1 E2;subst w;destruct depth;discriminate Obj.
      exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ (Below _ _ Get) Low)).
Qed.

(* A coefficient checker returns to its actual continuation before any
   expression-copy demand. The translation reaches its declaration or
   the observed guard prefix already includes a constructor call. *)
Definition pending_load_at i init es z prefix :=
  exists e post previous flag s path picks held mem j args k J,
    let call := Invoke j args k in let first := at_host i picks held mem call J in
    let x := (previous,(A.outside flag s first,0)) in
    let now := (picks,Running call J (src held mem)) in let M := memory (src held mem) in
    es = prefix ++ e :: post /\ runs (Route.initial i init) prefix x /\ runs x (e :: post) z /\
    reached i init path now /\ B.observes i first now /\ kept i (snd now) /\
    boundary j /\ bound_call M j args /\
    ((j = system /\ flag = false /\ before_table (B.initial i init) prefix first) \/
     ordinary_translation i init es z now (S (List.length post))) /\
    system_inputs M (Invoke j args) /\
    NativeUnrCheckDelivery.classified_at_load i init es z prefix x (e :: post) picks held mem j args k J /\
    (forall fs mid suffix rho out d result,
      let final := NativeUnrTablePickedHost.response_point (actual i) rho held out k J result 0 in
      let source := (rho,NativeUnrTableSearch.ends k J (State M d) result) in
      e :: post = fs ++ suffix -> runs x fs mid -> runs mid suffix z ->
      (exists old, snd (A.active (fst (snd mid))) = NativeUnrTablePicks.AtClient old final) ->
      B.client_at i final source -> next (src held mem) < d ->
      (forall v, result = Normal v -> NativeUnrDefinitionLoads.local_rv i v) ->
      (j = system -> exists pc pl goal ds limits G Fs P,
        system_data M (Invoke j args) pc pl goal ds limits G Fs P /\
        System.emitted_result ds limits G Fs P result) -> False).

Definition pending_load i init es z :=
  exists prefix, pending_load_at i init es z prefix.

Definition after_declaration i init es z :=
  exists tau q f K own h a,
    let target := at_host i tau own h (Load q f) K in
    (exists site, snd (A.active (fst (snd z))) = NativeUnrTablePicks.AtClient site target) /\
    NativeUnrCheckCache.cache_birth i init es z a /\
    forall v, next (store_at i) <= root q ->
      Forall (fun st => st = PSome) (NativeCxxValue.path q) ->
      lookup (root q) (memory (src own h)) = Some (Cell 0 v) -> a < root q.

Definition entry_heap i init es z (first : B.point) :=
  forall rho held mem j args k K, first = at_host i rho held mem (Invoke j args k) K ->
  let d := next (src held mem) in
  NativeCxxLogic.below d (memory (src held mem)) /\
  bound_call (memory (src held mem)) j args /\
  forall q, entered_earlier i init es z q -> next (store_at i) <= root q -> d <= root q.

Lemma observed_below : forall i rho held mem cmd K,
  owed i -> B.observes i (at_host i rho held mem cmd K) (rho,Running cmd K (src held mem)) ->
  NativeCxxLogic.below (next (src held mem)) (memory (src held mem)).
Proof.
  intros * Ow (_ & _ & _ & _ & G & Led & _).
  destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as (guard & (_ & _ & Low & _) & _).
  intros a cl Read. exact (Low _ (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read))).
Qed.

Lemma entering_heap : forall i init es z prefix x post path rho held mem j args k K,
  let cmd := Invoke j args k in
  let first := at_host i rho held mem cmd K in
  let now := (rho,Running cmd K (src held mem)) in
  owed i -> es = prefix ++ post -> runs (Route.initial i init) prefix x -> runs x post z ->
  reached i init path now -> B.observes i first now -> P.observes i (snd x) now ->
  stable false i (snd now) -> bound_call (memory (src held mem)) j args ->
  entry_heap i init es z first.
Proof.
  intros * Ow Cut Before After Past Seen Obs Safe Bound sigma owner h m xs cont J Eq.
  unfold first,cmd in Eq. injection Eq as <- <- <- <- <- <- <-.
  split;[exact (observed_below i rho held mem cmd K Ow Seen)|].
  split;[exact Bound|]. intros q Age Fresh. exact (Age prefix x post path now Cut Before After Past Obs Safe Fresh).
Qed.

Lemma copy_after_builder : forall ctx im init es R b site u tau q f K own h,
  let i := Check ctx im in let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) (Load q f) (src own h) ->
  pending_load i init es z -> after_declaration i init es z.
Proof.
  intros * Ready Ow Fit Earlier Request
    (prefix & e & post & prev & flag & s & path & picks & held & mem & j & args & k & J &
     Cut & Before & After & Past & Seen & Safe & _ & Bound & _ & _ & [_ Born] & _).
pose proof (observed_below i picks held mem (Invoke j args k) J Ow Seen) as Below.

  destruct (payload_since i init es R b site u tau q f K own h Ready Ow Fit Earlier
    _ _ _ _ _ _ _ _ _ _ _ Cut Before Born Bound Below) as (a & Birth & Limit).
  exists tau,q,f,K,own,h,a. split;[now exists site|]. split;[exact Birth|].
  intros v Fresh Auto Found.
  assert (New : next (src held mem) <= root q).
  { exact (entry_limit ctx im init es R b site u tau q f K own h Ready Ow Earlier Request
      _ _ _ path _ Cut Before After Past (conj Seen (conj eq_refl eq_refl)) (or_introl Safe) Fresh). }
  destruct Request as (value & l & term & ds & resume & more & r & w & op & addr & sigma & owner & M & F &
    Read & Hit & _).
  unfold fetch in Read. rewrite Found in Read. destruct (current _ _);[|discriminate].
  destruct (read_payload _ _ _ _ _ _ Auto Read Hit) as [depth Bad].
  exact (Limit v depth New Found Bad).
Qed.

Lemma request_inputs_since : forall floor ctx im init es R b site u tau cmd K own h,
  let i := Check ctx im in let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
  (forall q f, cmd = Load q f -> forall start, floor <= List.length start -> ~ pending_load_at i init es z start) ->
  forall prefix e post previous flag s path picks held mem j args k J,
  let call := Invoke j args k in let first := at_host i picks held mem call J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running call J (src held mem)) in let M := memory (src held mem) in
  floor <= List.length prefix -> es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
  reached i init path now -> B.observes i first now -> kept i (snd now) ->
  boundary j -> bound_call M j args ->
  ((j = system /\ flag = false /\ before_table (B.initial i init) prefix first) \/
    returned_translation i init es z (S (List.length post))) ->
  (at_table p = true -> system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) -> False) ->
  False.
Proof.
  intros * Ready Ow Fit Earlier Request Missing.
  assert (Stop : forall len prefix e post previous flag s path picks held mem j args k J,
    let call := Invoke j args k in let first := at_host i picks held mem call J in
    let x := (previous,(A.outside flag s first,0)) in
    let now := (picks,Running call J (src held mem)) in let M := memory (src held mem) in
    List.length post = len -> floor <= List.length prefix ->
    es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
    reached i init path now -> B.observes i first now -> kept i (snd now) ->
    boundary j -> bound_call M j args ->
    ((j = system /\ flag = false /\ before_table (B.initial i init) prefix first) \/
      returned_translation i init es z (S (List.length post))) ->
    (at_table p = true -> system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) -> False) ->
    False).
  { intro len. induction len as [len IH] using lt_wf_ind.
    intros * Size Since Cut Start Rest Past Seen Safe Hit Bound Gate Resume.
    refine (actual_inputs ctx im init path picks j args k J (src held mem) Ow Past Bound _).
    intro Inputs.
    assert (Read : exists q f, cmd = Load q f).
    { destruct cmd;cbn [NativeUnrTableSorted.requests_rows] in Request;try contradiction.
      - do 2 eexists;reflexivity.
      - exact (False_rect _ (Resume (proj1 Request) Inputs)). }
    destruct Read as (q & f & Is).
    destruct Inputs as [SystemInputs|Checker].
    2: { destruct Checker as (ps & cert & pl & sys & v & code & limits & At & ReadSys & Shape &
           ReadCert & ReadLimits & SizeOK & Valid & Good).
         apply (f_equal (fun c => c Return)) in At.
         unfold NativeUnrTableCheckRoot.refutes_call in At. injection At as -> ->.
         destruct Gate as [[Id _]|Previous];[discriminate Id|].
         subst cmd.
         destruct (NativeUnrCheckReturns.checker_before_read i init es R b site u tau q f K own h
           Ready Ow Fit Earlier Request prefix e post previous flag s picks held mem k J ps cert pl
           sys v code limits Cut Start Rest Seen Safe ReadSys Shape ReadCert ReadLimits
           SizeOK Valid Good)
           as (pre & act & tail & r & arm & st & theta & t & own' & s' & id & rs & cont & F &
             Step & Run & Rem & Past' & Seen' & Safe' & Hit' & Short).
         refine (IH (List.length tail) ltac:(now rewrite <- Size)
           pre act tail r arm st theta t own' s' id rs cont F eq_refl _ Step Run Rem Past' Seen' Safe' Hit' _
           (or_intror (translation_before _ _ _ _ _ _ (Nat.le_trans _ _ _ Short (Nat.le_succ_diag_r _)) Previous)) _).
         - pose proof (f_equal (@List.length event) (eq_trans (eq_sym Cut) Step)) as Sizes.
           rewrite !length_app in Sizes. cbn [List.length] in Sizes. lia.
         - exact (entered_call i init theta t own' s' id rs cont F Ow I Past' Seen' Safe' Hit').
         - discriminate. }
    assert (Unanswered : forall fs mid suffix rho out d result,
      let final := NativeUnrTablePickedHost.response_point (actual i) rho held out k J result 0 in
      let source := (rho,NativeUnrTableSearch.ends k J (State M d) result) in
      e :: post = fs ++ suffix -> runs x fs mid -> runs mid suffix z ->
      (exists old, snd (A.active (fst (snd mid))) = NativeUnrTablePicks.AtClient old final) ->
      B.client_at i final source -> next (src held mem) < d ->
      (forall v, result = Normal v -> NativeUnrDefinitionLoads.local_rv i v) ->
      (j = system -> exists pc pl goal ds limits G Fs P,
        system_data M (Invoke j args) pc pl goal ds limits G Fs P /\
        System.emitted_result ds limits G Fs P result) -> False).
    { intros * Split Body Tail At View Later Local Emit.
      assert (Free : NativeUnrDefinitionLoads.converting true true i j args <> true).
      { intro Convert. destruct (conversion_shape _ _ _ _ Convert) as [_ [[-> | ->] _]];
          destruct Bound as [[Id _]|[Id _]];discriminate Id. }
      destruct (after_reply_with_suffix i init es R b site u tau cmd K own h Ready Ow Fit Earlier Request
        prefix e post previous flag s path picks held mem j args k J Cut Start Past Seen Safe
        fs mid suffix rho out d result Split Body Tail At View Later
        ltac:(intros v Eq;split;[exact (Local v Eq)|contradiction]))
        as [Less (pre & act & tail & r & arm & st & theta & t & own' & s' & id & rs & cont & F &
          Step & Run & Rem & Past' & Seen' & Safe' & Hit' & Short)].
      assert (Previous : returned_translation i init es z (List.length suffix)).
      { destruct Gate as [[Id _]|EarlierCall].
        2: exact (translation_before _ _ _ _ _ _ (Nat.le_trans _ _ _ Less (Nat.le_succ_diag_r _)) EarlierCall).
        specialize (Emit Id). subst j.
        exists prefix,fs,mid,suffix,previous,flag,s,path,picks,held,mem,args,k,J,rho,out,d,result.
        split;[now rewrite Cut,Split|].
        exact (conj Start (conj Body (conj Tail (conj Past (conj Seen (conj At (conj View
          (conj Later (conj (Nat.le_refl _) Emit))))))))). }
      refine (IH (List.length tail) ltac:(rewrite <- Size; exact (Nat.lt_le_trans _ _ _ Short Less))
        pre act tail r arm st theta t own' s' id rs cont F eq_refl _ Step Run Rem Past' Seen' Safe' Hit' _
        (or_intror (translation_before _ _ _ _ _ _ Short Previous)) _).
      - pose proof (f_equal (@List.length event) (eq_trans (eq_sym Cut) Step)) as Sizes.
        rewrite !length_app in Sizes. cbn [List.length] in Sizes. lia.
      - exact (entered_call i init theta t own' s' id rs cont F Ow I Past' Seen' Safe' Hit').
      - unfold p. rewrite Is. discriminate. }
    apply (Missing q f Is prefix Since).
    exists e,post,previous,flag,s,path,picks,held,mem,j,args,k,J.
    refine (conj Cut (conj Start (conj Rest (conj Past (conj Seen (conj Safe (conj Hit
      (conj Bound (conj _ (conj SystemInputs (conj _ Unanswered))))))))))).
    { destruct Gate as [First|EarlierReturn];[now left|right].
      destruct SystemInputs as (pc & pl & goal & ds & limits & G & Fs & P &
        a & n & sp & front & tail & v & t & Form & _).
      pose proof (f_equal (fun invoke => invoke k) Form) as Eq.
      unfold NativeUnrTableBuildSystemCall.system_call in Eq. injection Eq as -> _.
      exact (NativeUnrCheckDelivery.ordinary_before_system i init es z Ready Ow Fit Earlier
        prefix (e::post) previous flag s picks held mem args k J Cut Start EarlierReturn). }
    subst cmd.
    destruct Request as (value & l & term & ds' & next & trace & r & w & t' & u' & rho' & held' & mem' & F' &
      Get & Demand & Ask & _).
    destruct SystemInputs as (pc & pl & goal & ds & limits & G & Fs & P & Input).
    pose proof Input as (a & n & sp & before & rest & v & t & Form & Context & Limits & Locals & Origin &
      Window & Goal & Valid & SizeOK & Facts).
    pose proof (f_equal (fun invoke => invoke k) Form) as Eq.
    unfold NativeUnrTableBuildSystemCall.system_call in Eq. injection Eq as -> ->.
    destruct (NativeUnrCheckSystem.member_read i init Ready Ow Fit x (e::post) z tau own h q f K value l term
      Rest (ex_intro _ site eq_refl) Get Demand path picks held mem k J pc pl goal ds limits G Fs P
      a n sp before rest v t (ex_intro _ s eq_refl) Past Seen Safe Context Limits Locals Origin
      Window Goal Valid SizeOK Facts)
      as [Active|(fs & mid & suffix & rho & out & d & result & Split & Body & Tail & At & View & Later & Good)].
    - refine (NativeUnrCheckDelivery.classify_charge i init es z prefix x (e::post)
        picks held mem system _ k J tau own h q f K value l term ds' next
        Get Demand Ask (ex_intro _ site eq_refl) _ _).
      { intros pc0 goal0 pl0 rows locals handler ret builder cl answer tick rho0 saved
          events mid tail leave frames L final Args ReturnTo Handles Only Late Split Body Remaining
          Arrived AtEnd.
        injection Args as <- <- <- <- <-.
        set (caller := NativeUnrTableBuildSystemCall.system_call pc
          (VSpan sp (List.length before) (List.length Fs)) goal pl (VSpan a n (List.length G)) k).
        assert (Client : B.client_at i (at_host i picks held mem caller J)
          (picks,Running caller J (src held mem))).
        { destruct Seen as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
        assert (Len : List.length prefix + List.length events <= List.length es).
        { rewrite Cut,Split,!length_app. lia. }
        destruct (NativeUnrCheckDelivery.routed_system_exit i init _ Ready Earlier
          prefix previous flag s picks held mem caller J path events mid rho0 saved ret frames L tick answer
          Len Start Past Seen Body Arrived AtEnd) as (plan & pre & Path).
        pose proof (NativeUnrTableBuildSystemExit.scoped_system i picks held mem k J M
          (NativeCxxValue.next (src held mem)) pc pl goal ds limits G Fs P a n sp before rest v t
          builder ret handler plan pre rho0 cl tick answer Ow Client Context Limits Locals Origin
          Window Goal Valid SizeOK Facts ReturnTo Handles Path
          ltac:(destruct answer;[exact I|exact (Only _ eq_refl)])) as Good.
        destruct (NativeUnrCheckSystem.builder_exit_before_load i z k J M (NativeCxxValue.next (src held mem))
          (VSpan sp (List.length before) (List.length Fs)) (VSpan a n (List.length G)) tick
          handler ret builder cl answer ltac:(exists tau,own,h,q,f,K;now exists site)
          ReturnTo Handles Only mid tail rho0 held saved Remaining
          ltac:(destruct answer;exact Arrived) ltac:(destruct answer;exact AtEnd))
          as (part & last & suffix & live & SplitAt & Further & Tail & There & Image).
        refine (Unanswered (events ++ part) last suffix rho0 live tick answer _
          (NativeUnrTableBufferFrame.routed_join _ _ _ _ _ Body Further) Tail
          ltac:(destruct answer;exact There) ltac:(destruct answer;exact Image)
          Late (emitted_value _ _ _ _ _ _ _ Good) _).
        - now rewrite Split,SplitAt,app_assoc.
        - intros _. exists pc,pl,goal,ds,limits,G,Fs,P. exact (conj Input Good). }
      refine (NativeUnrCheckDelivery.classify_copy i init es z prefix x (e::post)
        picks held mem system _ k J flag s eq_refl Rest (at_host i tau own h (Load q f) K) (ex_intro _ site eq_refl) eq_refl Active _).
      refine (NativeUnrCheckDelivery.last_delivery i init es z Ready Ow Fit Earlier prefix (e::post)
        previous flag s picks held mem k J pc pl goal ds limits G Fs P _ Cut Start Rest Input
        (at_host i tau own h (Load q f) K) (ex_intro _ site eq_refl) _).
      intros * Split Body Tail At View Later Good.
      refine (Unanswered _ _ _ _ _ _ _ Split Body Tail At View Later (emitted_value _ _ _ _ _ _ _ Good) _).
      intros _. exists pc,pl,goal,ds,limits,G,Fs,P. exact (conj Input Good).
    - exfalso. refine (Unanswered fs mid suffix rho out d result Split Body Tail At View Later
        (emitted_value _ _ _ _ _ _ _ Good) _).
      intros _. exists pc,pl,goal,ds,limits,G,Fs,P. exact (conj Input Good). }
  intros * Since Cut Start Rest Past Seen Safe Hit Bound Gate Resume.
  exact (Stop _ prefix e post previous flag s path picks held mem j args k J
    eq_refl Since Cut Start Rest Past Seen Safe Hit Bound Gate Resume).
Qed.

Theorem request_inputs : forall ctx im init es R b site u tau cmd K own h,
  let i := Check ctx im in let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
  (forall q f, cmd = Load q f -> ~ pending_load i init es z) ->
  forall prefix e post previous flag s path picks held mem j args k J,
  let call := Invoke j args k in let first := at_host i picks held mem call J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running call J (src held mem)) in let M := memory (src held mem) in
  es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
  reached i init path now -> B.observes i first now -> kept i (snd now) ->
  boundary j -> bound_call M j args ->
  ((j = system /\ flag = false /\ before_table (B.initial i init) prefix first) \/
    (at_table p = true /\ returned_translation i init es z (S (List.length post)))) ->
  (at_table p = true -> system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) -> False) ->
  False.
Proof.
  intros * Ready Ow Fit Earlier Request Missing. intros * Cut Start Rest Past Seen Safe Hit Bound Gate Resume.
  refine (request_inputs_since 0 ctx im init es R b site u tau cmd K own h Ready Ow Fit Earlier Request _
    prefix e post previous flag s path picks held mem j args k J (Nat.le_0_l _) Cut Start Rest Past Seen Safe
    Hit Bound _ Resume).
  - intros q f Eq pre _ Pending. apply (Missing q f Eq). now exists pre.
  - destruct Gate as [First|[_ Prior]];[now left|now right].
Qed.

From CppL Require NativeUnrTableBuildPoly NativeUnrTableBuildPrefixKey NativeUnrTableRequests
  NativeUnrTableBuildBoundary NativeUnrTableSubtractText.

From CppL Require NativeUnrTableFactorSave NativeUnrTableCacheMiss NativeUnrTablePathValue
  NativeUnrTablePathGuard NativeKernelLinearMembers Linear.

From CppL Require NativeUnrTableBuildTruth NativeUnrTableRegistrationInput NativeUnrTableCompared
  NativeKernelLinearConstraints NativeKernelLinearSteps NativeKernelOrderedTableInsert NativeUnrTableBirth.

Lemma prepared_after_load : forall i a own n F M ys x reject passed ds limits G level St c,
  NativeUnrTableBuildBoundary.next_operand_after (actual i) a F M reject passed ->
  NativeKernelLinear.builder_at M a ds limits G level St -> NativeCxxLogic.below c M ->
  NativeUnrTableFactorSave.released_into NativeUnrTableFactorSave.after_payment i a own n F M
    (NativeUnrTableLogic.Normal (NativeUnrTableSubtractText.successful ys x)).
Proof.
  intros * Take Builder Below f w sign t k K L Low Time Stack Cells rho saved.
  pose proof (Take n f w sign t k K L Stack Cells) as Next.
  rewrite Cells in Builder,Below.
  assert (Last : a < NativeUnrTableBuildPrefixKey.key_cell t f).
  { unfold NativeUnrTableBuildPrefixKey.key_cell,NativeUnrTableCompared.after. destruct (owns_storage _);lia. }
  unfold NativeUnrTableBuildPrefixKey.prepared_memory,NativeUnrTableBuildPrefixKey.norm_memory,
    NativeUnrTableRegistrationInput.frame_at in Builder,Below.
  cbn [memory next born] in Builder,Below.
  do 3 (apply NativeKernelLinearConstraints.builder_at_pop in Builder;[|lia]).
  do 3 (apply NativeKernelOrderedTableInsert.below_tail in Below).
  destruct (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder) as (cell & Same).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  specialize (Next cell c ys x fields). rewrite <- Same in Next.
  destruct (Next Below Obj) as
    [(term & ty & ret & v & width & signed & _ & _ & _ & _ & _ & _ & _ & _ & (cb & Step) & _)|
      (bit & ret & _ & (p & b & d & ->) & _)].
  - change (NativeUnrTableFactorSave.after_payment
      (at_host i rho own saved (k (NativeUnrTableSubtractText.successful ys x)) K)).
    rewrite Step. exact I.
  - exact I.
Qed.

From CppL Require NativeUnrTablePathBorrow NativeUnrTablePathState NativeUnrTablePathRecurse
  NativeUnrTablePathProduct NativeUnrTableBuildMonomials NativeCxxHeapLogic NativeKernelLinearValueModel.

Definition entered_factor i x es z owner a term ty n f key K M d w sign poly fs ds limits G St :=
  let env := NativeUnrTableBuildPrefixKey.prepared_env a term ty n f key in
  let ret := NativeUnrTableBuildPrefixKey.prepared_exit n in
  let cb := NativeUnrTableBuildMonomials.factor_callback env ret d w 0
    (NativeUnrTableBuildMonomials.first_route poly d) in
  let q := NativeUnrTablePathState.factor_slot (NativeUnrTablePathValue.item_at d 0 0) in
  let J := NativeUnrTableBuildPoly.expression_stack d K in
  let L := NativeUnrTableBuildPoly.expression_cells M d w sign poly 0 [] 0 in
  let cmd := NativeUnrTablePathBorrow.borrow_call a ty q cb in
  exists steps picks out clock node suffix P rest render front saved mid tail,
    let start := at_host i picks owner out cmd J in
    let N := memory (NativeUnrTableRegistrationInput.frame_at a P clock true) in
    let F := NativeUnrTableRegistrationInput.division_stack clock cb J in
    let call := NativeUnrTablePathRecurse.call_render ty q render in
    let reach := at_host i picks owner saved call F in
    S (S d) <= clock /\ es = steps ++ suffix /\ runs x steps node /\ runs node suffix z /\
    NativeUnrTableRequests.at_client node start /\
    B.client_at i start (picks,Running cmd J (State L clock)) /\
    kernel_function 443 = Some (NativeUnrTablePathRecurse.variable_method
      (NativeCxxSyntax.SSeq NativeUnrTablePathRecurse.find_stmt rest)) /\
    NativeUnrTablePathRecurse.variable_key a (NativeUnrTablePathBorrow.borrowed ty q) clock
      (NativeCxxSyntax.SSeq NativeUnrTablePathRecurse.find_stmt rest) = call /\
    a < clock /\ NativeUnrTableRegistrationInput.took_level a L (Nat.pred fuel_bound) P /\
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred (Nat.pred fuel_bound)) St /\
    fetch N ty = Some (NativeUnrTableArguments.type_value w sign) /\
    fetch N q = Some (NativeUnrTablePathProduct.factor_vector fs) /\
    fs <> [] /\ fits_size (List.length fs) /\ every NativeKernelTrees.term_fits fs /\
    suffix = front ++ tail /\ runs node front mid /\ runs mid tail z /\
    before_table start front reach /\ NativeUnrTableRequests.at_client mid reach /\
    B.client_at i reach (picks,Running call F (State N (S (S clock)))) /\
    NativeUnrCheckDelivery.no_unwind_at i mid tail z.

Lemma first_factor_at_load : forall i x es z owner a term ty n f key K M d w sign v ds limits G St
    rho live fs cf ms,
  let poly := Normalize.read w sign v in
  NativeUnrTableFactorSave.quiet_to z ->
  NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) St ->
  fetch M ty = Some (NativeUnrTableArguments.type_value w sign) -> root ty <> a ->
  a < d -> root ty < d -> NativeKernelLinear.polynomial_fits w sign poly ->
  NativeUnrCheckDelivery.entered_operand i x es z rho owner live a term ty n f key K M d w sign poly ->
  fst poly = (fs,cf)::ms ->
  entered_factor i x es z owner a term ty n f key K M d w sign poly fs ds limits G St.
Proof.
  intros * Quiet Builder Ty Away Low Old Size
    (steps & picks & out & clock & node & suffix & Late & Part & Head & Tail & On & _ & At & Safe) Items.
  unfold NativeUnrTableExpressionFrame.next_operand in On,At.
  unfold NativeUnrTableExpressionFrame.operand_cells in At.
  rewrite Items in On,At.
  set (env := NativeUnrTableBuildPrefixKey.prepared_env a term ty n f key) in *.
  set (ret := NativeUnrTableBuildPrefixKey.prepared_exit n) in *.
  set (cb := NativeUnrTableBuildMonomials.factor_callback env ret d w 0
    (NativeUnrTableBuildMonomials.first_route poly d)) in *.
  set (q := NativeUnrTablePathState.factor_slot (NativeUnrTablePathValue.item_at d 0 0)) in *.
  set (J := NativeUnrTableBuildPoly.expression_stack d K) in *.
  set (L := NativeUnrTableBuildPoly.expression_cells M d w sign poly 0 [] 0) in *.
  assert (Frame : NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) St).
  { unfold L,NativeUnrTableBuildPoly.expression_cells.
    do 2 (apply NativeUnrTablePathGuard.builder_above;[|lia]). exact Builder. }
  assert (TypeAt : fetch L ty = Some (NativeUnrTableArguments.type_value w sign)).
  { unfold L,NativeUnrTableBuildPoly.expression_cells.
    rewrite !NativeCxxLogic.fetch_there by lia. exact Ty. }
  assert (Look : lookup d L = Some (Cell 0 (NativeUnrTablePathValue.read_object w sign poly))).
  { unfold L,NativeUnrTableBuildPoly.expression_cells.
    rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Pos : nth_error (fst poly) 0 = Some (fs,cf)) by now rewrite Items.
  pose proof (NativeUnrTablePathValue.read_item _ _ _ _ _ _ _ _ Look Pos) as Mono.
  assert (Arg : fetch L q = Some (NativeUnrTablePathProduct.factor_vector fs))
    by (eapply NativeCxxLogic.fetch_member;[exact Mono|reflexivity]).
  assert (Nonempty : fs <> []).
  { apply (NativeKernelLinearValueModel.read_monomial w sign v fs cf). fold poly. rewrite Items. now left. }
  destruct (NativeKernelObjects.every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Size))) Pos) as (Count & Good & _).
  destruct (NativeUnrTableFactorSave.factor_render_quiet i picks owner out cb J L clock a ty q w sign fs ds
    limits G (Nat.pred (Nat.pred fuel_bound)) St At Frame TypeAt Away Arg
    ltac:(change (d <> a);lia) ltac:(discriminate)) as (P & rest & render & front & saved &
      Site & Call & Age & Debit & _ & New & TypeHere & Get & Free & Walk & View & _).
  destruct (Quiet _ _ _ _ _ Walk Free I Tail On) as (mid & after & Split & Start & Remain & Here).
  exists steps,picks,out,clock,node,suffix,P,rest,render,front,saved,mid,after.
  exact (conj Late (conj Part (conj Head (conj Tail (conj On (conj At (conj Site (conj Call
    (conj Age (conj Debit (conj New (conj TypeHere (conj Get (conj Nonempty (conj Count (conj Good
    (conj Split (conj Start (conj Remain (conj Walk (conj Here (conj View
      (NativeUnrCheckDelivery.unwind_suffix _ _ _ _ _ _ _ Safe Split Start))))))))))))))))))))))).
Qed.

Definition literal_continuation i init es z a start ds limits G St w sign v x
    (reject : cell -> nat -> config -> Prop)
    (passed : cell -> nat -> NativeCxxLogic.heap -> config -> Prop)
    k K R pre (_ : nat -> nat) c :=
  NativeUnrTableCacheMiss.through_calls i init start pre (NativeUnrTableFactorSave.cache_put a) /\
  NativeUnrTableFactorSave.recorded_cache i init es z a R pre /\
  NativeKernelLinear.builder_at R a ds limits G fuel_bound (Linear.with_value St w sign v (Linear.enone x)) /\
  exists cl, NativeUnrTableBuildBoundary.after_operand_value (actual i) a k K R c [] x (reject cl) reject passed.

From CppL Require NativeUnrTableSave.

Definition insertion_frame i node a M d :=
  exists rho owner h cmd K N c w sign poly x,
    let target := at_host i rho owner h cmd K in
    let base := NativeUnrTableBuildPoly.expression_cells M d w sign poly 0 [] x in
    NativeUnrTableRequests.at_client node target /\
    B.client_at i target (rho,Running cmd K (State N c)) /\
    NativeUnrTableBuildBoundary.prior_expression a base N /\
    exists fields, fetch N (at_cell a) = Some (VObj C_Builder fields).

Lemma indexed_frame : forall a M b c clock w sign u r P Q,
  let N := (b,Cell 0 (enc_typed w sign u))::memory (NativeUnrTableRegistrationInput.frame_at a P clock true) in
  let L := NativeUnrTablePathMove.new_local N (S c) [] in
  NativeUnrTableRegistrationInput.took_level a M r P ->
  assign true L (NativeUnrTableDepth.variables_at a)
    (NativeUnrTableDepth.appended [] (NativeUnrTableDepth.variable_fields w sign u)) = Some Q ->
  forall j, NativeUnrTableBuildBoundary.prior_expression a M ((j,Cell 0 (enc_of_term u))::Q).
Proof.
  intros * Took Add j i g v loc l flag Other Get Shape.
  cbn [lookup] in Get. destruct (Nat.eqb i j).
  { injection Get as _ <-. unfold enc_of_term,enc_term in Shape.
    destruct (enc_term_node (native_of_term u));discriminate Shape. }
  destruct (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Add) as [cell ->].
  rewrite NativeCxxHeapLogic.lookup_update_other in Get by exact Other.
  unfold L,N,NativeUnrTablePathMove.new_local,NativeUnrTableRegistrationInput.frame_at in Get.
  cbn [memory born next lookup] in Get.
  destruct (Nat.eqb i (S c));[|destruct (Nat.eqb i b);[|destruct (Nat.eqb i (S clock))]].
  1-3: injection Get as _ <-;discriminate Shape.
  destruct r as [|r].
  - now rewrite (Took : P = M) in Get.
  - rewrite (NativeCxxHeapLogic.assign_other _ _ _ _ i Took Other) in Get. exact Get.
Qed.

Definition saved_literal i init es z pre start owner a term ty n f key K M d w sign v poly
    ds limits G St reject passed :=
  let decl := BeginCell (enc_expression [] 0) in
  let V := Cell 0 (NativeUnrTablePathValue.read_object w sign poly) in
  let x := Semantics.twrap w sign (snd poly) in
  exists steps rho out clock node e rest,
    let prefix := pre ++ decl :: steps in
    es = prefix ++ e :: rest /\ runs start steps node /\ runs node (e::rest) z /\
    Route.calling (snd node) = Some (at_host i rho owner out
      (NativeUnrTableSave.save_call a key (S d) (NativeUnrTableSave.save_resume
        (NativeUnrTableBuildPoly.expression_names (NativeUnrTableBuildPrefixKey.prepared_env a term ty n f key) d)
        (fun u => Leave (NativeUnrTableBuildPrefixKey.prepared_exit n u))))
      (NativeUnrTableBuildPoly.expression_stack d K)) /\
    insertion_frame i node a M d /\
    NativeUnrTableFactorSave.cache_result i init es z a prefix node rho owner out K d term ty n f key
      ((d,V)::M) 0 [] x clock /\
    NativeUnrTableFactorSave.read_exit_from prefix i init es z a owner n K M [] x d key /\
    NativeUnrTableFactorSave.caller_read_at (Nat.pred fuel_bound) i init es z a owner n K M [] x
      (literal_continuation i init es z a prefix ds limits G St w sign v x reject passed).

Definition started_value i init es z owner a term ty n f key K M d w sign v ds limits G St reject passed :=
  let poly := Normalize.read w sign v in
  let env := NativeUnrTableBuildPrefixKey.prepared_env a term ty n f key in
  let ret := NativeUnrTableBuildPrefixKey.prepared_exit n in
  let cmd := NativeUnrTableBuildPoly.expression_body env ret d in
  let J := NativeUnrTableBuildPoly.expression_stack d K in
  let B0 := NativeUnrTableBuildPoly.expression_cells M d w sign poly 0 [] 0 in
  let e := BeginCell (enc_expression [] 0) in
  Syntax.int_ty_ok w sign = true /\ NativeKernelLinear.polynomial_fits w sign poly /\
  exists pre r p t u tail rho live,
    let start := at_host i rho owner live cmd J in
    es = pre ++ e :: tail /\ runs (Route.initial i init) pre (r,p) /\
    Route.stepP (r,p) = Some (e,(t,u)) /\ runs (t,u) tail z /\
    NativeUnrTableRequests.at_client (t,u) start /\
    B.client_at i start (rho,Running cmd J (State B0 (S (S d)))) /\
    NativeUnrCheckDelivery.no_unwind_at i (t,u) tail z /\
    NativeUnrCheckDelivery.entered_operand i (t,u) tail z rho owner live a term ty n f key K M d w sign poly /\
    NativeUnrCheckSlots.initial_terms i init pre r p (S d) t /\
    (fst poly = [] -> NativeUnrTableOwnership.detached (fst r) = NativeKernelOrderedTable.Leaf /\
      saved_literal i init es z pre (t,u) owner a term ty n f key K M d w sign v poly
        ds limits G St reject passed) /\
    (forall fs cf ms, fst poly = (fs,cf)::ms ->
      entered_factor i (t,u) tail z owner a term ty n f key K M d w sign poly fs ds limits G St).

Definition received_value i init es z first x post owner :=
  exists count a term ty n f key K M d w sign v ds limits G ret J N cl,
    a < S key /\ S key < d /\ NativeKernelLinearValues.key_fits (w,sign,v) /\
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound)
      (NativeUnrCheckDelivery.scanned_builder count) /\
    fetch M ty = Some (NativeUnrTableArguments.type_value w sign) /\ root ty <> a /\
    NativeUnrTableBuildBoundary.value_frame a n K M /\
    NativeUnrTableBuildBoundary.return_lookup (actual i) n K M
      (fun v => Leave (ret (CReturn v))) (Automatic a::J) ((a,cl)::N)
      NativeUnrTableBuildBoundary.rejected_system /\
    NativeUnrCheckSystem.system_owner i first owner a ret J N /\
    (forall prefix y tail client fresh, post = prefix ++ tail -> runs x prefix y ->
      NativeUnrCheckDelivery.open_builder i y tail z client owner ret (Automatic a::J) ((a,fresh)::N) a) /\
    exists bound k env places,
      let stack := Automatic a::J in let base := (a,cl)::N in
      let reject := NativeUnrTableBuildBoundary.system_exit (actual i) a ret stack base in
      let passed := NativeUnrTableBuildBoundary.system_pass (actual i) a ret stack base env places in
      NativeUnrTableBuildFacts.error_source k /\
      NativeUnrTableBuildBoundary.refusal_origin (actual i) a ret stack base K M k /\
      NativeUnrTableBuildBoundary.remaining_facts a N bound env places /\
      NativeUnrTableBuildBoundary.next_operand_after (actual i) a K M reject passed /\
      started_value i init es z owner a term ty n f key K M d w sign v ds limits G
        (NativeUnrCheckDelivery.scanned_builder count) reject passed.

Definition settled_activity_with (cover : B.point -> Prop -> Prop) i init es z :=
  NativeUnrCheckDelivery.activity_with (fun first x post owner P =>
    cover first P /\ NativeUnrCheckDelivery.reached_cache i first x post z owner /\
    received_value i init es z first x post owner) i init es z.

Definition settled_activity := settled_activity_with (fun _ P => P).

Lemma prior_activity : forall (entry : B.point -> Prop) i init es z,
  settled_activity_with (fun first P => entry first /\ P) i init es z -> settled_activity i init es z.
Proof.
  intros * (start & x & post & sigma & owner & mem & j & args & k & J0 & Cut & Before & After & On & Class &
    Paid & [_ Probe] & Result).
  exists start,x,post,sigma,owner,mem,j,args,k,J0.
  refine (conj Cut (conj Before (conj After (conj On (conj Class (conj Paid (conj Probe Result))))))).
Qed.

Lemma receive_at_load_with : forall (cover : B.point -> Prop -> Prop) i init es z,
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  NativeUnrCheckDelivery.charge_exits i init es z ->
  NativeUnrCheckDelivery.read_activity_with cover i init es z -> settled_activity_with cover i init es z.
Proof.
  intros * Ready Ow Fit Earlier Prior (NoUnwind & tau0 & own0 & h0 & q0 & f0 & K0 & raw0 & l0 & x0 & fees & next &
    Final & Get & Hit & Ask & _)
    (start & x & post & sigma & owner & mem & j & args & k & J0 & Cut & Before & After & On & Class &
      Paid & Probe & Result).
  set (current := at_host i tau0 own0 h0 (Load q0 f0) K0).
  fold current in Final.
  exists start,x,post,sigma,owner,mem,j,args,k,J0.
  refine (conj Cut (conj Before (conj After (conj On (conj Class (conj Paid (conj Probe
    (conj Result _)))))))).
  destruct Result as (count & prefix & entry & suffix & picks & storage & a & term & ty & n & f & key &
    tick & K & M & v & w & sign & ds & limits & G & ret & J & N & cl & Split & First & Rest &
    Here & Site & Low & Time & Valid & Empty & Key & Builder & Norm & Ty & Away & Frame & Return & Caller & Origin &
    lead & y & later & g & pl & held & events & rho & out & d & value & mid & tail &
    Parts & Head & Run & Walk & Call & View & Slice & Sent & Left & At & Path & Seen & Large &
    Good & Safe & Response).
  exists count,a,term,ty,n,f,key,K,M,d,w,sign,v,ds,limits,G,ret,J,N,cl.
  refine (conj Low (conj _ (conj Valid (conj Builder (conj Ty (conj Away (conj Frame
    (conj Return _))))))));[lia|].
  split;[exact Caller|].
  pose proof (NativeUnrCheckDelivery.open_on_return i x post z sigma owner mem j args k J0
    a ret J N Caller (proj2 (proj1 Class))) as Active.
  split;[exact Active|].
  set (base := start ++ prefix ++ lead ++ events).
  assert (Divide : es = base ++ tail)
    by (unfold base;rewrite Cut,Split,Parts,Slice;now repeat rewrite <- app_assoc).
  assert (Begin : runs (Route.initial i init) base mid)
    by exact (routed_join _ _ _ _ _ Before (routed_join _ _ _ _ _ First (routed_join _ _ _ _ _ Head Sent))).
  destruct Origin as (bound & reply & links & places & Reports & Callback & Remaining & Take).
  exists bound,reply,links,places.
  refine (conj Reports (conj Callback (conj Remaining (conj Take _)))).
  destruct Response as [Exit|(_ & Width & Size & gap & r & p & t & u & rem & saved & cont & live &
    More & Arrive & Step & End & _ & FirstAt & _ & Clock & Install & _ & Reached & Done & Last & Advance)].
  - exfalso.
    refine (NativeUnrCheckDelivery.no_polynomial_exit i tau0 own0 h0 q0 f0 K0 raw0 l0 x0 fees next
      mid tail z rho owner out a term ty n f key K M d value ret (Automatic a::J) ((a,cl)::N) reply
      Get Hit Ask Final Frame Reports Callback _ Exit).
    refine (Active (prefix ++ lead ++ events) mid tail _ cl _
      (routed_join _ _ _ _ _ First (routed_join _ _ _ _ _ Head Sent))).
    now rewrite Split,Parts,Slice,!app_assoc.
  - split;[exact Width|]. split;[exact Size|].
    exists (base ++ gap),r,p,t,u,rem,rho,live.
    assert (Full : es = (base ++ gap) ++ BeginCell (enc_expression [] 0) :: rem)
      by now rewrite Divide,More,app_assoc.
    pose proof (routed_join _ _ _ _ _ Begin Arrive) as Through.
    refine (conj Full (conj Through (conj Step (conj End (conj Reached (conj Done
      (conj Last (conj Advance _)))))))).
    assert (Len : List.length (base ++ gap) <= List.length es) by (rewrite Full,!length_app;lia).
    pose proof (NativeUnrCheckSlots.initial_terms_at i init (List.length es) Ready Ow Fit Earlier Prior
      (base ++ gap) r p (S d) t Len Through Install) as Installed.
    split;[exact Installed|].
    assert (Quiet : NativeUnrTableFactorSave.quiet_to z).
    { intros src0 path dst y0 events0 Walk0 Free0 Last0 Run0 Here0.
      exact (NativeUnrCheckDelivery.quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Get Hit Ask Final Run0 Here0 Walk0 Free0 Last0). }
    split.
    2: { intros fs cf ms Items.
         pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty
           (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Site)) as OldTy.
         exact (first_factor_at_load i (t,u) rem z owner a term ty n f key K M d w sign v ds limits G
           (NativeUnrCheckDelivery.scanned_builder count) rho live fs cf ms Quiet Builder Ty Away
           ltac:(lia) ltac:(lia) Size Advance Items). }
    intro EmptyPoly.
    destruct Advance as (steps & picks' & out' & clock & node & suffix' & Bound & Cut' & Start' &
      Tail & On' & _ & At' & _).
    unfold NativeUnrTableExpressionFrame.next_operand in On',At'. rewrite EmptyPoly in On',At'.
    destruct suffix' as [|event more].
    { assert (Eq : node = z) by (inversion Tail;reflexivity).
      rewrite Eq in On'. destruct Final as [site H], On' as [s0 H0].
      rewrite H in H0. unfold current in H0. discriminate H0. }
    set (prefix0 := (base ++ gap) ++ BeginCell (enc_expression [] 0) :: steps).
    assert (Partition : es = prefix0 ++ event :: more).
    { unfold prefix0. rewrite Full,Cut'. now repeat rewrite <- app_assoc. }
    assert (Lt : List.length prefix0 < List.length es)
      by (rewrite Partition,length_app;cbn [List.length];lia).
    assert (Begin0 : runs (Route.initial i init) prefix0 node).
    { unfold prefix0. refine (routed_join _ _ _ _ _ Through _). econstructor;eassumption. }
    set (poly := Normalize.read w sign v) in *.
    set (V := Cell 0 (NativeUnrTablePathValue.read_object w sign poly)).
    set (amount := Semantics.twrap w sign (snd poly)).
    set (H := NativeUnrTableExpressionFrame.operand_cells M d w sign poly) in *.
    assert (Stored : fetch H (at_cell key) = Some (enc_typed w sign v)).
    { unfold H,NativeUnrTableExpressionFrame.operand_cells,NativeUnrTableBuildPoly.expression_cells.
      rewrite !NativeCxxLogic.fetch_there;[exact Key| |];cbn [root at_cell];lia. }
    split.
    + refine (NativeUnrCheckSlots.earlier_save_empty _ _ _ Ready Ow Fit Earlier Prior
        (base ++ gap) r p (S d) t u steps node picks' owner out' _ key _ _ H clock w sign v
        amount Lt Through Step Start' _ Installed On' At' Stored _).
      * destruct FirstAt as [site Here']. cbn [fst snd] in Here'.
        destruct (A.active (fst p)) as [flag place'] eqn:Place. cbn [snd] in Here'. subst place'.
        do 9 eexists. exact (conj Place (conj (eq_sym Clock) (conj eq_refl Install))).
      * unfold H,NativeUnrTableExpressionFrame.operand_cells,NativeUnrTableBuildPoly.expression_cells.
        rewrite EmptyPoly. cbn [lookup]. now rewrite Nat.eqb_refl.
    + exists steps,picks',out',clock,node,event,more.
      refine (conj Partition (conj Start' (conj Tail _))).
      destruct (NativeUnrCheckSlots.table_entry_at _ _ _ Ready Ow Fit Earlier _ _ _
        (Nat.lt_le_incl _ _ Lt) Begin0 On' eq_refl) as (flag & site & Shape).
      split;[rewrite Shape;reflexivity|].
      unfold H,NativeUnrTableExpressionFrame.operand_cells in At',Stored. rewrite EmptyPoly in At',Stored.
      split.
      { eexists picks',owner,out',_,_,_,clock,w,sign,poly,amount.
        split;[exact On'|]. split;[exact At'|].
        split;[intros pos gen val from l bit _ Obtained _;exact Obtained|].
        destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
        exists fields. unfold NativeUnrTableBuildPoly.expression_cells.
        rewrite !NativeCxxLogic.fetch_there;[exact Obj| |];cbn [root at_cell];lia. }
      enough (Saved : NativeUnrTableFactorSave.cache_result i init es z a prefix0 node picks' owner out'
          K d term ty n f key ((d,V)::M) 0 [] amount clock).
      { split;[exact Saved|].
        pose proof (NativeUnrTableFactorSave.release_before_client i init es z a prefix0 node picks' owner out'
          K d term ty n f key V M 0 [] amount clock Quiet ltac:(lia)
          (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder) Saved) as Read.
        split;[exact Read|].
        refine (NativeUnrTableFactorSave.read_to_caller_before NativeUnrTableFactorSave.after_payment
          prefix0 (Nat.pred fuel_bound) i init es z a owner n K M [] amount d key _
          (Nat.le_refl _) Quiet _ Frame (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Builder) Read _).
        - exact (prepared_after_load _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Take Builder
            (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Site)).
        - intros f1 w1 s1 t1 k1 K1 L R Stack Cells Move Update pre0 rho0 clock0 Return0 Flow History.
          split;[exact Flow|]. split;[exact History|].
          assert (New : NativeKernelLinear.builder_at R a ds limits G fuel_bound
              (Linear.with_value (NativeUnrCheckDelivery.scanned_builder count) w sign v (Linear.enone amount))).
          { pose proof (NativeKernelLinearSteps.residue_wide w sign (snd poly) Width (proj1 (proj2 Size))) as Wide.
            pose proof (NativeKernelLinearSteps.twrap_wide w sign (snd poly) Width Wide) as FitX.
            refine (Update ds limits G (NativeUnrCheckDelivery.scanned_builder count)
              w sign v (Linear.enone amount) Builder ltac:(lia) Key Valid _ I FitX _ Width).
            + repeat constructor.
            + split;[constructor|]. fold poly. rewrite EmptyPoly. reflexivity. }
          split;[exact New|].
          destruct Return0 as (y0 & post0 & site0 & saved0 & _ & _ & _ & _ & At0).
          pose proof (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ At0) as Before0.
          destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ New) as (fields & Obj).
          destruct Move as (fresh & ->). exists fresh.
          exact (Take n f1 w1 s1 t1 k1 K1 L Stack Cells fresh clock0 [] amount fields Before0 Obj). }
      refine (NativeUnrTableFactorSave.cache_before_client i init es z a Ready Ow Fit Earlier Prior
        current prefix0 node event more picks' owner out' K d term ty n f key ((d,V)::M) 0 [] amount
        clock ds limits G (Nat.pred fuel_bound) (NativeUnrCheckDelivery.scanned_builder count)
        w sign v Final Quiet _ Partition Begin0 Tail _ At' _ _ Valid Stored).
      * intros rho0 held0 cb frames state err Fail
          (pre0 & pt0 & suffix0 & out0 & saved0 & Cut0 & Before0 & After0 & Where & Seen0).
        refine (NoUnwind pre0 pt0 suffix0 rho0 held0 saved0 frames err state
          Cut0 Before0 After0 _ Seen0 Fail). exists out0. now rewrite Where.
      * rewrite Shape. reflexivity.
      * refine (NativeUnrTablePathGuard.builder_above ((d,V)::M) a _ _ _ _ _ (S d) _ _ ltac:(lia)).
        exact (NativeUnrTablePathGuard.builder_above M a _ _ _ _ _ d _ Builder ltac:(lia)).
      * exact (NativeUnrTableCacheMiss.uncharged_space _
          (NativeUnrTableCacheMiss.empty_cache_room _ _ _ _ _ _ _ Builder Empty)).
Qed.

Lemma receive_at_load : forall i init es z,
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  NativeUnrCheckDelivery.charge_exits i init es z ->
  NativeUnrCheckDelivery.read_activity i init es z -> settled_activity i init es z.
Proof.
  intros * Ready Ow Fit Earlier Prior Exits.
  exact (receive_at_load_with (fun _ P => P) i init es z Ready Ow Fit Earlier Prior Exits).
Qed.

From CppL Require NativeKernelLinearFactors NativeUnrTablePathRecurse NativeUnrTablePathProduct.

Lemma render_at_load : forall ctx im x es z tau own h q f J value l t
    sigma owner storage k K M n ty source w sign parts,
  let i := Check ctx im in let here := at_host i tau own h (Load q f) J in
  let cmd := NativeUnrTablePathRecurse.call_render ty source k in let first := at_host i sigma owner storage cmd K in
  owed i -> fit (environment i) -> runs x es z ->
  NativeUnrTableRequests.at_client z here -> fetch (memory (src own h)) q = Some value ->
  Route.expression_load q value = Some (l,t) ->
  NativeUnrTableRequests.at_client x first -> B.client_at i first (sigma,Running cmd K (State M n)) ->
  fetch M ty = Some (NativeUnrTableArguments.type_value w sign) ->
  fetch M source = Some (NativeUnrTablePathProduct.factor_vector parts) ->
  Syntax.int_ty_ok w sign = true -> parts <> [] -> fits_size (List.length parts) ->
  every NativeKernelTrees.term_fits parts -> NativeUnrCheckDelivery.no_unwind_at i x es z ->
  exists events rho out d mid tail,
    let u := Normalize.rfactors w sign parts in let answer := RVal (enc_of_term u) in
    let final := at_host i rho owner out (k answer) K in
    es = events ++ tail /\ runs x events mid /\ runs mid tail z /\
    NativeUnrTableRequests.at_client mid final /\ before_table first events final /\
    B.client_at i final (rho,Running (k answer) K (State M d)) /\
    n <= d /\ NativeKernelLinearValues.key_fits (w,sign,u).
Proof.
  intros * Ow Fit Run End Read Hit Begin At TypeAt Args Width More Small Good Safe.
  pose proof (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (NativeKernelLinearFactors.render_factors_refines_holds
    (NativeUnrRun.choosing_as (replying (environment i) (reply_at (actual i))))
    (RLoc ty) (RLoc source) w sign parts M n Low TypeAt Args Width More Small Good) as Pure.
  set (monitor := NativeUnrCheckSystem.normalization_inputs ctx im M n ty source ty).
  assert (Heap : NativeUnrDefinitionLoads.local_heap monitor M).
  { refine (NativeUnrCheckSystem.monitor_heap ctx im M n ty source ty Low _).
    intros arg [<-|[<-|[<-|[]]]].
    1,3: exists (NativeUnrTableArguments.type_value w sign);
      split;[exact TypeAt|apply NativeUnrCheckSystem.local_integer_type].
    exists (NativeUnrTablePathProduct.factor_vector parts). split;[exact Args|].
    unfold NativeUnrTablePathProduct.factor_vector.
    apply NativeUnrOpaque.every_vec;[reflexivity|]. apply Forall_map,Forall_forall. intros u _.
    unfold enc_of_term,enc_term. apply NativeUnrOpaque.every_obj;[reflexivity|].
    constructor;[apply NativeUnrDefinitionLoads.local_terms|constructor]. }
  assert (Inputs : Forall (NativeUnrDefinitionLoads.local_rv monitor) [RLoc ty; RLoc source]).
  { constructor.
    - right. unfold NativeUnrBufferUnwind.under_argument.
      exists ty,[]. split;[left;now left|now rewrite app_nil_r].
    - constructor;[|constructor]. right. unfold NativeUnrBufferUnwind.under_argument.
      exists source,[]. split;[left;right;now left|now rewrite app_nil_r]. }
  destruct (NativeUnrCheckSystem.monitored_return i monitor eq_refl
    x es z tau own h q f J value l t sigma owner storage k K M n 311 [RLoc ty;RLoc source] _ _
    Ow Fit Run End Read Hit Begin At ltac:(vm_compute;reflexivity)
    ltac:(intros _ _ _;vm_compute;reflexivity) Inputs (Nat.le_refl n) Heap Pure)
    as (events & rho & out & d & result & mid & tail & Part & Head & Tail & On & Walk & View & Time & Answer).
  destruct result as [answer|err].
  - destruct Answer as [-> Valid]. exists events,rho,out,d,mid,tail.
      exact (conj Part (conj Head (conj Tail (conj On (conj Walk
        (conj View (conj Time (conj (NativeKernelLinearValues.int_ty_ok_width _ _ Width) Valid)))))))).
  - exfalso. exact (Safe events mid tail rho owner out K err (State M d) Part Head Tail On View Answer).
Qed.

From CppL Require NativeUnrTablePathFind.

Definition variable_query i x es z owner a term ty n f key K M d w sign poly fs ds limits G St :=
  let env := NativeUnrTableBuildPrefixKey.prepared_env a term ty n f key in
  let ret := NativeUnrTableBuildPrefixKey.prepared_exit n in
  let cb := NativeUnrTableBuildMonomials.factor_callback env ret d w 0
    (NativeUnrTableBuildMonomials.first_route poly d) in
  let q := NativeUnrTablePathState.factor_slot (NativeUnrTablePathValue.item_at d 0 0) in
  let J := NativeUnrTableBuildPoly.expression_stack d K in
  let L := NativeUnrTableBuildPoly.expression_cells M d w sign poly 0 [] 0 in
  let u := Normalize.rfactors w sign fs in
  exists pre mid suffix P rest clock b rho live,
    let N := (b,Cell 0 (enc_typed w sign u))::memory (NativeUnrTableRegistrationInput.frame_at a P clock true) in
    let F := Automatic b :: NativeUnrTableRegistrationInput.division_stack clock cb J in
    let resume := NativeUnrTablePathFind.found_after a (NativeUnrTablePathBorrow.borrowed ty q)
      clock rest w sign u b in
    let call := NativeUnrTablePathRecurse.find_call a b resume in
    let here := at_host i rho owner live call F in
    es = pre ++ suffix /\ runs x pre mid /\ runs mid suffix z /\
    NativeUnrTableRequests.at_client mid here /\ B.client_at i here (rho,Running call F (State N (S b))) /\
    S (S d) <= clock /\ S (S clock) <= b /\ a < clock /\
    kernel_function 443 = Some (NativeUnrTablePathRecurse.variable_method
      (NativeCxxSyntax.SSeq NativeUnrTablePathRecurse.find_stmt rest)) /\
    NativeUnrTableRegistrationInput.took_level a L (Nat.pred fuel_bound) P /\
    Syntax.int_ty_ok w sign = true /\ NativeKernelLinearValues.key_fits (w,sign,u) /\
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred (Nat.pred fuel_bound)) St /\
    fetch N ty = Some (NativeUnrTableArguments.type_value w sign) /\ root ty < b /\
    fetch N q = Some (NativeUnrTablePathProduct.factor_vector fs) /\
    NativeUnrCheckDelivery.no_unwind_at i mid suffix z.

Lemma query_entered : forall ctx im tau own h q f J value l t fees next
    x es z owner a term ty n nr key K M d w sign poly fs ds limits G St,
  let i := Check ctx im in let here := at_host i tau own h (Load q f) J in
  owed i -> fit (environment i) -> NativeUnrTableRequests.at_client z here ->
  fetch (memory (src own h)) q = Some value -> Route.expression_load q value = Some (l,t) ->
  f value = Acquire fees next -> Syntax.int_ty_ok w sign = true ->
  entered_factor i x es z owner a term ty n nr key K M d w sign poly fs ds limits G St ->
  variable_query i x es z owner a term ty n nr key K M d w sign poly fs ds limits G St.
Proof.
  intros * Ow Fit End Read Hit Ask Width (steps & picks & out & clock & node & suffix & P & rest &
    render & front & saved & mid & tail & Late & Part & Head & Tail & On & At & Site & Call & Age &
    Debit & New & TypeAt & Get & Nonempty & Count & Good & Split & Start & Remain & Walk & Here & View & Safe).
  set (env := NativeUnrTableBuildPrefixKey.prepared_env a term ty n nr key) in *.
  set (cb := NativeUnrTableBuildMonomials.factor_callback env
    (NativeUnrTableBuildPrefixKey.prepared_exit n) d w 0 (NativeUnrTableBuildMonomials.first_route poly d)) in *.
  set (source := NativeUnrTablePathState.factor_slot (NativeUnrTablePathValue.item_at d 0 0)) in *.
  set (F := NativeUnrTableRegistrationInput.division_stack clock cb
    (NativeUnrTableBuildPoly.expression_stack d K)) in *.
  set (N := memory (NativeUnrTableRegistrationInput.frame_at a P clock true)) in *.
  destruct (render_at_load ctx im mid tail z tau own h q f J value l t picks owner saved render F N
    (S (S clock)) ty source w sign fs Ow Fit Remain End Read Hit Here View TypeAt Get Width Nonempty Count
    Good Safe) as (events & rho & held & b & y & later & Cut & Sent & Left & Back & Render & Seen & Bound & Valid).
  set (u := Normalize.rfactors w sign fs) in *.
  set (arg := NativeUnrTablePathBorrow.borrowed ty source).
  destruct (NativeUnrTablePathRecurse.resolve_key a arg clock rest w sign u b render Call) as [search Resume].
  pose proof (NativeUnrTablePathFind.found_with _ _ _ _ _ _ _ _ _ _ Call Resume) as Search. subst search.
  set (after := NativeUnrTablePathFind.found_after a arg clock rest w sign u b).
  destruct (NativeUnrTablePathRecurse.install_key a ty w sign u N b render after F Resume TypeAt
    i rho owner held Seen) as (more & live & Free & Into & _ & Done).
  destruct (NativeUnrCheckDelivery.quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Read Hit Ask End Left Back Into Free I) as (pt & rem & Slice & Go & Rest & Reach).
  exists (steps ++ front ++ events ++ more),pt,rem,P,rest,clock,b,rho,live.
  split;[now rewrite Part,Split,Cut,Slice,!app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Head (routed_join _ _ _ _ _ Start (routed_join _ _ _ _ _ Sent Go)))|].
  refine (conj Rest (conj Reach (conj Done (conj Late (conj Bound (conj Age (conj Site
    (conj Debit (conj Width (conj Valid (conj _ (conj _ (conj _ (conj _ _)))))))))))))).
  - refine (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ New _).
    eapply NativeCxxLogic.extends_cons;[apply NativeCxxLogic.extends_refl|
      exact (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Seen)|apply le_n].
  - rewrite NativeCxxLogic.fetch_there;[exact TypeAt|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ TypeAt
      (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Seen))).
  - exact (NativeCxxLogic.fetch_root _ _ _ _ TypeAt
      (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Seen)).
  - rewrite NativeCxxLogic.fetch_there;[exact Get|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get
      (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Seen))).
  - exact (NativeUnrCheckDelivery.unwind_suffix _ _ _ _ _ _ _
      (NativeUnrCheckDelivery.unwind_suffix _ _ _ _ _ _ _ Safe Cut Sent) Slice Go).
Qed.

From CppL Require NativeUnrTablePathMove NativeUnrTableRegistrationFlow NativeUnrTableRevisit
  NativeUnrTableSecured NativeUnrTableCacheTag NativeUnrTableRouting NativeUnrTableStored
  NativeUnrTableAgreement NativeUnrTablePathFind NativeUnrTablePathRecurse NativeUnrTableCacheMiss.

Lemma scanned_rows : forall count,
  exists rows, NativeUnrCheckDelivery.scanned_builder count = NativeUnrTableFreshTerms.constraints_only rows.
Proof.
  induction count as [|n [rows Prev]].
  - exists []. reflexivity.
  - cbn [NativeUnrCheckDelivery.scanned_builder]. rewrite Prev. eexists. reflexivity.
Qed.

Lemma absent_variable_at : forall i init es z tau own h q read J value l t fees next
    prefix x suffix owner a ty field clock rest w sign u b rho live F M,
  let here := at_host i tau own h (Load q read) J in
  let arg := NativeUnrTablePathBorrow.borrowed ty field in
  let resume := NativeUnrTablePathFind.found_after a arg clock rest w sign u b in
  let call := NativeUnrTablePathRecurse.find_call a b resume in
  let first := at_host i rho owner live call F in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  NativeUnrTableRequests.at_client z here -> fetch (memory (src own h)) q = Some value ->
  Route.expression_load q value = Some (l,t) -> read value = Acquire fees next ->
  es = prefix ++ suffix -> runs (Route.initial i init) prefix x -> runs x suffix z ->
  NativeUnrTableRequests.at_client x first -> B.client_at i first (rho,Running call F (State M (S b))) ->
  a < b -> kernel_function 443 = Some (NativeUnrTablePathRecurse.variable_method
    (NativeCxxSyntax.SSeq NativeUnrTablePathRecurse.find_stmt rest)) ->
  NativeKernelLinearValues.key_fits (w,sign,u) -> fetch M (at_cell b) = Some (enc_typed w sign u) ->
  fetch M (NativeUnrTableRegistrationFlow.vars a) =
    Some (NativeUnrTableAgreement.map_value NativeUnrTableStored.T_variables []) ->
  exists events mid after picks out d,
    let cmd := NativeUnrTablePathFind.on_miss a arg clock b rest in
    let final := at_host i picks owner out cmd F in
    suffix = events ++ after /\ runs x events mid /\ runs mid after z /\
    NativeUnrTableRequests.at_client mid final /\
    B.client_at i final (picks,Running cmd F (State M d)) /\ S b <= d.
Proof.
  intros * Ready Ow Fit Earlier Prior End Read Hit Ask Cut Start Remain On At Low Site Valid Key Empty.
  destruct suffix as [|e tail].
  { assert (Eqz : x = z) by now inversion Remain. rewrite Eqz in On.
    destruct End as [s Last], On as [s0 Where]. rewrite Last in Where. discriminate Where. }
  assert (Lt : List.length prefix < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  destruct (NativeUnrCheckSlots.table_entry_at _ _ _ Ready Ow Fit Earlier _ _ _
    (Nat.lt_le_incl _ _ Lt) Start On eq_refl) as (flag & old & Shape).
  assert (Call : NativeUnrTableRouting.calling (snd x) = Some first) by (rewrite Shape;reflexivity).
  destruct (NativeUnrTableRequests.member_until_client _ _ _ _ _ _ Remain Call End)
    as (s & fs & y & post & returned & back & num & Found & Part & Body & Later & Text &
      AtBack & Saved & Idle & Done & Time).
  set (v := NativeUnrTableRegistrationFlow.vars a) in *.
  destruct x as [data state].
  destruct (NativeUnrTableRevisit.prior_link
    (NativeUnrTableSecured.storage_at_launch NativeUnrTableCacheTag.launched_cache)
    i init _ Ready Ow Fit Earlier Prior _ _ _ rho owner live F 135 [RLoc v;RLoc (at_cell b)] resume
    Lt Start Call) as (pi & Past & View & Owned & Link).
  rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) in Link.
  destruct (NativeUnrCheckDelivery.empty_probe _ _ _ _ _ _ _ _ Link eq_refl eq_refl Empty)
    as (slot & tag & g & Addr & Stored & Map).
  destruct (NativeUnrTableCacheMiss.find_empty_back i _ rho owner live F v NativeUnrTableStored.T_variables b
    resume w sign u M g slot tag s fs returned back eq_refl eq_refl At Addr Stored Found Text Map Valid Key)
    as (picks & saved & d & Bound & -> & Seen).
  assert (Back : NativeUnrTableRequests.at_client y
    (at_host i picks owner saved (resume (RVal (VIter (NativeUnrTableAgreement.stamped g v) 0))) F)).
  { exists returned. rewrite AtBack. reflexivity. }
  pose proof (NativeUnrTableAgreement.map_clock _ _ _ _ _ d Map) as MapD.
  destruct (NativeUnrTablePathFind.branch_at a arg clock rest w sign u b 0 g M d F [] MapD ltac:(lia))
    as (k & Into & Leave).
  destruct (Into i picks owner saved Seen) as (gap & live1 & Free & Walk & _ & Store).
  destruct (NativeUnrCheckDelivery.quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Read Hit Ask End Later Back Walk Free I) as (pt & rem & Slice & Go & Rest & Reach).
  destruct rem as [|ev more].
  { assert (Eqz : pt = z) by now inversion Rest. rewrite Eqz in Reach.
    destruct End as [s1 Last], Reach as [s0 Where]. rewrite Last in Where. discriminate Where. }
  set (pre := prefix ++ fs ++ gap).
  assert (Whole : es = pre ++ ev::more) by (unfold pre;now rewrite Cut,Part,Slice,!app_assoc).
  assert (Begin : runs (Route.initial i init) pre pt)
    by exact (routed_join _ _ _ _ _ Start (routed_join _ _ _ _ _ Body Go)).
  assert (Len : List.length pre <= List.length es) by (rewrite Whole,length_app;lia).
  destruct (NativeUnrCheckSlots.table_entry_at _ _ _ Ready Ow Fit Earlier _ _ _ Len Begin Reach eq_refl)
    as (flag1 & old1 & Shape1).
  set (top := Automatic d :: F) in *.
  assert (EndCall : NativeUnrTableRouting.calling (snd pt) = Some
    (at_host i picks owner live1 (NativeUnrTablePathFind.end_call a k) top)) by (rewrite Shape1;reflexivity).
  pose proof (NativeUnrTablePicks.fresh_map _ _ _ _ _ v d (Cell 0 (VIter (NativeUnrTableAgreement.stamped g v) 0))
    (S (S d)) ltac:(change (a <> d);lia) MapD) as Fresh.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Store) as Mem.
  assert (AtEnd : NativeUnrTableAgreement.map_at NativeUnrTableStored.T_variables [] g (src owner live1) v)
    by (rewrite Mem;exact Fresh).
  destruct (NativeUnrCheckDelivery.end_before_load _ _ _ _ Ready Ow Fit Earlier Prior
    pre pt ev more here picks owner live1 v k top _ g Whole Begin Rest EndCall End AtEnd
    (fun _ _ _ => True) ltac:(intros;exact I))
    as (slot1 & tag1 & s1 & fs1 & pt1 & old2 & out & post1 & Part1 & Body1 & Later1 & _ & _ & _ & _ &
      _ & _ & _ & AtBack1 & Seen1 & _).
  rewrite Mem in Seen1. cbn [List.length Nat.eqb] in Leave.
  destruct (Leave i picks owner out Seen1) as (gap1 & live2 & Free1 & Walk1 & _ & Store1).
  destruct (NativeUnrCheckDelivery.quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Read Hit Ask End Later1 ltac:(exists old2;rewrite AtBack1;reflexivity) Walk1 Free1
    ltac:(destruct (NativeUnrTablePathMove.index_site _ Site) as (c & r & yes & no & last & ->);exact I))
    as (mid & after & Slice1 & Go1 & Rest1 & Reach1).
  exists (fs ++ gap ++ fs1 ++ gap1),mid,after,picks,live2,(S (S d)).
  split;[now rewrite Part,Slice,Part1,Slice1,!app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Body (routed_join _ _ _ _ _ Go (routed_join _ _ _ _ _ Body1 Go1)))|].
  exact (conj Rest1 (conj Reach1 (conj Store1 (le_S _ _ (le_S _ _ Bound))))).
Qed.

From CppL Require NativeUnrTableDepth NativeUnrTablePathMove NativeUnrTablePathBorrow
  NativeUnrTablePathFind NativeUnrTablePathRecurse NativeUnrTablePathProduct NativeUnrTablePathContinuation
  NativeUnrTablePathConversion NativeUnrTableClientPath.

Lemma paid_member : forall i tau own h q read J value l t fees next
    x es z rho owner live p k K M n v (bill : bool) ds cmd,
  let here := at_host i tau own h (Load q read) J in
  let first := at_host i rho owner live (Load p k) K in
  let d := if bill then S n else n in
  NativeUnrTableRequests.at_client z here -> fetch (memory (src own h)) q = Some value ->
  Route.expression_load q value = Some (l,t) -> read value = Acquire fees next ->
  runs x es z -> NativeUnrTableRequests.at_client x first ->
  B.client_at i first (rho,Running (Load p k) K (State M n)) ->
  NativeUnrCheckDelivery.no_unwind_at i x es z ->
  fetch M p = Some v -> NativeCxxValue.path p <> [] -> NativeCxxLogic.proper v = true ->
  Route.expression_load p v = None -> k v = (if bill then Acquire ds cmd else cmd) ->
  (forall held, NativeUnrCheckDelivery.after_charge (at_host i rho owner held cmd K)) ->
  exists events mid after out,
    let final := at_host i rho owner out cmd K in
    es = events ++ after /\ runs x events mid /\ runs mid after z /\
    NativeUnrTableRequests.at_client mid final /\
    B.client_at i final (rho,Running cmd K (State M d)) /\
    (bill = true -> serve (actual i) n 0 ds = None) /\
    NativeUnrCheckDelivery.no_unwind_at i mid after z.
Proof.
  intros * End Get Hit Ask Run On At Safe Read Field Good No Charge Later.
  set (node := Running (Load p k) K (State M n)) in *.
  set (rs := if bill then [(n,0,ds)] else []).
  assert (Cost : rs = [] \/ NativeUnrCheckDelivery.immediate_read node rs).
  { unfold rs. destruct bill;[right|now left]. exists p,k,K,(State M n),v,ds,cmd.
    exact (conj eq_refl (conj Read (conj Good (conj No (conj Charge eq_refl))))). }
  set (outcome := if bill then serve (actual i) n 0 ds else None).
  set (last := match outcome with Some err => Unwound err K (State M d)
    | None => Running cmd K (State M d) end).
  assert (Text : NativeUnrTableClientPath.passage (actual i) rs node last).
  { refine (NativeUnrTableClientPath.pass_inside_load _ p v k K (State M n) _ _ Read Good Field _).
    rewrite Charge. unfold last,outcome,d,rs. destruct bill.
    - apply NativeUnrTableClientPath.pass_acquire. cbn [NativeCxxValue.next].
      destruct (serve (actual i) n 0 ds);apply NativeUnrTableClientPath.resting.
    - apply NativeUnrTableClientPath.resting. }
  destruct (NativeUnrCheckDelivery.through_charge i tau own h q read J value l t fees next
    z x es rho owner live node last rs Get Hit Ask End Run On At
    ltac:(unfold last;destruct outcome;exact I)
    ltac:(intros held;unfold last;destruct outcome;[exact I|exact (Later held)]) Text Cost)
    as (events & mid & after & out & Split & Sent & Left & Here & Walk & View).
  unfold last,outcome in Here,View. destruct bill.
  - destruct (serve (actual i) n 0 ds) as [err|] eqn:Decision.
    + exfalso. exact (Safe events mid after rho owner out K err _ Split Sent Left Here View
        (serve_kind _ _ _ _ _ Decision)).
    + exists events,mid,after,out.
      exact (conj Split (conj Sent (conj Left (conj Here (conj View (conj (fun _ => eq_refl)
        (NativeUnrCheckDelivery.unwind_suffix _ _ _ _ _ _ _ Safe Split Sent))))))).
  - exists events,mid,after,out.
    refine (conj Split (conj Sent (conj Left (conj Here (conj View (conj _
      (NativeUnrCheckDelivery.unwind_suffix _ _ _ _ _ _ _ Safe Split Sent))))))).
    discriminate.
Qed.

From CppL Require NativeUnrTableCompared NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow
  NativeUnrTableRegistrationHost NativeUnrBufferClient NativeKernelDefine.

Lemma push_before_load : forall i tau own h q read J value l t fees next
    x es z rho owner live K M n a index key frame ty field kind cur cont ret w sign u xs rows disj,
  let tyframe := RClass 9%positive in
  let code := NativeUnrTableRegistrationInput.after_register a index (at_cell key) frame tyframe ty field
    kind cur cont ret in
  let start := NativeUnrTableDepth.register_code a index (at_cell key) frame tyframe ty field (fun _ => code) in
  let first := at_host i rho owner live start K in
  let here := at_host i tau own h (Load q read) J in
  let v := enc_of_term u in let fields := NativeUnrTableDepth.variable_fields w sign u in
  let c := NativeUnrTableCompared.after v n in
  let local := NativeUnrTableRegistrationInput.term_live a index (at_cell key) frame tyframe ty field cont ret in
  let b := NativeUnrTableCompared.after v (S c) in
  NativeUnrTableRequests.at_client z here -> fetch (memory (src own h)) q = Some value ->
  Route.expression_load q value = Some (l,t) -> read value = Acquire fees next ->
  runs x es z -> NativeUnrTableRequests.at_client x first ->
  B.client_at i first (rho,Running start K (State M n)) ->
  NativeUnrCheckDelivery.no_unwind_at i x es z ->
  fetch M (NativeCxxValue.member (at_cell a) F_system_) = Some (enc_system xs rows disj) ->
  fetch M ty = Some (NativeUnrTableArguments.type_value w sign) ->
  fetch M (at_cell key) = Some (enc_typed w sign u) -> NativeKernelTrees.term_fits u ->
  exists events mid after out N,
    let final := at_host i rho owner out (Begin v local) K in
    es = events ++ after /\ runs x events mid /\ runs mid after z /\
    NativeUnrTableRequests.at_client mid final /\
    B.client_at i final (rho,Running (Begin v local) K (State N b)) /\
    assign true M (NativeUnrTableDepth.variables_at a) (NativeUnrTableDepth.appended xs fields) = Some N /\
    serve (actual i) c 0 (NativeUnrTableDepth.variable_cost xs) = None /\
    (owns_storage v = true -> serve (actual i) n 0 (copy_needs v) = None /\
      serve (actual i) (S c) 0 (copy_needs v) = None) /\
    NativeUnrCheckDelivery.no_unwind_at i mid after z.
Proof.
  intros i tau own h q read J value l t fees next x es z rho owner live K M n a index key frame ty field
    kind cur cont ret w sign u xs rows disj tyframe code start first here v fields c local b
    End Get Hit Ask Run On At Safe Sys Ty Key Fit.
  set (push := NativeUnrTableDepth.variable_push a fields (fun _ => code)).
  set (part := NativeCxxValue.member (at_cell key) F_term).
  assert (Term : fetch M part = Some v)
    by (eapply NativeCxxLogic.fetch_member;[exact Key|reflexivity]).
  assert (Vars : fetch M (NativeUnrTableDepth.variables_at a) = Some (NativeUnrTableDepth.variables xs))
    by (eapply NativeCxxLogic.fetch_member;[exact Sys|reflexivity]).
  assert (Open : exists k, NativeUnrTableClientPath.passage (actual i) []
      (Running start K (State M n)) (Running (Load part k) K (State M n)) /\
      k v = NativeUnrTablePathProduct.copy_before v push).
  { eexists. split.
    - lazymatch goal with |- _ _ _ (Running ?op _ _) _ =>
        let cmd := eval hnf in op in change op with cmd end.
      eapply NativeUnrTableClientPath.pass_peek;[exact Sys|reflexivity|].
      lazymatch goal with |- _ _ _ (Running ?op _ _) _ =>
        let cmd := eval hnf in op in change op with cmd end.
      eapply NativeUnrTableClientPath.pass_load;[exact Ty|reflexivity|reflexivity|].
      lazymatch goal with |- _ _ _ (Running ?op _ _) _ =>
        let cmd := eval hnf in op in change op with cmd end.
      apply NativeUnrTableClientPath.resting.
    - unfold v. cbv beta. unfold NativeUnrLibrary.copy at 1.
      rewrite (NativeKernelTrees.tree_copies _ Fit).
      unfold NativeUnrTablePathProduct.copy_before. destruct (owns_storage (enc_of_term u));reflexivity. }
  destruct Open as (k & Start & Copy).
  destruct (NativeUnrCheckDelivery.through_charge i tau own h q read J value l t fees next
    z x es rho owner live (Running start K (State M n)) (Running (Load part k) K (State M n)) []
    Get Hit Ask End Run On At I ltac:(intros;exact I) Start (or_introl eq_refl))
    as (gap & pt & rem & saved & Cut & Sent & Left & Here & Walk & View).
  assert (Ordinary : Route.expression_load part v = None) by (unfold v;destruct u;reflexivity).
  destruct (paid_member i tau own h q read J value l t fees next pt rem z rho owner saved part k K M n
    v (owns_storage v) (copy_needs v) push End Get Hit Ask Left Here View
    (NativeUnrCheckDelivery.unwind_suffix _ _ _ _ _ _ _ Safe Cut Sent) Term ltac:(discriminate)
    eq_refl Ordinary Copy ltac:(intros;exact I))
    as (gap1 & pt1 & rem1 & saved1 & Cut1 & Sent1 & Left1 & Here1 & View1 & Paid1 & Safe1).
  destruct (NativeUnrTableDepth.variable_member a fields (fun _ => code)) as (h1 & Move & Charge).
  unfold push in Here1,View1. rewrite Move in Here1,View1.
  set (write := NativeUnrTableDepth.variable_write a fields xs (fun _ => code)).
  destruct (paid_member i tau own h q read J value l t fees next pt1 rem1 z rho owner saved1
    (NativeUnrTableDepth.variables_at a) h1 K M c (NativeUnrTableDepth.variables xs) true
    (NativeUnrTableDepth.variable_cost xs) write End Get Hit Ask Left1 Here1 View1 Safe1 Vars
    ltac:(discriminate) eq_refl eq_refl (Charge xs) ltac:(intros;exact I))
    as (gap2 & pt2 & rem2 & saved2 & Cut2 & Sent2 & Left2 & Here2 & View2 & Paid2 & Safe2).
  destruct (NativeKernelDefine.assign_some true M _ _ (NativeUnrTableDepth.appended xs fields)
    Vars ltac:(intros;discriminate)) as (cl & Put).
  set (N := update a cl M) in *.
  destruct (NativeUnrTableDepth.append_shown i rho owner saved2 M (S c) K a fields (fun _ => code) xs N
    Put View2) as (saved3 & Store & _ & View3).
  assert (Inside : before_table (at_host i rho owner saved2 write K)
      [ChangeCell true (NativeUnrTableDepth.variables_at a) (NativeUnrTableDepth.appended xs fields)]
      (at_host i rho owner saved3 code K)) by (econstructor;[exact Store|constructor]).
  destruct (NativeUnrCheckDelivery.quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Get Hit Ask End Left2 Here2 Inside eq_refl I) as (pt3 & rem3 & Cut3 & Sent3 & Left3 & Here3).
  assert (Fresh : fetch N part = Some v).
  { exact (eq_trans (NativeUnrTableRegistrationInput.registered_key _ N _ key _ Put) Term). }
  assert (Again : exists k3, code = Load part k3 /\
    k3 v = NativeUnrTablePathProduct.copy_before v (Begin v local)).
  { eexists. split.
    - lazymatch goal with |- ?lhs = ?rhs => let cmd := eval hnf in lhs in change (cmd = rhs) end. reflexivity.
    - unfold v. cbv beta. unfold NativeUnrLibrary.copy at 1.
      rewrite (NativeKernelTrees.tree_copies _ Fit).
      unfold NativeUnrTablePathProduct.copy_before. destruct (owns_storage (enc_of_term u));reflexivity. }
  destruct Again as (k3 & Start3 & Copy3). rewrite Start3 in Here3,View3.
  destruct (paid_member i tau own h q read J value l t fees next pt3 rem3 z rho owner saved3 part k3 K N
    (S c) v (owns_storage v) (copy_needs v) (Begin v local) End Get Hit Ask Left3 Here3 View3
    (NativeUnrCheckDelivery.unwind_suffix _ _ _ _ _ _ _ Safe2 Cut3 Sent3) Fresh ltac:(discriminate)
    eq_refl Ordinary Copy3 ltac:(intros;exact I))
    as (gap4 & pt4 & rem4 & saved4 & Cut4 & Sent4 & Left4 & Here4 & View4 & Paid4 & Safe4).
  pose proof (routed_join _ _ _ _ _ Sent (routed_join _ _ _ _ _ Sent1
    (routed_join _ _ _ _ _ Sent2 (routed_join _ _ _ _ _ Sent3 Sent4)))) as Whole.
  eexists _,pt4,rem4,saved4,N. refine (conj _ (conj Whole _)).
  - now rewrite Cut,Cut1,Cut2,Cut3,Cut4,!app_assoc.
  - exact (conj Left4 (conj Here4 (conj View4 (conj Put (conj (Paid2 eq_refl)
      (conj (fun grant => conj (Paid1 grant) (Paid4 grant)) Safe4)))))).
Qed.

From CppL Require NativeUnrTableRegistrationPhysical NativeUnrTablePathRank
  NativeUnrTableAgreement NativeUnrTableStored NativeKernelLinearConstraints.

Definition variable_insertion i x es z owner a ty field clock key w sign u K M n rho ds limits G r St :=
  let ix := S n in let P := NativeUnrTablePathMove.new_local M ix [] in
  let v := enc_of_term u in let c := NativeUnrTableCompared.after v (S ix) in
  let b := NativeUnrTableCompared.after v (S c) in
  let arg := NativeUnrTablePathBorrow.borrowed ty field in
  let F := Automatic b :: Automatic ix :: K in let picks := fun j => rho (S j) in
  exists events mid after out N test ok bad result yes no,
    let cv := NativeUnrTablePathConversion.conversion_branch test ok bad in
    let choice := NativeUnrTableRegistrationInput.division_selection cv result yes no in
    let done := NativeUnrTablePathBorrow.after_selected a arg clock key NativeUnrTablePathConversion.final_index ix in
    let resume := NativeUnrTableRegistrationFlow.after_variables a (at_cell ix) (at_cell key)
      (at_cell (S clock)) (RClass 9%positive) ty field NativeUnrTablePathRecurse.variable_kind None
      (NativeCxxSyntax.SSeq choice NativeCxxSyntax.SSkip) done (NativeUnrTablePathMove.index_exit Return clock)
      (at_cell b) in
    let cmd := NativeUnrTableRegistrationFlow.vars_call a (at_cell ix) (at_cell key) resume in
    let here := at_host i picks owner out cmd F in let L := (b,Cell 0 v)::N in
    es = events ++ after /\ runs x events mid /\ runs mid after z /\
    NativeUnrTableRequests.at_client mid here /\ B.client_at i here (picks,Running cmd F (State L (S b))) /\
    kernel_function 443 = Some (NativeUnrTablePathRecurse.variable_method (NativeCxxSyntax.SSeq
      NativeUnrTablePathRecurse.find_stmt (NativeUnrTablePathMove.index_code
        (NativeCxxSyntax.SSeq choice NativeUnrTablePathConversion.final_index)))) /\
    assign true P (NativeUnrTableDepth.variables_at a)
      (NativeUnrTableDepth.appended [] (NativeUnrTableDepth.variable_fields w sign u)) = Some N /\
    serve (actual i) c 0 (NativeUnrTableDepth.variable_cost []) = None /\
    (owns_storage v = true -> serve (actual i) (S ix) 0 (copy_needs v) = None /\
      serve (actual i) (S c) 0 (copy_needs v) = None) /\
    NativeKernelLinear.builder_at L a ds limits G r (NativeUnrTablePathRank.pushed_state St w sign u) /\
    fetch L (at_cell ix) = Some (V_index 0) /\ fetch L (at_cell key) = Some (enc_typed w sign u) /\
    fetch L (NativeUnrTableRegistrationFlow.vars a) =
      Some (NativeUnrTableAgreement.map_value NativeUnrTableStored.T_variables []) /\
    NativeUnrCheckDelivery.no_unwind_at i mid after z.

Lemma register_before_load : forall i tau own h q read J value l t fees next
    x es z rho owner live K M n a ty field clock key w sign u ds limits G r count rest,
  let St := NativeUnrCheckDelivery.scanned_builder count in
  let here := at_host i tau own h (Load q read) J in
  let arg := NativeUnrTablePathBorrow.borrowed ty field in
  let start := NativeUnrTablePathFind.on_miss a arg clock key rest in
  let first := at_host i rho owner live start K in
  NativeUnrTableRequests.at_client z here -> fetch (memory (src own h)) q = Some value ->
  Route.expression_load q value = Some (l,t) -> read value = Acquire fees next ->
  runs x es z -> NativeUnrTableRequests.at_client x first ->
  B.client_at i first (rho,Running start K (State M n)) ->
  NativeUnrCheckDelivery.no_unwind_at i x es z ->
  kernel_function 443 = Some (NativeUnrTablePathRecurse.variable_method
    (NativeCxxSyntax.SSeq NativeUnrTablePathRecurse.find_stmt rest)) ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (NativeUnrTableRegistrationFlow.vars a) =
    Some (NativeUnrTableAgreement.map_value NativeUnrTableStored.T_variables []) ->
  fetch M ty = Some (NativeUnrTableArguments.type_value w sign) ->
  fetch M (at_cell key) = Some (enc_typed w sign u) ->
  a < key -> S key <= n -> NativeKernelLinearValues.key_fits (w,sign,u) -> Syntax.int_ty_ok w sign = true ->
  variable_insertion i x es z owner a ty field clock key w sign u K M n rho ds limits G r St.
Proof.
  intros * End Get Hit Ask Run On At Safe Site Builder Empty Ty Key Low Time Valid Width.
  set (ix := S n). set (P := NativeUnrTablePathMove.new_local M ix []).
  set (F := Automatic ix :: K).
  destruct (NativeUnrTablePathContinuation.variable_command a arg clock key ix)
    as (test & ok & bad & result & yes & no & Branch & Code).
  rewrite Branch in Site. injection Site as <-.
  set (cv := NativeUnrTablePathConversion.conversion_branch test ok bad) in *.
  set (choice := NativeUnrTableRegistrationInput.division_selection cv result yes no) in *.
  set (tail := NativeCxxSyntax.SSeq choice NativeUnrTablePathConversion.final_index) in *.
  set (done := NativeUnrTablePathBorrow.after_selected a arg clock key NativeUnrTablePathConversion.final_index ix).
  set (leave := NativeUnrTablePathMove.index_exit Return clock).
  set (kind := NativeUnrTablePathRecurse.variable_kind).
  set (last := NativeCxxSyntax.SSeq choice NativeCxxSyntax.SSkip).
  set (cont := NativeUnrTableRegistrationFlow.variable_tail kind None last done).
  set (reg := NativeUnrTablePathBorrow.registration_command a arg clock key ix cv result yes no
    NativeUnrTablePathConversion.final_index) in *.
  destruct (NativeUnrTableRegistrationPhysical.builder_variables _ _ _ _ _ _ _ NativeKernelOrderedTable.Leaf
    Builder Empty) as (xs & vt & fields & _ & System & _ & _ & Length & _).
  assert (EmptyXs : xs = []).
  { destruct (scanned_rows count) as (rows & Eq).
    unfold St in Length. rewrite Eq in Length. apply length_zero_iff_nil. exact Length. }
  subst xs.
  assert (Vars : fetch M (NativeUnrTableDepth.variables_at a) = Some (NativeUnrTableDepth.variables []))
    by (eapply NativeCxxLogic.fetch_member;[exact System|reflexivity]).
  destruct (NativeUnrTablePathMove.try_index_exact (actual i) a arg clock key tail M n K [] Vars
    ltac:(unfold difference_max;cbn;lia)) as (fail & Test & _).
  change (NativeUnrTableClientPath.passage (actual i) [] (Running start K (State M n))
    (Running (NativeUnrTablePathMove.before_index a arg clock key tail) K (State M ix))) in Test.
  pose proof (NativeUnrTablePathMove.declare_index (actual i) a arg clock key tail M ix K [] Vars
    ltac:(unfold fits_index;cbn;lia)) as Born.
  rewrite Code in Born.
  destruct (NativeUnrCheckDelivery.through_charge i tau own h q read J value l t fees next z x es rho owner
    live (Running start K (State M n)) (Running reg F (State P (S ix))) [] Get Hit Ask End Run On At I
    ltac:(intros;exact I) (NativeUnrTableClientPath.passage_join _ _ _ _ _ _ Test Born) (or_introl eq_refl))
    as (gap & pt & rem & saved & Cut & Sent & Left & Here & Walk & View).
  assert (Extend : NativeCxxLogic.extends M P).
  { eapply NativeCxxLogic.extends_cons;[apply NativeCxxLogic.extends_refl|
      exact (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ At)|lia]. }
  destruct (push_before_load i tau own h q read J value l t fees next pt rem z rho owner saved F P (S ix)
    a (at_cell ix) key (at_cell (S clock)) ty field kind None cont leave w sign u [] _ _
    End Get Hit Ask Left Here View (NativeUnrCheckDelivery.unwind_suffix _ _ _ _ _ _ _ Safe Cut Sent)
    (NativeCxxLogic.fetch_extends _ _ _ _ System Extend) (NativeCxxLogic.fetch_extends _ _ _ _ Ty Extend)
    (NativeCxxLogic.fetch_extends _ _ _ _ Key Extend) (proj2 Valid))
    as (gap1 & pt1 & rem1 & saved1 & N & Cut1 & Sent1 & Left1 & Here1 & View1 & Put & Paid & Copies & Safe1).
  set (v := enc_of_term u) in *. set (c := NativeUnrTableCompared.after v (S ix)) in *.
  set (b := NativeUnrTableCompared.after v (S c)) in *.
  set (L := (b,Cell 0 v)::N). set (entry := NativeUnrBufferClient.declared v saved1).
  set (F1 := Automatic b :: F).
  set (local := NativeUnrTableRegistrationInput.term_live a (at_cell ix) (at_cell key)
    (at_cell (S clock)) (RClass 9%positive) ty field cont leave) in *.
  destruct (NativeUnrTableBuilder.declares_cell _ _ _ _ _ _ _ _ _ View1) as (Step & _ & Seen).
  destruct (NativeUnrTableRegistrationHost.variable_client i rho owner entry a (at_cell ix) (at_cell key)
    (at_cell (S clock)) (RClass 9%positive) ty field kind None last done leave
    (at_cell b) F1 (State L (S b)) Seen) as (Arrange & _ & Placed).
  set (resume := NativeUnrTableRegistrationFlow.after_variables a (at_cell ix) (at_cell key)
    (at_cell (S clock)) (RClass 9%positive) ty field kind None last done leave (at_cell b)).
  set (cmd := NativeUnrTableRegistrationFlow.vars_call a (at_cell ix) (at_cell key) resume).
  assert (Final : before_table (at_host i rho owner saved1 (Begin v local) F)
      [BeginCell v;Action Control] (at_host i (fun j => rho (S j)) owner entry cmd F1)).
  { econstructor;[exact Step|]. econstructor;[exact Arrange|constructor]. }
  destruct (NativeUnrCheckDelivery.quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Get Hit Ask End Left1 Here1 Final eq_refl I) as (mid & after & Cut2 & Sent2 & Left2 & Here2).
  exists (gap ++ gap1 ++ [BeginCell v;Action Control]),mid,after,entry,N,test,ok,bad,result,yes,no.
  split;[now rewrite Cut,Cut1,Cut2,!app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Sent (routed_join _ _ _ _ _ Sent1 Sent2))|].
  refine (conj Left2 (conj Here2 (conj Placed (conj Branch (conj Put (conj Paid (conj Copies _))))))).
  pose proof (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Builder Extend) as Frame.
  destruct (NativeUnrTablePathRank.pushed_builder _ _ _ _ _ _ _ _ _ _ _ _ Frame
    (NativeCxxLogic.fetch_extends _ _ _ _ Vars Extend) Put ltac:(unfold fits_index;cbn;lia) Width Valid)
    as [_ New].
  assert (Late : ix < b) by (unfold b,c,NativeUnrTableCompared.after;destruct (owns_storage v);lia).
  destruct (NativeUnrTableRegistrationPhysical.registered_variables _ _ _ _ Put) as [Spared Outside].
  split;[apply NativeUnrTablePathGuard.builder_above;[exact New|change (a < b);lia]|].
  split.
  - rewrite NativeCxxLogic.fetch_there by (change (ix <> b);lia).
    rewrite Outside by (change (ix <> a);lia). exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  - split.
    + rewrite NativeCxxLogic.fetch_there by (change (key <> b);lia).
      rewrite Outside by (change (key <> a);lia). exact (NativeCxxLogic.fetch_extends _ _ _ _ Key Extend).
    + split.
      * rewrite NativeCxxLogic.fetch_there by (change (a <> b);lia).
        rewrite Spared. exact (NativeCxxLogic.fetch_extends _ _ _ _ Empty Extend).
      * exact (NativeUnrCheckDelivery.unwind_suffix _ _ _ _ _ _ _ Safe1 Cut2 Sent2).
Qed.

Definition variable_absence i x es z owner a term ty n f key K M d w sign poly fs ds limits G St :=
  let env := NativeUnrTableBuildPrefixKey.prepared_env a term ty n f key in
  let ret := NativeUnrTableBuildPrefixKey.prepared_exit n in
  let cb := NativeUnrTableBuildMonomials.factor_callback env ret d w 0
    (NativeUnrTableBuildMonomials.first_route poly d) in
  let q := NativeUnrTablePathState.factor_slot (NativeUnrTablePathValue.item_at d 0 0) in
  let J := NativeUnrTableBuildPoly.expression_stack d K in
  let L := NativeUnrTableBuildPoly.expression_cells M d w sign poly 0 [] 0 in
  let u := Normalize.rfactors w sign fs in
  exists pre mid suffix P rest clock b rho live c,
    let N := (b,Cell 0 (enc_typed w sign u))::memory (NativeUnrTableRegistrationInput.frame_at a P clock true) in
    let F := Automatic b :: NativeUnrTableRegistrationInput.division_stack clock cb J in
    let call := NativeUnrTablePathFind.on_miss a (NativeUnrTablePathBorrow.borrowed ty q) clock b rest in
    let here := at_host i rho owner live call F in
    es = pre ++ suffix /\ runs x pre mid /\ runs mid suffix z /\
    NativeUnrTableRequests.at_client mid here /\ B.client_at i here (rho,Running call F (State N c)) /\ S b <= c /\
    S (S d) <= clock /\ S (S clock) <= b /\ a < clock /\
    kernel_function 443 = Some (NativeUnrTablePathRecurse.variable_method
      (NativeCxxSyntax.SSeq NativeUnrTablePathRecurse.find_stmt rest)) /\
    NativeUnrTableRegistrationInput.took_level a L (Nat.pred fuel_bound) P /\
    NativeKernelLinearValues.key_fits (w,sign,u) /\
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred (Nat.pred fuel_bound)) St /\
    fetch N (at_cell b) = Some (enc_typed w sign u) /\
    fetch N (NativeUnrTableRegistrationFlow.vars a) =
      Some (NativeUnrTableAgreement.map_value NativeUnrTableStored.T_variables []) /\
    fetch N ty = Some (NativeUnrTableArguments.type_value w sign) /\ root ty < b /\
    fetch N q = Some (NativeUnrTablePathProduct.factor_vector fs) /\
    NativeUnrCheckDelivery.no_unwind_at i mid suffix z /\
    variable_insertion i mid suffix z owner a ty q clock b w sign u F N c rho
      ds limits G (Nat.pred (Nat.pred fuel_bound)) St.

Lemma queried_absence : forall i init es z tau own h q read J value l t fees next
    start y tail owner a term ty n f key K M d w sign poly fs ds limits G count,
  let here := at_host i tau own h (Load q read) J in let St := NativeUnrCheckDelivery.scanned_builder count in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  NativeUnrTableRequests.at_client z here -> fetch (memory (src own h)) q = Some value ->
  Route.expression_load q value = Some (l,t) -> read value = Acquire fees next ->
  es = start ++ tail -> runs (Route.initial i init) start y ->
  variable_query i y tail z owner a term ty n f key K M d w sign poly fs ds limits G St ->
  variable_absence i y tail z owner a term ty n f key K M d w sign poly fs ds limits G St.
Proof.
  intros * Ready Ow Fit Earlier Prior End Read Hit Ask Cut Start
    (pre & x & suffix & P & rest & clock & b & rho & live & Split & Head & Tail & On & At &
      Late & Bound & Low & Site & Debit & Width & Valid & Builder & TypeAt & Old & Get & Safe).
  set (env := NativeUnrTableBuildPrefixKey.prepared_env a term ty n f key) in *.
  set (cb := NativeUnrTableBuildMonomials.factor_callback env
    (NativeUnrTableBuildPrefixKey.prepared_exit n) d w 0 (NativeUnrTableBuildMonomials.first_route poly d)) in *.
  set (field := NativeUnrTablePathState.factor_slot (NativeUnrTablePathValue.item_at d 0 0)) in *.
  set (F := Automatic b :: NativeUnrTableRegistrationInput.division_stack clock cb
    (NativeUnrTableBuildPoly.expression_stack d K)) in *.
  set (u := Normalize.rfactors w sign fs) in *.
  set (N := (b,Cell 0 (enc_typed w sign u))::memory (NativeUnrTableRegistrationInput.frame_at a P clock true)) in *.
  assert (Key : fetch N (at_cell b) = Some (enc_typed w sign u)).
  { unfold N,fetch. cbn [root at_cell lookup]. now rewrite Nat.eqb_refl. }
  assert (Empty : fetch N (NativeUnrTableRegistrationFlow.vars a) =
      Some (NativeUnrTableAgreement.map_value NativeUnrTableStored.T_variables [])).
  { destruct (scanned_rows count) as (rows & Eq).
    unfold St in Builder. rewrite Eq in Builder. exact (NativeUnrTableCacheMiss.initial_variables _ _ _ _ _ _ _ Builder). }
  destruct (absent_variable_at i init es z tau own h q read J value l t fees next
    (start ++ pre) x suffix owner a ty field clock rest w sign u b rho live F N
    Ready Ow Fit Earlier Prior End Read Hit Ask ltac:(now rewrite Cut,Split,app_assoc)
    (routed_join _ _ _ _ _ Start Head) Tail On At ltac:(lia) Site Valid Key Empty)
    as (events & mid & after & picks & out & c & Part & Sent & Left & Here & View & Time).
  exists (pre ++ events),mid,after,P,rest,clock,b,picks,out,c.
  split;[now rewrite Split,Part,app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Head Sent)|].
  pose proof (NativeUnrCheckDelivery.unwind_suffix _ _ _ _ _ _ _ Safe Part Sent) as Remain.
  refine (conj Left (conj Here (conj View (conj Time (conj Late (conj Bound (conj Low
    (conj Site (conj Debit (conj Valid (conj Builder (conj Key (conj Empty (conj TypeAt (conj Old
      (conj Get (conj Remain _))))))))))))))))).
  exact (register_before_load i tau own h q read J value l t fees next mid after z picks owner out F N c
    a ty field clock b w sign u ds limits G _ count rest End Read Hit Ask Left Here View Remain
    Site Builder Empty TypeAt Key ltac:(lia) Time Valid Width).
Qed.

Definition expression_entered i y owner a term ty n f key K M d w sign poly :=
  let env := NativeUnrTableBuildPrefixKey.prepared_env a term ty n f key in
  let ret := NativeUnrTableBuildPrefixKey.prepared_exit n in
  let cmd := NativeUnrTableBuildPoly.expression_body env ret d in
  let J := NativeUnrTableBuildPoly.expression_stack d K in
  let B0 := NativeUnrTableBuildPoly.expression_cells M d w sign poly 0 [] 0 in
  exists rho live, let start := at_host i rho owner live cmd J in
    NativeUnrTableRequests.at_client y start /\
    B.client_at i start (rho,Running cmd J (State B0 (S (S d)))).

Definition active_operand_at i init es z first :=
  exists owner a term ty n f key K M d w sign v ds limits G count ret J N cl env places,
    let poly := Normalize.read w sign v in
    let stack := Automatic a::J in let base := (a,cl)::N in
    let reject := NativeUnrTableBuildBoundary.system_exit (actual i) a ret stack base in
    let passed := NativeUnrTableBuildBoundary.system_pass (actual i) a ret stack base env places in
    let St := NativeUnrCheckDelivery.scanned_builder count in
    NativeUnrCheckSystem.system_owner i first owner a ret J N /\
    NativeUnrTableBuildBoundary.prior_expression a base M /\
    a < S key /\ S key < d /\ NativeKernelLinearValues.key_fits (w,sign,v) /\
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) St /\
    fetch M ty = Some (NativeUnrTableArguments.type_value w sign) /\ root ty <> a /\
    NativeUnrTableBuildBoundary.value_frame a n K M /\
    NativeUnrTableBuildBoundary.next_operand_after (actual i) a K M reject passed /\
    Syntax.int_ty_ok w sign = true /\ NativeKernelLinear.polynomial_fits w sign poly /\
    exists pre r p t u tail,
      let e := BeginCell (enc_expression [] 0) in
      es = pre ++ e :: tail /\ runs (Route.initial i init) pre (r,p) /\
      Route.stepP (r,p) = Some (e,(t,u)) /\ runs (t,u) tail z /\
      expression_entered i (t,u) owner a term ty n f key K M d w sign poly /\
      NativeUnrCheckSlots.initial_terms i init pre r p (S d) t /\
      ((fst poly = [] /\ NativeUnrTableOwnership.detached (fst r) = NativeKernelOrderedTable.Leaf /\
        saved_literal i init es z pre (t,u) owner a term ty n f key K M d w sign v poly
          ds limits G St reject passed) \/
       (exists fs cf ms, fst poly = (fs,cf)::ms /\
          variable_query i (t,u) tail z owner a term ty n f key K M d w sign poly fs ds limits G St /\
          variable_absence i (t,u) tail z owner a term ty n f key K M d w sign poly fs ds limits G St)).

Definition active_operand i init es z :=
  exists first, active_operand_at i init es z first.

Lemma resolve_at_load_with : forall (cover : B.point -> Prop -> Prop) (hold : B.point -> Prop) ctx im init es z tau own h q read J0 value l x fees next,
  let i := Check ctx im in let here := at_host i tau own h (Load q read) J0 in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) -> NativeUnrTableRequests.at_client z here ->
  fetch (memory (src own h)) q = Some value -> Route.expression_load q value = Some (l,x) ->
  read value = Acquire fees next ->
  (forall first P, cover first P -> hold first) ->
  settled_activity_with cover i init es z -> settled_activity_with cover i init es z /\
  exists first, hold first /\ active_operand_at i init es z first.
Proof.
  intros * Ready Ow Fit Earlier Prior End Get Hit Ask Keep Activity. split;[exact Activity|].
  destruct Activity as (start & entry & post & sigma & owner & mem & j & args & k & J1 &
    _ & _ & _ & _ & _ & _ & Probe & _ &
    count & a & term & ty & n & f & key & K & M & d & w & sign & v & ds & limits & G & ret & J & N & cl &
    Low & Time & Valid & Builder & Ty & Away & Frame & _ & Caller & _ & bound & cb & env & places & _ & Origin & _ &
    Take & Width & Size & pre & r & p & t & u & tail & rho & live & Part & Head & Step & Rest & At &
    View & _ & _ & Terms & Literal & Factor).
  exists (at_host i sigma owner mem (Invoke j args k) J1). split;[exact (Keep _ _ Probe)|].
  destruct (Origin n Frame) as (reply & frames & cells & names & slots & stamp & _ & _ & _ & _ & PriorCells & _).
  exists owner,a,term,ty,n,f,key,K,M,d,w,sign,v,ds,limits,G,count,ret,J,N,cl,env,places.
  split;[exact Caller|]. split;[exact PriorCells|].
  refine (conj Low (conj Time (conj Valid (conj Builder (conj Ty (conj Away (conj Frame
    (conj Take (conj Width (conj Size _)))))))))).
  exists pre,r,p,t,u,tail.
  refine (conj Part (conj Head (conj Step (conj Rest (conj _ (conj Terms _)))))).
  { exists rho,live. exact (conj At View). }
  destruct (fst (Normalize.read w sign v)) as [|[fs cf] ms] eqn:Shape.
  - left. exact (conj eq_refl (Literal eq_refl)).
  - right. exists fs,cf,ms. split;[reflexivity|].
    pose proof (query_entered ctx im tau own h q read J0 value l x fees next
      (t,u) tail z owner a term ty n f key K M d w sign _ fs ds limits G _
      Ow Fit End Get Hit Ask Width (Factor fs cf ms eq_refl)) as Query.
    split;[exact Query|].
    refine (queried_absence i init es z tau own h q read J0 value l x fees next
      (pre ++ [BeginCell (enc_expression [] 0)]) (t,u) tail owner a term ty n f key K M d w sign _ fs ds
      limits G count Ready Ow Fit Earlier Prior End Get Hit Ask _ _ Query).
    + now rewrite Part,<- app_assoc.
    + eapply routed_join;[exact Head|]. econstructor;[exact Step|constructor].
Qed.

Lemma resolve_at_load : forall ctx im init es z tau own h q read J0 value l x fees next,
  let i := Check ctx im in let here := at_host i tau own h (Load q read) J0 in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) -> NativeUnrTableRequests.at_client z here ->
  fetch (memory (src own h)) q = Some value -> Route.expression_load q value = Some (l,x) ->
  read value = Acquire fees next ->
  settled_activity i init es z -> settled_activity i init es z /\ active_operand i init es z.
Proof.
  intros * Ready Ow Fit Earlier Prior End Get Hit Ask Activity.
  destruct (resolve_at_load_with (fun _ P => P) (fun _ => True) ctx im init es z tau own h q read J0 value l x fees next
    Ready Ow Fit Earlier Prior End Get Hit Ask (fun _ _ _ => I) Activity) as (Kept & first & _ & Entered).
  exact (conj Kept (ex_intro _ first Entered)).
Qed.

Lemma operand_at_entry : forall ctx im init es R b site policy tau own h q f K,
  let i := Check ctx im in let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] policy,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) (Load q f) (src own h) ->
  NativeUnrCheckDelivery.charge_exits i init es z ->
  NativeUnrCheckDelivery.queries_completed i init es z ->
  forall prefix previous flag s post sigma held mem j args k J,
    let first := at_host i sigma held mem (Invoke j args k) J in
    let x := (previous,(A.outside flag s first,0)) in
    es = prefix ++ post -> runs (Route.initial i init) prefix x -> runs x post z ->
    NativeUnrCheckDelivery.classified_at_load i init es z prefix x post sigma held mem j args k J ->
    NativeUnrCheckDelivery.loaded_operand i init es z /\
    settled_activity i init es z /\ active_operand_at i init es z first.
Proof.
  intros * Ready Ow Fit Earlier Prior
    (value & l & term & fees & next & trace & r & w & t' & u' & rho' & held' & mem' & F' & Get & Hit & Ask & _)
    Exits Queries. intros * Cut Before After Class.
  pose proof (NativeUnrCheckDelivery.since_declaration ctx im init es z tau own h q f K
    value l term fees next prefix _ post _ held k J _ _ j args
    Ow Fit Get Hit Ask (ex_intro _ site eq_refl) (proj1 Exits) Cut Before (proj2 Class)) as Selected.
  split;[exact (NativeUnrCheckDelivery.include_operand _ _ _ _ _ _ _ Cut Before Selected)|].
  set (cover := fun start (P : Prop) => start = first /\ P).
  assert (Entry : settled_activity_with cover i init es z).
  { refine (receive_at_load_with cover i init es z Ready Ow Fit Earlier Prior Exits _).
    refine (NativeUnrCheckDelivery.read_after_first_with cover ctx im tau own h q f K value l term
      fees next init es z Ow Fit Get Hit Ask (ex_intro _ site eq_refl) (proj1 Exits)
      (fun _ _ proof => proj2 proof) _).
    refine (NativeUnrCheckDelivery.activity_before_with cover ctx im tau own h q f K value l term
      fees next init es z prefix previous flag s post sigma held mem j args k J
      Ow Fit Get Hit Ask (ex_intro _ site eq_refl) Cut Before After Class Queries Selected _).
    exact (fun _ proof => conj eq_refl proof). }
  destruct (resolve_at_load_with cover (fun start => start = first) ctx im init es z tau own h q f K value l term
    fees next Ready Ow Fit Earlier Prior (ex_intro _ site eq_refl) Get Hit Ask
    (fun _ _ proof => proj1 proof) Entry) as (_ & point0 & -> & Active).
  exact (conj (prior_activity (fun start => start = first) i init es z Entry) Active).
Qed.

Definition builder_put i init es z :=
  exists pre node e rest rho owner out K a field key idx k,
    let cmd := Invoke 137 [RLoc (NativeCxxValue.member (at_cell a) field);key;RLoc (at_cell idx)] k in
    es = pre ++ e :: rest /\ runs (Route.initial i init) pre node /\ runs node (e::rest) z /\
    Route.calling (snd node) = Some (at_host i rho owner out cmd K) /\
    ((field = F_values_ /\ exists b, key = RLoc (at_cell b)) \/
     (field = F_variables_ /\ exists b, key = RMove (at_cell b))).

From CppL Require NativeUnrTableFactorMiss NativeUnrTableFactorLookup NativeUnrTableLiteralReturn.

Lemma charge_terminal : forall i init (es : list event) R b site policy tau owner h q f K v l x ds resume,
  let p := at_host i tau owner h (Load q f) K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] policy,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  checking i -> fetch (memory (src owner h)) q = Some v ->
  Route.expression_load q v = Some (l,x) -> f v = Acquire ds resume ->
  NativeUnrTableFactorMiss.client_terminal i init (List.length es) z p NativeUnrTableFactorSave.after_payment.
Proof.
  intros * Ready Ow Fit Earlier Check Read Hit Ask.
  assert (End : NativeUnrTableRequests.at_client z p) by (exists site;reflexivity).
  split;[exact End|]. split.
  - intros first events final mid tail Walk Free Later Run Here.
    exact (NativeUnrCheckDelivery.quiet_before_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Read Hit Ask End Run Here Walk Free Later).
  - intros * Len Beg Tail Here At Fail.
    assert (Earlier' : NativeUnrTableAlive.earlier i init (List.length (pre ++ suffix))).
    { intros pi path r pt d Lt. apply Earlier. rewrite length_app in Lt. lia. }
    refine (NativeUnrCheckDelivery.earlier_unwind i init (pre ++ suffix) R b site policy tau owner h
      q f K v l x ds resume Ready Ow Fit Earlier' Check Read Hit Ask
      pre y suffix _ _ _ _ _ _ eq_refl Beg Tail _ At Fail).
    exists out. now rewrite Here.
Qed.

Definition indexed_receipt i init es z pre node e rest rho owner out F a b idx k :=
  let cmd := Invoke 137 [RLoc (NativeUnrTableRegistrationFlow.vars a);RMove (at_cell b);RLoc (at_cell idx)] k in
  let first := at_host i rho owner out cmd F in
  exists M c w sign u ds limits G r St vt path mid suffix site tau saved N d answer,
    let target := (tau,Running (k answer) F (State N d)) in
    let final := at_host i tau owner saved (k answer) F in
    B.client_at i first (rho,Running cmd F (State M c)) /\
    NativeKernelLinearValues.key_fits (w,sign,u) /\ fetch M (at_cell b) = Some (enc_typed w sign u) /\
    fetch M (at_cell idx) = Some (V_index 0) /\
    e::rest = path ++ suffix /\ runs node path mid /\ runs mid suffix z /\
    NativeUnrTableFactorMiss.member_receipt node first path mid site final /\
    B.client_at i final target /\ c <= d /\
    NativeUnrTableRegistrationFlow.recorded a b vt (enc_typed w sign u) 0 M N /\
    fetch N (NativeUnrTableRegistrationFlow.vars a) =
      Some (NativeUnrTableAgreement.map_value NativeUnrTableStored.T_variables [(enc_typed w sign u,V_index 0)]) /\
    NativeKernelLinear.builder_at M a ds limits G r (NativeUnrTablePathRank.pushed_state St w sign u) /\
    NativeKernelLinear.builder_at N a ds limits G r (NativeUnrTablePathRank.indexed_state St w sign u) /\
    NativeUnrTableFactorLookup.variables_recorded i init es z a N (pre ++ path) /\
    (forall p ps, NativeUnrTableExpressionFrame.stored_terms (fst (fst node)) p ps ->
      NativeUnrTableExpressionFrame.stored_terms (fst (fst mid)) p ps).

Definition accepted_at i init es z pre node :=
  exists e rest rho owner out K a field key idx k,
    let cmd := Invoke 137 [RLoc (NativeCxxValue.member (at_cell a) field);key;RLoc (at_cell idx)] k in
    es = pre ++ e :: rest /\ runs (Route.initial i init) pre node /\ runs node (e::rest) z /\
    Route.calling (snd node) = Some (at_host i rho owner out cmd K) /\
    ((field = F_values_ /\ exists b, key = RLoc (at_cell b) /\
        exists F d term ty n f L x c, idx = S d /\ K = NativeUnrTableBuildPoly.expression_stack d F /\
        NativeUnrTableFactorSave.cache_result i init es z a pre node rho owner out F d term ty n f b L 0 [] x c) \/
     (field = F_variables_ /\ exists b, key = RMove (at_cell b) /\
        indexed_receipt i init es z pre node e rest rho owner out K a b idx k)).

Definition accepted_put i init es z :=
  exists pre node, accepted_at i init es z pre node.

Definition accepted_on i init es z pre node a :=
  accepted_at i init es z pre node /\
  exists rho owner out K field key idx k,
    let cmd := Invoke 137 [RLoc (NativeCxxValue.member (at_cell a) field);key;RLoc (at_cell idx)] k in
    Route.calling (snd node) = Some (at_host i rho owner out cmd K).

Definition operand_put_at i init es z first :=
  exists owner a term ty n f key K M d w sign poly ds limits G count pre r p t u tail gap node,
    let e := BeginCell (enc_expression [] 0) in
    let start := pre ++ e :: gap in
    (exists ret J N cl, NativeUnrCheckSystem.system_owner i first owner a ret J N /\
      NativeUnrTableBuildBoundary.prior_expression a ((a,cl)::N) M) /\
    insertion_frame i node a M d /\
    a < S key /\ S key < d /\
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound)
      (NativeUnrCheckDelivery.scanned_builder count) /\
    NativeUnrTableBuildBoundary.value_frame a n K M /\
    es = pre ++ e :: tail /\ runs (Route.initial i init) pre (r,p) /\
    Route.stepP (r,p) = Some (e,(t,u)) /\ runs (t,u) tail z /\
    expression_entered i (t,u) owner a term ty n f key K M d w sign poly /\
    NativeUnrCheckSlots.initial_terms i init pre r p (S d) t /\
    runs (t,u) gap node /\ accepted_on i init es z start node a.

Definition operand_put i init es z :=
  exists owner a term ty n f key K M d w sign poly ds limits G count pre r p t u tail gap node,
    let e := BeginCell (enc_expression [] 0) in
    let start := pre ++ e :: gap in
    a < S key /\ S key < d /\
    NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound)
      (NativeUnrCheckDelivery.scanned_builder count) /\
    NativeUnrTableBuildBoundary.value_frame a n K M /\
    es = pre ++ e :: tail /\ runs (Route.initial i init) pre (r,p) /\
    Route.stepP (r,p) = Some (e,(t,u)) /\ runs (t,u) tail z /\
    expression_entered i (t,u) owner a term ty n f key K M d w sign poly /\
    NativeUnrCheckSlots.initial_terms i init pre r p (S d) t /\
    runs (t,u) gap node /\ accepted_on i init es z start node a.

Lemma indexed_put_at : forall i init es z R w sign u a b idx M c ds limits G r count
    prefix node e rest rho owner out F resume,
  let St := NativeUnrCheckDelivery.scanned_builder count in
  let cmd := NativeUnrTableRegistrationFlow.vars_call a (at_cell idx) (at_cell b) resume in
  let first := at_host i rho owner out cmd F in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  NativeUnrTableFactorMiss.client_terminal i init (List.length es) z R NativeUnrTableFactorSave.after_payment ->
  es = prefix ++ e :: rest -> runs (Route.initial i init) prefix node -> runs node (e::rest) z ->
  NativeUnrTableRequests.at_client node first -> B.client_at i first (rho,Running cmd F (State M c)) ->
  NativeKernelLinearValues.key_fits (w,sign,u) -> a < b ->
  NativeKernelLinear.builder_at M a ds limits G r (NativeUnrTablePathRank.pushed_state St w sign u) ->
  fetch M (at_cell idx) = Some (V_index 0) -> fetch M (at_cell b) = Some (enc_typed w sign u) ->
  fetch M (NativeUnrTableRegistrationFlow.vars a) =
    Some (NativeUnrTableAgreement.map_value NativeUnrTableStored.T_variables []) ->
  (forall n bits cmd, resume <> NativeUnrLibrary.turn_number (S n) bits (fun _ => cmd)) ->
  (forall tau saved result, NativeUnrTableFactorSave.after_payment
    (NativeUnrTablePickedHost.response_point (actual i) tau owner saved (fun _ => resume) F result 0)) ->
  accepted_on i init es z prefix node a.
Proof.
  intros * Ready Ow Fit Earlier Prior End Cut Begin Rest Here At Valid Older Builder Index Key Empty Plain Paid.
  assert (Len : List.length prefix + List.length (e::rest) <= List.length es)
    by now rewrite Cut,length_app.
  destruct (NativeUnrCheckSlots.table_entry_at _ _ _ Ready Ow Fit Earlier prefix node first
    ltac:(lia) Begin Here eq_refl) as (flag & old & Shape).
  assert (Call : Route.calling (snd node) = Some first) by (rewrite Shape;reflexivity).
  destruct node as [data state].
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  destruct (NativeUnrTableFactorMiss.indexed_write_during _ i init _ Ready Ow Fit Earlier Prior
    prefix data state e rest z R rho owner out F a b idx 0 M c w sign u fields resume Len Begin
    Call Rest End Paid At Valid Obj Key Index ltac:(unfold fits_index;cbn;lia) Plain)
    as (vt & path & mid & suffix & site & tau & saved & N & d & reply &
      Receipt & Part & Head & Tail & Back & Save & Done & Time & Vars & Record & Terms & Other &
      (_ & _ & Written) & Success).
  destruct reply as [answer|err];[|contradiction].
  assert (EmptyRows : NativeKernelOrderedTable.rows vt = []).
  { rewrite Empty in Vars. unfold NativeUnrTableAgreement.map_value in Vars. now injection Vars. }
  destruct (scanned_rows count) as (rows & Eq).
  pose proof (proj2 Success _ _ _ _ _ Builder ltac:(unfold St;rewrite Eq;reflexivity)
    ltac:(unfold St;rewrite Eq;reflexivity) Older) as Updated.
  split.
  2: { exists rho,owner,out,F,F_variables_,(RMove (at_cell b)),idx,(fun _ => resume). exact Call. }
  exists e,rest,rho,owner,out,F,a,F_variables_,(RMove (at_cell b)),idx,(fun _ => resume).
  refine (conj Cut (conj Begin (conj Rest (conj Call (or_intror (conj eq_refl
    (ex_intro _ b (conj eq_refl _)))))))).
  exists M,c,w,sign,u,ds,limits,G,r,St,vt,path,mid,suffix,site,tau,saved,N,d,answer.
  refine (conj At (conj Valid (conj Key (conj Index (conj Part (conj Head (conj Tail
    (conj Receipt (conj Done (conj Time (conj Record (conj (proj1 Success EmptyRows)
    (conj Builder (conj Updated (conj (Written es Cut eq_refl) Terms))))))))))))))).
Qed.

Lemma indexed_put : forall i init es z R w sign u a b idx M c ds limits G r count
    prefix node e rest rho owner out F resume,
  let St := NativeUnrCheckDelivery.scanned_builder count in
  let cmd := NativeUnrTableRegistrationFlow.vars_call a (at_cell idx) (at_cell b) resume in
  let first := at_host i rho owner out cmd F in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  NativeUnrTableFactorMiss.client_terminal i init (List.length es) z R NativeUnrTableFactorSave.after_payment ->
  es = prefix ++ e :: rest -> runs (Route.initial i init) prefix node -> runs node (e::rest) z ->
  NativeUnrTableRequests.at_client node first -> B.client_at i first (rho,Running cmd F (State M c)) ->
  NativeKernelLinearValues.key_fits (w,sign,u) -> a < b ->
  NativeKernelLinear.builder_at M a ds limits G r (NativeUnrTablePathRank.pushed_state St w sign u) ->
  fetch M (at_cell idx) = Some (V_index 0) -> fetch M (at_cell b) = Some (enc_typed w sign u) ->
  fetch M (NativeUnrTableRegistrationFlow.vars a) =
    Some (NativeUnrTableAgreement.map_value NativeUnrTableStored.T_variables []) ->
  (forall n bits cmd, resume <> NativeUnrLibrary.turn_number (S n) bits (fun _ => cmd)) ->
  (forall tau saved result, NativeUnrTableFactorSave.after_payment
    (NativeUnrTablePickedHost.response_point (actual i) tau owner saved (fun _ => resume) F result 0)) ->
  accepted_put i init es z.
Proof.
  intros * Ready Ow Fit Earlier Prior End Cut Begin Rest Here At Valid Older Builder Index Key Empty Plain Paid.
  exists prefix,node.
  exact (proj1 (indexed_put_at i init es z R w sign u a b idx M c ds limits G r count
    prefix node e rest rho owner out F resume Ready Ow Fit Earlier Prior End Cut Begin Rest Here
    At Valid Older Builder Index Key Empty Plain Paid)).
Qed.

Lemma put_at_origin : forall i init es z R first,
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  NativeUnrTableFactorMiss.client_terminal i init (List.length es) z R NativeUnrTableFactorSave.after_payment ->
  NativeUnrTablePickedHost.at_table R = false ->
  active_operand_at i init es z first -> operand_put_at i init es z first.
Proof.
  intros * Ready Ow Fit Earlier Prior End Off
    (owner & a & term & ty & n & f & key & K & M & d & w & sign & v & ds & limits & G & count &
     ret & J & N & cl & env & places & Caller & PriorCells & Early & Clock & _ & Model & _ & _ & Frame & _ & _ & _ &
     pre & r & p & t & u & tail & Cut & Begin & Step & Rest & Entered & Terms & Choice).
  exists owner,a,term,ty,n,f,key,K,M,d,w,sign,(Normalize.read w sign v),ds,limits,G,count,pre,r,p,t,u,tail.
  assert (Origin : exists ret0 J0 N0 cl0, NativeUnrCheckSystem.system_owner i first owner a ret0 J0 N0 /\
      NativeUnrTableBuildBoundary.prior_expression a ((a,cl0)::N0) M).
  { exists ret,J,N,cl. exact (conj Caller PriorCells). }
  destruct Choice as [Saved|Indexed].
  - destruct Saved as (_ & _ & steps & rho & out & clock & node & e & rest & Part & Head & Tail & Call & Window & Result & _).
    set (cont := NativeUnrTableSave.save_resume
      (NativeUnrTableBuildPoly.expression_names (NativeUnrTableBuildPrefixKey.prepared_env a term ty n f key) d)
      (fun u => Leave (NativeUnrTableBuildPrefixKey.prepared_exit n u))) in *.
    exists steps,node.
    split;[exact Origin|]. split;[exact Window|].
    refine (conj Early (conj Clock (conj Model (conj Frame (conj Cut (conj Begin
      (conj Step (conj Rest (conj Entered (conj Terms (conj Head _))))))))))).
    split.
    2: { exists rho,owner,out,(NativeUnrTableBuildPoly.expression_stack d K),F_values_,(RLoc (at_cell key)),(S d),cont.
         exact Call. }
    exists e,rest,rho,owner,out,
      (NativeUnrTableBuildPoly.expression_stack d K),a,F_values_,(RLoc (at_cell key)),(S d),cont.
    split;[exact Part|]. split.
    { refine (routed_join _ _ _ _ _ Begin _). econstructor;eassumption. }
    refine (conj Tail (conj Call (or_introl (conj eq_refl (ex_intro _ key (conj eq_refl _)))))).
    do 9 eexists. exact (conj eq_refl (conj eq_refl Result)).
  - destruct Indexed as (fs & cf & ms & _ & _ & gap & mid & suffix & P & body & clock & b & rho & live & c &
      Split & Sent & Left & _ & _ & _ & _ & Age & Low & _ & Took & Valid & _ & _ & _ & _ & _ & _ & _ &
      events & node & after & out & Q & test & ok & bad & result & yes & no &
      Part & Head & Tail & On & At & _ & Add & _ & _ & Builder & Index & Key & Empty & _).
    destruct after as [|e rem].
    { assert (Eq : node = z) by now inversion Tail. subst node.
      destruct On as [s0 Here], (proj1 End) as [s1 Last]. rewrite Last in Here.
      injection Here as _ Eq. rewrite Eq in Off. discriminate Off. }
    set (prefix := pre ++ BeginCell (enc_expression [] 0) :: (gap ++ events)).
    assert (Whole : es = prefix ++ e :: rem).
    { unfold prefix. rewrite Cut,Split,Part,<- app_assoc. cbn [List.app]. now rewrite app_assoc. }
    assert (Start : runs (Route.initial i init) prefix node).
    { unfold prefix. refine (routed_join _ _ _ _ _ Begin _). econstructor;[exact Step|].
      exact (routed_join _ _ _ _ _ Sent Head). }
    exists (gap ++ events),node.
    split;[exact Origin|]. split.
    { eexists _,owner,out,_,_,_,_,w,sign,(Normalize.read w sign v),0%Z.
      split;[exact On|]. split;[exact At|].
      split;[exact (indexed_frame a _ b c clock w sign _ _ P Q Took Add _)|].
      exact (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder). }
    refine (conj Early (conj Clock (conj Model (conj Frame (conj Cut (conj Begin
      (conj Step (conj Rest (conj Entered (conj Terms (conj (routed_join _ _ _ _ _ Sent Head) _))))))))))).
    refine (indexed_put_at i init es z R w sign _ a b (S c) _ _ ds limits G _ count
      prefix node e rem _ owner out _ _ Ready Ow Fit Earlier Prior End Whole Start Tail On At Valid
      ltac:(lia) Builder Index Key Empty _ _).
    + intros;discriminate.
    + intros picks saved [x|ex];exact I.
Qed.

Lemma put_at_operand : forall i init es z R,
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  NativeUnrTableFactorMiss.client_terminal i init (List.length es) z R NativeUnrTableFactorSave.after_payment ->
  NativeUnrTablePickedHost.at_table R = false ->
  active_operand i init es z -> operand_put i init es z.
Proof.
  intros * Ready Ow Fit Earlier Prior End Off [first Active].
  destruct (put_at_origin i init es z R first Ready Ow Fit Earlier Prior End Off Active)
    as (owner & a & arg & ty & n & g & key & F & M & d & w & sign & poly & ds & limits & G & count &
      pre & r & pt & t & u & tail & gap & node & _ & _ & Put).
  exists owner,a,arg,ty,n,g,key,F,M,d,w,sign,poly,ds,limits,G,count,pre,r,pt,t,u,tail,gap,node. exact Put.
Qed.

Lemma accepted_in_system : forall ctx im init es R b site policy tau own h q f K,
  let i := Check ctx im in let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] policy,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) (Load q f) (src own h) ->
  forall prefix previous flag s post sigma held mem j args k J,
    let first := at_host i sigma held mem (Invoke j args k) J in
    let x := (previous,(A.outside flag s first,0)) in
    es = prefix ++ post -> runs (Route.initial i init) prefix x -> runs x post z ->
    NativeUnrCheckDelivery.classified_at_load i init es z prefix x post sigma held mem j args k J ->
    exists start node a, next (src held mem) < a /\ accepted_on i init es z start node a.
Proof.
  intros * Ready Ow Fit Earlier Prior Request. intros * Cut Before After Class.
  assert (Run : runs (Route.initial i init) es z).
  { rewrite Cut. exact (routed_join _ _ _ _ _ Before After). }
  pose proof (NativeUnrCheckDelivery.request_exits i init es R b site policy tau own h q f K
    I Ready Ow Fit Earlier Run Request) as Exits.
  pose proof (NativeUnrCheckDelivery.completed_before_request i init es R b site policy tau q f K own h
    Ready Ow Fit Earlier Prior Request) as Queries.
  destruct (operand_at_entry ctx im init es R b site policy tau own h q f K Ready Ow Fit Earlier Prior
    Request Exits Queries prefix previous flag s post sigma held mem j args k J Cut Before After Class)
    as (_ & _ & Active).
  destruct Request as (v & l & term & ds & resume & _ & _ & _ & _ & _ & _ & _ & _ & _ & Read & Hit & Ask & _).
  pose proof (charge_terminal i init es R b site policy tau own h q f K v l term ds resume
    Ready Ow Fit Earlier I Read Hit Ask) as End.
  destruct (put_at_origin i init es z p first Ready Ow Fit Earlier Prior End eq_refl Active)
    as (owner & a & arg & ty & n & g & key & F & M & d & w & sign & poly & decls & limits & G & count &
      pre & r & pt & t & u & tail & gap & node & (ret & stack & N & cl &
        (sigma0 & h0 & pc & rows & goal & pl & locals & k0 & J0 & handler & Same & Low & _) & _) &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Accepted).
  exists (pre ++ BeginCell (enc_expression [] 0) :: gap),node,a. split;[|exact Accepted].
  assert (Equal : held = owner /\ mem = h0) by (unfold first in Same;injection Same;intros;split;assumption).
  destruct Equal as [-> ->]. exact Low.
Qed.

Lemma active_put : forall i init es z R,
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  NativeUnrTableFactorMiss.client_terminal i init (List.length es) z R NativeUnrTableFactorSave.after_payment ->
  NativeUnrTablePickedHost.at_table R = false ->
  active_operand i init es z -> accepted_put i init es z.
Proof.
  intros * Ready Ow Fit Earlier Prior End Off Active.
  destruct (put_at_operand i init es z R Ready Ow Fit Earlier Prior End Off Active)
    as (owner & a & term & ty & n & f & key & K & M & d & w & sign & poly & ds & limits & G & count &
      pre & r & p & t & u & tail & gap & node & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Accepted & _).
  exists (pre ++ BeginCell (enc_expression [] 0) :: gap),node. exact Accepted.
Qed.

Definition settled_load i init es z :=
  pending_load i init es z /\ NativeUnrCheckDelivery.settled i init es z /\
  NativeUnrCheckDelivery.queries_completed i init es z /\ NativeUnrCheckDelivery.charge_exits i init es z /\
  NativeUnrCheckCache.read_cache i init es z /\ caller_age i init es z /\ after_declaration i init es z /\
  NativeUnrCheckSlots.allocated i init es z /\ NativeUnrCheckSlots.routed_headers i init es z /\
  NativeUnrCheckDelivery.loaded_operand i init es z /\ settled_activity i init es z /\
  (exists first, entry_heap i init es z first /\ active_operand_at i init es z first) /\
  accepted_put i init es z.

Lemma settled_operand : forall i init es z R,
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  NativeUnrTableFactorMiss.client_terminal i init (List.length es) z R NativeUnrTableFactorSave.after_payment ->
  NativeUnrTablePickedHost.at_table R = false ->
  settled_load i init es z -> operand_put i init es z.
Proof.
  intros * Ready Ow Fit Earlier Prior End Off (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (first & _ & Active) & _).
  exact (put_at_operand i init es z R Ready Ow Fit Earlier Prior End Off (ex_intro _ first Active)).
Qed.

Lemma accepted_builder_put : forall i init es z, accepted_put i init es z -> builder_put i init es z.
Proof.
  intros * (pre & node & e & rest & rho & owner & out & K & a & field & key & idx & k &
    Cut & Before & After & Call & Kind).
  exists pre,node,e,rest,rho,owner,out,K,a,field,key,idx,k.
  refine (conj Cut (conj Before (conj After (conj Call _)))).
  destruct Kind as [(Eq & b & Move & _)|(Eq & b & Move & _)].
  - left. exact (conj Eq (ex_intro _ b Move)).
  - right. exact (conj Eq (ex_intro _ b Move)).
Qed.

Lemma settled_put : forall i init es z, settled_load i init es z -> builder_put i init es z.
Proof.
  intros * (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Accepted).
  exact (accepted_builder_put _ _ _ _ Accepted).
Qed.

Theorem request_settled : forall ctx im init es R b site u tau cmd K own h,
  let i := Check ctx im in let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
  NativeUnrTableOrigin.receivers_before i init (List.length es) ->
  (forall q f, cmd = Load q f -> ~ settled_load i init es z) ->
  forall prefix e post previous flag s path picks held mem j args k J,
  let call := Invoke j args k in let first := at_host i picks held mem call J in
  let x := (previous,(A.outside flag s first,0)) in
  let now := (picks,Running call J (src held mem)) in let M := memory (src held mem) in
  es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
  reached i init path now -> B.observes i first now -> kept i (snd now) ->
  boundary j -> bound_call M j args ->
  ((j = system /\ flag = false /\ before_table (B.initial i init) prefix first) \/
    (at_table p = true /\ returned_translation i init es z (S (List.length post)))) ->
  (at_table p = true -> system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) -> False) ->
  False.
Proof.
  intros * Ready Ow Fit Earlier Request Prior Missing.
  refine (request_inputs ctx im init es R b site u tau cmd K own h Ready Ow Fit Earlier Request _).
  intros q f Eq Pending. apply (Missing q f Eq). split;[exact Pending|].
  pose proof Pending as (prefix & e & post & prev & flag & s & path & picks & held & mem & j & args & k & J &
    Cut & Before & After & Past & Seen & Safe & _ & Bound & _ & _ & Class & _).
  subst cmd.
  assert (Run : runs (Route.initial i init) es z).
  { rewrite Cut. exact (NativeUnrTableBufferFrame.routed_join _ _ _ _ _ Before After). }
  pose proof (NativeUnrCheckDelivery.request_exits i init es R b site u tau own h q f K
    I Ready Ow Fit Earlier Run Request) as Exits.
  pose proof (NativeUnrCheckDelivery.completed_before_request i init es R b site u tau q f K own h
    Ready Ow Fit Earlier Prior Request) as Queries.
  split.
  - exact (NativeUnrCheckDelivery.settled_request i init es R b site u tau q f K own h
      Ready Ow Fit Earlier Prior Run Request).
  - split.
    + exact Queries.
    + split.
      * exact Exits.
      * split.
        -- exact (NativeUnrCheckCache.classify_cache i init es R b site u tau q f K own h
            Ready I Ow Fit Earlier Prior Request prefix _ (e::post) picks held mem j args k J
            Cut Before After Class).
        -- split.
           ++ exact (copy_after_caller ctx im init es R b site u tau q f K own h Ready Ow Earlier Request).
           ++ split.
              ** exact (copy_after_builder ctx im init es R b site u tau q f K own h
                   Ready Ow Fit Earlier Request Pending).
              ** pose proof (NativeUnrCheckSlots.charged_slot i init es R b site u tau q f K own h
                   Ready I Ow Fit Earlier Run Request) as Slots.
                 split;[exact Slots|]. split.
                 --- exact (NativeUnrCheckSlots.charged_headers i init es R b site u tau q f K own h
                       Ready Ow Fit Earlier Prior Slots).
                 --- destruct (operand_at_entry ctx im init es R b site u tau own h q f K
                       Ready Ow Fit Earlier Prior Request Exits Queries prefix prev flag s (e::post)
                       picks held mem j args k J Cut Before After Class) as (Loaded & Activity & Active).
                     refine (conj Loaded (conj Activity (conj _ _))).
                     +++ exists (at_host i picks held mem (Invoke j args k) J).
                         split;[|exact Active].
                         exact (entering_heap i init es z prefix _ _ path picks held mem j args k J
                           Ow Cut Before After Past Seen (conj Seen (conj eq_refl eq_refl)) (or_introl Safe) Bound).
                     +++ destruct Request as (value & l & term & fees & next & trace & r & w & t' & u' & rho' &
                           held' & mem' & F' & Get & Hit & Ask & _).
                         refine (active_put i init es z (at_host i tau own h (Load q f) K) Ready Ow Fit Earlier Prior _ _
                           (ex_intro _ _ Active)).
                         { exact (charge_terminal i init es R b site u tau own h q f K value l term fees next
                             Ready Ow Fit Earlier I Get Hit Ask). }
                         reflexivity.
Qed.

From CppL Require NativeUnrTableLastCache NativeUnrTableCache NativeUnrTableCacheOrigin
  NativeUnrTableRowAccess NativeUnrTableDonors NativeUnrSource.

(* Retain the same declaration and its routed prefix when a table
   invocation is followed by a load from the surviving Builder. *)
Definition live_builder_prefix i init es z a :=
  exists first mid tail s, es = first ++ tail /\ runs mid tail z /\
    NativeUnrTableLastCache.builder_lifetime i init first mid s a.

Lemma builder_at_read : forall i init es R b site policy tau own h q f K a,
  let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] policy,0)) in
  live_builder_prefix i init es z a ->
  In a (map fst (memory (src own h))) ->
  NativeUnrTableLastCache.builder_lifetime i init es z (src own h) a.
Proof.
  intros * (first & mid & tail & s & Cut & Rest &
    pre & U & old & flag & label & c & notes & choices & m & E & rho & pc & pl & loc &
    lo & count & k & J & owner & saved & e & t & w & post & data & active & name &
    which & digits & cmd & stack & held & mem & Split & Prefix & Step & End & _ & _ & Root & _) Live.
  exists pre,U,old,flag,label,c,notes,choices,m,E,rho,pc,pl,loc,lo,count,k,J,owner,saved,e,t,w,
    (post ++ tail),R,b,site,policy,tau,(Load q f),K,own,h.
  split;[now rewrite Cut,Split,<-app_assoc|].
  exact (conj Prefix (conj Step (conj (routed_join _ _ _ _ _ End Rest)
    (conj eq_refl (conj eq_refl (conj Root Live)))))).
Qed.

Local Abbreviation cached_row a g j :=
  (NativeUnrSource.row_at (NativeUnrTableAgreement.stamped g (NativeCxxValue.member (at_cell a) F_values_)) j).
Local Abbreviation cache_item a g j := (NativeCxxValue.member (cached_row a g j) s_second).

Definition known_copy i init es z active pre R s q (f : value -> command) :=
  (exists raw l x ds next,
    fetch (memory s) q = Some raw /\ Route.expression_load q raw = Some (l,x) /\
    f raw = Acquire ds next /\ NativeUnrTableDonors.own_copy R s l x ds) \/
  exists a g j k ret raw,
    (a = active \/ live_builder_prefix i init es z a) /\
    NativeUnrTableFactorSave.recorded_cache i init es z a (memory s) pre /\
    NativeUnrTableCache.reads_cached ret k /\ Load q f = k (RLoc (cached_row a g j)) /\
    fetch (memory s) q = Some raw.

Lemma known_origin : forall i init es R b site policy tau own h q f K active,
  let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] policy,0)) in
  (forall g j, q = cache_item active g j ->
    NativeUnrTableLastCache.builder_lifetime i init es z (src own h) active) ->
  known_copy i init es z active es (fst R) (src own h) q f ->
  NativeUnrTableRowAccess.row_origin i init (List.length es) (fst R) (Load q f) (src own h).
Proof.
  intros * Life [(raw & l & x & ds & next & Read & Hit & Ask & Owned)|
    (a & g & j & k & ret & raw & Source & Recorded & Callback & Eq & Read)].
  - left;left. intros v l' x' fees next' Read' Hit' Ask' _.
    rewrite Read in Read'. injection Read' as <-. rewrite Hit in Hit'. injection Hit' as <- <-.
    rewrite Ask in Ask'. now injection Ask' as <- _.
  - destruct (Callback (cached_row a g j)) as (load & Next & _).
    assert (At : q = cache_item a g j) by (rewrite Next in Eq; now injection Eq).
    assert (Live : NativeUnrTableLastCache.builder_lifetime i init es z (src own h) a).
    { destruct Source as [->|Start];[exact (Life _ _ At)|].
      rewrite At in Read.
      exact (builder_at_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start (proj1 (NativeUnrCheckCache.cached_visible _ _ _ _ _ Read))). }
    left;right. exists a. split.
    + left;left;left. apply (Recorded _ Live);[|reflexivity].
      intros prefix y rho owner out F id args cont Beg Short From. lia.
    + right;right. exists g,j,k,ret. now split.
Qed.

Lemma load_not_payment : forall i tau own h q f K n ds p,
  NativeUnrTablePickedHost.non_table_step (at_host i tau own h (Load q f) K) <>
    Some (RequestAt n 0 ds,p).
Proof.
  intros * One. apply NativeUnrTablePickedHost.non_table_step_exact in One as [_ Step].
  unfold B.stepP,B.advance,ppace,pstep in Step. cbn [fst snd pperform] in Step.
  destruct (whole own q);[discriminate|].
  destruct (NativeUnrBufferMachine.resolve _ _ _ _) as [l|];[|discriminate].
  destruct (NativeUnrBufferMachine.spot_fetch _ _) as [[]|];discriminate.
Qed.

Lemma payment_prefix : forall i tau own h q f K z,
  NativeUnrTableRequests.at_client z (at_host i tau own h (Load q f) K) ->
  forall first n ds final,
  let bill := [Action Access; RequestAt n 0 ds] in
  before_table first bill final ->
  forall r site tail, let start := (r,(A.outside false site first,0)) in
    runs start tail z -> tail <> [] ->
    exists data rest, let mid := (data,(A.outside false site final,0)) in
      tail = bill ++ rest /\ runs start bill mid /\ runs mid rest z.
Proof.
  intros * [current End] first n ds final bill Walk r site tail start Run Nonempty.
  destruct (NativeUnrCheckSystem.client_cut _ _ _ Walk start tail z Run (ex_intro _ site eq_refl))
    as [([data point] & rest & Split & Head & More & _)|(last & after & Split & Ne & [s Here] & _ & Suffix)].
  - pose proof (NativeUnrTableExpressionFrame.unarmed_gap _ _ _ Walk start site _ eq_refl Head) as At.
    cbn [snd] in At. subst point. exists data,rest. exact (conj Split (conj Head More)).
  - exfalso. rewrite End in Here. injection Here as _ <-. unfold bill in Split.
    destruct tail as [|e [|u tail]];[contradiction| |].
    + injection Split as _ <-. inversion Suffix as [|? j mid fs ? Step More];subst j fs.
      exact (load_not_payment _ _ _ _ _ _ _ _ _ _ Step).
    + injection Split as _ _ Eq. symmetry in Eq. apply app_eq_nil in Eq as [_ ->]. contradiction.
Qed.

Definition charged_copies i init es z :=
  exists active, NativeUnrCheckCache.cache_birth i init es z active /\
    forall pre r site tau own h K q f tail n ds final,
      let first := at_host i tau own h (Load q f) K in
      let start := (r,(A.outside false site first,0)) in
      let bill := [Action Access; RequestAt n 0 ds] in
      es = pre ++ tail -> runs (Route.initial i init) pre start -> runs start tail z ->
      known_copy i init es z active pre (fst r) (src own h) q f ->
      before_table first bill final ->
      exists data rest, let mid := (data,(A.outside false site final,0)) in
        tail = bill ++ rest /\ runs start bill mid /\ runs mid rest z.

Lemma terminal_cache : forall i init es z tau own h q f K,
  settled_load i init es z ->
  NativeUnrTableRequests.at_client z (at_host i tau own h (Load q f) K) ->
  ~ NativeUnrTableRowAccess.row_origin i init (List.length es) (fst (fst z)) (Load q f) (src own h) ->
  exists active, NativeUnrCheckCache.cache_birth i init es z active /\
    ~ known_copy i init es z active es (fst (fst z)) (src own h) q f /\
    forall g j, q = cache_item active g j ->
      ~ NativeUnrTableRevisit.cache_history i init (List.length es) (fst (fst z)) (src own h) active ->
      NativeUnrCheckCache.cache_edit i init es z active.
Proof.
  intros * (_ & _ & _ & _ & Cache & _) End Missing.
  destruct Cache as (R & b & site & u & rho & q' & g & J & owner & out & Eq & active & Birth & Live).
  assert (Same : rho = tau /\ q' = q /\ g = f /\ J = K /\ owner = own /\ out = h).
  { destruct End as [label At]. rewrite Eq in At. injection At. intros. repeat split;assumption. }
  destruct Same as (-> & -> & -> & -> & -> & ->).
  exists active. split;[exact Birth|].
  split.
  - intro Known. apply Missing. rewrite Eq in Known,Live|-*.
    exact (known_origin i init es R b site u tau own h q f K active
      (fun g j Hit => proj1 (Live g j Hit)) Known).
  - intros stamp index Hit Lost. rewrite Eq in Live,Missing,Lost|-*.
    destruct (proj2 (Live stamp index Hit) Missing) as [(_ & _ & _ & Edit)|[History _]];
      [exact Edit|contradiction].
Qed.

Lemma settled_crossings : forall i init es z tau own h q f K,
  settled_load i init es z ->
  NativeUnrTableRequests.at_client z (at_host i tau own h (Load q f) K) ->
  ~ NativeUnrTableRowAccess.row_origin i init (List.length es) (fst (fst z)) (Load q f) (src own h) ->
  charged_copies i init es z.
Proof.
  intros * Paid End Missing.
  destruct (terminal_cache _ _ _ _ _ _ _ _ _ _ Paid End Missing) as (active & Birth & Absent & _).
  exists active. split;[exact Birth|].
  intros pre r mark picks held mem F p read tail n ds final first start bill Cut Prefix Run Known Walk.
  apply (payment_prefix _ _ _ _ _ _ _ _ End _ _ _ _ Walk _ _ _ Run).
  intros ->. rewrite app_nil_r in Cut. subst pre.
  assert (At : start = z) by now inversion Run.
  destruct End as [label Site]. rewrite <- At in Site.
  assert (Same : picks = tau /\ held = own /\ mem = h /\ F = K /\ p = q /\ read = f).
  { unfold start,first in Site. injection Site. intros. repeat split;assumption. }
  destruct Same as (-> & -> & -> & -> & -> & ->).
  apply Absent. rewrite <- At in Known|-*. exact Known.
Qed.

From CppL Require NativeUnrTableScaleReturn NativeUnrTablePosted NativeUnrTableCopyReceipt.
From CppL Require Import NativeKernelOrderedTable NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTablePathFind NativeUnrTableAlive NativeUnrTableOrigin NativeUnrTableLimitReturn
  NativeUnrTableStorage NativeUnrTableTree NativeUnrTablePickedHost NativeUnrTableRouting
  NativeUnrTableClientPath NativeUnrTableRequests NativeUnrTableCacheMiss NativeUnrTableCopiedRows
  NativeUnrTableFactorSave NativeUnrTableFactorMiss NativeUnrTableFactorLookup NativeUnrTableCache.

Definition copy_crossing i init es z pre choices own p k K M n ds :=
  forall r site h tail final,
    let first := at_host i choices own h (Load p k) K in
    let x := (r,(A.outside false site first,0)) in
    let bill := [Action Access;RequestAt n 0 ds] in
    es = pre ++ tail -> runs (NativeUnrTableRouting.initial i init) pre x -> runs x tail z ->
    B.client_at i first (choices,Running (Load p k) K (State M n)) ->
    walk B.point event non_table_step first bill final ->
    exists data rest, let y := (data,(A.outside false site final,0)) in
      tail = bill ++ rest /\ runs x bill y /\ runs y rest z.

Lemma loaded_charge : forall i choices own h p k action K M n rs x,
  let v := enc_expression rs x in let ds := copy_needs v in
  let first := at_host i choices own h (Load p k) K in
  let ask := Acquire ds action in
  B.client_at i first (choices,Running (Load p k) K (State M n)) ->
  fetch M p = Some v -> k v = ask ->
  exists live, let middle := at_host i choices own live ask K in
    walk B.point event non_table_step first [Action Access] middle /\
    B.client_at i middle (choices,Running ask K (State M n)).
Proof.
  intros * At Fetch LoadNext.
  assert (Read : @client_trace_in ClientOnly (actual i) (Running (Load p k) K (State M n))
    [Action Access] (Running ask K (State M n))).
  { refine (More _ _ _ (Running ask K (State M n)) _ _ _ _ _).
    - split;[reflexivity|intros who Mark]. split;[exact I|].
      refine (NativeUnrTableBirth.reads_value _ _ _ _ Mark Fetch _). intros c xs B. discriminate B.
    - intros. cbn [step NativeUnrMachine.perform memory]. rewrite Fetch.
      now rewrite LoadNext.
    - constructor. }
  exact (NativeUnrTableScaleReturn.traced_client _ _ _ _ _ _ _ _ _ _ _ _ _ At Read).
Qed.

Lemma copy_before_client : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre choices own p k action K M n rs x,
  let v := enc_expression rs x in let ds := copy_needs v in
  let request := RequestAt n 0 ds in let post := pre ++ [Action Access; request] in
  copy_crossing i init es z pre choices own p k K M n ds ->
  result_at pre i init es z choices own (fun _ => Load p k) K (State M n) (Normal (RVal VUnit)) ->
  fetch M p = Some v -> k v = Acquire ds action -> serve (actual i) n 0 ds = None ->
  only_reads i init pre post /\
  exists data site h suffix tree,
    let target := at_host i choices own h action K in let y := (data,(A.outside false site target,0)) in
    es = post ++ suffix /\ runs (NativeUnrTableRouting.initial i init) post y /\ runs y suffix z /\
    B.client_at i target (choices,Running action K (State M (S n))) /\
    outgoing (fst data) = Some tree /\ rows tree = enc_terms rs /\ snd (snd data) = None.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End
    ([r point] & tail & site & h & Cut & Beg & Rest & Here & At) Fetch LoadNext Paid.
  cbn [snd] in Here. subst point.
  set (ask := Acquire ds action).
  set (first := at_host i choices own h (Load p k) K).
  destruct (loaded_charge i choices own h p k action K M n rs x At Fetch LoadNext)
    as (live & ReadPath & Seen).
  set (middle := at_host i choices own live ask K).
  assert (Pay : @client_trace_in ClientOnly (actual i) (Running ask K (State M n))
    [request] (Running action K (State M (S n)))).
  { refine (More _ _ _ (Running action K (State M (S n))) _ _ _ _ _).
    - split;[reflexivity|intros;exact (conj I eq_refl)].
    - intros. cbn [step NativeUnrMachine.perform ask next]. now rewrite Paid.
    - constructor. }
  destruct (NativeUnrTableScaleReturn.traced_client _ _ _ _ _ _ _ _ _ _ _ _ _ Seen Pay)
    as (after & PayPath & Done).
  set (last := at_host i choices own after action K).
  assert (Walk : walk NativeUnrBufferEndpoint.point event non_table_step first
      [Action Access;request] last).
  { inversion ReadPath as [|? e next fs ? First Tail];subst e fs.
    inversion Tail;subst. econstructor;[exact First|exact PayPath]. }
  destruct (End r site h tail last Cut Beg Rest At Walk) as (t & suffix & Split & Link & More).
  pose proof (NativeUnrTableBufferFrame.routed_join _ _ _ _ _ Beg Link) as Past.
  split;[exact (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk)|].
  assert (Head : non_table_step first = Some (Action Access,middle)).
  { inversion ReadPath as [|? e next fs ? First Tail];subst e fs. inversion Tail;subst. exact First. }
  destruct (NativeUnrTableScaleReturn.unarmed_head _ _ _ Head _ _ _ _ Link)
    as (u & Step & Pending).
  inversion Pending as [|? ev y fs ? Commit Tail];subst ev fs.
  assert (Equal : y = (t,(A.outside false site last,0))) by now inversion Tail. subst y.
  assert (Loaded : fst (snd u) = saved_load (A.outside false site first,0)).
  { assert (Sel : select (fst r) (A.outside false site first,0) = Some (A.outside false site first,0))
      by reflexivity.
    unfold NativeUnrTableRouting.stepP in Step. rewrite Sel in Step.
    destruct (NativeUnrTablePosted.stepP _) as [[ev w]|];[|discriminate].
    destruct (prepare _ _) as [h'|];[|discriminate]. now injection Step as _ <- _. }
  assert (Copy : NativeUnrTableRouting.copying u (A.outside false site middle,0) = Some (actual i,State M n,p,x,ds)).
  { unfold NativeUnrTableRouting.copying. rewrite Loaded. unfold saved_load.
    change (match (match fetch (memory (src own h)) p with
      | Some a => expression_load p a | None => None end) with
      | Some (l,y) => Some (actual i,src own live,l,y,ds) | None => None end = Some (actual i,State M n,p,x,ds)).
    rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At),(NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen).
    cbn [memory]. rewrite Fetch. reflexivity. }
  assert (Lt : List.length pre < List.length es)
    by (rewrite Cut,Split,length_app;cbn [List.app List.length];lia).
  destruct (acquired_rows NativeUnrTableCacheTag.launched_cache i init (List.length es)
    Ready Ow Fit Earlier Prior pre r _ _ u _ _ _ _ _ _ _ t _ rs Lt Beg Step Copy Commit Fetch Paid)
    as (tree & keys & Out & Rows & _).
  destruct (NativeUnrTableCopyReceipt.acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy Commit)
    as (_ & _ & Clear).
  exists t,site,after,suffix,tree. unfold post. split;[now rewrite Cut,Split,app_assoc|].
  exact (conj Past (conj More (conj Done (conj Out (conj Rows (f_equal snd Clear)))))).
Qed.

From CppL Require NativeUnrTablePathSingleton.

Lemma charge_served : forall i init es z dest,
  client_terminal i init (List.length es) z dest after_payment ->
  forall pre choices own p k action K M n rs x,
  let v := enc_expression rs x in let ds := copy_needs v in
  copy_crossing i init es z pre choices own p k K M n ds ->
  result_at pre i init es z choices own (fun _ => Load p k) K (State M n) (Normal (RVal VUnit)) ->
  fetch M p = Some v -> k v = Acquire ds action -> serve (actual i) n 0 ds = None.
Proof.
  intros * (_ & _ & Safe). intros * Cross
    ([r node] & tail & site & h & Cut & Beg & Rest & Here & At) Fetch LoadNext.
  destruct (serve (actual i) n 0 ds) as [err|] eqn:Fail;[exfalso|reflexivity].
  cbn [snd] in Here. subst node.
  destruct (loaded_charge i choices own h p k action K M n rs x At Fetch LoadNext)
    as (live & ReadPath & Seen).
  set (ask := Acquire ds action).
  set (fee := RequestAt n 0 ds).
  assert (Pay : @client_trace_in ClientOnly (actual i) (Running ask K (State M n))
    [fee] (Unwound err K (State M (S n)))).
  { refine (More _ _ _ (Unwound err K (State M (S n))) _ _ _ _ _).
    - split;[reflexivity|intros;exact (conj I eq_refl)].
    - intros. cbn [step NativeUnrMachine.perform ask next]. now rewrite Fail.
    - constructor. }
  destruct (NativeUnrTablePathSingleton.trace_client i choices own live _ _ _ Pay I Seen)
    as (saved & Tail & _ & Fault).
  set (final := (actual i,(choices,NativeUnrBufferHost.PUnwound err K own saved))).
  destruct (Cross r site h tail final Cut Beg Rest At
    (NativeUnrTableArguments.walks_together _ _ _ ReadPath _ _ Tail))
    as (data & post & Split & Head & More).
  pose proof (NativeUnrTableBufferFrame.routed_join _ _ _ _ _ Beg Head) as Before.
  assert (Bound : List.length (pre ++ [Action Access;fee]) + List.length post <= List.length es).
  { rewrite Cut,Split,<- length_app,<- app_assoc. apply le_n. }
  exact (Safe _ _ _ site choices own saved K (State M (S n)) err Bound Before More
    eq_refl Fault (serve_kind _ _ _ _ _ Fail)).
Qed.

From CppL Require Import NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableBuildPrefixKey
  NativeUnrTableSearch NativeUnrTableLogic NativeUnrTableExpressionFrame.

(* A nonempty cache hit goes through the end iterator and the actual
   arrow callback before its charge. Keep the transferred tree and the
   continuation which still has to release the iterator. *)
Definition paid_hits i init es z active :=
  forall a picks owner M d F g entries ix key ys v ty term frame norm key_slot ft nt ret pre,
    let env := cache_env a ty term frame norm key_slot ft nt in
    let sel := NativeUnrSource.row_at (stamped g (values_field a)) ix in
    let U := cache_memory M d a g ix in let top := Automatic d::F in
    let item := enc_expression ys v in let bill := copy_needs item in
    let c := S (S d) in let answer := NativeUnrTableSubtractText.successful ys v in
    (a = active \/ live_builder_prefix i init es z a) ->
    a < d -> map_at T_values entries g (State M d) (values_field a) ->
    nth_error entries ix = Some (key,item) -> ys <> [] ->
    recorded_cache i init es z a M pre ->
    result_at pre i init es z picks owner (cache_resume env ret) F (State M d)
      (Normal (RVal (cached_value a g ix))) ->
    exists prefix follow,
      let after := prefix ++ [Action Access; RequestAt c 0 bill] in
      only_reads i init pre prefix /\ reads_cached ret follow /\
      result_at prefix i init es z picks owner follow top (State U c) (Normal (RLoc sel)) /\
      serve (actual i) c 0 bill = None /\ only_reads i init prefix after /\
      recorded_cache i init es z a M after /\
      exists data site h suffix tree,
        let target := at_host i picks owner h (Leave (ret (CReturn answer))) top in
        let y := (data,(A.outside false site target,0)) in
        es = after ++ suffix /\ runs (NativeUnrTableRouting.initial i init) after y /\ runs y suffix z /\
        B.client_at i target (picks,Running (Leave (ret (CReturn answer))) top (State U (S c))) /\
        outgoing (fst data) = Some tree /\ rows tree = enc_terms ys /\ snd (snd data) = None.

Definition queried_hits i init es z q (f : value -> command) s active :=
  forall a picks owner M d F g entries ix key ys v ty term frame norm key_slot ft nt ret pre,
    let env := cache_env a ty term frame norm key_slot ft nt in
    let sel := NativeUnrSource.row_at (stamped g (values_field a)) ix in
    let U := cache_memory M d a g ix in let top := Automatic d::F in
    let item := enc_expression ys v in let bill := copy_needs item in
    let c := S (S d) in let answer := NativeUnrTableSubtractText.successful ys v in
    a < d -> map_at T_values entries g (State M d) (values_field a) ->
    nth_error entries ix = Some (key,item) ->
    result_at pre i init es z picks owner (cache_resume env ret) F (State M d)
      (Normal (RVal (cached_value a g ix))) ->
    exists prefix follow,
      let after := prefix ++ [Action Access; RequestAt c 0 bill] in
      only_reads i init pre prefix /\ reads_cached ret follow /\
      result_at prefix i init es z picks owner follow top (State U c) (Normal (RLoc sel)) /\
      ((ys = [] /\ exists step,
          only_reads i init prefix step /\
          result_at step i init es z picks owner (fun _ => Leave (ret (CReturn answer))) top
            (State U c) (Normal (RVal VUnit))) \/
       (ys <> [] /\
        ((prefix = es /\ q = cache_item a g ix /\ Load q f = follow (RLoc sel) /\
          fetch (memory s) q = Some item /\ f item = Acquire bill (Leave (ret (CReturn answer))) /\
          ~ NativeUnrTableRevisit.cache_history i init (List.length es) (fst (fst z)) s a /\
          ((a = active \/ live_builder_prefix i init es z a) -> ~ recorded_cache i init es z a M pre) /\
          (a = active -> NativeUnrCheckCache.cache_edit i init es z a)) \/
         (serve (actual i) c 0 bill = None /\ only_reads i init prefix after /\
          (recorded_cache i init es z a M pre -> recorded_cache i init es z a M after) /\
          exists data site h suffix tree,
            let target := at_host i picks owner h (Leave (ret (CReturn answer))) top in
            let y := (data,(A.outside false site target,0)) in
            es = after ++ suffix /\ runs (NativeUnrTableRouting.initial i init) after y /\ runs y suffix z /\
            B.client_at i target (picks,Running (Leave (ret (CReturn answer))) top (State U (S c))) /\
            outgoing (fst data) = Some tree /\ rows tree = enc_terms ys /\ snd (snd data) = None)))).

Lemma typed_query_receipt : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest eligible, client_terminal i init (List.length es) z dest eligible ->
  forall prefix data pt e tail tau own live F p key resume L n w sign t T rows0,
  let start := at_host i tau own live (Invoke 135 [RLoc p; RLoc (at_cell key)] resume) F in
  es = prefix ++ e :: tail -> runs (Route.initial i init) prefix (data,pt) ->
  runs (data,pt) (e::tail) z -> Route.calling pt = Some start ->
  src own live = State L n ->
  NativeUnrTableMachine.i_order T = Some C_TypedTermOrder -> NativeUnrTableMachine.i_key T = RClass C_TypedTerm ->
  fetch L p = Some (map_value T rows0) ->
  fetch L (at_cell key) = Some (enc_typed w sign t) -> NativeKernelLinearValues.key_fits (w,sign,t) ->
  exists fs picks d g ix tr ms res,
    n <= d /\ root p < n /\ map_at T rows0 g (State L n) p /\
    only_reads i init prefix (prefix ++ fs) /\
    result_at (prefix ++ fs) i init es z picks own resume F (State L d)
      (Normal (RVal (VIter (stamped g p) ix))) /\
    ix <= List.length rows0 /\ map fst (rows tr) = map fst rows0 /\
    List.length rows0 = List.length (cells tr) /\
    NativeUnrTablePickedPolicy.search_result (NativeUnrBufferMachine.Auto (at_cell key)) (eq (Some (enc_typed w sign t))) tr ms res /\
    location tr res = Normal ix /\ Forall NativeUnrTableRegistrationNext.typed_mark ms.
Proof.
  intros * Ready Ow Fit Earlier Prior dest eligible (End & _ & Safe).
  intros * Cut Beg Rest Call Source Order TypeKey Get Key Valid.
  assert (Lt : List.length prefix < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  destruct (read_rows_at _ _ _ Ready Ow Fit Earlier Prior prefix data pt e tail z dest tau own live F
    135 [RLoc p;RLoc (at_cell key)] resume L n p T rows0
    Lt Beg Call Rest End Source eq_refl eq_refl Get)
    as (At & site & slot & tag & fs & mid & post & out & back & tree &
        Split & Head & Tail & Found & Text & Back & _ & _ & _).
  destruct (NativeUnrTableRevisit.prior_link (NativeUnrTableSecured.storage_at_launch NativeUnrTableCacheTag.launched_cache)
    _ _ _ Ready Ow Fit Earlier Prior prefix data pt tau own live F
    135 [RLoc p;RLoc (at_cell key)] resume Lt Beg Call) as (_ & _ & _ & _ & Link).
  rewrite Source in Link.
  pose proof (through_member i init prefix (data,pt) start site fs out back tau own live F
    135 [RLoc p;RLoc (at_cell key)] resume _ Beg Call eq_refl
    (or_introl eq_refl) Found Text : only_reads i init prefix (prefix ++ fs)) as Read.
  destruct (typed_back_at T i (fst data) tau own live F p key resume L n
    w sign t rows0 site fs out back Order TypeKey At Link Get Key Valid Found Text)
    as (picks & h & d & reply & g & Time & Map & -> & Seen & Result).
  assert (Receipt : result_at (prefix ++ fs) i init es z picks own resume F (State L d) reply).
  { exists mid,post,out,h. split;[now rewrite Cut,Split,app_assoc|].
    exact (conj (NativeUnrTableBufferFrame.routed_join _ _ _ _ _ Beg Head) (conj Tail (conj Back Seen))). }
  destruct Result as [(ix & Bound & -> & tr & ms & res & Keys & Count & Search & Pos & Typed)|(err & Kind & ->)].
  2: { exfalso. destruct Receipt as (point & suffix & tag0 & held & Part & Beg0 & Rest0 & Where & State0).
       exact (Safe (prefix ++ fs) point suffix tag0 picks own held F (State L d) err
         ltac:(rewrite Part,!length_app;lia) Beg0 Rest0 Where State0 Kind). }
  exists fs,picks,d,g,ix,tr,ms,res. split;[exact Time|]. split.
  - exact (NativeCxxLogic.fetch_root _ _ _ _ Get (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ At)).
  - exact (conj Map (conj Read (conj Receipt (conj Bound (conj Keys (conj Count
      (conj Search (conj Pos Typed)))))))).
Qed.

Definition cache_selection i init es z q (f : value -> command) s
    picks owner a M d F g (entries : list (value * value)) ix env ret pre :=
  let sel := NativeUnrSource.row_at (stamped g (values_field a)) ix in
  let U := cache_memory M d a g ix in let top := Automatic d::F in
  let c := S (S d) in
  (ix = List.length entries /\
    exists prefix, only_reads i init pre prefix /\
      result_at prefix i init es z picks owner (fun _ => cache_missing env ret) F
        (State M c) (Normal (RVal VUnit))) \/
  (ix < List.length entries /\
    exists prefix follow,
      only_reads i init pre prefix /\ reads_cached ret follow /\
      result_at prefix i init es z picks owner follow top (State U c) (Normal (RLoc sel)) /\
      (prefix = es ->
        q = cache_item a g ix /\ Load q f = follow (RLoc sel) /\
        ~ NativeUnrTableRevisit.cache_history i init (List.length es) (fst (fst z)) s a)).

Lemma cache_selection_at : forall i init es z tau own h q f K,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  client_terminal i init (List.length es) z (at_host i tau own h (Load q f) K) after_payment ->
  ~ NativeUnrTableRowAccess.row_origin i init (List.length es) (fst (fst z)) (Load q f) (src own h) ->
  forall a picks owner M d F g entries ix ty term frame norm key_slot ft nt ret pre,
    let env := cache_env a ty term frame norm key_slot ft nt in
    a < d -> map_at T_values entries g (State M d) (values_field a) ->
    ix <= List.length entries ->
    result_at pre i init es z picks owner (cache_resume env ret) F (State M d)
      (Normal (RVal (cached_value a g ix))) ->
    cache_selection i init es z q f (src own h) picks owner a M d F g entries ix env ret pre.
Proof.
  intros * Ready Ow Fit Earlier Prior (End & Quiet & _) Missing.
  intros a picks owner M d F g entries ix ty term frame norm key_slot ft nt ret pre.
  cbv zeta. intros Low Map Bound Start.
  set (env := cache_env a ty term frame norm key_slot ft nt) in *.
  set (sel := NativeUnrSource.row_at (stamped g (values_field a)) ix) in *.
  set (U := cache_memory M d a g ix) in *. set (top := Automatic d::F) in *.
  set (c := S (S d)) in *. set (dest := at_host i tau own h (Load q f) K) in *.
  destruct (cache_branch (actual i) a ty term frame norm key_slot ft nt ret M d F entries g ix Map Low)
    as (next & Into & Branch).
  destruct (advance_quiet_response pre i init es z picks owner (cache_resume env ret) F M d
    (Normal (RVal (cached_value a g ix))) (fun _ => cache_end a next) top
    (State U c) (Normal (RVal VUnit)) Quiet Start Into ltac:(intros;exact I))
    as (q0 & ToEnd & [R node] & suffix & prior & last & Split & Begin & More & Here & Live).
  cbn [snd] in Here. subst node.
  set (keep := fun later (_ : NativeUnrTableStorage.heap) => only_reads i init pre later).
  assert (Carry : forall earlier later R out, keep earlier R -> only_reads i init earlier later ->
      memory (node_store out) = memory (space R) -> keep later (save R out)).
  { intros * Flow MoreReads _. exact (through_join _ _ _ _ _ _ Flow MoreReads). }
  assert (Active : read_at i init es z picks owner (cache_end a next) top U c keep).
  { exists q0,R,suffix,prior,last. exact (conj Split (conj Begin (conj More (conj Live ToEnd)))). }
  assert (Fresh : map_at T_values entries g (State U c) (values_field a)).
  { unfold U,cache_memory. eapply fresh_map;[exact (Nat.lt_neq _ _ Low)|exact Map]. }
  destruct (end_before_client i init es z Ready Ow Fit Earlier Prior dest End keep Carry
    picks owner U c top T_values (values_field a) entries g next Fresh Active)
    as [(data & site & storage & Eq & _)|
      (q1 & data1 & post1 & site1 & h1 & Split1 & Beg1 & Rest1 & Seen1 & Flow)].
  { destruct End as [label At]. rewrite Eq in At. discriminate At. }
  assert (AtEnd : result_at q1 i init es z picks owner next top (State U c)
    (Normal (RVal (cached_value a g (List.length entries))))).
  { exists (data1,(A.outside false site1
       (at_host i picks owner h1 (next (RVal (cached_value a g (List.length entries)))) top),0)),post1,site1,h1.
    exact (conj Split1 (conj Beg1 (conj Rest1 (conj eq_refl Seen1)))). }
  destruct (Nat.eqb ix (List.length entries)) eqn:Index.
  { left. split;[now apply Nat.eqb_eq|].
    destruct (advance_quiet_response q1 i init es z picks owner next top U c
       (Normal (RVal (cached_value a g (List.length entries))))
       (fun _ => cache_missing env ret) F (State M c) (Normal (RVal VUnit)) Quiet AtEnd Branch
       ltac:(intros;exact I)) as (prefix & Reads & Miss).
    exists prefix. exact (conj (through_join _ _ _ _ _ _ Flow Reads) Miss). }
  apply Nat.eqb_neq in Index. assert (Before : ix < List.length entries) by lia.
  right. split;[exact Before|]. destruct Branch as (follow & ToArrow & Callback).
  destruct (advance_quiet_response q1 i init es z picks owner next top U c
     (Normal (RVal (cached_value a g (List.length entries))))
     (fun _ => cached_arrow d follow) top (State U c) (Normal (RVal VUnit))
     Quiet AtEnd ToArrow ltac:(intros;exact I))
    as (q2 & Skip & [D pt] & tail & out & old & Cut & Trace & Left & At & Seen).
  cbn [snd] in At. subst pt.
  assert (Member : forall l, exists load, follow (RLoc l) = Load (NativeCxxValue.member l F_second) load).
  { intros l. destruct (Callback l) as (load & Select & _). now exists load. }
  assert (Current : read_at i init es z picks owner (cached_arrow d follow) top U c keep).
  { exists q2,D,tail,out,old. split;[exact Cut|]. split;[exact Trace|]. split;[exact Left|].
    exact (conj Seen (through_join _ _ _ _ _ _ Flow Skip)). }
  destruct (follow_before_client i init es z a Ready Ow Fit Earlier Prior tau own h (Load q f) K End keep Carry
    picks owner M d F g entries ix F_values_ T_values follow Low Map Before Member Current)
    as [(_ & Bad & _)|(prefix & data & rest & marker & mem & Full & Beg & Rest & Receipt & Total)].
  { discriminate Bad. }
  assert (Chosen : result_at prefix i init es z picks owner follow top (State U c) (Normal (RLoc sel))).
  { exists (data,(A.outside false marker (at_host i picks owner mem (follow (RLoc sel)) top),0)),rest,marker,mem.
    exact (conj Full (conj Beg (conj Rest (conj eq_refl Receipt)))). }
  exists prefix,follow. refine (conj Total (conj Callback (conj Chosen _))).
  intro Done. subst prefix. assert (Zero : rest = []).
  { apply length_zero_iff_nil. apply (f_equal (@List.length _)) in Full. rewrite length_app in Full. lia. }
  subst rest.
  assert (AtTip : z = (data,(A.outside false marker (at_host i picks owner mem (follow (RLoc sel)) top),0)))
    by now inversion Rest.
  destruct End as [label AtEnd']. rewrite AtTip in AtEnd'.
  assert (Same : Load q f = follow (RLoc sel)).
  { unfold dest in AtEnd'. injection AtEnd'. intros;now symmetry. }
  destruct (Callback sel) as (load & Next & To).
  split;[rewrite Next in Same;now injection Same|]. split;[exact Same|].
  intro History. apply Missing. left;right. exists a. split.
  - left;left;left. exact History.
  - right;right. exists g,ix,follow,ret. now split.
Qed.

Definition read_queries i init es z q (f : value -> command) s :=
  forall prefix data pt e tail tau own live F a key L n w sign t entries ty term frame norm ft nt ret,
    let env := cache_env a ty term frame norm key ft nt in
    let resume := cache_resume env ret in
    let start := at_host i tau own live (cache_find a key resume) F in
    es = prefix ++ e :: tail -> runs (Route.initial i init) prefix (data,pt) ->
    runs (data,pt) (e::tail) z -> Route.calling pt = Some start ->
    src own live = State L n ->
    fetch L (values_field a) = Some (map_value T_values entries) ->
    fetch L (at_cell key) = Some (enc_typed w sign t) -> NativeKernelLinearValues.key_fits (w,sign,t) ->
    exists fs picks d g ix tr ms res,
      n <= d /\ a < n /\ map_at T_values entries g (State L d) (values_field a) /\
      only_reads i init prefix (prefix ++ fs) /\
      result_at (prefix ++ fs) i init es z picks own resume F (State L d)
        (Normal (RVal (cached_value a g ix))) /\
      map fst (rows tr) = map fst entries /\ List.length entries = List.length (cells tr) /\
      NativeUnrTablePickedPolicy.search_result (NativeUnrBufferMachine.Auto (at_cell key))
        (eq (Some (enc_typed w sign t))) tr ms res /\
      location tr res = Normal ix /\ Forall NativeUnrTableRegistrationNext.typed_mark ms /\
      cache_selection i init es z q f s picks own a L d F g entries ix env ret (prefix ++ fs).

Lemma queries_at_charge : forall i init es z tau own h q f K,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  client_terminal i init (List.length es) z (at_host i tau own h (Load q f) K) after_payment ->
  ~ NativeUnrTableRowAccess.row_origin i init (List.length es) (fst (fst z)) (Load q f) (src own h) ->
  read_queries i init es z q f (src own h).
Proof.
  intros * Ready Ow Fit Earlier Prior Terminal Missing.
  intros prefix data pt e tail picks owner live F a key L n w sign t entries ty term frame norm ft nt ret.
  cbv zeta. intros Cut Beg Rest Call Source Get Key Valid.
  set (env := cache_env a ty term frame norm key ft nt) in *.
  set (resume := cache_resume env ret) in *.
  destruct (typed_query_receipt i init es z Ready Ow Fit Earlier Prior _ _ Terminal
    prefix data pt e tail picks owner live F (values_field a) key resume L n w sign t T_values entries
    Cut Beg Rest Call Source eq_refl eq_refl Get Key Valid)
    as (fs & rho & d & g & ix & tr & ms & res & Time & Low & Map & Read & Receipt &
        Bound & Keys & Count & Search & Pos & Typed).
  change (a < n) in Low. pose proof (map_clock _ _ _ _ _ d Map) as AtD.
  exists fs,rho,d,g,ix,tr,ms,res.
  refine (conj Time (conj Low (conj AtD (conj Read (conj Receipt (conj Keys (conj Count
    (conj Search (conj Pos (conj Typed _)))))))))).
  exact (cache_selection_at i init es z tau own h q f K Ready Ow Fit Earlier Prior Terminal Missing
    a rho owner L d F g entries ix ty term frame norm key ft nt ret (prefix ++ fs) ltac:(lia) AtD Bound Receipt).
Qed.

Lemma query_at_charge : forall i init es z tau own h q f K,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  settled_load i init es z ->
  client_terminal i init (List.length es) z (at_host i tau own h (Load q f) K) after_payment ->
  ~ NativeUnrTableRowAccess.row_origin i init (List.length es) (fst (fst z)) (Load q f) (src own h) ->
  exists active, NativeUnrCheckCache.cache_birth i init es z active /\ queried_hits i init es z q f (src own h) active.
Proof.
  intros * Ready Ow Fit Earlier Prior Paid Terminal Missing.
  pose proof Terminal as (End & Quiet & _).
  destruct (terminal_cache i init es z tau own h q f K Paid End Missing) as (active & Born & Absent & Changed).
  exists active. split;[exact Born|].
  intros a picks owner M d F g entries ix key ys v ty term frame norm key_slot ft nt ret pre.
  cbv zeta. intros Low Map Row Start.
  set (env := cache_env a ty term frame norm key_slot ft nt) in *.
  set (sel := NativeUnrSource.row_at (stamped g (values_field a)) ix) in *.
  set (U := cache_memory M d a g ix) in *. set (top := Automatic d::F) in *.
  set (c := S (S d)) in *. set (dest := at_host i tau own h (Load q f) K) in *.
  assert (Before : ix < List.length entries).
  { apply (proj1 (nth_error_Some entries ix)). rewrite Row. discriminate. }
  destruct (cache_selection_at i init es z tau own h q f K Ready Ow Fit Earlier Prior Terminal Missing
    a picks owner M d F g entries ix ty term frame norm key_slot ft nt ret pre Low Map
    (Nat.lt_le_incl _ _ Before) Start)
    as [[Zero _]|[_ (prefix & follow & Total & Callback & Chosen & Stopped)]];[lia|].
  pose proof Chosen as ([data node] & rest & marker & mem & Full & Beg & Rest & Here & Receipt).
  cbn [snd] in Here. subst node.
  exists prefix,follow. refine (conj Total (conj Callback (conj Chosen _))).
  assert (Saved : recorded_cache i init es z a M pre -> recorded_cache i init es z a U prefix).
  { intro Recorded. refine (cache_in_memory _ _ _ _ _ M _ _ (cache_through_terms _ _ _ _ _ _ _ _ Recorded
      (reads_terms_only _ _ _ _ Total)) _).
    unfold U,cache_memory. apply NativeCxxLogic.fetch_there. exact (Nat.lt_neq _ _ Low). }
  assert (RowAt : fetch U sel = Some (VPair key (enc_expression ys v))).
  { unfold U,cache_memory. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low).
    exact (NativeUnrTableAgreement.map_row _ _ _ _ _ _ _ _ Map Row). }
  destruct (Callback sel) as (load & Next & To).
  set (cmd := Leave (ret (CReturn (NativeUnrTableSubtractText.successful ys v)))).
  set (p := NativeCxxValue.member sel F_second) in *.
  assert (Fetch : fetch U p = Some (enc_expression ys v)).
  { exact (NativeCxxLogic.fetch_member _ _ F_second _ _ RowAt eq_refl). }
  assert (Cases : ys = [] \/ ys <> []) by (destruct ys;[now left|right;discriminate]).
  destruct Cases as [Empty|Many].
  { subst ys. left. split;[reflexivity|].
    refine (advance_quiet_response prefix i init es z picks owner follow top U c (Normal (RLoc sel))
      (fun _ => cmd) top (State U c) (Normal (RVal VUnit)) Quiet Chosen _ ltac:(intros;exact I)).
    change (passage (actual i) [] (Running (follow (RLoc sel)) top (State U c))
      (Running cmd top (State U c))). rewrite Next.
    eapply pass_load;[exact Fetch|reflexivity|reflexivity|].
    rewrite To. apply resting. }
  right. split;[exact Many|].
  assert (Ask : load (enc_expression ys v) = Acquire (copy_needs (enc_expression ys v)) cmd).
  { rewrite To. unfold NativeUnrLibrary.copy at 1. rewrite NativeUnrTableStored.expression_copies.
    rewrite NativeUnrTableStored.expression_owns. destruct ys;[contradiction|reflexivity]. }
  assert (Loaded : result_at prefix i init es z picks owner (fun _ => Load p load)
      top (State U c) (Normal (RVal VUnit))).
  { destruct Chosen as (node & after & label & saved & Cut0 & Trace0 & Left0 & Here0 & Seen0).
    change (snd node = (A.outside false label (at_host i picks owner saved (follow (RLoc sel)) top),0)) in Here0.
    change (B.client_at i (at_host i picks owner saved (follow (RLoc sel)) top)
      (picks,Running (follow (RLoc sel)) top (State U c))) in Seen0.
    rewrite Next in Here0,Seen0. exists node,after,label,saved.
    exact (conj Cut0 (conj Trace0 (conj Left0 (conj Here0 Seen0)))). }
  destruct rest as [|event rest].
  { left. rewrite app_nil_r in Full. subst prefix.
    destruct (Stopped eq_refl) as [Hit [Select NoHistory]].
    assert (Same : q = p /\ f = load).
    { change (Load q f = follow (RLoc sel)) in Select. rewrite Next in Select. now injection Select. }
    destruct Same as (-> & ->).
    assert (Memory : src own h = State U c).
    { assert (AtTip : z = (data,(A.outside false marker (at_host i picks owner mem (follow (RLoc sel)) top),0)))
        by now inversion Rest.
      destruct End as [label AtEnd']. rewrite AtTip in AtEnd'.
      assert (Store : owner = own /\ mem = h).
      { unfold dest in AtEnd'. injection AtEnd'. intros;now split. }
      destruct Store as [-> ->]. exact (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Receipt). }
    split;[reflexivity|]. split;[reflexivity|]. split;[exact (eq_sym Next)|].
    split;[now rewrite Memory|]. split;[exact Ask|]. split;[exact NoHistory|]. split.
    - intros Source Recorded. apply Absent. right. exists a,g,ix,follow,ret,(enc_expression ys v).
      rewrite Memory. exact (conj Source (conj (Saved Recorded) (conj Callback (conj (eq_sym Next) Fetch)))).
    - intro Eq. subst active. exact (Changed _ _ eq_refl NoHistory). }
  right.
  assert (Cross : copy_crossing i init es z prefix picks owner p load top U c (copy_needs (enc_expression ys v))).
  { intros r site storage suffix0 final first start bill Split0 Start0 Tail0 At0 Walk.
    refine (payment_prefix _ _ _ _ _ _ _ _ End _ _ _ _ Walk _ _ _ Tail0 _).
    intro Empty. rewrite Empty,app_nil_r in Split0. subst prefix.
    apply (f_equal (@List.length _)) in Full. rewrite length_app in Full. cbn [List.length] in Full. lia. }
  pose proof (charge_served _ _ _ _ _ Terminal _ _ _ _ _ _ _ _ _ _ _ Cross Loaded Fetch Ask) as Served.
  destruct (copy_before_client _ _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ _ _ _ Cross Loaded Fetch Ask Served)
    as [Copy Result].
  split;[exact Served|]. split;[exact Copy|]. split;[|exact Result].
  intro Recorded. exact (cache_through_terms _ _ _ _ _ _ _ _ Recorded
    (reads_terms_only _ _ _ _ (through_join _ _ _ _ _ _ Total Copy))).
Qed.

Lemma queried_paid : forall i init es z q f s active,
  queried_hits i init es z q f s active -> paid_hits i init es z active.
Proof.
  intros * Query. intros a picks owner M d F g entries ix key ys v ty term frame norm key_slot ft nt ret pre.
  cbv zeta. intros Source Low Map Row Many Recorded Start.
  destruct (Query a picks owner M d F g entries ix key ys v ty term frame norm key_slot ft nt ret pre
    Low Map Row Start) as (prefix & follow & Total & Callback & Chosen & [[Empty _]|[_ Result]]);[contradiction|].
  destruct Result as [(_ & _ & _ & _ & _ & _ & Absent & _)|(Served & Copy & Kept & After)].
  - contradiction (Absent Source Recorded).
  - exists prefix,follow. exact (conj Total (conj Callback (conj Chosen (conj Served (conj Copy
      (conj (Kept Recorded) After)))))).
Qed.

Lemma settled_hits : forall i init es z tau own h q f K,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  settled_load i init es z ->
  client_terminal i init (List.length es) z (at_host i tau own h (Load q f) K) after_payment ->
  ~ NativeUnrTableRowAccess.row_origin i init (List.length es) (fst (fst z)) (Load q f) (src own h) ->
  exists active, NativeUnrCheckCache.cache_birth i init es z active /\ paid_hits i init es z active.
Proof.
  intros * Ready Ow Fit Earlier Prior Paid Terminal Missing.
  destruct (query_at_charge i init es z tau own h q f K Ready Ow Fit Earlier Prior Paid Terminal Missing)
    as (active & Born & Query).
  exists active. exact (conj Born (queried_paid _ _ _ _ _ _ _ _ Query)).
Qed.

Lemma same_run : forall x es y, runs x es y ->
  forall fs z, runs x fs z -> List.length es = List.length fs -> y = z.
Proof.
  intros x es y Run. induction Run as [x|x j v es y One Tail IH];intros fs z Other Len;
    inversion Other as [|u e w hs t Step More];subst;try discriminate.
  - reflexivity.
  - rewrite One in Step. injection Step as <- <-.
    exact (IH _ _ More (Nat.succ_inj _ _ Len)).
Qed.

From CppL Require Import NativeKernelLinearState NativeUnrTableSites.
From CppL Require NativeUnrTableDonors.

Definition stored_at_read R p rs :=
  exists slot tag t, addresses R (NativeCxxValue.member p F_terms) = Some slot /\
    table_in (memory (space R)) slot tag t /\ rows t = enc_terms rs.

Lemma read_attachment : forall R s p rs x,
  fetch (memory s) p = Some (enc_expression rs x) ->
  rows_fit rs -> LinearCanonical.increasing rs -> rs <> [] ->
  stored_at_read R p rs ->
  NativeUnrTableDonors.own_copy R s p x (copy_needs (enc_expression rs x)).
Proof.
  intros * Get Fit Inc Many (slot & tag & t & Addr & Stored & Rows).
  exists rs. split;[exact Get|]. split;[|exact (conj Many (NativeUnrTableStored.expression_needs _ _))].
  left. exists slot,tag,t. split;[exact Addr|]. split;[exact Stored|].
  destruct Stored as (_ & Nodes & _ & Height & Balanced).
  exact (conj Nodes (conj Height (conj Balanced (conj Rows (conj Fit Inc))))).
Qed.

Definition attached_payload R s p (f : value -> command) :=
  exists raw l x cont rs,
    fetch (memory s) p = Some raw /\ expression_load p raw = Some (l,x) /\
    f raw = NativeUnrLibrary.copy raw cont /\
    fetch (memory s) l = Some (enc_expression rs x) /\
    rows_fit rs /\ LinearCanonical.increasing rs /\ rs <> [] /\ stored_at_read R l rs.

Lemma payload_origin : forall i init n R s p f,
  attached_payload R s p f -> NativeUnrTableRowAccess.row_origin i init n R (Load p f) s.
Proof.
  intros * (raw & l & x & cont & rs & Read & Hit & Bill & Get & Fit & Inc & Many & Held).
  left;left. intros v q y ds next Read' Hit' Ask _.
  rewrite Read in Read'. injection Read' as <-. rewrite Hit in Hit'. injection Hit' as <- <-.
  rewrite Bill,(NativeUnrCheckSlots.payload_bill _ _ _ _ _ _ Read Hit Get Many cont) in Ask.
  injection Ask as <- _. pose proof (read_attachment _ _ _ _ _ Get Fit Inc Many Held) as Known.
  now rewrite NativeUnrTableStored.expression_needs in Known.
Qed.

Definition paid_expressions i init es z :=
  forall pre choices who p k action K M n rs x,
    let v := enc_expression rs x in let ds := copy_needs v in
    let post := pre ++ [Action Access; RequestAt n 0 ds] in
    result_at pre i init es z choices who (fun _ => Load p k) K (State M n) (Normal (RVal VUnit)) ->
    fetch M p = Some v -> k v = Acquire ds action ->
    rows_fit rs -> LinearCanonical.increasing rs -> rs <> [] ->
    (exists node, runs (Route.initial i init) pre node /\ stored_at_read (fst (fst node)) p rs) ->
    serve (actual i) n 0 ds = None /\ only_reads i init pre post /\
    exists data site h suffix tree,
      let target := at_host i choices who h action K in let y := (data,(A.outside false site target,0)) in
      es = post ++ suffix /\ runs (Route.initial i init) post y /\ runs y suffix z /\
      B.client_at i target (choices,Running action K (State M (S n))) /\
      outgoing (fst data) = Some tree /\ rows tree = enc_terms rs /\ snd (snd data) = None.

Lemma settled_expressions : forall i init es z tau own h q f K,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  settled_load i init es z ->
  client_terminal i init (List.length es) z (at_host i tau own h (Load q f) K) after_payment ->
  ~ NativeUnrTableRowAccess.row_origin i init (List.length es) (fst (fst z)) (Load q f) (src own h) ->
  ~ attached_payload (fst (fst z)) (src own h) q f /\ paid_expressions i init es z.
Proof.
  intros * Ready Ow Fit Earlier Prior Paid Terminal Missing.
  split;[intro Source;exact (Missing (payload_origin _ _ _ _ _ _ _ Source))|].
  destruct (settled_crossings i init es z tau own h q f K Paid (proj1 Terminal) Missing)
    as (active & Born & Through).
  intros pre choices who p k action F M n rs x v ds post Loaded Fetch Ask Rows Inc Many
    (node & Run & Held).
  assert (Cross : copy_crossing i init es z pre choices who p k F M n ds).
  { intros r site storage suffix final first start bill Split Start Tail At Walk.
    refine (Through pre r site choices who storage F p k suffix n ds final Split Start Tail _ Walk).
    left. exists v,p,x,ds,action.
    rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
    rewrite (same_run _ _ _ Run _ _ Start eq_refl) in Held.
    exact (conj Fetch (conj eq_refl (conj Ask (read_attachment (fst r) (State M n) p rs x Fetch Rows Inc Many Held)))). }
  pose proof (charge_served _ _ _ _ _ Terminal pre choices who p k action F M n rs x Cross Loaded Fetch Ask) as Served.
  split;[exact Served|].
  exact (copy_before_client _ _ _ _ Ready Ow Fit Earlier Prior pre choices who p k action F M n rs x Cross Loaded Fetch Ask Served).
Qed.

From CppL Require NativeUnrBufferCountOrigin.

From CppL Require NativeUnrBufferGeneration NativeUnrBufferRoots NativeUnrBufferVisible NativeUnrTableReclamation.
Definition inherited_read i s q :=
  root q < next (store_at i) /\ ~ NativeUnrBufferCountOrigin.argument_slot i q /\
  ~ NativeUnrBufferVisible.visible i q /\
  exists h prior now,
    lookup (root q) (memory (store_at i)) = Some (Cell h prior) /\
    lookup (root q) (memory s) = Some (Cell h now) /\ ~ apart_value prior.

Lemma inherited_load : forall ctx im init pi tau q f K s v l x,
  let i := Check ctx im in let now := (tau,Running (Load q f) K s) in
  owed i -> reached i init pi now ->
  fetch (memory s) q = Some v -> expression_load q v = Some (l,x) ->
  ~ NativeUnrBufferCountOrigin.argument_slot i q ->
  root q < next (store_at i) -> inherited_read i s q.
Proof.
  intros * Ow Past Read Hit Away Old.
  destruct (NativeUnrTablePickedHost.prior_course _ _ _ _ Past) as [events Path].
  unfold fetch in Read. destruct (lookup (root q) (memory s)) as [[g body]|] eqn:Here;[|discriminate].
  destruct (current _ _);[|discriminate]. cbn [contents] in Read.
  assert (Member : In (root q) (map fst (memory s)))
    by exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)).
  assert (Live : ~ In (EndCell (root q)) events).
  { intro End. pose proof (NativeUnrTableStable.retired_along _ _ _ _ _ Path
      _ (root q) Ow (LedFirst i init) (or_introl End)) as [_ Gone]. exact (Gone Member). }
  assert (Frame : placed (next (store_at i)) (snd (begun i init))).
  { eexists. exact (@NativeUnrBufferStack.begun_in
      (NativeUnrBufferReview.Inspect NativeUnrBufferReview.with_closures)
      (NativeUnrBufferReview.AfterPlacement (next (store_at i)))
      NativeUnrBufferJoin.startable i Ow eq_refl). }
  destruct (inherited_course (next (store_at i)) _ _ _ _ _ Path
    (store_at i) s (root q) g body Frame (le_n _) eq_refl eq_refl Old Live Here)
    as (h & prior & Lookup & First & Same).
  split;[exact Old|]. split;[exact Away|].
  split;[intros [Fresh|Arg];[lia|now apply Away;left]|].
  destruct (NativeUnrBufferEvidence.course_led _ _ _ _ _ Path _ (LedFirst i init)) as [G Led].
  pose proof (NativeUnrBufferGeneration.installation_clock (arguments i) (store_at i)) as Clock.
  assert (Low : root q < next (NativeUnrBufferCountOrigin.placed i))
    by exact (Nat.lt_le_trans _ _ _ Old Clock).
  destruct (NativeUnrBufferGeneration.checking_generation i G tau _ s (root q) (Cell g body)
    I Ow Led eq_refl ltac:(discriminate) Low Here) as (first & ReadBack & Gen).
  destruct (NativeUnrBufferCountOrigin.installed_cells i (arguments i)
    (NativeUnrBufferRoots.checking_trees i I Ow) (store_at i) (root q) Low) as [[_ Keep]|[Impossible _]];[|lia].
  unfold NativeUnrBufferCountOrigin.placed in ReadBack. rewrite Keep,Lookup in ReadBack.
  injection ReadBack as <-. change (g = h) in Gen. subst g.
  exists h,prior,body. split;[exact Lookup|]. split;[exact Here|]. intro Clean.
  destruct (read_payload [] v v _ _ _ (Forall_nil _) eq_refl Hit) as [depth Bad].
  rewrite (apart_payload depth _ (apart_get _ _ _ Read (Same eq_refl Clean))) in Bad. discriminate.
Qed.

Definition quiet_prefix i init start :=
  forall pre y tail, start = pre ++ tail ->
    runs (Route.initial i init) pre y ->
    Route.copying (fst y) (snd y) = None /\
    (NativeUnrTableOwnership.detached (fst (fst y)) = Leaf /\
     forall l q, addresses (fst (fst y)) (NativeCxxValue.member l F_terms) = Some q ->
       exists gen, table_in (memory (space (fst (fst y)))) q gen Leaf).

Definition sender_after i init prefix before start node tree :=
  NativeUnrCheckSlots.release_event i init prefix before tree
    (fun pre r v e t =>
      List.length start < List.length pre /\
      (exists a x rest, pre = start ++ a :: rest /\
        Route.stepP node = Some (a,x) /\ runs x rest (r,v)) /\
      ((exists E mem l x ds, NativeUnrCheckSlots.charged_release i init pre r v e t tree E mem l x ds) \/
        NativeUnrCheckSlots.accountable_local i init pre r v e t tree)).

Lemma strict_sender : forall i init prefix before start node tree,
  runs (Route.initial i init) start node -> quiet_prefix i init start ->
  tree <> Leaf -> NativeUnrCheckSlots.release_origin i init prefix before tree ->
  sender_after i init prefix before start node tree.
Proof.
  intros * Run Quiet Many (pre & r & v & e & t & w & post & Cut & Beg & Step & End & Held & Source).
  assert (Later : forall initial extra, start = initial ++ extra ->
    runs (Route.initial i init) initial (r,v) -> False).
  { intros initial extra Eq Path.
    destruct (Quiet _ _ _ Eq Path) as [NoCopy [_ Empty]]. cbn [fst snd] in NoCopy,Empty.
    destruct Source as [(E & mem & l & x & ds & front & first & old & op & rs & h & p & original &
      _ & _ & _ & Copy & _)|(l & (q & gen & Addr & Stored) & _)].
    - rewrite Copy in NoCopy. discriminate.
    - destruct (Empty _ _ Addr) as [stamp Clear].
      pose proof (read_table_exact _ _ _ _ Clear) as First.
      rewrite (read_table_exact _ _ _ _ Stored) in First. now injection First. }
  destruct (NativeUnrTableLastCache.routed_order _ _ _ _ _ Run Beg)
    as [Eq|[(a & x & rest & Next & Suffix & Split)|(a & x & rest & _ & _ & Split)]].
  - subst node. exact (False_rect _ (Later _ [] (eq_sym (app_nil_r start)) Run)).
  - exists pre,r,v,e,t,w,post.
    refine (conj Cut (conj Beg (conj Step (conj End (conj Held (conj _ (conj _ Source))))))).
    + rewrite Split,length_app. cbn [List.length]. lia.
    + exists a,x,rest. now split.
  - exact (False_rect _ (Later _ _ Split Beg)).
Qed.

Definition from_opening i init prefix before es z tree :=
  NativeUnrCheckSlots.physical_release i init prefix before tree /\
  NativeUnrCheckSlots.release_origin i init prefix before tree /\
  (forall first origin, accepted_at i init es z first origin -> quiet_prefix i init first ->
    tree <> Leaf -> sender_after i init prefix before first origin tree).

Lemma after_registration : forall i init prefix before es z tree,
  NativeUnrCheckSlots.physical_release i init prefix before tree ->
  NativeUnrCheckSlots.release_origin i init prefix before tree ->
  from_opening i init prefix before es z tree.
Proof.
  intros * Physical Origin. split;[exact Physical|]. split;[exact Origin|].
  intros first node (e & rest & rho & owner & out & K & a & field & key & idx & cb & _ & Run & _)
    Quiet Many.
  exact (strict_sender _ _ _ _ _ _ _ Run Quiet Many Origin).
Qed.

Definition opened_read i init es z q (f : value -> command) K s :=
  next (store_at i) <= root q /\ In (Automatic (root q)) K /\
  exists prefix r v val t w post,
    let start := List.length (prefix ++ [BeginCell val]) in
    es = prefix ++ BeginCell val :: post /\
    runs (Route.initial i init) prefix (r,v) /\ Route.stepP (r,v) = Some (BeginCell val,(t,w)) /\
    runs (t,w) post z /\ NativeUnrCheckSlots.opens_slot (root q) r v (BeginCell val) t /\
    (forall body T, lookup (root q) (memory s) = Some (Cell 0 body) ->
      outside_at 0 body = false -> path_get [PField F_terms] val = Some (map_value T []) ->
      fetch (memory s) (NativeCxxValue.member (at_cell (root q)) F_terms) = Some (map_value T [])) /\
    (forall tree, outgoing (fst r) = Some tree ->
      from_opening i init prefix (r,v) es z tree) /\
    forall raw l x ds k body,
      Forall (fun st => st = PSome) (NativeCxxValue.path q) ->
      lookup (root q) (memory s) = Some (Cell 0 body) ->
      fetch (memory s) q = Some raw -> expression_load q raw = Some (l,x) -> f raw = Acquire ds k ->
      exists a depth,
        NativeUnrCheckCache.cache_birth i init es z a /\ a < root q /\
        NativeCxxValue.path l = List.repeat PSome depth /\
        NativeUnrCheckSlots.carries_depth (root q) depth val (fst r) (fst t) (fst (fst z)) /\
        forall rs, fetch (memory s) l = Some (enc_expression rs x) -> rs <> [] ->
          NativeUnrCheckSlots.terms_width depth T_terms (List.length rs) val /\
          exists p, expression (at_cell (root q)) val = Some (p,false) /\
          ((ds <> copy_needs (enc_expression rs x) /\
            forall cont, f raw <> NativeUnrLibrary.copy raw cont) \/
           (ds = copy_needs (enc_expression rs x) /\
            NativeUnrCheckSlots.transferred_expression i init prefix (r,v) start es z depth (root q) l rs (fst t))) /\
          forall tree, outgoing (fst r) = Some tree ->
          rows tree = enc_terms rs -> rows_fit rs -> LinearCanonical.increasing rs ->
          ds = copy_needs (enc_expression rs x) ->
          depth = 0 /\
          NativeUnrCheckSlots.changed_difference i init start es z (root q) (next (space (fst r))) tree /\
          NativeUnrCheckSlots.unarmed_terms i init start es z (root q) /\
          NativeUnrCheckSlots.indexed_edit i init start es z (root q).

Lemma read_history : forall ctx im init pi es R b site policy tau q f K own h,
  let i := Check ctx im in let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] policy,0)) in
  let s := src own h in
  owed i -> reached i init pi (tau,Running (Load q f) K s) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) (Load q f) s ->
  settled_load i init es z ->
  ~ NativeUnrTableRowAccess.row_origin i init (List.length es) (fst R) (Load q f) s ->
  opened_read i init es z q f K s.
Proof.
  intros * Ow Past Request Paid Missing.
  destruct (lt_dec (root q) (next (store_at i))) as [Old|New].
  { exfalso. destruct Request as (raw & l & x & ds & k & tail & r & v & t & w & rho & held & saved & F &
      Read & Hit & _ & Away & _).
    destruct (inherited_load _ _ _ _ _ _ _ _ _ _ _ _ Ow Past Read Hit (Away I) Old) as (_ & _ & Hidden & _).
    exact (Hidden (NativeUnrCheckLoads.loaded_place_visible i init pi tau q f K s I Ow Past)). }
  apply Nat.nlt_ge in New.
  destruct Paid as (_ & _ & _ & _ & _ & _ & Decl & Alloc & Headers & _).
  destruct Alloc as (s0 & p0 & f0 & F0 & own0 & h0 & [out0 Eq0] & Holds).
  destruct Decl as (s1 & p1 & f1 & F1 & own1 & h1 & a & [out1 Eq1] & Birth & Limit).
  destruct Headers as (s2 & p2 & f2 & F2 & own2 & h2 & [out2 Eq2] & Paths).
  unfold z,p in Eq0,Eq1,Eq2. injection Eq0 as <- <- <- <- <- <- <-.
  injection Eq1 as <- <- <- <- <- <- <-. injection Eq2 as <- <- <- <- <- <- <-.
  split;[exact New|]. split;[exact (proj1 (Holds New))|].
  destruct (Paths New) as (prefix & r & v & val & t & w & post & Cut & Beg & Step & End & At & History & Projection & Empty & Width & Kept).
  exists prefix,r,v,val,t,w,post.
  refine (conj Cut (conj Beg (conj Step (conj End (conj At (conj Empty (conj _ _))))))).
  { intros tree Out. destruct (proj1 (History _ Out)) as [Physical Origin].
    exact (after_registration _ _ _ _ _ _ _ Physical Origin). }
  intros raw l x ds k body Auto Fresh Read Hit Ask.
  destruct (Projection _ _ _ _ _ _ Auto Fresh Read Hit Ask) as (depth & Bad & Steps & Access).
  exists a,depth. refine (conj Birth (conj (Limit _ New Auto Fresh)
    (conj Steps (conj (proj1 (Kept _ _ Fresh Bad)) _)))).
  intros rs Selected Many.
  destruct (Width l body depth rs x Fresh (NativeUnrTableReclamation.load_root _ _ _ _ Hit)
    Steps Selected Many) as [Count [place0 Shape]].
  split;[exact Count|]. exists place0. split;[exact Shape|].
  assert (Conflict : forall tree, outgoing (fst r) = Some tree ->
     rows tree = enc_terms rs -> rows_fit rs -> LinearCanonical.increasing rs ->
     ds = copy_needs (enc_expression rs x) -> depth = 0 /\
     NativeUnrCheckSlots.changed_difference i init (List.length (prefix ++ [BeginCell val])) es z
       (root q) (next (space (fst r))) tree /\
     NativeUnrCheckSlots.unarmed_terms i init (List.length (prefix ++ [BeginCell val])) es z (root q) /\
     NativeUnrCheckSlots.indexed_edit i init (List.length (prefix ++ [BeginCell val])) es z (root q)).
  { intros tree Out Rows Fit Inc Fee.
    rewrite NativeUnrTableStored.expression_needs in Fee.
    destruct (Access _ _ _ _ Shape Out Rows Fit Inc Selected Many Fee)
      as [[Owned Origin]|Changed];[exact (False_rect _ (Missing Origin))|exact Changed]. }
  split;[|exact Conflict].
  destruct (NativeUnrCheckSlots.integral_bill (KU 32) (KI 128) (List.length rs) ds) as [Fee|Wrong].
  - assert (Exact : ds = copy_needs (enc_expression rs x))
      by (rewrite NativeUnrTableStored.expression_needs;exact Fee).
    right. split;[exact Exact|].
    exact (NativeUnrCheckSlots.transferred_at_opening i init prefix (r,v) (List.length (prefix ++ [BeginCell val]))
      es z depth (root q) l rs (fst t) val place0
      (proj1 (Kept _ _ Fresh Bad)) (NativeUnrTableReclamation.load_root _ _ _ _ Hit) Steps Shape
      (fun tree Out => proj2 (proj1 (History tree Out)))
      (fun tree Out Rows Fit Inc => Conflict tree Out Rows Fit Inc Exact)).
  - left. split;[rewrite NativeUnrTableStored.expression_needs;exact Wrong|].
    intros cont Copy. rewrite Ask,(NativeUnrCheckSlots.payload_bill _ _ _ _ _ _ Read Hit Selected Many cont) in Copy.
    injection Copy as Bill _. exact (Wrong Bill).
Qed.

From CppL Require NativeUnrTableLoanGuard NativeUnrTableSecured.
Lemma charge_not_guarded : forall E tau own h K q f ds k,
  let p := ((E,(tau,NativeUnrBufferHost.PRunning (Load q f) K own h)) : B.point) in
  let after := ((E,(tau,NativeUnrBufferHost.PRunning (Acquire ds k) K own h)) : B.point) in
  B.stepP p = Some (Action Access,after) ->
  ~ NativeUnrTableLoanGuard.guarded p /\
  exists final, before_table p [Action Access; RequestAt (next (NativeUnrBufferMachine.client h)) 0 ds] final.
Proof.
  intros * Step.
  assert (Next : exists final, B.stepP after = Some (RequestAt (next (NativeUnrBufferMachine.client h)) 0 ds,final))
    by (eexists;reflexivity).
  destruct Next as [final Ask]. split.
  - intros Loan. destruct (NativeUnrTableSecured.guard_move _ _ _ Loan Step)
      as [(l & x & Bad)|[_ Token]];[discriminate|].
    destruct (NativeUnrTableSecured.guard_move _ _ _ Token Ask)
      as [(l & x & Bad)|[Bad _]];[discriminate|exact Bad].
  - exists final. econstructor;[exact Step|]. econstructor;[exact Ask|constructor].
Qed.

Definition terminal_read i init es (z : Route.point) q f K s :=
  exists R site tau own h raw l x ds k final active,
    let p := at_host i tau own h (Load q f) K in
    let after := at_host i tau own h (Acquire ds k) K in
    let v := (A.outside false site p,0) in
    let t := (fst R,(Some (l,x),next_return (snd (snd R)) v (Action Access))) in
    s = src own h /\ z = (R,v) /\ runs (Route.initial i init) es z /\
    result_at es i init es z tau own (fun _ => Load q f) K s (Normal (RVal VUnit)) /\
    fetch (memory s) q = Some raw /\ expression_load q raw = Some (l,x) /\ f raw = Acquire ds k /\
    Route.stepP z = Some (Action Access,(t,(A.outside false site after,0))) /\
    Route.copying t (A.outside false site after,0) = Some (actual i,s,l,x,ds) /\
    B.observes i after (tau,Running (Acquire ds k) K s) /\
    ~ NativeUnrTableLoanGuard.guarded p /\
    before_table p [Action Access; RequestAt (next s) 0 ds] final /\
    NativeUnrCheckCache.cache_birth i init es z active /\
    ~ known_copy i init es z active es (fst R) s q f.

Lemma terminal_charged : forall i init pi es R b site policy tau q f K own h,
  let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] policy,0)) in
  let s := src own h in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  reached i init pi (tau,Running (Load q f) K s) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) (Load q f) s ->
  opened_read i init es z q f K s ->
  charged_copies i init es z ->
  terminal_read i init es z q f K s.
Proof.
  intros * Ready Ow Fit Earlier Prior Past
    (raw & l & x & ds & k & tail & r0 & v0 & t0 & w0 & rho & held & saved & F & Read & Hit & Ask & _)
    (_ & _ & pre & r & v & val & t & w & post & Cut & Prefix & One & End & _)
    (active & Birth & Through).
  assert (Run : runs (Route.initial i init) es z).
  { rewrite Cut. refine (NativeUnrTableBufferFrame.routed_join _ _ _ _ _ Prefix _).
    econstructor;[exact One|exact End]. }
  destruct (NativeUnrTableSumRequest.client_state _ _ _ _ Run p (ex_intro _ site eq_refl))
    as (flag & label & n & Outside).
  unfold z in Outside. injection Outside as <- <- Eq <-. subst policy.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i init)
      (Stay _ _ _ _) (le_n _) (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (psi & source & Reach & View & _).
  assert (Base : B.observes i p source) by exact (proj1 View).
  rewrite (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ Base) in Base.
  destruct (NativeUnrTableSorted.acquiring_load i init pi R b site (turn (actual i)) tau q f K own h
    raw l x ds k Ready Past Base Read Hit Ask) as (Step & Copy & Next).
  destruct (NativeUnrCheckSlots.direct_client_step _ _ _ _ _ _ _ Step eq_refl eq_refl)
    as (other & back & On & Action). injection On as _ <-.
  destruct (charge_not_guarded _ _ _ _ _ _ _ _ _ Action) as (NotArmed & final & Walk).
  assert (Clear : b = false).
  { destruct b;[|reflexivity].
    pose proof (proj2 (NativeUnrTableSecured.secured_before
      (NativeUnrTableSecured.storage_at_launch NativeUnrTableCacheTag.launched_cache)
        _ _ Ready Ow Fit _ _ _ Prior Earlier Run) eq_refl) as [[_ [_ [Bad _]]] _].
    exact (False_rect _ (NotArmed Bad)). }
  subst b.
  exists R,site,tau,own,h,raw,l,x,ds,k,final,active.
  split;[reflexivity|]. split;[reflexivity|]. split;[exact Run|]. split.
  - exists z,[],site,h. split;[now rewrite app_nil_r|]. split;[exact Run|]. split;[constructor|].
    split;[reflexivity|]. destruct Base as (_ & _ & _ & Seen & Tracked).
    exact (conj Seen (conj Tracked I)).
  - refine (conj Read (conj Hit (conj Ask (conj Step (conj Copy (conj Next
      (conj NotArmed (conj Walk (conj Birth _))))))))).
    intro Known. destruct (Through es R site tau own h K q f [] (next s) ds final (eq_sym (app_nil_r es))
      Run (Stay _ _ _ _) Known Walk) as (data & rest & Bad & _). discriminate.
Qed.

Lemma builder_not_payload : forall M a fields,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  forall q g v p l b, lookup (root q) M = Some (Cell g v) ->
    expression p v = Some (l,b) -> root q <> a.
Proof.
  intros * Obj. intros * Get Shape Same. rewrite Same in Get.
  unfold fetch in Obj. cbn [root at_cell] in Obj. rewrite Get in Obj.
  destruct (current _ _);[|discriminate]. cbn [path_get contents] in Obj. injection Obj as ->.
  destruct fields as [|[field raw] rest];[discriminate Shape|destruct raw;discriminate Shape].
Qed.

Lemma no_prior_operand : forall i init es z first owner a finish J N cl M ds limits G r St q,
  entry_heap i init es z first ->
  NativeUnrCheckSystem.system_owner i first owner a finish J N ->
  NativeUnrTableBuildBoundary.prior_expression a ((a,cl)::N) M ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  entered_earlier i init es z q -> next (store_at i) <= root q ->
  forall g v p l b, lookup (root q) M = Some (Cell g v) ->
    expression p v = Some (l,b) -> False.
Proof.
  intros * Heap (sigma & saved & pc & rows & goal & pl & locals & k & F & handler & Here & _ & _ & _ & _ & ->)
    Prior Builder Age Fresh. intros * Get Shape.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (builder_not_payload _ _ _ Obj _ _ _ _ _ _ Get Shape) as Away.
  pose proof (Prior _ _ _ _ _ _ Away Get Shape) as CellAt.
  rewrite NativeCxxHeapLogic.lookup_cons_ne in CellAt by exact Away.
  destruct (Heap _ _ _ _ _ _ _ Here) as (Below & Bound & Low).
  destruct Bound as [[_ (c & r0 & f1 & f2 & g0 & l0 & vs & off & arity & Eq & _)]|[Bad _]];[|discriminate].
  injection Eq as Epc Rows Eg Epl Locals. subst rows locals.
  unfold NativeUnrTableBuildSystemCall.system_cells in CellAt. cbn [lookup] in CellAt.
  destruct (Nat.eqb (root q) (S (next (src owner saved))));[|destruct (Nat.eqb (root q) (next (src owner saved)))].
  1,2: injection CellAt as _ <-;discriminate Shape.
  exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ (Below _ _ CellAt) (Low _ Age Fresh))).
Qed.

Definition placed_since_with i init (y z : Route.point) q g depth T size (origin : drawing -> Prop) :=
  exists theta start events last,
    reached i init theta start /\ P.observes i (snd y) start /\
    course drawing reply event count (stepping i) theta start events last /\
    P.observes i (snd z) last /\
    origin start /\ NativeUnrCheckSlots.width_write i theta start events last (root q) g depth T size.

Definition placed_since i init y z q g depth T size :=
  placed_since_with i init y z q g depth T size (fun _ => True).

Lemma payload_from_client : forall i init (es : list event) R b site policy tau own h q f K,
  let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] policy,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall gen prefix y post rho owner live cmd F M c,
    let target := at_host i rho owner live cmd F in
    runs (Route.initial i init) prefix y -> runs y post z ->
    List.length prefix + List.length post <= List.length es ->
    NativeUnrTableRequests.at_client y target -> B.client_at i target (rho,Running cmd F (State M c)) ->
    (forall j v l, j <= gen -> lookup (root q) M = Some (Cell j v) ->
      expression (at_cell (root q)) v = Some (l,false) -> False) ->
    forall depth T size val, lookup (root q) (memory (src own h)) = Some (Cell gen val) ->
      NativeUnrCheckSlots.terms_width depth T size val -> 0 < size ->
      c <= Route.clock y /\ (Route.clock y <= root q \/
        (0 < gen /\ root q < Route.clock y /\ placed_since i init y z q gen depth T size)).
Proof.
  intros * Ready Ow Fit Earlier. intros * Beg Tail Len On At Empty.
  intros * Read Width Positive.
  destruct (NativeUnrTableAlive.live_path _ _ _ Ready Ow Earlier _ _ _ Beg [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (psi & start & Past & Observed & _).
  destruct (NativeUnrTableSumRequest.client_state _ _ _ _ Beg _ On) as (arm & name & digits & Loc).
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Heap.
  pose proof Observed as AtStart. rewrite Loc in AtStart.
  destruct (active_store _ _ _ _ _ _ _ _ _ _ AtStart) as (Clock & s0 & First & Raw).
  rewrite Heap in Clock,Raw.
  unfold Route.clock. rewrite <- (P.on_time _ _ _ Observed).
  split;[exact Clock|]. destruct (le_lt_dec (count start) (root q)) as [High|Low];[now left|right].
  destruct (NativeUnrTableCacheOrigin.source_interval i init _ Ready Earlier _ _ _ Tail
    _ _ _ Beg Len Past Observed) as (theta & events & last & Led & Course & Final).
  pose proof (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ (proj1 Final)) as End.
  subst last.
  assert (Live : ~ NativeUnrTableStable.retired (root q) (Running (Load q f) K (src own h))).
  { intros [_ Gone]. exact (Gone (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read))). }
  destruct (NativeUnrCheckSlots.width_at_source _ _ _ _ _ _ Ow Led Course _ _ _ _ _ _ _ _
    First eq_refl Low Live Read Positive Width) as [(j & v & EarlierGen & Found & AtWidth)|[Changed Event]].
  2: { split;[exact Changed|]. split;[exact Low|]. eexists theta,start,events,_. exact
         (conj Led (conj Observed (conj Course (conj Final (conj I Event))))). }
  exfalso.
  destruct ((proj2 (NativeUnrCheckSlots.width_shape _ _ _ _ AtWidth)) Positive (at_cell (root q)))
    as (l & Shape).
  rewrite Raw in Found. exact (Empty _ _ _ EarlierGen Found Shape).
Qed.

Lemma payload_after_client : forall i init (es : list event) R b site policy tau own h q f K,
  let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] policy,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix y post rho owner live cmd F M c,
    let target := at_host i rho owner live cmd F in
    runs (Route.initial i init) prefix y -> runs y post z ->
    List.length prefix + List.length post <= List.length es ->
    NativeUnrTableRequests.at_client y target -> B.client_at i target (rho,Running cmd F (State M c)) ->
    (forall v l, lookup (root q) M = Some (Cell 0 v) ->
      expression (at_cell (root q)) v = Some (l,false) -> False) ->
    forall depth T size val, lookup (root q) (memory (src own h)) = Some (Cell 0 val) ->
      NativeUnrCheckSlots.terms_width depth T size val -> 0 < size ->
      c <= Route.clock y /\ Route.clock y <= root q.
Proof.
  intros * Ready Ow Fit Earlier. intros * Beg Tail Len On At Empty.
  intros * Read Width Positive.
  assert (Clear : forall j v l, j <= 0 -> lookup (root q) M = Some (Cell j v) ->
      expression (at_cell (root q)) v = Some (l,false) -> False).
  { intros * Small. assert (j = 0) by lia. subst j. apply Empty. }
  destruct (payload_from_client i init es R b site policy tau own h q f K Ready Ow Fit Earlier
    0 _ _ _ _ _ _ _ _ _ _ Beg Tail Len On At Clear _ _ _ _ Read Width Positive)
    as [Clock [Low|[Later _]]];[now split|lia].
Qed.

Lemma payload_after_operand : forall i init (es : list event) R b site policy tau own h q f K,
  let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] policy,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix y post owner a term ty n g key F M d w sign poly,
    runs (Route.initial i init) prefix y -> runs y post z ->
    List.length prefix + List.length post <= List.length es ->
    expression_entered i y owner a term ty n g key F M d w sign poly ->
    (forall gen v from l flag, lookup (root q) M = Some (Cell gen v) ->
      expression from v = Some (l,flag) -> False) ->
    forall depth T size val, lookup (root q) (memory (src own h)) = Some (Cell 0 val) ->
      NativeUnrCheckSlots.terms_width depth T size val -> 0 < size ->
      S (S d) <= root q.
Proof.
  intros * Ready Ow Fit Earlier. intros * Beg Tail Len (rho & live & On & At) Empty.
  intros * Read Width Positive.
  enough (After : S (S d) <= Route.clock y /\ Route.clock y <= root q) by lia.
  refine (payload_after_client i init es R b site policy tau own h q f K Ready Ow Fit Earlier
    prefix y post _ _ _ _ _ _ _ Beg Tail Len On At _ _ _ _ _ Read Width Positive).
  intros v l Found Shape.
  cbn [NativeUnrTableBuildPoly.expression_cells lookup] in Found.
  destruct (Nat.eqb (root q) (S d));[|destruct (Nat.eqb (root q) d)].
  1,2: injection Found as <-;discriminate Shape.
  exact (Empty _ _ _ _ _ Found Shape).
Qed.

Definition opens_after i init es start node index :=
  forall prefix r v val t w post, es = prefix ++ BeginCell val :: post ->
    runs (Route.initial i init) prefix (r,v) ->
    Route.stepP (r,v) = Some (BeginCell val,(t,w)) ->
    NativeUnrCheckSlots.opens_slot index r v (BeginCell val) t ->
    exists e y rest, prefix = start ++ e :: rest /\
      Route.stepP node = Some (e,y) /\ runs y rest (r,v).

Lemma registered_first : forall i init es z start node a index,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  accepted_on i init es z start node a -> Route.clock node <= index ->
  opens_after i init es start node index.
Proof.
  intros * Ready Ow Fit Earlier
    [(e & suffix & picks & owner & mem & K & b & field & key & idx & k & All & Begin & _ & Call & _) _]
    Low prefix r v val t w post Cut Prefix Step Open.
  destruct (NativeUnrTableLastCache.routed_order _ _ _ _ _ Begin Prefix)
    as [Eq|[(event & y & rest & Next & Tail & Split)|(event & y & rest & Next & Tail & Split)]].
  - subst node. destruct Open as (flag & out & E & sigma & raw & cont & F & own & h & Seen & _).
    destruct v as [[[arm site] actual0 recent policy] digits]. cbn [fst snd A.active] in Seen,Call.
    injection Seen as -> ->. destruct digits;discriminate Call.
  - exists event,y,rest. exact (conj Split (conj Next Tail)).
  - destruct (NativeUnrCheckSlots.opening_route i init es Ready Ow Fit Earlier
      prefix r v val t w post index Cut Prefix Step Open)
      as (_ & _ & Born & rho & d & s & _ & After & _ & Old & _).
    rewrite (P.on_time _ _ _ After) in Old.
    rewrite Step in Next. injection Next as <- <-.
    assert (Len : List.length (prefix ++ [BeginCell val]) + List.length rest <= List.length es)
      by (rewrite All,Split,!length_app;cbn [List.length];lia).
    pose proof (NativeUnrTableLastCache.routed_clocks i init _ Ready Ow Fit Earlier
      _ _ _ Tail _ Born Len) as Time.
    exact (False_rect _ (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Old (Nat.le_trans _ _ _ Time Low)))).
Qed.

Definition charged_operand i init es z q s :=
  exists a d pre r v t u tail gap node,
    let event := BeginCell (enc_expression [] 0) in
    let start := pre ++ event :: gap in
    a < d /\ es = pre ++ event :: tail /\
    runs (Route.initial i init) pre (r,v) /\
    Route.stepP (r,v) = Some (event,(t,u)) /\ runs (t,u) tail z /\
    NativeUnrCheckSlots.initial_terms i init pre r v (S d) t /\
    runs (t,u) gap node /\ accepted_on i init es z start node a /\
    forall gen depth T size val, lookup (root q) (memory s) = Some (Cell gen val) ->
      NativeUnrCheckSlots.terms_width depth T size val -> 0 < size ->
      (S (S d) <= root q /\ Route.clock node <= root q /\ opens_after i init es start node (root q)) \/
      (0 < gen /\ root q < Route.clock node /\ placed_since i init node z q gen depth T size).

Lemma operand_width : forall i init es R b site policy tau own h q f K,
  let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] policy,0)) in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  settled_load i init es z -> client_terminal i init (List.length es) z p after_payment ->
  next (store_at i) <= root q -> charged_operand i init es z q (src own h).
Proof.
  intros * Ready Ow Fit Earlier Prior
    (_ & _ & _ & _ & _ & (picks & q0 & read & J & held & saved & [label Eq] & Age) &
      _ & _ & _ & _ & _ & (first & Heap & Active) & _) End Fresh.
  assert (Same : q = q0) by (unfold z,p in Eq;injection Eq;intros;assumption).
  subst q0.
  destruct (put_at_origin i init es z p first Ready Ow Fit Earlier Prior End eq_refl Active)
    as (owner & a & arg & ty & n & g & key & F & M & d & w & sign & poly & decls & limits & G & count &
      pre & r & pt & t & u & tail & gap & node & (finish & stack & N & cl & System & Previous) &
      Window & Early & Clock & Model & _ & Cut & Begin & Step & Rest & Entered & Terms & Run & Accepted).
  exists a,d,pre,r,pt,t,u,tail,gap,node.
  refine (conj (Nat.lt_trans _ _ _ Early Clock) (conj Cut (conj Begin (conj Step
    (conj Rest (conj Terms (conj Run (conj Accepted _)))))))).
  intros generation depth T size val Found Width Positive.
  pose proof (no_prior_operand i init es z first owner a finish stack N cl M decls limits G _ _ q
    Heap System Previous Model Age Fresh) as Empty.
  destruct Window as (rho & own0 & h0 & cmd & K0 & cells & c & w0 & sign0 & poly0 & x0 & On & At & Kept & fields & Builder).
  destruct (proj1 Accepted) as (e & suffix & picks1 & held1 & mem1 & frames1 & a0 & fld & b0 & idx & k &
    Full & Begin0 & End0 & _).
  assert (Len : List.length (pre ++ BeginCell (enc_expression [] 0) :: gap) + List.length (e::suffix)
       <= List.length es) by (rewrite Full,!length_app;lia).
  assert (Clear : forall j body place0, j <= generation -> lookup (root q) cells = Some (Cell j body) ->
      expression (at_cell (root q)) body = Some (place0,false) -> False).
  { intros * _ Get Shape.
    pose proof (builder_not_payload _ _ _ Builder _ _ _ _ _ _ Get Shape) as Away.
    pose proof (Kept _ _ _ _ _ _ Away Get Shape) as Old.
    cbn [NativeUnrTableBuildPoly.expression_cells lookup] in Old.
    destruct (Nat.eqb (root q) (S d));[|destruct (Nat.eqb (root q) d)].
    1,2: injection Old as _ <-;discriminate Shape.
    exact (Empty _ _ _ _ _ Old Shape). }
  destruct (payload_from_client i init es R b site policy tau own h q f K Ready Ow Fit Earlier
    generation _ _ _ _ _ _ _ _ _ _ Begin0 End0 Len On At Clear depth T size val Found Width Positive)
    as [_ [Later|Written]];[left|now right].
  split;[|exact (conj Later (registered_first _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Accepted Later))].
  assert (Born : runs (Route.initial i init) (pre ++ [BeginCell (enc_expression [] 0)]) (t,u))
    by (eapply routed_join;[exact Begin|econstructor;[exact Step|constructor]]).
  assert (Bound : List.length (pre ++ [BeginCell (enc_expression [] 0)]) + List.length gap <= List.length es).
  { rewrite !length_app in Len |- *. cbn [List.length] in Len |- *. lia. }
  pose proof (NativeUnrTableLastCache.routed_clocks i init _ Ready Ow Fit Earlier _ _ _ Run _ Born Bound) as Time.
  refine (Nat.le_trans _ _ _ _ (Nat.le_trans _ _ _ Time Later)).
  destruct Entered as (rho1 & live1 & Where & State1).
  destruct (NativeUnrTableSumRequest.client_state _ _ _ _ Born _ Where) as (arm & name & digits & Active1).
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ State1) as Data.
  unfold Route.clock. rewrite Active1.
  change (S (S d) <= next (src owner live1) + digits). rewrite Data. apply Nat.le_add_r.
Qed.

From CppL Require NativeKernelExpressionRead.

Definition automatic_charge_by edit i init es z q l rs :=
  exists h node a prefix r v val t w post e nextNode rest depth,
    let start := List.length (prefix ++ [BeginCell val]) in
    accepted_on i init es z h node a /\
    prefix = h ++ e :: rest /\ Route.stepP node = Some (e,nextNode) /\ runs nextNode rest (r,v) /\
    es = prefix ++ BeginCell val :: post /\
    Route.stepP (r,v) = Some (BeginCell val,(t,w)) /\ runs (t,w) post z /\
    NativeUnrCheckSlots.opens_slot (root q) r v (BeginCell val) t /\
    NativeCxxValue.path l = List.repeat PSome depth /\
    NativeUnrCheckSlots.terms_width depth T_terms (List.length rs) val /\
    NativeUnrCheckSlots.transferred_by edit i init prefix (r,v) start es z depth (root q) l rs (fst t).

Definition automatic_charge := automatic_charge_by NativeUnrCheckSlots.term_pair_edit.

Lemma automatic_scalar : forall i init es z q l rs x s body,
  ready i -> NativeUnrBufferDefinitions.checking i -> owed i -> fit (environment i) ->
  earlier i init (List.length es) -> receivers_before i init (List.length es) ->
  (forall last, P.observes i (snd z) last ->
    NativeUnrOpaque.store_of (snd last) = Some s /\ ~ NativeUnrTableStable.retired (root q) (snd last)) ->
  lookup (root q) (memory s) = Some (Cell 0 body) ->
  root l = root q -> fetch (memory s) l = Some (enc_expression rs x) -> rs <> [] ->
  automatic_charge i init es z q l rs ->
  automatic_charge_by NativeUnrCheckSlots.indexed_scalar i init es z q l rs.
Proof.
  intros * Ready Check Ow Fit Earlier Prior End Here Root Read Many
    (h & node & a & prefix & r & v & val & t & w & post & e & nextNode & rest & depth &
      Receipt & Part & One & More & Cut & Act & Tail & Open & Path & Shape & Transfer).
  exists h,node,a,prefix,r,v,val,t,w,post,e,nextNode,rest,depth.
  refine (conj Receipt (conj Part (conj One (conj More (conj Cut (conj Act (conj Tail (conj Open
    (conj Path (conj Shape _)))))))))).
  destruct Transfer as [Empty|(tree & Out & Slot & Table & [Local|[Wrong|(-> & Changed & Unarmed & _)]])];
    [now left| | |].
  all: right;exists tree;refine (conj Out (conj Slot (conj Table _))).
  - now left.
  - right. now left.
  - right. right. refine (conj eq_refl (conj Changed (conj Unarmed _))).
    unfold fetch in Read. rewrite Root,Here in Read.
    destruct (current _ _);[|discriminate]. rewrite Path in Read.
    change (Some body = Some (enc_expression rs x)) in Read. injection Read as ->.
    refine (NativeUnrCheckSlots.indexed_scalar_after i init _ es z _ s rs x
      Ready Check Ow Fit Earlier Prior _ _ Many Unarmed).
    + intros last Seen. destruct (End _ Seen) as [Store Alive].
      split;[exact Store|]. split;[exact Alive|]. exists (enc_expression rs x). now split.
    + unfold fetch. cbn [root at_cell current version]. now rewrite Here.
Qed.

Lemma automatic_after_receipt : forall i init es z q f K s raw l x ds k body rs,
  opened_read i init es z q f K s -> charged_operand i init es z q s ->
  fetch (memory s) q = Some raw -> expression_load q raw = Some (l,x) -> f raw = Acquire ds k ->
  lookup (root q) (memory s) = Some (Cell 0 body) ->
  Forall (fun st => st=PSome) (NativeCxxValue.path q) ->
  fetch (memory s) l = Some (enc_expression rs x) -> rs <> [] ->
  ds = copy_needs (enc_expression rs x) -> automatic_charge i init es z q l rs.
Proof.
  intros * (_ & _ & prefix & r & v & val & t & w & post & Cut & Begin & Act & Tail & Open & _ & _ & Project)
    (a & d & pre & _ & _ & _ & _ & _ & gap & node & _ & _ & _ & _ & _ & _ & _ & Receipt & Count)
    Read Hit Ask Here Auto Have Many Fee.
  destruct (Project _ _ _ _ _ _ Auto Here Read Hit Ask) as (_ & depth & _ & _ & Path & _ & Width).
  destruct (Width rs Have Many) as (Shape & _ & _ & [[Bad _]|[_ Transfer]] & _);[contradiction|].
  assert (Selected : NativeUnrCheckSlots.terms_width depth T_terms (List.length rs) body).
  { unfold fetch in Have. rewrite (NativeUnrTableReclamation.load_root _ _ _ _ Hit),Here in Have.
    destruct (current _ _);[|discriminate]. cbn [contents] in Have. rewrite Path in Have.
    exists (enc_terms rs),[(F_constant,V_wide x)]. split;[exact Have|apply length_map]. }
  destruct (Count _ _ _ _ _ Here Selected ltac:(destruct rs;[contradiction|cbn;lia]))
    as [(_ & _ & Opens)|[Bad _]];[|lia].
  destruct (Opens _ _ _ _ _ _ _ Cut Begin Act Open) as (e & y & rest & Part & One & More).
  eexists _,node,a,prefix,r,v,val,t,w,post,e,y,rest,depth.
  exact (conj Receipt (conj Part (conj One (conj More (conj Cut (conj Act (conj Tail (conj Open
    (conj Path (conj Shape Transfer)))))))))).
Qed.

Definition installed_width i init es z q depth T size prefix (r : Route.store) v t val :=
  let loc := NativeUnrTableExpressionFrame.terms_at depth (root q) in
  NativeUnrCheckSlots.terms_width depth T size val /\
  expression (at_cell (root q)) val = Some (loc,false) /\ outgoing t = None /\
  ((outgoing (fst r) = None /\ addresses t loc = None) \/
   exists tree, outgoing (fst r) = Some tree /\ addresses t loc = Some (next (space (fst r))) /\
     table_in (memory (space t)) (next (space (fst r))) 0 tree /\
     from_opening i init prefix (r,v) es z tree).

Definition opened_width i init es z q h depth T size start node :=
  exists prefix r v val t w post e y rest,
    prefix = start ++ e :: rest /\ Route.stepP node = Some (e,y) /\ runs y rest (r,v) /\
    es = prefix ++ BeginCell val :: post /\ runs (Route.initial i init) prefix (r,v) /\
    Route.stepP (r,v) = Some (BeginCell val,(t,w)) /\ runs (t,w) post z /\
    NativeUnrCheckSlots.opens_slot (root q) r v (BeginCell val) t /\
    (installed_width i init es z q depth T size prefix r v (fst t) val \/
     (0 < h /\ placed_since_with i init (t,w) z q h depth T size
       (NativeUnrTableCacheTag.declared_value i (root q) val))).

Lemma birth_width : forall i init es z q h s body start node val,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  NativeUnrCheckSlots.selected_generation i init es z (root q) h body s val ->
  opens_after i init es start node (root q) ->
  lookup (root q) (memory s) = Some (Cell h body) ->
  forall depth T size, 0 < size -> NativeUnrCheckSlots.terms_width depth T size body ->
    opened_width i init es z q h depth T size start node.
Proof.
  intros * Ready Ow Fit Earlier Prior
    (prefix & r & v & t & w & post & pi & d & events & last & first & Cut & Begin & Step & End & Slot &
      Reached & Start & Entry & Birth & Course & Final & Store & Clock & Old & Live & Declared & _) Open Read.
  intros * Positive Width.
  destruct (Open _ _ _ _ _ _ _ Cut Begin Step Slot) as (e & y & rest & Part & One & More).
  exists prefix,r,v,val,t,w,post,e,y,rest.
  refine (conj Part (conj One (conj More (conj Cut (conj Begin (conj Step (conj End (conj Slot _)))))))).
  destruct (NativeUnrCheckSlots.width_at_source _ _ _ _ _ _ Ow Reached Course _ _ _ _ _ _ _ _
    Entry Store Old Live Read Positive Width) as [(gen & x & _ & Found & At)|[New Written]].
  2: { right. split;[exact New|]. exists pi,d,events,last.
       exact (conj Reached (conj Start (conj Course (conj Final (conj Declared Written))))). }
  left. rewrite Birth in Found. injection Found as <- <-.
  pose proof (NativeUnrCheckSlots.width_shape _ _ _ _ At) as [Bad Shape].
  destruct (Shape Positive (at_cell (root q))) as (p & Hit).
  assert (Len : List.length prefix < List.length es)
    by (rewrite Cut,length_app;cbn [List.length];lia).
  pose proof (NativeUnrCheckSlots.birth_installation _ _ _ Ready Ow Fit Earlier Prior
    _ _ _ _ _ _ _ Len Begin Slot Clock Bad) as Installed.
  unfold NativeUnrCheckSlots.installation in Installed. rewrite Hit in Installed.
  destruct Installed as (-> & Empty & Taken).
  split;[exact At|]. split;[exact Hit|]. split;[exact Empty|].
  destruct (outgoing (fst r)) as [tree|] eqn:Out.
  2: { left. now split. }
  right. exists tree. unfold NativeUnrTableOwnership.detached in Taken. rewrite Out in Taken.
  split;[reflexivity|]. split;[exact (proj1 Taken)|]. split;[exact (proj2 Taken)|].
  pose proof (NativeUnrCheckSlots.actual_release i init _ Ready Ow Fit Earlier Prior
    _ _ tree (Nat.lt_le_incl _ _ Len)
    (NativeUnrCheckSlots.prior_release i init _ Ready Ow Fit Earlier Prior
      _ _ tree (Nat.lt_le_incl _ _ Len) Begin Out)) as Physical.
  exact (after_registration _ _ _ _ _ _ _ Physical (NativeUnrCheckSlots.source_of_release i init _
    Ready Ow Fit Earlier _ _ tree (Nat.lt_le_incl _ _ Len) Physical)).
Qed.

Definition registered_width i init es z q h depth T size :=
  exists start node a, accepted_on i init es z start node a /\
    ((a < root q /\ Route.clock node <= root q /\ opens_after i init es start node (root q) /\
      opened_width i init es z q h depth T size start node) \/
     (0 < h /\ root q < Route.clock node /\ placed_since i init node z q h depth T size)).

Lemma receipt_width : forall i init es z q s h body val depth T size,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  NativeUnrCheckSlots.selected_generation i init es z (root q) h body s val ->
  charged_operand i init es z q s ->
  lookup (root q) (memory s) = Some (Cell h body) ->
  NativeUnrCheckSlots.terms_width depth T size body -> 0 < size ->
  registered_width i init es z q h depth T size.
Proof.
  intros * Ready Ow Fit Earlier Prior Opened
    (a & d & pre & _ & _ & _ & _ & _ & gap & node & Low & _ & _ & _ & _ & _ & _ & Receipt & Count)
    Here Width Positive.
  eexists _,node,a. split;[exact Receipt|].
  destruct (Count _ _ _ _ _ Here Width Positive) as [(Later & After & Open)|Written];[left|now right].
  split;[lia|]. split;[exact After|]. split;[exact Open|].
  exact (birth_width _ _ _ _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Prior Opened Open Here _ _ _ Positive Width).
Qed.

Definition selected_lifetime i init es z q h l T rows body val :=
  ~ Forall (fun st => st=PSome) (NativeCxxValue.path l) \/
  (NativeUnrCheckSlots.selected_body i init es z (root q) h
    (List.length (NativeCxxValue.path l)) body val /\
   (rows = ([] : list (value * value)) \/
    registered_width i init es z q h (List.length (NativeCxxValue.path l)) T (List.length rows))).

Lemma optional_path : forall path, Forall (fun st => st=PSome) path ->
  path = List.repeat PSome (List.length path).
Proof.
  intros * All. induction All as [|st tail -> Rest IH];[reflexivity|]. cbn. now f_equal.
Qed.

Lemma selected_after_insertion : forall i init es z q s h body l T rows ty x val,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  NativeUnrBufferDefinitions.checking i ->
  (forall last, P.observes i (snd (z : Route.point)) last -> NativeUnrOpaque.store_of (snd last) = Some s /\
    ~ NativeUnrTableStable.retired (root q) (snd last)) ->
  NativeUnrCheckSlots.selected_generation i init es z (root q) h body s val ->
  charged_operand i init es z q s ->
  lookup (root q) (memory s) = Some (Cell h body) ->
  path_get (NativeCxxValue.path l) body =
    Some (NativeUnrCheckSlots.loaded_expression F_terms T rows F_constant ty x) ->
  selected_lifetime i init es z q h l T rows body val.
Proof.
  intros * Ready Ow Fit Earlier Prior Check Final Opened Paid Here Get.
  destruct (Forall_dec (fun st => st=PSome) (fun st => ltac:(destruct st;first [left;reflexivity|right;discriminate]))
      (NativeCxxValue.path l)) as [Auto|Bad];[right|now left].
  set (depth := List.length (NativeCxxValue.path l)).
  pose proof (optional_path _ Auto) as Path. fold depth in Path.
  assert (Width : NativeUnrCheckSlots.terms_width depth T (List.length rows) body).
  { exists rows,[(F_constant,VInt ty x)]. split;[now rewrite <- Path|reflexivity]. }
  split.
  { refine (NativeUnrCheckSlots.selected_body_at _ _ _ _ _ _ _ _ _ _ Check Ow Here Opened _).
    exact (NativeUnrCheckSlots.selection_lifetime _ _ _ _ _ _ _ _ _ _
      Ready Check Ow Fit Earlier Prior Here (proj1 (NativeUnrCheckSlots.width_shape _ _ _ _ Width)) Final Opened). }
  destruct rows as [|r rows];[now left|right].
  exact (receipt_width _ _ _ _ _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Prior Opened Paid Here Width ltac:(cbn;lia)).
Qed.

Definition charge_case i init es z q (f : value -> command) s :=
  exists raw l x ds k h body d T rows ty,
    let payload := NativeUnrCheckSlots.loaded_expression F_terms T rows F_constant ty x in
    fetch (memory s) q = Some raw /\ expression_load q raw = Some (l,x) /\ f raw = Acquire ds k /\
    lookup (root q) (memory s) = Some (Cell h body) /\
    path_get (NativeCxxValue.path q) body = Some raw /\
    root l = root q /\
    NativeCxxValue.path l = NativeCxxValue.path q ++ List.repeat PSome d /\
    path_get (NativeCxxValue.path l) body = Some payload /\
    (exists val, NativeUnrCheckSlots.selected_generation i init es z (root q) h body s val /\
      selected_lifetime i init es z q h l T rows body val) /\
    ((fetch (memory s) l = None /\ version q = None /\ version l = Some 0 /\ h <> 0 /\ d <> 0) \/
     (fetch (memory s) l = Some payload /\
       (NativeKernelExpressionRead.read_expression payload = None \/
        payload = enc_expression [] x \/
        exists rs, payload = enc_expression rs x /\ rs <> [] /\
          ((ds <> copy_needs (enc_expression rs x) /\
            forall cont, f raw <> NativeUnrLibrary.copy raw cont) \/
           (ds = copy_needs (enc_expression rs x) /\
            ~ NativeUnrTableDonors.owner (fst (fst z)) s l rs /\
            (~ Forall (fun st => st=PSome) (NativeCxxValue.path q) \/
             exists depth, NativeCxxValue.path l = List.repeat PSome depth /\
               registered_width i init es z q h depth T_terms (List.length rs) /\
               ((h = 0 /\ automatic_charge_by NativeUnrCheckSlots.indexed_scalar i init es z q l rs) \/
                (0 < h /\ exists val,
                  NativeUnrCheckSlots.selected_generation i init es z (root q) h body s val /\
                  NativeUnrCheckSlots.changed_receipt i init es z (root q) depth val l rs)))))))).

Lemma receipt_charge : forall i init es z q f K s pi choices,
  ready i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  NativeUnrBufferDefinitions.checking i -> owed i -> reached i init pi (choices,Running (Load q f) K s) ->
  opened_read i init es z q f K s -> charged_operand i init es z q s ->
  terminal_read i init es z q f K s -> charge_case i init es z q f s.
Proof.
  intros * Ready Fit Earlier Prior Checking Owed Past Open Paid (R & site & tau & own & mem & raw & l & x & ds & k & final & a & Source & ZEnd &
    Trace & _ & Read & Hit & Ask & _ & _ & _ & _ & _ & _ & Missing).
  destruct (NativeUnrCheckSlots.selected_fields _ _ _ _ _ Read Hit)
    as (h & body & d & first & T & rows & last & ty & Here & At & Root & Path & Get & Selected & Decoded).
  pose proof Get as Projected. rewrite Path,NativeCxxLogic.path_get_app,At in Projected.
  pose proof (proj2 (NativeUnrCheckLoads.loaded_value _ _ _ _ _ _ _ _ Checking Owed Past) raw Read) as Value.
  pose proof (@NativeUnrDefinitionLoads.local_get NativeUnrDefinitionLoads.AllValues
    _ _ _ _ Projected Value) as Object.
  pose proof (@NativeUnrDefinitionLoads.node NativeUnrDefinitionLoads.AllValues _ _ Object) as Names.
  change ((Pos.eqb first F_terms && Pos.eqb last F_constant)%bool = true) in Names.
  apply andb_prop in Names as [First Last]. apply Pos.eqb_eq in First,Last. subst first last.
  exists raw,l,x,ds,k,h,body,d,T,rows,ty.
  refine (conj Read (conj Hit (conj Ask (conj Here (conj At (conj Root (conj Path (conj Get _)))))))).
  assert (Final : forall last, P.observes i (snd z) last ->
    NativeUnrOpaque.store_of (snd last) = Some s /\ ~ NativeUnrTableStable.retired (root q) (snd last)).
  { intros last Seen. rewrite ZEnd in Seen. rewrite (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ (proj1 Seen)).
    subst s. split;[reflexivity|]. intros [_ Gone].
    exact (Gone (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here))). }
  assert (Generation : exists val, NativeUnrCheckSlots.selected_generation i init es z (root q) h body s val).
  { destruct Open as (_ & _ & prefix & r & v & val & t & w & post & Cut & Beg & Step & End & Slot & _).
    exists val. exact (NativeUnrCheckSlots.selected_since_opening _ _ _ _ _ _ _ _
      Ready Owed Fit Earlier Here Final prefix r v val t w post Cut Beg Step End Slot). }
  split.
  { destruct Generation as [val Opened]. exists val. split;[exact Opened|].
    exact (selected_after_insertion _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Ready Owed Fit Earlier Prior Checking Final Opened Paid Here Get). }
  destruct Selected as [Have|Stale];[right;split;[exact Have|]|now left].
  destruct Decoded as [Bad|[rs Eq]];[now left|right].
  destruct rs as [|r rs];[now left|right]. exists (r::rs). split;[exact Eq|]. split;[discriminate|].
  rewrite Eq in Have.
  destruct (NativeUnrCheckSlots.integral_bill (KU 32) (KI 128) (List.length (r::rs)) ds) as [Fee|Wrong].
  2: { left. split;[rewrite NativeUnrTableStored.expression_needs;exact Wrong|].
       intros cont Copy. rewrite Ask,(NativeUnrCheckSlots.payload_bill _ _ _ _ _ _ Read Hit Have
         ltac:(discriminate) cont) in Copy. injection Copy as Bill _. exact (Wrong Bill). }
  right. assert (Exact : ds = copy_needs (enc_expression (r::rs) x))
    by (rewrite NativeUnrTableStored.expression_needs;exact Fee).
  assert (Absent : ~ NativeUnrTableDonors.owner (fst (fst z)) s l (r::rs)).
  { intro Owner. rewrite ZEnd in Owner. apply Missing. left. exists raw,l,x,ds,k.
    refine (conj Read (conj Hit (conj Ask _))). exists (r::rs).
    split;[exact Have|]. split;[exact Owner|]. split;[discriminate|exact Fee]. }
  split;[exact Exact|]. split;[exact Absent|].
  destruct (Forall_dec (fun st => st=PSome) (fun st => ltac:(destruct st;first [left;reflexivity|right;discriminate]))
      (NativeCxxValue.path q)) as [Auto|Bad];[right|now left].
  pose proof (optional_path _ Auto) as AutoQ.
  assert (PathL : NativeCxxValue.path l = List.repeat PSome (List.length (NativeCxxValue.path q) + d)).
  { rewrite Path,List.repeat_app. now rewrite <- AutoQ. }
  set (depth := List.length (NativeCxxValue.path q) + d) in *.
  assert (Width : NativeUnrCheckSlots.terms_width depth T_terms (List.length (r::rs)) body).
  { exists (enc_terms (r::rs)),[(F_constant,V_wide x)].
    split;[rewrite <- PathL,Get,Eq;reflexivity|apply length_map]. }
  destruct Generation as [val Opened]. exists depth. split;[exact PathL|]. split.
  { exact (receipt_width _ _ _ _ _ _ _ _ _ _ _ _ Ready Owed Fit Earlier Prior Opened Paid Here Width ltac:(cbn;lia)). }
  destruct h as [|h].
  - left. split;[reflexivity|].
    refine (automatic_scalar i init es z q l (r::rs) x s body Ready Checking Owed Fit Earlier Prior
      Final Here Root Have ltac:(discriminate) _).
    exact (automatic_after_receipt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Open Paid Read Hit Ask Here Auto Have ltac:(discriminate) Exact).
  - right. split;[lia|]. exists val. split;[exact Opened|].
    refine (NativeUnrCheckSlots.changed_receipt_at _ _ _ _ _ (S h) _ _ _ _ _
      Ready Owed Fit Earlier Prior Trace Root PathL Absent _).
    exact (NativeUnrCheckSlots.selection_lifetime _ _ _ _ _ _ _ _ _ _
      Ready Checking Owed Fit Earlier Prior Here (proj1 (NativeUnrCheckSlots.width_shape _ _ _ _ Width)) Final Opened).
Qed.

Definition read_evidence i init es z q f K s :=
  read_queries i init es z q f s /\
  (exists a, NativeUnrCheckCache.cache_birth i init es z a /\ queried_hits i init es z q f s a) /\
  paid_expressions i init es z /\ ~ attached_payload (fst (fst z)) s q f /\
  opened_read i init es z q f K s /\ terminal_read i init es z q f K s /\
  operand_put i init es z /\ charged_operand i init es z q s /\ charge_case i init es z q f s.

Lemma settled_reads : forall ctx im init pi es R b site policy tau q f K own h,
  let i := Check ctx im in let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] policy,0)) in
  let s := src own h in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  reached i init pi (tau,Running (Load q f) K s) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) (Load q f) s ->
  settled_load i init es z ->
  client_terminal i init (List.length es) z p after_payment ->
  ~ NativeUnrTableRowAccess.row_origin i init (List.length es) (fst R) (Load q f) s ->
  read_evidence i init es z q f K s.
Proof.
  intros * Ready Ow Fit Earlier Prior Past Request Paid Terminal Missing.
  split;[exact (queries_at_charge i init es z tau own h q f K Ready Ow Fit Earlier Prior Terminal Missing)|].
  split;[exact (query_at_charge i init es z tau own h q f K Ready Ow Fit Earlier Prior Paid Terminal Missing)|].
  destruct (settled_expressions i init es z tau own h q f K Ready Ow Fit Earlier Prior Paid Terminal Missing)
    as [Detached Direct].
  split;[exact Direct|]. split;[exact Detached|].
  pose proof (read_history ctx im init pi es R b site policy tau q f K own h Ow Past Request Paid Missing) as Open.
  split;[exact Open|].
  pose proof (terminal_charged i init pi es R b site policy tau q f K own h Ready Ow Fit Earlier Prior Past Request Open
    (settled_crossings i init es z tau own h q f K Paid (proj1 Terminal) Missing)) as Charge.
  split;[exact Charge|].
  split;[exact (settled_operand i init es z p Ready Ow Fit Earlier Prior Terminal eq_refl Paid)|].
  pose proof (operand_width i init es R b site policy tau own h q f K Ready Ow Fit Earlier Prior Paid Terminal
    (proj1 Open)) as Width.
  exact (conj Width (receipt_charge i init es z q f K s pi tau Ready Fit Earlier Prior I Ow Past Open Width Charge)).
Qed.
