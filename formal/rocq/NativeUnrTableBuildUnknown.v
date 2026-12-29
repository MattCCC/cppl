From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeCxxFrames Linear Normalize NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit.
From CppL Require Import NativeUnrTableBuildPrefixFlow NativeUnrTableCache.
From CppL Require NativeUnrTablePathConvertScope NativeUnrTablePathValue NativeKernelPolynomial NativeKernelLinearValue NativeKernelLinearSteps.
From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableBuildWrapTail NativeUnrTableBuildWrapRange.
From CppL Require Import NativeUnrTableBuildWrapProduct NativeUnrTableScaleMultiply NativeUnrTableBuildWrapSums.
From CppL Require Import NativeUnrTableBuildBounded NativeUnrTableBuildWrapTools NativeUnrTableDepth.
From CppL Require NativeUnrTablePathMove NativeUnrTableIndexGuard.
From CppL Require Import NativeUnrTableBuildRecord.
From CppL Require Import NativeUnrTableRegistrationBound NativeUnrTableScaleText
  NativeUnrTableFinishText NativeUnrTableFinishInvocation NativeUnrTableBuildText.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
From CppL Require Import NativeUnrTableBuildConstrain.
From CppL Require LinearCanonical NativeKernelRefutes.
From CppL Require Import NativeUnrTablePathGuard NativeUnrTableBuildEither
  NativeUnrTableBuildNegated NativeUnrTableScaleInvocation NativeUnrTablePathEqualityCall
  NativeUnrTablePathConvertText NativeUnrTablePathConverted NativeUnrTablePathConvertScope
  NativeUnrTableBuildLiteral.
From CppL Require Import NativeUnrTableBuildSameSign NativeUnrTableSubtractLoop
  NativeUnrTableSubtractInvocation NativeUnrTableSubtractCopy NativeUnrTableSubtractRelease.
Local Opaque NativeCxxInteger.convert.


From CppL Require Import NativeUnrTableBuildBoundsCalls.
Local Abbreviation signed_slot M n s := ((n,Cell 0 (VBool s)) :: M).

Local Abbreviation constant_failure := (Normal (rejected (NativeKernelSubtractDiagnostic.malformed constant_message))).
Ltac bounds_unwind :=
  repeat apply pass_drop;
  refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].
Ltac bounds_return :=
  repeat (expose_source;apply pass_leave); expose_source;step_control;apply resting.

Ltac bounds_store Kept := first [exact Kept | do 3 eexists;reflexivity].
Ltac bounds_throw Walk Run Seen base clock err Kept :=
  eapply close_bounds; [exact Walk|exact Run|exact Seen|];
  exists [],base,clock,(Thrown err);split;[bounds_unwind|split;[exact I|bounds_store Kept]].

Ltac bounds_reject i Walk Run Seen base clock msg Ne name Kept :=
  let c := fresh "char" in let rest := fresh "rest" in
  eapply close_bounds; [exact Walk|exact Run|exact Seen|];
  exists (diagnostic_cost (S clock) msg),base,(S (S clock)),(constraint_failure (actual i) (S clock) msg);
  split;[|split;[apply failure_unit|bounds_store Kept]];
  destruct msg as [|c rest];[contradiction|];
  cbn [snd];bound_error name (actual i) (String c rest);[bounds_unwind|bounds_return].

Tactic Notation "on_rows" constr(i) constr(call) constr(name) constr(base) constr(Kept)
    ident(d) ident(rs) ident(x) ident(Rows) ident(Walk) ident(Run) ident(Seen) :=
  let es := fresh "history" in let h := fresh "front" in let Time := fresh "Time" in
  let r := fresh "result" in let Answer := fresh "Answer" in let err := fresh "err" in
  let msg := fresh "msg" in let Ne := fresh "Ne" in
  destruct call as (es & h & d & r & Time & Answer & Walk & Run & Seen);
  destruct r as [r|err];
    [destruct Answer as [(rs & x & -> & Rows)|(msg & Ne & ->)];
      [|bounds_reject i Walk Run Seen base d msg Ne name Kept]
    |bounds_throw Walk Run Seen base d err Kept].

Ltac bounds_declare :=
  expose_source;apply pass_begin;expose_source;
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].


Ltac bounds_failed Walk Run Seen base clock name Kept :=
  let Mark := fresh "Mark" in
  eapply close_bounds; [exact Walk|exact Run|exact Seen|];
  exists [],base,(S clock),constant_failure;
  split;[|split;[exists false,(NativeKernelSubtractDiagnostic.malformed constant_message);reflexivity
                |bounds_store Kept]];
  cbn [snd ends]; bounds_declare;
  assert (Mark : NativeUnrMarks.given_here kernel_marks division_scope name = false)
    by (vm_compute;reflexivity);
  rewrite Mark; expose_source; eapply pass_load;
    [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|bounds_return].

Tactic Notation "on_either" constr(call) constr(name) constr(base) constr(Kept)
    ident(tag) ident(ds) ident(b) ident(Walk) ident(Run) ident(Seen) :=
  let es := fresh "history" in let h := fresh "front" in let L := fresh "L" in let Eq := fresh "Eq" in
  let r := fresh "result" in let Effect := fresh "Effect" in let err := fresh "err" in
  destruct call as (es & h & L & b & r & Walk & Run & Seen & Effect);
  destruct Effect as [[[-> [err ->]]|(tag & ds & Eq & ->)]|[-> ->]];
    [bounds_throw Walk Run Seen base b err Kept
    |subst L
    |bounds_failed Walk Run Seen base b name Kept].

Local Ltac read_expected Get :=
  do 2 (expose_source; eapply pass_load;
    [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get)|reflexivity|reflexivity|]);
  expose_source; eapply pass_part; [exact Get|reflexivity|expose_source].

Local Ltac opposite_arguments E neg side Left Right :=
  let digit := fresh "digit" in let h := fresh "choice" in
  bounds_declare; apply pass_order;intro digit; cbv beta;
  either_arguments E digit (payload neg) 0%Z (payload side) 1%Z;
  [constructor; [intro h;read_expected Left;apply resting|];
   constructor; [intro h;apply resting|];
   constructor; [intro h;read_expected Right;apply resting|];
   constructor; [intro h;apply resting|constructor]
  |expose_source].

Theorem unknown_invoked : forall i u sigma own h ret K M n a p d q s rs x vs y ws z g H cs ds tag,
  let c := Invoke 453 (unknown_args a p d q s) ret in
  let origin := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  lookup a M = Some (Cell g (around (with_disjunctions H ds) cs)) ->
  root p <> a -> d <> a -> root q <> a ->
  fetch M p = Some (enc_expression rs x) -> lookup d M = Some (Cell tag (enc_expression vs y)) ->
  fetch M q = Some (enc_expression ws z) ->
  donor_rows rs x -> donor_rows vs y -> donor_rows ws z -> client_at i first origin ->
  bounds_exit i origin first u sigma own ret K a M H.
Proof.
  intros * Get Away Ne Off P D Q Terms1 Terms2 Terms3 At.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ D) as Read.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  pose proof (Below _ _ Get) as Early. pose proof (Below _ _ D) as Old.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ P Below) as Earlier.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Q Below) as Older.
  assert (Kept : exists t ns xs, M = update a (Cell t (around (with_disjunctions H ns) xs)) M).
  { exists g,ds,cs. symmetry. now apply update_same. }
  begin_bounds i u sigma own h c K M n 462%positive [RLoc (at_cell d);RLoc q].
  { exact (unknown_start (actual i) M n a p d q s rs x vs y ws z ret K P Read Q). }
  intros es saved node site W T A.
  assert (D1 : lookup d (signed_slot M n s) = Some (Cell tag (enc_expression vs y))).
  { rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact D. }
  assert (Q1 : fetch (signed_slot M n s) q = Some (enc_expression ws z)).
  { rewrite NativeCxxLogic.fetch_there by lia. exact Q. }
  on_rows i (subtract_called i origin first u es sigma own saved _ _ (signed_slot M n s)
    (S n) (at_cell d) q vs ws y z W T A (or_introl (ex_intro _ d (ex_intro _ tag (conj eq_refl D1))))
    Q1 Terms2 Terms3) "excess" M Kept b ex l Terms4 Walk Run Seen.
  bounds_next Walk Run Seen 450%positive (either_args a q 0 (payload b) 1).
  { bounds_declare. apply pass_order;intro digit. cbv beta.
    either_arguments (actual i) digit q 0%Z (payload b) 1%Z.
    - constructor; [intro h1;apply resting|]. constructor; [intro h1;apply resting|].
      constructor; [intro h1|constructor;[intro h1;apply resting|constructor]].
      do 2 (expose_source; eapply pass_load;
        [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|]).
      expose_source. eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|apply resting].
    - expose_source. eapply pass_peek with (v:=around (with_disjunctions H ds) cs); [|reflexivity|apply resting].
      cbn [tick born memory next]. do 2 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
      exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get). }
  intros es1 saved1 node1 site1 W1 T1 A1.
  set (B := (b,Cell 0 (operand_box true (enc_expression ex l)))::signed_slot M n s).
  assert (G1 : lookup a B = Some (Cell g (around (with_disjunctions H ds) cs))).
  { unfold B. do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get. }
  assert (Y1 : fetch B q = Some (enc_expression ws z)).
  { unfold B. rewrite NativeCxxLogic.fetch_there by lia. exact Q1. }
  assert (V1 : fetch B (payload b) = Some (enc_expression ex l)).
  { exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  assert (Zero : fits_wide 0) by (unfold fits_wide;lia).
  assert (One : fits_wide 1) by (unfold fits_wide;lia).
  on_either (either_called i origin first u es1 sigma own saved1 _ _ B (S (S b)) a q (payload b)
    ws z ex l 0 1 g H cs ds W1 T1 A1 G1 Y1 V1 Terms3 Terms4 Zero One)
    "below" M Kept g1 ds1 f Walk1 Run1 Seen1.
  unfold B in Run1,Seen1.
  do 2 rewrite NativeUnrTableTree.update_cons_ne in Run1,Seen1 by lia.
  set (M1 := update a (Cell g1 (around (with_disjunctions H ds1) cs)) M) in *.

  set (B1 := (b,Cell 0 (operand_box true (enc_expression ex l)))::signed_slot M1 n s).
  assert (Get1 : lookup a M1 = Some (Cell g1 (around (with_disjunctions H ds1) cs))).
  { exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get). }
  assert (D2 : lookup d B1 = Some (Cell tag (enc_expression vs y))).
  { unfold B1,M1. do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    rewrite NativeCxxHeapLogic.lookup_update_other by exact Ne. exact D. }
  destruct s.
  2: { bounds_next Walk1 Run1 Seen1 462%positive [RLoc (at_cell d);RLoc p].
       { bounds_declare. apply pass_leave. expose_source.
         eapply pass_load with (v:=VBool false).
         { cbn [born memory next]. try unfold B1. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
           exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
         { reflexivity. } { reflexivity. } expose_source. apply resting. }
       intros eu hu nu su Wu Tu Au.
       assert (P2 : fetch B1 p = Some (enc_expression rs x)).
       { unfold B1,M1. do 2 rewrite NativeCxxLogic.fetch_there by lia.
         unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact P. }
       pose proof (running_below _ _ _ _ _ _ _ _ Au) as Low.
       assert (Top : b < S f).
       { apply (Low b (Cell 0 (operand_box true (enc_expression ex l)))).
         apply NativeCxxHeapLogic.lookup_cons_eq. }
       on_rows i (subtract_called i origin first u eu sigma own hu _ _ B1 (S f) (at_cell d) p
         vs rs y x Wu Tu Au (or_introl (ex_intro _ d (ex_intro _ tag (conj eq_refl D2))))
         P2 Terms2 Terms1) "within" M1 Kept r within wx FitW Walk2 Run2 Seen2.
       bounds_next Walk2 Run2 Seen2 459%positive (argument_code a (payload r) (RVal (VInt (KI 32) 0))).
       { bounds_declare.
         do 2 (expose_source; eapply pass_load;
           [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|]).
         expose_source. eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|expose_source].
         eapply pass_peek with (v:=around (with_disjunctions H ds1) cs); [|reflexivity|apply resting].
         cbn [tick born memory next]. try unfold B1. do 3 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
         exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get1). }
       intros eu2 hu2 nu2 su2 Wu2 Tu2 Au2.
       set (R := (r,Cell 0 (operand_box true (enc_expression within wx)))::B1).
       assert (Link : lookup a R = Some (Cell g1 (around (with_disjunctions H ds1) cs))).
       { unfold R,B1. do 3 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get1. }
       assert (Fetch : fetch R (payload r) = Some (enc_expression within wx)).
       { exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
       destruct (constrain_called i origin first u eu2 sigma own hu2 _ _ R (S r) a (payload r)
         within wx (RVal (VInt (KI 32) 0)) (KI 32) 0 g1 (with_disjunctions H ds1) cs Wu2 Tu2 Au2
         Link Fetch eq_refl FitW Zero) as (eu3 & hu3 & N & b3 & reply & W3 & T3 & A3 & Done).
       eapply close_bounds; [exact W3|exact T3|exact A3|].
       destruct reply as [ans|err].
       2: { cbn [constraint_recorded] in Done. subst N.
            exists [],M1,b3,(Thrown err). split; [bounds_unwind|split;[exact I|bounds_store Kept]]. }
       destruct Done as [[-> [_ [_ Eq]]]|[-> ->]].
       - unfold R,B1,M1 in Eq. do 3 rewrite NativeUnrTableTree.update_cons_ne in Eq by lia.
         rewrite NativeCxxHeapLogic.update_update in Eq. subst N.
         exists [],(update a (Cell (S g1) (around (with_disjunctions H ds1)
           (cs ++ [constraint_value (kept_pairs within) (wx+0)]))) M),b3,(Normal (accepted VUnit)).
         split; [cbn [snd ends];bounds_return|]. split;[exists true,VUnit;reflexivity|bounds_store Kept].
       - exists [],M1,b3,constant_failure. split; [cbn [snd ends];bounds_return|].
         split; [exists false,(NativeKernelSubtractDiagnostic.malformed constant_message);reflexivity|bounds_store Kept]. }
  bounds_next Walk1 Run1 Seen1 461%positive [RLoc (at_cell d)].
  { bounds_declare. apply pass_leave. expose_source.
    eapply pass_load with (v:=VBool true).
    { cbn [born memory next]. try unfold B1. rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
      exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
    { reflexivity. } { reflexivity. } expose_source. apply resting. }
  intros es2 saved2 node2 site2 W2 T2 A2.
  pose proof (running_below _ _ _ _ _ _ _ _ A2) as Low2.
  assert (Top2 : b < S f).
  { apply (Low2 b (Cell 0 (operand_box true (enc_expression ex l)))).
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  on_rows i (negated_called i origin first u es2 sigma own saved2 _ _ B1 (S f) (at_cell d)
    vs y W2 T2 A2 (NativeCxxHeapLogic.fetch_cell _ _ _ _ D2) Terms2)
    "opposite" M1 Kept r opp ox FitO Walk2 Run2 Seen2.
  bounds_next Walk2 Run2 Seen2 462%positive [RLoc (payload r);RLoc q].
  { bounds_declare. apply pass_order;intro digit. cbv beta. binary_arguments.
    do 2 (expose_source; eapply pass_load;
      [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|]).
    expose_source. eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|expose_source].
    apply resting. }
  intros es3 saved3 node3 site3 W3 T3 A3.
  set (R := (r,Cell 0 (operand_box true (enc_expression opp ox)))::B1).
  assert (Qr : fetch R q = Some (enc_expression ws z)).
  { unfold R,B1,M1. do 3 rewrite NativeCxxLogic.fetch_there by lia.
    unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Off. exact Q. }
  on_rows i (subtract_called i origin first u es3 sigma own saved3 _ _ R (S (S r)) (payload r) q
    opp ws ox z W3 T3 A3 (or_intror (ex_intro _ r (conj eq_refl (NativeCxxHeapLogic.lookup_cons_eq _ _ _))))
    Qr FitO Terms3) "shortfall" M1 Kept j short sx FitS Walk3 Run3 Seen3.
  bounds_next Walk3 Run3 Seen3 450%positive (either_args a q 0 (payload j) 1).
  { bounds_declare. apply pass_order;intro digit. cbv beta.
    either_arguments (actual i) digit q 0%Z (payload j) 1%Z.
    - constructor; [intro h1;apply resting|]. constructor; [intro h1;apply resting|].
      constructor; [intro h1|constructor;[intro h1;apply resting|constructor]].
      do 2 (expose_source; eapply pass_load;
        [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|]).
      expose_source. eapply pass_part; [apply NativeCxxHeapLogic.lookup_cons_eq|reflexivity|apply resting].
    - expose_source. eapply pass_peek with (v:=around (with_disjunctions H ds1) cs); [|reflexivity|apply resting].
      cbn [tick born memory next]. unfold R,B1.
      do 4 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
      exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get1). }
  intros es4 saved4 node4 site4 W4 T4 A4.
  set (J := (j,Cell 0 (operand_box true (enc_expression short sx)))::R).
  assert (G4 : lookup a J = Some (Cell g1 (around (with_disjunctions H ds1) cs))).
  { unfold J,R,B1. do 4 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get1. }
  assert (Q4 : fetch J q = Some (enc_expression ws z)).
  { unfold J. rewrite NativeCxxLogic.fetch_there by lia. exact Qr. }
  assert (V4 : fetch J (payload j) = Some (enc_expression short sx)).
  { exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  on_either (either_called i origin first u es4 sigma own saved4 _ _ J (S (S j)) a q (payload j)
    ws z short sx 0 1 g1 H cs ds1 W4 T4 A4 G4 Q4 V4 Terms3 FitS Zero One)
    "above" M1 Kept g2 ds2 k Walk4 Run4 Seen4.
  unfold J,R,B1,M1 in Run4,Seen4.
  do 4 rewrite NativeUnrTableTree.update_cons_ne in Run4,Seen4 by lia.
  rewrite NativeCxxHeapLogic.update_update in Run4,Seen4.
  set (M2 := update a (Cell g2 (around (with_disjunctions H ds2) cs)) M) in *.
  set (J2 := (j,Cell 0 (operand_box true (enc_expression short sx))) ::
    (r,Cell 0 (operand_box true (enc_expression opp ox))) ::
    (b,Cell 0 (operand_box true (enc_expression ex l))) :: signed_slot M2 n true).
  assert (Get2 : lookup a M2 = Some (Cell g2 (around (with_disjunctions H ds2) cs))).
  { exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get). }
  bounds_next Walk4 Run4 Seen4 461%positive [RLoc q].
  { bounds_declare. apply pass_leave. expose_source. apply resting. }
  intros es5 saved5 node5 site5 W5 T5 A5.
  assert (Q5 : fetch J2 q = Some (enc_expression ws z)).
  { unfold J2,M2. do 4 rewrite NativeCxxLogic.fetch_there by lia.
    unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Off. exact Q. }
  pose proof (running_below _ _ _ _ _ _ _ _ A5) as Low5.
  assert (Top5 : j < S k).
  { apply (Low5 j (Cell 0 (operand_box true (enc_expression short sx)))).
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  on_rows i (negated_called i origin first u es5 sigma own saved5 _ _ J2 (S k) q
    ws z W5 T5 A5 Q5 Terms3) "negative" M2 Kept t neg nx FitN Walk5 Run5 Seen5.
  set (Tn := (t,Cell 0 (operand_box true (enc_expression neg nx)))::J2).
  assert (Short : lookup j Tn = Some (Cell 0 (operand_box true (enc_expression short sx)))).
  { unfold Tn. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  bounds_next Walk5 Run5 Seen5 461%positive [RLoc (payload j)].
  { bounds_declare. read_expected Short. apply resting. }
  intros es6 saved6 node6 site6 W6 T6 A6.
  assert (V6 : fetch Tn (payload j) = Some (enc_expression short sx)).
  { unfold fetch. change (root (payload j)) with j. rewrite Short. reflexivity. }
  on_rows i (negated_called i origin first u es6 sigma own saved6 _ _ Tn (S t) (payload j)
    short sx W6 T6 A6 V6 FitS) "upper" M2 Kept m upper ux FitU Walk6 Run6 Seen6.
  set (U := (m,Cell 0 (operand_box true (enc_expression upper ux)))::Tn).
  assert (Neg : lookup t U = Some (Cell 0 (operand_box true (enc_expression neg nx)))).
  { unfold U. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Up : lookup m U = Some (Cell 0 (operand_box true (enc_expression upper ux))))
    by apply NativeCxxHeapLogic.lookup_cons_eq.
  assert (G7 : lookup a U = Some (Cell g2 (around (with_disjunctions H ds2) cs))).
  { unfold U,Tn,J2. do 6 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get2. }
  bounds_next Walk6 Run6 Seen6 450%positive (either_args a (payload t) 0 (payload m) 1).
  { opposite_arguments (actual i) t m Neg Up.
    eapply pass_peek; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ G7)|reflexivity|apply resting]. }
  intros es7 saved7 node7 site7 W7 T7 A7.
  assert (Q7 : fetch U (payload t) = Some (enc_expression neg nx)).
  { unfold fetch. change (root (payload t)) with t. rewrite Neg. reflexivity. }
  assert (V7 : fetch U (payload m) = Some (enc_expression upper ux)).
  { exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  on_either (either_called i origin first u es7 sigma own saved7 _ _ U (S (S m)) a (payload t) (payload m)
    neg nx upper ux 0 1 g2 H cs ds2 W7 T7 A7 G7 Q7 V7 FitN FitU Zero One)
    "below" M2 Kept g3 ds3 o Walk7 Run7 Seen7.
  unfold U,Tn,J2,M2 in Run7,Seen7.
  do 6 rewrite NativeUnrTableTree.update_cons_ne in Run7,Seen7 by lia.
  rewrite NativeCxxHeapLogic.update_update in Run7,Seen7.
  set (M3 := update a (Cell g3 (around (with_disjunctions H ds3) cs)) M) in *.
  set (U3 := (m,Cell 0 (operand_box true (enc_expression upper ux))) ::
    (t,Cell 0 (operand_box true (enc_expression neg nx))) ::
    (j,Cell 0 (operand_box true (enc_expression short sx))) ::
    (r,Cell 0 (operand_box true (enc_expression opp ox))) ::
    (b,Cell 0 (operand_box true (enc_expression ex l))) :: signed_slot M3 n true).
  assert (Get3 : lookup a M3 = Some (Cell g3 (around (with_disjunctions H ds3) cs))).
  { exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get). }
  assert (Excess : lookup b U3 = Some (Cell 0 (operand_box true (enc_expression ex l)))).
  { unfold U3. do 4 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  bounds_next Walk7 Run7 Seen7 461%positive [RLoc (payload b)].
  { bounds_declare. apply pass_leave. expose_source. read_expected Excess. apply resting. }
  intros es8 saved8 node8 site8 W8 T8 A8.
  assert (V8 : fetch U3 (payload b) = Some (enc_expression ex l)).
  { unfold fetch. change (root (payload b)) with b. rewrite Excess. reflexivity. }
  pose proof (running_below _ _ _ _ _ _ _ _ A8) as Low8.
  assert (Top8 : m < S o).
  { apply (Low8 m (Cell 0 (operand_box true (enc_expression upper ux)))).
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  on_rows i (negated_called i origin first u es8 sigma own saved8 _ _ U3 (S o) (payload b)
    ex l W8 T8 A8 V8 Terms4) "lower" M3 Kept v lower lx FitL Walk8 Run8 Seen8.
  set (V := (v,Cell 0 (operand_box true (enc_expression lower lx)))::U3).
  assert (Neg3 : lookup t V = Some (Cell 0 (operand_box true (enc_expression neg nx)))).
  { unfold V,U3. do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Down : lookup v V = Some (Cell 0 (operand_box true (enc_expression lower lx))))
    by apply NativeCxxHeapLogic.lookup_cons_eq.
  assert (G9 : lookup a V = Some (Cell g3 (around (with_disjunctions H ds3) cs))).
  { unfold V,U3. do 7 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get3. }
  bounds_next Walk8 Run8 Seen8 450%positive (either_args a (payload t) 0 (payload v) 1).
  { opposite_arguments (actual i) t v Neg3 Down.
    eapply pass_peek; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ G9)|reflexivity|apply resting]. }
  intros es9 saved9 node9 site9 W9 T9 A9.
  assert (Q9 : fetch V (payload t) = Some (enc_expression neg nx)).
  { unfold fetch. change (root (payload t)) with t. rewrite Neg3. reflexivity. }
  assert (V9 : fetch V (payload v) = Some (enc_expression lower lx)).
  { exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
  on_either (either_called i origin first u es9 sigma own saved9 _ _ V (S (S v)) a (payload t) (payload v)
    neg nx lower lx 0 1 g3 H cs ds3 W9 T9 A9 G9 Q9 V9 FitN FitL Zero One)
    "above" M3 Kept g4 ds4 w Walk9 Run9 Seen9.
  unfold V,U3,M3 in Run9,Seen9.
  do 7 rewrite NativeUnrTableTree.update_cons_ne in Run9,Seen9 by lia.
  rewrite NativeCxxHeapLogic.update_update in Run9,Seen9.
  set (M4 := update a (Cell g4 (around (with_disjunctions H ds4) cs)) M) in *.
  set (V4' := (v,Cell 0 (operand_box true (enc_expression lower lx))) ::
    (m,Cell 0 (operand_box true (enc_expression upper ux))) ::
    (t,Cell 0 (operand_box true (enc_expression neg nx))) ::
    (j,Cell 0 (operand_box true (enc_expression short sx))) ::
    (r,Cell 0 (operand_box true (enc_expression opp ox))) ::
    (b,Cell 0 (operand_box true (enc_expression ex l))) :: signed_slot M4 n true).
  assert (G10 : lookup a V4' = Some (Cell g4 (around (with_disjunctions H ds4) cs))).
  { unfold V4'. do 7 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get). }
  bounds_next Walk9 Run9 Seen9 451%positive (sign_args a p (at_cell d)).
  { bounds_declare. apply pass_leave. expose_source.
    eapply pass_peek; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ G10)|reflexivity|apply resting]. }
  intros es10 saved10 node10 site10 W10 T10 A10.
  assert (P10 : fetch V4' p = Some (enc_expression rs x)).
  { unfold V4',M4. do 7 rewrite NativeCxxLogic.fetch_there by lia.
    unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact P. }
  assert (D10 : fetch V4' (at_cell d) = Some (enc_expression vs y)).
  { unfold V4',M4. do 7 rewrite NativeCxxLogic.fetch_there by (cbn [root at_cell];lia).
    unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Ne. exact Read. }
  refine (last_sign i origin first u es10 sigma own saved10 _ _ V4' (S w) a p (at_cell d)
    rs x vs y g4 H cs ds4 ret K M W10 T10 A10 G10 Ne P10 D10 Terms1 Terms2 _).
  intros tag' ns xs clock [ans|err] Ok cl.
  all: unfold V4',M4; do 7 rewrite NativeUnrTableTree.update_cons_ne by lia;
       rewrite NativeCxxHeapLogic.update_update.
  - destruct Ok as (ok & value & ->). destruct ok;cbn [ends];bounds_return.
  - bounds_unwind.
Qed.
