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
  NativeUnrCheckReturns NativeUnrCheckSystem NativeUnrCheckDelivery NativeUnrCheckCache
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

(* A coefficient checker returns to its actual continuation before any
   expression-copy demand. The translation reaches its declaration or
   the observed guard prefix already includes a constructor call. *)
Definition pending_load i init es z :=
  exists prefix e post previous flag s path picks held mem j args k J,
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
  intros * Ready Ow Fit Earlier Request Missing.
  assert (Stop : forall len prefix e post previous flag s path picks held mem j args k J,
    let call := Invoke j args k in let first := at_host i picks held mem call J in
    let x := (previous,(A.outside flag s first,0)) in
    let now := (picks,Running call J (src held mem)) in let M := memory (src held mem) in
    List.length post = len ->
    es = prefix ++ e :: post -> runs (Route.initial i init) prefix x -> runs x (e :: post) z ->
    reached i init path now -> B.observes i first now -> kept i (snd now) ->
    boundary j -> bound_call M j args ->
    ((j = system /\ flag = false /\ before_table (B.initial i init) prefix first) \/
      returned_translation i init es z (S (List.length post))) ->
    (at_table p = true -> system_inputs M (Invoke j args) \/ checker_inputs M (Invoke j args) -> False) ->
    False).
  { intro len. induction len as [len IH] using lt_wf_ind.
    intros * Size Cut Start Rest Past Seen Safe Hit Bound Gate Resume.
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
           pre act tail r arm st theta t own' s' id rs cont F eq_refl Step Run Rem Past' Seen' Safe' Hit' _
           (or_intror (translation_before _ _ _ _ _ _ (Nat.le_trans _ _ _ Short (Nat.le_succ_diag_r _)) Previous)) _).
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
        pre act tail r arm st theta t own' s' id rs cont F eq_refl Step Run Rem Past' Seen' Safe' Hit' _
        (or_intror (translation_before _ _ _ _ _ _ Short Previous)) _).
      - exact (entered_call i init theta t own' s' id rs cont F Ow I Past' Seen' Safe' Hit').
      - unfold p. rewrite Is. discriminate. }
    apply (Missing q f Is).
    exists prefix,e,post,previous,flag,s,path,picks,held,mem,j,args,k,J.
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
          Arrived Walk AtEnd.
        injection Args as <- <- <- <- <-.
        set (caller := NativeUnrTableBuildSystemCall.system_call pc
          (VSpan sp (List.length before) (List.length Fs)) goal pl (VSpan a n (List.length G)) k).
        assert (Client : B.client_at i (at_host i picks held mem caller J)
          (picks,Running caller J (src held mem))).
        { destruct Seen as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
        destruct (NativeUnrTableBuildSystemExit.client_response_course i init path picks held mem k J M
          (NativeCxxValue.next (src held mem)) system _ events rho0 saved leave frames L tick answer
          Ready Ow Fit Past Client Walk AtEnd) as (plan & pre & Path).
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
  intros * Cut Start Rest Past Seen Safe Hit Bound Gate Resume.
  refine (Stop _ prefix e post previous flag s path picks held mem j args k J
    eq_refl Cut Start Rest Past Seen Safe Hit Bound _ Resume).
  destruct Gate as [First|[_ Prior]];[now left|now right].
Qed.

Definition settled_load i init es z :=
  pending_load i init es z /\ NativeUnrCheckDelivery.settled i init es z /\
  NativeUnrCheckDelivery.queries_completed i init es z /\ NativeUnrCheckDelivery.charge_exits i init es z /\
  NativeUnrCheckCache.read_cache i init es z.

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
  destruct Pending as (prefix & e & post & prev & flag & s & path & picks & held & mem & j & args & k & J &
    Cut & Before & After & _ & _ & _ & _ & _ & _ & _ & Class & _).
  subst cmd.
  assert (Run : runs (Route.initial i init) es z).
  { rewrite Cut. exact (NativeUnrTableBufferFrame.routed_join _ _ _ _ _ Before After). }
  split.
  - exact (NativeUnrCheckDelivery.settled_request i init es R b site u tau q f K own h
      Ready Ow Fit Earlier Prior Run Request).
  - split.
    + exact (NativeUnrCheckDelivery.completed_before_request i init es R b site u tau q f K own h
        Ready Ow Fit Earlier Prior Request).
    + split.
      * exact (NativeUnrCheckDelivery.request_exits i init es R b site u tau own h q f K
          I Ready Ow Fit Earlier Run Request).
      * exact (NativeUnrCheckCache.classify_cache i init es R b site u tau q f K own h
          Ready I Ow Fit Earlier Prior Request prefix _ (e::post) picks held mem j args k J
          Cut Before After Class).
Qed.
