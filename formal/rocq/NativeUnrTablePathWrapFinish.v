(* Carry the same caller and actual allocator replies through all exits
   from the two wrap variants. A successful append consumes the physical
   operand header at its original client clock. *)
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
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathPrepared NativeUnrTablePathGuard NativeUnrTablePathContinuation.
From CppL Require Import NativeUnrTablePathConvertScope NativeUnrTablePathOutcome.
From CppL Require Import NativeUnrTablePathConvertReturn.
From CppL Require Typing.
From CppL Require Import NativeUnrTablePathConvertText.
From CppL Require Import NativeUnrTablePathConvertValue NativeUnrTablePathSingleton.
From CppL Require Import NativeUnrTablePathConverted NativeUnrTablePathRangeInsert NativeUnrTablePathRanges
  NativeUnrTableStaticTypes.
From CppL Require Semantics.
From CppL Require Import NativeUnrTablePathConvertTarget NativeUnrTablePathConvertLift.
From CppL Require Import NativeUnrTablePathConvertMachine NativeUnrTablePathWrapTerm
  NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableSubtractCopy
  NativeUnrTableSubtractText NativeUnrTableSubtractRelease.
From CppL Require Import NativeUnrTablePathWrapText NativeUnrTablePathConvertEqual.
From CppL Require NativeKernelLinearTranslation NativeKernelLogic.
From CppL Require Import NativeUnrTablePathWrapCopy.
From CppL Require NativeUnrTableFactory.
From CppL Require Import NativeUnrTablePathWrapPush.
From CppL Require Import NativeUnrTablePathWrapStore.
From CppL Require Import NativeUnrTablePathWrapIndex.
From CppL Require Import NativeUnrTablePathWrapExit NativeUnrTablePathWrapEntry NativeUnrTablePathWrapDonor
  NativeUnrTablePathWrapSources NativeUnrTablePathEqualityCall.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).


Local Abbreviation anchored n K := (In (S n) (NativeUnrBufferStack.automatics K)).
Local Abbreviation settled := (Normal (RVal VUnit)).

Definition gate_returns i entry first plan sigma own k K a r c prior result done :=
  exists head h call F M,
    gate_end i entry first own done plan head sigma h call F M c prior /\
    operand_exit i entry plan head sigma own h call F M c prior k K a r [] c result.

Lemma gate_exit : forall i entry first plan head sigma own h k K a n ix r f fw fs d v F M cont c
    call prior result done,
  wrap_frame k K a n ix r f fw fs d v F M cont ->
  NativeKernelLinear.level_at M a r -> (Z.of_nat (S r) < 4294967296)%Z ->
  gate_end i entry first own done plan head sigma h call F M c prior ->
  ends call F (State M c) prior = exit_through cont F M c result ->
  gate_returns i entry first plan sigma own k K a r c prior result done.
Proof.
  intros * Stack Level Small Gate End.
  exists head,h,call,F,M. split; [exact Gate|]. destruct Gate as (_ & Run & At & _).
  exact (finish_wrap i entry plan head sigma own h k K a n ix r f fw fs d v F M cont c call prior result
    Stack Level Small Run At End).
Qed.

Definition finished_rows i entry first plan sigma own k K a d b cq rs z index w expr ds limits G r U var
    (done : closing) get tree j put :=
  let coeff := negative_modulus w in let c := wrap_clock b in
  exists M answer full t g,
    appended_row i M b rs z index coeff get cq tree j put full t g answer /\
    (forall result, released (actual i) full cq t result) /\
    match answer with
    | Thrown e => gate_returns i entry first plan sigma own k K a r c (Thrown e) (Thrown e) done
    | Normal _ => exists head h call F,
        let N := working b M g (reduced_rows rs index coeff answer) z in
        gate_end i entry first own done plan head sigma h (fun _ => reduced_equality a d b call) F N c settled /\
        compared_return i entry plan head sigma own h F N c a d var (at_cell b) (reduced_rows rs index coeff answer)
          z call k K r (expression_view N b c full t g z) (Auto (at_cell b)) t /\
        wrap_equal i entry plan head sigma own h k K N c a b d call F ds limits G r
          (equal_post U var (Linear.eplus expr index coeff)) done
    end.

Lemma close_rows : forall i entry first plan sigma own F M a d b cont cq rs z index w expr ds limits G r U ix
    done get tree j put k K n f fw fs v,
  wrap_frame k K a n ix r f fw fs d v F M cont ->
  NativeKernelLinear.level_at M a r -> (Z.of_nat (S r) < 4294967296)%Z -> a < b ->
  after_row i entry first plan sigma own F M a d b cont cq rs z index w expr ds limits G r U ix done get tree j put ->
  finished_rows i entry first plan sigma own k K a d b cq rs z index w expr ds limits G r U ix done get tree j put.
Proof.
  intros * Stack Level Small Old (history & final & answer & full & t & g & keys &
    Appended & Table & Held & Same & Release & End).
  exists M,answer,full,t,g. split; [exact Appended|]. split; [exact Release|].
  set (each := reduced_rows rs index (negative_modulus w) answer).
  pose proof (frame_extra k K a n ix r f fw fs d v F M cont b (Cell g (enc_expression each z)) Old Stack) as Local.
  destruct answer as [out|e].
  - destruct End as (call & Return & Gate & Builder & Read & Apart & Constant & Reply).
    exists history,final,call,(Automatic b :: F). split; [exact Gate|].
    split.
    { destruct Gate as (_ & Through & At & _).
      set (N := working b M g each z) in *.
      set (B := expression_view N b (wrap_clock b) full t g z).
      refine (run_comparison i entry plan history sigma own final (Automatic b::F) N (wrap_clock b)
        a d ix (at_cell b) each z call k K r B (Auto (at_cell b)) t ds limits G U Builder Read Apart
        (NativeCxxLogic.fetch_here _ _ _ [] _) (Nat.neq_sym _ _ (Nat.lt_neq _ _ Old)) Constant
        (view_at _ _ _ _ _ _ _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _))
        Held (proj2 (proj2 (proj2 (proj2 Table)))) Through At _).
      intros picks trace held Q tick result tag Put New Shape All Linked. subst Q.
      refine (finish_wrap i entry picks trace sigma own held k K a n ix r f fw fs d v _ _ _ tick call result result
        (replace_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ tag Local) New Small All Linked _).
      destruct result as [rv|err]; [|reflexivity]. destruct Shape as (ok & value & ->).
      cbn [exit_through ends]. now rewrite Return. }
    exact (return_equal _ _ _ _ _ _ _ k K _ _ a b d _ _ _ _ _ _ _ _ n ix f fw fs v cont
      Local Small Return Reply).
  - assert (New : NativeKernelLinear.level_at (working b M g each z) a r).
    { unfold NativeKernelLinear.level_at,working.
      rewrite NativeCxxLogic.fetch_there by (cbn [root];lia). exact Level. }
    exact (gate_exit i entry first plan history sigma own final k K a n ix r f fw fs d v (Automatic b::F)
      _ _ _ Return (Thrown e) (Thrown e) done Local New Small End eq_refl).
Qed.

Definition finished_copy i entry first plan sigma own k K a d rs z index w expr ds limits G r U ix
    done j put c store vs tree :=
  let b := copied_clock c rs z in
  exists ready,
    copied_to (actual i) store vs tree rs z ready /\
    match copy_refusal (actual i) c rs z with
    | Some e => gate_returns i entry first plan sigma own k K a r b (Thrown e) (Thrown e) done
    | None => exists get cq copied,
        ready = ready_header get cq /\ next (client get) = b /\
        NativeKernelOrderedTableCopy.copy_of tree copied /\
        finished_rows i entry first plan sigma own k K a d b cq rs z index w expr
          ds limits G r U ix done get copied j put
    end.

Lemma close_copy : forall i entry first plan sigma own F M a d cont rs z index w expr ds limits G r U ix
    done j put c store vs tree k K n f fw fs v,
  wrap_frame k K a n ix r f fw fs d v F M cont ->
  NativeKernelLinear.level_at M a r -> (Z.of_nat (S r) < 4294967296)%Z -> a < c ->
  reduction_result i entry first plan sigma own F M a d cont rs z index w expr
    ds limits G r U ix done j put c store vs tree ->
  finished_copy i entry first plan sigma own k K a d rs z index w expr ds limits G r U ix done j put c store vs tree.
Proof.
  intros * Stack Level Small Old (ready & Copy & End).
  exists ready. split; [exact Copy|].
  destruct (copy_refusal (actual i) c rs z) as [e|].
  - destruct End as (history & final & Gate).
    exact (gate_exit i entry first plan history sigma own final k K a n ix r f fw fs d v F M cont
      _ Return (Thrown e) (Thrown e) done Stack Level Small Gate eq_refl).
  - destruct End as (get & cq & copied & Active & Clock & Same & Table & Name & Rows).
    exists get,cq,copied. split; [exact Active|]. split; [exact Clock|]. split; [exact Same|].
    eapply close_rows; [exact Stack|exact Level|exact Small| |exact Rows].
    unfold copied_clock. destruct (owns_storage _);lia.
Qed.

Definition finished_push i entry first plan sigma own k K a d j put c w s x expr ds limits G r St ix rs z done :=
  let index := List.length (Linear.svars St) in
  let tick := quotient_cell c in
  match serve (actual i) (S c) 0 (wrap_copy x) with
  | Some e => gate_returns i entry first plan sigma own k K a r (S (S c)) (Thrown e) (Thrown e) done
  | None =>
    exists xs, List.length xs = index /\
    match serve (actual i) tick 0 (variable_cost xs) with
    | Some e => gate_returns i entry first plan sigma own k K a r (S tick) (Thrown e) (Thrown e) done
    | None =>
      exists head h call F N,
        gate_end i entry first own done plan head sigma h call F N (S tick) settled /\
        copy_sources N d (S tick) rs z
          (finished_copy i entry first plan sigma own k K a d rs z index w expr ds limits G r
            (with_wrap St w s x expr) ix done j put (S tick)) (actual i)
    end
  end.

Lemma close_push : forall i entry first plan sigma own F M a n p f d put lo hi j cont c
    w s x expr ds limits G r St ix rs z done k K fw fs v,
  wrap_frame k K a n ix r f fw fs d v F M cont ->
  NativeKernelLinear.level_at M a r -> (Z.of_nat (S r) < 4294967296)%Z -> a < c ->
  wrap_trace i entry first plan sigma own F M a n p f d put lo hi j cont c w s x expr
    ds limits G r St ix rs z done ->
  finished_push i entry first plan sigma own k K a d j put c w s x expr ds limits G r St ix rs z done.
Proof.
  intros * Stack Level Small Old Push.
  unfold wrap_trace in Push. unfold finished_push. cbv zeta in Push |- *.
  destruct (serve (actual i) (S c) 0 (wrap_copy x)) as [e|].
  - destruct Push as (history & final & Gate).
    exact (gate_exit i entry first plan history sigma own final k K a n ix r f fw fs d v F M cont
      _ Return (Thrown e) (Thrown e) done Stack Level Small Gate eq_refl).
  - destruct Push as (head & h & xs & cell & Size & Read & Gate & End).
    exists xs. split; [exact Size|]. unfold append_store,granted in Gate,End.
    destruct (serve (actual i) (quotient_cell c) 0 (variable_cost xs)) as [e|].
    + exact (gate_exit i entry first plan head sigma own h k K a n ix r f fw fs d v F M cont
        _ _ (Thrown e) (Thrown e) done Stack Level Small Gate eq_refl).
    + destruct End as (_ & Builder & Lookup & Continue).
      exists head,h,(fun _ => reduced_source a n p f d put lo hi j cont),F,(update a cell M).
      split; [exact Gate|]. apply returned_copy. apply use_operand; [exact Lookup|]. intros store vs tree Pool Time Held Below.
      pose proof (replace_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ cell Stack) as Pushed.
      pose proof (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder))) as New.
      eapply close_copy; [exact Pushed|exact New|exact Small| |exact (Continue store vs tree Pool Time Held Below)].
      unfold quotient_cell,arg_cell. lia.
Qed.

Definition index_error i j :=
  match diagnostic_result (actual i) j full_message with
  | Normal _ => Normal (rejected (NativeKernelSubtractDiagnostic.malformed full_message))
  | Thrown e => Thrown e
  end.

Definition finished_index i entry first plan sigma own k K a d put c w s x expr ds limits G r St ix rs z done :=
  let j := S c in
  if too_large (List.length (Linear.svars St)) then
    gate_returns i entry first plan sigma own k K a r (diagnostic_clock (actual i) j full_message)
      (diagnostic_result (actual i) j full_message) (index_error i j) done
  else
    finished_push i entry first plan sigma own k K a d j put (S j) w s x expr ds limits G r St ix rs z done.

Theorem close_index : forall i entry first plan sigma own F M a n p f d put lo hi cont c
    w s x expr ds limits G r St ix rs z done k K fw fs v,
  wrap_frame k K a n ix r f fw fs d v F M cont ->
  NativeKernelLinear.level_at M a r -> (Z.of_nat (S r) < 4294967296)%Z -> a < c ->
  indexed_wrap i entry first plan sigma own F M a n p f d put lo hi cont c w s x expr
    ds limits G r St ix rs z done ->
  finished_index i entry first plan sigma own k K a d put c w s x expr ds limits G r St ix rs z done.
Proof.
  intros * Stack Level Small Old Run.
  unfold indexed_wrap in Run. unfold finished_index.
  destruct (too_large (List.length (Linear.svars St))).
  - destruct Run as (history & final & fail & Out & Gate).
    refine (gate_exit i entry first plan history sigma own final k K a n ix r f fw fs d v F M cont
      _ fail _ _ done Stack Level Small Gate _).
    unfold index_error,diagnostic_result.
    destruct (serve (actual i) (S c) 0 _); [reflexivity|]. cbn [exit_through ends]. now rewrite Out.
  - eapply close_push; [| |exact Small| |exact Run].
    + apply frame_extra; [lia|exact Stack].
    + unfold wrapped_store,NativeKernelLinear.level_at.
      rewrite NativeCxxLogic.fetch_there by (cbn [root];lia). exact Level.
    + lia.
Qed.

Definition completed_wrap i entry plan head sigma own h k K a N n ix r f fs d v p body rest c w s x expr
    ds limits G U done :=
  let cmd := wrap_code a n p f d body rest in
  let F := operand_stack f d (conversion_stack n k K) in
  let M := completed_heap (read_heap a N n ix r f 0 fs) ix d v in
  let first := (at_host i sigma own h cmd F, head) in
  exists rs z,
    v = enc_expression rs z /\ expr_same rs z expr /\
    indexed_wrap i entry first plan sigma own F M a n p f d false 0 0
      (rejoin a n p f d rest) c w s x expr ds limits G r U ix rs z done /\
    finished_index i entry first plan sigma own k K a d false c w s x expr ds limits G r U ix rs z done.

Theorem finish_no_limits : forall i entry plan head sigma own h k K a N n ix r f fs d v p body rest c w s x expr
    ds limits G U done,
  let cmd := wrap_code a n p f d body rest in
  let F := operand_stack f d (conversion_stack n k K) in
  let M := completed_heap (read_heap a N n ix r f 0 fs) ix d v in
  let site := (sigma,Running cmd F (State M c)) in
  a < n -> n < f -> f < d -> (Z.of_nat (S r) < 4294967296)%Z ->
  NativeKernelLinear.builder_at M a ds limits G r U -> client_at i (at_host i sigma own h cmd F) site ->
  no_limits i entry plan head sigma own h k K a N n ix r f fs d v p body rest c w s x expr ds limits G U done ->
  completed_wrap i entry plan head sigma own h k K a N n ix r f fs d v p body rest c w s x expr ds limits G U done.
Proof.
  intros * Low Fresh Old Small Model At (rs & z & Value & Same & Index).
  exists rs,z. split; [exact Value|]. split; [exact Same|]. split; [exact Index|].
  pose proof (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model))) as Level.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Level (running_below _ _ _ _ _ _ _ _ At)) as Below.
  eapply close_index; [|exact Level|exact Small|exact Below|exact Index].
  exact (frame_base k K a n ix r f 0 fs d v N (rejoin a n p f d rest) Low Fresh Old
    (rejoin_return a n p f d rest)).
Qed.
