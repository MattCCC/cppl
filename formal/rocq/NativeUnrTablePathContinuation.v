(* Connect the write at variables_.emplace to the singleton, bound and
   the nested call without a second choice of entry, host or policy. *)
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

Definition written_at i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St (close : closing)
    sigma own entry K M c b frame t ty factors kind cur test ok bad result yes no rest cont ret
    trail policy es tau saved N f r final vt' physical events (on_layout : surroundings -> Prop -> Prop) :=
  let u := Normalize.rfactors w s parts in
  let index := at_cell idx in let key := at_cell addr in
  let tail := SSeq (division_selection (conversion_branch test ok bad) result yes no) rest in
  let after := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b) in
  let call := vars_call a index key after in
  let before := (sigma,Running call K (State M c)) in
  let response := (tau, ends (fun _ : rv => after) K (State N f) r) in
  let trace := (history ++ trail) ++ es in
  host_walk initial trail (at_host i sigma own entry call K) /\
  source i (table_reply i policy) start trail before /\
  client_at i (at_host i sigma own entry call K) before /\
  through_call i origin (table_reply i policy) (history ++ trail) before /\
  through_call i origin (table_reply i policy) trace response /\
  (forall area, delivered_variable i sigma own entry (fun _ => after) K M c
    a area D m action part slot gen vt addr idx ix w s u
    policy es tau saved N f r final vt' physical events) /\
  followed initial (trail ++ es) (response_point (actual i) tau own (at_clock saved f)
    (fun _ => after) K r 0) /\
  retained a tree 0 b (enc_of_term u) N /\
  close policy trace response /\
  match r with
  | Thrown e => storage_failure e = true -> caused (actual i) es e
  | Normal _ =>
      ix = List.length (Linear.svars St) /\
      NativeKernelLinear.builder_at N a ds limits G fuel (indexed_state St w s u) /\
      exists h, on_layout h (
      variable_suffix i origin trace policy initial (trail ++ es) tau own (at_clock saved f) N f ix a b h K
        index key frame t ty factors kind cur test ok bad result yes no rest cont ret w s parts fuel
        cq A B method j gq tree dt 0 (memory (blocks final)) (next (blocks final)) slot gen vt'
          ds limits G St close)
  end.

Definition written_product i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St (close : closing) :=
  exists sigma own entry K M c b frame t ty factors kind cur test ok bad result yes no rest cont ret
    trail policy es tau saved N f r final vt' physical events,
    written_at i origin history start initial a D m action part slot gen vt addr idx w s parts ix
      fuel cq A B method j gq tree dt ds limits G St close
      sigma own entry K M c b frame t ty factors kind cur test ok bad result yes no rest cont ret
      trail policy es tau saved N f r final vt' physical events (fun _ proof => proof).

(* Keep the original continuation and the term cell alive across emplace.
   The caller uses the actual write to recover its other Builder fields. *)
Definition written_with i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St close own K P b frame t ty factors kind cur
    test ok bad result yes no rest cont ret :=
  let u := Normalize.rfactors w s parts in
  let M := (b,Cell 0 (enc_of_term u)) :: P in
  exists sigma entry trail policy es tau saved N f r final vt' physical events,
    recorded a addr vt (enc_typed w s u) ix M N /\
    written_at i origin history start initial a D m action part slot gen vt addr idx w s parts ix
      fuel cq A B method j gq tree dt ds limits G St close
      sigma own entry (Automatic b :: K) M (S b) b frame t ty factors kind cur test ok bad result yes no rest cont ret
      trail policy es tau saved N f r final vt' physical events
      (fun h suffix =>
        ((exists g cs, lookup a N = Some (Cell g (around h cs))) /\
         fetch N (at_cell idx) = Some (V_index ix) /\ fetch N ty = Some (type_value w s) /\
         root factors <> a /\ fetch N factors = Some (factor_vector parts)) /\ suffix).

Lemma written_context : forall i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St close own K P b frame t ty factors kind cur
    test ok bad result yes no rest cont ret,
  written_with i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St close own K P b frame t ty factors kind cur
    test ok bad result yes no rest cont ret ->
  written_product i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St close.
Proof.
  intros * (sigma & entry & trail & policy & es & tau & saved & N & f & r & final & vt' & physical & events & _ & Run).
  exists sigma,own,entry,(Automatic b :: K),((b,Cell 0 (enc_of_term (Normalize.rfactors w s parts))) :: P),
    (S b),b,frame,t,ty,factors,kind,cur,test,ok,bad,result,yes,no,rest,cont,ret,
    trail,policy,es,tau,saved,N,f,r,final,vt',physical,events.
  destruct Run as (A0 & B0 & C0 & D0 & E0 & F0 & G0 & H0 & I0 & Finish).
  do 9 (split; [assumption|]). destruct r; [|exact Finish].
  destruct Finish as (Length & Builder & h & _ & Suffix).
  exact (conj Length (conj Builder (ex_intro _ h Suffix))).
Qed.

Lemma write_factors_exact : forall i origin plan history start initial sigma own held M b K
    a idx addr frame t ty factors kind cur test ok bad result yes no rest cont ret
    w s parts ix fuel D m action part slot gen vt budget cq A B method j gq tree dt old version g h cs ds limits G St stamp close,
  let u := Normalize.rfactors w s parts in
  let v := enc_of_term u in
  let index := at_cell idx in let key := at_cell addr in
  let tail := SSeq (division_selection (conversion_branch test ok bad) result yes no) rest in
  let live := term_live a index key frame t ty factors (variable_tail kind cur tail cont) ret in
  let area := Site (divisions_field a) cq A B method j in
  source i (table_reply i plan) origin history start ->
  joint_prefix i start initial (sigma,Running (Begin v live) K (State M b)) (at_host i sigma own held (Begin v live) K) ->
  linked area old gq tree dt version -> registered a tree M 1 ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  lookup a M = Some (Cell g (around h cs)) ->
  fetch M key = Some (enc_typed w s u) -> fetch M index = Some (V_index ix) -> fits_index ix ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
  fetch M factors = Some (factor_vector parts) -> root factors <> a -> root factors <> addr ->
  NativeUnrBufferHost.whole own factors = false ->
  fetch M (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) ->
  (Z.of_nat fuel < 4294967296)%Z -> Syntax.int_ty_ok w s = true ->
  variable_link a M D m slot gen vt -> variable_budget vt budget ->
  NativeKernelLinearValues.key_fits (w,s,u) ->
  NativeKernelLinear.builder_at M a ds limits G fuel (pushed_state St w s u) ->
  Linear.find_var (Linear.svarmap St) w s u = None ->
  ix = List.length (Linear.svars St) -> a < addr ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  written_with i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St close own K M b frame t ty factors kind cur
    test ok bad result yes no rest cont ret.
Proof.
  intros * Source Prefix Link Count Div Old Read Index Fit Ty Apart TKey Factors Other FKey Proper
    Fuel Small OK Input Budget Good Model Missing Length Older Resume Slot.
  pose proof Prefix as (pre & Steps & Local & Client).
  set (c := S b). set (L := (b,Cell 0 v) :: M). set (F := Automatic b :: K).
  set (picks := fun n => sigma (S n)).
  set (after := after_variables a index key frame t ty factors kind cur tail cont ret (at_cell b)).
  set (entry := NativeUnrBufferClient.declared v held). set (call := vars_call a index key after).
  set (trail := pre ++ [BeginCell v;Action Control]).
  pose proof (running_below _ _ _ _ _ _ _ _ Client) as Bound.
  pose proof (Bound _ _ Old) as Low.
  assert (Builder : exists fields, fetch M (at_cell a) = Some (VObj C_Builder fields)).
  { eexists. exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Old). }
  destruct Builder as (fields & Builder).
  destruct (declares_cell _ _ _ _ _ _ _ _ _ Client) as (Step & BeginStep & Seen).
  destruct (NativeUnrTableRegistrationHost.variable_client i sigma own entry a index key frame t ty factors kind cur tail cont ret
    (at_cell b) F (State L c) Seen) as (Arranged & Shift & Placed).
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Below.
  assert (Safe : forall q val, fetch M q = Some val -> fetch L q = Some val).
  { intros q val Get. unfold L. rewrite NativeCxxLogic.fetch_there; [exact Get|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get Bound)). }
  pose proof (Safe _ _ Builder) as Have.
  pose proof (Safe _ _ Read) as Key.
  pose proof (Safe _ _ Index) as Ix.

  assert (Keep : retained a tree 0 b v L).
  { split; [exact (registered_fresh _ _ _ _ _ _ Low Count)|]. split.
    - exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    - exact (Safe _ _ Div). }
  assert (Vars : variable_link a L D m slot gen vt).
  { destruct Input as (Table & Narrow & Vars). exact (conj Table (conj Narrow (Safe _ _ Vars))). }
  assert (ToCall : forall base, source i (table_reply i base) start trail (picks,Running call F (State L c))).
  { intro base. eapply course_app; [exact (Local base)|].
    econstructor; [exact (BeginStep _)|]. econstructor; [exact (Shift _)|constructor]. }
  destruct (retained_link i area old gq tree dt version picks own entry call F L c a 0 b v
    eq_refl Link Keep Placed) as (now & Here).
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ Source (ToCall plan)) as Way.
  destruct (emplace_again i origin plan (history ++ trail) picks own entry after F L c a 0
    D m slot gen vt cq gq tree dt now A B method j addr idx ix w s u [] action part TReturn [] budget fields
    (conj (keep_course _ _ _ _ _ Way ltac:(intros [Bad|Bad]; discriminate))
      (conj Placed (conj Here (conj (proj1 Keep) Vars)))) Have Key Ix Fit Budget Good)
    as (vg & marks & earlier & notes & res & d & policy & qs & last & extra & N & f & r & es & tau &
      saved & new & final & vt' & physical & issue & Map & Split & Result & Script & Out & Le &
      Cost & Paid & Change & Written & Marked & Equal & InvokeCall & Reached &
      (events & clock & Run & SafeSteps & Price) & (Full & Back & Linked & Registered & Next) & Nonempty & More).
  pose proof (result_writes _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as Put.
  destruct (recording_keeps _ _ _ _ _ _ b _ _ _ _ _ _ f _ 0 _ Put Below Le Have Key Ix Keep)
    as (_ & _ & _ & Stored).
  exists picks,entry,trail,policy,es,tau,saved,N,f,r,final,vt',physical,events.
  split; [exact Put|].
  assert (ToSite : host_walk initial trail (at_host i picks own entry call F)).
  { unfold trail. eapply walks_together; [exact Steps|].
    econstructor; [exact Step|]. econstructor; [exact Arranged|constructor]. }
  split; [exact ToSite|]. split; [exact (ToCall _)|]. split; [exact Placed|].
  split; [exact Reached|]. split; [exact Full|].
  pose proof (fun variable_site => selected_write i picks own entry (fun _ => after) F L c
      a variable_site D m action part slot gen vt addr idx ix w s u fields
      vg res d extra policy es tau saved N f r final vt' physical issue events clock
      Placed Vars Have Key Map Change Written Equal InvokeCall Back Next Run SafeSteps Price Nonempty More) as Delivered.
  split; [exact Delivered|].
  assert (Presence : followed initial (trail ++ es)
    (response_point (actual i) tau own (at_clock saved f) (fun _ => after) F r 0)).
  { destruct (Delivered (autos entry)) as (_ & _ & Segment & Exit & _ & EqualCost & _).
    eapply follow_part; [exists trail; exact (conj (physical_client _ _ _ ToSite) eq_refl)| |exact EqualCost].
    change (exit_event physical :: List.repeat Tick (f - next (client final)))
      with ([exit_event physical] ++ List.repeat Tick (f - next (client final))).
    rewrite app_assoc. exact (physical_join _ _ _ _ _ (physical_member _ _ _ _ _ Segment)
      (physical_client _ _ _ Exit)). }
  split; [exact Presence|]. split; [exact Stored|]. split.
  { apply (Resume _ _ _ Full). destruct r; exact (or_intror Slot). }
  destruct r as [value|err].
  2: { intros Storage. destruct (Paid err eq_refl Storage) as (clock' & j' & ns' & In & Sv).
       exists clock',j',ns'. exact (conj (asked_for _ _ _ _ In) Sv). }
  assert (Body : source i (table_reply i policy) (sigma,Running (live (at_cell b)) F (State L c))
           (Action Control :: es) (tau,Running after F (State N f))).
  { econstructor; [exact (Shift _)|exact (proj1 InvokeCall)]. }
  destruct (recorded_arguments i (table_reply i policy) sigma own held v live K M b a addr idx g h cs
    _ ix vt vg res d extra N f (Normal value) _ tau (fun _ => after)
    Client Old Read Index Change Body) as (_ & (g' & h' & Now) & Still & Current & Preserve).
  assert (ModelL : NativeKernelLinear.builder_at L a ds limits G fuel (pushed_state St w s u)).
  { eapply NativeKernelLinearConstraints.builder_at_extends; [exact Model|].
    unfold L. eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Bound|apply le_n]. }
  pose proof (walk_marks _ _ _ _ _ _ _ _ _ _ _ Marked) as Typed.
  rewrite Split in Typed. apply Forall_app in Typed as [PrefixMarks _].
  pose proof (builder_after_emplace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ModelL (proj2 (proj2 Vars)) Missing Length Older Fit Good Result PrefixMarks Change) as Indexed.
  split; [exact Length|]. split; [exact Indexed|].
  exists h'. split.
  { split; [exists g',cs; exact Now|]. exact (conj Still (conj (Preserve _ _ Apart TKey Ty)
      (conj Other (Preserve _ _ Other FKey Factors)))). }
  rewrite Fuel in Current.
  assert (Neq : root index <> a).
  { change (idx <> a). intros ->. unfold index in Index. rewrite Builder in Index. discriminate Index. }
  exact (continue_variable_read i origin ((history ++ trail) ++ es) policy initial (trail ++ es) tau own (at_clock saved f) N f ix
    a b h' g' cs F index key frame t ty factors kind cur test ok bad result yes no rest cont ret w s parts fuel
    cq A B method j gq tree dt 0 (memory (blocks final)) (next (blocks final)) slot gen vt'
    (at_clock saved f) new ds limits G St stamp close Presence (proj1 Full) Back Stored Linked Now (Preserve _ _ Apart TKey Ty)
    Apart Still Neq Fit (Preserve _ _ Other FKey Factors) Other Proper Next Current Small OK (proj2 Good) Indexed Length Resume (or_intror Slot)).
Qed.

Lemma write_factors : forall i origin plan history start initial sigma own held M b K
    a idx addr frame t ty factors kind cur test ok bad result yes no rest cont ret
    w s parts ix fuel D m action part slot gen vt budget cq A B method j gq tree dt old version g h cs ds limits G St stamp close,
  let u := Normalize.rfactors w s parts in
  let v := enc_of_term u in
  let index := at_cell idx in let key := at_cell addr in
  let tail := SSeq (division_selection (conversion_branch test ok bad) result yes no) rest in
  let live := term_live a index key frame t ty factors (variable_tail kind cur tail cont) ret in
  let area := Site (divisions_field a) cq A B method j in
  source i (table_reply i plan) origin history start ->
  joint_prefix i start initial (sigma,Running (Begin v live) K (State M b)) (at_host i sigma own held (Begin v live) K) ->
  linked area old gq tree dt version -> registered a tree M 1 ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  lookup a M = Some (Cell g (around h cs)) ->
  fetch M key = Some (enc_typed w s u) -> fetch M index = Some (V_index ix) -> fits_index ix ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
  fetch M factors = Some (factor_vector parts) -> root factors <> a -> root factors <> addr ->
  NativeUnrBufferHost.whole own factors = false ->
  fetch M (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) ->
  (Z.of_nat fuel < 4294967296)%Z -> Syntax.int_ty_ok w s = true ->
  variable_link a M D m slot gen vt -> variable_budget vt budget ->
  NativeKernelLinearValues.key_fits (w,s,u) ->
  NativeKernelLinear.builder_at M a ds limits G fuel (pushed_state St w s u) ->
  Linear.find_var (Linear.svarmap St) w s u = None ->
  ix = List.length (Linear.svars St) -> a < addr ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  written_product i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St close.
Proof.
  intros * Source Prefix Link Count Div Old Read Index Fit Ty Apart TKey Factors Other FKey Proper
    Fuel Small OK Input Budget Good Model Missing Length Older Resume Slot.
  pose proof (write_factors_exact i origin plan history start initial sigma own held M b K
    a idx addr frame t ty factors kind cur test ok bad result yes no rest cont ret w s parts ix fuel
    D m action part slot gen vt budget cq A B method j gq tree dt old version g h cs ds limits G St stamp close
    Source Prefix Link Count Div Old Read Index Fit Ty Apart TKey Factors Other FKey Proper
    Fuel Small OK Input Budget Good Model Missing Length Older Resume Slot) as Run.
  eapply written_context; exact Run.
Qed.

Lemma continue_at_local : forall i origin plan history start initial sigma own held M b K
    a idx addr frame t ty factors kind cur test ok bad result yes no rest cont ret
    w s parts ix fuel D m action part slot gen vt budget cq A B method j gq tree dt old version g h cs ds limits G St stamp close,
  let u := Normalize.rfactors w s parts in
  let v := enc_of_term u in
  let index := at_cell idx in let key := at_cell addr in
  let tail := SSeq (division_selection (conversion_branch test ok bad) result yes no) rest in
  let live := term_live a index key frame t ty factors (variable_tail kind cur tail cont) ret in
  let area := Site (divisions_field a) cq A B method j in
  source i (table_reply i plan) origin history start ->
  joint_prefix i start initial (sigma,Running (Begin v live) K (State M b)) (at_host i sigma own held (Begin v live) K) ->
  linked area old gq tree dt version -> registered a tree M 1 ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  lookup a M = Some (Cell g (around h cs)) ->
  fetch M key = Some (enc_typed w s u) -> fetch M index = Some (V_index ix) -> fits_index ix ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
  fetch M factors = Some (factor_vector parts) -> root factors <> a -> root factors <> addr ->
  NativeCxxValue.path factors <> [] ->
  fetch M (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel fuel) ->
  (Z.of_nat fuel < 4294967296)%Z -> Syntax.int_ty_ok w s = true ->
  variable_link a M D m slot gen vt -> variable_budget vt budget ->
  NativeKernelLinearValues.key_fits (w,s,u) ->
  NativeKernelLinear.builder_at M a ds limits G fuel (pushed_state St w s u) ->
  Linear.find_var (Linear.svarmap St) w s u = None ->
  ix = List.length (Linear.svars St) -> a < addr ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  written_product i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St close.
Proof.
  intros * H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 Path.
  exact (write_factors i origin plan history start initial sigma own held M b K a idx addr
    frame t ty factors kind cur test ok bad result yes no rest cont ret w s parts ix fuel
    D m action part slot gen vt budget cq A B method j gq tree dt old version g h cs ds
    limits G St stamp close H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
    (factor_field own factors Path)).
Qed.

Definition registered_product i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St (close : closing) :=
  (exists K stamp, raised_on i start initial K /\ resumes i origin stamp close /\
    In (S stamp) (NativeUnrBufferStack.automatics K)) \/
  written_product i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St close.

(* The variable vector append increments the credit of the division
   table exactly once. The second copy preserves the updated store. *)
Definition registered_here i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    budget cq A B method j gq tree dt ds L G St close sigma own K M contents
    frame t ty factors kind cur test ok bad result yes no rest cont ret :=
  let v := appended contents (variable_fields w s (Normalize.rfactors w s parts)) in
  (exists N f err entry, NativeCxxLogic.only_allocation err /\
    (N = M \/ assign true M (variables_at a) v = Some N) /\
    joint_prefix i start initial (sigma,Unwound err K (State N f))
      ((actual i,(sigma,NativeUnrBufferHost.PUnwound err K own entry)) : NativeUnrBufferEndpoint.point)) \/
  (exists N b, assign true M (variables_at a) v = Some N /\
    written_with i origin history start initial a D m action part slot gen vt addr idx w s parts ix
      budget cq A B method j gq tree dt ds L G St close own K N b frame t ty factors kind cur
      test ok bad result yes no rest cont ret).

Theorem register_factors_exact : forall i origin plan history sigma own h M c K
    a idx addr frame t ty factors kind cur test ok bad result yes no rest cont ret w s parts ix
    D m action part slot gen vt ds L G budget St cq A B method j gq tree dt version contents stamp close,
  let key := at_cell addr in let index := at_cell idx in
  let u := Normalize.rfactors w s parts in
  let tail := SSeq (division_selection (conversion_branch test ok bad) result yes no) rest in
  let next := variable_tail kind cur tail cont in
  let local := after_register a index key frame t ty factors kind cur next ret in
  let code := register_code a index key frame t ty factors (fun _ => local) in
  let start := (sigma,Running code K (State M c)) in
  let initial := at_host i sigma own h code K in
  carrying i origin plan history sigma own h code K M c a 0 D m slot gen vt cq gq tree dt version A B method j ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
  fetch M factors = Some (factor_vector parts) -> root factors <> a -> root factors <> addr ->
  NativeUnrBufferHost.whole own factors = false -> Syntax.int_ty_ok w s = true ->
  fetch M key = Some (enc_typed w s u) ->
  fetch M index = Some (V_index ix) -> fits_index ix -> NativeKernelLinearValues.key_fits (w,s,u) ->
  fetch M (variables_at a) = Some (variables contents) ->
  ix = List.length contents -> Linear.find_var (Linear.svarmap St) w s u = None -> a < addr ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  registered_here i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    budget cq A B method j gq tree dt ds L G St close sigma own K M contents
    frame t ty factors kind cur test ok bad result yes no rest cont ret.
Proof.
  intros * (Source & At & Area & Count & Link) Builder Ty Apart TKey Factors Other FKey Proper OK Key Ix Fit Good Read0 Size Missing Older Resume Slot.
  pose proof (projected_view i sigma (fun _ => code) K own h M c (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct At as ([_ Reader] & _); inversion Reader; assumption).
  pose proof (map_fetch _ _ _ _ _ (linked_view _ _ _ _ _ _ _ _ _ Area Tidy View)) as Div.
  pose proof (builder_budget _ _ _ _ _ _ _ _ Builder (proj2 (proj2 Link))) as Budget.
  destruct (builder_variables _ _ _ _ _ _ _ _ Builder (proj2 (proj2 Link)))
    as (xs & names & fields & Old & System & _).
  assert (First : joint_prefix i start initial start initial).
  { exists []. split; [constructor|]. split; [intro; constructor|exact At]. }
  pose proof (NativeCxxLogic.fetch_member _ _ F_term _ (enc_of_term u) Key eq_refl) as Term.
  set (push := variable_push a (variable_fields w s u) (fun _ => local)).
  destruct (joint_copy_on_exact i start initial sigma own h code K M c (enc_of_term u) push First
    (register_prefix M c K a index key frame t ty factors (fun _ => local) xs _ _ w s u
      System Ty Term (proj2 Good))) as [(err & entry & Failure & Raised)|(n & entry & Before)].
  { left. exists M,(S c),err,entry. split; [exact Failure|]. exact (conj (or_introl eq_refl) Raised). }

  pose proof Before as (_ & _ & _ & Seen).
  destruct (register_step _ _ _ _ _ _ _ _ _ _ _ _ Seen Count)
    as (ys & N & saved & Read & Walk & Call & Back & _ & Changed).
  pose proof (joint_step _ _ _ _ _ _ _ _ Before Walk (fun b => proj1 (Call b)) Back) as Written.
  unfold granted in Written,Changed.
  destruct (serve (actual i) n 0 (variable_cost ys)) as [err|] eqn:Grant.
  { left. exists N,(S n),err,saved. split; [exact (serve_kind _ _ _ _ _ Grant)|]. exact (conj (or_introl (proj1 Changed)) Written). }
  destruct Changed as [Put Live].
  rewrite Read in Read0. injection Read0 as <-.
  destruct (pushed_builder _ _ _ _ _ _ _ _ _ _ _ _ Builder Read Put
    (eq_rect _ fits_index Fit _ Size) OK Good) as [Length Model].
  unfold key in Term. rewrite <- (registered_key _ _ _ addr _ Put) in Term.
  set (decl := Begin (enc_of_term u) (term_live a index key frame t ty factors next ret)).
  destruct (joint_copy_on_exact i start initial sigma own saved local K N (S n) (enc_of_term u) decl Written
    (local_prefix N (S n) K a index key frame t ty factors kind cur next ret u Term (proj2 Good)))
    as [(err & entry' & Failure & Raised)|(b & ready & Open)].
  { left. exists N,(S (S n)),err,entry'. split; [exact Failure|]. exact (conj (or_intror Put) Raised). }
  destruct (registered_layout _ _ _ _ _ _ _ _ _ Builder Put) as ((g & layout & cs & New) & Fuel & Small).
  destruct (registered_variables _ _ _ _ Put) as [Spared Outside].
  assert (KeyOther : root key <> a).
  { change (addr <> a). intros ->. unfold key in Key. rewrite Old in Key. discriminate Key. }
  assert (IxOther : root index <> a).
  { change (idx <> a). intros ->. unfold index in Ix. rewrite Old in Ix. discriminate Ix. }
  destruct Link as (Table & Low & Vars).
  rewrite <- Spared in Vars.
  rewrite <- (Outside _ KeyOther) in Key. rewrite <- (Outside _ IxOther) in Ix.

  assert (Division : fetch N (divisions_field a) = Some (map_value T_divisions (rows tree))).
  { rewrite (plain_sibling (divisions_field a) (variables_at a) _ _ _ _ eq_refl eq_refl eq_refl Put).
    exact Div. }
  right. exists N,b. split; [exact Put|].
  exact (write_factors_exact i origin plan history start initial sigma own ready N b K
    a idx addr frame t ty factors kind cur test ok bad result yes no rest cont ret w s parts ix budget
    D m action part slot gen vt budget cq A B method j gq tree dt h version g layout cs ds L G St stamp close
    (proj1 Source) Open Area Live Division New Key Ix Fit
    (eq_trans (Outside _ Apart) Ty) Apart TKey (eq_trans (Outside _ Other) Factors) Other FKey Proper
    Fuel Small OK (conj Table (conj Low Vars)) Budget Good Model Missing (eq_trans Size Length) Older Resume Slot).
Qed.

Theorem register_factors : forall i origin plan history sigma own h M c K
    a idx addr frame t ty factors kind cur test ok bad result yes no rest cont ret w s parts ix
    D m action part slot gen vt ds L G budget St cq A B method j gq tree dt version contents stamp close,
  let key := at_cell addr in let index := at_cell idx in
  let u := Normalize.rfactors w s parts in
  let tail := SSeq (division_selection (conversion_branch test ok bad) result yes no) rest in
  let next := variable_tail kind cur tail cont in
  let local := after_register a index key frame t ty factors kind cur next ret in
  let code := register_code a index key frame t ty factors (fun _ => local) in
  let start := (sigma,Running code K (State M c)) in
  let initial := at_host i sigma own h code K in
  carrying i origin plan history sigma own h code K M c a 0 D m slot gen vt cq gq tree dt version A B method j ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
  fetch M factors = Some (factor_vector parts) -> root factors <> a -> root factors <> addr ->
  NativeUnrBufferHost.whole own factors = false -> Syntax.int_ty_ok w s = true ->
  fetch M key = Some (enc_typed w s u) ->
  fetch M index = Some (V_index ix) -> fits_index ix -> NativeKernelLinearValues.key_fits (w,s,u) ->
  fetch M (variables_at a) = Some (variables contents) ->
  ix = List.length contents -> Linear.find_var (Linear.svarmap St) w s u = None -> a < addr ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  registered_product i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    budget cq A B method j gq tree dt ds L G St close.
Proof.
  intros * Active Builder Ty Apart TKey Factors Other FKey Proper OK Key Ix Fit Good Read Size Missing Older Resume Slot.
  destruct (register_factors_exact i origin plan history sigma own h M c K
    a idx addr frame t ty factors kind cur test ok bad result yes no rest cont ret w s parts ix
    D m action part slot gen vt ds L G budget St cq A B method j gq tree dt version contents stamp close
    Active Builder Ty Apart TKey Factors Other FKey Proper OK Key Ix Fit Good Read Size Missing Older Resume Slot)
    as [(N & f & err & entry & _ & _ & Raised)|(N & b & _ & Done)].
  - left. exists K,stamp. split; [|exact (conj Resume Slot)].
    exists sigma,own,entry,(State N f),err. exact Raised.
  - right. eapply written_context; exact Done.
Qed.

Theorem continue_registration : forall i origin plan history sigma own h M c K
    a idx addr frame t ty factors kind cur test ok bad result yes no rest cont ret w s parts ix
    D m action part slot gen vt ds L G budget St cq A B method j gq tree dt version contents stamp close,
  let key := at_cell addr in let index := at_cell idx in
  let u := Normalize.rfactors w s parts in
  let tail := SSeq (division_selection (conversion_branch test ok bad) result yes no) rest in
  let next := variable_tail kind cur tail cont in
  let local := after_register a index key frame t ty factors kind cur next ret in
  let code := register_code a index key frame t ty factors (fun _ => local) in
  let start := (sigma,Running code K (State M c)) in
  let initial := at_host i sigma own h code K in
  carrying i origin plan history sigma own h code K M c a 0 D m slot gen vt cq gq tree dt version A B method j ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> addr ->
  fetch M factors = Some (factor_vector parts) -> root factors <> a -> root factors <> addr ->
  NativeCxxValue.path factors <> [] -> Syntax.int_ty_ok w s = true ->
  fetch M key = Some (enc_typed w s u) ->
  fetch M index = Some (V_index ix) -> fits_index ix -> NativeKernelLinearValues.key_fits (w,s,u) ->
  fetch M (variables_at a) = Some (variables contents) ->
  ix = List.length contents -> Linear.find_var (Linear.svarmap St) w s u = None -> a < addr ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  registered_product i origin history start initial a D m action part slot gen vt addr idx w s parts ix
    budget cq A B method j gq tree dt ds L G St close.
Proof.
  intros * H0 H1 H2 H3 H4 H5 H6 H7 Path.
  exact (register_factors i origin plan history sigma own h M c K a idx addr frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s parts ix D m action part slot gen
    vt ds L G budget St cq A B method j gq tree dt version contents stamp close H0 H1 H2
    H3 H4 H5 H6 H7 (factor_field own factors Path)).
Qed.

Definition registered_site return_to i origin plan history sigma own h K M c ty q n f a D m slot gen vt cq gq tree dt g A B method j
    w s parts ds limits G budget St xs es events saved test ok bad result yes no (close : closing) :=
    let tail := SSeq (division_selection (conversion_branch test ok bad) result yes no) final_index in
    let cmd := on_miss a (ArgumentsAt ty q return_to) n f (index_code tail) in
    let ix := S c in
    let reg := registration_command a (ArgumentsAt ty q return_to) n f ix (conversion_branch test ok bad)
      result yes no final_index in
    let after := at_host i sigma own saved reg (Automatic ix :: K) in
    let reached := (sigma,Running reg (Automatic ix :: K) (State (new_local M ix xs) (S ix))) in
    carrying i origin plan history sigma own h cmd K M c a 0 D m slot gen vt cq gq tree dt g A B method j /\
    fetch M (variables_at a) = Some (variables xs) /\ fits_index (List.length xs) /\
    requests es = [] /\ requests events = [] /\
    host_walk (at_host i sigma own h cmd K) events after /\
    carrying i origin plan (history ++ es) sigma own saved reg (Automatic ix :: K) (new_local M ix xs)
      (S ix) a 0 D m slot gen vt cq gq tree dt g A B method j /\
    registered_product i origin (history ++ es) reached after a D m method j slot gen vt f ix
      w s parts (List.length xs) budget cq A B method j gq tree dt ds limits G St close.

Definition site_allocation return_to i origin plan history sigma own h K M c ty q n f a D m slot gen vt cq gq tree dt g A B method j
    w s parts ds limits G budget St tail0 (close : closing) :=
  exists xs es events saved
    test ok bad result yes no,
    let tail := SSeq (division_selection (conversion_branch test ok bad) result yes no) final_index in
    tail0 = index_code tail /\
    registered_site return_to i origin plan history sigma own h K M c ty q n f a D m slot gen vt cq gq tree dt g A B method j
      w s parts ds limits G budget St xs es events saved test ok bad result yes no close.

Definition allocation_site return_to i origin plan history sigma own h K M c ty q n f a D m slot gen vt cq gq tree dt g A B method j
    w s parts ds limits G budget St tail0 (close : closing) :=
  let cmd := on_miss a (ArgumentsAt ty q return_to) n f tail0 in
  (exists es events held fail,
    let target := (sigma,Running (report_full fail) K (State M (S c))) in
    let final := at_host i sigma own held (report_full fail) K in
    requests es = [] /\ requests events = [] /\ host_walk (at_host i sigma own h cmd K) events final /\
    through_call i origin (table_reply i plan) (history ++ es) target /\ client_at i final target) \/
  site_allocation return_to i origin plan history sigma own h K M c ty q n f a D m slot gen vt cq gq tree dt g A B method j
    w s parts ds limits G budget St tail0 close.

Definition product_with return_to i origin a D m slot gen vt cq gq tree w s parts ds limits G St (close : closing) :=
  exists plan history sigma own h K M c ty q n f dt g A B method j xs budget es events saved
    test ok bad result yes no,
    registered_site return_to i origin plan history sigma own h K M c ty q n f a D m slot gen vt cq gq tree dt g A B method j
      w s parts ds limits G budget St xs es events saved test ok bad result yes no close.

Definition product_registration := product_with Return.

Lemma variable_command : forall a arg n f ix,
  exists test ok bad result yes no,
    let cv := conversion_branch test ok bad in
    let tail := SSeq (division_selection cv result yes no) final_index in
    kernel_function 443 = Some (variable_method (SSeq find_stmt (index_code tail))) /\
    registered_at a arg n f tail ix =
      registration_command a arg n f ix cv result yes no final_index.
Proof.
  intros a arg n f ix.
  let decl := eval vm_compute in (kernel_function 443) in
  change (kernel_function 443) with decl.
  do 6 eexists. cbv zeta. split; [reflexivity|].
  unfold registered_at,registration_command,register_code,after_register,variable_tail,after_selected,run_statement.
  remember NativeUnrRun.kernel_marks as marks. reflexivity.
Qed.

Lemma allocate_site : forall i origin plan history sigma own h K M c
    a D m slot gen vt cq gq t dt g A B method j ty q n f tail w s parts ds limits G budget St return_to stamp close,
  let arg := ArgumentsAt ty q return_to in
  let cmd := on_miss a arg n f tail in
  carrying i origin plan history sigma own h cmd K M c a 0 D m slot gen vt cq gq t dt g A B method j ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M (at_cell f) = Some (enc_typed w s (Normalize.rfactors w s parts)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> f ->
  fetch M q = Some (factor_vector parts) -> root q <> a -> root q <> f ->
  NativeUnrBufferHost.whole own q = false -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (w,s,Normalize.rfactors w s parts) ->
  Linear.find_var (Linear.svarmap St) w s (Normalize.rfactors w s parts) = None -> a < f ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  allocation_site return_to i origin plan history sigma own h K M c ty q n f a D m slot gen vt cq gq t dt g A B method j
    w s parts ds limits G budget St tail close.
Proof.
  intros * Current Site Builder Key Ty Apart TKey Factors Other FKey Proper OK Good Missing Older Resume Slot.
  destruct (variable_command a arg n f (S c)) as (test & ok & bad & result & yes & no & Branch & Code).
  rewrite Branch in Site. injection Site as <-.
  set (cv := conversion_branch test ok bad).
  set (rest := SSeq (division_selection cv result yes no) final_index).
  destruct (proj1 (proj2 (proj2 (proj2 Current)))) as (xs & Get & _).
  set (ix := S c). set (N := new_local M ix xs). set (F := Automatic ix :: K).
  set (reg := registration_command a arg n f ix cv result yes no final_index).
  change (registered_at a arg n f rest ix = reg) in Code.
  destruct (index_path i origin plan history sigma own h K M c
    a 0 D m slot gen vt cq gq t dt g A B method j arg n f rest xs (registered_at a arg n f rest ix)
    Current Get (fun _ => resting _ _))
    as [Full|(Fits & _ & es & events & saved & Quiet & Free & Prefix & Live)].
  { now left. }
  rewrite Code in Prefix,Live.
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Current))) as Low.
  assert (Extend : NativeCxxLogic.extends M N).
  { unfold N,new_local. eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Low|lia]. }
  assert (Still : NativeKernelLinear.builder_at N a ds limits G budget St)
    by (eapply NativeKernelLinearConstraints.builder_at_extends; eassumption).
  right.
  exists xs,es,events,saved,test,ok,bad,result,yes,no. split; [reflexivity|].
  split; [exact Current|]. split; [exact Get|]. split; [exact Fits|]. split; [exact Quiet|].
  split; [exact Free|]. split; [exact Prefix|]. split; [exact Live|].
  exact (register_factors i origin plan (history ++ es) sigma own saved N (S ix) F
    a ix f (at_cell (S n)) (RClass 9%positive) ty q variable_kind None test ok bad result yes no SSkip
    (after_selected a arg n f final_index ix) (index_exit return_to n) w s parts (List.length xs)
    D m method j slot gen vt ds limits G budget St cq A B method j gq t dt g xs stamp close Live Still
    (NativeCxxLogic.fetch_extends _ _ _ _ Ty Extend) Apart TKey
    (NativeCxxLogic.fetch_extends _ _ _ _ Factors Extend) Other FKey Proper OK
    (NativeCxxLogic.fetch_extends _ _ _ _ Key Extend)
    (NativeCxxLogic.fetch_here _ _ _ [] _) Fits Good (NativeCxxLogic.fetch_extends _ _ _ _ Get Extend) eq_refl Missing Older Resume (or_intror Slot)).
Qed.

Lemma allocate_missing : forall i origin plan history sigma own h K M c
    a D m slot gen vt cq gq t dt g A B method j ty q n f tail w s parts ds limits G budget St return_to stamp close,
  let arg := ArgumentsAt ty q return_to in
  let cmd := on_miss a arg n f tail in
  carrying i origin plan history sigma own h cmd K M c a 0 D m slot gen vt cq gq t dt g A B method j ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M (at_cell f) = Some (enc_typed w s (Normalize.rfactors w s parts)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> f ->
  fetch M q = Some (factor_vector parts) -> root q <> a -> root q <> f ->
  NativeUnrBufferHost.whole own q = false -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (w,s,Normalize.rfactors w s parts) ->
  Linear.find_var (Linear.svarmap St) w s (Normalize.rfactors w s parts) = None -> a < f ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  delivered i origin full_message \/ product_with return_to i origin a D m slot gen vt cq gq t w s parts ds limits G St close.
Proof.
  intros * Current Site Builder Key Ty Apart TKey Factors Other FKey Proper OK Good Missing Older Resume Slot.
  destruct (allocate_site i origin plan history sigma own h K M c
    a D m slot gen vt cq gq t dt g A B method j ty q n f tail w s parts ds limits G budget St return_to stamp close
    Current Site Builder Key Ty Apart TKey Factors Other FKey Proper OK Good Missing Older Resume Slot)
    as [(es & events & held & fail & _ & _ & _ & Run & Seen)|
        (xs & es & events & saved & test & ok & bad & result & yes & no & _ & Post)].
  - left. exact (deliver i origin plan (history ++ es) sigma own held K M (S c) fail full_message Run Seen).
  - right. exists plan,history,sigma,own,h,K,M,c,ty,q,n,f,dt,g,A,B,method,j,xs,budget,es,events,saved,
      test,ok,bad,result,yes,no. exact Post.
Qed.

Lemma continue_miss : forall i origin plan history sigma own h K M c
    a D m slot gen vt cq gq t dt g A B method j ty q n f tail w s parts ds limits G budget St close,
  let arg := borrowed ty q in
  let cmd := on_miss a arg n f tail in
  carrying i origin plan history sigma own h cmd K M c a 0 D m slot gen vt cq gq t dt g A B method j ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M (at_cell f) = Some (enc_typed w s (Normalize.rfactors w s parts)) ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> root ty <> f ->
  fetch M q = Some (factor_vector parts) -> root q <> a -> root q <> f ->
  NativeCxxValue.path q <> [] -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (w,s,Normalize.rfactors w s parts) ->
  Linear.find_var (Linear.svarmap St) w s (Normalize.rfactors w s parts) = None -> a < f ->
  resumes i origin n close -> In (S n) (NativeUnrBufferStack.automatics K) ->
  delivered i origin full_message \/ product_registration i origin a D m slot gen vt cq gq t w s parts ds limits G St close.
Proof.
  intros * H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 Path.
  exact (allocate_missing i origin plan history sigma own h K M c a D m slot gen vt cq gq t dt
    g A B method j ty q n f tail w s parts ds limits G budget St Return n close H0 H1 H2
    H3 H4 H5 H6 H7 H8 H9 (factor_field own q Path)).
Qed.

Definition product_route i origin a D m slot gen vt cq gq t w s fs ds limits G St (close : closing) :=
  let u := Normalize.rfactors w s fs in
  ended_early i origin \/
  match Linear.find_var (Linear.svarmap St) w s u with
  | Some ix =>
      (exists z node, nth_error (rows vt) z = Some (enc_typed w s u,V_index ix) /\
        nth_error (cells vt) z = Some node /\ reads_index (actual i) D m node ix) /\
      V.hit_continuation i origin a D m slot gen vt cq gq t
  | None => delivered i origin full_message \/
      product_registration i origin a D m slot gen vt cq gq t w s fs ds limits G St close
  end.

Lemma run_product_miss : forall i origin plan history sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s parts ds limits G fuel St close,
  Linear.find_var (Linear.svarmap St) w s (Normalize.rfactors w s parts) = None ->
  carrying i origin plan history sigma own h (borrow_call a ty q k) K M n
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  NativeKernelLinear.builder_at M a ds limits G fuel St ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M q = Some (factor_vector parts) -> root q <> a -> NativeCxxValue.path q <> [] ->
  Syntax.int_ty_ok w s = true -> parts <> [] -> fits_size (List.length parts) ->
  every NativeKernelTrees.term_fits parts ->
  resumes i origin n close ->
  product_route i origin a D m slot gen vt cq gq t w s parts ds limits G St close.
Proof.
  intros * Missing Current Builder Ty Apart Get Away Path OK Nonempty Size Fit Resume.
  destruct (factors_to_key i origin plan history sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s parts ds limits G fuel St
    Current Builder Ty Apart Get Away Path OK Nonempty Size Fit)
    as [Early|(past & tau & held & L & r & f & tail & Site & Low & Higher & Level & Still &
       Good & Read & TKey & Factors & FKey & Called)].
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
    destruct Client as (before & rho & saved & Before).
    exact (continue_miss i origin policy before rho own saved F N (S (S d)) a D m slot gen vt cq gq t dt g
      A B method j ty q n f tail w s parts ds limits G r St close Before Site Still
      (NativeCxxLogic.fetch_here _ _ _ [] _) Read Apart TKey Factors Away FKey Path OK Good Missing
       (Nat.lt_trans _ _ _ Low Higher) Resume (or_intror (or_introl eq_refl))).
  - destruct Correct as (ix & node & Known & _).
    unfold u in Known. rewrite Missing in Known. discriminate Known.
Qed.

Theorem value_continuation : forall i origin plan history sigma own h route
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
    product_route i origin a D m slot gen vt cq gq t w s fs ds L G St
      (fun _ _ z => scope_on d (snd z)) /\
    (Linear.find_var (Linear.svarmap St) w s (Normalize.rfactors w s fs) = None ->
     product_route i site a D m slot gen vt cq gq t w s fs ds L G St
       (variable_completed i origin (history ++ es) plan site own saved k K a M d
         ds L G budget St prior w s (fst poly) index fs cf ts terms)) /\
    V.physical_factor i origin a D m slot gen vt cq gq t w s fs.
Proof.
  intros * Ow Run At Low U Key Fresh Older Builder Ty Away Before Poly Fit OK Branch
    Vars Nodes Space Divs.
  destruct (value_product i origin plan history sigma own h route
    a ty term frame un u key kv b g expr tag constant ft nt rt kind current tail ret K
    N lower c ds L G prior w s poly normalized index St ts terms fs cf budget
    D m slot gen vt cq gq t A B method j Ow Run At Low U Key Fresh Older Builder Ty Away
    Before Poly Fit OK Branch Vars Nodes Space Divs)
    as (k & es & events & saved & dt & vg & Quiet & Free & Walk & Current & WP & Original & Division).
  exists k,es,events,saved,dt,vg.
  split; [exact Quiet|]. split; [exact Free|]. split; [exact Walk|]. split; [exact Current|].

  split; [exact WP|].
  destruct (Linear.find_var (Linear.svarmap St) w s (Normalize.rfactors w s fs)) eqn:Find.
  - split.
    + unfold product_route. unfold physical_lookup in Original. cbv zeta in Original |- *.
      rewrite Find in Original |- *. exact Original.
    + split; [discriminate|exact Division].
  - destruct (V.value_locals N lower un u key kv b g (V.read_object w s poly) expr tag terms constant
      Low U Key Fresh Older) as [Ext Read].
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier.
    change (a < lower) in Earlier.
    destruct (V.value_entry_text (actual i) route a ty term frame (at_cell un) (at_cell key) b
      (at_cell expr) ft nt rt kind current tail ret K M c fields g ds L G prior w s poly
      index St ts terms fs cf (NativeCxxLogic.fetch_extends _ _ _ _ Obj Ext) Read Branch)
      as (Gathered & Position & _).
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
    set (d := V.entry_clock route c).
    set (site := (sigma,Running (borrow_call a ty (factor_slot p) k) K (State M d))).
    pose proof (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Builder Ext) as Model.
    pose proof (NativeCxxLogic.fetch_extends _ _ _ _ Ty Ext) as TypeAt.
    assert (Far : root p <> a) by (change (b <> a); lia).
    (* Keep the caller-rooted projection, and instantiate the same miss
       proof at the invocation itself to splice each actual suffix. *)
    assert (Route : forall root prefix (close : closing),
        through_call i root (table_reply i plan) prefix site ->
        resumes i root d close ->
        product_route i root a D m slot gen vt cq gq t w s fs ds L G St close).
    { intros root prefix close Open Resume.
      exact (run_product_miss i root plan prefix sigma own saved k K M d
        a D m slot gen vt cq gq t dt vg A B method j ty (factor_slot p) w s fs ds L G budget St close
        Find (conj Open (proj2 Current)) Model TypeAt Away Arg Far Proper OK Nonempty Size Good Resume). }
    split.
    + exact (Route _ _ _ (proj1 Current) (fun _ _ _ _ Live => Live)).
    + split; [|exact Division]. intros _.
      exact (Route site [] _ (keep_course i site (table_reply i plan) [] site ltac:(constructor)
          ltac:(intros [Lost|Lost]; discriminate))
        (variable_resume i origin (history ++ es) plan sigma own saved k K M d a ty p ds L G
          budget St prior w s poly index fs cf ts terms Ow (proj1 Current) (proj1 (proj2 Current))
          Model Before Gathered Fit Position Nonempty TypeAt Away Item Far OK)).
Qed.
