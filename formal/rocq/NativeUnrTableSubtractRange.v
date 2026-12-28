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
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableRangeSteps.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableSubtractText.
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

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.
Local Abbreviation term_need := ([Row (i_key T_terms) (i_value T_terms)]).

Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).


Local Abbreviation converted x y := (NativeCxxInteger.convert (KI 128) (x-y)).
Local Abbreviation fits x y := (NativeCxxInteger.in_kind (KI 128) (x-y)).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation charged := NativeUnrTableStack.charged.

Lemma prepend_for : forall P i u sigma own K a M k cq gq ret origin initial d point es fs,
  physical_path initial fs point -> requests fs = requests es ->
  through_call i origin (table_reply i u) es d ->
  result_for P i u sigma own K a M k cq gq ret d point ->
  result_for P i u sigma own K a M k cq gq ret origin initial.
Proof.
  intros * First Paid Source (more & events & h & c & full & t & keys & g & rs & r &
    Table & Rows & Fit & Outcome & Cost & Walk & Bill & Trace & At).
  exists (es ++ more),(fs ++ events),h,c,full,t,keys,g,rs,r.
  split; [exact Table|]. split; [exact Rows|]. split; [exact Fit|]. split; [exact Outcome|].
  split; [now apply paid_tail|]. split; [eapply physical_join; eassumption|].
  split; [now apply charges_app|]. split; [|exact At].
  apply keep_course; [eapply course_app; [exact (proj1 Source)|exact (proj1 Trace)]
    |intros [Bad|Bad]; destruct r; discriminate].
Qed.

Lemma prepend_result : forall i u sigma own K a M k cq gq ret origin initial d point es fs,
  physical_path initial fs point -> requests fs = requests es ->
  through_call i origin (table_reply i u) es d ->
  result_ready i u sigma own K a M k cq gq ret d point ->
  result_ready i u sigma own K a M k cq gq ret origin initial.
Proof. exact (prepend_for (fun _ => step_result)). Qed.

Lemma lifted_terms : forall rs g a M p gen xs k c,
  NativeCxxLogic.below a M -> map_at T_terms rs g (State M a) p ->
  map_at T_terms rs g (State (working a M gen xs k) c) p.
Proof.
  intros * Low (v & Read & Rest).
  assert (Other : root p <> a) by exact (Nat.lt_neq _ _ (Low _ _ Read)).
  exists v. split; [cbn [memory]; unfold working; rewrite NativeCxxHeapLogic.lookup_cons_ne by exact Other;
    exact Read|exact Rest].
Qed.

Local Abbreviation item q idx := (RVal (VIter q idx)).
Local Abbreviation turns := (NativeUnrSource.turns_over 123 125).


(* Traverse the donor at its unchanged address. The body of scaled or
   subtract may update the local result, return a diagnostic or throw. *)
Theorem terms_rest_for : forall i u sigma own K M a k q cq gq B (op part : nat) addr gen donor rhs g,
  let ps := enc_terms rhs in let n := List.length ps in
  let base := terms_member q in let stamped_base := stamped g base in
  forall (body : place -> (control -> command) -> command) ret (valid : nat -> list (nat * Z) -> Prop),
  (forall h c full t keys v rs elt cont ix y index,
    let N := working a M v rs k in
    let cmd := body elt cont in
    let start := (sigma,Running cmd K (State N c)) in
    let initial := at_host i sigma own h cmd K in
    natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
    valid index rs -> nth_error rhs index = Some (ix,y) ->
    root elt <> a -> fetch N elt = Some (VPair (V_index ix) (V_wide y)) ->
    fits_index ix -> fits_wide y -> client_at i initial start ->
    result_for (rows_on_next (valid (S index))) i u sigma own K a M k cq gq cont start initial) ->
  NativeCxxLogic.below a M -> map_at T_terms ps g (State M a) base ->
  table_in B addr gen donor -> rows donor = ps -> rows_fit rhs ->
  forall remaining index h c full t keys v rs m,
  let N := working a M v rs k in
  let cmd := turns remaining (item stamped_base index) (item stamped_base n) body ret in
  let start := (sigma,Running cmd K (State N c)) in
  let initial := at_host i sigma own h cmd K in
  index + remaining = n -> NativeCxxLogic.below m B ->
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  valid index rs -> client_at i initial start ->
  result_for (rows_on_next (valid (List.length rhs))) i u sigma own K a M k cq gq ret start initial.
Proof.
  intros i u sigma own K M a k q cq gq B op part addr gen donor rhs g
    ps n base stamped_base body ret valid Turn Low Map Input Rows Fit.
  assert (Len : n = List.length (cells donor)).
  { unfold n. rewrite <- Rows. apply NativeUnrTableInsert.rows_cells. }
  assert (Size : n = List.length rhs) by (unfold n,ps,enc_terms; now rewrite length_map).
  induction remaining as [|rem IH]; intros index h c full t keys v rs m N cmd start initial
    Until Bound Table Enc Valid Prior At.
  - assert (Stop : cmd = ret CNext).
    { unfold cmd. replace index with n by lia.
      exact (proj2 (proj2 (range_stop stamped_base n n 0 body ret (RVal VUnit)))). }
    exists [],[],h,c,full,t,keys,v,rs,(Normal CNext).
    split; [exact Table|]. split; [exact Enc|]. split; [exact Valid|].
    split; [split;[exact I|intros _; now replace (List.length rhs) with index by lia]|].
    split; [intros e Bad; discriminate|].
    unfold initial,start. rewrite Stop. split; [apply physical_client; constructor|].
    split; [reflexivity|]. split; [apply keep_course; [constructor|intros [Bad|Bad]; discriminate]|].
    unfold initial,start in At. now rewrite Stop in At.
  - destruct (nth_error (cells donor) index) as [node|] eqn:Here.
    2: { apply nth_error_None in Here. lia. }
    destruct (nth_error rhs index) as [[ix y]|] eqn:Row.
    2: { apply nth_error_None in Row. lia. }
    pose proof (NativeKernelLinear.nth_terms _ _ _ Row) as Selected.
    destruct (donor_before _ _ _ _ _ _ _ _ _ Low Map Selected) as [Other Read].
    set (elt := row_at stamped_base index).
    assert (Current : fetch N elt = Some (VPair (V_index ix) (V_wide y))).
    { unfold N,working. rewrite NativeCxxLogic.fetch_there by exact Other. exact Read. }
    assert (Good : fits_index ix /\ fits_wide y).
    { unfold rows_fit in Fit. apply every_forall in Fit.
      exact (proj1 (Forall_forall _ _) Fit _ (nth_error_In _ _ Row)). }
    pose proof (lifted_terms _ _ _ _ _ v rs k c Low Map) as Source.
    destruct (range_read i u (State N c) sigma own h K N c T_terms ps g base B m op part addr gen donor
      index node rem body ret Len Source Bound Input Here At)
      as (fs & es & Walk & Defined & FreeF & FreeE & Run & Linked).
    eapply prepend_for; [exact (physical_member _ _ _ _ _ Walk)|exact (eq_trans FreeF (eq_sym FreeE))|exact Run|].
    set (cont := turn_cont stamped_base index n rem body ret).
    destruct (Turn h c full t keys v rs
      elt cont ix y index Table Enc Valid Prior Row Other Current (proj1 Good) (proj2 Good) Linked)
      as (steps & events & after & f & saved & t' & keys' & g' & ys & r &
          Next & Written & Values & (End & NextRows) & Charged & Path & Paid & Through & Back).
    destruct r as [ctl|err].
    2: { exists steps,events,after,f,saved,t',keys',g',ys,(Thrown err).
      split; [exact Next|]. split; [exact Written|]. split; [exact Values|].
      split; [split;[exact End|intros Bad;discriminate Bad]|].
      split; [exact Charged|]. split; [exact Path|]. split; [exact Paid|exact (conj Through Back)]. }
    destruct ctl as [| | |answer]; try contradiction.
    2: { exists steps,events,after,f,saved,t',keys',g',ys,(Normal (CReturn answer)).
      split; [exact Next|]. split; [exact Written|]. split; [exact Values|].
      split; [split;[exact End|intros Bad;discriminate Bad]|].
      split; [exact Charged|]. split; [exact Path|]. split; [exact Paid|exact (conj Through Back)]. }
    eapply prepend_for; [exact Path|exact Paid|exact Through|].
    set (L := working a M g' ys k).
    pose proof (lifted_terms _ _ _ _ _ g' ys k f Low Map) as Stored.
    pose proof (NativeCxxLogic.below_later _ (S m) _ Bound (Nat.le_succ_diag_r _)) as Later.
    destruct (range_continue i u (State L f) sigma own after K L f T_terms ps g base B (S m)
      op part addr gen donor index node rem body ret CNext Len Stored Later Input Here (or_introl eq_refl) Back)
      as (fs' & es' & Again & Safe & NoF & NoE & Continued & Client).
    eapply prepend_for; [exact (physical_member _ _ _ _ _ Again)|exact (eq_trans NoF (eq_sym NoE))|exact Continued|].
    exact (IH (S index) after f saved t' keys' g' ys (S (S m)) ltac:(lia)
      (NativeCxxLogic.below_later _ _ _ Later (Nat.le_succ_diag_r _)) Next Written Values (NextRows eq_refl) Client).
Qed.

Theorem terms_rest : forall i u sigma own K M a k q cq gq B (op part : nat) addr gen donor rhs g,
  let ps := enc_terms rhs in let n := List.length ps in
  let base := terms_member q in let stamped_base := stamped g base in
  forall (body : place -> (control -> command) -> command) ret,
  (forall h c full t keys v rs elt cont ix y,
    let N := working a M v rs k in
    let cmd := body elt cont in
    let start := (sigma,Running cmd K (State N c)) in
    let initial := at_host i sigma own h cmd K in
    natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
    root elt <> a -> fetch N elt = Some (VPair (V_index ix) (V_wide y)) ->
    fits_index ix -> fits_wide y -> client_at i initial start ->
    result_ready i u sigma own K a M k cq gq cont start initial) ->
  NativeCxxLogic.below a M -> map_at T_terms ps g (State M a) base ->
  table_in B addr gen donor -> rows donor = ps -> rows_fit rhs ->
  forall remaining index h c full t keys v rs m,
  let N := working a M v rs k in
  let cmd := turns remaining (item stamped_base index) (item stamped_base n) body ret in
  let start := (sigma,Running cmd K (State N c)) in
  let initial := at_host i sigma own h cmd K in
  index + remaining = n -> NativeCxxLogic.below m B ->
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  client_at i initial start ->
  result_ready i u sigma own K a M k cq gq ret start initial.
Proof.
  intros i u sigma own K M a k q cq gq B op part addr gen donor rhs g
    ps n base stamped_base body ret Turn Low Map Input Rows Fit
    remaining index h c full t keys v rs m N cmd start initial Until Bound Table Enc Valid At.
  apply (result_plain (fun _ => True)).
  refine (terms_rest_for i u sigma own K M a k q cq gq B op part addr gen donor rhs g
    body ret (fun _ _ => True) _ Low Map Input Rows Fit remaining index h c full t keys v rs m
    Until Bound Table Enc Valid I At).
  intros h' c' fresh tree names ver xs elt cont ix y j P next src point Model Written Fits _ _ Other
     Current Key Wide Seen.
  eapply result_weaken; [|exact (Turn h' c' fresh tree names ver xs elt cont ix y
     Model Written Fits Other Current Key Wide Seen)].
  intros * Step. exact (conj Step (fun _ => I)).
Qed.

(* Both arguments are references. Read the donor through its iterator
   at every step. Only the local copy changes between the read and ++. *)
Theorem subtract_rest : forall i u sigma own K M a k p q cq gq B (op part : nat) addr gen donor rhs g,
  let ps := enc_terms rhs in let n := List.length ps in
  let base := terms_member q in let stamped_base := stamped g base in
  let body := sub_body a p q in let ret := range_ret a p q in
  NativeCxxLogic.below a M -> map_at T_terms ps g (State M a) base ->
  table_in B addr gen donor -> rows donor = ps -> rows_fit rhs ->
  forall remaining index h c full t keys v rs m,
  let N := working a M v rs k in
  let cmd := turns remaining (item stamped_base index) (item stamped_base n) body ret in
  let start := (sigma,Running cmd K (State N c)) in
  let initial := at_host i sigma own h cmd K in
  index + remaining = n -> NativeCxxLogic.below m B ->
  natural_table T_terms full cq gq t keys -> rows t = enc_terms rs -> rows_fit rs ->
  client_at i initial start ->
  result_ready i u sigma own K a M k cq gq ret start initial.
Proof.
  intros i u sigma own K M a k p q cq gq B op part addr gen donor rhs g
    ps n base stamped_base body ret.
  eapply (terms_rest i u sigma own K M a k q cq gq B op part addr gen donor rhs g body ret).
  intros. eapply result_turn; eassumption.
Qed.

Lemma receiver_terms : forall M q rhs y c,
  fetch M q = Some (enc_expression rhs y) ->
  exists g, map_at T_terms (enc_terms rhs) g (State M c) (terms_member q).
Proof.
  intros * Get.
  pose proof (NativeCxxLogic.fetch_member _ _ F_terms _
    (map_value T_terms (enc_terms rhs)) Get eq_refl) as Read.
  unfold fetch,current in Read. destruct (lookup _ _) as [[g v]|] eqn:Cell; [|discriminate].
  exists g,v. split; [exact Cell|]. cbn [contents generation] in Read.
  destruct (version _) as [old|] eqn:Version; [|exact (conj (or_introl eq_refl) Read)].
  destruct (Nat.eqb_spec old g) as [->|Other]; [exact (conj (or_intror eq_refl) Read)|discriminate].
Qed.

Theorem subtract_range : forall i u sigma own h K M a k p q cq gq B m addr gen donor rhs y
    full t keys lhs,
  let N := working a M 0 lhs k in
  let ret := range_ret a p q in let cmd := terms_range a p q ret in
  let initial := at_host i sigma own h cmd K in
  let start := (sigma,Running cmd K (State N (S a))) in
  NativeCxxLogic.below a M -> fetch M q = Some (enc_expression rhs y) ->
  NativeCxxLogic.below m B -> table_in B addr gen donor -> rows donor = enc_terms rhs -> rows_fit rhs ->
  natural_table T_terms full cq gq t keys -> rows t = enc_terms lhs -> rows_fit lhs ->
  client_at i initial start ->
  result_ready i u sigma own K a M k cq gq ret start initial.
Proof.
  intros * Low Right Bound Input Rows Fit Table Enc Valid At.
  destruct (receiver_terms _ _ _ _ a Right) as (g & Map).
  pose proof (lifted_terms _ _ _ _ _ 0 lhs k (S a) Low Map) as Loaded.
  assert (Mark : NativeUnrMarks.table_here kernel_marks division_scope terms_expr = true)
    by (vm_compute; reflexivity).
  assert (Len : List.length (enc_terms rhs) = List.length (cells donor))
    by (rewrite <- Rows; apply NativeUnrTableInsert.rows_cells).
  destruct (range_begin i u (State N (S a)) sigma own h K N (S a) T_terms (enc_terms rhs) g
      (terms_member q) B m (operation full) (asked full) addr gen donor division_scope terms_expr
      (sub_body a p q) ret Mark Len Loaded Input At) as
    (fs & es & Walk & Safe & No & Free & Through & Begin & Detail).
  eapply prepend_result; [exact Walk|exact (eq_trans No (eq_sym Free))|exact Through|].
  exact (subtract_rest i u sigma own K M a k p q cq gq B (operation full) (asked full)
    addr gen donor rhs g Low Map Input Rows Fit (List.length (enc_terms rhs)) 0 h (S a) full t keys
    0 lhs m eq_refl Bound Table Enc Valid Begin).
Qed.

(* This is the actual range continuation after #462 creates its
   local copy. Its source, physical trace, and allocation charges
   end at one common return or exceptional response. *)
Definition range_exit i u sigma own K M k y cq gq ret origin initial :=
  exists es events final f full t keys rs r,
    let target := (sigma,ends ret K (State M f) r) in
    let ready := response_point (actual i) sigma own final ret K r 0 in
    physical_path initial events ready /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i ready target /\
    charged (actual i) r (requests es) /\ natural_table T_terms full cq gq t keys /\
    rows t = enc_terms rs /\ rows_fit rs /\ outcome_for rs k y r.

Theorem close_range : forall i u sigma own h K M a k p q cq gq B m addr gen donor rhs y
    full t keys lhs ret,
  let N := working a M 0 lhs k in let F := result_stack a ret K in
  let cmd := terms_range a p q (range_ret a p q) in
  let initial := at_host i sigma own h cmd F in
  let start := (sigma,Running cmd F (State N (S a))) in
  NativeCxxLogic.below a M -> fetch M q = Some (enc_expression rhs y) ->
  NativeCxxLogic.below m B -> table_in B addr gen donor -> rows donor = enc_terms rhs -> rows_fit rhs ->
  fits_wide y -> natural_table T_terms full cq gq t keys -> rows t = enc_terms lhs -> rows_fit lhs ->
  client_at i initial start ->
  range_exit i u sigma own K M k y cq gq ret start initial.
Proof.
  intros * Low Right Bound Input Rows Fit Y Table Enc Valid At.
  destruct (subtract_range i u sigma own h F M a k p q cq gq B m addr gen donor rhs y full t
    keys lhs Low Right Bound Input Rows Fit Table Enc Valid At)
    as (es & events & after & n & saved & t' & names & gen' & rs & r &
        Post & Written & Values & End & Charged & Walk & Same & Through & Back).
  assert (Read : fetch (working a M gen' rs k) (constant_field q) = Some (V_wide y)).
  { unfold working. rewrite NativeCxxLogic.fetch_there.
    - exact (NativeCxxLogic.fetch_member _ _ F_constant _ _ Right eq_refl).
    - exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Right Low)). }
  destruct (after_turns i u sigma own after M a gen' rs n k y p q ret K start es r
    End Read Y Through Back) as (more & tail & final & Cost & Bill & Last & Trace & AtEnd).
  destruct (last_charge _ _ rs _ _ _ _ _ End Charged Cost) as (Charge & Out).
  exists (es ++ more),(events ++ tail),final,(last_clock (actual i) n k y r),saved,t',names,rs,
    (last_result (actual i) n rs k y r).
  split; [exact (physical_join _ _ _ _ _ Walk (physical_client _ _ _ Last))|].
  split; [exact (charges_app _ _ _ _ Same (eq_trans Bill (eq_sym Cost)))|].
  split; [exact Trace|]. split; [exact AtEnd|]. split; [exact Charge|].
  exact (conj Post (conj Written (conj Values Out))).
Qed.
