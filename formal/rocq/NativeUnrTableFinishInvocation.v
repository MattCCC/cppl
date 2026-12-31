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
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleTurn.
From CppL Require Import NativeUnrTableScaleText NativeUnrTableSubtractCopy NativeUnrTableSubtractInvocation.
From CppL Require NativeUnrTableRegistrationRange.
From CppL Require Import NativeUnrTableFinishText.
From CppL Require Import NativeUnrTableResident.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation fits z := (NativeCxxInteger.in_kind (KI 128) z).
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.
Local Abbreviation diagnostic_result := NativeUnrTablePathRepeat.diagnostic_result.
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.

Local Abbreviation item q idx := (RVal (VIter q idx)).
Local Abbreviation turns := (NativeUnrSource.turns_over 123 125).
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Opaque NativeUnrMarks.table_here.

(* Both request clocks and the first denial matter. Only a nonzero
   coefficient can consume a clock inside this range. *)
Fixpoint finish_plan E c rs (todo : list (nat * Z)) k : list request * (nat * ending rv) :=
  match todo with
  | [] => (finish_cost c k, (finish_clock E c k,closing_finish E c rs k))
  | (ix,z) :: more =>
      match pair_error E c rs z with
      | Some err => (pair_cost c rs z, (S c,Thrown err))
      | None => let later := finish_plan E (advance_when z c) (store_pair rs ix z) more k in
                (pair_cost c rs z ++ fst later,snd later)
      end
  end.

Definition kept_pairs (rs : list (nat * Z)) := filter (fun r => negb (Z.eqb (snd r) 0)) rs.
Definition finish_answer rs k (r : ending rv) :=
  match r with
  | Normal _ => r = if fits k then constraint_reply true (constraint_value rs k)
      else constraint_reply false (NativeKernelSubtractDiagnostic.malformed constant_message)
  | Thrown _ => True
  end.

Lemma plan_correct : forall E todo k c rs,
  let run := finish_plan E c rs todo k in
  charged E (snd (snd run)) (fst run) /\ finish_answer (rs ++ kept_pairs todo) k (snd (snd run)) /\
  (forall e, snd (snd run) = Thrown e -> NativeCxxLogic.only_allocation e).
Proof.
  intros E todo k. induction todo as [|[ix z] todo IH]; intros c rs run; unfold run; cbn [finish_plan].
  - unfold finish_cost,closing_finish,kept_pairs. cbn [filter]. rewrite app_nil_r.
    destruct (fits k) eqn:Ok.
    + split; [intros e Bad; discriminate|]. split; [cbn [finish_answer constraint_reply fst snd]; now rewrite Ok|intros e Bad;discriminate].
    + destruct (serve E (S (S (S c))) 0 [Text (String.length constant_message)]) as [err|] eqn:Ask.
      * split;[|split;[exact I|intros e Eq;injection Eq as <-;exact (serve_kind _ _ _ _ _ Ask)]].
        intros e Eq _. injection Eq as <-.
        do 3 eexists. split; [left; reflexivity|exact Ask].
      * split; [intros e Bad; discriminate|]. split; [cbn [finish_answer constraint_reply fst snd]; now rewrite Ok|intros e Bad;discriminate].
  - destruct (pair_error E c rs z) as [err|] eqn:Ask.
    + split;[|split;[exact I|intros e Eq;injection Eq as <-;unfold pair_error in Ask;
        destruct (Z.eqb z 0);[discriminate|exact (serve_kind _ _ _ _ _ Ask)]]].
      intros e Eq _. injection Eq as <-.
      unfold pair_error in Ask. unfold pair_cost.
      destruct (Z.eqb z 0); [discriminate|]. do 3 eexists. split; [left; reflexivity|exact Ask].
    + destruct (IH (advance_when z c) (store_pair rs ix z)) as [Charged [Answer Kind]].
      split.
      * intros e Eq Storage. destruct (Charged e Eq Storage) as (n & j & ask & Told & Rejected).
        exists n,j,ask. split; [apply in_or_app; now right|exact Rejected].
      * split;[|exact Kind]. replace (rs ++ kept_pairs ((ix,z) :: todo)) with (store_pair rs ix z ++ kept_pairs todo).
        { exact Answer. }
        unfold kept_pairs,store_pair. cbn [filter snd]. destruct (Z.eqb z 0); cbn [negb];
          [reflexivity|now rewrite <- app_assoc].
Qed.

(* Each member invocation borrows one table at the same address.
   The allocator clock of its temporary cells can advance. *)
Inductive retains B addr base (A : state) (op part : nat) : forall m m' : nat, forall x es y, physical_path x es y -> Prop :=
| no_table : forall m x es y (client : walk NativeUnrBufferEndpoint.point event non_table_step x es y),
    retains B addr base A op part m m x es y (physical_client _ _ _ client)
| reads_table : forall m m' x es y
    (call : walk segment event segment_step (AtSite (Site base addr A (State B m) op part) x) es
      (AtClient (Site base addr A (State B m') op part) y)),
    m <= m' -> retains B addr base A op part m m' x es y (physical_member _ _ _ _ _ call)
| read_both : forall m t m' x es y fs z left right,
    retains B addr base A op part m t x es y left -> retains B addr base A op part t m' y fs z right ->
    retains B addr base A op part m m' x (es ++ fs) z (physical_join _ _ _ _ _ left right).

Lemma retained_clock : forall B addr base A op part m f x es y path,
  retains B addr base A op part m f x es y path -> m <= f.
Proof. intros * Stages. induction Stages; lia. Qed.

Lemma retained_run : forall B addr base A op part m f x es y path,
  retains B addr base A op part m f x es y path ->
  walk segment event resident_step
    (AtClient (Site base addr A (State B m) op part) x) es
    (AtClient (Site base addr A (State B f) op part) y).
Proof.
  intros * Run. induction Run.
  - now apply resident_client.
  - now apply resident_member.
  - eapply resident_join; eassumption.
Qed.

Definition finish_run i u sigma own ret K M (plan : list request * (nat * ending rv))
    B addr base A op part m start initial :=
  let f := fst (snd plan) in let result := snd (snd plan) in
  exists es events final last,
    let target := (sigma,ends ret K (State M f) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    exists path : physical_path initial events finish,
    retains B addr base A op part m last initial events finish path /\ requests events = requests es /\ requests es = fst plan /\
    through_call i start (table_reply i u) es target /\ client_at i finish target.

Lemma prepend_finish : forall i u sigma own ret K M plan B addr base A op part m t start initial d point es fs cost path,
  retains B addr base A op part m t initial fs point path -> requests fs = requests es -> requests es = cost ->
  through_call i start (table_reply i u) es d ->
  finish_run i u sigma own ret K M plan B addr base A op part t d point ->
  finish_run i u sigma own ret K M (cost ++ fst plan,snd plan) B addr base A op part m start initial.
Proof.
  intros * First Paid SourceCost Source (more & events & h & last & walk & Walk & Bill & Exact & Trace & At).
  exists (es ++ more),(fs ++ events),h,last,(physical_join _ _ _ _ _ path walk).
  split; [eapply read_both; eassumption|]. split; [now apply charges_app|].
  split; [unfold requests in *; now rewrite flat_map_app,SourceCost,Exact|]. split; [|exact At].
  apply keep_course; [eapply course_app; [exact (proj1 Source)|exact (proj1 Trace)]
    |intros [Bad|Bad]; cbn [fst snd] in Bad; destruct (snd (snd plan)); discriminate].
Qed.

Lemma read_finish : forall i u sigma own ret K M plan B addr base A op part m t start initial d point es fs path,
  retains B addr base A op part m t initial fs point path -> requests fs = [] -> requests es = [] ->
  through_call i start (table_reply i u) es d ->
  finish_run i u sigma own ret K M plan B addr base A op part t d point ->
  finish_run i u sigma own ret K M plan B addr base A op part m start initial.
Proof.
  intros * Walk Free Cost Source End.
  destruct plan as [asked result].
  exact (prepend_finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] path
    Walk (eq_trans Free (eq_sym Cost)) Cost Source End).
Qed.

Lemma map_under_constraint : forall p y M q ps g v rs c,
  NativeCxxLogic.below p M -> map_at T_terms ps g (State M p) q ->
  map_at T_terms ps g (State (building p y M v rs 0) c) q.
Proof.
  intros * Low (obj & Read & Rest).
  pose proof (Low _ _ Read) as Early.
  exists obj. split; [cbn [memory]; unfold building,factor_memory;
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia; exact Read|exact Rest].
Qed.

(* Each dereference and increment uses the same donor. Appending only
   replaces the distinct vector at the head of the automatic storage. *)
Lemma finish_rest : forall i u sigma own ret K M p q rhs x y g B (op part : nat) A addr gen donor,
  let ps := enc_terms rhs in let n := List.length ps in
  let base := terms_member q in let stamped_base := stamped g base in
  let F := scale_stack p ret K in let body := finish_body p q in let after := finish_ret p q in
  NativeCxxLogic.below p M -> fetch M q = Some (enc_expression rhs x) ->
  map_at T_terms ps g (State M p) base ->
  table_in B addr gen donor -> rows donor = ps -> rows_fit rhs -> fits_wide x -> fits_wide y ->
  forall todo prefix index h c v rs m,
  let N := building p y M v rs 0 in
  let cmd := turns (List.length todo) (item stamped_base index) (item stamped_base n) body after in
  let start := (sigma,Running cmd F (State N c)) in
  let initial := at_host i sigma own h cmd F in
  rhs = prefix ++ todo -> List.length prefix = index -> NativeCxxLogic.below m B ->
  client_at i initial start ->
  finish_run i u sigma own ret K M (finish_plan (actual i) c rs todo (x+y)) B addr base A op part m start initial.
Proof.
  intros i u sigma own ret K M p q rhs x y g B op part A addr gen donor ps n base stamped_base
    F body after Low Get Map Input Rows Fit X Y.
  assert (Len : n = List.length (cells donor)).
  { unfold n. rewrite <- Rows. apply NativeUnrTableInsert.rows_cells. }
  assert (Size : n = List.length rhs) by (unfold n,ps,enc_terms; now rewrite length_map).
  induction todo as [|[ix z] todo IH]; intros prefix index h c v rs m N cmd start initial
    Split Count Bound At.
  - assert (Stop : cmd = after CNext).
    { unfold cmd. rewrite app_nil_r in Split. replace index with n by congruence.
      exact (proj2 (proj2 (range_stop stamped_base n n 0 body after (RVal VUnit)))). }
    assert (Read : fetch N (constant_field q) = Some (V_wide x)).
    { pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide x) Get eq_refl) as Const.
      pose proof (NativeCxxLogic.fetch_root _ _ _ _ Const Low) as Early.
      change (root (constant_field q) < p) in Early.
      unfold N,building,factor_memory. rewrite !NativeCxxLogic.fetch_there by lia. exact Const. }
    pose proof (running_below _ _ _ _ _ _ _ _ At) as Small.
    assert (Path : passage (actual i) (finish_cost c (x+y)) (Running cmd F (State N c))
      (ends ret K (State M (finish_clock (actual i) c (x+y))) (closing_finish (actual i) c rs (x+y))))
      by (rewrite Stop; exact (end_finish _ _ _ _ _ _ _ _ _ _ _ Small Read X Y)).
    assert (Before : through_call i start (table_reply i u) [] start)
      by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
    destruct (client_progress i start [] u sigma own h cmd F N c ret K
      (State M (finish_clock (actual i) c (x+y))) (closing_finish (actual i) c rs (x+y))
      (finish_cost c (x+y)) Before At Path) as (es & fs & final & Cost & Paid & Walk & Through & Back).
    exists es,fs,final,m,(physical_client _ _ _ Walk). split; [constructor|]. split; [exact (eq_trans Paid (eq_sym Cost))|].
    exact (conj Cost (conj Through Back)).
  - assert (Row : nth_error rhs index = Some (ix,z)).
    { rewrite Split, <- Count, nth_error_app2 by lia. now rewrite Nat.sub_diag. }
    destruct (nth_error (cells donor) index) as [node|] eqn:Here.
    2: { apply nth_error_None in Here. rewrite Split, length_app in Size. cbn [List.length] in Size. lia. }
    set (elt := row_at stamped_base index).
    pose proof (map_under_constraint p y M base ps g v rs c Low Map) as Source.
    pose proof (map_row _ _ _ _ _ index _ _ Source (NativeKernelLinear.nth_terms _ _ _ Row)) as Pair.
    assert (Good : fits_index ix /\ fits_wide z).
    { unfold rows_fit in Fit. apply every_forall in Fit.
      exact (proj1 (Forall_forall _ _) Fit _ (nth_error_In _ _ Row)). }
    set (rem := List.length todo).
    destruct (range_read i u A sigma own h F N c T_terms ps g base B m op part addr gen donor
      index node rem body after Len Source Bound Input Here At)
      as (fs & es & Walk & Defined & FreeF & FreeE & Run & Linked).
    eapply read_finish; [exact (reads_table _ _ _ _ _ _ _ _ _ _ _ Walk (Nat.le_succ_diag_r _))|exact FreeF|exact FreeE|exact Run|].
    set (cont := turn_cont stamped_base index n rem body after).
    set (enter := body elt cont). set (here := (sigma,Running enter F (State N c))).
    assert (Before : through_call i here (table_reply i u) [] here)
      by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
    pose proof (finish_step (actual i) M c p q v rs y elt ix z cont ret K Pair (proj1 Good) (proj2 Good)) as Step.
    cbn [finish_plan]. destruct (pair_error (actual i) c rs z) as [err|] eqn:Result.
    + destruct (client_progress i here [] u sigma own h enter F N c ret K
        (State M (S c)) (Thrown err) (pair_cost c rs z) Before Linked Step)
        as (steps & events & final & Cost & Paid & Path & Through & Back).
      exists steps,events,final,(S m),(physical_client _ _ _ Path). split; [constructor|].
      split; [exact (eq_trans Paid (eq_sym Cost))|exact (conj Cost (conj Through Back))].
    + set (L := building p y M (advance_when z v) (store_pair rs ix z) 0).
      set (f := advance_when z c).
      destruct (client_progress i here [] u sigma own h enter F N c (fun _ => cont CNext) F
        (State L f) (Normal (RVal VUnit)) (pair_cost c rs z) Before Linked Step)
        as (steps & events & nextH & Cost & Paid & Path & Through & Back).
      eapply (prepend_finish _ _ _ _ _ _ _ (finish_plan (actual i) f (store_pair rs ix z) todo (x+y)));
        [exact (no_table _ _ _ _ _ _ _ _ _ _ Path)|exact (eq_trans Paid (eq_sym Cost))|exact Cost|exact Through|].
      pose proof (map_under_constraint p y M base ps g (advance_when z v) (store_pair rs ix z) f Low Map)
        as Stored.
      pose proof (NativeCxxLogic.below_later _ (S m) _ Bound (Nat.le_succ_diag_r _)) as Later.
      destruct (range_continue i u A sigma own nextH F L f T_terms ps g base B (S m)
        op part addr gen donor index node rem body after CNext Len Stored Later Input Here (or_introl eq_refl) Back)
        as (fs' & es' & Again & Safe & NoF & NoE & Continued & Client).
      eapply read_finish; [exact (reads_table _ _ _ _ _ _ _ _ _ _ _ Again (Nat.le_succ_diag_r _))|exact NoF|exact NoE|exact Continued|].
      refine (IH (prefix ++ [(ix,z)]) (S index) nextH f (advance_when z v) (store_pair rs ix z)
        (S (S m)) _ _ (NativeCxxLogic.below_later _ _ _ Later (Nat.le_succ_diag_r _)) Client).
      * now rewrite <- app_assoc.
      * rewrite length_app. cbn. lia.
Qed.

Definition after_reads D m := HStore (client D) (autos D)
  (State (memory (blocks D)) m) (operation D) (asked D).

Definition finish_call i u sigma own h K M p q rhs x arg y ret D addr gen donor keys :=
  let cmd := Invoke 463 [RLoc q;arg] ret in
  let origin := (sigma,Running cmd K (State M p)) in
  let initial := at_host i sigma own h cmd K in
  let plan := finish_plan (actual i) (S (S p)) [] rhs (x+y) in
  let f := fst (snd plan) in let result := snd (snd plan) in
  exists es events final last,
    let target := (sigma,ends ret K (State M f) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    exists path : physical_path initial events finish,
    retains (memory (blocks D)) addr (terms_member q) (autos D) (operation D) (asked D)
      (next (blocks D)) last initial events finish path /\
    requests events = requests es /\ requests es = fst plan /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    charged (actual i) result (requests es) /\ finish_answer (kept_pairs rhs) (x+y) result /\
    natural_table T_terms (after_reads D last) addr gen donor keys /\
    holds_terms (memory (blocks (after_reads D last))) donor rhs.

(* A resident table can be borrowed without allocating a new header. *)
Theorem finish_live : forall i u sigma own h K M p q rhs x arg kind y ret D addr gen donor keys,
  let cmd := Invoke 463 [RLoc q;arg] ret in
  let origin := (sigma,Running cmd K (State M p)) in
  let initial := at_host i sigma own h cmd K in
  fetch M q = Some (enc_expression rhs x) -> NativeCxxLogic.gives M arg (VInt kind y) ->
  natural_table T_terms D addr gen donor keys -> rows donor = enc_terms rhs -> rows_fit rhs ->
  fits_wide x -> fits_wide y -> client_at i initial origin ->
  finish_call i u sigma own h K M p q rhs x arg y ret D addr gen donor keys.
Proof.
  intros * Get Arg Table Rows Fit X Y At.
  pose proof Table as (Order & Key & Input & Indexed & Bound).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  assert (Before : through_call i origin (table_reply i u) [] origin)
    by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
  set (L := building p y M 0 [] 0). set (F := scale_stack p ret K).
  set (turns := finish_range p q (finish_ret p q)). set (c := S (S p)).
  destruct (client_progress i origin [] u sigma own h cmd K M p (fun _ => turns) F
    (State L c) (Normal (RVal VUnit)) [] Before At
    (begin_finish (actual i) M p q rhs x arg kind y ret K Get Arg Y))
    as (prefix & first & h' & Free & FFree & Walk & Pre & Next).
  destruct (receiver_terms _ _ _ _ p Get) as (g & Map).
  pose proof (map_under_constraint p y M (terms_member q) _ g 0 [] c Low Map) as Loaded.
  assert (Len : List.length (enc_terms rhs) = List.length (cells donor))
    by (rewrite <- Rows; apply NativeUnrTableInsert.rows_cells).
  set (B := memory (blocks D)). set (m := next (blocks D)).
  destruct (range_begin i u (autos D) sigma own h' F L c T_terms (enc_terms rhs) g
      (terms_member q) B m (operation D) (asked D) addr gen donor division_scope scale_terms
      (finish_body p q) (finish_ret p q) (proj1 range_marks) Len Loaded Input Next) as
    (fs & es & _ & _ & No & Empty & Through & Begin & a & b & left & right & Split & Host & First & Past & _).
  assert (Run : finish_run i u sigma own ret K M (finish_plan (actual i) c [] rhs (x+y))
    B addr (terms_member q) (autos D) (operation D) (asked D) m origin initial).
  { eapply read_finish; [exact (no_table _ _ _ _ _ _ _ _ _ _ Walk)|exact FFree|exact Free|exact Pre|].
    rewrite Split in No.
    assert (Read : walk NativeUnrBufferEndpoint.point event non_table_step
       (at_host i sigma own h' turns F) [Action Access] a).
    { econstructor; [exact Host|constructor]. }
    eapply read_finish with (t := m) (fs := [Action Access] ++ (left ++ right)).
    - eapply read_both with (t := m).
      + exact (no_table _ _ _ _ _ _ _ _ _ _ Read).
      + eapply read_both; [exact (reads_table _ _ _ _ _ _ _ _ _ _ _ First (Nat.le_refl _))|
          exact (reads_table _ _ _ _ _ _ _ _ _ _ _ Past (Nat.le_refl _))].
    - exact No.
    - exact Empty.
    - exact Through.
    - pose proof (finish_rest i u sigma own ret K M p q rhs x y g B (operation D) (asked D) (autos D) addr gen donor
        Low Get Map Input Rows Fit X Y rhs [] 0 h' c 0 [] m eq_refl eq_refl Bound) as Tail.
      replace (List.length rhs) with (List.length (enc_terms rhs)) in Tail
        by (unfold enc_terms; apply length_map).
      exact (Tail Begin). }
  destruct Run as (trace & events & final & last & path & Kept & Same & Exact & Real & Linked).
  destruct (plan_correct (actual i) rhs (x+y) c []) as [Charge [Outcome _]].
  assert (Live : natural_table T_terms (after_reads D last) addr gen donor keys).
  { split; [exact Order|]. split; [exact Key|]. split; [exact Input|]. split; [exact Indexed|].
    exact (NativeCxxLogic.below_later _ _ _ Bound (retained_clock _ _ _ _ _ _ _ _ _ _ _ _ Kept)). }
  exists trace,events,final,last,path.
  split; [exact Kept|]. split; [exact Same|]. split; [exact Exact|]. split; [exact Real|].
  split; [exact Linked|]. split; [rewrite Exact; exact Charge|].
  exact (conj Outcome (conj Live (held_table _ _ _ _ _ _ Live Rows Fit))).
Qed.

(* For an expression value the held nodes supply a fresh header and
   the same invocation proof preserves it through normal and exceptional exits. *)
Theorem finish_invoked : forall i u sigma own h K M p q rhs x arg kind y ret D donor,
  let cmd := Invoke 463 [RLoc q;arg] ret in
  let origin := (sigma,Running cmd K (State M p)) in
  let initial := at_host i sigma own h cmd K in
  fetch M q = Some (enc_expression rhs x) -> NativeCxxLogic.gives M arg (VInt kind y) ->
  holds_terms (memory (blocks D)) donor rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide x -> fits_wide y -> client_at i initial origin ->
  finish_call i u sigma own h K M p q rhs x arg y ret
    (placed (table_object donor) D) (next (blocks D)) 0 donor (map fst rhs).
Proof.
  intros * Get Arg Held Bound X Y At.
  pose proof Held as (_ & _ & _ & Rows & Fit & _).
  exact (finish_live i u sigma own h K M p q rhs x arg kind y ret _ _ _ _ _ Get Arg
    (local_header _ _ _ Held (unique_terms _ _ _ Held) Bound) Rows Fit X Y At).
Qed.
