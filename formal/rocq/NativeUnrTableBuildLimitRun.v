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
From CppL Require Semantics.
From CppL Require Import NativeUnrTableBuildConstrain NativeUnrTableBuildNegated
  NativeUnrTableScaleInvocation NativeUnrTableScaleTurn.
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableBuildLimitText.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation pushed_frame := NativeKernelLinearRanges.scope_object.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Abbreviation sleeping a M n := (memory (frame_at a M n false)).


Definition limit_reply (r : ending rv) :=
  match r with
  | Normal v => v = accepted VUnit \/
       exists msg, v = rejected (NativeKernelSubtractDiagnostic.malformed msg) /\
         (msg = constant_message \/ msg = overflow_text)
  | Thrown _ => True
  end.

Definition written_limit g cs rows z gen ys :=
  fits_wide z /\ fits_size (S (List.length cs)) /\
  gen = S g /\ ys = cs ++ [constraint_value rows z].

Definition upper_written g cs rhs x w s :=
  written_limit g cs (kept_pairs rhs) (x + high_amount w s).

Definition bounds_written g cs rhs x w s rows z gen ys :=
  let v := (z + Semantics.min_int w s)%Z in
  let with_low := cs ++ [constraint_value (kept_pairs rows) v] in
  rows_fit rows /\ LinearCanonical.increasing rows /\
  written_limit g cs (kept_pairs rows) v (S g) with_low /\
  upper_written (S g) with_low rhs x w s gen ys.

Definition limit_state a M H (P : nat -> list value -> Prop) N (r : ending rv) :=
  exists g cs, N = update a (Cell g (around H cs)) M /\
    (r = Normal (accepted VUnit) -> P g cs).

Lemma failed_limit : forall a M H g cs P r,
  lookup a M = Some (Cell g (around H cs)) ->
  r <> Normal (accepted VUnit) -> limit_state a M H P M r.
Proof.
  intros * Get Bad. exists g,cs. split; [symmetry;now apply NativeCxxFrames.update_self|].
  intro Eq;contradiction.
Qed.

Definition limit_complete i u sigma own ret K a M H P origin initial :=
  exists N f r es events final,
    let target := (sigma,ends ret K (State N f) r) in
    let finish := response_point (actual i) sigma own final ret K r 0 in
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    charged (actual i) r (requests es) /\ limit_reply r /\
    limit_state a M H P N r.

Lemma attach_limit : forall i u sigma own ret K a M H P origin initial middle point es events,
  physical_path initial events point -> requests events = requests es ->
  through_call i origin (table_reply i u) es middle ->
  limit_complete i u sigma own ret K a M H P middle point ->
  limit_complete i u sigma own ret K a M H P origin initial.
Proof.
  intros * Path Cost Run (N & f & r & ns & fs & final & Rest & Same & Through & Ready & Paid & Result).
  exists N,f,r,(es ++ ns),(events ++ fs),final.
  split; [eapply physical_join; eassumption|].
  split; [unfold requests in *;now rewrite !flat_map_app,Cost,Same|].
  split.
  { apply keep_course; [eapply course_app; [exact (proj1 Run)|exact (proj1 Through)]|].
    destruct r;intros [Bad|Bad];discriminate Bad. }
  split; [exact Ready|]. split; [now apply paid_tail|exact Result].
Qed.

Lemma finish_limit : forall i u sigma own ret K a M H P origin initial es events h k F L c r
    N f result price,
  let node := response_point (actual i) sigma own h k F r 0 in
  let next := (sigma,ends k F (State L c) r) in
  physical_path initial events node -> requests events = requests es ->
  through_call i origin (table_reply i u) es next -> client_at i node next ->
  passage (actual i) price (snd next) (ends ret K (State N f) result) ->
  charged (actual i) result (requests es ++ price) -> limit_reply result ->
  limit_state a M H P N result ->
  limit_complete i u sigma own ret K a M H P origin initial.
Proof.
  intros * Path Cost Run At Step Paid Shape End.
  destruct (response_progress i origin es u sigma own h k F L c r ret K (State N f) result price
     Run At Step) as (ns & fs & final & Price & Same & Rest & Through & Ready).
  exists N,f,result,(es ++ ns),(events ++ fs),final.
  split; [eapply physical_join; [exact Path|now apply physical_client]|].
  split; [unfold requests in *;now rewrite !flat_map_app,Cost,Price,Same|].
  split; [exact Through|]. split; [exact Ready|]. split; [|exact (conj Shape End)].
  unfold requests in *. now rewrite flat_map_app,Price.
Qed.

Lemma constraint_effect : forall a M g H cs rows z N result,
  lookup a M = Some (Cell g (around H cs)) ->
  constraint_recorded a M g H cs rows z N result ->
  constraint_outcome result /\ limit_state a M H (written_limit g cs rows z) N result.
Proof.
  intros * Get Record.
  destruct result.
  - destruct Record as [[-> [Wide [Size ->]]]|[-> ->]].
    + split; [now left|]. do 2 eexists. split; [reflexivity|]. intro _Done.
      exact (conj Wide (conj Size (conj eq_refl eq_refl))).
    + split; [now right|]. eapply failed_limit; [exact Get|discriminate].
  - change (N = M) in Record. subst N. split; [exact I|].
    eapply failed_limit; [exact Get|discriminate].
Qed.

Lemma limit_upper_run : forall i u sigma own h K M a p ty d rows z w s c H g cs x rhs ret D donor,
  let N := held_sub d rows z M in
  let code := lower_entry a p ty d (accepted VUnit) in
  let initial := at_host i sigma own h code (result_stack d ret K) in
  let origin := (sigma,Running code (result_stack d ret K) (State N c)) in
  NativeCxxLogic.below d M -> d < c -> lookup a M = Some (Cell g (around H cs)) ->
  fetch M p = Some (enc_expression rhs x) -> fetch M ty = Some (type_value w s) ->
  NativeKernelLinear.machine_width w -> holds_terms (memory (blocks D)) donor rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide x -> client_at i initial origin ->
  limit_complete i u sigma own ret K a M H (upper_written g cs rhs x w s) origin initial.
Proof.
  intros * Below Dlt Old Read Ty Width Held Small Fit At.
  pose proof (Below _ _ Old) as Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Below).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Below).
  pose proof (NativeKernelLinearConstraints.bounds_wide _ s Width).
  set (P := limit_frame c d w s rows z M).
  assert (Safe : fits_wide (high_amount w s)) by (unfold fits_wide, high_amount;lia).
  assert (Seen : lookup a P = Some (Cell g (around H cs))).
  { unfold P,limit_frame,upper_frame,factor_memory,held_sub.
    now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
  assert (Get : fetch P p = Some (enc_expression rhs x)).
  { unfold P,limit_frame,upper_frame,factor_memory,held_sub.
    now rewrite !NativeCxxLogic.fetch_there by lia. }
  assert (Current : lookup a N = Some (Cell g (around H cs)))
    by (unfold N,held_sub; now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia).
  assert (TypeRead : fetch N ty = Some (type_value w s))
    by (unfold N,held_sub; now rewrite NativeCxxLogic.fetch_there by lia).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (reads_client i u sigma own _ _ _ _ _ _
     (limit_higher (actual i) N c a p ty d w s (result_stack d ret K) H g cs Low Current TypeRead Width) h At)
    as (pre & out & start & First & No & Free & Trace & Link).
  refine (attach_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ First (eq_trans Free (eq_sym No)) Trace _).
  destruct (constrain_invoked i u sigma own start (limit_stack c d ret K) P (upper_clock c)
    a p rhs x (RVal (V_wide (high_amount w s))) (high_amount w s) high_entry D donor g H cs
    Seen Get eq_refl Held Small Fit Safe Link)
   as (L & f & result & es & events & last & Path & Cost & Through & Ready & Paid & Later & Outcome).
  destruct (constraint_effect _ _ _ _ _ _ _ _ _ Seen Outcome) as [Bound (gen & list & -> & Exact)].
  unfold P,limit_frame,upper_frame,factor_memory,held_sub in Through,Ready.
  rewrite !NativeUnrTableTree.update_cons_ne in Through,Ready by lia.
  refine (finish_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Cost Through Ready
     (limit_return (actual i) (update a (Cell gen (around H list)) M) f c d w s rows z ret K result Bound)
       _ _ _).
  - now rewrite app_nil_r.
  - destruct result; [destruct Bound as [->| ->]; [now left|right;exists constant_message;now split;[|left]]|exact I].
  - exists gen,list. exact (conj eq_refl Exact).
Qed.
Lemma limit_updated : forall i u sigma own ret K a M H (P : nat -> list value -> Prop) origin initial g cs Q,
  limit_complete i u sigma own ret K a (update a (Cell g (around H cs)) M) H Q origin initial ->
  (forall gen ys, Q gen ys -> P gen ys) ->
  limit_complete i u sigma own ret K a M H P origin initial.
Proof.
  intros * (N & f & r & es & events & final & Path & Same & Through & Ready & Paid & Reply & b & xs & Eq & End) Extend.
  rewrite NativeCxxHeapLogic.update_update in Eq.
  exists N,f,r,es,events,final. split; [exact Path|]. split; [exact Same|].
  split; [exact Through|]. split; [exact Ready|]. split; [exact Paid|].
  split; [exact Reply|]. exists b,xs. split; [exact Eq|]. intro Suc. now apply Extend,End.
Qed.

Lemma limit_lower_run : forall i u sigma own h K M a p ty d rows z w s H g cs x rhs ret D donor R t,
  let code := below_entry a p ty (successful rows z) in
  let initial := at_host i sigma own h code (Caller ret::K) in
  let origin := (sigma,Running code (Caller ret::K) (State M d)) in
  lookup a M = Some (Cell g (around H cs)) ->
  fetch M p = Some (enc_expression rhs x) -> root p <> a ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  NativeKernelLinear.machine_width w -> holds_terms (memory (blocks D)) donor rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  holds_terms (memory (blocks R)) t rows -> NativeCxxLogic.below (next (blocks R)) (memory (blocks R)) ->
  fits_wide x -> fits_wide z -> client_at i initial origin ->
  limit_complete i u sigma own ret K a M H (bounds_written g cs rhs x w s rows z) origin initial.
Proof.
  intros * Old Read Away Ty Other Width Held Small Negative NegSmall Fit ZOK At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  pose proof (Below _ _ Old) as Early.
  pose proof (NativeKernelLinearConstraints.bounds_wide _ s Width).
  set (P := held_sub d rows z M).
  assert (Safe : fits_wide (Semantics.min_int w s)) by (unfold fits_wide;lia).
  assert (Seen : lookup a P = Some (Cell g (around H cs)))
    by (unfold P,held_sub;now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia).
  assert (Get : fetch P (difference_at d) = Some (enc_expression rows z)).
  { unfold P,held_sub,fetch,difference_at. cbn [root extend at_cell].
    rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  destruct (reads_client i u sigma own _ _ _ _ _ _
     (limit_lower (actual i) M d a p ty w s rows z ret K H g cs Below Old Ty Width) h At)
    as (pre & out & start & First & No & Free & Trace & Link).
  refine (attach_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ First (eq_trans Free (eq_sym No)) Trace _).
  destruct (constrain_invoked i u sigma own start (result_stack d ret K) P (S (S d)) a (difference_at d)
    rows z (RVal (V_wide (Semantics.min_int w s))) (Semantics.min_int w s) (lower_entry a p ty d)
    R t g H cs Seen Get eq_refl Negative NegSmall ZOK Safe Link)
   as (L & c & result & es & events & last & Path & Cost & Through & Ready & Paid & Later & Outcome).
  destruct result as [v|err].
  - destruct Outcome as [[-> [LowerFit [LowerSize ->]]]|[-> ->]].
    + refine (attach_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Cost Through _).
      unfold P,held_sub in Ready |- *. rewrite NativeUnrTableTree.update_cons_ne in Ready |- * by lia.
      set (v := (z + Semantics.min_int w s)%Z).
      set (low := cs ++ [constraint_value (kept_pairs rows) v]).
      refine (limit_updated _ _ _ _ _ _ _ _ _ _ _ _ (S g) low _
        (limit_upper_run _ _ _ _ _ _ _ a p ty d rows z w s c H (S g) low x rhs ret D donor
         _ _ _ _ _ _ _ _ _ Ready) _).
      * exact (NativeCxxHeapLogic.below_update _ _ _ _ Below).
      * lia.
      * exact (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Old).
      * unfold fetch. now rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
      * unfold fetch. now rewrite NativeCxxHeapLogic.lookup_update_other by exact Other.
      * exact Width.
      * exact Held.
      * exact Small.
      * exact Fit.
      * intros gen ys High. destruct Negative as (_ & _ & _ & _ & FitNeg & IncNeg).
        exact (conj FitNeg (conj IncNeg (conj
          (conj LowerFit (conj LowerSize (conj eq_refl eq_refl))) High))).
    + refine (finish_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M (S c)
          (Normal (rejected (NativeKernelSubtractDiagnostic.malformed constant_message))) []
          Path Cost Through Ready (limit_low_error _ _ _ _ _ _ _ _ _ _ _) _ _ (failed_limit _ _ _ _ _ _ _ Old _)).
      * now rewrite app_nil_r.
      * right. exists constant_message. split; [reflexivity|now left].
      * discriminate.
  - change (L = P) in Outcome. subst L.
    refine (finish_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M c (Thrown err) []
      Path Cost Through Ready _ _ I (failed_limit _ _ _ _ _ _ _ Old _)).
    + apply pass_drop. refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _));
        [exact I|intros;reflexivity].
    + now rewrite app_nil_r.
    + discriminate.
Qed.

(* This is the general expression call in the finite arm of #440.
   The machine type is determined by the caller's unbounded test. *)
Theorem limit_invoked : forall i u sigma own h K M a p ty n w s H g cs x rhs ret D donor,
  let code := limit_call a p ty ret in
  let initial := at_host i sigma own h code K in let origin := (sigma,Running code K (State M n)) in
  lookup a M = Some (Cell g (around H cs)) ->
  fetch M p = Some (enc_expression rhs x) -> root p <> a ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  Syntax.int_ok w = true -> holds_terms (memory (blocks D)) donor rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide x -> client_at i initial origin ->
  limit_complete i u sigma own ret K a M H (bounds_written g cs rhs x w s (scaled_rows rhs (-1)) (-x)) origin initial.
Proof.
  intros * Old Read Away Ty Other Width Held Small Fit At.
  destruct w as [|w]; [discriminate Width|].
  assert (OK : Syntax.int_ty_ok (S w) s = true) by (unfold Syntax.int_ty_ok;now rewrite Width).
  pose proof (NativeKernelLinearConstraints.type_machine _ _ OK (Nat.neq_succ_0 _)) as Size.
  destruct (reads_client i u sigma own _ _ _ _ _ _
     (limit_start (actual i) M n a p ty w s rhs x ret K Read Ty OK) h At)
    as (pre & out & start & First & No & Free & Trace & Link).
  refine (attach_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ First (eq_trans Free (eq_sym No)) Trace _).
  destruct (negated_invoked_rows i u sigma own start (Caller ret::K) M n p rhs x (below_entry a p ty)
    D donor Read Held Small Fit Link)
   as (es & events & last & d & result & full & tree & keys & rows &
        Path & Cost & Through & Ready & Paid & Table & Neg & Outcome & Exit & Exact).
  destruct result as [v|err].
  - assert (Cases : (fits_wide (-x) /\ v = successful rows (-x)) \/
       exists msg, v = diagnostic_value msg /\ (msg = constant_message \/ msg = overflow_text)).
    { destruct Outcome as [Done|[->|[_ ->]]].
      - now left.
      - right. exists overflow_text. split; [reflexivity|now right].
      - right. exists constant_message. split; [reflexivity|now left]. }
    destruct Cases as [[Wide ->]|(msg & -> & Kind)].
    + refine (attach_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Cost Through _).
      specialize (Exact eq_refl). subst rows.
      exact (limit_lower_run i u sigma own last K M a p ty d (scaled_rows rhs (-1)) (-x) (S w) s H g cs x rhs ret
        D donor full tree Old Read Away Ty Other Size Held Small Neg
        (proj2 (proj2 (proj2 (proj2 Table)))) Fit Wide Ready).
    + assert (Nonempty : msg <> "") by (destruct Kind as [->| ->];discriminate).
      refine (finish_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M (S (S d)) _ _
        Path Cost Through Ready (limit_neg_error _ _ _ _ _ _ _ _ _ Nonempty) _ _ (failed_limit _ _ _ _ _ _ _ Old _)).
      * unfold constraint_failure. destruct (serve (actual i) (S d) 0 _) eqn:Failed.
        -- intros ex Bad _. injection Bad as <-. do 3 eexists.
           split; [apply in_or_app;right;now left|exact Failed].
        -- intros ex Bad. discriminate Bad.
      * unfold constraint_failure. destruct (serve (actual i) (S d) 0 _); [exact I|].
        right. exists msg. now split.
      * unfold constraint_failure. destruct (serve (actual i) (S d) 0 _);discriminate.
  - refine (finish_limit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M d (Thrown err) []
      Path Cost Through Ready _ _ I (failed_limit _ _ _ _ _ _ _ Old _)).
    + refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros;reflexivity].
    + now rewrite app_nil_r.
    + discriminate.
Qed.

(* Apply the existing canonical-expression proof to exactly the rows
   written by the physical iteration.  The successful append supplies
   both machine bounds needed to restore the builder invariant. *)
Lemma limit_cons : forall ds L G M a r St H g cs rhs x e y gen ys,
  NativeKernelLinear.builder_at M a ds L G r St -> lookup a M = Some (Cell g (around H cs)) ->
  expr_equiv rhs x e -> rows_fit rhs ->
  written_limit g cs (kept_pairs rhs) (x+y)%Z gen ys ->
  NativeKernelLinear.builder_at (update a (Cell gen (around H ys)) M) a ds L G r (Linear.constrain St e y).
Proof.
  intros * Model Old Expr Rows (Wide & Size & _ & ->).
  pose proof (NativeKernelLinearConstraints.equiv_finish _ _ _ y Expr) as Same.
  pose proof (NativeKernelLinear.canonical_fits _ _ (proj1 Expr) Rows Wide) as Fit.
  rewrite Same in Fit.
  destruct (NativeKernelLinearConstraints.builder_at_cons ds L G _ _ _ _ _ Model Fit)
    as (b & pc & pl & lv & vs & vt & xt & dt & rt & Read & Put).
  destruct H as [ctx locals limits fuel variables st bt].
  rewrite Old in Read. unfold enc_builder,enc_system,around in Read.
  cbn [saved_context saved_locals saved_limits saved_fuel saved_variables system_tail builder_tail] in Read.
  injection Read as -> -> -> -> -> -> -> -> ->.
  rewrite !map_length in Size. specialize (Put gen Size).
  rewrite NativeKernelLinearConstraints.enc_builder_cons in Put.
  unfold constraint_value,kept_pairs. rewrite Same. exact Put.
Qed.

Lemma limit_model : forall ds L G M a r St H g cs rhs x e w s gen ys,
  NativeKernelLinear.builder_at M a ds L G r St -> lookup a M = Some (Cell g (around H cs)) ->
  expr_equiv rhs x e -> rows_fit rhs -> Syntax.int_ok w = true ->
  bounds_written g cs rhs x w s (scaled_rows rhs (-1)) (-x) gen ys ->
  NativeKernelLinear.builder_at (update a (Cell gen (around H ys)) M) a ds L G r (Linear.bound St e w s).
Proof.
  intros * Model Old Expr Rows Width (Fit & _ & Low & High).
  pose proof (NativeKernelLinearConstraints.equiv_negated _ _ _ Expr) as Neg.
  replace (x * -1)%Z with (-x)%Z in Neg by lia.
  pose proof (limit_cons _ _ _ _ _ _ _ _ _ _ _ _ _ (Semantics.min_int w s) _ _ Model Old Neg Fit Low) as Lower.
  pose proof (limit_cons _ _ _ _ _ _ _ _ _ _ _ _ _ (high_amount w s) _ _ Lower
    (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Old) Expr Rows High) as Upper.
  rewrite NativeCxxHeapLogic.update_update in Upper.
  replace (high_amount w s) with (- Semantics.max_int w s)%Z in Upper by (unfold high_amount;lia).
  destruct w; [discriminate Width|exact Upper].
Qed.
