(* Builder::value at its common cache store, including the read local
   and the copy or refusal of the actual donor table. *)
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
From CppL Require Import NativeUnrTableSubtractCopy NativeUnrTableBuildBounded.
From CppL Require LinearConsistency NativeUnrTableValueLookup
  NativeUnrTablePathCoverage NativeUnrTableCombination NativeUnrTableSubtractRelease.
From CppL Require Import NativeUnrTableBuildRead NativeUnrTableBuildTogether
  NativeUnrTableValuesReceipt NativeUnrTableValuesClient NativeUnrTableSave
  NativeUnrTableBuildCacheModel NativeUnrTablePathFind.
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

Definition cache_path i policy own origin initial tau ret K N f result :=
  exists es events final,
    let target := (tau,step_finish ret K (State N f) result) in
    let finish := step_client i tau own final ret K result in
    physical_path initial events finish /\ copy_cost (actual i) es events /\
    (forall e, caused (actual i) es e -> caused (actual i) events e) /\
    charged (actual i) result (requests es) /\ charged (actual i) result (requests events) /\
    through_call i origin (table_reply i policy) es target /\ client_at i finish target.

(* Removing locals after the store changes neither request stream. *)
Lemma cache_retire : forall i policy own origin initial tau ret K N f result
    es events h F before M,
  let node := step_client i tau own h before F result in
  let next := (tau,step_finish before F (State M f) result) in
  physical_path initial events node -> copy_cost (actual i) es events ->
  (forall e, caused (actual i) es e -> caused (actual i) events e) ->
  charged (actual i) result (requests es) -> charged (actual i) result (requests events) ->
  through_call i origin (table_reply i policy) es next -> client_at i node next ->
  passage (actual i) [] (snd next) (step_finish ret K (State N f) result) ->
  cache_path i policy own origin initial tau ret K N f result.
Proof.
  intros * Path Copy Cause Paid Charged Run At Exit.
  set (prior := NativeUnrTableCombination.sum_resumed before result).
  set (answer := NativeUnrTableCombination.sum_reply result).
  set (later := NativeUnrTableCombination.sum_resumed ret result).
  assert (Go : next = (tau,ends prior F (State M f) answer)) by (destruct result;reflexivity).
  assert (To : step_finish ret K (State N f) result = ends later K (State N f) answer)
    by (destruct result;reflexivity).
  assert (AtNode : node = response_point (actual i) tau own h prior F answer 0)
    by (destruct result;reflexivity).
  rewrite Go in Run,At,Exit. rewrite AtNode in Path,At. rewrite To in Exit.
  destruct (response_progress i origin es policy tau own h prior F M f answer later K
      (State N f) answer [] Run At Exit)
    as (ns & fs & final & Bill & Same & Rest & Through & Ready).
  pose proof (physical_join _ _ _ _ _ Path (physical_client _ _ _ Rest)) as Walk.
  assert (No : requests (es ++ ns) = requests es)
    by (unfold requests in *;now rewrite flat_map_app,Bill,app_nil_r).
  assert (Free : requests (events ++ fs) = requests events)
    by (unfold requests in *;now rewrite flat_map_app,Same,app_nil_r).
  exists (es ++ ns),(events ++ fs),final.
  split; [destruct result;exact Walk|]. split; [unfold copy_cost;now rewrite No,Free|].
  split.
  { intros e Err. eapply causes_transfer; [exact Free|].
    apply Cause. eapply causes_transfer; [symmetry;exact No|exact Err]. }
  split; [now rewrite No|]. split; [now rewrite Free|].
  split; destruct result; [exact Through|exact Through|exact Ready|exact Ready].
Qed.

Definition saved_frame a M N :=
  NativeKernelLinearMembers.moved a M N /\
  forall field, In field [F_variables_; F_ranges_; F_divisions_; F_fuel_; F_system_] ->
    let p := NativeCxxValue.member (at_cell a) field in fetch N p = fetch M p.

Lemma cache_frame : forall own h saved rs t M a g row rs' t' N g' f full r ds L G budget St,
  NativeKernelLinear.builder_at M a ds L G budget St ->
  values_saved own h saved rs t M (values_field a) g row rs' t' N g' f full r ->
  saved_frame a M N.
Proof.
  intros * Builder Store.
  pose proof (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder) as Refl.
  destruct r as [v|e].
  2: { destruct Store as (_ & _ & _ & -> & _). split; [exact Refl|intros;reflexivity]. }
  destruct Store as (j & [|] & _ & Saved).
  2: { destruct Saved as (_ & _ & _ & -> & _). split; [exact Refl|intros;reflexivity]. }
  destruct Saved as (_ & _ & _ & Put & _).
  split.
  - unfold assign in Put. change (root _) with a in Put.
    destruct (lookup a M) as [cl|] eqn:Here; [|discriminate Put].
    destruct (current _ cl); [|discriminate Put].
    destruct (path_set _ _ _) as [x|] eqn:At; [|discriminate Put].
    injection Put as <-. eexists. reflexivity.
  - intros field Fields p.
    refine (plain_sibling p (values_field a) M true (map_value T_values rs') N eq_refl eq_refl _ Put).
    destruct Fields as [<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
Qed.

Lemma carried_cache : forall E full te ys x v,
  NativeCxxLogic.below (next (blocks full)) (memory (blocks full)) ->
  save_storage E full te ys x (Normal v) ->
  natural_table T_terms (placed (table_object te) full) (next (blocks full)) 0 te (map fst ys) /\
  holds_terms (memory (blocks full)) te ys.
Proof.
  intros * Below (_ & _ & _ & Term & _).
  change (holds_terms (if Nat.eqb (next (blocks full)) (next (blocks full)) then memory (blocks full)
    else (next (blocks full), Cell 0 (table_object te)) ::
      NativeCxxHeapLogic.drop (next (blocks full)) (memory (blocks full))) te ys) in Term.
  rewrite Nat.eqb_refl in Term.
  exact (conj (local_header _ _ _ Term (unique_terms _ _ _ Term) Below) Term).
Qed.

Definition cache_record i a M N ds limits G budget St w s v ys x cq gq t full te r :=
  let B := memory (blocks full) in let m := next (blocks full) in
  saved_frame a M N /\ NativeUnrTableValueLookup.cache_link a N B m cq gq t /\
  save_storage (actual i) full te ys x r /\
  match r with
  | Normal _ =>
      natural_table T_terms (placed (table_object te) full) m 0 te (map fst ys) /\
      holds_terms B te ys /\
      forall e, expr_same ys x e -> LinearConsistency.described St w s v e ->
        Syntax.int_ty_ok w s = true -> fits_wide x ->
        NativeKernelLinear.builder_at N a ds limits G budget (Linear.with_value St w s v e)
  | Thrown _ => N = M
  end.

(* Both the literal and the two polynomial branches reach exactly
   this command with the same local order. *)
Theorem store_after_read : forall i base sigma own h K M a term ty n f key ret d w s v poly tag ys x c
    ds limits G budget St count D b te B m (op part : nat) cq gq t,
  let env := prepared_env a term ty n f key in
  let code := after_read env ret d in let F := expression_stack d K in
  let P := expression_cells M d w s poly tag ys x in
  let origin := (sigma,Running code F (State P c)) in
  let initial := at_host i sigma own h code F in
  NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  NativeUnrTablePathCoverage.cache_room count St -> (Z.of_nat count <= 3 * 2 ^ 63)%Z ->
  NativeKernelLinearValues.key_fits (w,s,v) -> fetch M (at_cell key) = Some (enc_typed w s v) ->
  holds_terms D te ys -> NativeCxxLogic.below b D ->
  NativeUnrTableValueLookup.cache_link a M B m cq gq t -> client_at i initial origin ->
  exists full policy tau N nextc r t',
    NativeUnrTableTurns.outside c nextc base policy /\ c <= nextc /\
    cache_path i policy own origin initial tau ret K N nextc (saved_return ys x r) /\
    cache_record i a M N ds limits G budget St w s v ys x cq gq t' full (term_image m te) r.
Proof.
  intros i base sigma own h K M a term ty n f key ret d w s v poly tag ys x c
    ds limits G budget St count D b te B m op part cq gq t env code F P origin initial
    Below Builder Room Bound Good Key Held Small Link At.
  destruct Link as (Table & Low & rs & Kept & Values).
  destruct (shared_table B m cq gq t rs D b te ys Table Kept Low Held Small)
    as (Joined & Both & Limit & Image & _).
  assert (Older : a < d) by exact (NativeCxxLogic.fetch_root _ _ _ _ Values Below).
  assert (Before : key < d) by exact (NativeCxxLogic.fetch_root _ _ _ _ Key Below).
  assert (Model : NativeKernelLinear.builder_at P a ds limits G budget St).
  { unfold P,expression_cells. apply builder_above; [apply builder_above|];try lia;exact Builder. }
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Obj & _).
  assert (Mp : map_at T_values rs g (State P c) (values_field a)).
  { eexists. split.
    - cbn [memory]. change (root _) with a. unfold P,expression_cells.
      rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. exact Obj.
    - split; [left;reflexivity|]. unfold fetch in Values.
      change (root _) with a in Values. rewrite Obj in Values. exact Values. }
  assert (Slot : fetch P (at_cell key) = Some (enc_typed w s v)).
  { unfold P,expression_cells. rewrite !NativeCxxLogic.fetch_there by (change (root (at_cell key)) with key;lia).
    exact Key. }
  set (cl := Cell 0 (NativeUnrTablePathValue.read_object w s poly)).
  destruct (write_cache_ranked i a ds limits G budget St rs ((d,cl)::M) c (shared_blocks m B D te)
    (m+b) op part cq gq t w s v key (S d) g x (term_image m te) ys tag sigma own h
    ty term (at_cell (S n)) (at_cell f) (at_cell d) (RClass 9%positive)
    (normalized_type (frame_env a term ty n)) (polynomial_type env)
    (fun u => Leave (ret u)) (Automatic d :: K) base count
    Model Room Bound Joined Both Mp Limit Good Slot Image At)
    as (full & physical & policy & es & events & tau & saved & Q & nextc & r & rs' & t' & g' &
        last & Position & _ & Path & Copy & Cause & _ & Fresh & Out & Time & Price & Paid &
        Run & Here & Table' & Kept' & Map' & Store & Storage).
  destruct (returned_head own h saved rs t d cl M a g _ rs' t' Q g' nextc full r
    ltac:(change (a <> d);lia) Store) as (N & -> & Saved).
  exists full,policy,tau,N,nextc,r,t'.
  split; [exact Out|]. split; [exact Time|]. split.
  - refine (cache_retire i policy own origin initial tau ret K N nextc (saved_return ys x r)
      es events last (Automatic d :: K) (fun u => Leave (ret u)) ((d,cl)::N)
      Path Copy Cause Price Paid Run Here _).
    destruct r; [apply pass_leave|apply pass_drop];apply resting.
  - split; [eapply cache_frame;[exact Builder|exact Saved]|]. split.
    { split; [exact Table'|]. split; [exact Fresh|]. exists rs'. split; [exact Kept'|].
      pose proof (map_fetch _ _ _ _ _ Map') as Read.
      cbn [memory] in Read. unfold save_heap in Read.
      rewrite !NativeCxxLogic.fetch_there in Read by (change (root (values_field a)) with a;lia). exact Read. }
    split; [exact Storage|].
    destruct r as [answer|err].
    + destruct (carried_cache _ _ _ _ _ _ Fresh Storage) as [Donor Term].
      split; [exact Donor|]. split; [exact Term|].
      intros e Expr Desc OK Wide.
      refine (builder_after_save own h saved rs t M a g w s v ys x rs' t' N g' nextc full answer
        B ds limits G budget St e
        Builder Values Kept Good Expr _ Wide Desc OK Position Saved).
      exact (proj1 (proj2 (proj2 (proj2 (proj2 Held))))).
    + exact (proj1 (proj2 (proj2 (proj2 Saved)))).
Qed.
