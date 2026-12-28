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
From CppL Require Syntax Linear NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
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
From CppL Require Import NativeUnrTableBuildText NativeUnrTableBuildOwner NativeUnrTableBuildInvocation
  NativeUnrTableBuildNegated NativeUnrTableQueries NativeUnrTableScaleInvocation NativeUnrTableFinishInvocation
  NativeUnrTableRegistrationOwnership NativeUnrTableSubtractRelease.
From CppL Require NativeKernelOrderedTableRemovePure NativeUnrTableRegistrationReads.
From CppL Require Import NativeUnrTableBuildEmpty.
From CppL Require Import NativeUnrTableBuildOperands NativeUnrTableBuildResult.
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

Inductive finished_value (E : platform) : option Z -> ending rv -> Prop :=
| Nonlinear : finished_value E None ub_none
| Built z rs : calculated E z (Normal (successful rs z)) ->
    fits_wide z -> optional_owner E rs z ->
    finished_value E (Some z) (some_expression rs z)
| Failed z part msg a : calculated E part (Normal (diagnostic_value msg)) ->
    msg <> "" -> finished_value E (Some z) (ub_error E a msg)
| Raised z part err : calculated E part (Thrown err) ->
    finished_value E (Some z) (Thrown err).

Definition completed i u sigma own ret K M target initial origin :=
  exists es events final c result,
    let dest := (sigma, ends ret K (State M c) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    physical_path initial events finish /\
    requests events = requests es /\ through_call i origin (table_reply i u) es dest /\
    client_at i finish dest /\ charged (actual i) result (requests es) /\
    finished_value (actual i) target result.


Definition completes i u sigma own ret K M target cmd F N n :=
  let origin := (sigma, Running cmd F (State N n)) in
  forall h, client_at i (at_host i sigma own h cmd F) origin ->
    completed i u sigma own ret K M target (at_host i sigma own h cmd F) origin.

Lemma complete_prefix : forall i u sigma own ret K M target cmd F N n dest G P c,
  reads_to i u sigma own cmd F (State N n) dest G (State P c) ->
  completes i u sigma own ret K M target dest G P c ->
  completes i u sigma own ret K M target cmd F N n.
Proof.
  intros * Prefix Finish h At.
  destruct (Prefix h At) as (es & fs & middle & Walk & No & Free & Through & Reached).
  destruct (Finish middle Reached) as (steps & calls & final & d & result & Path & Cost & Run & Back & Paid & Output).
  exists (es ++ steps),(fs ++ calls),final,d,result.
  split; [eapply physical_join; eassumption|].
  split; [apply charges_app; [now rewrite Free|exact Cost]|].
  split; [|exact (conj Back (conj (paid_tail _ _ _ es _ Paid) Output))].
  apply keep_course; [eapply course_app; [exact (proj1 Through)|exact (proj1 Run)]|
    intros [Bad|Bad]; destruct result; discriminate].
Qed.

Lemma finish_slot : forall i u sigma own ret K M initial origin es events h prior c
    this prim l r lhs rhs x y slot stage z,
  let N := ub_store l r lhs rhs x y M in let env := rhs_env this prim l r in
  let G := local_stack slot (ub_stack l r ret K) in let P := local_slots slot N in
  let k := local_after slot env in
  let at_return := response_point (actual i) sigma own h k G prior 0 in
  let src := (sigma,ends k G (State P c) prior) in
  physical_path initial events at_return -> requests events = requests es ->
  through_call i origin (table_reply i u) es src -> client_at i at_return src ->
  charged (actual i) prior (requests es) -> calculated (actual i) stage prior ->
  (forall rs, prior = Normal (successful rs stage) -> slot <> OppositeSlot /\ stage = z) ->
  completed i u sigma own ret K M (Some z) initial origin.
Proof.
  intros * Path Cost Through Back Paid Calc Last.
  assert (Exit : exists d out req,
    passage (actual i) req (snd src) (ends ret K (State M d) out) /\
    charged (actual i) out (requests es ++ req) /\ finished_value (actual i) (Some z) out).
  { destruct prior as [v|err].
    - destruct (calculation_shape _ _ _ Calc) as [(rs & -> & Fit & Made)|(msg & -> & Nonempty)].
      + destruct (Last _ eq_refl) as (Final & ->).
        exists (S c),(some_expression rs z),[].
        split; [exact (local_success _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final)|].
        split; [intros ? Bad; discriminate|].
        apply Built; [exact Calc|exact Fit|now apply optional_transfer].
      + exists (S (S c)),(ub_error (actual i) (S c) msg),(diagnostic_cost (S c) msg).
        split; [exact (local_error _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nonempty)|].
        split; [|exact (Failed _ _ _ _ _ Calc Nonempty)].
        unfold ub_error. destruct (serve (actual i) (S c) 0 [Text (String.length msg)]) eqn:Serve;
          intros err Bad _; inversion Bad; subst.
        exists (S c),0,[Text (String.length msg)]. split; [apply in_or_app; right; now left|assumption].
    - exists c,(Thrown err),[].
      split; [apply local_throw|]. rewrite app_nil_r. exact (conj Paid (Raised _ _ _ _ Calc)). }
  destruct Exit as (d & result & req & Text & Charge & Output).
  destruct (response_progress i origin es u sigma own h k G P c prior ret K (State M d) result req
    Through Back Text) as (steps & tail & final & No & Free & Walk & Done & Seen).
  exists (es ++ steps),(events ++ tail),final,d,result.
  split; [eapply physical_join; [exact Path|now apply physical_client]|].
  split; [apply charges_app; [exact Cost|now rewrite No]|].
  split; [exact Done|]. split; [exact Seen|]. split; [|exact Output].
  unfold requests in *. now rewrite flat_map_app,No.
Qed.

Lemma finish_subtraction : forall i u sigma own ret K M this prim l r lhs rhs x y slot n q terms z D left H right,
  let N := ub_store l r lhs rhs x y M in let env := rhs_env this prim l r in
  let G := local_stack slot (ub_stack l r ret K) in let P := local_slots slot N in
  slot <> OppositeSlot ->
  fetch P (difference_at l) = Some (enc_expression lhs x) ->
  fetch P q = Some (enc_expression terms z) ->
  holds_terms (memory (blocks D)) left lhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  holds_terms (memory (blocks H)) right terms ->
  NativeCxxLogic.below (next (blocks H)) (memory (blocks H)) -> fits_wide z ->
  completes i u sigma own ret K M (Some (x-z)%Z)
    (Invoke 462 [RLoc (difference_at l);RLoc q] (local_after slot env)) G P n.
Proof.
  intros * Last Fetch Read Held Low Other Bound Fit h At.
  destruct (subtract_invoked i u sigma own h G P n (difference_at l) q lhs terms x z
      (local_after slot env) (loan D left x n) (loan_spot D) left right H
      Fetch Read (loan_shown _ _ _ _) eq_refl Held Low Other Bound Fit At)
    as (ready & es & events & middle & f & prior & Copy & Path & Cost & Through & Back & Paid & Outcome).
  exact (finish_slot i u sigma own ret K M _ _ es events middle prior f
    this prim l r lhs rhs x y slot (x-z) (x-z) Path Cost Through Back Paid
    (Subtracted _ _ _ _ _ _ _ _ _ Copy Outcome)
    (fun _ _ => conj Last eq_refl)).
Qed.

Lemma finish_product : forall i u sigma own ret K M this prim l r lhs rhs x y a p n terms z factor D donor,
  let N := ub_store l r lhs rhs x y M in let env := rhs_env this prim l r in
  let F := Automatic a :: ub_stack l r ret K in let P := varying_store a (Some p) N in
  fetch P p = Some (enc_expression terms z) ->
  holds_terms (memory (blocks D)) donor terms ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide z -> fits_wide factor ->
  completes i u sigma own ret K M (Some (z*factor)%Z)
    (Invoke 454 [RLoc p;RVal (V_wide factor)] (product_cont env a)) F P n.
Proof.
  intros * Fetch Held Low Fit Wide h At.
  destruct (scaled_invoked i u sigma own h F P n p terms z (RVal (V_wide factor))
    (KI 128) factor (product_cont env a) D donor Fetch eq_refl Held Low Fit Wide At)
    as (es & events & middle & c & prior & full & t & keys & rs & Path & Cost &
       Through & Back & Paid & Table & Rows & Answer & End).
  assert (Last : ProductSlot a p <> OppositeSlot) by discriminate.
  exact (finish_slot i u sigma own ret K M _ _ es events middle prior c
    this prim l r lhs rhs x y (ProductSlot a p) (z*factor) (z*factor)
    Path Cost Through Back Paid (Scaled _ _ D _ _ _ _ _ Table Rows Answer End)
    (fun _ _ => conj Last eq_refl)).
Qed.

Lemma finish_addition : forall i u sigma own ret K M this prim l r lhs rhs x y a D left H right,
  let N := ub_store l r lhs rhs x y M in let env := rhs_env this prim l r in
  let F := ub_stack l r ret K in
  l < r ->
  holds_terms (memory (blocks D)) left lhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  holds_terms (memory (blocks H)) right rhs ->
  NativeCxxLogic.below (next (blocks H)) (memory (blocks H)) -> fits_wide y ->
  completes i u sigma own ret K M (Some (x+y)%Z)
    (Invoke 461 [RLoc (difference_at r)] (opposite_cont env)) F N a.
Proof.
  intros * Early Held Low Other Bound Fit h At.
  pose proof (ub_right M l r lhs rhs x y) as Fetch.
  destruct (negated_invoked i u sigma own h F N a (difference_at r) rhs y
    (opposite_cont env) H right Fetch Other Bound Fit At)
    as (es & events & middle & c & prior & full & t & keys & rs & Path & Cost &
       Through & Back & Paid & Table & Rows & Answer & End).
  pose proof (Scaled _ _ H _ _ _ _ _ Table Rows Answer End) as Calc.
  destruct prior as [v|err].
  2: exact (finish_slot i u sigma own ret K M _ _ es events middle (Thrown err) c
       this prim l r lhs rhs x y OppositeSlot (-y) (x+y)
       Path Cost Through Back Paid Calc ltac:(intros ? Bad; discriminate Bad)).
  destruct (calculation_shape _ _ _ Calc) as [(zs & -> & Wide & Made)|(msg & -> & Nonempty)].
  2: exact (finish_slot i u sigma own ret K M _ _ es events middle (Normal (diagnostic_value msg)) c
       this prim l r lhs rhs x y OppositeSlot (-y) (x+y)
       Path Cost Through Back Paid Calc ltac:(intros ? Bad; discriminate Bad)).
  destruct Made as (A & q & tree & ns & Present & Terms & Delivered).
  pose proof (install_difference _ _ _ _ _ _ _ Present Delivered) as (Put & Stored & Small).
  assert (Fresh : r < c).
  { exact (NativeCxxLogic.fetch_root _ _ _ _ Fetch (running_below i sigma own middle
      (opposite_cont env (successful zs (-y))) F N c Back)). }
  assert (Next : completes i u sigma own ret K M (Some (x+y)%Z)
      (opposite_cont env (successful zs (-y))) F N c).
  { eapply complete_prefix.
    - apply reads_client. exact (sum_operands (actual i) M this prim l r lhs rhs x y F c zs (-y) Early Fresh).
    - replace (x+y)%Z with (x - -y)%Z by lia.
      eapply (finish_subtraction i u sigma own ret K M this prim l r lhs rhs x y
        (SumSlot c zs (-y)) (S (S c)) (difference_at c) zs (-y) D left (shed_header q A) tree).
      + discriminate.
      + cbn [local_slots]. unfold held_sub. rewrite NativeCxxLogic.fetch_there;
          [apply ub_left; lia|change (l<>c); lia].
      + cbn [local_slots]. unfold held_sub,difference_at,fetch.
        cbn [root extend at_cell]. rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity.
      + exact Held.
      + exact Low.
      + exact Stored.
      + exact Small.
      + exact Wide. }
  destruct (Next middle Back)
     as (steps & tail & final & f & result & Exit & Same & Last & Linked & Paid' & Done).
  exists (es ++ steps),(events ++ tail),final,f,result.
  split; [eapply physical_join; eassumption|]. split; [now apply charges_app|].
  split; [|exact (conj Linked (conj (paid_tail _ _ _ es _ Paid') Done))].
  apply keep_course; [eapply course_app; [exact (proj1 Through)|exact (proj1 Last)]|
      intros [Bad|Bad]; destruct result; discriminate].
Qed.

Definition product_constant (lhs rhs : list (nat * Z)) (x y : Z) :=
  if Nat.eqb (List.length lhs) 0 || Nat.eqb (List.length rhs) 0 then Some (x*y)%Z else None.
Lemma finish_multiplication : forall i u sigma own ret K M this prim l r lhs rhs x y a D left H right,
  let N := ub_store l r lhs rhs x y M in let env := rhs_env this prim l r in
  let F := ub_stack l r ret K in
  l < r -> r < a ->
  holds_terms (memory (blocks D)) left lhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  holds_terms (memory (blocks H)) right rhs ->
  NativeCxxLogic.below (next (blocks H)) (memory (blocks H)) ->
  fits_wide x -> fits_wide y ->
  completes i u sigma own ret K M (product_constant lhs rhs x y)
    (Begin (VPtr (varying_choice l r lhs rhs)) (from_varying env)) F N a.
Proof.
  intros * Early Fresh Held Low Other Bound X Y.
  pose proof (product_operands i u sigma own M this prim l r lhs rhs x y F a D left) as Pass.
  unfold product_constant,varying_choice.
  destruct (Nat.eqb (List.length lhs) 0).
  - rewrite Z.mul_comm. eapply complete_prefix.
    + exact (Pass (difference_at r) Early Fresh Held Low X Y).
    + apply (finish_product i u sigma own ret K M this prim l r lhs rhs x y a
          (difference_at r) (S (S a)) rhs y x H right); try assumption.
      unfold varying_store. rewrite NativeCxxLogic.fetch_there; [apply ub_right|change (r<>a); lia].
  - destruct (Nat.eqb (List.length rhs) 0).
    + eapply complete_prefix.
      * exact (Pass (difference_at l) Early Fresh Held Low X Y).
      * apply (finish_product i u sigma own ret K M this prim l r lhs rhs x y a
          (difference_at l) (S (S a)) lhs x y D left); try assumption.
        unfold varying_store. rewrite NativeCxxLogic.fetch_there; [apply ub_left; lia|change (l<>a); lia].
    + set (cmd := Begin (VPtr None) (from_varying env)).
      set (origin := (sigma,Running cmd F (State N a))).
      intros h At.
      assert (Before : through_call i origin (table_reply i u) [] origin)
        by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
      destruct (client_progress i origin [] u sigma own h cmd F N a ret K (State M (S a)) ub_none []
        Before At (varying_none _ _ _ _ _ _ _ _ _ _ _ _ _))
        as (es & events & final & No & Free & Walk & Through & Back).
      exists es,events,final,(S a),ub_none.
      split; [now apply physical_client|]. split; [now rewrite No|]. split; [exact Through|].
      split; [exact Back|]. split; [intros ? Bad; discriminate|apply Nonlinear].
Qed.

Definition operation_constant (o : Syntax.op) lhs rhs x y :=
  match o with
  | Syntax.AddFits => Some (x+y)%Z
  | Syntax.SubFits => Some (x-y)%Z
  | _ => product_constant lhs rhs x y
  end.

Lemma unbounded_operands : forall i u sigma own ret K M this prim l r lhs rhs x y o D left H right,
  let N := ub_store l r lhs rhs x y M in let F := ub_stack l r ret K in
  l < r -> Linear.is_fits o = true ->
  fetch N (NativeCxxValue.member prim F_op) = Some (VEnum E_PrimOp (Z.of_nat (op_number o))) ->
  holds_terms (memory (blocks D)) left lhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  holds_terms (memory (blocks H)) right rhs ->
  NativeCxxLogic.below (next (blocks H)) (memory (blocks H)) ->
  fits_wide x -> fits_wide y ->
  completes i u sigma own ret K M (operation_constant o lhs rhs x y)
    (ub_run this prim l r) F N (S r).
Proof.
  intros * Early Op Read Held Low Other Bound X Y.
  destruct o; try discriminate Op.
  - eapply complete_prefix.
    + apply reads_client. exact (opposite_operands (actual i) M this prim l r lhs rhs x y F (S r) Read).
    + exact (finish_addition i u sigma own ret K M this prim l r lhs rhs x y (S r) D left H right
        Early Held Low Other Bound Y).
  - eapply complete_prefix.
    + apply reads_client. exact (difference_operands (actual i) M this prim l r lhs rhs x y F (S r)
        (Nat.lt_neq _ _ Early) Read).
    + apply (finish_subtraction i u sigma own ret K M this prim l r lhs rhs x y DifferenceSlot
        (S (S r)) (difference_at r) rhs y D left H right); try assumption.
      * discriminate.
      * apply ub_left. lia.
      * apply ub_right.
  - eapply complete_prefix.
    + exact (varying_selected i u sigma own M this prim l r lhs rhs x y F (S r) D left H right
        (Nat.lt_neq _ _ Early) Read Held Low Other Bound).
    + exact (finish_multiplication i u sigma own ret K M this prim l r lhs rhs x y (S r) D left H right
        Early (Nat.lt_succ_diag_r r) Held Low Other Bound X Y).
Qed.

(* The post-state of the second Builder::value keeps the first result
   on the stack. Freshness for both the operand and primitive follows
   from the live client state. *)
Theorem unbounded_from_values : forall i u sigma own ret K M this prim l r lhs rhs x y o D left H right,
  Linear.is_fits o = true ->
  fetch (held_sub l lhs x M) (NativeCxxValue.member prim F_op) =
    Some (VEnum E_PrimOp (Z.of_nat (op_number o))) ->
  holds_terms (memory (blocks D)) left lhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  holds_terms (memory (blocks H)) right rhs ->
  NativeCxxLogic.below (next (blocks H)) (memory (blocks H)) ->
  fits_wide x -> fits_wide y ->
  completes i u sigma own ret K M (operation_constant o lhs rhs x y)
    (from_rhs this prim l (successful rhs y)) (result_stack l ret K) (held_sub l lhs x M) r.
Proof.
  intros * Op Read Held Low Other Bound X Y h At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Early : l < r).
  { exact (NativeCxxLogic.fetch_root _ _ _ _ (NativeCxxLogic.fetch_here _ _ _ [] _) Below). }
  assert (New : fetch (ub_store l r lhs rhs x y M) (NativeCxxValue.member prim F_op) =
         Some (VEnum E_PrimOp (Z.of_nat (op_number o)))).
  { unfold ub_store,held_sub. rewrite NativeCxxLogic.fetch_there; [exact Read|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Read Below)). }
  exact (complete_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (reads_client i u sigma own _ _ _ _ _ _ (rhs_returned (actual i) M this prim l r lhs rhs x y ret K))
    (unbounded_operands i u sigma own ret K M this prim l r lhs rhs x y o D left H right
      Early Op New Held Low Other Bound X Y) h At).
Qed.
