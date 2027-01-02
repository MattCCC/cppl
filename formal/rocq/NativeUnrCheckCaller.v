(* The first call whose body can touch an ordered table must enter
   the arithmetic subsystem from the source check. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeKernelSourceDispatch NativeKernelProgram
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrAdaptive NativeUnrBufferJoin NativeUnrBufferDefinitions NativeUnrBufferUnwind NativeUnrBufferVisible.
From CppL Require NativeUnrSource NativeUnrMarks NativeUnrRun NativeUnrCalls NativeUnrBufferReview
  NativeUnrBufferWholeUses NativeUnrTableSorted NativeUnrTablePickedHost.
From CppL Require Import NativeUnrBufferMachine NativeUnrBufferHost NativeUnrBufferSource NativeUnrBufferCalls NativeUnrKernelMembers.
From CppL Require NativeUnrTableAlive NativeUnrBufferClosed NativeUnrBufferExecution.
From CppL Require NativeUnrBufferEndpoint NativeUnrBufferSteps NativeUnrBufferReturn.
From CppL Require NativeUnrBufferSimple NativeUnrOpaque NativeUnrRunWithin NativeUnrCheckDispatch NativeUnrTableBuildSystemCall.
From CppL Require Import NativeKernelEncoding NativeUnrDefinitionLoads.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation enter := (NativeUnrHost.entered NativeKernelSourceDispatch.captured).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Module B := NativeUnrBufferEndpoint.
Module Frame := NativeUnrBufferReturn.
Local Abbreviation index := NativeUnrBufferReview.entry_number.
Local Opaque kernel_names kernel_layout kernel_tables kernel_functions.

Definition boundary j :=
  NativeUnrMarks.mark_at marks j = None /\ (index j = 465%positive \/ index j = 318%positive).
Definition arithmetic (d : drawing) :=
  match snd d with
  | Running (Invoke j _ _) _ _ => boundary j
  | _ => False
  end.

Local Abbreviation reached i init pi :=
  (reaches drawing reply event count (stepping i) pi (begun i init)).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).
From CppL Require NativeUnrTablePicks NativeUnrTableReceivers NativeUnrTableRouting NativeUnrTableEndpoint NativeUnrTablePosted NativeUnrTableLoan.
Module Route := NativeUnrTableRouting.
Module A := NativeUnrTableEndpoint.
Module P := NativeUnrTablePosted.
Local Abbreviation at_host i tau own h cmd K :=
  ((allocator (environment i),(tau,PRunning cmd K own h)) : B.point).
Local Abbreviation runs := (walk Route.point event Route.stepP).
Local Abbreviation place_at R site p := ((R,(A.outside false site p,0)) : Route.point).

Local Abbreviation kept w i := (retained w true i (captured_lambda w i)).

Local Abbreviation on_client y p :=
  (exists site, snd (A.active (fst (snd y))) = NativeUnrTablePicks.AtClient site p).

Section Watch.
Variable initial_only : bool.
Local Abbreviation held_at w i := (retained_at initial_only w true i (captured_lambda_at initial_only w i)).
Lemma before_entry : forall w i j args, away w true j -> Forall (local_rv i) args ->
  scoped initial_only w true i (captured_lambda_at initial_only w i)
    (NativeUnrHost.entered NativeKernelSourceDispatch.captured j args) \/ (w = true /\ boundary j).
Proof.
  intros * Called Inputs. destruct (Called eq_refl) as [Off Allowed].
  rewrite NativeUnrCalls.same_entered. unfold NativeUnrRun.kernel_enter,T.function_body,T.function_program.
  destruct (NativeUnrMarks.mark_at _ _) as [mk|] eqn:Is.
  - left. exact (buffer_member initial_only w true i _ _ _ Inputs Return (fun _ H => H)).
  - rewrite Off. specialize (Allowed eq_refl).
    left. destruct (kernel_function _) as [f|] eqn:Found;[|exact I].
    exact (function_at initial_only w true i _ _ _ (caller_types initial_only _ _ _ Allowed Found) Inputs Return (fun _ H => H)).
Qed.

Lemma outside_helpers : forall j,
  j = 465%positive \/ j = 318%positive -> NativeUnrCheckDispatch.helper j = false /\ ordinary true j = false.
Proof.
  intros j Id.
  unfold ordinary,checker_number,NativeUnrCheckDispatch.public,NativeUnrCheckDispatch.helper,
    NativeUnrBufferReview.client_number.
  destruct (NativeUnrMarks.mark_at marks j), (NativeUnrMarks.table_at marks j), (kernel_function j);
    destruct Id as [-> | ->];split;reflexivity.
Qed.

Lemma call_arguments : forall i j args k K s,
  held_at true i (Running (Invoke j args k) K s) -> boundary j ->
  system_arguments (checked true true i) j args \/ checker_arguments (checked true true i) j args.
Proof.
  intros * [[_ [[Allowed|[_ Ready]] _]] _] [Mark Name].
  2: { destruct Ready as [Sys|[_ Check]]; [now left|now right]. }
  pose proof (proj2 (Allowed eq_refl) Mark) as Check.
  pose proof (eq_trans (eq_sym (proj2 (outside_helpers _ Name))) Check) as Bad.
  discriminate Bad.
Qed.

(* The same check may instead stop at the public depth guard. Its
   verified dispatcher excludes both of these calls on that prefix. *)
Definition positioned j args :=
  (j = NativeUnrTableBuildSystemCall.system_variant /\
    exists pc rows first facts goal pl locals offset binders,
      args = [RLoc pc; RVal (VSpan rows first facts); RLoc goal; RLoc pl;
              RVal (VSpan locals offset binders)]) \/
  (j = 318%positive /\ exists q p pl, args = [RLoc q; RLoc (NativeCxxValue.member p F_certificate); RLoc pl]).

Lemma reached_call : forall i init pi tau j args k K s,
  owed i -> checking i ->
  reached i init pi (tau,Running (Invoke j args k) K s) ->
  held_at true i (Running (Invoke j args k) K s) -> boundary j -> positioned j args.
Proof.
  intros * Ow Check Past Good At.
  pose proof (call_arguments _ _ _ _ _ _ Good At) as Args.
  assert (On : checked true true i = true).
  { destruct (current_check i) eqn:Test;[exact Test|].
    assert (Early : NativeUnrCheckDispatch.refused i).
    { destruct i;try contradiction;[|exact I]. exact (proj1 (negb_false_iff _) Test). }
    pose proof (NativeUnrCheckDispatch.legal _ _ (NativeUnrCheckDispatch.refused_calls i init pi _ Ow Early Past))
      as Allowed.
    change (NativeUnrCheckDispatch.allowed j = true) in Allowed.
    assert (Off : NativeUnrCheckDispatch.allowed NativeUnrTableBuildSystemCall.system_variant = false /\
                  NativeUnrCheckDispatch.allowed 318 = false) by (vm_compute;split;reflexivity).
    destruct Args as [[-> _]|[-> _]];destruct Off;congruence. }
  destruct Args as [[Id (pc & r & goal & pl & l & -> & Spans)]|[Id (v & p & pl & -> & Loc)]].
  - destruct (Spans On) as [(rows & first & facts & ->) (locals & offset & binders & ->)].
    left. split;[exact Id|]. do 9 eexists;reflexivity.
  - destruct (Loc On) as [q ->]. right. split;[exact Id|]. do 3 eexists;reflexivity.
Qed.

(* Both the ordinary span conversion and its FrameBuffer implementation
   read a vector or an existing span. Preserve the result through their
   short source continuation without imposing an evaluation order. *)
Fixpoint converting_body i c :=
  match c with
  | Load p f => visible i p /\ forall v, local_value i v -> converting_body i (f v)
  | Part p _ f => visible i p /\ forall q, visible i q -> converting_body i (f q)
  | Return r => local_rv i r /\ span_value r
  | Stuck _ => True
  | _ => False
  end.

Lemma conversion_entry : forall i p,
  visible i p -> converting_body i (enter 92 [RLoc p]).
Proof.
  intros * Vis.
  destruct (NativeUnrBufferSimple.simple_marked _ _ _ NativeUnrBufferSimple.Span) as [Mark _].
  rewrite (entered_member _ _ _ Mark).
  unfold T.member_program. cbn [NativeUnrMarks.mark_role L.into L.sequel L.load].
  split;[exact Vis|]. intros v V. destruct v; try exact I.
  - split;[exact Vis|]. intros q P. split.
    + apply NativeUnrOpaque.every_leaf;[reflexivity|]. apply projection_place. exact Vis.
    + do 3 eexists;reflexivity.
  - split;[exact V|do 3 eexists;reflexivity].
Qed.

Lemma conversion_step : forall i E pick c k K s e y,
  local_heap i (memory s) -> converting_body i c ->
  NativeUnrMachine.step E enter (NativeUnrHost.opened NativeKernelSourceDispatch.captured)
    pick (Running c (Caller k::K) s) = Some (e,y) ->
  (exists u, y = Running u (Caller k::K) s /\ converting_body i u) \/
  (exists r, y = Running (k r) K s /\ local_rv i r /\ span_value r) \/ y = Stopped Undefined.
Proof.
  intros * Heap Body Step.
  destruct c;cbn [converting_body] in Body;try contradiction;
    cbn [NativeUnrMachine.step NativeUnrMachine.perform] in Step.
  - destruct (fetch _ _) as [v|] eqn:Read;[|injection Step as _ <-;right;now right].
    pose proof (proj2 Body v (get_local _ _ _ _ Heap (proj1 Body) Read)) as More.
    destruct v;injection Step as _ <-;first [right;now right|left;eexists;split;[reflexivity|exact More]].
  - destruct (lookup _ _) as [cl|];[destruct (current p _)|]; injection Step as _ <-;
      try (right;now right).
    left. eexists. split;[reflexivity|]. apply (proj2 Body). apply project. exact (proj1 Body).
  - injection Step as _ <-. right;left. eexists. split;[reflexivity|exact Body].
  - injection Step as _ <-. right;now right.
Qed.

Definition viewed i x :=
  match x with
  | Running c [Caller k] s => k = Return /\ local_heap i (memory s) /\ converting_body i c
  | Running c [] _ => match c with Return v => span_value v | _ => False end
  | Stopped _ => True
  | _ => False
  end.

Lemma actual_view : forall i pi d fs z,
  via i pi d fs z -> viewed i (snd d) -> viewed i (snd z).
Proof.
  intros * Run. induction Run as [x|x e y trace u Step _ IH];[trivial|].
  intros Seen. apply IH. unfold on,stepping,pace in Step.
  match type of Step with context [NativeUnrMachine.step ?r ?en ?op ?c ?x] =>
    destruct (NativeUnrMachine.step r en op c x) as [[ev y']|] eqn:One;[|discriminate] end.
  injection Step as <- <-.
  destruct (snd x) as [c [|f K] s| |];[| |contradiction|discriminate].
  - destruct c; try contradiction. injection One as _ <-. exact I.
  - destruct f;try contradiction. destruct K;try contradiction.
    destruct Seen as [-> [Heap Body]].
    destruct (conversion_step _ _ _ _ _ _ _ _ _ Heap Body One)
       as [(next & -> & Good)|[(r & -> & _ & Span)| ->]];[|exact Span|exact I].
    exact (conj eq_refl (conj Heap Good)).
Qed.

Definition resuming i x :=
  match x with
  | Running c (Caller k::K) s =>
      converting_body i c /\ resident initial_only true true i (captured_lambda_at initial_only true i) K s /\
      (forall r, local_rv i r -> span_value r -> scoped initial_only true true i (captured_lambda_at initial_only true i) (k r))
  | _ => False
  end.
Local Abbreviation pending_reference i := (relayed initial_only true true i (captured_lambda_at initial_only true i)).
Definition stable i x := held_at true i x \/ resuming i x \/ pending_reference i x.

Lemma forwarded_star : forall w i p k, visible i p ->
  (forall q, visible i q -> scoped initial_only w true i (captured_lambda_at initial_only w i) (k (RLoc q))) ->
  forward initial_only w true i (captured_lambda_at initial_only w i) k (enter 15 [RLoc p]).
Proof.
  intros * Vis Reply.
  let f := eval vm_compute in (kernel_function 15) in
  let code := match f with Some ?body => body end in
  let Found := fresh "Found" in
  assert (Found : kernel_function 15 = Some code) by (vm_compute; reflexivity);
  rewrite NativeUnrCalls.same_entered;
  pose proof (NativeUnrRunWithin.entered_function 15 code 0%N [RLoc p] Found) as Loaded;
  cbn [NativeUnrMarks.variant] in Loaded;
  rewrite Loaded; clear Loaded Found.
  lazy -[forward scoped visible kernel_layout kernel_global kernel_names kernel_tables Pos.eqb].
  split;[exact Vis|]. intros v V. destruct v; try exact I.
  destruct (Pos.eqb _ _);[|exact I].
  split;[reflexivity|]. split;[constructor;[exact Vis|constructor]|].
  intros [|q|q] R;[exact I| |];exact (conj R (Reply q R)).
Qed.

Lemma from_call : forall i j args k K s,
  stable i (Running (Invoke j args k) K s) -> j <> 18%positive ->
  held_at true i (Running (Invoke j args k) K s).
Proof.
  intros * [Main|[Other|[_ Relay]]] Not;[exact Main| |].
  - destruct K as [|[] K];try contradiction. exact (False_rect _ (proj1 Other)).
  - destruct K as [|[] K];try contradiction. exact (False_rect _ (Not (proj1 (proj1 Relay)))).
Qed.
Lemma reference_dispatch :
  index 18 = 18%positive /\ NativeUnrMarks.mark_at marks 18 = None /\
  NativeUnrMarks.table_at marks 18 = None /\ NativeUnrMarks.mark_at marks 15 = None /\
  ordinary true (index 18) = true.
Proof. vm_compute; repeat split;reflexivity. Qed.

Lemma outside_reference : forall j, boundary j -> j <> 18%positive.
Proof.
  intros * [_ E] ->. rewrite (proj1 reference_dispatch) in E. destruct E;discriminate.
Qed.

Lemma boundary_call : forall i j args k K s,
  stable i (Running (Invoke j args k) K s) -> boundary j ->
  held_at true i (Running (Invoke j args k) K s).
Proof.
  intros * Main At. exact (from_call _ _ _ _ _ _ Main (outside_reference _ At)).
Qed.

Lemma relay_step : forall i E pick x e y,
  pending_reference i x -> NativeUnrMachine.step E enter (NativeUnrHost.opened NativeKernelSourceDispatch.captured)
    pick x = Some (e,y) -> stable i y.
Proof.
  intros i E pick [c [|[] K] s|ex [|[] K] s|o] ev y [On Cur] Step;try contradiction.
  2: { injection Step as _ <-. left. exact Cur. }
  destruct Cur as [Reply Res]. pose proof Res as [Bound [Heap Stack]].
  destruct c;cbn [forward] in Reply;try contradiction.
  - cbn [NativeUnrMachine.step NativeUnrMachine.perform] in Step.
    destruct (fetch _ _) as [v|] eqn:Read;injection Step as _ <-;[|left;exact I].
    right;right. exact (conj On (conj (proj2 Reply v (get_local _ _ _ _ Heap (proj1 Reply) Read)) Res)).
  - destruct Reply as [-> [Args Ret]]. injection Step as _ <-.
    destruct reference_dispatch as [_ [Mark [Off [_ Ordinary]]]].
    destruct (before_entry true i 18 args (fun _ => conj Off (fun _ => Ordinary)) Args) as [Body|[_ At]].
    2: exact (False_rect _ (outside_reference _ At eq_refl)).
    left. exact (conj Body (conj Bound (conj Heap (Forward initial_only _ _ _ _ _ _ _ On Ret Stack)))).
  - destruct r;try contradiction. injection Step as _ <-. left. exact (conj (proj2 Reply) Res).
  - injection Step as _ <-. left. exact I.
Qed.

Lemma resume_step : forall i E pick x e y,
  resuming i x -> NativeUnrMachine.step E enter (NativeUnrHost.opened NativeKernelSourceDispatch.captured)
    pick x = Some (e,y) -> stable i y.
Proof.
  intros i E pick [c [|f K] s| |] ev y Temp Step;try contradiction.
  destruct f;try contradiction. destruct Temp as [Body [Res Next]].
  destruct (conversion_step _ _ _ _ _ _ _ _ _ (proj1 (proj2 Res)) Body Step)
    as [(a & -> & Good)|[(r & -> & Local & Span)| ->]].
  - right;left. exact (conj Good (conj Res Next)).
  - left. exact (conj (Next _ Local Span) Res).
  - now left.
Qed.

Lemma conversion_shape : forall w i j args, converting w true i j args = true ->
  w = true /\ (j = 92%positive \/ j = 15%positive) /\ exists p, args = [RLoc p].
Proof.
  intros w i j args Test. unfold converting,checked in Test.
  apply andb_prop in Test as [C A]. apply andb_prop in C as [W Eq].
  split;[destruct w;[reflexivity|discriminate]|].
  split;[apply orb_true_iff in Eq; now rewrite !Pos.eqb_eq in Eq|].
  destruct args as [|[|p|] args];try discriminate. destruct args;[now exists p|discriminate].
Qed.

Lemma advances : forall w i E pick x e y,
  held_at w i x -> NativeUnrMachine.step E (NativeUnrHost.entered NativeKernelSourceDispatch.captured)
    (NativeUnrHost.opened NativeKernelSourceDispatch.captured) pick x = Some (e,y) ->
  (held_at w i y \/ relayed initial_only w true i (captured_lambda_at initial_only w i) y) \/ match x with Running (Invoke j _ _) _ _ => w = true /\ (boundary j \/ resuming i y) | _ => False end.
Proof.
  intros * Prev Step.
  assert (Next : enters initial_only w true i (captured_lambda_at initial_only w i) x -> held_at w i y \/ relayed initial_only w true i (captured_lambda_at initial_only w i) y)
    by (intros Entry;exact (preserved_or_forwarded initial_only w true _ _ _ _ _ _ _ Prev Entry Step)).
  destruct x as [c K s| |];[|left;exact (Next I)|left;exact (Next I)].
  destruct c;try (left;exact (Next I)).
  - destruct (proj1 (proj2 (proj1 Prev))) as [Called|[On [[Eq _]|[_ [Eq _]]]]].
    + assert (Distinct : i0 = NativeUnrTableBuildSystemCall.system_variant -> initial_only = false).
      { intros ->. pose proof (proj2 (Called eq_refl) eq_refl) as Impossible.
        change (ordinary w 465%positive = true) in Impossible.
        destruct (outside_helpers 465%positive (or_introl eq_refl)) as [Off Disabled].
        assert (Outside : forall b, ordinary b 465%positive = false)
          by (intros [];[exact Disabled|exact Off]).
        discriminate (eq_trans (eq_sym (Outside w)) Impossible). }
      destruct (before_entry w i _ _ Called (proj1 (proj1 Prev))) as [Safe|At].
      * destruct (converting w true i i0 args) eqn:Test;
          [|exact (or_introl (Next (conj Test (conj Distinct Safe))))].
        destruct (conversion_shape _ _ _ _ Test) as [-> [[-> | ->] [p ->]]].
        2: { injection Step as _ <-. left;right.
          destruct Prev as [[Values [_ Continue]] Res].
          split;[exact (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ Test))))|].
          split;[|exact Res]. apply forwarded_star;[exact (proj1 (proj1 (Forall_cons_iff _ _ _) Values))|].
          intros q Q. exact (Continue (RLoc q) Q (conj (fun _ => ex_intro _ q eq_refl) Distinct)). }
        injection Step as _ <-. right. split;[reflexivity|right].
        destruct Prev as [[Values [_ Continue]] Res].
        split;[apply conversion_entry;exact (proj1 (proj1 (Forall_cons_iff _ _ _) Values))|].
        split;[exact Res|intros r R Span;exact (Continue r R (conj (fun _ => Span) Distinct))].
      * right. exact (conj (proj1 At) (or_introl (proj2 At))).
    + right. rewrite Eq. exact (conj On (or_introl (conj eq_refl (or_introl eq_refl)))).
    + right. rewrite Eq. exact (conj On (or_introl (conj eq_refl (or_intror eq_refl)))).
  - left. exact (Next (applied initial_only w true i _ _ (proj1 (proj1 Prev)) (proj1 (proj2 (proj1 Prev))))).
Qed.

Lemma closed_course : forall i pi d fs z, via i pi d fs z ->
  held_at false i (snd d) -> held_at false i (snd z).
Proof.
  intros * Run. induction Run as [x|x e y trace u Step _ IH]; [exact (fun H => H)|].
  intros Prev. apply IH. unfold on,stepping,pace in Step.
  match type of Step with context [NativeUnrMachine.step ?r ?en ?op ?c ?x] =>
    destruct (NativeUnrMachine.step r en op c x) as [[ev y']|] eqn:One; [|discriminate] end.
  injection Step as <- <-.
  destruct (advances false i _ _ _ _ _ Prev One) as [[Ok|[Off _]]|Bad]; [exact Ok|discriminate|].
  destruct (snd x) as [c K s| |]; try contradiction. destruct c; try contradiction.
  now discriminate (proj1 Bad).
Qed.

(* Run the member with an empty outer stack. Its own caller can be
   restored with the actual continuation and any enclosing frames. *)
Lemma handoff : forall i m o,
  held_at true i (B.call_site m) ->
  (exists mk, NativeUnrMarks.mark_at marks (p_index m) = Some mk) ->
  comes_back i (Frame.answers i m) (p_index m) (p_args m) (src (p_held m) (p_store m)) o ->
  match o with
  | Returned t r => held_at true i (Running (p_next m r) (p_frames m) t)
  | Raised t e => held_at true i (Unwound e (p_frames m) t)
  | _ => True
  end.
Proof.
  intros i [j args k K own h] o [[Inputs [_ Next]] [Bound [Heap Frames]]] [mk Mark] Back.
  assert (Ready : held_at false i (Running (enter j args) [Caller Return] (src own h))).
  { split.
    - rewrite (entered_member _ _ _ Mark). exact (buffer_member initial_only false true i _ _ _ Inputs Return (fun _ H => H)).
    - split;[exact Bound|]. split;[exact Heap|]. constructor;[intros r Good;exact Good|constructor]. }
  specialize (Back (fun _ => 0) Return []).
  destruct o as [t r|t ex| |];try exact I.
  - destruct Back as (es & [Run _] & _).
    destruct (closed_course i _ _ _ _ Run Ready) as [Ok [Time [Memory _]]].
    refine (conj (Next _ Ok _) (conj Time (conj Memory Frames))).
    split.
    2: { intro Eq. change (j = NativeUnrTableBuildSystemCall.system_variant) in Eq.
         change (NativeUnrMarks.mark_at marks j = Some mk) in Mark. rewrite Eq in Mark.
         change (None = Some mk) in Mark. discriminate Mark. }
    intro Test. change (converting true true i j args = true) in Test.
    destruct (conversion_shape _ _ _ _ Test) as [_ [[-> | ->] [p ->]]].
    2: { change (NativeUnrMarks.mark_at marks 15 = Some mk) in Mark.
      rewrite (proj1 (proj2 (proj2 (proj2 reference_dispatch)))) in Mark. discriminate. }
    refine (actual_view i _ _ _ _ Run _). split;[reflexivity|]. split;[exact Heap|].
    apply conversion_entry. exact (proj1 (proj1 (Forall_cons_iff _ _ _) Inputs)).
  - destruct Back as (es & [Run _] & _).
    destruct (closed_course i _ _ _ _ Run Ready) as [Time [Memory _]].
    exact (conj Time (conj Memory Frames)).
Qed.

Definition suspended i m :=
  held_at true i (B.call_site m) /\
  (exists mk, NativeUnrMarks.mark_at marks (p_index m) = Some mk) /\
  Frame.member_reply i m.

Definition protected i (p : B.point) :=
  match snd (snd p) with
  | PRunning cmd K own h => stable i (Running cmd K (src own h))
  | PUnwound e K own h => stable i (Unwound e K (src own h))
  | PInside m _ => suspended i m
  | PStopped _ => True
  end.

Lemma inside : forall i E tau m x d e z,
  let p := ((E,(tau,PInside m x)) : B.point) in
  B.observes i p d -> suspended i m -> B.stepP p = Some (e,z) -> protected i z.
Proof.
  intros i E tau m x d e z p (Eq & _ & _ & [_ Seen] & Back) Safe Step.
  unfold p in *. clear p. cbn [fst snd] in Eq,Seen,Back. subst E.
  assert (History : exists gs ns, bruns (allocator (environment i)) (kernel_buffer (allocator (environment i)))
    (B.started_at (allocator (environment i)) m) gs ns x).
  { inversion Seen;subst. assumption. }
  destruct History as (gs & ns & Run).
  cbv beta iota zeta delta [B.stepP B.advance ppace fst snd pstep pleave parranges] in Step.
  destruct x as [c J h|ex J h|[h r|h ex| |]];try (injection Step as _ <-;exact I).
  1,2: destruct (bstep _ _ _) as [[ev y]|];[|discriminate];
    injection Step as _ <-; destruct y as [| |[]];first [exact Safe|exact I].
  - destruct (j_back _ h r) as [[[val own] h']|] eqn:Hand;
      injection Step as _ <-; [|exact I].
    destruct Safe as [Call [Mark Reply]].
    left. exact (handoff i m (Returned (src own h') val) Call Mark (Reply _ _ _ Run _ _ _ Hand)).
  - injection Step as _ <-. destruct Safe as [Call [Mark Reply]].
    left. exact (handoff i m (Raised (src (p_held m) h) ex) Call Mark (Reply _ _ _ Run)).
Qed.

Definition crossing (p : B.point) :=
  match snd (snd p) with
  | PRunning (Invoke j _ _) _ _ _ => boundary j
  | _ => False
  end.

Lemma client : forall i init pi p d e q,
  ready i -> reached i init pi d -> B.observes i p d -> protected i p ->
  outside join (snd (snd p)) = true -> B.stepP p = Some (e,q) ->
  protected i q \/ crossing p.
Proof.
  intros * Ready Past View Good Out Step.
  destruct (NativeUnrTableAlive.client_pace _ _ _ _ _ _ _ Ready Past View Out Step) as (G & d' & Lead & Pace & [_ Image]).
  assert (Safe : stable i (snd d) /\ (arithmetic d -> crossing p)).
  { destruct View as (_ & _ & _ & [_ Seen] & _). destruct p as [E [tau p]].
    cbn [snd] in Seen. destruct p;try discriminate Out.
    all: unfold arithmetic; inversion Seen;subst;now split. }
  destruct Safe as [Before Hit].
  assert (After : stable i (snd d') \/ arithmetic d).
  { unfold on,stepping,pace in Pace.
    match type of Pace with context [NativeUnrMachine.step ?r ?en ?op ?c ?x] =>
      destruct (NativeUnrMachine.step r en op c x) as [[ev y']|] eqn:One; [|discriminate] end.
    injection Pace as <- <-.
    destruct Before as [Main|[Temp|Relay]];[|left;exact (resume_step _ _ _ _ _ _ Temp One)|left;exact (relay_step _ _ _ _ _ _ Relay One)].
    destruct (advances true i _ _ _ _ _ Main One) as [[Ok|More]|Call];[left;now left|left;right;now right|].
    unfold arithmetic. destruct (snd d) as [c K s| |];try contradiction.
    destruct c; try contradiction. destruct Call as [_ [Hit0|Temp]];[now right|left;right;now left]. }
  destruct After as [After|At];[left|right;exact (Hit At)].
  destruct p as [E [tau p]].
  unfold B.stepP,B.advance,ppace in Step. cbn [fst snd] in Step.
  destruct (pstep _ _ _ _ _ _ _ _) as [[j y]|] eqn:Move;[|discriminate].
  injection Step as <- <-.
  pose proof (proj2 (NativeUnrBufferSteps.client_cells _ _ _ _ _ _ _ _ _ _ Out Move)) as Valid.
  destruct d' as [rho t]. cbn [snd] in Image,After. destruct y;try contradiction;try exact I.
  all: inversion Image;subst;exact After.
Qed.

Lemma moved : forall i init pi p d e q,
  ready i -> reached i init pi d -> B.observes i p d -> B.stepP p = Some (e,q) ->
  exists theta z, reached i init theta z /\ B.observes i q z.
Proof.
  intros * Ready Past View Step.
  destruct (NativeUnrBufferExecution.buffer_simulates _ _ _ _ _ View Step)
    as [(fs & z & Path & Bad)|[[Next Less]|(fs & z & NE & Path & Next & _ )]].
  - destruct (NativeUnrTableAlive.continued _ _ _ _ _ _ _ Ready Past Path) as [_ [theta Seen]].
    exfalso. destruct Bad as [Lost|Stray].
    + exact (proj2 (call_paces i init Ready theta) z Seen Lost).
    + exact (NativeUnrBufferClosed.buffer_stays i init theta z Ready Seen Stray).
  - now exists pi,d.
  - destruct (NativeUnrTableAlive.continued _ _ _ _ _ _ _ Ready Past Path) as [_ [theta Seen]].
    now exists theta,z.
Qed.

Lemma stable_no_rows : forall i cmd K s init n R, stable i (Running cmd K s) ->
  ~ NativeUnrTableSorted.requests_rows i init n R cmd s.
Proof.
  intros * [Main|[Temp|[_ Relay]]] Demand;[exact (no_rows_at initial_only _ _ _ _ _ _ _ Main Demand)| |].
  2: { destruct K as [|[] K];try contradiction. destruct Relay as [Code _].
    destruct cmd;try contradiction. destruct Code as [-> _]. destruct Demand as [Here _].
    unfold NativeUnrTablePickedHost.table_member in Here.
    rewrite (proj1 (proj2 (proj2 reference_dispatch))) in Here. discriminate. }
  destruct K as [|[] K];try contradiction.
  destruct Temp as [Body [[_ [Heap _]] _]].
  destruct cmd;try contradiction.
  destruct Demand as (v & l & x & ds & k1 & es & r & z & t & w & tick & own & h & stack & Read & Hit & _).
  exact (no_expression i _ _ _ _ (get_local _ _ _ _ Heap (proj1 Body) Read) Hit).
Qed.

Lemma unmarked : forall i p, protected i p -> NativeUnrTablePickedHost.at_table p = false.
Proof.
  intros i [E [tau [c K own h| | |]]] Good;try reflexivity.
  destruct c;try reflexivity. destruct (Pos.eq_dec i0 18) as [->|Other].
  { unfold NativeUnrTablePickedHost.at_table,NativeUnrTablePickedHost.calls_table,
      NativeUnrTablePickedHost.table_member. cbn [snd].
    now rewrite (proj1 (proj2 (proj2 reference_dispatch))). }
  destruct (from_call _ _ _ _ _ _ Good Other) as [[_ [Off _]] _].
  unfold NativeUnrTablePickedHost.at_table,NativeUnrTablePickedHost.calls_table,
    NativeUnrTablePickedHost.table_member. cbn [snd]. now rewrite (untabled_call _ _ _ _ _ _ Off eq_refl).
Qed.

Lemma next_client : forall R site p e t w,
  NativeUnrTablePickedHost.at_table p = false -> Route.stepP (place_at R site p) = Some (e,(t,w)) ->
  exists q, w = (A.outside false site q,0) /\ B.stepP p = Some (e,q).
Proof.
  intros * Off Step.
  destruct (Route.picked _ _ _ _ _ Step) as (a & Pick & Next).
  unfold Route.select in Pick. cbn [Route.calling A.outside] in Pick. rewrite Off in Pick. injection Pick as <-.
  unfold P.stepP,A.stepP,NativeUnrTableLoan.loan_step in Next.
  cbn [A.outside A.active] in Next. rewrite Off in Next.
  destruct (B.stepP p) as [[j q]|] eqn:One;[|discriminate].
  injection Next as <- <-. exists q. now split.
Qed.

Lemma protects : forall i init pi p d e q,
  ready i -> reached i init pi d -> B.observes i p d -> protected i p ->
  B.stepP p = Some (e,q) -> protected i q \/ crossing p.
Proof.
  intros * Ready Past View Good Step.
  destruct (outside join (snd (snd p))) eqn:Out.
  - exact (client _ _ _ _ _ _ _ Ready Past View Good Out Step).
  - left. destruct p as [E [tau [c K own h| |m x|]]].
    2: discriminate Out.
    2: exact (inside _ _ _ _ _ _ _ _ View Good Step).
    2: discriminate Step.
    destruct c;try discriminate Out.
    cbn [snd outside] in Out. destruct (join own i0 args) eqn:Join;try discriminate Out.
    pose proof (proj1 View) as Eq. cbn [fst] in Eq. subst E.
    pose proof (NativeUnrBufferExecution.member_reply_at _ _ _ _ _ _ _ _ _ Ready View Join) as Reply.
    unfold B.stepP,B.advance,ppace in Step. cbn [fst snd pstep pperform parranges] in Step.
    rewrite Join in Step. injection Step as <- <-.
    assert (Other : i0 <> 18%positive).
    { intros ->. unfold join in Join. rewrite (proj1 (proj2 reference_dispatch)) in Join. discriminate. }
    split;[exact (from_call _ _ _ _ _ _ Good Other)|]. split;[|exact Reply].
    unfold join in Join.
    destruct (NativeUnrMarks.mark_at _ i0) as [mk|] eqn:Is;[now exists mk|discriminate].
Qed.

Lemma client_move : forall x p e y, on_client x p ->
  NativeUnrTablePickedHost.at_table p = false ->
  Route.stepP x = Some (e,y) ->
  exists q, on_client y q /\ B.stepP p = Some (e,q).
Proof.
  intros [r [[[b st] c notes policy] n]] p e [t w] [site At] Off Step.
  cbn [snd fst A.active] in At. subst st.
  destruct (Route.picked _ _ _ _ _ Step) as (a & Pick & Next).
  assert (No : Route.calling (A.Point (b,NativeUnrTablePicks.AtClient site p) c notes policy,n) = None).
  { destruct n;[cbn [Route.calling];now rewrite Off|reflexivity]. }
  unfold Route.select in Pick. rewrite No in Pick. injection Pick as <-.
  destruct (A.active (fst w)) as [b0 st0] eqn:Out.
  pose proof (Route.loan_transition _ _ _ Next) as Took. rewrite Out in Took.
  destruct (A.outside_move _ _ _ _ _ _ Off Took) as (s & q & Eq & Move).
  exists q. split;[|exact Move].
  exists s. change (snd (A.active (fst w)) = NativeUnrTablePicks.AtClient s q). now rewrite Out.
Qed.

End Watch.

(* Track the ordinary continuation and, until the first translation,
   also the same prefix with the declaration cut enabled. *)
Definition in_modes first i p :=
  protected false i p /\ (first = true -> protected true i p).

Lemma move_in_modes : forall first i init pi p d e q,
  ready i -> reached i init pi d -> B.observes i p d -> in_modes first i p ->
  B.stepP p = Some (e,q) -> in_modes first i q \/ crossing p.
Proof.
  intros * Ready Past View [Ord Initial] Move.
  destruct (protects false _ _ _ _ _ _ _ Ready Past View Ord Move) as [Safe|Hit];[|now right].
  destruct first.
  - destruct (protects true _ _ _ _ _ _ _ Ready Past View (Initial eq_refl) Move) as [Again|Hit];
      [left; now split|now right].
  - left. split;[exact Safe|discriminate].
Qed.


From CppL Require Import NativeKernelLinearState.
From CppL Require NativeUnrTableConstraintRange NativeUnrTableStorage NativeUnrTableCopyReceipt
  NativeUnrTableOwnership NativeUnrTableDonors NativeUnrCheckSlots.

Definition root_headers (r : Route.store) :=
  forall p q, In (p,q) (NativeUnrTableStorage.headers (fst r)) -> NativeCxxValue.path p = [].

Lemma no_fields : forall r, root_headers r ->
  forall l f, NativeUnrTableStorage.addresses (fst r) (NativeCxxValue.member l f) = None.
Proof.
  intros * Flat l f. unfold NativeUnrTableStorage.addresses.
  destruct (find _ _) as [[p q]|] eqn:Found;[|reflexivity].
  apply find_some in Found as [Member Same].
  pose proof (NativeUnrTableDonors.place_paths _ _ Same) as Loc.
  change (NativeCxxValue.path p = NativeCxxValue.path l ++ [PField f]) in Loc.
  rewrite (Flat _ _ Member) in Loc. destruct (NativeCxxValue.path l);discriminate.
Qed.

(* Only fields of a Builder or Expression can supply a move or a copy.
   A standalone table can be used, written and reclaimed independently. *)
Lemma transfer_at_roots : forall x e y, Route.stepP x = Some (e,y) ->
  root_headers (fst x) ->
  forall tree, NativeUnrTableStorage.outgoing (fst (fst y)) = Some tree ->
    NativeUnrTableStorage.outgoing (fst (fst x)) = Some tree.
Proof.
  intros [r v] e [t w] Step Flat tree After.
  pose proof (no_fields _ Flat) as Absent. cbn [fst] in Absent,After|-*.
  assert (Move : forall val p, NativeUnrTableStorage.moved (fst r) p val = fst r).
  { fix Descend 1. intros val p. destruct val;try reflexivity.
    - destruct o as [body|];[exact (Descend body (NativeCxxValue.extend 0 p PSome))|reflexivity].
    - destruct good;[exact (Descend val (NativeCxxValue.extend 0 p PSome))|reflexivity].
    - cbn [NativeUnrTableStorage.moved]. unfold NativeUnrTableStorage.vacate. now rewrite Absent. }
  destruct (NativeUnrTableOwnership.step_edit _ _ _ _ _ Step)
    as [(E & s & p & k & ds & Copy)|[(l & site & back & _ & _ & _ & End)|
      [Same|[(b & site & back & Active & Action)|(out & _ & Save)]]]].
  - destruct (NativeUnrTableCopyReceipt.carried_header _ _ _ _ _ _ _ _ _ _ _ Copy Step After)
      as (h & spot & old & rs & x & Read & _).
    unfold Route.source_spot in Read. rewrite Absent in Read.
    destruct p as [a [g|] [|field rest]];try discriminate.
    destruct field;try discriminate. destruct rest as [|row rest];try discriminate.
    destruct row;try discriminate. destruct rest as [|side rest];try discriminate.
    destruct side;try discriminate. destruct rest;try discriminate.
    rewrite Absent in Read. destruct (_ && _)%bool in Read;discriminate.
  - rewrite End,Move in After. exact After.
  - now rewrite Same in After.
  - rewrite Action in After. unfold Route.client_event in After.
    destruct (snd (snd back));try exact After.
    all: destruct e;try exact After;try exact (NativeUnrCheckSlots.begin_retained _ _ _ _ After).
    all: destruct b0;[exact After|now rewrite Move in After].
  - rewrite Save in After. exact After.
Qed.

Definition preserves_roots (u v : Route.store) :=
  root_headers u -> root_headers v /\
  forall tree, NativeUnrTableStorage.outgoing (fst v) = Some tree ->
    NativeUnrTableStorage.outgoing (fst u) = Some tree.

Lemma local_not_expression : forall i v, local_value i v ->
  forall p, NativeUnrTableStorage.expression p v = None.
Proof.
  intro i. fix Descend 1. intros v Valid address. destruct v;try reflexivity.
    - destruct fields as [|[key first] rest];[reflexivity|]. destruct first;try reflexivity.
      cbn [NativeUnrTableStorage.expression]. destruct (Pos.eqb _ C_Expression) eqn:Test;[|reflexivity].
      apply Pos.eqb_eq in Test. subst. pose proof (node i _ Valid) as Bad. discriminate.
    - destruct o as [body|];[|reflexivity].
      refine (Descend body (local_get i [PSome] _ _ _ Valid) _). reflexivity.
    - destruct good;[|reflexivity]. refine (Descend v (local_get i [PSome] _ _ _ Valid) _). reflexivity.
Qed.

Lemma local_headers : forall i x p e y, on_client x p ->
  (forall E tau K own h val k, p = (E,(tau,PRunning (Begin val k) K own h)) -> local_value i val) ->
  Route.stepP x = Some (e,y) -> preserves_roots (fst x) (fst y).
Proof.
  intros i [[R pending] [[active a rs u] n]] p e [t w] [st Here] Safe Step Clear. split;[|exact (transfer_at_roots _ _ _ Step Clear)]. intros l q Hit.
  destruct (NativeUnrTableConstraintRange.header_step _ _ _ _ _ _ _ Step Hit)
    as [Before|(b & site & E & tau & K & own & h & val & k & On & _ & _ & _)].
  { exact (Clear _ _ Before). }
  cbn [A.active fst] in On. subst active. injection Here as _ <-.
  pose proof (Safe _ _ _ _ _ _ _ eq_refl) as Local.
  pose proof (proj2 (NativeUnrTableCopyReceipt.begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step)) as Start.
  change (In (l,q) (NativeUnrTableStorage.headers (fst t))) in Hit.
  rewrite Start in Hit.
  unfold NativeUnrTableStorage.begin_cell in Hit. rewrite (local_not_expression i val Local) in Hit.
  destruct val;try exact (Clear _ _ Hit).
  - destruct (Pos.eqb _ C_Builder) eqn:Test;[|exact (Clear _ _ Hit)].
    apply Pos.eqb_eq in Test. subst. pose proof (node i _ Local) as Bad. discriminate.
  - destruct rows;[|exact (Clear _ _ Hit)]. destruct Hit as [Eq|Old];[|exact (Clear _ _ Old)].
    injection Eq as <- _. reflexivity.
Qed.

Lemma public_begin : forall i E tau K own h v k,
  protected false i (E,(tau,PRunning (Begin v k) K own h)) -> local_value i v.
Proof.
  intros * Safe.
  destruct Safe as [[Code _]|[Span|[_ Relay]]];[exact (proj1 Code)| |].
  - destruct K as [|[] K];try contradiction. exact (False_rect _ (proj1 Span)).
  - destruct K as [|[] K];try contradiction. exact (False_rect _ (proj1 Relay)).
Qed.

Lemma public_headers : forall i x p e y, on_client x p -> protected false i p ->
  Route.stepP x = Some (e,y) -> preserves_roots (fst x) (fst y).
Proof.
  intros * Here Safe Step. refine (local_headers i x p e y Here _ Step).
  intros * ->.
  exact (public_begin _ _ _ _ _ _ _ _ Safe).
Qed.

Lemma join_roots : forall r s t, preserves_roots r s -> preserves_roots s t -> preserves_roots r t.
Proof.
  intros * First Next Clear. destruct (First Clear) as [Flat Out].
  destruct (Next Flat) as [Last Saved]. exact (conj Last (fun tree End => Out _ (Saved tree End))).
Qed.

Lemma roots_in_run : forall i x es z, runs x es z ->
  (forall pre y tail, es = pre ++ tail -> runs x pre y -> runs y tail z ->
    forall E tau K own h v k, on_client y (E,(tau,PRunning (Begin v k) K own h)) -> local_value i v) ->
  preserves_roots (fst x) (fst z).
Proof.
  intros * Run. induction Run as [x|x e y fs z Step Tail IH];intro Local.
  - intros Flat. exact (conj Flat (fun _ Eq => Eq)).
  - refine (join_roots _ (fst y) _ _ (IH _)).
    + intros Flat. split;[|exact (transfer_at_roots _ _ _ Step Flat)].
      intros l q Hit. destruct x as [r u],y as [t w].
      destruct (NativeUnrTableConstraintRange.header_step _ _ _ _ _ _ _ Step Hit)
        as [Old|(b & name & E & tau & K & own & h & v & k & On & _)];[exact (Flat _ _ Old)|].
      assert (Here : on_client (r,u) (E,(tau,PRunning (Begin v k) K own h))).
      { exists name. cbn [snd]. now rewrite On. }
      refine (proj1 (local_headers i _ _ _ _ Here _ Step Flat) l q Hit).
      intros * Eq.
      refine (Local [] (r,u) _ eq_refl (Stay _ _ _ _) _ _ _ _ _ _ _ _ _).
      * econstructor;eassumption.
      * now rewrite <- Eq.
    + intros pre point tail Eq Before After.
      exact (Local (e::pre) point tail ltac:(now rewrite Eq) ltac:(econstructor;eassumption) After).
Qed.

Lemma prefix_in_modes : forall first i init, ready i ->
  forall es x p z, runs x es z -> on_client x p ->
  forall pi d, reached i init pi d -> B.observes i p d -> in_modes first i p ->
  (exists q, on_client z q /\ in_modes first i q) \/
  exists pre e post y q theta r,
    es = pre ++ e :: post /\ runs x pre y /\ runs y (e :: post) z /\
    walk B.point event NativeUnrTablePickedHost.non_table_step p pre q /\
    preserves_roots (fst x) (fst y) /\
    on_client y q /\ reached i init theta r /\ B.observes i q r /\ in_modes first i q /\ crossing q.
Proof.
  intros first i init Ready es. induction es as [|e es IH];intros x p z Run Here pi d Past View Good.
  - inversion Run;subst. left. now exists p.
  - inversion Run as [|start ev y fs finish One Tail];subst.
    destruct (client_move _ _ _ _ Here (unmarked false _ _ (proj1 Good)) One) as (q & At & Move).
    destruct (move_in_modes first _ _ _ _ _ _ _ Ready Past View Good Move) as [Safe|Reached].
    + destruct (moved _ _ _ _ _ _ _ Ready Past View Move) as (rho & y' & Seen & Next).
      destruct (IH _ _ _ Tail At _ _ Seen Next Safe) as [Done|(pre & j & post & U & u & theta & r & -> & Head & Rest & Walk & Kept & After)];
        [now left|right].
      exists (e::pre),j,post,U,u,theta,r.
      split;[reflexivity|]. split;[econstructor;eassumption|]. split;[exact Rest|].
      split.
      2: { split;[|exact After]. intros Flat.
           exact (join_roots _ _ _ (public_headers _ _ _ _ _ Here (proj1 Good) One) Kept Flat). }
      econstructor;[|exact Walk].
      unfold NativeUnrTablePickedHost.non_table_step. now rewrite (unmarked false _ _ (proj1 Good)).
    + right. exists [],e,es,x,p,pi,d. split;[reflexivity|]. split;[constructor|].
      split;[exact Run|]. split;[constructor|]. exact (conj (fun clear => conj clear (fun _ out => out)) (conj Here (conj Past (conj View (conj Good Reached))))).
Qed.

Lemma public_prefix : forall i init, ready i ->
  forall es x p z, runs x es z -> on_client x p ->
  forall pi d, reached i init pi d -> B.observes i p d -> protected false i p ->
  (exists q, on_client z q /\ protected false i q) \/
  exists pre e post y q theta r,
    es = pre ++ e :: post /\ runs x pre y /\ runs y (e :: post) z /\
    walk B.point event NativeUnrTablePickedHost.non_table_step p pre q /\
    preserves_roots (fst x) (fst y) /\
    on_client y q /\ reached i init theta r /\ B.observes i q r /\ protected false i q /\ crossing q.
Proof.
  intros * Ready. intros * Run Here. intros * Past View Good.
  assert (SafeModes : in_modes false i p) by (split;[exact Good|intro Impossible;discriminate Impossible]).
  destruct (prefix_in_modes false i init Ready es x p z Run Here pi d Past View SafeModes)
    as [(q & At & Ok & _)|(pre & e & post & y & q & theta & r & Cut & Start & Rest & Walk & Kept & At & Reached & Seen & [Safe _] & Hit)].
  - left. now exists q.
  - right. exists pre,e,post,y,q,theta,r. exact (conj Cut (conj Start (conj Rest (conj Walk (conj Kept (conj At (conj Reached (conj Seen (conj Safe Hit))))))))).
Qed.

Lemma fresh_walk : forall p es q, walk B.point event NativeUnrTablePickedHost.non_table_step p es q ->
  forall R site y, runs (place_at R site p) es y -> exists T, y = place_at T site q.
Proof.
  intros p es q Walk. induction Walk as [p|p e r es q One _ IH];intros R site y Run.
  - inversion Run;subst. now exists R.
  - inversion Run as [|start ev [T w] fs finish Step Tail];subst.
    unfold NativeUnrTablePickedHost.non_table_step in One.
    destruct (NativeUnrTablePickedHost.at_table p) eqn:Off;[discriminate|].
    destruct (next_client R site p _ _ _ Off Step) as (u & -> & Move).
    rewrite One in Move. injection Move as <-. exact (IH _ _ _ Tail).
Qed.

(* This prefix uses the very same table store, allocator, operand
   choices and continuation as the request. The suffix is nonempty,
   even when the request is a copy triggered by a load. *)
Definition first_system i init es z :=
  exists R site pre e post theta picks j args k K own h,
    let p := at_host i picks own h (Invoke j args k) K in
    let x := place_at R site p in
    let d := (picks,Running (Invoke j args k) K (src own h)) in
    es = pre ++ e :: post /\ runs (Route.initial i init) pre x /\ runs x (e :: post) z /\
    walk B.point event NativeUnrTablePickedHost.non_table_step (B.initial i init) pre p /\
    reached i init theta d /\ B.observes i p d /\ kept true i (snd d) /\ boundary j /\
    j = NativeUnrTableBuildSystemCall.system_variant /\ root_headers R /\ NativeUnrTableStorage.outgoing (fst R) = None.

Theorem first_translation : forall i init, ready i -> owed i -> fit (environment i) -> checking i ->
  forall es R b site u tau cmd K own h,
    let p := at_host i tau own h cmd K in
    let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
    runs (Route.initial i init) es z ->
    NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
    first_system i init es z.
Proof.
  intros * Ready Ow Fit Check. intros * Run Demand.
  assert (Safe : in_modes true i (B.initial i init)).
  { destruct (check_inputs i Check Ow) as [Bound Inputs].
    split;[|intros _];cbn [protected B.initial snd]; rewrite bare_view;left;now apply launch. }
  unfold Route.initial,Route.launch in Run.
  destruct (prefix_in_modes true i init Ready es _ (B.initial i init) z Run (ex_intro _ _ eq_refl)
    (reply_at (allocator (environment i))) (begun i init) (Reached _ _ _ _ _ _ _) (B.first i init Ow Fit) Safe)
    as [(q & [st Eq] & End)|(T & e & post & U & [E [picks [c J held mem| | |]]] & theta & d & Split & Start & Rest & Path & Clear & _ & Past & View & Good & Hit)];
    try contradiction.
  - cbn [A.active fst snd] in Eq. injection Eq as _ <-. exact (False_rect _ (stable_no_rows false _ _ _ _ _ _ _ (proj1 End) Demand)).
  - destruct c; try contradiction.
    pose proof (proj1 View) as Eq. cbn [fst] in Eq. subst E.
    pose proof (NativeUnrTableReceivers.running_source i picks held mem _ J d View) as Now. subst d.
    destruct (fresh_walk _ _ _ Path _ _ U Start) as (T0 & ->).
    pose proof (boundary_call false _ _ _ _ _ _ (proj1 Good) Hit) as Seen.
    pose proof (boundary_call true _ _ _ _ _ _ (proj2 Good eq_refl) Hit) as Strict.
    do 13 eexists. refine (conj Split (conj Start (conj Rest (conj Path (conj Past (conj View (conj Seen (conj Hit _)))))))).
    split.
    2: { destruct (Clear ltac:(intros l q [])) as [Flat Out]. split;[exact Flat|].
         destruct (NativeUnrTableStorage.outgoing (fst T0)) as [tree|] eqn:Here;[|reflexivity].
         discriminate (Out tree Here). }
    destruct Strict as [[_ [[Allowed|[_ [[Eq _]|[Impossible _]]]] _]] _];[|exact Eq|discriminate Impossible].
    destruct Hit as [Mark Name]. pose proof (proj2 (Allowed eq_refl) Mark) as CheckEntry.
    discriminate (eq_trans (eq_sym (proj2 (outside_helpers _ Name))) CheckEntry).
Qed.

(* This prefix uses the very same table store, allocator, operand
   choices and continuation as the request. The suffix is nonempty,
   even when the request is a copy triggered by a load. *)
Definition launched_arithmetic i init es z :=
  exists R site pre e post theta picks j args k K own h,
    let p := at_host i picks own h (Invoke j args k) K in
    let x := place_at R site p in
    let d := (picks,Running (Invoke j args k) K (src own h)) in
    es = pre ++ e :: post /\ runs (Route.initial i init) pre x /\ runs x (e :: post) z /\
    walk B.point event NativeUnrTablePickedHost.non_table_step (B.initial i init) pre p /\
    reached i init theta d /\ B.observes i p d /\ kept true i (snd d) /\ boundary j.

Theorem check_caller : forall i init, ready i -> owed i -> fit (environment i) -> checking i ->
  forall es R b site u tau cmd K own h,
    let p := at_host i tau own h cmd K in
    let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
    runs (Route.initial i init) es z ->
    NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
    launched_arithmetic i init es z.
Proof.
  intros * Ready Ow Fit Check. intros * Run Demand.
  destruct (first_translation i init Ready Ow Fit Check es R b site u tau cmd K own h Run Demand)
    as (r & st & pre & e & post & theta & picks & j & args & k & J & held & mem &
      Cut & Start & Rest & Walk & Past & View & Seen & Hit & _).
  exists r,st,pre,e,post,theta,picks,j,args,k,J,held,mem.
  exact (conj Cut (conj Start (conj Rest (conj Walk (conj Past (conj View (conj Seen Hit))))))).
Qed.

(* Validate each binding on the actual source path before reasoning about
   the payloads. A moved-from class is permitted by reference binding. *)
From CppL Require NativeUnrBufferFuel NativeUnrLibrary NativeCxxHeapLogic.
From CppL Require Import NativeKernelInterface.
Module Fuel := NativeUnrBufferFuel.
Local Transparent kernel_names kernel_layout kernel_tables kernel_functions.

Definition referent M p c :=
  fetch M p = Some VMoved \/ exists fs, fetch M p = Some (VObj c fs).

Lemma reference_read : forall A i p c (body : NativeUnrLibrary.prog A) k K s,
  checking i -> owed i ->
  Fuel.visited i (Running (Peek p (fun v =>
     (if has_type (RClass c) v || match v with VMoved => true | _ => false end
     then body else NativeUnrLibrary.fault Construct) k)) K s) ->
  referent (memory s) p c /\ Fuel.visited i (Running (body k) K s).
Proof.
  intros * Check Ow Now. destruct (Fuel.peek_next i Check Ow _ _ _ _ Now) as (v & Read & Next).
  destruct (_ || _) eqn:Test in Next.
  2: { exfalso. exact (Fuel.cannot_stick i Check Ow _ _ _ Next). }
  split; [|exact Next]. destruct v; try discriminate Test; [|now left].
  apply orb_prop in Test as [Eq|Bad]; [|discriminate Bad].
  apply Pos.eqb_eq in Eq. right. rewrite Eq. eexists. exact Read.
Qed.

Lemma begin_span : forall i v k K s,
  Fuel.visited i (Running (Begin v k) K s) ->
  Fuel.visited i (Running (k (at_cell (next s))) (Automatic (next s)::K) (born v s)).
Proof. intros * Now. exact (Fuel.proceed i _ (BeginCell v) _ Now (fun _ => eq_refl)). Qed.

Lemma outside_span : forall M n q first count p c,
  referent ((n, Cell 0 (VSpan q first count)) :: M) p c -> referent M p c.
Proof.
  intros * Seen. destruct (Nat.eq_dec (root p) n) as [<-|Diff].
  2: { unfold referent in *. rewrite NativeCxxLogic.fetch_there in Seen by exact Diff. exact Seen. }
  destruct Seen as [Read|[fs Read]]; unfold fetch in Read;
    rewrite NativeCxxHeapLogic.lookup_cons_eq in Read; destruct (current _ _) in Read; try discriminate Read;
    cbn [contents] in Read; destruct (NativeCxxValue.path p) as [|st tail]; try discriminate Read;
    destruct st; discriminate Read.
Qed.

Local Ltac first_command H :=
  lazymatch type of H with Fuel.visited ?i (Running ?cmd ?K ?s) =>
    let hd := eval hnf in cmd in change (Fuel.visited i (Running hd K s)) in H
  end.

Local Ltac body_from Next num code valid :=
  rewrite NativeUnrCalls.same_entered in Next;
  lazymatch type of Next with Fuel.visited _ (Running (NativeUnrRun.kernel_enter ?id ?args) _ _) =>
    let dec := eval vm_compute in (kernel_function num) in
    let body := match dec with Some ?f => f end in
    let Decl := fresh "Decl" in let Entry := fresh "Entry" in
    assert (Decl : kernel_function num = Some body) by (vm_compute; reflexivity);
    pose proof (NativeUnrRunWithin.entered_function num body code args Decl) as Entry;
    rewrite valid in Entry; rewrite Entry in Next; clear Entry Decl
  end.

Local Ltac check_ref Now Check Ow Name :=
  first_command Now; let Last := fresh "Last" in rename Now into Last;
  lazymatch type of Last with
  | Fuel.visited ?i (Running (Peek ?p (fun v =>
      (if has_type (RClass ?c) v || _
       then ?body else NativeUnrLibrary.fault Construct) ?k)) ?K ?s) =>
      destruct (reference_read _ i p c body k K s Check Ow Last) as [Name Now]; clear Last
  end.

Lemma checker_places : forall i ps q pl k K s,
  checking i -> owed i ->
  Fuel.visited i (Running (Invoke 318 [RLoc ps;RLoc q;RLoc pl] k) K s) ->
  referent (memory s) ps C_ArithmeticSystem /\
  referent (memory s) q C_ArithmeticCertificate /\ referent (memory s) pl C_CoreLimits.
Proof.
  intros * Check Ow Now. apply Fuel.calls in Now.
  assert (Num : NativeUnrMarks.variant (NativeUnrMarks.mk_limit marks) 318 0%N = 318%positive)
    by (vm_compute; reflexivity).
  body_from Now 318%positive 0%N Num. clear Num.
  check_ref Now Check Ow SystemRead.
  check_ref Now Check Ow CertRead.
  check_ref Now Check Ow LimitsRead.
  exact (conj SystemRead (conj CertRead LimitsRead)).
Qed.

Lemma system_places : forall i pc sp f count goal pl q ofs len k K s,
  checking i -> owed i ->
  Fuel.visited i (Running (NativeUnrTableBuildSystemCall.system_call
    pc (VSpan sp f count) goal pl (VSpan q ofs len) k) K s) ->
  referent (memory s) pc C_Context /\
  referent (memory s) goal C_Proposition /\ referent (memory s) pl C_CoreLimits.
Proof.
  intros * Check Ow Now. unfold NativeUnrTableBuildSystemCall.system_call in Now. apply Fuel.calls in Now.
  assert (Num : NativeUnrMarks.variant (NativeUnrMarks.mk_limit marks) 465 18%N =
    NativeUnrTableBuildSystemCall.system_variant) by (vm_compute; reflexivity).
  body_from Now 465%positive 18%N Num. clear Num.
  Local Opaque NativeUnrSource.declare_handed.
  first_command Now. cbn [NativeUnrSource.bind_entry] in Now.
  repeat lazymatch type of Now with context [NativeUnrMarks.spanning marks ?code ?n] =>
    let S := constr:(NativeUnrMarks.spanning marks code n) in
    let V := eval vm_compute in S in let Sp := fresh "Sp" in
    assert (Sp : S = V) by (vm_compute; reflexivity); rewrite Sp in Now; clear Sp
  end.
  Local Transparent NativeUnrSource.declare_handed.
  check_ref Now Check Ow ContextRead.
  first_command Now. apply begin_span in Now.
  check_ref Now Check Ow GoalRead.
  check_ref Now Check Ow LimitsRead.
  cbn [born memory next] in GoalRead,LimitsRead.
  exact (conj ContextRead (conj (outside_span _ _ _ _ _ _ _ GoalRead) (outside_span _ _ _ _ _ _ _ LimitsRead))).
Qed.

Definition bound_call M j args :=
  (j = NativeUnrTableBuildSystemCall.system_variant /\
    exists pc rows first facts goal pl locals offset binders,
      args = [RLoc pc; RVal (VSpan rows first facts); RLoc goal; RLoc pl;
              RVal (VSpan locals offset binders)] /\
      referent M pc C_Context /\ referent M goal C_Proposition /\ referent M pl C_CoreLimits) \/
  (j = 318%positive /\ exists q p pl, args = [RLoc q; RLoc (NativeCxxValue.member p F_certificate); RLoc pl] /\
      referent M q C_ArithmeticSystem /\
      referent M (NativeCxxValue.member p F_certificate) C_ArithmeticCertificate /\ referent M pl C_CoreLimits).

Theorem entered_call : forall i init pi picks held mem j args k K,
  let c := Invoke j args k in
  let d := (picks,Running c K (src held mem)) in
  let p := ((allocator (environment i),(picks,PRunning c K held mem)) : B.point) in
  owed i -> checking i -> reached i init pi d -> B.observes i p d ->
  kept true i (snd d) -> boundary j -> bound_call (memory (src held mem)) j args.
Proof.
  intros * Ow Check Past (_ & _ & _ & _ & g & Run & _) Safe Hit.
  pose proof (reached_call false _ _ _ _ _ _ _ _ _ Ow Check Past Safe Hit) as Args.
  assert (Seen : Fuel.visited i (Running (Invoke j args k) K (src held mem))) by (exists g,picks; exact Run).
  destruct Args as [[-> (pc & rows & first & facts & goal & pl & locals & offset & binders & ->)]|
                    [-> (q & arg & pl & ->)]].
  - left. split; [reflexivity|]. exists pc,rows,first,facts,goal,pl,locals,offset,binders.
    split; [reflexivity|]. exact (system_places _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Seen).
  - right. split; [reflexivity|]. exists q,arg,pl. split; [reflexivity|].
    exact (checker_places _ _ _ _ _ _ _ Check Ow Seen).
Qed.

From CppL Require NativeUnrTableSumRequest NativeUnrTableBufferFrame.

Module Public.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation joined_path := NativeUnrTableBufferFrame.routed_join.
Lemma actual_entry : forall i init (es : list event) x tau own h j args k K,
  let c := Invoke j args k in let p := at_host i tau own h c K in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  forall prefix, runs (Route.initial i init) prefix x -> on_client x p -> List.length prefix <= List.length es ->
  exists b site pi, snd x = (A.outside b site p,0) /\
    reached i init pi (tau,Running c K (src own h)) /\ B.observes i p (tau,Running c K (src own h)).
Proof.
  intros * Ready Ow Fit Earlier prefix Run Here Len.
  destruct (NativeUnrTableSumRequest.client_state _ _ _ _ Run _ Here) as (arm & site & count' & Shape).
  destruct (NativeUnrTableAlive.live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) Len (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & source & Past & View & _).
  rewrite Shape in View. destruct count' as [|m].
  2: { destruct View as [_ (E & z & held & mem & op & frames & bits & Eq & _)]. discriminate. }
  assert (See : B.observes i p source) by exact (proj1 View).
  pose proof (NativeUnrTableReceivers.running_source i tau own h c K source See) as Now. subst source.
  exists arm,site,pi. exact (conj Shape (conj Past See)).
Qed.


Definition upcoming_for i init es z (keep : Route.store -> list event -> Prop) :=
  exists prefix e post R b site pi tau own h j args k K,
    let c := Invoke j args k in let p := at_host i tau own h c K in
    let x := (R,(A.outside b site p,0)) in
    let d := (tau,Running c K (src own h)) in
    es = prefix ++ e :: post /\ runs (Route.initial i init) prefix x /\ runs x (e :: post) z /\
    reached i init pi d /\ B.observes i p d /\ kept true i (snd d) /\ boundary j /\
    keep R post.

Definition upcoming i init es z left :=
  upcoming_for i init es z (fun _ post => List.length post < left).
Definition upcoming_from i init es z left previous :=
  upcoming_for i init es z (fun r post =>
    List.length post < left /\ preserves_roots previous r).

Lemma upcoming_map : forall i init es z (P Q : Route.store -> list event -> Prop),
  upcoming_for i init es z P ->
  (forall r post, P r post -> Q r post) -> upcoming_for i init es z Q.
Proof.
  intros * (pre & act & tail & r & arm & st & theta & t & own & mem & id & rs & cont & F &
    Step & Run & Rem & Past & View & Kept & Hit & Link) Next.
  exists pre,act,tail,r,arm,st,theta,t,own,mem,id,rs,cont,F.
  exact (conj Step (conj Run (conj Rem (conj Past (conj View (conj Kept (conj Hit (Next _ _ Link)))))))).
Qed.

Lemma next_entry_from : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
  forall prefix x post first d, es = prefix ++ post ->
  runs (Route.initial i init) prefix x -> runs x post z -> on_client x first ->
  fst first = actual i -> B.client_at i first d -> protected false i first ->
  upcoming_from i init es z (List.length post) (fst x).
Proof.
  intros * Ready Ow Fit Earlier Demand prefix x post first d Split Start Rest At First [Raw [Track Outside]] Safe.
  pose proof Track as (G & Lead & _).
  destruct (led_reaches i G d Ready Lead) as (start & choices & Before).
  assert (Seen : B.observes i first d).
  { split;[exact First|]. split;[exact Ow|]. split;[exact Fit|]. split;[exact Raw|].
    destruct (snd (snd first));try contradiction;exact Track. }
  destruct (public_prefix i start Ready post x first z Rest At _ _ Before Seen Safe)
    as [(q & [place Eq] & End)|(pre & e & tail & y & [E [picks [c J held mem| | |]]] & theta & actual_d &
        Cut & Run & Suffix & _ & Clear & Here & _ & View & Good & Hit)];try contradiction.
  - cbn [A.active fst snd] in Eq. injection Eq as _ <-. exact (False_rect _ (stable_no_rows false _ _ _ _ _ _ _ End Demand)).
  - destruct c; try contradiction.
    pose proof (proj1 View) as Eq. cbn [fst] in Eq. subst E.
    pose proof (joined_path _ _ _ _ _ Start Run) as Go.
    destruct (actual_entry i init es y picks held mem _ args k J Ready Ow Fit Earlier _ Go Here
      ltac:(rewrite Split,Cut,!length_app;lia)) as (flag & name & pi & Point & Past & Observe).
    destruct y as [data core]. cbn [snd] in Point. subst core.
    eexists (prefix ++ pre),e,tail,data,flag,name,pi,picks,held,mem,_,args,k,J.
    split;[rewrite Split,Cut,app_assoc;reflexivity|]. split;[exact Go|]. split;[exact Suffix|].
    split;[exact Past|]. split;[exact Observe|]. split;[exact (boundary_call false _ _ _ _ _ _ Good Hit)|]. split;[exact Hit|].
    split;[|exact Clear]. rewrite Cut,length_app. cbn [List.length]. lia.
Qed.

Lemma next_entry : forall i init es R b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let z := (R,(A.Point (b,NativeUnrTablePicks.AtClient site p) p [] u,0)) in
  ready i -> owed i -> fit (environment i) -> NativeUnrTableAlive.earlier i init (List.length es) ->
  NativeUnrTableSorted.requests_rows i init (List.length es) (fst R) cmd (src own h) ->
  forall prefix x post first d, es = prefix ++ post ->
  runs (Route.initial i init) prefix x -> runs x post z -> on_client x first ->
  fst first = actual i -> B.client_at i first d -> protected false i first ->
  upcoming i init es z (List.length post).
Proof.
  intros * Ready Ow Fit Earlier Demand. intros * Split Start Rest At First View Safe.
  exact (upcoming_map _ _ _ _ _ _
    (next_entry_from i init es R b site u tau cmd K own h Ready Ow Fit Earlier Demand
      prefix x post first d Split Start Rest At First View Safe) (fun _ _ H => proj1 H)).
Qed.

Lemma upcoming_before : forall i init es z l m, l <= m ->
  upcoming i init es z l -> upcoming i init es z m.
Proof.
  intros * Short (pre & act & tail & r & arm & st & theta & t & own' & s' & id & rs & cont & F &
        Step & Run & Rem & Rest).
  exists pre,act,tail,r,arm,st,theta,t,own',s',id,rs,cont,F.
  destruct Rest as (Arrived & Here & Ok & Hit & Lt).
  exact (conj Step (conj Run (conj Rem (conj Arrived (conj Here (conj Ok (conj Hit
    (Nat.lt_le_trans _ _ _ Lt Short)))))))).
Qed.

End Public.
