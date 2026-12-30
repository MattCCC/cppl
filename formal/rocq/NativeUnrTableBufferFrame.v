From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxHeapLogic NativeCxxSemantics NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelLinearState NativeKernelEncoding NativeKernelObjects NativeKernelOrderedTable
  NativeKernelOrderedTableRotate NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting
  NativeUnrTableAllocation NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableIterators NativeUnrTableAgreement.
From CppL Require NativeUnrBufferSource NativeUnrLibrary NativeUnrTableLogic.
From CppL Require Import NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin.
From CppL Require Import NativeUnrTableCompared NativeUnrTableHeaderFrame NativeUnrTableCopyFrame
  NativeUnrTableStored NativeUnrTableDonors NativeUnrTableCopyReceipt NativeUnrTableAddressPath NativeUnrTableReclamation
  NativeUnrTableRegionUpdate NativeUnrTableSecured.
From CppL Require NativeUnrTableCacheTag NativeUnrTableCache NativeUnrTableCacheRegions NativeKernelLinearValues.
From CppL Require NativeKernelObjectMatch NativeUnrRun NativeUnrMarks NativeUnrSource.
From CppL Require NativeKernelProjectionApart NativeUnrTableCacheOrigin NativeUnrTableBuilder NativeUnrTableStable NativeUnrOpaque NativeCxxOperands NativeUnrBufferAgreement NativeUnrBufferClient.
From CppL Require Import NativeUnrTableRevisit NativeUnrBufferJoin.
From CppL Require Import NativeUnrTableWriteFrame.
From CppL Require Import NativeUnrTableChangedStep.
From CppL Require NativeUnrBufferExecution NativeUnrBufferReturn NativeUnrBufferSteps NativeUnrBufferClosed.
Module Member := NativeUnrBufferExecution.
Module Frame := NativeUnrBufferReturn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation store R := (memory (space R)).

Definition pending_frame i (p : B.point) :=
  match snd (snd p) with
  | H.PInside m _ => Frame.member_frame i m
  | _ => True
  end.

Lemma entered_frame : forall i sigma pi E tau j args k K own h d,
  ready i -> past_to i sigma pi d ->
  B.observes i (E,(tau,H.PRunning (Invoke j args k) K own h)) d ->
  join own j args = H.JMember -> Frame.member_frame i (H.Pending j args k K own h).
Proof.
  intros * Ready Past View Join.
  pose proof (proj1 View) as Eq. cbn [fst] in Eq. subst E.
  pose proof (running_source i tau own h (Invoke j args k) K _ View) as Eq. subst d.
  destruct View as (_ & Ow & Fit & [_ Seen] & G & Lead & Accounts & Tags).
  cbn [snd] in Seen. inversion Seen as [cmd stack holds st T| | |];subst.
  destruct (Member.buffer_member_frame i tau (H.Pending j args k K own h) G
    Ow Fit T Lead Accounts Tags Join) as [(es & z & Course & Bad)|[_ Retained]].
  - destruct (continued _ _ _ _ _ _ _ Ready Past Course) as [_ [rho Reached]].
    exfalso. destruct Bad as [Lost|(g & Le & Stray)].
    + exact (proj2 (call_paces i sigma Ready rho) z Reached Lost).
    + apply (NativeUnrBufferClosed.buffer_stays i sigma rho z Ready Reached).
      exists i,g. exact (conj Ow (conj Fit (conj Le Stray))).
  - exact Retained.
Qed.

Lemma inside_frame : forall i sigma pi E tau m x d e z,
  let p := ((E,(tau,H.PInside m x)) : B.point) in
  ready i -> past_to i sigma pi d -> B.observes i p d -> Frame.member_frame i m ->
  B.stepP p = Some (e,z) ->
  pending_frame i z /\ Frame.retains_cells (client_memory p) (client_memory z).
Proof.
  intros i sigma pi E tau m x d e z p Ready Past (Eq & _ & _ & [_ Seen] & Back) Keep Step.
  unfold p in *. clear p. cbn [fst snd] in Eq,Seen,Back. subst E.
  assert (History : exists gs ns, bruns (actual i) (NativeUnrBufferSource.kernel_buffer (actual i))
    (B.started_at (actual i) m) gs ns x).
  { inversion Seen;subst. assumption. }
  destruct History as (gs & ns & Run).
  assert (Cases : (exists o, x = BStopped o) \/ forall o, x <> BStopped o)
    by (destruct x;[right|right|left;eexists;reflexivity];discriminate).
  destruct Cases as [[o ->]|Running].
  - destruct (Back _ _ _ Run _ _ Step) as (fs & d' & _ & Path & [[_ End] _] & _).
    specialize (Keep _ _ _ Run).
    destruct o as [h r|h ex| |];try contradiction.
    + cbv beta iota zeta delta [B.stepP B.advance H.ppace fst snd H.pstep H.pleave H.parranges] in Step.
      destruct (H.j_back _ h r) as [[[val own] h']|] eqn:Hand.
      * injection Step as <- <-. split;[exact I|exact (Keep _ _ _ eq_refl)].
      * injection Step as <- <-.
        destruct (continued _ _ _ _ _ _ _ Ready Past Path) as [_ [rho Reached]].
        exfalso. apply (proj2 (call_paces i sigma Ready rho) d' Reached).
        cbn [snd H.pwrong] in End. inversion End;subst. now left.
    + cbv beta iota zeta delta [B.stepP B.advance H.ppace fst snd H.pstep H.pleave H.parranges] in Step.
      injection Step as <- <-. exact (conj I Keep).
  - unfold B.stepP,B.advance,H.ppace in Step. cbn [fst snd H.pstep H.parranges] in Step.
    destruct (H.pleave _ _ _ _ _) as [[j q]|] eqn:Leave;[|discriminate].
    injection Step as <- <-.
    assert (Ends : H.ends_well (actual i) (NativeUnrBufferSource.kernel_buffer (actual i)) x)
      by (inversion Seen;subst;assumption).
    destruct (H.inner_step _ _ _ _ _ _ _ Ends Running Leave) as (x' & _ & -> & _).
    split;[exact Keep|apply Frame.retains_same].
Qed.

Lemma member_transfer : forall i sigma pi p d e q,
  ready i -> past_to i sigma pi d -> B.observes i p d -> pending_frame i p ->
  H.outside join (snd (snd p)) = false -> B.stepP p = Some (e,q) ->
  pending_frame i q /\ Frame.retains_cells (client_memory p) (client_memory q).
Proof.
  intros i sigma pi [E [tau [cmd K own h|err K own h|m x|o]]] d e q Ready Past View FrameIn Inside Step;
    try discriminate Inside; try discriminate Step.
  2: { exact (inside_frame _ _ _ _ _ _ _ _ _ _ Ready Past View FrameIn Step). }
  destruct cmd;try discriminate Inside. cbn [snd H.outside] in Inside.
  destruct (join own i0 args) eqn:Join;try discriminate Inside.
  pose proof (entered_frame _ _ _ _ _ _ _ _ _ _ _ _ Ready Past View Join) as Started.
  unfold B.stepP,B.advance,H.ppace in Step. cbn [fst snd H.pstep H.parranges H.pperform] in Step.
  rewrite Join in Step. injection Step as <- <-.
  split;[exact Started|apply Frame.retains_same].
Qed.

Lemma outside_buffer : forall i p e q,
  H.outside join (snd (snd p)) = true -> B.stepP p = Some (e,q) -> pending_frame i q.
Proof.
  intros i [E [tau p]] e q Out Step.
  unfold B.stepP,B.advance,H.ppace in Step. cbn [fst snd] in Step.
  destruct (H.pstep _ _ _ _ _ _ _ _) as [[j y]|] eqn:Move;[|discriminate].
  injection Step as <- <-.
  pose proof (proj2 (NativeUnrBufferSteps.client_cells _ _ _ _ _ _ _ _ _ _ Out Move)) as Valid.
  destruct y;try contradiction;exact I.
Qed.

Lemma resumed_outside : forall i E wait final site back,
  receive E wait final = Some (site,back) -> pending_frame i back.
Proof.
  intros i E wait [m tau code|] site back Receive;[|discriminate].
  destruct code as [| |result];try discriminate.
  destruct result;try discriminate.
  all: cbn [receive receive_site] in Receive;unfold resume_site in Receive;
    destruct (read_end _ _ _) as [[[saved r] digits]|];[|discriminate];
    injection Receive as _ <-;destruct r;exact I.
Qed.

Definition buffer_at_client i (v : P.point) :=
  match snd (A.active (fst v)) with
  | AtSite _ _ => False
  | AtClient _ p => pending_frame i p
  | AtText _ _ _ _ => True
  end.

Theorem routed_frame : forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> forall es r v, List.length es <= n ->
  runs (initial i sigma) es (r,v) -> buffer_at_client i v.
Proof.
  intros * Ready Ow Fit Earlier.
  refine (routed_induction i sigma n Ready Ow Fit Earlier (fun _ => buffer_at_client i) I _).
  intros pre pi r v d e t w Lt Run Past View Kept Step.
  destruct (picked _ _ _ _ _ Step) as (x & Pick & One).
  pose proof (loan_transition _ _ _ One) as Loan.
  destruct w as [[[b' target] z notes replies] ticks].
  unfold select in Pick. destruct (calling v) as [p|] eqn:Call.
  - destruct (locate _ _) as [s|] eqn:Found;[|discriminate]. injection Pick as <-.
    destruct (called _ _ Call) as (b & old & c & rs & u & Eq & Table).
    cbn [launch A.outside fst A.active loan_step] in Loan. rewrite Table in Loan.
    destruct (A.launch_text _ _ _ _ _ _ Loan) as [_ (E & wait & ctx & st & Eq')].
    subst target. exact I.
  - injection Pick as <-.
    destruct v as [[[b [s p|E wait ctx st|s p]] c rs u] m];[contradiction| |].
    + cbn [fst A.active loan_step] in Loan.
      destruct (segment_step _) as [[ev segment']|] eqn:Inner;[|discriminate].
      injection Loan as -> _ ->. cbn [segment_step] in Inner.
      destruct (table_step E ctx st) as [[j final]|];[|discriminate].
      unfold deliver in Inner. destruct (receive E wait final) as [[site back]|] eqn:Receive.
      * injection Inner as _ <-. exact (resumed_outside _ _ _ _ _ _ Receive).
      * injection Inner as _ <-. exact I.
    + pose proof (no_pending_call _ _ _ _ _ _ _ _ _ View Call) as Off.
      destruct (A.outside_move _ _ _ _ _ _ Off Loan) as (site & q & -> & Move).
      destruct (H.outside join (snd (snd p))) eqn:Out.
      * exact (outside_buffer _ _ _ _ Out Move).
      * destruct m as [|m].
        -- destruct View as [Base [Same _]]. cbn [A.client_point] in Base,Same. subst c.
           exact (proj1 (member_transfer _ _ _ _ _ _ _ Ready Past Base Kept Out Move)).
        -- destruct (proj2 View) as (Ep & tau & own & h & cmd & K & bits & -> & _). discriminate.
Qed.

(* Optional and expected payloads are ordinary projections of the
   root object. A vector element would require the buffer's own frame. *)
Definition outside_vector (p : place) : Prop :=
  match NativeCxxValue.path p with PIdx _ :: _ => False | _ => True end.

Lemma retains_map : forall M N p T rows,
  Frame.retains_cells M N -> outside_vector p -> fetch M p = Some (map_value T rows) ->
  fetch N p = Some (map_value T rows).
Proof.
  intros * Keep Outside Get. unfold fetch in Get|-*.
  destruct (lookup (root p) M) as [[g v]|] eqn:Look;[|discriminate].
  assert (NotVec : forall t xs, v <> VVec t xs).
  { intros t xs ->. destruct (current p _) eqn:Cur;[|discriminate].
    unfold outside_vector in Outside.
    destruct (NativeCxxValue.path p) as [|j rest];[discriminate|].
    destruct j;try contradiction;discriminate. }
  rewrite (Keep _ _ _ Look NotVec). exact Get.
Qed.

Definition direct_change i sigma client p T rows e :=
  exists pi G tau K s b q w k N g,
    let d := (tau,Running (Write b q w k) K s) in
    e = ChangeCell b q w /\ past_to i sigma pi d /\ led i G d /\ B.observes i client d /\
    map_at T rows g s p /\ assign b (memory s) q w = Some N /\
    fetch N p <> Some (map_value T rows) /\
    root p = root q /\ NativeKernelProjectionApart.divergent
      (NativeCxxValue.path q) (NativeCxxValue.path p) = false.

Lemma direct_client_change : forall i sigma pi p d e q fs z s T rows addr g,
  version addr = None -> ready i -> past_to i sigma pi d -> B.observes i p d ->
  H.outside join (snd (snd p)) = true -> B.stepP p = Some (e,q) ->
  via i (B.policy p) d fs z -> fs <> [] -> ~ S.retired (root addr) (snd z) ->
  NativeUnrOpaque.store_of (snd d) = Some s -> map_at T rows g s addr ->
  root addr < count d -> fetch (client_memory q) addr <> Some (map_value T rows) ->
  direct_change i sigma p addr T rows e.
Proof.
  intros i sigma pi p d e q fs z s T rows addr g Plain Ready Past View Out Step Path NE Live Store Map Low Lost.
  destruct (client_pace _ _ _ _ _ _ _ Ready Past View Out Step) as (G & d' & Lead & Pace & Image).
  pose proof (proj1 (proj2 View)) as Ow.
  assert (Tail : exists rest, fs = e :: rest /\ via i (B.policy p) d' rest z).
  { inversion Path as [|? j ? es ? First];subst;[contradiction|].
    rewrite Pace in First. injection First as <- <-. exists es. now split. }
  destruct Tail as (rest & -> & Tail).
  assert (Alive : ~ S.retired (root addr) (snd d')).
  { intro Dead. apply Live. exact (S.retired_along _ _ _ _ _ Tail _ _ Ow
      (LedNext i G d _ _ _ Lead Pace) (or_intror Dead)). }
  assert (After : exists t, NativeUnrOpaque.store_of (snd d') = Some t /\ memory t = client_memory q).
  { destruct Image as [_ Seen]. destruct q as [E [rho code]],d' as [tau last].
    cbn [snd] in Alive,Seen|-*. inversion Seen;subst;try (eexists;split;reflexivity).
    exfalso. apply Alive. exact I. }
  destruct After as (t & Read & Memory).
  assert (Single : via i (B.policy p) d [e] d') by (econstructor;[exact Pace|constructor]).
  assert (Harm : S.damaging i (B.policy p) d [e] d' T rows addr).
  { eapply (S.damage_course _ _ _ _ _ Single _ _ _ _ _ _ Store Read Map Plain Low).
    - intro Retired. apply Alive. exact (S.retired_along _ _ _ _ _ Single _ _ Ow Lead (or_introl Retired)).
    - rewrite Memory. exact Lost. }
  destruct Harm as (pre & suffix & tau & K & x & b & l & v & k & N & j & Split & Before & _ & Hit).
  destruct pre as [|first pre];[|injection Split as _ Bad;destruct pre;discriminate].
  injection Split as -> _. inversion Before;subst.
  exists pi,G,tau,K,x,b,l,v,k,N,j. exact (conj eq_refl (conj Past (conj Lead (conj View Hit)))).
Qed.

Lemma routed_join : forall x es y fs z, runs x es y -> runs y fs z -> runs x (es ++ fs) z.
Proof.
  intros * Run Tail. induction Run as [start|start j mid events stop Step Rest IH];[exact Tail|].
  econstructor;[exact Step|exact (IH Tail)].
Qed.

Lemma client_store : forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> forall es y e w addr T rows, version addr = None -> outside_vector addr ->
  List.length es <= n -> runs (initial i sigma) es y ->
  changed_step i sigma T rows addr y e w ->
  changed_client i sigma (snd y) e (snd w) addr T rows ->
  forall b start, A.active (fst (snd y)) = (b,AtClient start (A.client_point (fst (snd y)))) ->
  let p := A.client_point (fst (snd y)) in
  H.outside join (snd (snd p)) = true /\ direct_change i sigma p addr T rows e.
Proof.
  intros i sigma n Ready Ow Fit Earlier es [r v] e w addr T rows Plain Object Bound Path
    (pi & d & fs & z & s & g & t & Past & View & Step & NE & Follow & End & Store & Map & Low & Image & Live & _)
    (b' & site & back & Exit & Eq & Get & Lost & Empty & Cases) b start Here p.
  cbn [snd] in Here,Get,Empty,Cases,View,Follow,p.
  destruct Cases as [(b0 & E & wait & ctx & st & final & Text & _)|(b0 & s0 & rho & d0 & Active & _ & _ & Off & Move)].
  { rewrite Here in Text. discriminate. }
  assert (Base : B.observes i p d).
  { unfold p. destruct v as [u [|num]];[|discriminate].
    change (if P.duration u then P.returning i u d else A.observes i u d) in View.
    destruct (P.duration u);exact (proj1 View). }
  assert (Via : via i (B.policy p) d fs z).
  { unfold P.policy,A.policy in Follow. rewrite Here in Follow. exact Follow. }
  destruct (H.outside join (snd (snd p))) eqn:Out.
  - split;[reflexivity|]. exact (direct_client_change i sigma pi p d e back fs z s T rows addr g
      Plain Ready Past Base Out Move Via NE Live Store Map Low Lost).
  - pose proof (routed_frame _ _ _ Ready Ow Fit Earlier _ _ _ Bound Path) as Keep.
    unfold buffer_at_client in Keep. rewrite Here in Keep.
    pose proof (proj2 (member_transfer _ _ _ _ _ _ _ Ready Past Base Keep Out Move)) as Stable.
    exfalso. exact (Lost (retains_map _ _ _ _ _ Stable Object Get)).
Qed.

Lemma client_assignment : forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> forall es y e w a f T rows,
  List.length es <= n -> runs (initial i sigma) es y ->
  changed_step i sigma T rows (field a f) y e w ->
  changed_client i sigma (snd y) e (snd w) (field a f) T rows ->
  forall b start, A.active (fst (snd y)) = (b,AtClient start (A.client_point (fst (snd y)))) ->
  let p := A.client_point (fst (snd y)) in
  H.outside join (snd (snd p)) = true /\ direct_change i sigma p (field a f) T rows e.
Proof.
  intros * Ready Ow Fit Earlier es y e w a f T rows.
  apply (client_store _ _ _ Ready Ow Fit Earlier);[reflexivity|exact I].
Qed.
