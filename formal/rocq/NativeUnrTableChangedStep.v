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
From CppL Require NativeUnrTableCacheOrigin NativeUnrTableBuilder NativeUnrTableStable NativeUnrOpaque NativeCxxOperands NativeUnrBufferAgreement NativeUnrBufferClient.
From CppL Require Import NativeUnrTableRevisit NativeUnrBufferJoin.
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

Lemma response_store : forall i back d p val,
  B.observes i back d -> fetch (response_memory back) p = Some val ->
  exists s, NativeUnrOpaque.store_of (snd d) = Some s /\
    memory s = response_memory back /\ NativeCxxLogic.below (count d) (memory s).
Proof.
  intros i [E [tau raw]] [rho code] p val (_ & _ & _ & [_ Seen] & _) Get.
  cbn [snd] in Seen. destruct raw as [cmd K own h|e K own h| |];try discriminate Get;
    inversion Seen;subst;exists (src own h).
  all: split;[reflexivity|]. all: split;[reflexivity|].
  all:
    exact (NativeUnrTableBuilder.caller_below (actual i) own h _ _ ltac:(assumption) eq_refl).
Qed.

Lemma response_at : forall i w d t back p val,
  P.observes i w d -> snd (A.active (fst w)) = AtClient t back ->
  fetch (response_memory back) p = Some val ->
  exists s, NativeUnrOpaque.store_of (snd d) = Some s /\
    memory s = response_memory back /\ NativeCxxLogic.below (count d) (memory s).
Proof.
  intros i [[ac client sent replies] [|n]] d t back p val View Here Get;
    destruct ac as [b segment];cbn [fst snd A.active] in Here;subst segment.
  - assert (At : B.observes i back d).
    { destruct View as [Base [Eq _]]. rewrite <- Eq. exact Base. }
    exact (response_store _ _ _ _ _ At Get).
  - destruct View as [_ (E & tau & own & h & cmd & K & bits & Eq & End)].
    cbn [fst snd A.active] in Eq. subst back.
    assert (Same : forall m, memory (src own (Nat.iter m ticked h)) = memory (src own h)).
    { induction m;[reflexivity|exact IHm]. }
    change (fetch (memory (src own h)) p = Some val) in Get.
    rewrite <- (Same (S n)) in Get.
    destruct (response_store _ _ _ _ _ End Get) as (s & Read & Store & Valid).
    exists s. split;[exact Read|]. split;[rewrite Store;apply Same|exact Valid].
Qed.

(* A source course can span many physical steps.  Keep the actual
   change, including the reply policy at the first differing step. *)
Definition changed_step i sigma T rows p x e y :=
  exists pi d events last s g t,
    past_to i sigma pi d /\ P.observes i (snd x) d /\
    stepP x = Some (e,y) /\ events <> [] /\
    via i (P.policy (snd x)) d events last /\ P.observes i (snd y) last /\
    NativeUnrOpaque.store_of (snd d) = Some s /\ map_at T rows g s p /\
    root p < count d /\ NativeUnrOpaque.store_of (snd last) = Some t /\
    ~ S.retired (root p) (snd last) /\ fetch (memory t) p <> Some (map_value T rows) /\
    S.damaging i (P.policy (snd x)) d events last T rows p.

Lemma client_seen : forall i p d s,
  B.observes i p d -> NativeUnrOpaque.store_of (snd d) = Some s ->
  memory s = client_memory p.
Proof.
  intros i [E [tau raw]] [rho code] s (_ & _ & _ & [_ Seen] & _) Store.
  cbn [snd] in Seen,Store. inversion Seen;subst;try (injection Store as <-;reflexivity).
  destruct o;try discriminate Store;injection Store as <-;reflexivity.
Qed.

Lemma observed_memory : forall i v d s,
  P.observes i v d -> NativeUnrOpaque.store_of (snd d) = Some s ->
  memory s = client_memory (A.client_point (fst v)).
Proof.
  intros i [y [|m]] d s Seen Store.
  - cbn [P.observes] in Seen. destruct (P.duration y);
      exact (client_seen _ _ _ _ (proj1 Seen) Store).
  - cbn [P.observes] in Seen.
    destruct (snd (A.active y)) as [| |t p];try contradiction.
    destruct Seen as [Same (E & tau & own & h & cmd & K & bits & -> & End)].
    cbn [fst]. rewrite Same,(client_seen _ _ _ _ End Store).
    assert (Kept : forall n, memory (src own (Nat.iter n ticked h)) = memory (src own h)).
    { induction n;[reflexivity|exact IHn]. }
    exact (Kept (S m)).
Qed.

Lemma selected_client : forall i r v d,
  P.observes i v d -> forall a, select r v = Some a ->
  A.client_point (fst a) = A.client_point (fst v).
Proof.
  intros * View a Pick. unfold select in Pick.
  destruct (calling v) as [p|] eqn:Call;[|injection Pick as <-;reflexivity].
  destruct (locate r p) as [site|];[|discriminate]. injection Pick as <-.
  destruct (called _ _ Call) as (b & t & c & rs & u & -> & _).
  exact (eq_sym (proj1 (proj2 View))).
Qed.

Lemma ends_at_client : forall i sigma T rows p r v e t w,
  changed_step i sigma T rows p (r,v) e (t,w) ->
  exists b site back, A.active (fst w) = (b,AtClient site back) /\
    A.client_point (fst w) = back /\
    fetch (client_memory (A.client_point (fst v))) p = Some (map_value T rows) /\
    fetch (client_memory back) p <> Some (map_value T rows).
Proof.
  intros * (pi & d & fs & last & s & g & after & Past & View & Step & _ & _ & End & Store & Map & _ & Image & _ & Lost & _).
  pose proof (map_fetch _ _ _ _ _ Map) as Found.
  rewrite (observed_memory _ _ _ _ View Store) in Found.
  rewrite (observed_memory _ _ _ _ End Image) in Lost.
  destruct (picked _ _ _ _ _ Step) as ([y n] & Pick & Move).
  pose proof (selected_client _ _ _ _ View _ Pick) as Same.
  cbn [fst snd] in Same,Found,Lost. unfold P.stepP,A.stepP in Move.
  destruct (loan_step (A.active y)) as [[j [b seg]]|] eqn:Loan;[|discriminate].
  injection Move as -> <-. destruct seg as [| |site back].
  - exfalso. apply Lost. exact (eq_trans (f_equal (fun c => fetch (client_memory c) p) Same) Found).
  - exfalso. apply Lost. exact (eq_trans (f_equal (fun c => fetch (client_memory c) p) Same) Found).
  - exists b,site,back. exact (conj eq_refl (conj eq_refl (conj Found Lost))).
Qed.

Definition changed_client i sigma (v : P.point) e (w : P.point) p T rows :=
  exists b site back,
    A.active (fst w) = (b,AtClient site back) /\
    A.client_point (fst w) = back /\
    fetch (client_memory (A.client_point (fst v))) p = Some (map_value T rows) /\
    fetch (client_memory back) p <> Some (map_value T rows) /\
    snd v = 0 /\
    ((exists b0 E wait ctx st final, A.active (fst v) = (b0,AtText E wait ctx st) /\
       table_step E ctx st = Some (e,final) /\ receive E wait final = Some (site,back) /\
       exists tau own h K cmd, A.client_point (fst v) = at_host i tau own h cmd K /\ mutates cmd = true) \/
     (exists b0 start pi d, A.active (fst v) = (b0,AtClient start (A.client_point (fst v))) /\
       past_to i sigma pi d /\ B.observes i (A.client_point (fst v)) d /\
       at_table (A.client_point (fst v)) = false /\
       B.stepP (A.client_point (fst v)) = Some (e,back))).

Lemma changed_client_step : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre T rows p r v e t w, List.length pre < n -> runs (initial i sigma) pre (r,v) ->
  changed_step i sigma T rows p (r,v) e (t,w) ->
  changed_client i sigma v e w p T rows.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre T rows p r v e t w Lt Run Change.
  pose proof (text_origin _ _ _ Ready Ow Fit Earlier pre r v (Nat.lt_le_incl _ _ Lt) Run) as Origin.
  destruct (ends_at_client _ _ _ _ _ _ _ _ _ _ Change)
    as (b & site & back & End & Client & Before & After).
  destruct Change as (pi & d & fs & last & s & g & after & Past & View & Step & _).
  destruct (picked _ _ _ _ _ Step) as (a & Pick & Move).
  assert (Skip : a = v).
  { unfold select in Pick. destruct (calling v) as [y|] eqn:Call;[|now injection Pick].
    destruct (locate _ _) as [start|];[|discriminate]. injection Pick as <-.
    destruct (called _ _ Call) as (b0 & site0 & c & rs & u & Eq & Here).
    pose proof (loan_transition _ _ _ Move) as Loan. rewrite End in Loan.
    destruct (off_table _ _ _ _ _ _ _ Loan) as [False _]. congruence. }
  subst a. pose proof (loan_transition _ _ _ Move) as Loan. rewrite End in Loan.
  exists b,site,back. split;[exact End|]. split;[exact Client|]. split;[exact Before|]. split;[exact After|].
  destruct v as [[[b0 [start y|E wait ctx st|start y]] c rs u] [|m]];
    cbn [fst snd A.active A.client_point] in View,Loan,Before|-*;try contradiction.
  - split;[reflexivity|]. left.
    cbn [loan_step segment_step] in Loan.
    destruct (table_step E ctx st) as [[j final]|] eqn:One;[|discriminate].
    unfold deliver in Loan. destruct (receive E wait final) as [[x y]|] eqn:Out;[|discriminate].
    injection Loan as -> _ -> ->. exists b0,E,wait,ctx,st,final.
    split;[reflexivity|]. split;[exact One|]. split;[exact Out|].
    assert (Finish : segment_step (AtText E wait ctx st) = Some (e,AtClient site back)).
    { cbn [segment_step]. rewrite One. unfold deliver. now rewrite Out. }
    destruct (append_by _ _ _ _ _ _ _ _ Origin Finish)
      as (prefix & input & node & located & events & Short & Visits & Memory & Call & Found & Path).
    cbn [fst A.client_point] in Call,Found,Path.
    rewrite <- Memory in Found.
    destruct (prior_call (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ Short Visits Call)
      as (rho & tau & own & h & K & id & args & k & -> & Prior & Base & Owned & Link).
    exists tau,own,h,K,(Invoke id args k). split;[reflexivity|].
    destruct (mutates (Invoke id args k)) eqn:Read;[reflexivity|].
    exfalso. apply After.
    pose proof (proj2 (numbered_run _ _ _ _ _ Visits)) as Low.
    destruct (space (fst input)) as [D m] eqn:Mem.
    rewrite (proj2 (read_return_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Base Mem Low Link Read Found Path)).
    exact Before.
  - destruct (off_table _ _ _ _ _ _ _ Loan) as [Off ClientStep].
    split;[reflexivity|]. right. exists b0,start,pi,d.
    assert (Same : c = y) by exact (proj1 (proj2 View)). subst c.
    exact (conj eq_refl (conj Past (conj (proj1 View) (conj Off ClientStep)))).
  - destruct (off_table _ _ _ _ _ _ _ Loan) as [_ ClientStep].
    destruct View as [Same (E & tau & own & h & cmd & K & bits & Eq & _)].
    cbn [A.client_point A.active snd] in Same,Eq. subst c y.
    injection ClientStep as _ <-. exfalso. apply After. exact Before.
Qed.

Definition changed_on i sigma T rows p x post z :=
  exists pre y e w rest, post = pre ++ e :: rest /\ runs x pre y /\
    changed_step i sigma T rows p y e w /\ changed_client i sigma (snd y) e (snd w) p T rows /\ runs w rest z.

Lemma first_changed_step : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) -> earlier i sigma n -> receivers_before i sigma n ->
  forall x es z, runs x es z ->
  forall pre pi d s T rows p g t,
  runs (initial i sigma) pre x -> List.length pre + List.length es <= n ->
  past_to i sigma pi d -> P.observes i (snd x) d ->
  NativeUnrOpaque.store_of (snd d) = Some s -> map_at T rows g s p ->
  version p = None -> root p < count d ->
  (forall last, P.observes i (snd z) last -> NativeUnrOpaque.store_of (snd last) = Some t /\
    ~ S.retired (root p) (snd last)) ->
  fetch (memory t) p <> Some (map_value T rows) ->
  changed_on i sigma T rows p x es z.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs x es z Run.
  induction Run as [x|[r v] e [u w] es z One Tail IH];
    intros pre pi d s T rows p g t Prefix Len Past View Store Map Plain Low Live Lost.
  - destruct (Live _ View) as [Final _]. rewrite Store in Final. injection Final as ->.
    exact (False_rect _ (Lost (map_fetch _ _ _ _ _ Map))).
  - cbn [List.length] in Len.
    destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View One
      (Earlier pi pre r v d ltac:(lia) Prefix Past View)) as (events & d' & Path & Next & Quiet).
    destruct (continued _ _ _ _ _ _ _ Ready Past Path) as [Le [theta Moved]].
    pose proof (one_more _ _ _ _ _ Prefix One) as Through.
    assert (Bound : List.length (pre ++ [e]) + List.length es <= n)
      by (rewrite length_app;cbn [List.length];lia).
    pose proof (Nat.lt_le_trans _ _ _ Low Le) as Later.
    destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Tail _ _ _ Through Bound Moved Next)
      as (rho & last & _ & Final & Keep).
    pose proof (proj1 (Keep _ Later (proj2 (Live _ Final)))) as Alive.
    assert (After : exists s', NativeUnrOpaque.store_of (snd d') = Some s').
    { destruct (snd d');[eexists;reflexivity|eexists;reflexivity|exact (False_rect _ (Alive I))]. }
    destruct After as [s' Image].
    destruct (S.current_map T rows s' p Plain) as [[g' Same]|Bad].
    + destruct (IH _ _ _ _ _ _ _ _ _ Through Bound Moved Next Image Same Plain Later Live Lost)
        as (before & y & j & out & rest & -> & Steps & Change & Finish).
      exists (e::before),y,j,out,rest. split;[reflexivity|]. split;[econstructor;eassumption|].
      exact (conj Change Finish).
    + exists [],(r,v),e,(u,w),es. split;[reflexivity|]. split;[constructor|].
      assert (Changed : changed_step i sigma T rows p (r,v) e (u,w)).
      { exists pi,d,events,d',s,g,s'. split;[exact Past|]. split;[exact View|]. split;[exact One|].
        split.
        { intro Nil. subst events. inversion Path;subst. rewrite Store in Image. injection Image as ->.
          exact (Bad (map_fetch _ _ _ _ _ Map)). }
        split;[exact Path|]. split;[exact Next|]. split;[exact Store|]. split;[exact Map|].
        split;[exact Low|]. split;[exact Image|]. split;[exact Alive|]. split;[exact Bad|].
        refine (S.damage_course _ _ _ _ _ Path _ _ _ _ _ _ Store Image Map Plain Low _ Bad).
        intro Retired. apply Alive.
        assert (Reach : exists G, led i G d).
        { clear -Past. induction Past as [|x j y Start [G Lead] Edge].
          - eexists;constructor.
          - eexists. eapply LedNext;[exact Lead|exact Edge]. }
        destruct Reach as [G Lead]. exact (S.retired_along _ _ _ _ _ Path G _ Ow Lead (or_introl Retired)). }
      exact (conj Changed (conj (changed_client_step Empty _ _ _ Ready Ow Fit Earlier Inputs
        pre _ _ _ _ _ _ _ _ ltac:(lia) Prefix Changed) Tail)).
Qed.

Lemma response_change : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) -> earlier i sigma n -> receivers_before i sigma n ->
  forall prefix x post z t back p T rows s,
  runs (initial i sigma) prefix x -> runs x post z ->
  List.length prefix + List.length post <= n ->
  snd (A.active (fst (snd x))) = AtClient t back ->
  version p = None -> fetch (response_memory back) p = Some (map_value T rows) ->
  (forall last, P.observes i (snd z) last -> NativeUnrOpaque.store_of (snd last) = Some s /\
    ~ S.retired (root p) (snd last)) ->
  fetch (memory s) p <> Some (map_value T rows) ->
  changed_on i sigma T rows p x post z.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs prefix x post z t back p [k v order] rows s Prefix Path Bound At Plain Got End Lost.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  destruct (response_at _ _ _ _ _ _ _ View At Got) as (state & Store & Eq & Low).
  rewrite <- Eq in Got.
  destruct (fetched_rows state p order k v rows Got) as (g & Map).
  exact (first_changed_step Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Path _ _ _ _ _ _ _ _ _
    Prefix Bound Past View Store Map Plain (NativeCxxLogic.fetch_root _ _ _ _ Got Low) End Lost).
Qed.
