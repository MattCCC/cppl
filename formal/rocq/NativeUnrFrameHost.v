(* Project the client storage of the routed host. A table step may release
   its own nodes. Only the steps of the client can release a frame block. *)
From Stdlib Require Import List ZArith Arith Bool.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrScope NativeUnrAnswering
  NativeUnrBufferMachine NativeUnrBufferJoin NativeUnrTableMachine NativeUnrTableNames
  NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection NativeUnrTableLoan
  NativeUnrTableRouting.
From CppL Require NativeUnrTableWriteFrame NativeUnrTableAlive NativeUnrTableSorted
  NativeUnrPublishedHeap NativeUnrMemberStorage NativeUnrIntegratedExecution
  NativeUnrFrameHistory NativeUnrFrameBlocks NativeUnrFrameRepresentation NativeUnrBufferExecution
  NativeUnrBufferClosed NativeUnrHostWithin NativeUnrSortedHost.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module W := NativeUnrTableWriteFrame.
Module L := NativeUnrPublishedHeap.
Module S := NativeUnrMemberStorage.
Module R := NativeUnrFrameHistory.
Module Cells := NativeUnrFrameBlocks.
Module X := NativeUnrIntegratedExecution.

Local Abbreviation raw p := (snd (snd (p : B.point))).
Local Abbreviation suspended v := (A.client_point (fst (v : P.point))).
Local Abbreviation entry w := (H.p_store (saved_call w)).
Local Abbreviation walks := (walk Q.point event Q.stepP).

Definition linked (v : P.point) :=
  let p := suspended v in
  match snd (A.active (fst v)) with
  | AtSite _ _ => False
  | AtClient _ q => p = q
  | AtText _ w _ _ => at_table p = true /\
      exists cmd K own, raw p = H.PRunning cmd K own (entry w)
  end.

Definition retained h g :=
  R.unchanged h g /\ (numbered h -> numbered g /\ forall base, S.since base h -> S.since base g) /\
  forall E f, Cells.backed E f h -> Cells.backed E f g.

Local Lemma changed : forall own b h p v g,
  NativeUnrBufferClient.assigned own b h p v = Some g -> retained h g.
Proof.
  intros * Step. split; [exact (R.client_write _ _ _ _ _ _ Step)|].
  split; [exact (L.assignment_effect _ _ _ _ _ _ Step)|].
  intros E f. exact (Cells.assign_at _ _ _ _ _ _ _ _ Step).
Qed.

Local Lemma on_reply : forall w g, W.updated w g -> retained (entry w) g.
Proof.
  intros w g [->|[(v & Write)|(q & key & idx & kv & moved & x & _ & _ & Take & Write)]].
  - split; [split; reflexivity|]. split; auto.
  - exact (changed _ _ _ _ _ _ Write).
  - destruct (changed _ _ _ _ _ _ Take) as [[Time Keys] [First OldSize]].
    destruct (changed _ _ _ _ _ _ Write) as [[Next Names] [Second NewSize]].
    split; [split; congruence|]. split; [|exact (fun E f Fits => NewSize E f (OldSize E f Fits))].
    intro Old.
    destruct (First Old) as [Mid Before]. destruct (Second Mid) as [End After].
    exact (conj End (fun s Trace => After s (Before s Trace))).
Qed.

Definition returned h p :=
  exists g, R.here p = Some g /\ retained h g /\ L.present (raw p) = numbered g /\
    (forall base, L.storage_trace base (raw p) = S.since base g) /\
    match raw p with H.PRunning _ _ _ _ | H.PUnwound _ _ _ _ => True | _ => False end.

Local Lemma receive_client : forall E w st s p, receive E w st = Some (s,p) ->
  returned (entry w) p.
Proof.
  intros E w [m tau code|] s p Reply; [|discriminate].
  destruct code as [| |result]; try discriminate.
  destruct result; try discriminate.
  all: cbn [receive receive_site] in Reply; unfold resume_site in Reply;
    destruct (read_end _ _ _) as [[[g r] digits]|] eqn:Read; [|discriminate];
    injection Reply as _ <-; pose proof (on_reply _ _ (W.read_update _ _ _ _ _ _ Read)) as Kept;
    destruct r.
  all: eexists; split; [reflexivity|]; split; [exact Kept|]; split; [reflexivity|]; split; [reflexivity|exact I].
Qed.

Local Ltac cases_of Step :=
  repeat lazymatch type of Step with
  | (match ?x with _ => _ end = _) => destruct x
  | (None = Some _) => discriminate Step
  end.

Local Lemma save_client : forall s p w x, dispatch_site s p = Some (w,x) ->
  exists cmd K own, raw p = H.PRunning cmd K own (entry w).
Proof.
  intros * Call. unfold dispatch_site in Call. cases_of Call.
  all: try unfold iterator_site in Call; try unfold insert_site in Call;
    try unfold query_site in Call; try unfold term_site in Call;
    cbn [snd] in Call; cases_of Call.
  all: injection Call as <- _; do 3 eexists; reflexivity.
Qed.

Definition handoff p q :=
  p = q \/ exists cmd K own h, raw p = H.PRunning cmd K own h /\ returned h q.

Definition transition p e q :=
  (at_table p = false /\ B.stepP p = Some (e,q)) \/ (at_table p = true /\ handoff p q).

Local Lemma launch_client : forall b s p e a, at_table p = true ->
  loan_step (b,AtClient s p) = Some (e,a) ->
  forall rs u n, let y := A.Point (b,AtClient s p) p rs u in
  linked (A.advance y e a,n) /\ transition p e (A.client_point (A.advance y e a)).
Proof.
  intros * At Step rs u n y. cbn [loan_step] in Step. rewrite At in Step.
  cbn [segment_step] in Step. unfold forward,launch_site in Step.
  destruct (dispatch_site s p) as [[m x]|] eqn:Call; [|discriminate].
  destruct (tstep _ _ _) as [[j z]|]; [|discriminate].
  destruct (context_at s m), (NativeUnrTableQuestions.table_clock z); try discriminate.
  injection Step as _ <-.
  split; [exact (conj At (save_client _ _ _ _ Call))|now right; split; [|left]].
Qed.

Local Lemma posted : forall v e z, P.stepP v = Some (e,z) -> linked v ->
  linked z /\ transition (suspended v) e (suspended z).
Proof.
  intros [[[b [s p|E w ctx st|s p]] c rs u] n] e z Step Link; [contradiction| |].
  all: unfold P.stepP,A.stepP in Step; cbn [A.active] in Step.
  - cbn [linked fst snd A.active A.client_point] in Link.
    destruct Link as [At (cmd & K & own & Eq)].
    cbn [loan_step segment_step] in Step.
    destruct (table_step E ctx st) as [[j x]|]; [|discriminate].
    injection Step as -> <-. unfold deliver.
    destruct (receive E w x) as [[t q]|] eqn:Reply.
    + split; [reflexivity|]. right. split; [exact At|]. right.
      exists cmd,K,own,(entry w). exact (conj Eq (receive_client _ _ _ _ _ Reply)).
    + split; [exact (conj At (ex_intro _ cmd (ex_intro _ K (ex_intro _ own Eq))))|].
      right. split; [exact At|now left].
  - change (c = p) in Link. subst c.
    destruct (loan_step (b,AtClient s p)) as [[j [a x]]|] eqn:Loan; [|discriminate].
    injection Step as -> <-. destruct (at_table p) eqn:At.
    + exact (launch_client _ _ _ _ _ At Loan rs u _).
    + destruct (A.outside_move _ _ _ _ _ _ At Loan) as (t & q & -> & Move).
      split; [reflexivity|left; exact (conj At Move)].
Qed.

Lemma routed : forall r v e t w, Q.stepP (r,v) = Some (e,(t,w)) -> linked v ->
  linked w /\ transition (suspended v) e (suspended w).
Proof.
  intros * Step Link. destruct (Q.picked _ _ _ _ _ Step) as (a & Pick & Move).
  unfold Q.select in Pick. destruct (Q.calling v) as [p|] eqn:Call.
  - destruct (Q.locate _ _) as [s|]; [|discriminate]. injection Pick as <-.
    destruct (Q.called _ _ Call) as (b & t' & c & rs & u & -> & At).
    change (c = p) in Link. subst c. exact (posted _ _ _ Move eq_refl).
  - injection Pick as <-. exact (posted _ _ _ Move Link).
Qed.

Local Abbreviation base := (H.bare (State [] 0)).
Definition issued p := L.present (raw p) /\ L.storage_trace base (raw p).

Lemma next_store : forall p e q, transition p e q -> issued p ->
  issued q /\ L.continues (raw p) (raw q).
Proof.
  intros * [[Off Step]|[At [->|(cmd & K & own & h & Eq & g & Here & [_ [Keep _]] & Good & Trace & _)]]]
    [Names Past].
  - destruct (L.numbered_step _ _ _ Step Names) as [Next More].
    split; [split; [|exact (More _ Past)]|exact More].
    destruct (raw q); first [exact Next|exact I].
  - exact (conj (conj Names Past) (fun _ Old => Old)).
  - rewrite Eq in Names,Past |- *. destruct (Keep Names) as [Next More].
    split; [split; [now rewrite Good|rewrite Trace;exact (More _ Past)]|].
    intros s Old. rewrite Trace. exact (More s Old).
Qed.

Definition coherent (v : P.point) := linked v /\ issued (suspended v).

Local Lemma coherent_run : forall i init es y, walks (Q.initial i init) es y ->
  coherent (snd y).
Proof.
  intros i init es y Path.
  assert (Kept : forall x gs z, walks x gs z -> coherent (snd x) -> coherent (snd z)).
  { intros * Run. induction Run as [x|[r v] e [t w] fs z Step Tail IH]; [trivial|].
    intros [Link Old]. destruct (routed _ _ _ _ _ Step Link) as [Next One].
    exact (IH (conj Next (proj1 (next_store _ _ _ One Old)))). }
  apply (Kept _ _ _ Path).
  exact (conj eq_refl (conj (numbered_none _ _ _ _ _) (conj (L.ScopeHistory.Idle _) (fun _ H => H)))).
Qed.

(* Use the source prefix beside this client. There is no need to assume
   that a future table call will be supplied with a receiver. *)
Local Abbreviation past i init pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i init) d).

Local Lemma defined_client : forall i init pi d p e q,
  ready i -> past i init pi d -> B.observes i p d ->
  B.stepP p = Some (e,q) -> defined e.
Proof.
  intros * Ready Past View Step.
  destruct (NativeUnrBufferExecution.buffer_simulates _ _ _ _ _ View Step)
    as [(fs & z & Path & Bad)|[[Next _]|(fs & z & _ & Path & Next & _)]].
  - destruct (NativeUnrTableAlive.continued _ _ _ _ _ _ _ Ready Past Path)
      as [_ [rho Reached]]. exfalso. destruct Bad as [Lost|Stray].
    + exact (proj2 (call_paces i init Ready rho) z Reached Lost).
    + exact (NativeUnrBufferClosed.buffer_stays i init rho z Ready Reached Stray).
  - exact (B.safe _ _ _ _ _ Step Next (proj2 (call_paces i init Ready pi) d Past)).
  - destruct (NativeUnrTableAlive.continued _ _ _ _ _ _ _ Ready Past Path)
      as [_ [rho Reached]].
    exact (B.safe _ _ _ _ _ Step Next (proj2 (call_paces i init Ready rho) z Reached)).
Qed.

Definition layout p := X.frame_layout (Within B.point p).

Local Lemma observed_layout : forall i p d, B.observes i p d -> layout p.
Proof.
  intros i [E [tau p]] [rho d] (Eq & _ & _ & [_ Seen] & _).
  cbn [fst snd] in Eq,Seen. subst E.
  destruct p; try exact I; apply NativeUnrFrameRepresentation.represented;
    inversion Seen; subst; match goal with HT : H.tidy _ _ _ |- _ => exact (proj1 HT) end.
Qed.

Local Lemma observed_permissions : forall i init pi d p,
  ready i -> past i init pi d -> B.observes i p d -> issued p ->
  L.memory_at (Within B.point p).
Proof.
  intros i init pi [rho d] [E [tau p]] Ready Past View [Names Old].
  assert (Live : L.resident (Within B.point (E,(tau,p)))).
  { split; [exact Names|].
    destruct View as (Eq & _ & _ & [_ Seen] & _). cbn [fst snd] in Eq,Seen. subst E.
    destruct p; [| | |exact I]; try solve [inversion Seen; assumption].
    split; [exact Old|]. intros rest z Run. exact (proj2 (L.numbered_walk _ _ _ Run Names)). }
  split; [exact Live|]. apply (L.can_step _ _ _ Live). intros op Bad.
  exact (defined_client _ _ _ _ _ _ _ Ready Past View Bad).
Qed.

Definition physical (v : P.point) :=
  let p := suspended v in coherent v /\ layout p /\ L.permitted (raw p) /\
    (snd v = 0 -> L.resident (Within B.point p)).

Theorem prefix : forall f s es r v,
  start T.sorted_table source_octets f s ->
  NativeUnrTarget.path T.sorted_table s es (Within Q.point (r,v)) -> physical v.
Proof.
  intros f s es r [y n] Start Path.
  pose proof (proj1 (T.same_table_paths f s Start es _) Path) as Run.
  destruct (T.table_prefix _ _ _ _ Start Run)
    as (i & init & pi & rest & d & _ & _ & _ & Ow & Made & Match & Walk & View & _).
  pose proof (coherent_run _ _ _ _ Walk) as Kept. split; [exact Kept|].
  destruct n as [|n].
  - destruct (proj2 Match _ _ Walk) as (gs & z & Seen & Past & _).
    pose proof (T.observed_client _ _ _ _ Seen) as Client.
    destruct (observed_permissions _ _ _ _ _ (NativeUnrHostWithin.owed_history _ Ow Made)
      Past Client (proj2 Kept)) as [Live Allow].
    split; [exact (observed_layout _ _ _ Client)|]. split; [|exact (fun _ => Live)].
    change (L.permitted (raw (A.client_point y))).
    destruct (A.client_point y) as [E [tau p]]. exact Allow.
  - destruct View as [View _]. cbn [snd P.observes] in View.
    destruct (snd (A.active y)) as [| |site p]; try contradiction.
    destruct View as [Eq (E & tau & own & h & cmd & K & bits & -> & Pending)].
    cbn [fst snd]. rewrite Eq. split.
    + pose proof (observed_layout _ _ _ Pending) as Later. rewrite digits_store in Later. exact Later.
    + split; [exact I|discriminate].
Qed.
