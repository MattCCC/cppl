(* Finish any concrete prefix on its original allocator. A storage
   exception identifies the first unmet need in an actual request. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxAddressSpace NativeKernelFrameBuffer NativeKernelRequestService
  NativeKernelConsultations NativeKernelSourceDispatch
  NativeSourceOctets KernelEntry NativeObligations NativeUnrFreshHost NativeUnrTarget NativeUnrScope
  NativeUnrMachine NativeUnrHost NativeUnrProgress NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferHost NativeUnrBufferJoin
  NativeUnrBufferContracts NativeUnrKernelMembers NativeUnrBufferEndpoint
  NativeUnrTableNames NativeUnrTableLogic NativeUnrIntegrated NativeUnrIntegratedPolicy
  NativeUnrIntegratedAllocation NativeUnrIntegratedContinuation NativeUnrPublishedHeap.
From CppL Require NativeUnrHistory NativeCxxLogic NativeUnrInputBoxes NativeUnrPrimitiveReads
  NativeUnrRetirement NativeUnrPrimitiveMaximum NativeUnrPrimitiveOperands NativeUnrPrimitiveEntry
  NativeUnrPrimitiveReferences NativeUnrPrimitiveAlgorithms.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation named := NativeUnrEveryPlatform.answered.

(* F includes the capacities read from the headers. The allocator
   asked for the bytes and alignment in the trace is E. *)
Definition refused_at E F fs ex :=
  exists op part pre d tail,
    In (RequestAt op part (pre ++ d :: tail)) fs /\
    serve F op part pre = None /\
    let j := final_ask F op part pre in
    match demand_of F op d with
    | Enough => False
    | Invalid a l => ex = invalid_length F op d a l /\ (l < a)%Z /\ limit_of F l
    | Ask r =>
        (ex = StorageFailure (bytes r, difference_max) /\ (difference_max < bytes r)%Z) \/
        (ex = AllocationFailure /\ valid_request r /\ refuses E op j r = true /\
          consultations F op part (pre ++ d :: tail) = consultations F op part pre ++ [(j,r)])
    end.

Local Lemma physical_failure : forall E F fs ex, refuses F = refuses E ->
  caused F fs ex -> refused_at E F fs ex.
Proof.
  intros E F fs ex Eq (op & part & ds & Event & Failed).
  destruct (first_refusal _ _ _ _ _ Failed) as (pre & d & tail & -> & Paid & Bad).
  exists op,part,pre,d,tail. split; [exact Event|]. split; [exact Paid|].
  cbn [serve] in Bad. destruct (demand_of F op d) as [a l| |r] eqn:Ask; [|discriminate|].
  - injection Bad as <-. exact (conj eq_refl (invalid_exceeds _ _ _ _ _ Ask)).
  - destruct (Z.ltb_spec difference_max (bytes r)) as [Large|Fit].
    + injection Bad as <-. left. now split.
    + destruct (refuses F op (final_ask F op part pre) r) eqn:Refusal; [|discriminate].
      injection Bad as <-. right. split; [reflexivity|]. split.
      * destruct (demand_sized _ _ _ _ Ask) as [Bound Aligned]. split; [lia|exact Aligned].
      * split; [now rewrite <- Eq|]. rewrite consultation_append, Paid. cbn [consultations].
        now rewrite Ask, (proj2 (Z.ltb_ge _ _) Fit), Refusal.
Qed.

Definition checked_growth (u : stage point) :=
  match u with
  | Within _ (E,(_,PRunning (Invoke j args _) _ own h)) =>
      addressable E /\
      (join own j args = JMember -> (j = 95 \/ j = 96 \/ j = 97)%positive ->
        exists p a t g data xs cap,
          args = [RLoc p;a] /\ buffer_at E t (root p) g data xs cap h /\
          let n := if Pos.eqb j 95 then count_at own h a else S (List.length xs) in
          (Z.of_nat n <= max_size E t /\ Z.of_nat n <= max_frame (object_size E t))%Z)
  | _ => True
  end.

Local Lemma through : forall H a es b gs c, NativeUnrTarget.path H a es b ->
  NativeUnrTarget.path H b gs c -> NativeUnrTarget.path H a (es ++ gs) c.
Proof.
  intros * Run. induction Run; cbn [app]; intros Rest; [exact Rest|econstructor; eauto].
Qed.

Definition finished prior f i sigma pi es u :=
  let H := integrated prior in
  let E := allocator (environment i) in let rho := fixed_by E pi in
  let j := named i rho in let F := environment j in
  let b := launch i sigma rho in
  checked_growth u /\ memory_at u /\ NativeUnrRetirement.ended es u /\
  NativeUnrPrimitiveReads.initialized prior i sigma pi es u /\
  NativeUnrPrimitiveMaximum.converted prior i sigma pi es u /\
  NativeUnrPrimitiveOperands.supplied prior i es u /\
  NativeUnrPrimitiveEntry.guarded prior i sigma pi es u /\
  NativeUnrPrimitiveReferences.references prior i es u /\
  NativeUnrPrimitiveAlgorithms.calls prior i sigma pi es u /\
  start H source_octets f b /\
  addressable F /\ refuses F = refuses E /\ turn F = turn (environment i) /\
  exists tail z t r,
    let trace := es ++ tail in let o := observed t r in
    NativeUnrTarget.path H u tail z /\ NativeUnrTarget.path H b trace z /\
    observe_exit H z = Some o /\ post (named i pi) trace o /\ post j trace o /\
    (forall n, next (store_at (prepare prior i)) <= n < next t -> rho n = pi n) /\
    (exists fs picks own h, trace = fs ++ [last_action r] /\
      NativeUnrTarget.path H b fs (Within point (leaving E picks own h r)) /\
      numbered h /\ t = client h /\ NativeCxxLogic.below (next t) (memory t) /\
      (forall a cl, In (a,cl) (memory t) -> own a = false) /\
      NativeUnrInputBoxes.inputs j h /\ retained_on j t h /\
      (forall a, In (EndCell a) trace -> NativeUnrTableStable.past a t) /\
      NativeUnrPublishedHeap.transfers prior j t r h /\
      match r with Normal _ => True | Thrown ex => refused_at E F fs ex end) /\
    exists v, retained j t = Some v /\
      forall past k picks, context_given k = v -> owed k -> fit (environment k) ->
      exists answer, let next := integrated past in let call := launch k picks answer in
        start next source_octets (symbol k) call /\ completes next (named k answer) call.

(* Any reached prefix can be finished, even during recursive evaluation
   or cleanup. Both observations are of that same physical execution. *)
Theorem execute : forall prior,
  let H := integrated prior in
  m7 H /\
  forall f i sigma pi es u,
    let s := launch i sigma pi in
    start H source_octets f s -> NativeUnrTarget.path H s es u ->
    finished prior f i sigma pi es u.
Proof.
  intros prior H. pose proof (integrated_refined prior) as M. split; [exact M|].
  intros f i sigma pi es u s Begin Prefix. unfold finished.
  set (E := allocator (environment i)). set (j := named i (fixed_by E pi)).
  destruct (allocator_label prior _ _ _ _ Begin) as (Start & Addr & Refuse & Turn & _ & Agrees & Same).
  split.
  { destruct u as [|[P [tau [c K own h| | |]]]]; try exact I.
    destruct c; try exact I. exact (frame_length prior _ _ _ _ _ _ _ _ _ _ _ Begin Prefix). }
  split; [exact (memory_prefix prior _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrRetirement.prefix prior _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrPrimitiveReads.by_value prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrPrimitiveMaximum.both prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrPrimitiveOperands.early prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrPrimitiveEntry.invocation prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrPrimitiveReferences.forward_at prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrPrimitiveAlgorithms.algorithms prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact Start|]. split; [exact Addr|]. split; [exact Refuse|]. split; [exact Turn|].
  destruct (original prior _ _ Begin) as (a & _ & Symbol & _).
  assert (Pub : f = entry_point \/ f = define_point)
    by (rewrite <- Symbol; destruct a; first [left; reflexivity|right; reflexivity]).
  destruct (proj2 (proj1 M f Pub) _ Begin) as (x & Args & _ & _ & Done).
  change (Some (named i pi) = Some x) in Args. injection Args as <-.
  destruct (continuation_exists _ _ _ Done _ _ Prefix) as (tail & [|y] & o & Rest & Exit & Post);
    [discriminate Exit|].
  pose proof (through _ _ _ _ _ _ Prefix Rest) as Taken.
  pose proof (proj1 (Same _ y) Taken) as Full.
  destruct (caller_exit prior _ _ _ _ _ Start Full Exit) as
    (x & Read & New & t & r & -> & fs & P & picks & own & h & Length & Last & Names & Store & Low & Free & Inputs & Cause).
  change (Some j = Some x) in Read. injection Read as <-.
  exists tail,(Within point y),t,r. cbv zeta.
  split; [exact Rest|]. split; [exact Full|]. split; [exact Exit|].
  split; [exact Post|]. split; [exact New|]. split.
  { pose proof (Agrees _ _ Taken) as All.
    destruct y as [G [sigma' [| | |o]]]; try discriminate Exit.
    injection Exit as ->. destruct r; exact All. }
  split.
  - destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Start Last)
      as (gs & _ & _ & _ & _ & _ & [_ All] & W).
    destruct (All _ _ W) as (_ & d & [Platform _] & _).
    assert (Eq : P = E) by (destruct i; exact Platform). subst P.
    exists fs,picks,own,h. split; [exact Length|]. split; [exact Last|].
    split; [exact Names|]. split; [exact Store|]. split; [exact Low|].
    split; [exact Free|]. split; [exact Inputs|].
    split; [exact (retained_context _ _ t r h New Names Low)|].
    split; [exact (NativeUnrRetirement.release_end prior _ _ _ _ _ _ _ _ _ _ Start Length Last Store)|].
    split.
    + exact (transfer_exit prior _ _ j _ _ t r fs E picks own h
        Start eq_refl Full Exit Length Last Names Store Low).
    + destruct r; [exact I|]. apply (physical_failure _ _ _ _ Refuse).
      clear - Cause. cbn iota in Cause. tauto.
  - destruct (continue_after prior _ _ j _ _ _ Start eq_refl Full Exit)
      as (_ & t' & v & State & Get & _ & Next).
    assert (Eq : t = t') by (destruct r; now injection State). subst t'.
    exists v. exact (conj Get Next).
Qed.
