(* Resource and caller guarantees for the exact terminating execution.
   A terminal state without an observation cannot discharge an entry. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrAnswering
  NativeUnrEveryPlatform NativeUnrScope NativeUnrTableRouting.
From CppL Require NativeUnrFrameResources NativeUnrFrameStorage NativeUnrFrameCaller
  NativeUnrFrameCallerImage NativeUnrFrameArguments NativeUnrFrameRetirement
  NativeUnrFrameSchedule NativeUnrFrameCommon NativeUnrFrameOperations NativeUnrFrameFailure
  NativeUnrFrameDefinition NativeUnrFrameOccupancy NativeUnrBufferDefinitions
  NativeUnrPublishedHeap NativeUnrTableSorted NativeUnrClosed.
Import ListNotations.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module L := NativeUnrPublishedHeap.
Local Abbreviation G := T.sorted_table.
Local Abbreviation path s es y := (NativeUnrTarget.path G s es (Within Q.point y)).
Local Abbreviation ended y o := (observe_exit G (Within Q.point y) = Some o).

Definition physical sym s trace z o :=
  exists i init pi es t r,
    s = Calling Q.point i init pi /\ trace = Action Control :: es /\ o = L.observed t r /\
    NativeUnrFrameResources.resources sym i init pi es z /\ NativeUnrFrameStorage.allocated i init es z /\
    NativeUnrFrameCallerImage.covers i init es z /\
    NativeUnrFrameArguments.arguments_in i /\ NativeUnrFrameRetirement.lifetime i init es /\
    NativeUnrFrameSchedule.schedules i init es z /\ NativeUnrFrameCommon.shared_in s /\
    NativeUnrFrameOperations.operations i init pi /\
    NativeUnrFrameFailure.failures i init pi /\
    (NativeUnrBufferDefinitions.definition_call i -> NativeUnrFrameDefinition.untouched i init) /\
    NativeUnrFrameOccupancy.measured i init es z /\
    NativeUnrFrameCaller.ready_after sym i init pi trace z t r.

Local Lemma finish : forall sym s,
  start G source_octets sym s -> at_entry G sym s ->
  exists trace z o, path s trace z /\ ended z o /\ physical sym s trace z o.
Proof.
  intros sym s Start Entry. pose proof Start as Data.
  destruct Data as (checker & i & init & pi & _ & _ & Owed & _ & _ & _ & ->).
  destruct (NativeUnrFrameStorage.execution _ _ _ _ Start) as (es & y & Resources & Blocks).
  pose proof (proj1 Resources) as Run.
  destruct (proj1 (proj1 (proj2 (proj2 Resources))) Entry) as (t & r & Exit & _).
  exists (Action Control :: es),y,(L.observed t r). split; [exact Run|]. split; [exact Exit|].
  exists i,init,pi,es,t,r. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  refine (conj Resources (conj Blocks (conj (NativeUnrFrameCallerImage.housed _ _ _ _ Owed Blocks) _))).
  split; [exact (NativeUnrFrameArguments.at_entry i)|].
  split; [exact (NativeUnrFrameRetirement.history _ _ _ _ _ Start)|].
  split.
  { exact (NativeUnrFrameSchedule.checked _ _ _ _ _ _ Start
      (proj1 (proj2 (proj2 (proj2 Resources))))). }
  split; [exact (NativeUnrFrameCommon.execution _ _ Start)|].
  split; [exact (NativeUnrFrameOperations.all_steps _ _ _ _ Start Entry)|].
  split; [exact (NativeUnrFrameFailure.all_failures _ _ _ _ Start)|].
  split; [exact (NativeUnrFrameDefinition.isolated _ _ _ _ Start)|].
  split; [exact (NativeUnrFrameOccupancy.capacity _ _ _ _ _ _ Start Run)|].
  exact (NativeUnrFrameCaller.exit _ _ _ _ _ _ _ _ Start Run Exit).
Qed.

Theorem returned : forall sym s trace z o, start G source_octets sym s ->
  path s trace z -> ended z o -> physical sym s trace z o.
Proof.
  intros sym s trace [a v] o Start Run Exit.
  pose proof (proj1 (T.entry_at_exit _ _ _ _ _ _ Start Run Exit)) as Entry.
  destruct (finish _ _ Start Entry) as (gs & y & b & Full & Done & Proofs).
  destruct Entry as (j & _ & _ & _ & _ & All).
  destruct (All _ _ Run) as [_ End]. rewrite Exit in End.
  destruct (NativeUnrFrameResources.longest _ _ _ Run (proj1 End) _ _ Full) as (tail & Eq & Rest).
  destruct tail as [|e tail].
  - rewrite app_nil_r in Eq. subst trace. inversion Rest; subst. replace o with b by congruence. exact Proofs.
  - inversion Rest as [|? w ? op fs Step More]; subst.
    destruct (All _ _ Full) as [_ Final]. rewrite Done in Final.
    exfalso. eapply (proj1 Final). eexists. exact Step.
Qed.

Definition complete :=
  (forall sym, sym = entry_point \/ sym = define_point ->
    exists s, start G source_octets sym s) /\
  forall sym s, start G source_octets sym s ->
    exists trace z o, path s trace z /\ ended z o /\ physical sym s trace z o.

Theorem correspondence : m7 T.sorted_table <-> complete.
Proof.
  split.
  - intros [Entry _]. split; [intros f Public; exact (proj1 (Entry f Public))|].
    intros f s Start. apply finish; [exact Start|].
    assert (Public : f = entry_point \/ f = define_point).
    { destruct Start as (checker & i & init & pi & _ & Found & _).
      rewrite NativeUnrClosed.entries_found in Found. injection Found as <-.
      destruct i; first [now left|now right]. }
    exact (proj2 (Entry _ Public) _ Start).
  - intros [Exists All]. split.
    + intros f Public. split; [exact (Exists _ Public)|].
      intros s Start. destruct (All _ _ Start) as (es & [r v] & o & Run & Exit & _).
      exact (proj1 (T.entry_at_exit _ _ _ _ _ _ Start Run Exit)).
    + split; intros c im s Start Args Call;
        destruct (All _ _ Start) as (es & [r v] & o & Run & Exit & _);
        destruct (T.entry_at_exit _ _ _ _ _ _ Start Run Exit) as (_ & Checks & Gaps & _).
      * exact (Checks c im Args Call).
      * exact (Gaps c im Args Call).
Qed.
