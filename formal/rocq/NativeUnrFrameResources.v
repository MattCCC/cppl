(* The terminal prefix exists independently of table progress. A missing
   observation at its end is a stuck execution, never a resource failure. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableRouting NativeUnrStopped NativeUnrTableLogic.
From CppL Require NativeUnrFrameLimits NativeUnrFrameAddresses NativeUnrFrameBudget
  NativeUnrFrameImages NativeUnrFrameExit NativeUnrIntegratedContinuation NativeUnrPublishedHeap NativeUnrTableSorted.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module L := NativeUnrPublishedHeap.
Local Abbreviation G := T.sorted_table.
Local Abbreviation launch i init pi := (Calling Q.point i init pi).
Local Abbreviation path := (NativeUnrTarget.path G).
Local Abbreviation full es := (Action Control :: es).
Local Abbreviation endpoint z := (Within Q.point z).

Local Lemma longest : forall s es t, path s es t -> (forall u, ~ successor G u t) ->
  forall fs y, path s fs y -> exists gs, es = fs ++ gs /\ path y gs t.
Proof.
  intros s es t Run. induction Run as [s|s u t e es Move Tail IH]; intros Stop fs y Prefix.
  - inversion Prefix; subst; [exists []; split; [reflexivity|constructor]|].
    exfalso. eapply Stop. eexists; eassumption.
  - inversion Prefix as [|? v ? a ys Step Rest]; subst.
    + exists (e :: es). split; [reflexivity|econstructor; eassumption].
    + destruct (NativeUnrFrameLimits.deterministic _ _ _ _ _ Move Step) as [-> ->].
      destruct (IH Stop _ _ Rest) as (gs & -> & End). exists gs. now split.
Qed.

Definition result i s es z :=
  exists t r, observe_exit G (endpoint z) = Some (L.observed t r) /\
    post i (full es) (L.observed t r) /\ NativeUnrFrameExit.boundary s (full es) z t r.

Local Lemma completion : forall sym i init pi es z,
  let s := launch i init pi in start G source_octets sym s ->
  path s (full es) (endpoint z) -> (forall u, ~ successor G u (endpoint z)) ->
  (at_entry G sym s <-> result (NativeUnrEveryPlatform.answered i pi) s es z).
Proof.
  intros sym i init pi es [r v] s Start Path Stop. split.
  - intros (j & Read & _ & _ & _ & All).
    change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in Read. injection Read as <-.
    destruct (All _ _ Path) as [_ Ends].
    destruct (observe_exit G (endpoint (r,v))) as [o|] eqn:Out.
    2: { destruct Ends as (u & Step). contradiction (Stop u Step). }
    destruct Ends as [_ Post].
    assert (Ordinary : exists t a, o = L.observed t a).
    { destruct (NativeUnrIntegratedContinuation.stored_context _ _ _ Post) as (t & ds & rev & Store & _).
      destruct o as [u val|u ex| |]; try discriminate Store.
      - exists u,(Normal val). reflexivity.
      - exists u,(Thrown ex). reflexivity. }
    destruct Ordinary as (t & a & ->). exists t,a. split; [exact Out|].
    exact (conj Post (NativeUnrFrameExit.returned _ _ _ _ _ _ Start Path Out)).
  - intros (t & a & Exit & _). exact (proj1 (T.entry_at_exit _ _ _ _ _ _ Start Path Exit)).
Qed.

Definition resources sym i init pi es z :=
  let s := launch i init pi in
  let first := Q.initial i init in
  path s (full es) (endpoint z) /\ (forall u, ~ successor G u (endpoint z)) /\
  (at_entry G sym s <-> result (NativeUnrEveryPlatform.answered i pi) s es z) /\
  walk Q.point event Q.stepP first es z /\ NativeUnrFrameAddresses.balanced first es z /\
  (forall bs, disjoint bs -> exists addresses,
    NativeUnrFrameImages.placement bs addresses first es z /\
    (NativeUnrFrameBudget.room (allocator (environment i)) bs es -> NativeUnrFrameImages.realised bs addresses first es)) /\
  NativeUnrFrameLimits.stack_bound i init pi /\
  exists gs x, path s gs x /\
    (forall fs y, path s fs y -> NativeUnrFrameLimits.depth y <= NativeUnrFrameLimits.depth x) /\
    forall room, NativeUnrFrameLimits.guarded sym s gs x room /\
      forall fs y, NativeUnrTarget.path (NativeUnrFrameLimits.with_stack room) s fs y ->
        Forall defined fs /\ NativeUnrFrameLimits.accounted y /\
        exists hs, full es = fs ++ hs /\ path y hs (endpoint z).

Theorem execution : forall sym i init pi,
  start G source_octets sym (launch i init pi) ->
  exists es z, resources sym i init pi es z.
Proof.
  intros * Start.
  destruct (NativeUnrFrameLimits.terminal _ _ Start) as (gs & z & Path & Stop).
  destruct (NativeUnrFrameImages.prefix _ _ _ _ Start Path)
    as (j & rho & policy & es & First & -> & Steps & Balanced & Places).
  injection First as <- <- <-. exists es,z.
  split; [exact Path|]. split; [exact Stop|].
  split; [exact (completion _ _ _ _ _ _ Start Path Stop)|].
  split; [exact Steps|]. split; [exact Balanced|]. split.
  - intros bs Clear. destruct (Places bs Clear) as (f & Placed). exists f.
    exact (conj Placed (NativeUnrFrameBudget.sufficient _ _ _ _ _ _ _ _ Start Placed)).
  - destruct (NativeUnrFrameLimits.capacity _ _ _ _ Start) as [Bound (fs & x & Run & Peak & Bounded)].
    split; [exact Bound|]. exists fs,x. split; [exact Run|]. split; [exact Peak|].
    intro room. destruct (Bounded room) as [Guard All].
    split; [exact Guard|]. intros us y Prefix. destruct (All _ _ Prefix) as [Safe Phys].
    split; [exact Safe|]. split; [exact Phys|].
    exact (longest _ _ _ Path Stop _ _ (On.stopping_path G _ _ _ _ Prefix)).
Qed.
