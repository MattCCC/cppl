(* A single placement follows client allocation identities through every
   transfer to and from table text. The prefix still carries all events. *)
From Stdlib Require Import List Arith ZArith.
Local Close Scope Z_scope.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrAdaptive NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrTablePickedHost NativeUnrTableRouting.
From CppL Require NativeUnrTableSorted NativeUnrPublishedHeap NativeUnrFrameHistory
  NativeUnrFramePlacement NativeUnrFrameHost.
Import ListNotations.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module F := NativeUnrFrameHost.
Module R := NativeUnrFrameHistory.
Module M := NativeUnrFramePlacement.
Definition project (x : Q.point) := A.client_point (fst (snd x)).
Definition live (x : Q.point) := F.coherent (snd x).

Definition charge x e :=
  if at_table (project x) then 0 else R.releases [e].

Fixpoint spent (x : Q.point) (es : list event) :=
  match es with
  | [] => 0
  | e :: tail =>
    match Q.stepP x with
    | None => 0
    | Some (_,y) => charge x e + spent y tail
    end
  end.

Local Lemma snoc : forall x es y e z,
  walk Q.point event Q.stepP x es y -> Q.stepP y = Some (e,z) ->
  spent x (es ++ [e]) = spent x es + charge y e.
Proof.
  intros * Run Last. induction Run as [x|x a y fs u Step Tail IH]; cbn [app spent].
  - now rewrite Last,Nat.add_0_r.
  - rewrite Step,IH by assumption. apply Nat.add_assoc.
Qed.

Local Lemma follows : forall x e y, Q.stepP x = Some (e,y) -> live x ->
  NativeUnrPublishedHeap.present (snd (snd (project x))) /\ live y /\
  R.footprint (project x) e (project y) (charge x e).
Proof.
  intros [r v] e [t w] Step [Link Issued].
  destruct (F.routed _ _ _ _ _ Step Link) as [Next One].
  split; [exact (proj1 Issued)|]. split; [exact (conj Next (proj1 (F.next_store _ _ _ One Issued)))|].
  unfold charge. change (project (r,v)) with (A.client_point (fst v)).
  change (project (t,w)) with (A.client_point (fst w)).
  destruct One as [[Off Move]|[At [Same|(cmd & K & own & h & Eq & g & Here & [Keep _] & _)]]].
  - rewrite Off. exact (R.client_step _ _ _ Move).
  - rewrite At,Same. unfold R.footprint.
    destruct (R.here (A.client_point (fst w))); [left; repeat split|exact I].
  - rewrite At. unfold R.footprint. rewrite Here. unfold R.here. rewrite Eq.
    left. exact (conj Keep eq_refl).
Qed.

Definition balanced := R.balanced_on Q.point Q.stepP project spent.

Definition placement := M.placement_on Q.point Q.stepP project.

Theorem prefix : forall f s es y,
  start T.sorted_table source_octets f s ->
  NativeUnrTarget.path T.sorted_table s es (Within Q.point y) ->
  exists i init pi rest, s = Calling Q.point i init pi /\ es = Action Control :: rest /\
    walk Q.point event Q.stepP (Q.initial i init) rest y /\
    balanced (Q.initial i init) rest y /\
    forall bs, disjoint bs -> exists addresses, placement bs addresses (Q.initial i init) rest y.
Proof.
  intros * Start Path.
  destruct (T.table_prefix _ _ _ _ Start (proj1 (T.same_table_paths _ _ Start _ _) Path))
    as (i & init & pi & rest & d & -> & -> & _ & _ & _ & _ & Run & _).
  exists i,init,pi,rest. split; [reflexivity|]. split; [reflexivity|]. split; [exact Run|].
  assert (Initial : live (Q.initial i init)).
  { exact (F.coherent_run i init _ _ (Stay _ _ _ _)). }
  split.
  - eapply (R.along Q.point Q.stepP project spent live charge
      (fun p e q Step Active => proj2 (follows _ _ _ Step Active)) snoc
      _ _ _ Run Initial _ []); [constructor|].
    intros h Here. injection Here as <-. split; [reflexivity|].
    intros b Lower. exact (False_rect _ (Nat.nlt_0_r _ Lower)).
  - intros bs Clear.
    destruct (M.feasible Q.point Q.stepP project live charge follows _ _ _ Run Initial bs (fun _ => Block 0%Z 0%Z))
      as (addr & _ & Fits).
    + intros h Here. injection Here as <-. exact Clear.
    + now exists addr.
Qed.
