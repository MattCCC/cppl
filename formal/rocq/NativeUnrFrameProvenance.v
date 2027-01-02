(* The address and the allocator's answer refer to the same grant.
   Deallocation on its own suffix is equivalent to loss of the name. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeKernelBufferPointers NativeKernelBufferRange
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrAnswering
  NativeUnrEveryPlatform NativeUnrPlatforms NativeUnrScope NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableNames NativeUnrTableRouting.
From CppL Require NativeUnrFrameHistory NativeUnrFramePlacement NativeUnrFrameAddresses
  NativeUnrFrameHost NativeUnrFrameRequests NativeUnrTableSorted NativeUnrTableStable
  NativeUnrIntegratedExecution NativeUnrFrameImages NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module D := NativeUnrFrameAddresses.
Module F := NativeUnrFrameHost.
Module R := NativeUnrFrameHistory.
Module Aged := NativeUnrFrameRequests.
Module M := NativeUnrFramePlacement.
Module X := NativeUnrIntegratedExecution.
Module I := NativeUnrFrameImages.
Local Abbreviation walks := (walk Q.point event Q.stepP).
Local Abbreviation here x := (R.here (D.project x)).
Local Abbreviation released := (R.occurred_on Q.point Q.stepP D.project R.returned).

Local Lemma ends : forall x es z b, D.live x -> released x es z b ->
  forall g, here z = Some g -> NativeUnrTableStable.past b (blocks g).
Proof.
  intros x es [r v] b Live (fs & y & e & [t w] & gs & h & u & _ & Run & Step & From & To &
    (m & n & k & K & Before & _ & Free) & Tail) g End.
  pose proof (proj1 (Aged.preserved _ _ _ Run Live)) as Good.
  destruct (D.follows _ _ _ Step Good) as [Names [After _]].
  rewrite Before in Names. change (numbered h) in Names.
  pose proof (X.free_block _ _ _ _ Names Free) as Cleared.
  destruct Cleared as (a & ty & gen & xs & Eq & Read & _ & _ & _ & _ & Same & _ & Absent & _).
  injection Eq as <-.
  assert (Prior : b < next (blocks u)).
  { rewrite Same. exact (proj2 Names _ _ Read). }
  exact (Aged.retired _ _ _ _ To After Prior Absent gs r v g Tail End).
Qed.

Definition origin bs f x es z h b :=
  exists fs y e w gs old new t cap p,
    es = fs ++ e :: gs /\ walks x fs y /\ Q.stepP y = Some (e,w) /\ walks w gs z /\
    here y = Some old /\ here w = Some new /\ b = next (blocks old) /\
    M.request (D.project y) e old new t (Z.of_nat cap) /\
    f b = array_region (fst (D.project y)) t p cap /\
    array_check (fst (D.project y)) t p cap (M.regions bs f old) = true /\
    (lookup b (memory (blocks h)) = None <-> released w gs z b).

Definition history bs f x es :=
  forall fs gs y h, es = fs ++ gs -> walks x fs y -> here y = Some h ->
    length (R.keys h) + D.spent x fs = next (blocks h) /\
    (forall b, b < next (blocks h) -> origin bs f x fs y h b) /\
    (forall b cl, lookup b (memory (blocks h)) = Some cl -> b < next (blocks h)).

Lemma account : forall sym i init pi bs f es,
  start T.sorted_table source_octets sym (Calling Q.point i init pi) ->
  I.realised bs f (Q.initial i init) es -> history bs f (Q.initial i init) es.
Proof.
  intros * Start [Layout _] fs gs y h Cut Run Here.
  assert (Path : NativeUnrTarget.path T.sorted_table (Calling Q.point i init pi)
      (Action Control :: fs) (Within Q.point y)).
  { apply (proj2 (T.same_table_paths _ _ Start _ _)).
    exact (call_path Q.point Q.stepP Q.exitP Q.initial Q.observes Q.clock Q.policy
      Q.below Q.reflects fit _ _ _ _ _ Run). }
  destruct (D.prefix _ _ _ _ Start Path)
    as (j & rho & policy & tail & First & Events & _ & Balanced & _).
  injection First as <- <- <-. injection Events as <-.
  destruct (Balanced _ Here) as [Count Grants]. split; [exact Count|]. split.
  2: { pose proof (proj1 (proj2 (F.coherent_run _ _ _ _ Run))) as Present.
       exact (proj2 (M.named_here _ _ Present Here)). }
  intros b Old.
  destruct (Grants _ Old) as (us & u & e & w & vs & left & right & Eq & Before & Step & From & To &
    [Name Grant] & Rest & Missing).
  assert (Grew : next (blocks left) < next (blocks right)).
  { destruct Grant as (m & t & n & k & K & _ & _ & _ & ->). apply Nat.lt_succ_diag_r. }
  destruct (Layout us (e :: vs ++ gs) u ltac:(rewrite Cut, Eq, <- app_assoc; reflexivity) Before) as [_ Reserve].
  destruct (Reserve _ _ ltac:(discriminate) Step _ _ From To Grew) as (t & cap & p & Req & Region & Check & _).
  exists us,u,e,w,vs,left,right,t,cap,p.
  split; [exact Eq|]. split; [exact Before|]. split; [exact Step|]. split; [exact Rest|].
  split; [exact From|]. split; [exact To|]. split; [exact Name|]. split; [exact Req|].
  split; [now rewrite Name|]. split; [exact Check|]. split; [exact Missing|].
  intro Released.
  pose proof (F.coherent_run _ _ _ _ Before) as Active.
  pose proof (ends _ _ _ _ (proj1 (proj2 (D.follows _ _ _ Step Active))) Released _ Here) as [_ Gone].
  destruct (lookup b (memory (blocks h))) as [cl|] eqn:Read; [|reflexivity].
  exfalso. apply Gone. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read)).
Qed.
