(* The address and the allocator's answer refer to the same grant.
   Deallocation on its own suffix is equivalent to loss of the name. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeKernelBufferPointers NativeKernelBufferRange NativeKernelBufferIndex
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

Definition separate_grant bs f x es y h E t p cap :=
  (forall c, In c (M.regions bs f h) -> forall a,
    (base c <= a < base c + extent c)%Z ->
    forall xs, length xs <= cap -> read_live E t p xs a = None) /\
  (forall b, b < next (blocks h) ->
    (exists a, (base (f b) <= a < base (f b) + extent (f b))%Z /\
               (p <= a < element_at E t p cap)%Z) ->
    NativeUnrTableStable.past b (blocks h) /\ R.lifecycle_on Q.point Q.stepP D.project x es y b True).

Local Lemma aliasing : forall bs f x es y h E t p cap,
  D.balanced x es y -> here y = Some h ->
  array_check E t p cap (M.regions bs f h) = true ->
  separate_grant bs f x es y h E t p cap.
Proof.
  intros * Before Live Check. split.
  - intros c Member a Inside xs Size.
    destruct (read_live E t p xs a) as [v|] eqn:Read; [|reflexivity].
    apply read_live_exact in Read as (j & -> & Get).
    assert (Index : j < cap) by
      (apply Nat.lt_le_trans with (length xs); [apply nth_error_Some; rewrite Get; discriminate|exact Size]).
    pose proof (object_positive E t).
    pose proof (array_byte_ownership _ _ _ _ _ _ _ (element_at E t p j)
      Check Member Index ltac:(lia)). lia.
  - intros b Old (a & Left & Right).
    assert (Gone : ~ In b (R.keys h)).
    { intro InKeys.
      assert (Member : In (f b) (M.regions bs f h)) by
        (apply in_or_app; left; apply in_map; exact InKeys).
      pose proof (array_check_away _ _ _ _ _ _ Check Member). lia. }
    split; [exact (conj Old Gone)|].
    destruct (proj2 (Before _ Live) _ Old)
      as (fs & u & e & w & gs & l & r & Cut & Prefix & Step & From & To & Issue & Tail & Release).
    exists fs,u,e,w,gs,l,r. split; [exact Cut|]. split; [exact Prefix|]. split; [exact Step|].
    split; [exact From|]. split; [exact To|]. split; [exact Issue|]. split; [exact Tail|].
    intros _. apply Release.
    destruct (lookup b (memory (blocks h))) as [cl|] eqn:Read; [|reflexivity].
    exfalso. apply Gone. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read)).
Qed.

Definition origin bs f x es z h b :=
  exists fs y e w gs old new t cap p,
    es = fs ++ e :: gs /\ walks x fs y /\ Q.stepP y = Some (e,w) /\ walks w gs z /\
    here y = Some old /\ here w = Some new /\ b = next (blocks old) /\
    M.request (D.project y) e old new t (Z.of_nat cap) /\
    f b = array_region (fst (D.project y)) t p cap /\
    array_check (fst (D.project y)) t p cap (M.regions bs f old) = true /\
    separate_grant bs f x fs y old (fst (D.project y)) t p cap /\
    (lookup b (memory (blocks h)) = None <-> released w gs z b).

Definition history bs f x es :=
  forall fs gs y h, es = fs ++ gs -> walks x fs y -> here y = Some h ->
    length (R.keys h) + D.spent x fs = next (blocks h) /\
    (forall b, b < next (blocks h) -> origin bs f x fs y h b) /\
    (forall b cl, lookup b (memory (blocks h)) = Some cl -> b < next (blocks h)).

Local Lemma balances : forall sym i init pi fs y,
  start T.sorted_table source_octets sym (Calling Q.point i init pi) ->
  walks (Q.initial i init) fs y -> D.balanced (Q.initial i init) fs y.
Proof.
  intros * Start Run.
  assert (Path : NativeUnrTarget.path T.sorted_table (Calling Q.point i init pi)
      (Action Control :: fs) (Within Q.point y)).
  { apply (proj2 (T.same_table_paths _ _ Start _ _)).
    exact (call_path Q.point Q.stepP Q.exitP Q.initial Q.observes Q.clock Q.policy
      Q.below Q.reflects fit _ _ _ _ _ Run). }
  destruct (D.prefix _ _ _ _ Start Path)
    as (j & rho & policy & tail & First & Events & _ & Balanced & _).
  injection First as <- <- <-. injection Events as <-. exact Balanced.
Qed.

Lemma account : forall sym i init pi bs f es,
  start T.sorted_table source_octets sym (Calling Q.point i init pi) ->
  I.realised bs f (Q.initial i init) es -> history bs f (Q.initial i init) es.
Proof.
  intros * Start [Layout _] fs gs y h Cut Run Here.
  destruct (balances _ _ _ _ _ _ Start Run _ Here) as [Count Grants]. split; [exact Count|]. split.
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
  split; [now rewrite Name|]. split; [exact Check|].
  split; [exact (aliasing _ _ _ _ _ _ _ _ _ _ (balances _ _ _ _ _ _ Start Before) From Check)|].
  split; [exact Missing|].
  intro Released.
  pose proof (F.coherent_run _ _ _ _ Before) as Active.
  pose proof (ends _ _ _ _ (proj1 (proj2 (D.follows _ _ _ Step Active))) Released _ Here) as [_ Gone].
  destruct (lookup b (memory (blocks h))) as [cl|] eqn:Read; [|reflexivity].
  exfalso. apply Gone. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read)).
Qed.
