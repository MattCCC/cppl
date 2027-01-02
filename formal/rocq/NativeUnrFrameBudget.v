(* The request trace alone gives a sufficient bound, even without
   credit for storage later released or for a request later refused. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeKernelAllocationCoverage NativeKernelBufferPointers NativeKernelBufferRange
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableRouting.
From CppL Require NativeUnrFrameHistory NativeUnrFramePlacement NativeUnrFrameAddresses
  NativeUnrFrameImages NativeUnrFrameSpace NativeUnrFrameHost NativeUnrTableSorted.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module R := NativeUnrFrameHistory.
Module M := NativeUnrFramePlacement.
Module D := NativeUnrFrameAddresses.
Module I := NativeUnrFrameImages.
Module Space := NativeUnrFrameSpace.
Local Abbreviation walks := (walk Q.point event Q.stepP).
Local Abbreviation layout bs f := (M.layout_on Q.point Q.stepP D.project bs f).
Local Abbreviation actual i := (NativeUnrKernelMembers.allocator (environment i)).

Definition cost k bs := total bs + (Z.of_nat (length bs) + 1) * k.
Definition debit k e :=
  match e with RequestAt _ _ [Slots _ size n] => Z.max 0 (n * size) + k | _ => 0 end.
Fixpoint spent k es :=
  match es with [] => 0 | e :: tail => debit k e + spent k tail end.

Definition room E bs es :=
  forall fs gs c q t n,
    es = fs ++ RequestAt c q [Slots t (object_size E t) (Z.of_nat n)] :: gs ->
    let k := Space.allowance E t n in cost k bs + spent k fs <= size_max.

Local Lemma cheap : forall k e, 0 <= k -> 0 <= debit k e.
Proof.
  intros * Pos. unfold debit.
  repeat match goal with |- context [match ?v with _ => _ end] => destruct v end; lia.
Qed.

Local Lemma charge : forall x e y bs f k h g,
  0 <= k -> D.live x -> Q.stepP x = Some (e,y) ->
  M.separated bs f (D.project x) ->
  M.reserved bs f (D.project x) e (D.project y) ->
  R.here (D.project x) = Some h -> R.here (D.project y) = Some g ->
  cost k (M.regions bs f g) <= cost k (M.regions bs f h) + debit k e.
Proof.
  intros * Pos Live Step Clear Paid Old New.
  pose proof (proj2 (proj2 (D.follows _ _ _ Step Live))) as Change.
  unfold R.footprint in Change. rewrite New,Old in Change.
  pose proof (cheap _ e Pos) as Zero.
  destruct Change as [[[_ Eq] _]|[[Given _]|[[b Returned] _]]].
  - unfold M.regions. rewrite Eq. lia.
  - assert (Grow : (next (blocks h) < next (blocks g))%nat).
    { destruct Given as (m & t & n & cont & K & _ & _ & _ & ->). cbn [claimed blocks next]. lia. }
    destruct (Paid _ _ Old New Grow)
      as (t & n & p & (m & cont & K & _ & -> & _ & ->) & Addr & _).
    change (M.regions bs f (claimed t (Z.of_nat n) h)) with (f (next (blocks h)) :: M.regions bs f h).
    rewrite Addr. unfold cost, total. cbn [fold_right length array_region extent debit].
    rewrite Nat2Z.inj_succ. unfold stride. nia.
  - destruct Returned as (m & n & cont & K & _ & _ & Out).
    destruct (R.released_at _ _ _ _ Out) as (a & _ & _ & Removed).
    pose proof (Permutation_app_tail bs (Permutation_map f (M.pull _ _ _ Removed))) as Same.
    change (Permutation (M.regions bs f h) (f a :: M.regions bs f g)) in Same.
    pose proof (disjoint_transport _ _ (Clear h Old) Same) as All.
    pose proof (disjoint_extent _ (f a) All (or_introl eq_refl)) as Bound.
    unfold cost. rewrite (total_permutation _ _ Same),(Permutation_length Same).
    unfold total. cbn [fold_right length]. rewrite Nat2Z.inj_succ. nia.
Qed.

Local Lemma paid_prefix : forall x es y bs f k,
  walks x es y -> layout bs f x es -> D.live x -> 0 <= k ->
  forall g, R.here (D.project y) = Some g ->
    exists h, R.here (D.project x) = Some h /\
      cost k (M.regions bs f g) <= cost k (M.regions bs f h) + spent k es.
Proof.
  intros x es y bs f k Run. induction Run as [x|x e y fs z Step Tail IH]; intros All Live Pos g New.
  - exists g. split; [exact New|cbn [spent]; lia].
  - destruct (D.follows _ _ _ Step Live) as (_ & Next & Change).
    assert (Later : layout bs f y fs).
    { intros us vs w Cut Left. refine (All (e :: us) vs w _ _);
        [now rewrite Cut|econstructor; eassumption]. }
    destruct (IH Later Next Pos _ New) as (u & Mid & Cost).
    destruct (R.here (D.project x)) as [h|] eqn:Here.
    2: { unfold R.footprint in Change. now rewrite Mid,Here in Change. }
    exists h. split; [reflexivity|].
    destruct (All [] (e :: fs) x eq_refl (Stay _ _ _ _)) as [Clear First].
    pose proof (charge _ _ _ _ _ _ _ _ Pos Live Step Clear
      (First e y ltac:(discriminate) Step) Here Mid) as Bound.
    cbn [spent]. lia.
Qed.

Theorem sufficient : forall sym i init pi es z bs f,
  start T.sorted_table source_octets sym (Calling Q.point i init pi) ->
  I.placement bs f (Q.initial i init) es z -> room (actual i) bs es ->
  I.realised bs f (Q.initial i init) es.
Proof.
  intros * Start [Done|(fs & y & e & w & gs & Cut & Left & Step & [All _] & No & Tail)] Enough;
    [exact Done|].
  destruct No as (h & g & t & n & Old & New & (m & cont & K & Site & Event & Served & Store) & Absent).
  assert (Path : NativeUnrTarget.path T.sorted_table (Calling Q.point i init pi)
    (Action Control :: fs) (Within Q.point y)).
  { apply (proj2 (T.same_table_paths _ _ Start _ _)).
    exact (call_path Q.point Q.stepP Q.exitP Q.initial Q.observes Q.clock Q.policy
      Q.below Q.reflects fit _ _ _ _ _ Left). }
  pose proof (I.hardware _ _ _ _ _ _ Start Path) as Eq.
  rewrite Eq in Event,Served,Absent. rewrite Event in Cut.
  pose proof (Enough _ _ _ _ _ _ Cut) as Bound.
  pose proof (Space.positive (actual i) t n) as Pos.
  destruct (paid_prefix _ _ _ _ _ _ Left All
    (NativeUnrFrameHost.coherent_run i init _ _ (Stay _ _ _ _)) (Z.lt_le_incl _ _ Pos) h Old)
    as (u & First & Limit).
  injection First as <-.
  change (cost (Space.allowance (actual i) t n) (M.regions bs f h) <=
    cost (Space.allowance (actual i) t n) bs + spent (Space.allowance (actual i) t n) fs) in Limit.
  exfalso. apply Absent. apply Space.sufficient.
  - exact (proj1 (All fs [] y (eq_sym (app_nil_r fs)) Left) _ Old).
  - exact (proj2 (Forall_inv (serve_held _ _ _ _ Served))).
  - exact (Z.le_trans _ _ _ Limit Bound).
Qed.
