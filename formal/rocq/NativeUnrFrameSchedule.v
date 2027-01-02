(* Check a proposed physical block for each actual grant. The
   allocation frontier changes even when this address was used by a
   different block earlier in the very same call. *)
From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeKernelAllocationCoverage NativeKernelBufferPointers
  NativeKernelBufferRange NativeKernelBufferSearch NativeKernelImageStorage
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrAnswering
  NativeUnrPlatforms NativeUnrScope NativeUnrKernelMembers NativeUnrBufferMachine
  NativeUnrBufferHost NativeUnrTableNames NativeUnrTableRouting.
From CppL Require NativeUnrFrameHistory NativeUnrFramePlacement NativeUnrFrameAddresses
  NativeUnrFrameImages NativeUnrFrameStorage NativeUnrFrameSequence NativeUnrFrameBank
  NativeUnrFrameHost NativeUnrTableSorted NativeKernelOrderedTableSteps.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module R := NativeUnrFrameHistory.
Module M := NativeUnrFramePlacement.
Module D := NativeUnrFrameAddresses.
Local Abbreviation walks := (walk Q.point event Q.stepP).
Local Abbreviation layout := (M.layout_on Q.point Q.stepP D.project).

Definition grant bs f (p : B.point) :=
  match snd (snd p) with
  | PInside _ (BRunning (BClaim t n _) _ h) =>
      let cap := Z.to_nat n in let E := fst p in let b := f (next (blocks h)) in
      Z.eqb (extent b) (stride E t cap) && array_check E t (base b) cap (M.regions bs f h)
  | _ => false end.

Definition check_step bs f p q :=
  match R.here p, R.here q with
  | Some h, Some g =>
      if next (blocks h) <? next (blocks g) then grant bs f p else true
  | _, _ => true end.

Fixpoint check bs f (x : Q.point) (es : list event) :=
  match es with
  | [] => true
  | _ :: tail =>
    match Q.stepP x with
    | None => false
    | Some (_,y) => check_step bs f (D.project x) (D.project y) && check bs f y tail
    end
  end.

Local Lemma necessary : forall bs f p e q, M.reserved bs f p e q -> check_step bs f p q = true.
Proof.
  intros * Paid. unfold check_step.
  destruct (R.here p) as [h|] eqn:Old; [|reflexivity].
  destruct (R.here q) as [g|] eqn:New; [|reflexivity].
  destruct (Nat.ltb_spec (next (blocks h)) (next (blocks g))) as [Growth|]; [|reflexivity].
  destruct (Paid _ _ Old New Growth)
    as (t & cap & a & (m & k & K & Where & _) & Block & Valid & _).
  unfold grant. rewrite Where,Nat2Z.id,Block. cbn [array_region base extent].
  now rewrite Z.eqb_refl.
Qed.

Definition unusable bs f p e q :=
  exists h g t cap,
    R.here p = Some h /\ R.here q = Some g /\ M.request p e h g t (Z.of_nat cap) /\
    let a := f (next (blocks h)) in
    ~ (extent a = stride (fst p) t cap /\ live_array (fst p) t (base a) cap /\
       disjoint (array_region (fst p) t (base a) cap :: M.regions bs f h)).

Local Lemma resize : forall bs f p e q cost h g,
  R.footprint p e q cost -> R.here p = Some h -> R.here q = Some g ->
  next (blocks h) < next (blocks g) ->
  (check_step bs f p q = true -> M.reserved bs f p e q) /\
  (check_step bs f p q = false -> unusable bs f p e q).
Proof.
  intros * Change Old New Growth.
  destruct (proj1 (proj2 (R.change_at _ _ _ _ _ _ Change Old New)) _
    (conj (Nat.le_refl _) Growth))
    as [[_ (m & t & n & k & K & Where & Event & Served & Claim)] _].
  pose proof (Forall_inv (serve_held _ _ _ _ Served)) as Held.
  change (0 <= n * object_size (fst p) t <= difference_max)%Z in Held.
  set (cap := Z.to_nat n).
  assert (Req : M.request p e h g t (Z.of_nat cap)).
  { unfold cap. rewrite Z2Nat.id by (pose proof (object_positive (fst p) t); nia).
    exists m,k,K. exact (conj Where (conj Event (conj Served Claim))). }
  unfold check_step. rewrite Old,New,(proj2 (Nat.ltb_lt _ _) Growth).
  unfold grant. rewrite Where. split.
  - intros Valid u v From To _. rewrite Old in From. rewrite New in To.
    injection From as <-. injection To as <-. apply andb_true_iff in Valid as [Size Check].
    apply Z.eqb_eq in Size.
    exists t,cap,(base (f (next (blocks h)))). split; [exact Req|]. split.
    + unfold array_region,cap. rewrite <- Size. destruct (f (next (blocks h))). reflexivity.
    + split; [exact Check|]. intros. eapply array_byte_ownership; eassumption.
  - intro Bad. exists h,g,t,cap. split; [exact Old|]. split; [exact New|]. split; [exact Req|].
    intros a [Size Fits].
    apply (proj2 (array_check_exact _ _ _ _ _)) in Fits.
    assert (Good := proj2 (andb_true_iff _ _) (conj (proj2 (Z.eqb_eq _ _) Size) Fits)).
    change ((Z.eqb (extent a) (stride (fst p) t cap) &&
      array_check (fst p) t (base a) cap (M.regions bs f h)) = false) in Bad.
    congruence.
Qed.

Local Lemma mismatch : forall bs f p e q cost, R.footprint p e q cost ->
  check_step bs f p q = false -> unusable bs f p e q.
Proof.
  intros * Change Bad. pose proof Bad as Test. unfold check_step in Test.
  destruct (R.here p) as [h|] eqn:Old; [|discriminate].
  destruct (R.here q) as [g|] eqn:New; [|discriminate].
  destruct (Nat.ltb_spec (next (blocks h)) (next (blocks g))) as [Growth|]; [|discriminate].
  exact (proj2 (resize _ _ _ _ _ _ _ _ Change Old New Growth) Bad).
Qed.

Local Lemma advance : forall bs f p e q cost, R.footprint p e q cost ->
  M.separated bs f p -> check_step bs f p q = true ->
  M.separated bs f q /\ M.reserved bs f p e q.
Proof.
  intros * Change Clear Valid.
  assert (Paid : M.reserved bs f p e q).
  { intros h g Old New Growth.
    exact (proj1 (resize _ _ _ _ _ _ _ _ Change Old New Growth) Valid h g Old New Growth). }
  split; [|exact Paid]. intros g New. pose proof Change as Eff.
  unfold R.footprint in Eff. rewrite New in Eff.
  destruct (R.here p) as [h|] eqn:Old; [|contradiction].
  specialize (Clear _ Old).
  destruct Eff as [[[_ Keys] _]|[[Given _]|[[b Returned] _]]].
  - unfold M.regions. rewrite Keys. exact Clear.
  - assert (Growth : next (blocks h) < next (blocks g)).
    { destruct Given as (m & t & n & k & K & _ & _ & _ & ->). apply Nat.lt_succ_diag_r. }
    destruct (Paid _ _ Old New Growth)
      as (t & cap & a & (m & k & K & _ & _ & _ & ->) & Block & Validated & _).
    change (disjoint (f (next (blocks h)) :: M.regions bs f h)). rewrite Block.
    exact (proj2 (proj1 (array_check_exact _ _ _ _ _) Validated)).
  - destruct Returned as (m & n & k & K & _ & _ & Out).
    destruct (R.released_at _ _ _ _ Out) as (a & _ & _ & Removed).
    apply (NativeKernelOrderedTableSteps.disjoint_tail (f a)).
    exact (disjoint_transport _ _ Clear (Permutation_app_tail bs (Permutation_map f (M.pull _ _ _ Removed)))).
Qed.

Local Lemma exact_check : forall x es z bs f, walks x es z -> D.live x ->
  layout bs f x es <-> M.separated bs f (D.project x) /\ check bs f x es = true.
Proof.
  intros * Run. induction Run as [x|x e y es z Step Tail IH]; intros Active.
  - split.
    + intro All. exact (conj (proj1 (All [] [] _ eq_refl (Stay _ _ _ _))) eq_refl).
    + intros [Ready _]. now apply M.empty.
  - destruct (D.follows _ _ _ Step Active) as [_ [Next Change]].
    specialize (IH Next). cbn [check]. rewrite Step,andb_true_iff. split.
    + intros All.
      destruct (All [] _ _ eq_refl (Stay _ _ _ _)) as [Start Paid].
      split; [exact Start|]. split; [exact (necessary _ _ _ _ _ (Paid e y ltac:(discriminate) Step))|].
      apply (fun Rest => proj2 (proj1 IH Rest)).
      intros fs gs w Cut Run. refine (All (e :: fs) gs w _ _);
        [now rewrite Cut|econstructor; eassumption].
    + intros [Clear [Checked Rest]].
      destruct (advance _ _ _ _ _ _ Change Clear Checked) as [After Paid].
      exact (M.prepend _ _ _ _ _ _ _ _ _ Step Clear Paid (proj2 IH (conj After Rest))).
Qed.

Definition accepts bs f x es := scan_blocks bs && check bs f x es.

Lemma schedule : forall sym i init pi es z names addr bs f,
  let x := Q.initial i init in
  start T.sorted_table source_octets sym (Calling Q.point i init pi) ->
  walks x es z -> NativeUnrFrameSequence.roster x es names ->
  NativeUnrFrameBank.locations bs names addr ->
  (accepts bs f x es = true <-> NativeUnrFrameStorage.storage names addr bs f x es z).
Proof.
  intros sym i init pi es z names addr bs f x Start Run Listed Places.
  pose proof (exact_check x es z bs f Run
    (NativeUnrFrameHost.coherent_run i init _ _ (Stay _ _ _ _))) as Test.
  unfold accepts. rewrite andb_true_iff, scan_exact. split.
  - intros [Clear Good].
    assert (Ready : M.separated bs f (D.project x)) by
      (intros h Eq; injection Eq as <-; exact Clear).
    pose proof (NativeUnrFrameImages.realise _ _ _ _ _ _ _ Start (proj2 Test (conj Ready Good))) as All.
    exact (NativeUnrFrameStorage.produce _ _ _ _ _ _ _ _ _ _ _ _ Start Listed Places
      (eq_sym (app_nil_r es)) Run All).
  - intros [[Layout _] _]. destruct (proj1 Test Layout) as [Ready Checked].
    exact (conj (Ready _ eq_refl) Checked).
Qed.

Local Lemma first_bad : forall x es z bs f, walks x es z -> D.live x ->
  check bs f x es = false ->
  exists fs y e w gs,
    es = fs ++ e :: gs /\ walks x fs y /\ Q.stepP y = Some (e,w) /\
    check bs f x fs = true /\ unusable bs f (D.project y) e (D.project w) /\ walks w gs z.
Proof.
  intros * Run. induction Run as [x|x e y es z Step Tail IH]; intros Active Bad; [discriminate|].
  destruct (D.follows _ _ _ Step Active) as [_ [Next Change]].
  cbn [check] in Bad. rewrite Step in Bad.
  destruct (check_step bs f (D.project x) (D.project y)) eqn:Checked.
  - destruct (IH Next Bad) as (fs & u & a & w & gs & Cut & Prefix & Move & Good & No & Rest).
    exists (e :: fs),u,a,w,gs. split; [now rewrite Cut|]. split; [econstructor; eassumption|].
    split; [exact Move|]. split; [cbn [check]; now rewrite Step,Checked|auto].
  - exists [],x,e,y,es. split; [reflexivity|]. split; [constructor|]. split; [exact Step|].
    exact (conj eq_refl (conj (mismatch _ _ _ _ _ _ Change Checked) Tail)).
Qed.

Definition schedules i init es z :=
  let x := Q.initial i init in
  forall names, NativeUnrFrameSequence.roster x es names ->
  forall addr bs f, NativeUnrFrameBank.locations bs names addr ->
    (accepts bs f x es = true <-> NativeUnrFrameStorage.storage names addr bs f x es z) /\
    (disjoint bs -> accepts bs f x es = false ->
      exists fs y e w gs, es = fs ++ e :: gs /\ walks x fs y /\ Q.stepP y = Some (e,w) /\
        NativeUnrFrameStorage.storage names addr bs f x fs y /\
        unusable bs f (D.project y) e (D.project w) /\ walks w gs z).

Theorem checked : forall sym i init pi es z,
  start T.sorted_table source_octets sym (Calling Q.point i init pi) ->
  walks (Q.initial i init) es z -> schedules i init es z.
Proof.
  intros sym i init pi es z Start Run. cbv zeta delta [schedules].
  set (x := Q.initial i init) in *. intros names Listed addr bs f Places. split.
  - exact (schedule _ _ _ _ _ _ _ _ _ _ Start Run Listed Places).
  - intros Clear Bad. unfold accepts in Bad. rewrite (proj2 (scan_exact _) Clear) in Bad.
    pose proof (NativeUnrFrameHost.coherent_run i init _ _ (Stay _ _ _ _)) as Active.
    destruct (first_bad _ _ _ _ _ Run Active Bad) as (fs & y & e & w & gs & Cut & Prefix & Move & Good & No & Tail).
    exists fs,y,e,w,gs. split; [exact Cut|]. split; [exact Prefix|]. split; [exact Move|]. split; [|auto].
    assert (Ready : M.separated bs f (D.project x)) by
      (intros h Eq; injection Eq as <-; exact Clear).
    pose proof (proj2 (exact_check _ _ _ _ _ Prefix Active) (conj Ready Good)) as Layout.
    exact (NativeUnrFrameStorage.produce _ _ _ _ _ _ _ _ _ _ _ _ Start Listed Places Cut Prefix
      (NativeUnrFrameImages.realise _ _ _ _ _ _ _ Start Layout)).
Qed.
