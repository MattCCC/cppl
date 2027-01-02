(* The size of an issued name is fixed at its own grant. Sum only
   the names still live, even when a later block reuses an address. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeKernelBufferPointers NativeKernelBufferRange
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrTableNames NativeUnrTableRouting.
From CppL Require NativeUnrFrameHistory NativeUnrFramePlacement NativeUnrFrameAddresses
  NativeUnrFrameImages NativeUnrFrameSpace NativeUnrFrameHost NativeUnrTableSorted
  NativeUnrFrameBank NativeUnrFrameStorage NativeUnrFrameSequence NativeUnrFrameSchedule.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module R := NativeUnrFrameHistory.
Module M := NativeUnrFramePlacement.
Module D := NativeUnrFrameAddresses.
Local Abbreviation walks := (walk Q.point event Q.stepP).
Local Abbreviation layout bs f := (M.layout_on Q.point Q.stepP D.project bs f).
Local Abbreviation here x := (R.here (D.project x)).

Fixpoint width (x : Q.point) (es : list event) (b : nat) : Z :=
  match es with
  | [] => 0
  | e :: tail =>
    match Q.stepP x with
    | None => 0
    | Some (_,y) =>
      match here x,here y with
      | Some h,Some g =>
        if (b <? next (blocks g))%nat then
          match e with RequestAt _ _ [Slots _ size n] => n * size | _ => 0 end
        else width y tail b
      | _,_ => 0 end
    end
  end.

Local Lemma exact_width : forall x es z bs f, walks x es z -> layout bs f x es -> D.live x ->
  forall g, here z = Some g -> exists h, here x = Some h /\
    forall b, (next (blocks h) <= b < next (blocks g))%nat -> width x es b = extent (f b).
Proof.
  intros * Run. induction Run as [x|x e y fs z Step Tail IH]; intros All Live g Last.
  - exists g. split; [exact Last|lia].
  - destruct (D.follows _ _ _ Step Live) as (_ & Next & Change).
    assert (Later : layout bs f y fs).
    { intros us vs w Cut Left. refine (All (e :: us) vs w _ _);
        [now rewrite Cut|econstructor; eassumption]. }
    destruct (IH Later Next _ Last) as (u & Mid & Cost).
    destruct (here x) as [h|] eqn:Here.
    2: { unfold R.footprint in Change. now rewrite Mid,Here in Change. }
    exists h. split; [reflexivity|]. intros b [Lo Hi].
    cbn [width]. rewrite Step,Here,Mid. destruct (Nat.ltb_spec b (next (blocks u))) as [Lt|Ge].
    + destruct (proj1 (proj2 (R.change_at _ _ _ _ _ _ Change Here Mid)) _ (conj Lo Lt))
        as [[Eq _] _]. subst b.
      destruct (proj2 (All [] (e :: fs) x eq_refl (Stay _ _ _ _)) e y ltac:(discriminate) Step
        _ _ Here Mid Lt) as (t & cap & p & (m & k & K & _ & -> & _) & Block & _).
      rewrite Block. cbn [array_region extent]. unfold stride. nia.
    + exact (Cost b (conj Ge Hi)).
Qed.

Definition occupied bs x es h :=
  fold_right (fun b n => width x es b + n) (total bs) (R.keys h).

Local Lemma volume : forall i init es y bs f h,
  walks (Q.initial i init) es y -> layout bs f (Q.initial i init) es ->
  here y = Some h -> occupied bs (Q.initial i init) es h = total (M.regions bs f h).
Proof.
  intros * Run All Here.
  destruct (exact_width _ _ _ _ _ Run All
    (NativeUnrFrameHost.coherent_run i init _ _ (Stay _ _ _ _)) _ Here)
    as (g & First & Same). injection First as <-.
  pose proof (proj1 (proj2 (NativeUnrFrameHost.coherent_run _ _ _ _ Run))) as Present.
  assert (Fits : forall b, In b (R.keys h) -> width (Q.initial i init) es b = extent (f b)).
  { intros b InB. destruct (named_in _ _ InB) as [cl Get].
    apply Same. split; [apply Nat.le_0_l|exact (proj2 (M.named_here _ _ Present Here) _ _ Get)]. }
  unfold occupied,M.regions,total. remember (R.keys h) as names in Fits |- *.
  clear Heqnames. revert Fits. induction names as [|b names IH]; intro Sizes; [reflexivity|].
  cbn [map app fold_right]. rewrite Sizes by now left.
  f_equal. apply IH. intros a InA. now apply Sizes; right.
Qed.

Definition room bs x es :=
  forall fs gs y e w h g t n,
    es = fs ++ e :: gs -> walks x fs y -> Q.stepP y = Some (e,w) ->
    here y = Some h -> here w = Some g ->
    M.request (D.project y) e h g t (Z.of_nat n) ->
    occupied bs x fs h + (Z.of_nat (length (R.keys h) + length bs) + 1) *
      NativeUnrFrameSpace.allowance (fst (D.project y)) t n <= size_max.

Local Lemma enough : forall i init es z bs f,
  NativeUnrFrameImages.placement bs f (Q.initial i init) es z -> room bs (Q.initial i init) es ->
  NativeUnrFrameImages.realised bs f (Q.initial i init) es.
Proof.
  intros * [Done|(fs & y & e & w & gs & Cut & Left & Step & [All _] & No & Tail)] Enough;
    [exact Done|].
  destruct No as (h & g & t & n & Old & New & Req & NoneFit).
  pose proof (Enough _ _ _ _ _ _ _ _ _ Cut Left Step Old New Req) as Limit.
  rewrite (volume _ _ _ _ _ _ _ Left All Old) in Limit.
  destruct Req as (m & cont & K & _ & _ & Served & _).
  exfalso. apply NoneFit. apply NativeUnrFrameSpace.sufficient.
  - exact (proj1 (All fs [] y (eq_sym (app_nil_r fs)) Left) _ Old).
  - exact (proj2 (Forall_inv (serve_held _ _ _ _ Served))).
  - unfold NativeUnrFrameSpace.budget. unfold M.regions. rewrite app_length,map_length. exact Limit.
Qed.

Definition measured i init es z :=
  let x := Q.initial i init in
  forall names addr bs, NativeUnrFrameSequence.roster x es names ->
    NativeUnrFrameBank.locations bs names addr ->
    (disjoint bs -> room bs x es -> exists f,
      NativeUnrFrameSchedule.accepts bs f x es = true /\
      NativeUnrFrameStorage.storage names addr bs f x es z) /\
    forall f, NativeUnrFrameSchedule.accepts bs f x es = true ->
    forall fs gs y h, es = fs ++ gs -> walks x fs y -> here y = Some h ->
      occupied bs x fs h = total (M.regions bs f h) /\ occupied bs x fs h <= size_max + 1.

Theorem capacity : forall sym i init pi es z,
  start T.sorted_table source_octets sym (Calling Q.point i init pi) ->
  NativeUnrTarget.path T.sorted_table (Calling Q.point i init pi) (Action Control :: es) (Within Q.point z) ->
  measured i init es z.
Proof.
  intros sym i init pi es z Start Path.
  destruct (NativeUnrFrameImages.prefix _ _ _ _ Start Path)
    as (a & seed & policy & tail & Same & Eq & Run & _ & Placed).
  injection Same as <- <- <-. injection Eq as <-.
  unfold measured. cbv zeta. intros names addr bs Listed Places.
  pose proof (fun f => NativeUnrFrameSchedule.schedule sym i init pi es z names addr bs f
    Start Run Listed Places) as Check.
  split.
  - intros Clear Fits. destruct (Placed bs Clear) as (f & Placement).
    pose proof (NativeUnrFrameStorage.produce sym i init pi es es [] z names addr bs f
      Start Listed Places (eq_sym (app_nil_r es)) Run (enough _ _ _ _ _ _ Placement Fits)) as Full.
    exists f. exact (conj (proj2 (Check f) Full) Full).
  - intros f Good fs gs y h Cut Prefix Here.
    destruct (proj1 (Check f) Good) as [[All _] _].
    assert (Layout : layout bs f (Q.initial i init) fs).
    { intros us vs w Eq Part. subst fs.
      destruct (All us (vs ++ gs) w (eq_trans Cut (eq_sym (app_assoc _ _ _))) Part) as [Clear At].
      split; [exact Clear|]. intros e v Ne Step. apply At; [destruct vs; [contradiction|discriminate]|exact Step]. }
    rewrite (volume _ _ _ _ _ _ _ Prefix Layout Here).
    split; [reflexivity|]. apply disjoint_total. exact (proj1 (All _ _ _ Cut Prefix) h Here).
Qed.
