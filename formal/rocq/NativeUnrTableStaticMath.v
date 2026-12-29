From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments
  NativeUnrTableRegistrationConstrain NativeUnrTableScaleMultiply NativeUnrTableNatural NativeUnrTableIterators.
From CppL Require Import NativeUnrTableStaticTypes NativeUnrTableStaticSites NativeUnrTableSubtractLoop NativeUnrTableIndexGuard.
From CppL Require Linear Semantics.
From CppL Require Import NativeUnrTableStaticEntry NativeUnrTableBuildWrapTools NativeUnrTableBuildWrapProduct NativeUnrTableStaticBounds.
From CppL Require NativeKernelLinearWrap.
From CppL Require NativeKernelCells NativeKernelLinearStatic NativeKernelLinearConstraints.
Import BodySteps.

Local Opaque NativeCxxInteger.convert.
Local Abbreviation converted x := (NativeCxxInteger.convert (KI 128) x).
Local Abbreviation fits x := (NativeCxxInteger.in_kind (KI 128) x).

Definition first_product := Eval vm_compute in match after_projection with SSeq _ (SSeq _ test) => test | _ => SSkip end.
Definition math_names n a p donor known c f b :=
  ("second", LObj (RInt (KI 128)) (at_cell (S b))) ::
  ("first", LObj (RInt (KI 128)) (at_cell b)) :: bounds_names n a p donor known c f.
Definition math_block n a p donor known c f b ret :=
  run_statement static_kind None (math_names n a p donor known c f b) first_product
    (fun _ => done CNext) (fun out => Leave (Leave (drop_bounds ret out))).
Definition math_stack b f c K :=
  Automatic (S b) :: Automatic b :: Automatic (S f) :: Automatic f :: Automatic c :: K.
Definition bound_from (upper : bool) (lo hi : Z) x :=
  if Z.leb 0 x then if upper then hi else lo else if upper then lo else hi.
Definition measured_bound (upper : bool) :=
  ECond (EBin BGe (EId "coefficient" []) (EInt 0 SufNone))
    (EId (if upper then "high" else "low") []) (EId (if upper then "low" else "high") []).
Definition static_product upper := ECall (EFunction 425)
  [EId "coefficient" []; measured_bound upper; EId (if upper then "second" else "first") []].
Definition static_add (upper : bool) := ECall (EFunction 424)
  [EId (if upper then "greatest" else "least") []; EId (if upper then "second" else "first") []].

Lemma static_operand : forall upper E s n a p donor known c f b lo hi x k K,
  fetch (memory s) (coefficient_field donor) = Some (V_wide x) ->
  fetch (memory s) (at_cell f) = Some (V_wide lo) ->
  fetch (memory s) (at_cell (S f)) = Some (V_wide hi) ->
  fits_wide x -> fits_wide lo -> fits_wide hi ->
  passage E [] (Running (wrap_eval (math_names n a p donor known c f b) (measured_bound upper)
    (fun r => NativeUnrLibrary.into kernel_layout (RInt (KI 128)) r (fun v => k (RVal v)))) K s)
    (Running (k (RVal (V_wide (bound_from upper lo hi x)))) K s).
Proof.
  intros * Get Left Right X Lo Hi.
  expose_source. eapply pass_load; [exact Get|reflexivity|reflexivity|]. expose_source.
  change (Z.max 128 32) with 128%Z.
  rewrite (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl),
    (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) X)).
  unfold bound_from. destruct (Z.leb 0 x), upper; expose_source.
  all: eapply pass_load; [first [exact Left|exact Right]|reflexivity|reflexivity|]; expose_source;
    rewrite ?(NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind lo) Lo)),
      ?(NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind hi) Hi)); apply resting.
Qed.

Lemma static_multiply : forall upper E M clock n a p donor known c f b lo hi x N k K,
  let out := bound_slot upper b in let y := bound_from upper lo hi x in
  NativeCxxLogic.below clock M -> fetch M out = Some (V_wide 0) ->
  fetch M (coefficient_field donor) = Some (V_wide x) ->
  fetch M (at_cell f) = Some (V_wide lo) -> fetch M (at_cell (S f)) = Some (V_wide hi) ->
  fits_wide x -> fits_wide lo -> fits_wide hi ->
  assign false M out (V_wide (converted (x*y))) = Some N ->
  passage E [] (Running (wrap_eval (math_names n a p donor known c f b) (static_product upper) k)
    K (State M clock)) (Running (k (RVal (VBool (fits (x*y))))) K (State N (product_end clock))).
Proof.
  intros * Below Old Get Left Right X Lo Hi Put.
  assert (Range : fits_wide y) by (unfold y,bound_from; destruct (Z.leb 0 x),upper; assumption).
  pose proof (@multiply_reference ClientOnly E M (S clock) out (V_wide 0) 0 x y N
    (NativeCxxLogic.below_later _ _ _ Below (Nat.le_succ_diag_r _)) Old eq_refl Old X Range Put) as Mul.
  destruct upper; expose_source.
  - eapply bound_order with (v:=RVal (V_wide x))
      (w:=RVal (V_wide (bound_from true lo hi x))) (p:=out).
    + eapply (wide_input _ _ _ (coefficient_field donor)); [intro;reflexivity|exact Get|exact X].
    + intros h J. exact (static_operand true E (tick (State M clock)) n a p donor known c f b
                         lo hi x h J Get Left Right X Lo Hi).
    + intro. reflexivity.
    + exact (Mul k K).
  - eapply bound_order with (v:=RVal (V_wide x))
      (w:=RVal (V_wide (bound_from false lo hi x))) (p:=out).
    + eapply (wide_input _ _ _ (coefficient_field donor)); [intro;reflexivity|exact Get|exact X].
    + intros h J. exact (static_operand false E (tick (State M clock)) n a p donor known c f b
                         lo hi x h J Get Left Right X Lo Hi).
    + intro. reflexivity.
    + exact (Mul k K).
Qed.

Lemma static_sum : forall upper E M clock n a p donor known c f b x y N k K,
  let out := bound_slot upper n in
  NativeCxxLogic.below clock M -> fetch M out = Some (V_wide x) ->
  fetch M (bound_slot upper b) = Some (V_wide y) -> fits_wide y ->
  assign false M out (V_wide (converted (x+y))) = Some N ->
  passage E [] (Running (wrap_eval (math_names n a p donor known c f b) (static_add upper) k)
    K (State M clock)) (Running (k (RVal (VBool (fits (x+y))))) K (State N (add_end clock))).
Proof.
  intros * Below Old Get Fit Put.
  pose proof (prepared_add E M clock (if upper then S n else n) x y N k K Below Old Fit Put) as Add.
  destruct upper; expose_source; eapply two_inputs with (v:=RLoc out) (w:=RVal (V_wide y)).
  - intros h J. apply resting.
  - eapply (wide_input _ _ _ (at_cell (S b))); [intro;reflexivity|exact Get|exact Fit].
  - exact Add.
  - intros h J. apply resting.
  - eapply (wide_input _ _ _ (at_cell b)); [intro;reflexivity|exact Get|exact Fit].
  - exact Add.
Qed.

Definition static_result ctl l h :=
  match ctl with
  | CNext => fits_wide l /\ fits_wide h
  | CReturn v => v = static_option None
  | _ => False
  end.
Local Ltac before_temp :=
  cbn [root at_cell bound_slot]; cbv delta [product_end add_end] beta in *; lia.
Local Ltac temp_below Low :=
  unfold static_store,narrowed_mem;
  repeat (apply NativeCxxLogic.below_cons; [|before_temp]);
  eapply NativeCxxLogic.below_later; [exact Low|before_temp].
Local Ltac local_get :=
  unfold bound_slot,static_store,narrowed_mem; cbn beta iota;
  repeat first [exact (NativeCxxLogic.fetch_here _ _ _ [] _)
               |rewrite NativeCxxLogic.fetch_there by before_temp].
Local Ltac local_put :=
  unfold bound_slot,static_store,narrowed_mem; cbn beta iota;
  repeat first [solve [apply NativeCxxLogic.assign_here; reflexivity]
               |apply NativeCxxLogic.assign_there; [before_temp|]].
Local Ltac close_products := expose_source; do 5 apply pass_leave; apply resting.

Lemma static_math_runs : forall E M n a p donor known c f b g idx ret K l h lo hi x,
  let N := static_store n M l h in
  let R := static_store f (narrowed_mem N a g idx c) lo hi in
  NativeCxxLogic.below n M -> S (S n) <= c -> c < f -> S (S f) <= b ->
  fetch N (coefficient_field donor) = Some (V_wide x) ->
  fits_wide x -> fits_wide lo -> fits_wide hi ->
  exists d ll hh ctl,
    b <= d /\ static_result ctl ll hh /\
    passage E [] (Running (static_math n a p donor known c f ret)
      (Automatic (S f) :: Automatic f :: Automatic c :: K) (State R b))
      (Running (ret ctl) K (State (static_store n M ll hh) d)).
Proof.
  intros * Below Later Next Temp Coeff Fit Lo Hi.
  assert (Low : NativeCxxLogic.below c N) by (unfold N,static_store;
    do 2 (apply NativeCxxLogic.below_cons; [|lia]);
    eapply NativeCxxLogic.below_later; [exact Below|lia]).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Coeff Low) as C.
  assert (Preamble : passage E [] (Running (static_math n a p donor known c f ret)
      (Automatic (S f) :: Automatic f :: Automatic c :: K) (State R b))
    (Running (math_block n a p donor known c f b ret) (math_stack b f c K)
       (State (static_store b R 0 0) (S (S b))))).
  { expose_source. rewrite ?(NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl).
    apply pass_begin. expose_source. rewrite ?(NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl).
    apply pass_begin. apply resting. }
  set (x1 := (x * bound_from false lo hi x)%Z). set (x2 := (x * bound_from true lo hi x)%Z).
  set (f1 := product_end (S (S b))). set (f2 := product_end f1).
  set (f3 := add_end f2). set (f4 := add_end f3).
  assert (Read1 : forall z y, fetch (static_store b R z y) (coefficient_field donor) = Some (V_wide x))
    by (intros; unfold R,static_store,narrowed_mem; rewrite !NativeCxxLogic.fetch_there by lia; exact Coeff).
  assert (First : forall k,
      passage E [] (Running (wrap_eval (math_names n a p donor known c f b) (static_product false) k)
                     (math_stack b f c K) (State (static_store b R 0 0) (S (S b))))
        (Running (k (RVal (VBool (fits x1)))) (math_stack b f c K) (State (static_store b R (converted x1) 0) f1))).
  { intros k. eapply (static_multiply false _ _ _ _ _ _ _ _ _ _ _ lo hi x);
      [unfold R,N; temp_below Below|unfold R; local_get|apply Read1
      |unfold R; local_get|unfold R; local_get|exact Fit|exact Lo|exact Hi|unfold R; local_put]. }
  destruct (fits x1) eqn:F1.
  2: { exists f1,l,h,(CReturn (static_option None)). split; [before_temp|]. split; [reflexivity|].
       eapply (passage_join E [] _ _ [] _ Preamble).
       eapply (passage_join E [] _ _ [] _ (First _)). close_products. }
  rewrite (NativeCxxInteger.convert_in_kind _ _ F1) in First.
  assert (Second : forall k,
      passage E [] (Running (wrap_eval (math_names n a p donor known c f b) (static_product true) k)
                     (math_stack b f c K) (State (static_store b R x1 0) f1))
        (Running (k (RVal (VBool (fits x2)))) (math_stack b f c K) (State (static_store b R x1 (converted x2)) f2))).
  { intros k. eapply (static_multiply true _ _ _ _ _ _ _ _ _ _ _ lo hi x);
      [unfold R,N; temp_below Below|unfold R; local_get|apply Read1
      |unfold R; local_get|unfold R; local_get|exact Fit|exact Lo|exact Hi|unfold R; local_put]. }
  destruct (fits x2) eqn:F2.
  2: { exists f2,l,h,(CReturn (static_option None)). split; [before_temp|]. split; [reflexivity|].
       eapply (passage_join E [] _ _ [] _ Preamble).
       eapply (passage_join E [] _ _ [] _ (First _)).
       eapply (passage_join E [] _ _ [] _ (Second _)). close_products. }
  rewrite (NativeCxxInteger.convert_in_kind _ _ F2) in Second.
  set (L := (l+x1)%Z). set (H := (h+x2)%Z).
  set (NextStore := fun z y => static_store b
    (static_store f (narrowed_mem (static_store n M z y) a g idx c) lo hi) x1 x2).
  assert (LowSum : forall k,
      passage E [] (Running (wrap_eval (math_names n a p donor known c f b) (static_add false) k)
                     (math_stack b f c K) (State (NextStore l h) f2))
        (Running (k (RVal (VBool (fits L)))) (math_stack b f c K)
          (State (NextStore (converted L) h) f3))).
  { intros k. unfold NextStore. eapply (static_sum false _ _ _ _ _ _ _ _ _ _ _ l x1);
      [temp_below Below|local_get|local_get|apply NativeKernelLinear.wide_in_kind; exact F1|local_put]. }
  destruct (fits L) eqn:FL.
  2: { exists f3,(converted L),h,(CReturn (static_option None)). split; [before_temp|]. split; [reflexivity|].
       eapply (passage_join E [] _ _ [] _ Preamble).
       eapply (passage_join E [] _ _ [] _ (First _)).
       eapply (passage_join E [] _ _ [] _ (Second _)).
       eapply (passage_join E [] _ _ [] _ (LowSum _)). close_products. }
  rewrite (NativeCxxInteger.convert_in_kind _ _ FL) in LowSum.
  assert (HighSum : forall k,
      passage E [] (Running (wrap_eval (math_names n a p donor known c f b) (static_add true) k)
           (math_stack b f c K) (State (NextStore L h) f3))
        (Running (k (RVal (VBool (fits H)))) (math_stack b f c K)
          (State (NextStore L (converted H)) f4))).
  { intros k. unfold NextStore. eapply (static_sum true _ _ _ _ _ _ _ _ _ _ _ h x2);
      [temp_below Below|local_get|local_get|apply NativeKernelLinear.wide_in_kind; exact F2|local_put]. }
  exists f4,L,(converted H),(if fits H then CNext else CReturn (static_option None)).
  split; [before_temp|]. split.
  - destruct (fits H) eqn:FH; [|reflexivity]. rewrite (NativeCxxInteger.convert_in_kind _ _ FH).
    split; apply NativeKernelLinear.wide_in_kind; assumption.
  - eapply (passage_join E [] _ _ [] _ Preamble).
    eapply (passage_join E [] _ _ [] _ (First _)).
    eapply (passage_join E [] _ _ [] _ (Second _)).
    eapply (passage_join E [] _ _ [] _ (LowSum _)).
    eapply (passage_join E [] _ _ [] _ (HighSum _)).
    destruct (fits H); close_products.
Qed.
