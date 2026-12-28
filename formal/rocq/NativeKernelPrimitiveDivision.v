(* Quotient and remainder in normalize_primitive in kernel/src/arithmetic.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelFactSteps NativeKernelReader NativeKernelWork NativeKernelReading NativeKernelRendering
  NativeKernelTreeCopies NativeKernelPrimitiveResults NativeKernelContext NativeKernelPrimitiveStart NativeKernelPolynomial
  NativeKernelPrimitiveMoves NativeKernelPrimitiveArithmetic NativeKernelComparison NativeKernelPredicates.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Lemma literal_is_wide : forall w s t v, int_ty_ok w s = true -> term_fits t ->
  lit_value w s t = Some v -> fits_wide v.
Proof.
  intros w s [i | w' s' z | | | | | |] v Ok F E; try discriminate.
  cbn [lit_value] in E. destruct (same_int w s w' s'); [injection E as <-|discriminate].
  apply tin_range_wide; [exact Ok | exact (proj2 F)].
Qed.

(* A representable dividend is never the least signed 128-bit integer.
   Truncating division therefore fits even with a divisor of -1. *)
Lemma division_wide : forall w s x y, int_ty_ok w s = true ->
  representable w (sign_number s) x = true -> fits_wide y -> y <> 0%Z ->
  fits_wide (Z.quot x y) /\ fits_wide (Z.rem x y).
Proof.
  intros w s x y Ok R Y N.
  assert (X : (- (2 ^ 127 - 1) <= x <= 2 ^ 127 - 1)%Z).
  { destruct (supported_cases w s Ok) as [[-> ->] | B].
    - unfold representable in R. rewrite unbounded_sign in R. change (((- (2 ^ 127 - 1) <=? x) && (x <=? 2 ^ 127 - 1))%Z = true) in R.
      apply andb_true_iff in R as [A B]. apply Z.leb_le in A, B. lia.
    - pose proof (representable_range _ _ _ _ (sign_of_number s) R) as V.
      apply tin_rangeb_iff in V. destruct w; [lia|]. cbn [tin_range] in V.
      unfold Semantics.in_range, min_int, max_int in V.
      pose proof (Z.pow_le_mono_r 2 (Z.of_nat (S w)) 64 ltac:(lia) ltac:(lia)).
      pose proof (Z.pow_le_mono_r 2 (Z.of_nat (S w) - 1) 64 ltac:(lia) ltac:(lia)).
      destruct s; lia. }
  pose proof (Z.rem_bound_abs x y N) as B. pose proof (Z.quot_rem' x y) as E.
  unfold fits_wide in *. assert (Z.abs (Z.quot x y) <= Z.abs x)%Z.
  { assert (Z.abs (y * (Z.quot x y)) <= Z.abs x + Z.abs (Z.rem x y))%Z.
    { replace (y * (Z.quot x y))%Z with (x - Z.rem x y)%Z by lia. lia. }
    rewrite Z.abs_mul in H. nia. }
  lia.
Qed.

Ltac until_division_call :=
  repeat (tryif lazymatch goal with |- wp (kernel _ _ _) _ _ _ => idtac end then fail else primitive_step);
  try solve [primitive_raise | excluded].

(* The recursive call adds references to limits and to the step counter.
   Binding either reference returns a fixed location without reading it. *)
Lemma trailing_references : forall E A (a b c d e : NativeCxxOperands.operand)
    (k : list rv -> exec A) Q X M n x y,
  NativeCxxOperands.act d = ret x ->
  NativeCxxOperands.act e = ret y ->
  (forall F, wp (fun f s => NativeCxxOperands.in_any_order (turn F (next s)) [a;b;c]
    (fun rs => k (rs ++ [x;y])%list) f (State (memory s) (S (next s)))) Q X (State M n)) ->
  wp (fun f s => NativeCxxOperands.in_any_order (turn E (next s)) [a;b;c;d;e]
    k f (State (memory s) (S (next s)))) Q X (State M n).
Proof.
  intros E A a b c d e k Q X M n x y D H Steps.
  assert (Pick : forall code, wp (NativeCxxOperands.in_any_order code [a;b;c]
    (fun rs => k (rs ++ [x;y])%list)) Q X (State M (S n))).
  { intros code. exact (Steps (NativeCxxOrderBridge.turning E (fun _ => code))). }
  pose proof (Pick 0) as C0. pose proof (Pick 1) as C1. pose proof (Pick 2) as C2.
  pose proof (Pick 3) as C3. pose proof (Pick 4) as C4. pose proof (Pick 5) as C5.
  unfold NativeCxxOperands.act in D, H.
  evaluate_units; rewrite D, H; first [exact C0 | exact C1 | exact C2 | exact C3 | exact C4 | exact C5].
Qed.

Ltac division_parameters :=
  lazymatch goal with
  | |- wp (fun d s => NativeCxxOperands.in_any_order _ [_;_;_] _ d _) _ _ _ =>
      primitive_parameters; primitive_run; try solve [primitive_raise | excluded]
  | |- wp (fun d s => NativeCxxOperands.in_any_order _ [_;_;_;_;_] _ d _) _ _ _ =>
      eapply trailing_references; [reflexivity | reflexivity | intro];
      render_step; primitive_run; try solve [primitive_raise | excluded];
      render_step; cbn [List.app]
  end.

Ltac supplied_wide F :=
  first [reflexivity | cbn [gives];
    rewrite Z.mod_small by (clear - F; numerals; lia);
    rewrite Z.add_simpl_r; reflexivity].

Ltac literal_answer :=
  lazymatch goal with
  | |- NativeCxxOrder.moved _ _ _ _ (RVal (V_wide _)) =>
    decide_eqb; primitive_run; try solve [primitive_raise | excluded]
  end.

Lemma primitive_division : forall o w s x y, int_ty_ok w s = true ->
  (o = OQuot \/ o = ORem) -> primitive_case o w s [x; y].
Proof.
  intros o w s x y Ok H. pose proof (byte_op o) as Fo.
  assert (Ar : arity o = 2) by (destruct H as [-> | ->]; reflexivity).
  assert (Op : arithmetic_number (op_number o) = false) by (destruct H as [-> | ->]; reflexivity).
  primitive_start.
  all: destruct F as [X [Y _]];
    repeat (tryif lazymatch goal with |- wp (switch _ _) _ _ _ => idtac end then fail else
      first [progress rewrite Ar | progress rewrite Op | primitive_step | split_if; try excluded]); try solve [primitive_raise].
  all: repeat (apply wp_switch_miss; [destruct H as [-> | ->]; reflexivity | reflexivity |]).
  all: apply wp_switch_hit; [destruct H as [-> | ->]; reflexivity|].
  all: primitive_run; try solve [primitive_raise | excluded].

  all: destruct (lit_value w s x) as [vx|] eqn:Ex; destruct (lit_value w s y) as [vy|] eqn:Ey.
  all: try pose proof (literal_is_wide _ _ _ _ Ok X Ex) as Vx.
  all: try pose proof (literal_is_wide _ _ _ _ Ok Y Ey) as Vy.
  all: cbn [option_map]; try unfold wide.

  (* Leave the representability test opaque until both literals are known. *)
  all: repeat (tryif lazymatch goal with |- wp (kernel _ _ []) _ _ _ => idtac
    | |- wp (kernel _ _ [RLoc _; RVal (V_wide _)]) _ _ _ => idtac end then fail else
    first [primitive_step | split_if; try excluded]); try solve [primitive_raise | excluded].
  all: try solve [unfold fits_wide in *; lia].
  all: try division_parameters.

  (* An identity, a literal zero or an opaque primitive. *)
  all: try solve [primitive_after; left; exists (nprim o w s [x; y]);
    destruct H as [-> | ->]; try solve [excluded];
    unfold nprim; rewrite Ok; cbn [arity negb List.length orb Nat.eqb]; unfold Normalize.divide;
    rewrite Ex, Ey; cbv iota beta; repeat decide_eqb; cbv iota beta;
    (split; [first [reflexivity | rewrite enc_term_prim; reflexivity] |]);
    (split; [first [exact X | apply binary_fits; assumption | split; [exact W | unfold fits_wide; lia]] | reflexivity])].
  all: try (lazymatch goal with |- wp (NativeCxxOperands.read_whole _) _ _ _ =>
    apply NativeCxxOrder.wp_read_whole;
    [cbn [memory NativeCxxOperands.readable]; unfold NativeCxxOperands.whole_at;
      repeat rewrite fetch_there by lia; rewrite (fetch_past_update p _ _ _ _ P) by lia; rewrite D; reflexivity
    | cbv beta iota; primitive_run; try solve [primitive_raise | excluded | exact Logic.I]] end).
  all: try (lazymatch goal with |- wp (kernel _ _ [RLoc _; RVal (V_wide _)]) _ _ _ =>
    eapply wp_pure;
    [eapply (is_representable_spec refuse _ _ w (sign_number s) vx);
      [below_tac | cbn [gives memory]; own_fetch | supplied_wide Vx | exact W | exact Vx]
    | intros m a' Lm Yv; unfold yields in Yv; subst a'; destruct (representable w (sign_number s) vx) eqn:R
    | intros m e Lm E ];
    cbv beta iota; until_division_call end).

  all: try solve [lazymatch goal with |- wp (kernel _ _ []) _ _ _ => enter; primitive_run; try solve [primitive_raise | excluded];
       primitive_after; right; eexists; split; [reflexivity|]; do 2 eexists; split; [|reflexivity]; lia end].
  all: try (pose proof (division_wide w s vx vy Ok R Vy ltac:(assumption)) as [Vq Vr];
    split_if; until_division_call).

  all: try (let div := constr:(NativeKernelTypes.here "divide" 0) in
    lazymatch goal with |- wp (kernel _ div _) _ _ _ =>
    eapply wp_pure;
    [eapply (divide_spec _ _ _ vx vy); [below_tac | supplied_wide Vx | supplied_wide Vy | exact Vx | exact Vy | assumption | exact Vq]
    | intros m' a' Lm' Yv; unfold yields in Yv; subst a'
    | intros m' e Lm' E ];
    cbv beta iota; until_division_call;
    eapply wp_pure;
    [eapply (wrap_into_spec refuse _ _ w (sign_number s) (Z.quot vx vy));
      [below_tac | cbn [gives memory]; own_fetch | supplied_wide Vq | exact W | exact Vq]
    | intros m'' a' Lm'' Yv; unfold yields in Yv; subst a'; rewrite wrapped_twrap by exact Ok;
      pose proof (tin_range_wide w s _ Ok Vq) as Vw; remember (twrap w s (Z.quot vx vy)) as ans in *
    | intros m'' e Lm'' E ];
    cbv beta iota; primitive_run; try solve [primitive_raise | excluded] end).
  all: try (let rem := constr:(NativeKernelTypes.here "remainder" 0) in
    lazymatch goal with |- wp (kernel _ rem _) _ _ _ =>
    eapply wp_pure;
    [eapply (remainder_spec _ _ _ vx vy); [below_tac | supplied_wide Vx | supplied_wide Vy | exact Vx | exact Vy | assumption]
    | intros m' a' Lm' Yv; unfold yields in Yv; subst a'
    | intros m' e Lm' E ];
    cbv beta iota; remember (Z.rem vx vy) as ans in *; primitive_run; try solve [primitive_raise | excluded] end).
  all: try literal_answer.
  all: try (lazymatch goal with |- wp (NativeCxxOperands.steady [] _) _ _ _ =>
    apply NativeCxxOrder.wp_steady_here; [cbn [memory]; decide_eqb; reflexivity |cbv beta iota; primitive_run; try solve [primitive_raise | excluded]] end).
  all: try solve [primitive_after; left; exists (Lit w s ans);
    split; [first [supplied_wide Vw | supplied_wide Vr]|];
    split; [split; assumption |destruct H as [-> | ->]; try solve [excluded];
      unfold nprim; rewrite Ok; cbn [arity negb List.length orb Nat.eqb];
      unfold Normalize.divide; rewrite Ex,Ey; cbv iota beta; decide_eqb; subst ans; reflexivity]].


  (* The only recursive call is x / -1. Its fresh list contains 0 and x. *)
  Optimize Proof.
  all: eapply wp_mono;
    [eapply (prepared_subtraction refuse w s x _ L q z);
      [below_tac | cbn [memory]; own_fetch
      | exact Ok | exact W | exact X | exact Lf | lookup_tac | exact Z | cbn [root at_cell]; lia]
    | intros [M k] result ((z1 & Z1 & E & Dk) & [(row & -> & Pf & ->) | (err & -> & ke & se & Ke & ->)])
    | intros [M k] e ((z1 & Z1 & E & Dk) & Xe) ];
    cbn [memory next] in E, Dk; subst M; repeat rewrite update_cons by lia.
  all: remember (Normalize.read w s (Prim SubWrap w s [Lit w s 0; x])) as v in *; primitive_run;
    try solve [arithmetic_failure].
  all: arithmetic_after; left; exists (render w s v); split; [reflexivity|]; split; [exact Pf |];
    destruct H as [-> | ->]; try solve [excluded];
    unfold nprim; rewrite Ok; cbn [arity negb List.length orb Nat.eqb]; unfold Normalize.divide;
    rewrite Ex, Ey; cbv iota beta; repeat decide_eqb; cbv iota beta; subst v; reflexivity.
Qed.
