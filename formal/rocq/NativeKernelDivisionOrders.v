(* The two arithmetic helpers are selected only after both literal
   operands have been read. Division by zero and the nonliteral
   arithmetic paths stay in the captured normalizer. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelFactSteps NativeKernelReader NativeKernelWork NativeKernelReading NativeKernelRendering
  NativeKernelTreeCopies NativeKernelPrimitiveResults NativeKernelContext NativeKernelPrimitiveStart NativeKernelPolynomial
  NativeKernelPrimitiveMoves NativeKernelPrimitiveArithmetic NativeKernelComparison NativeKernelPredicates
  NativeCxxOperandSelection NativeKernelHelperSelection NativeKernelDivisionOrder NativeKernelComparisonMoves
  NativeKernelPrimitiveDivision NativeKernelNormalizerTargets NativeKernelNormalizerStep NativeKernelIntegerOrders.
Import ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Definition division_code (E : platform) :
    normalizer -> normalizer -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c d e =>
          kernel_body E (kernel E) int_normal_id [a;b;c;d;e]) in
        let body := eval residual in src in
        let div := constr:(kernel E (op_at "divide")) in
        let rem := constr:(kernel E (op_at "remainder")) in
        let lifted := eval pattern div, rem in body in
        lazymatch lifted with ?f _ _ => exact f end).

Lemma original_division : forall E a b c d e,
  division_code E (kernel E (op_at "divide")) (kernel E (op_at "remainder")) a b c d e =
  kernel_body E (kernel E) int_normal_id [a;b;c;d;e].
Proof. reflexivity. Qed.

Definition division_dispatch (pick : selection) : dispatch :=
  fun E i args =>
    if Pos.eqb i int_normal_id then
      match args with
      | [a;b;c;d;e] => division_code E (helper_call divide_body pick E)
          (helper_call remainder_body pick E) a b c d e
      | _ => undefined
      end
    else kernel E i args.

Ltac enter_division :=
  lazymatch goal with
  | |- wp (division_dispatch ?pick ?E _ [?a;?b;?c;?d;?e]) ?Q ?X ?s =>
      let code := eval lazy beta iota zeta delta [division_code] in
        (division_code E (helper_call divide_body pick E) (helper_call remainder_body pick E)
          a b c d e) in
      lazymatch code with context [helper_call divide_body pick E _] =>
        lazymatch code with context [helper_call remainder_body pick E _] =>
          change (wp code Q X s)
        end
      end
  end.

Ltac start_division :=
  intros refuse a b d L z g p q N n B A1 A2 [Lf D] W Len F Ne P Q Z after; subst after;
  pose proof (B _ _ P) as Pn; pose proof (B _ _ Q) as Qn;
  destruct d as [vl|r|r]; cbn [gives] in D; [subst vl | pose proof (fetch_root _ _ _ _ D B) as Rn;
    pose proof (separate_limits _ _ _ _ _ _ P (ltac:(apply no_limits_vector; apply Forall_forall; intros; apply no_limits_term)) D) as Rp;
    pose proof (separate_limits _ _ _ _ _ _ Q (ltac:(intros [|[] path] limits; discriminate)) D) as Rq | contradiction];
  cbn [every List.length map] in F, Len, P |- *;
  numerals; enter_division; inline_terms.

Ltac until_arithmetic_target :=
  repeat (tryif lazymatch goal with |- wp (kernel _ _ _) _ _ _ => idtac
    | |- wp (helper_call _ _ _ _) _ _ _ => idtac end then fail else primitive_step);
  try solve [primitive_raise | excluded].

Theorem routed_division : forall pick o w s x y, int_ty_ok w s = true ->
  (o = OQuot \/ o = ORem) -> primitive_contract o w s [x; y] (division_dispatch pick).
Proof.
  intros pick o w s x y Ok H. pose proof (byte_op o) as Fo.
  assert (Ar : arity o = 2) by (destruct H as [-> | ->]; reflexivity).
  assert (Op : arithmetic_number (op_number o) = false) by (destruct H as [-> | ->]; reflexivity).
  start_division.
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
    cbv beta iota; until_arithmetic_target end).

  all: try solve [lazymatch goal with |- wp (kernel _ _ []) _ _ _ => enter; primitive_run; try solve [primitive_raise | excluded];
       primitive_after; right; eexists; split; [reflexivity|]; do 2 eexists; split; [|reflexivity]; lia end].
  all: try (pose proof (division_wide w s vx vy Ok R Vy ltac:(assumption)) as [Vq Vr];
    split_if; until_arithmetic_target).

  all: try (lazymatch goal with |- wp (helper_call divide_body _ _ _) _ _ _ =>
    eapply wp_pure;
    [eapply (selected_divide pick _ _ _ vx vy); [below_tac | supplied_wide Vx | supplied_wide Vy | exact Vx | exact Vy | assumption | exact Vq]
    | intros m' a' Lm' Yv; unfold yields in Yv; subst a'
    | intros m' e Lm' E ];
    cbv beta iota; until_arithmetic_target;
    eapply wp_pure;
    [eapply (wrap_into_spec refuse _ _ w (sign_number s) (Z.quot vx vy));
      [below_tac | cbn [gives memory]; own_fetch | supplied_wide Vq | exact W | exact Vq]
    | intros m'' a' Lm'' Yv; unfold yields in Yv; subst a'; rewrite wrapped_twrap by exact Ok;
      pose proof (tin_range_wide w s _ Ok Vq) as Vw; remember (twrap w s (Z.quot vx vy)) as ans in *
    | intros m'' e Lm'' E ];
    cbv beta iota; primitive_run; try solve [primitive_raise | excluded] end).
  all: try (lazymatch goal with |- wp (helper_call remainder_body _ _ _) _ _ _ =>
    eapply wp_pure;
    [eapply (selected_remainder pick _ _ _ vx vy); [below_tac | supplied_wide Vx | supplied_wide Vy | exact Vx | exact Vy | assumption]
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

Definition division_op o := match o with OQuot | ORem => true | _ => false end.

Definition arithmetic_orders cmp div :=
  binary_dispatch division_op (division_dispatch div) (choose_comparisons cmp).

Theorem arithmetic_orders_ok : forall cmp div,
  integer_dispatch_ok (arithmetic_orders cmp div).
Proof.
  intros cmp div. apply select_binary; [apply comparisons_ok|].
  intros o w s x y Ok Test. apply routed_division; [exact Ok|].
  destruct o; try discriminate; auto.
Qed.
