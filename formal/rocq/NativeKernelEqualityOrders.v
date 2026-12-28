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
  NativeKernelPrimitiveDivision NativeKernelNormalizerTargets NativeKernelNormalizerStep NativeKernelIntegerOrders NativeTermOrder
  NativeKernelPrimitiveEquality NativeKernelListOrder NativeKernelComparatorOrders NativeKernelComparatorRecursion.
Import ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Hint Resolve readable_work : copies.

(* In Equal and NotEqual the choice goes to the comparison of the two
   signs. Keep the two polynomial renders and moves in their source order. *)
Definition sign_code (E : platform) :
    normalizer -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c d e =>
          kernel_body E (kernel E) int_normal_id [a;b;c;d;e]) in
        let body := eval residual in src in
        let sub := constr:(kernel E (arith_id "compare")) in
        let lifted := eval pattern sub in body in
        lazymatch lifted with ?f _ => exact f end).

Lemma original_sign : forall E a b c d e,
  sign_code E (kernel E (arith_id "compare")) a b c d e =
  kernel_body E (kernel E) int_normal_id [a;b;c;d;e].
Proof. intros. reflexivity. Qed.

Definition sign_dispatch (picks : list selection) : dispatch :=
  fun E i args =>
    if Pos.eqb i int_normal_id then
      match args with
      | [a;b;c;d;e] => sign_code E (nested_terms picks E) a b c d e
      | _ => undefined
      end
    else kernel E i args.

Ltac enter_sign :=
  lazymatch goal with
  | |- wp (sign_dispatch ?picks ?E _ [?a;?b;?c;?d;?e]) ?Q ?X ?s =>
      let code := eval lazy beta iota zeta delta [sign_code] in
        (sign_code E (nested_terms picks E) a b c d e) in
      lazymatch code with context [nested_terms picks E _] =>
        change (wp code Q X s)
      end
  end.

Ltac start_sign :=
  intros refuse a b d L z g p q N n B A1 A2 [Lf D] W Len F Ne P Q Z after; subst after;
  pose proof (B _ _ P) as Pn; pose proof (B _ _ Q) as Qn;
  destruct d as [vl|r|r]; cbn [gives] in D; [subst vl | pose proof (fetch_root _ _ _ _ D B) as Rn;
    pose proof (separate_limits _ _ _ _ _ _ P (ltac:(apply no_limits_vector; apply Forall_forall; intros; apply no_limits_term)) D) as Rp;
    pose proof (separate_limits _ _ _ _ _ _ Q (ltac:(intros [|[] path] limits; discriminate)) D) as Rq | contradiction];
  cbn [every List.length map] in F, Len, P |- *;
  numerals; enter_sign; inline_terms.

Theorem scheduled_equality : forall picks o w s x y, int_ty_ok w s = true ->
  (o = OEq \/ o = ONe) -> primitive_contract o w s [x; y] (sign_dispatch picks).
Proof.
  intros picks o w s x y Ok H. pose proof (byte_op o) as Fo.
  assert (Ar : arity o = 2) by (destruct H as [-> | ->]; reflexivity).
  assert (Op : arithmetic_number (op_number o) = false) by (destruct H as [-> | ->]; reflexivity).
  start_sign.
  all: destruct F as [X [Y _]];
    repeat (tryif lazymatch goal with |- wp (switch _ _) _ _ _ => idtac end then fail
      else first [progress rewrite Ar | progress rewrite Op | primitive_step | split_if; try excluded]); try solve [primitive_raise].
  all: repeat (apply wp_switch_miss; [destruct H as [-> | ->]; reflexivity | reflexivity |]).
  all: apply wp_switch_hit; [destruct H as [-> | ->]; reflexivity|].
  all: primitive_run; try solve [primitive_raise | excluded].

  all: enter; primitive_run; try solve [primitive_raise].

  all: apply (wp_alike _ _ _ _ _ _ _ (read_from_zero refuse _ _)).
  all: eapply wp_mono;
    [eapply (read_spec refuse w s L Ok W Lf x 0 _ q _ _ z);
      [ below_tac | cbn [memory]; own_fetch | cbn [memory]; own_fetch | cbn [memory]; own_fetch
      | exact X | lookup_tac | exact Z
      | cbn [root at_cell]; lia | cbn [root at_cell]; lia | cbn [root at_cell]; lia | lia ]
    | intros [M k] result ((z1 & Z1 & E & Dk) & [(row & -> & Pf & ->) | (err & -> & ke & se & Ke & ->)])
    | intros [M k] e ((z1 & Z1 & E & Dk) & Xe) ];
    cbn [memory next] in E, Dk; subst M; repeat rewrite update_cons by lia.
  all: remember (Normalize.read w s x) as lhs in *; primitive_run; try solve [arithmetic_failure].

  all: assert (Qp : lookup q (update p (Cell g (VVec (RClass C_Term) [])) N) = Some (Cell 0 (VInt (KU 64) z))) by lookup_tac.
  all: apply (wp_alike _ _ _ _ _ _ _ (read_from_zero refuse _ _)).
  all: eapply wp_mono;
    [eapply (read_spec refuse w s L Ok W Lf y 0 _ q _ _ z1);
      [ below_tac | cbn [memory]; own_fetch | cbn [memory];
        first [own_fetch | repeat rewrite fetch_there by lia; rewrite (fetch_past_update q _ _ _ _ Qp) by lia; own_fetch] | cbn [memory]; own_fetch
      | exact Y | lookup_tac | exact Z1
      | cbn [root at_cell]; lia | cbn [root at_cell]; lia | cbn [root at_cell]; lia | lia ]
    | intros [M j] result ((z2 & Z2 & E & Dj) & [(row & -> & Pg & ->) | (err & -> & ke & se & Ke & ->)])
    | intros [M j] e ((z2 & Z2 & E & Dj) & Xe) ];
    cbn [memory next] in E, Dj; subst M; repeat rewrite update_cons by lia; rewrite update_update.
  all: remember (Normalize.read w s y) as rhs in *; primitive_run; try solve [arithmetic_failure].

  (* Subtract the second work from the first using the ring's minus one. *)
  all: sum_units w constr:(width_bound w s Ok) scale_minus_one ltac:(primitive_run) ltac:(arithmetic_failure).
  all: eapply wp_mono;
    [eapply (sum_argument refuse w s L Ok W Lf);
      [ split; reflexivity | below_tac | own_fetch
      | first [own_fetch | repeat rewrite fetch_there by lia; rewrite (fetch_past_update q _ _ _ _ Qp) by lia; own_fetch]
      | own_fetch | exact Pf | exact Pg | apply scale_minus_one; exact (width_bound w s Ok)]
    | intros [M l] result (E & Ll & [(row & -> & Pd & ->) | (err & -> & ke & se & Ke & ->)])
    | intros [M l] e (E & Ll & Xe) ];
    cbn [memory next] in E, Ll; subst M.
  all: remember (psum (tmod w) lhs rhs (tmod w - 1)) as delta in *; primitive_run; try solve [arithmetic_failure].

  all: eapply wp_mono;
    [eapply (finish_spec refuse _ w s delta); [below_tac | cbn [memory]; own_fetch | exact Pd | exact Ok]
    | intros [M kf] result (E & Lk & ->)
    | intros [M kf] e (E & Lk & Xe) ];
    cbn [memory next] in E, Lk; subst M; destruct delta as [ds c]; repeat primitive_step; try solve [arithmetic_failure].

  all: try solve [pose proof (coefficient_range_wide w c (width_bound w s Ok) (proj2 (proj2 (proj2 Pd)))) as C; unfold fits_wide in C; lia].
  (* Keep one continuation for the two values of the initial Boolean. *)
  all: rewrite literal_flag.
  all: remember (b2z (c =? 0)%Z) as flag in *.
  all: assert (Bf : (0 <= flag <= 1)%Z) by (subst flag; destruct (b2z_bool (c =? 0)%Z); lia).
  all: primitive_run; try solve [excluded | arithmetic_failure | lia].

  all: try solve [match goal with D : List.length _ = 0 |- _ =>
    apply length_zero_iff_nil in D; subst ds; subst flag;
    equality_value (Lit 1 false (b2z (c =? 0)%Z)) ltac:(apply flag_fits);
    destruct H as [-> | ->]; try solve [excluded];
    unfold nprim; rewrite Ok; cbn [arity negb List.length orb Nat.eqb]; unfold Normalize.equal;
    rewrite <- Heqlhs, <- Heqrhs, <- Heqdelta; reflexivity end].

  all: eapply wp_mono;
    [eapply (render_spec refuse _ w s (ds,c)); [below_tac | cbn [memory]; own_fetch | exact Pd | exact Ok]
    | intros [M kr] result (E & Lr & ->)
    | intros [M kr] e (E & Lr & Xe) ];
    cbn [memory next] in E, Lr; subst M; primitive_run; try solve [arithmetic_failure].
  all: eapply wp_mono;
    [eapply (negated_spec refuse _ w s (ds,c)); [below_tac | cbn [memory]; own_fetch | exact Pd | exact Ok]
    | intros [M kn] result (E & Ln & ->)
    | intros [M kn] e (E & Ln & Xe) ];
    cbn [memory next] in E, Ln; subst M; primitive_run; try solve [arithmetic_failure].
  all: pose proof (pneg_fits w (ds,c) (width_bound w s Ok) Pd) as Pn'.
  all: apply wp_render_temporary, wp_cell; cbv beta; eapply wp_mono;
    [eapply (render_spec refuse _ w s _); [below_tac | cbn [memory]; own_fetch | exact Pn' | exact Ok]
    | intros [M ko] result (E & Lo & ->)
    | intros [M ko] e (E & Lo & Xe) ];
    cbn [memory next] in E, Lo; subst M; primitive_run; try solve [arithmetic_failure].

  Optimize Proof.
  all: before_rendering.
  all: pose proof (render_fits w s Ok _ Pd) as Tpos.
  all: pose proof (render_fits w s Ok _ Pn') as Tneg.
  all: eapply wp_pure;
    [eapply (nested_terms_ok picks refuse);
      [below_tac | cbn [gives memory]; own_fetch | cbn [gives memory]; own_fetch | exact Tpos | exact Tneg]
    | intros kc result Lc Yc; unfold yields in Yc; subst result
    | intros kc e Lc Xe; cbv beta iota; primitive_run; arithmetic_failure ]; cbv beta iota.
  Optimize Proof.
  all: try (remember (render w s (ds,c)) as pos in *; remember (render w s (pneg (tmod w) (ds,c))) as neg in *).
  all: try solve [arithmetic_failure].
  (* Process the two ways of passing limits separately to bound proof memory. *)
  1: { choose_rendering. all: shelve. }
  Optimize Proof.
  1: { choose_rendering. all: shelve. }
  Unshelve.

  Optimize Proof.
  all: assert (Nz : ds <> []) by (intro Hds; subst ds; cbn [List.length] in *; lia).
  all: match goal with D : (match tcmp ?positive ?negative with Eq => true | Lt => true | Gt => false end) = ?b |- _ =>
         assert (Order : tlt negative positive = negb b) by
           (unfold tlt; rewrite (term_compare_reverse negative positive); destruct (tcmp positive negative); cbn in D; cbn; congruence)
       end.
  all: match goal with D : tlt _ _ = ?choice |- _ =>
    equality_value (Prim OEq w s [if choice then neg else pos; litw w s 0])
      ltac:(apply binary_fits; [exact W | destruct choice; assumption | apply litw_fits; [exact Ok | unfold fits_wide; lia]])
  end.
  all: destruct H as [-> | ->]; try solve [excluded];
    unfold nprim; rewrite Ok; cbn [arity negb List.length orb Nat.eqb]; unfold Normalize.equal;
    rewrite <- Heqlhs, <- Heqrhs, <- Heqdelta; subst pos neg; (destruct ds; [contradiction | cbn [fst]; rewrite Order; reflexivity]).
Qed.
