(* Equal and NotEqual in kernel/src/arithmetic.cpp compare a polynomial
   difference with zero. When there are monomials the native kernel chooses
   the lesser of the two rendered signs in its term order. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelFactSteps NativeKernelReader NativeKernelWork NativeKernelReading NativeKernelRendering
  NativeKernelTreeCopies NativeKernelPrimitiveResults NativeKernelContext NativeKernelPrimitiveStart NativeKernelPolynomial
  NativeKernelPrimitiveMoves NativeKernelPrimitiveArithmetic NativeKernelComparison NativeKernelPredicates NativeTermOrder.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Hint Resolve readable_work : copies.

Lemma literal_flag : forall b : bool,
  (if b then v <- ret (VInt (KI 32) 1); ret (RVal v) else v <- ret (VInt (KI 32) 0); ret (RVal v))
  = ret (RVal (VInt (KI 32) (b2z b))).
Proof. intros []; reflexivity. Qed.

Ltac equality_value t F :=
  let T := fresh "Fit" in assert (T : term_fits t) by F;
  lazymatch goal with
  | |- wp (kernel _ _ [RMove _]) _ _ _ =>
    eapply move_negate with (x:=t); [own_fetch| assign_tac |];
    eapply wp_pure;
      [eapply negate_spec; [below_tac | exact T]
      | intros k' val Lval Eq; unfold yields in Eq; subst val; cbv beta iota;
        primitive_run; try solve [arithmetic_failure]; arithmetic_after; left; exists (Normalize.negate t);
        split; [reflexivity|]; split; [apply negate_fits; exact T|]
      | intros k' e Lval Xe; cbv beta iota; primitive_run; arithmetic_failure ]
  | _ => arithmetic_after; left; exists t; split; [reflexivity|]; split; [exact T|]
  end.

Lemma equality_arguments : forall E A (a b c : NativeCxxOperands.operand)
    (k : list rv -> exec A) Q X M n x y,
  NativeCxxOperands.act a = ret x ->
  wp (NativeCxxOperands.act b) (fun u r => u = State M (S n) /\ r = y) X (State M (S n)) ->
  wp (NativeCxxOperands.act c)
     (fun u t => wp (NativeCxxOperands.act b) (fun v r => v = u /\ r = y) X u /\
                 wp (k [x; y; t]) Q X u) X (State M (S n)) ->
  wp (fun d s => NativeCxxOperands.in_any_order (turn E (next s)) [a; b; c] k d (State (memory s) (S (next s)))) Q X (State M n).
Proof. exact render_arguments. Qed.

Ltac equality_type := render_type.
Ltac before_rendering :=
  eapply equality_arguments; [reflexivity | cbn [NativeCxxOperands.act]; equality_type
    | cbn [NativeCxxOperands.act]; primitive_run; try solve [arithmetic_failure]].
Ltac after_rendering :=
  lazymatch goal with |- wp _ _ _ _ /\ wp _ _ _ _ => split; [equality_type | ] end.

Ltac choose_rendering :=
  repeat (repeat first [after_rendering | advance_generation | fact_extra | own_step]; try (split_if; try excluded));
  try solve [arithmetic_failure | excluded].

Lemma primitive_equality : forall o w s x y, int_ty_ok w s = true ->
  (o = OEq \/ o = ONe) -> primitive_case o w s [x; y].
Proof.
  intros o w s x y Ok H. pose proof (byte_op o) as Fo.
  assert (Ar : arity o = 2) by (destruct H as [-> | ->]; reflexivity).
  assert (Op : arithmetic_number (op_number o) = false) by (destruct H as [-> | ->]; reflexivity).
  primitive_start.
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
    [eapply (compare_refines_proof NativeKernelDescriptions.describe_type_spec);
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
