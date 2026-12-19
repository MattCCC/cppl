(* Decide the post-copy arithmetic outcome from the final mathematical
   coefficients. Intermediate overflow cannot be cancelled by a later
   row of the donor. Allocation failure interrupts this decision. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelLinear NativeKernelLogic
  NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractExits
  NativeKernelSubtractDiagnostic NativeKernelSubtractReporting NativeKernelSubtractAgreement.
Local Open Scope nat_scope.

Definition difference_fits R D x y := rows_fit (subtract_rows D R) /\ fits_wide (x-y).

Theorem difference_decision : forall E a c b d h u R D steps pre view how x y,
  increasing R -> increasing D -> walk_result E a c b d h u R D steps pre view how ->
  (after_constant x y how = Continue <->
    difference_fits R D x y /\ forall e, how <> Failed e).
Proof.
  intros E a c b d h u R D steps pre view how x y I J Walk.
  split.
  - destruct how; try discriminate. cbn [after_constant].
    destruct (in_kind (KI 128) (x-y)) eqn:Bound; [|discriminate].
    intros _. destruct Walk as (_ & _ & f & g & t & _ & _ & Fit).
    split; [split; [exact Fit|now apply wide_in_kind]|discriminate].
  - intros [Good Run].
    pose proof (overflow_excludes_result _ _ _ _ _ _ _ _ _ _ _ _ x y _ I J Walk) as Bad.
    destruct how as [| |e].
    + cbn [after_constant]. now rewrite (proj2 (wide_in_kind _) (proj2 Good)).
    + exfalso. exact (Bad eq_refl Good).
    + exfalso. exact (Run e eq_refl).
Qed.

Lemma diagnostic_iff_overflow : forall x y how,
  (exists site, phase x y how = Some site) <-> after_constant x y how = Overflow.
Proof.
  intros x y [| |e]; cbn [phase after_constant].
  - destruct (in_kind (KI 128) (x-y)).
    + split; [intros [site H]|]; discriminate.
    + split; [auto|intros; eexists; reflexivity].
  - split; [auto|intros; eexists; reflexivity].
  - split; [intros [site H]|]; discriminate.
Qed.

Lemma no_diagnostic_when_fitting : forall E a c b d h u R D steps pre view how x y,
  increasing R -> increasing D -> walk_result E a c b d h u R D steps pre view how ->
  difference_fits R D x y -> phase x y how = None.
Proof.
  intros E a c b d h u R D steps pre view how x y I J Walk Good.
  destruct (phase x y how) as [site|] eqn:Report; [|reflexivity].
  exfalso. eapply (overflow_excludes_result _ _ _ _ _ _ _ _ _ _ _ _ x y _ I J Walk);
    [apply diagnostic_iff_overflow; now exists site|exact Good].
Qed.

Definition expression_success v :=
  RVal (VExp (RClass C_Expression) (RClass C_CoreError) true v).

Theorem captured_result : forall E lhs rhs M n R D x y s v,
  below n M -> gives M lhs (enc_expression R x) -> gives M rhs (enc_expression D y) ->
  rows_fit R -> increasing R -> fits_wide x -> rows_fit D -> increasing D -> fits_wide y ->
  ends (builder_subtract E lhs rhs) (State M n) (Returned s (expression_success v)) ->
  memory s = M /\ n <= next s /\ v = enc_expression (subtract_rows D R) (x-y) /\
  difference_fits R D x y.
Proof.
  intros E lhs rhs M n R D x y s v Bound L H FR I X FD J Y [depth Run].
  destruct (subtract_spec E lhs rhs R x D y M n Bound L H FR I X FD J Y)
    as [o [[k Finish] Post]].
  specialize (Run (depth+k) ltac:(lia)). specialize (Finish (depth+k) ltac:(lia)).
  unfold builder_subtract in Run. rewrite Run in Finish. injection Finish as <-.
  destruct Post as [Keep [Clock [[e [Value [Terms [Constant [_ [Fit Wide]]]]]]|[err [Bad _]]]]];
    [|discriminate].
  split; [exact Keep|]. split; [exact Clock|].
  rewrite Terms, Constant in *. split; [now injection Value|exact (conj Fit Wide)].
Qed.
