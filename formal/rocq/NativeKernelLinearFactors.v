(* The products of factors that the Builder names. No monomial of a polynomial
   is without factors: a product of none is the constant, which every operation
   of Normalize keeps apart (NativeKernelLinearValueModel). So render_factors, which reads the first factor,
   is never given none. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Normalize Certificate NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelInterface NativeKernelPolynomials NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelLinear NativeKernelLinearValueModel.
Import ListNotations.
Local Open Scope nat_scope.

(* Their product is a term of the kernel. *)
Lemma rmul_fits : forall w s fs a, fits_width w -> term_fits a -> every term_fits fs -> term_fits (rmul w s a fs).
Proof.
  intros w s fs. induction fs as [|f fs IH]; intros a W A F; [exact A|]. cbn [rmul every] in *. destruct F as [F1 F2].
  apply IH; [exact W | | exact F2]. cbn [term_fits every List.length]. split; [exact W|]. split; [unfold fits_size; cbn; lia|]. tauto.
Qed.
Theorem render_factors_refines_holds : render_factors_refines.
Proof.
  intros refuse a b w s fs M n B A Bb Ok Nf Lf Ff.
  assert (W : fits_width w).
  { unfold int_ty_ok, int_ok in Ok. unfold fits_width. apply orb_true_iff in Ok as [O|O]; apply andb_true_iff in O as [O1 O2];
      [apply Nat.leb_le in O2 | apply Nat.eqb_eq in O1]; lia. }
  eapply pure_weaken; [exact (render_factors_spec refuse a b w s fs M n B A Bb Nf Ff Lf) | | auto].
  intros r ->. split; [reflexivity|]. destruct fs as [|f fs]; [contradiction|]. cbn [every] in Ff. apply rmul_fits; tauto.
Qed.
Print Assumptions render_factors_refines_holds.
