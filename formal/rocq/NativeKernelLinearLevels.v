(* value(), variable() and the definitions call each other, each call one level
   of BuilderFuel further down: what each promises holds at every level. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearMembers
  NativeKernelLinearVariable NativeKernelLinearValue NativeKernelLinearConversion NativeKernelLinearFactors NativeKernelLinearValues
  NativeKernelLinearDivision NativeKernelLinearSteps NativeKernelRing NativeKernelComparison NativeKernelDescriptions.
Import ListNotations.
Local Open Scope nat_scope.

Lemma literal_integer_refines_holds : literal_integer_refines.
Proof.
  intros refuse a w s v N n B A Ok Fv. eapply literal_integer_spec; try assumption.
  exact (int_ty_ok_width w s Ok).
Qed.

Lemma value_of_refines_holds : value_of_refines.
Proof.
  intros refuse a b w s z N n B A Bb Ok R. eapply value_of_spec; try assumption.
  - exact (int_ty_ok_width w s Ok).
  - exact (residue_wide w s z Ok R).
Qed.

Section Every_level.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : NativeCxxPlatform.platform).
Hypothesis type_ok : type_of_refines.
Hypothesis normal_ok : normalize_refines.

Theorem every_level : forall r, value_at_level ds L G refuse r /\ variable_at_level ds L G refuse r /\
  conversion_at_level ds L G refuse r /\ division_at_level ds L G refuse r.
Proof.
  assert (Step : forall r, (forall r', r = S r' -> value_at_level ds L G refuse r' /\ variable_at_level ds L G refuse r' /\
      conversion_at_level ds L G refuse r' /\ division_at_level ds L G refuse r') ->
    value_at_level ds L G refuse r /\ variable_at_level ds L G refuse r /\ conversion_at_level ds L G refuse r /\ division_at_level ds L G refuse r).
  { intros r H. pose proof (compare_refines_proof describe_type_spec) as compare_ok. pose proof value_of_refines_holds as value_ok.
    split; [apply value_level; try assumption; intros r' E; apply (H r' E) |].
    split; [apply variable_level; try assumption; try apply render_factors_refines_holds; intros r' E; apply (H r' E) |].
    split; [apply conversion_level; try assumption; intros r' E; apply (H r' E) |].
    apply division_level; try assumption; try apply literal_integer_refines_holds; intros r' E; apply (H r' E). }
  induction r as [|r IH]; apply Step; intros r' E; [discriminate E | injection E as <-; exact IH].
Qed.

Theorem value_at : forall r, value_at_level ds L G refuse r. Proof. intros r. apply every_level. Qed.
Theorem variable_at : forall r, variable_at_level ds L G refuse r. Proof. intros r. apply every_level. Qed.
Theorem conversion_at : forall r, conversion_at_level ds L G refuse r. Proof. intros r. apply every_level. Qed.
Theorem division_at : forall r, division_at_level ds L G refuse r. Proof. intros r. apply every_level. Qed.

Corollary value_refines_at_every : value_refines_at ds L G refuse.
Proof.
  intros N n c0 r St a t b w s B C0 BA A Ap Ft Bb Abb Ok.
  eapply wp_mono; [exact (value_at r N n c0 St a t b w s B C0 BA A Ap Ft Bb Abb (int_ty_ok_width _ _ Ok)) | | intros u e H; exact H].
  intros u v (cell & Mu & Nu & [(x & St' & -> & BB & (_ & H)) | H]); exists cell; (split; [exact Mu | split; [exact Nu |]]); [left | right; exact H].
  exists x, St'. split; [reflexivity | split; [exact BB | exact H]].
Qed.
Corollary variable_refines_at_every : variable_refines_at ds L G refuse.
Proof.
  intros N n c0 r St a b w s fs B C0 BA A Ap Ok Bb Abb Ne Lf Tf.
  exact (variable_at r N n c0 St a b w s fs B C0 BA A Ap Ok (or_introl Bb) Abb Ne Lf Tf).
Qed.
Corollary define_conversion_refines_at_every : define_conversion_refines_at ds L G refuse.
Proof. intros N n c0 r St a i b w s x. exact (conversion_at r N n c0 St a i b w s x). Qed.
Corollary define_division_refines_at_every : define_division_refines_at ds L G refuse.
Proof. intros N n c0 r St b o w s x y. exact (division_at r N n c0 St b o w s x y). Qed.
End Every_level.
Print Assumptions every_level.
