(* Resolve both operand type checks in admit_arithmetic_equality
   through the indexed recursive typing frames, retaining the early
   rejection of an ill-typed left side. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearConstraints
  NativeKernelLinearTranslation NativeKernelLinearMembers NativeKernelLiteral.
From CppL Require Import NativeCxxOperandSelection NativeKernelBranchOrder NativeKernelLinearSystem NativeKernelLinearSystemMain NativeKernelCheckRefinement.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation admission_id := (linear_function "admit_arithmetic_equality" 0) (only parsing).

Definition admission_program (E : platform) :
  (list rv -> exec rv) -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c d => kernel_body E (kernel E) admission_id [a;b;c;d]) in
        let body := eval residual in src in
        let typing := constr:(kernel E (context_function "type_of" 0)) in
        let lifted := eval pattern typing in body in
        lazymatch lifted with ?f _ => exact f end).

Definition admission_call E order args :=
  match args with
  | [a;b;c;d] => admission_program E (type_target E order) a b c d
  | _ => undefined
  end.

Lemma original_admission : forall E a b c d,
  admission_call E None [a;b;c;d] = kernel_body E (kernel E) admission_id [a;b;c;d].
Proof.
  intros. let source := constr:(fun w x y z => kernel_body E (kernel E) admission_id [w;x;y;z]) in
  let body := eval residual in source in
  let run := eval cbv beta in (body a b c d) in exact (@eq_refl _ run).
Qed.

#[local] Opaque type_target.
Ltac admission_query order ds G L := lazymatch goal with |- wp (type_target _ _ (_ :: RVal (VSpan _ _ _) :: _ :: _ :: nil)) _ _ ?s =>
  eapply wp_pure; [eapply (target_type _ order _ _ _ _ ds G _ L);
      [ cbn [memory next]; below_tac
      | split; [assumption | eexists; cbn [gives memory]; repeat rewrite fetch_there by (cbn [root]; lia); eassumption]
      | eapply locals_span_value; [eassumption | cbn [memory]; repeat rewrite fetch_there by (cbn [root]; lia); eassumption | assumption | assumption]
      | cbn [gives memory]; unfold enc_of_term; fetch_tac
      | apply (proj2 (term_fits_iff _)); assumption
      | split; [assumption | cbn [gives memory]; repeat rewrite fetch_there by (cbn [root]; lia); eassumption] ]
    | let n := fresh "n" in let u := fresh "u" in let L := fresh "L" in let Y := fresh "Y" in intros n u L Y; cbv beta in Y
    | cbv beta; intros ] end.

Theorem ordered_admission_given : forall refuse order pa pb pc pd ds G P L M n,
  below n M -> context_at M (RLoc pa) ds -> span_argument M pb G -> fetch M pc = Some (enc_of_prop P) -> prop_fits P ->
  limits_at M (RLoc pd) L ->
  pure (admission_call refuse order [RLoc pa; pb; RLoc pc; RLoc pd]) M n
    (fun res => (res = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\ admitted P) \/
                (exists v, res = RVal (VExp RUnit (RClass C_CoreError) false v) /\ core_error v)) only_allocation.
Proof.
  intros refuse order pa pb pc pd ds G P L M n B Ca Lb Pc PF Ld.
  pose proof (fetch_root_below _ _ _ _ B Pc).
  destruct Ca as (Cf & rv & Fa); cbn [gives] in Fa. destruct Ld as (Lf & Fd); cbn [gives] in Fd.
  pose proof (fetch_root_below _ _ _ _ B Fa). pose proof (fetch_root_below _ _ _ _ B Fd).
  destruct Lb as (q & first & t & before & after & Fb & Lq & Fq & Gs & Gf).
  pose proof (fetch_root_below _ _ _ _ B Fq).
  unfold admission_call, admission_program. cbv beta iota.
  lazymatch goal with |- context [type_target refuse order _] => idtac end.
  destruct pb as [v|p0|p0]; cbn [gives] in Fb; [subst v| |contradiction].
  all: destruct P as [T x y|T Q|T Q|Q R|Q R|Q R|]; [destruct PF as (FT & Fx & Fy); destruct T as [w s| | |] | ..].
  all: go.
  all: rewrite ?supported_int_sign.
  all: try (destruct (int_ty_ok w s) eqn:Hw; cbn [negb]).
  all: go.
  all: try (leave; cbv beta; right; eexists; split; [reflexivity | unfold core_error; do 2 eexists; refine (conj _ eq_refl); lia]).
  all: try admission_query order ds G L.
  all: try match goal with Y : expects _ _ _ _ |- _ => destruct Y as [(T0 & -> & (FT0 & u0 & Eu0 & HT0)) | (e0 & -> & (k0 & s0 & Hk0 & ->))] end.
  all: go.
  all: try match goal with D : ?b = true <-> _ |- _ => let Dt := fresh "Dt" in let Df := fresh "Df" in destruct b; [pose proof (proj1 D eq_refl) as Dt | assert (Df : ~ _) by (let Dq := fresh in intro Dq; discriminate (proj2 D Dq))]; clear D end.
  all: go.
  all: try admission_query order ds G L.
  all: try match goal with Y : expects _ _ _ _ |- _ => destruct Y as [(T1 & -> & (FT1 & u1 & Eu1 & HT1)) | (e1 & -> & (k1 & s1 & Hk1 & ->))] end.
  all: go.
  all: try match goal with D : ?b = true <-> _ |- _ => let Dt := fresh "Dt" in let Df := fresh "Df" in destruct b; [pose proof (proj1 D eq_refl) as Dt | assert (Df : ~ _) by (let Dq := fresh in intro Dq; discriminate (proj2 D Dq))]; clear D end.
  all: go.
  all: try (leave; cbv beta; right; eexists; split; [reflexivity | unfold core_error; do 2 eexists; refine (conj _ eq_refl); lia]).
  all: try (leave; cbv beta; right; eexists; split; [reflexivity | unfold core_error; do 2 eexists; refine (conj _ eq_refl); eassumption]).
  all: try (leave; cbv beta; left; split; [reflexivity | exact Hw]).
Qed.

Theorem ordered_admission : forall refuse order pa pb pc pd ds G P L M n,
  below n M -> context_at M (RLoc pa) ds -> locals_span M pb G -> fetch M pc = Some (enc_of_prop P) -> prop_fits P ->
  limits_at M (RLoc pd) L ->
  pure (admission_call refuse order [RLoc pa; RLoc pb; RLoc pc; RLoc pd]) M n
    (fun res => (res = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\ admitted P) \/
                (exists v, res = RVal (VExp RUnit (RClass C_CoreError) false v) /\ core_error v)) only_allocation.
Proof.
  intros refuse order pa pb. exact (ordered_admission_given refuse order pa (RLoc pb)).
Qed.

Theorem selected_admission : forall order,
  admission_contract (fun E => admission_call E order).
Proof. intros order E. exact (ordered_admission_given E order). Qed.

Theorem queried_system : forall order,
  system_with (fun E => admission_call E order).
Proof.
  intros order. apply (arithmetic_system_dispatch normalizer values_at_all_levels truth_holds).
  exact (selected_admission order).
Qed.
