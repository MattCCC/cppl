(* One mutually recursive dispatch for value, variable, conversion and
   division. Every edge goes through the captured BuilderFuel::Scope.
   Height zero has no outcome, including no successful result. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxPlatform NativeCxxMachine
  NativeCxxOperandSelection NativeKernelProgram NativeKernelInterface
  NativeKernelObjects NativeKernelLinearState NativeKernelLinear NativeKernelLinearMembers
  NativeKernelLinearVariable NativeKernelLinearValue NativeKernelLinearDivision
  NativeKernelLinearLevels NativeKernelLinearFactors NativeKernelComparison NativeKernelDescriptions
  NativeKernelCheckRefinement NativeKernelHelperSelection NativeKernelMemberOrder
  NativeKernelBoundOrder NativeKernelBuilderTargets NativeKernelConversionQueries.
Local Open Scope nat_scope.

Record builder_methods := Methods {
  evaluate_term : method;
  register_variable : method;
  define_cast : method;
  define_quotient : method
}.

Definition no_method : method := fun _ => diverge.

Fixpoint builder_methods_at E bounds conversions types height :=
  match height with
  | 0 => Methods no_method no_method no_method no_method
  | S remaining =>
      let child := builder_methods_at E bounds conversions types remaining in
      let constrain := helper_call bound_body bounds E in
      Methods
        (value_dispatch E (register_variable child) constrain)
        (variable_dispatch E (define_cast child) (define_quotient child) constrain)
        (conversion_with_values E conversions types (evaluate_term child))
        (division_dispatch E (register_variable child) (evaluate_term child))
  end.

Definition methods_at_level ds L G calls r :=
  value_via ds L G (evaluate_term calls) r /\
  variable_via ds L G (register_variable calls) r /\
  conversion_via ds L G (define_cast calls) r /\
  division_via ds L G (define_quotient calls) r.

Lemma bound_from_order : forall ds L G E pick, bound_via ds L G (helper_call bound_body pick E).
Proof.
  intros ds L G E pick N n c0 r St a e b w s.
  exact (selected_bound pick ds L G N n c0 r St a e b w s E).
Qed.

Theorem recursive_builder : forall ds L G E bounds conversions types height r,
  r < height -> methods_at_level ds L G (builder_methods_at E bounds conversions types height) r.
Proof.
  intros ds L G E bounds conversions types height. induction height as [|h IH]; intros r H; [lia|].
  pose proof (compare_refines_proof describe_type_spec) as Compare.
  pose proof (bound_from_order ds L G E bounds) as Bounds.
  cbn [methods_at_level builder_methods_at evaluate_term register_variable define_cast define_quotient].
  split.
  - apply (value_from_calls ds L G E normalizer Compare value_of_refines_holds); [|exact Bounds].
    intros j Step. apply (IH j ltac:(lia)).
  - split.
    + apply (variable_from_calls ds L G E Compare render_factors_refines_holds);
        [intros j Step; apply (IH j ltac:(lia)) | intros j Step; apply (IH j ltac:(lia)) | exact Bounds].
    + split.
      * apply conversion_from_calls. intros j Step. apply (IH j ltac:(lia)).
      * apply (division_from_calls ds L G E Compare literal_integer_refines_holds);
          intros j Step; apply (IH j ltac:(lia)).
Qed.

(* This bound is a field invariant of the represented receiver, independent
   of both the configurable term depth and mathematical translation fuel. *)
Lemma receiver_budget : forall N c ds L G r St,
  builder_at N c ds L G r St -> r <= fuel_bound.
Proof.
  intros N c ds L G r St (_ & b & pc & pl & lv & _ & _ & _ & _ & _ & _ & _ & Object & _).
  destruct Object as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit).
  exact Limit.
Qed.

Definition builder_for E bounds conversions types :=
  builder_methods_at E bounds conversions types (S fuel_bound).

Theorem recursive_values : forall ds L G E bounds conversions types r,
  value_via ds L G (evaluate_term (builder_for E bounds conversions types)) r.
Proof.
  intros ds L G E bounds conversions types r N n c0 St a t b w s B C0 BA.
  pose proof (receiver_budget _ _ _ _ _ _ _ BA) as Budget.
  destruct (recursive_builder ds L G E bounds conversions types (S fuel_bound) r
    (proj2 (Nat.lt_succ_r _ _) Budget)) as [Values _].
  exact (Values N n c0 St a t b w s B C0 BA).
Qed.

Example exhausted_dispatch : forall E bounds conversions types args depth s,
  evaluate_term (builder_methods_at E bounds conversions types 0) args depth s = None.
Proof. reflexivity. Qed.

Example short_conversion : forall E bounds conversions types height p a,
  define_cast (builder_methods_at E bounds conversions types (S height)) (p :: a :: nil) = undefined.
Proof. reflexivity. Qed.
