(* Shared fuel recursion for Builder::value, variable, define_conversion and
   define_division. Registration occurs before recursive definition, and the
   quotient/remainder pair is marked before either member is requested. The
   mathematical reference consumes the same structural fuel on each call.
   Success of this represented evaluator is not actual native execution. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Semantics Typing Normalize Linear Certificate
  NativeBuilderRows NativeBuilderMachine NativeBuilderArithmetic NativeAtomicBuilder
  NativePolynomialExecution NativePolynomialBuilder NativeDivisionRows NativeBuilderRegistration NativeBudget NativeTypingExecution NativeBuilderTableLookup.
Import ListNotations.
Local Open Scope Z_scope.

Definition value_step := state -> term -> nat -> bool -> option (state*expr).
Definition value_step_refines sig body G normal_fuel k (run : value_step) : Prop :=
  forall a b t w s out e, builder_state_equiv a b -> run a t w s = Some (out,e) ->
  exists next, Linear.value sig body G normal_fuel k b t w s = Some (next,e) /\ builder_state_equiv out next.
Definition recursive_conversion_step (sig : nat -> option (list ty*ty)) (G : list ty) (depth : nat)
    (run : value_step) : conversion_step :=
  fun a i w s t => match infer_native_public sig (rev G) depth t with
    | Some (TInt fw fs) => match run a t fw fs with
      | Some (a1,e) => conversion_rows_run a1 i w s fw fs t e
      | None => None end
    | _ => None end.
Theorem recursive_conversion_step_refines : forall sig body G normal_fuel depth k run,
  value_step_refines sig body G normal_fuel k run ->
  conversion_step_refines sig body G normal_fuel (S k) (recursive_conversion_step sig G depth run).
Proof.
  intros sig body G normal_fuel depth k run V a b i w s t out R E. unfold recursive_conversion_step in E.
  cbn [Linear.define_conversion]. fold (Linear.value sig body G normal_fuel).
  destruct (infer_native_public sig (rev G) depth t) as [T|] eqn:Typed; [|discriminate].
  apply infer_native_public_refines in Typed as [_ Typed].
  rewrite rev_involutive in Typed. rewrite Typed.
  destruct T as [fw fs|id obs|U n|F]; try discriminate.
  destruct (run a t fw fs) as [[a1 e]|] eqn:A; [|discriminate].
  destruct (V a b t fw fs a1 e R A) as [b1 [B R1]]. rewrite B.
  pose proof (conversion_rows_refines a1 b1 i w s fw fs t e out R1 E) as R2.
  exists (conversion_rows_reference b1 i w s fw fs t e). split; [|exact R2].
  unfold conversion_rows_reference. destruct fw,w; try reflexivity.
  destruct ((min_int (S w) s <=? min_int (S fw) fs) && (max_int (S fw) fs <=? max_int (S w) s)); reflexivity.
Qed.

Definition divisor_rows_step (run : value_step) a w s t q r dividend : option state :=
  let unknown := fun _ : unit => match run a t w s with
    | Some (a1,d) => native_unknown_divisor a1 s dividend (evar r) d
    | None => None end in
  match t with
  | Lit w' s' v => if Nat.eqb w' w && Bool.eqb s' s then
      native_known_divisor a s (twrap w s v) q r dividend else unknown tt
  | _ => unknown tt end.
Definition divisor_rows_reference sig body G normal_fuel k b w s t q r dividend : option state :=
  match t with
  | Lit w' s' v => if Nat.eqb w' w && Bool.eqb s' s then known_divisor b s (twrap w s v) q r dividend
                  else unknown_divisor (Linear.value sig body G normal_fuel k b t w s) s dividend (evar r)
  | _ => unknown_divisor (Linear.value sig body G normal_fuel k b t w s) s dividend (evar r) end.
Lemma divisor_rows_step_refines : forall sig body G normal_fuel k run,
  value_step_refines sig body G normal_fuel k run -> forall a b w s t q r dividend out,
  builder_state_equiv a b -> divisor_rows_step run a w s t q r dividend = Some out ->
  exists next, divisor_rows_reference sig body G normal_fuel k b w s t q r dividend = Some next /\ builder_state_equiv out next.
Proof.
  intros sig body G normal_fuel k run V a b w s t q r dividend out R E.
  destruct t; cbn [divisor_rows_step divisor_rows_reference] in *;
    try (match type of E with context [if ?c then _ else _] => destruct c eqn:C end);
    try solve [eapply native_known_divisor_refines; eauto];
    match type of E with context [run a ?arg w s] =>
      destruct (run a arg w s) as [[a1 d]|] eqn:A; [|discriminate];
      destruct (V a b arg w s a1 d R A) as [b1 [B R1]]; rewrite B;
      eapply native_unknown_divisor_refines; [exact R1|exact E]
    end.
Qed.
Definition recursive_division_step (run : value_step) (var : variable_step) : division_step :=
  fun a w s t u => let qt := Prim OQuot w s [t;u] in
    if tree_mem_division (sdivs a) w s qt then Some a else
    match var (with_div a w s qt) w s [qt] with
    | Some (a1,q) => match var a1 w s [Prim ORem w s [t;u]] with
      | Some (a2,r) => match run a2 t w s with
        | Some (a3,dividend) => divisor_rows_step run a3 w s u q r dividend
        | None => None end
      | None => None end
    | None => None end.
Theorem recursive_division_step_refines : forall sig body G normal_fuel k run var,
  value_step_refines sig body G normal_fuel k run -> variable_step_refines sig body G normal_fuel k var ->
  division_step_refines sig body G normal_fuel (S k) (recursive_division_step run var).
Proof.
  intros sig body G normal_fuel k run var V W a b w s t u out R E.
  unfold recursive_division_step in E. rewrite tree_mem_division_exact in E. cbn [Linear.define_division].
  fold (Linear.value sig body G normal_fuel) (Linear.variable sig body G normal_fuel).
  set (qt := Prim OQuot w s [t;u]) in *. rewrite <- (bs_divs a b R).
  destruct (mem_div (sdivs a) w s qt) eqn:D.
  - inversion E; subst. exists b. auto.
  - destruct (var (with_div a w s qt) w s [qt]) as [[a1 q]|] eqn:A; [|discriminate].
    destruct (var a1 w s [Prim ORem w s [t;u]]) as [[a2 r]|] eqn:B; [|discriminate].
    destruct (run a2 t w s) as [[a3 dividend]|] eqn:C; [|discriminate].
    destruct (W _ _ _ _ _ _ _ (builder_state_division a b w s qt R) A) as [b1 [A' R1]].
    destruct (W _ _ _ _ _ _ _ R1 B) as [b2 [B' R2]].
    destruct (V _ _ _ _ _ _ _ R2 C) as [b3 [C' R3]]. rewrite A',B',C'.
    change (exists next, divisor_rows_reference sig body G normal_fuel k b3 w s u q r dividend = Some next /\ builder_state_equiv out next).
    eapply divisor_rows_step_refines; eauto.
Qed.

Record builder_operations := {
  bo_value : value_step;
  bo_variable : variable_step;
  bo_conversion : conversion_step;
  bo_division : division_step
}.
Definition refused_operations : builder_operations :=
  {| bo_value := fun _ _ _ _ => None; bo_variable := fun _ _ _ _ => None;
     bo_conversion := fun _ _ _ _ _ => None; bo_division := fun _ _ _ _ _ => None |}.
Fixpoint recursive_operations_with_terms (C : context) depth degree limit max_terms G (fuel : nat) : builder_operations :=
  match fuel with
  | O => refused_operations
  | S k => let prior := recursive_operations_with_terms C depth degree limit max_terms G k in
      {| bo_value := polynomial_value_step_with_terms C depth degree limit max_terms (bo_variable prior);
         bo_variable := recursive_variable_step (bo_conversion prior) (bo_division prior);
         bo_conversion := recursive_conversion_step (c_sig C) G depth (bo_value prior);
         bo_division := recursive_division_step (bo_value prior) (bo_variable prior) |}
  end.
Record operations_refine (C : context) G normal_fuel k (ops : builder_operations) : Prop := {
  bo_value_refines : value_step_refines (c_sig C) (c_body C) G normal_fuel k (bo_value ops);
  bo_variable_refines : variable_step_refines (c_sig C) (c_body C) G normal_fuel k (bo_variable ops);
  bo_conversion_refines : conversion_step_refines (c_sig C) (c_body C) G normal_fuel k (bo_conversion ops);
  bo_division_refines : division_step_refines (c_sig C) (c_body C) G normal_fuel k (bo_division ops)
}.
Theorem recursive_operations_with_terms_refine : forall C depth degree limit max_terms G k,
  0 <= limit <= uint64_max -> operations_refine C G (S depth) k (recursive_operations_with_terms C depth degree limit max_terms G k).
Proof.
  intros C depth degree limit max_terms G k L. induction k as [|k IH].
  - constructor; cbn [recursive_operations_with_terms refused_operations bo_value bo_variable bo_conversion bo_division];
      first [unfold value_step_refines | unfold variable_step_refines | unfold conversion_step_refines | unfold division_step_refines];
      intros; discriminate.
  - destruct IH as [V W Cn D]. constructor; cbn [recursive_operations_with_terms bo_value bo_variable bo_conversion bo_division].
    + unfold value_step_refines. eapply polynomial_value_step_with_terms_refines; eauto.
    + eapply recursive_variable_step_refines; eauto.
    + eapply recursive_conversion_step_refines; eauto.
    + eapply recursive_division_step_refines; eauto.
Qed.
Definition recursive_value_run_with_terms C depth degree limit max_terms G : value_procedure :=
  fun fuel => bo_value (recursive_operations_with_terms C depth degree limit max_terms G fuel).
Theorem recursive_value_with_terms_corresponds : forall C depth degree limit max_terms G,
  0 <= limit <= uint64_max -> value_corresponds (c_sig C) (c_body C) G (S depth) (recursive_value_run_with_terms C depth degree limit max_terms G).
Proof.
  intros C depth degree limit max_terms G L fuel.
  exact (bo_value_refines C G (S depth) fuel _ (recursive_operations_with_terms_refine C depth degree limit max_terms G fuel L)).
Qed.

Definition recursive_operations C degree limit :=
  recursive_operations_with_terms C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition recursive_operations_refine C degree limit :=
  recursive_operations_with_terms_refine C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition recursive_value_run C degree limit :=
  recursive_value_run_with_terms C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition recursive_value_corresponds C degree limit :=
  recursive_value_with_terms_corresponds C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
