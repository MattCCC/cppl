(* Boolean truth paths for the represented Builder, including native-order
   comparison rows, literal contradictions and nested Not. Configurable
   execution shares the caller's normalization depth with Linear. This is
   still a refinement of represented values, not actual C++ execution. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Semantics Normalize Linear Certificate
  NativeBuilderArithmetic NativeBuilderMachine NativeBuilderRows NativeAtomicBuilder
  NativeSystemTransport NativeArithmeticCertificate NativeNormalizerExecution
  NativePrimitiveExecution NativePolynomialExecution NativePolynomialBuilder NativeRecursiveBuilder NativeFitsBuilder NativeBudget NativeControlExecution KernelFuel.
Import ListNotations.
Local Open Scope Z_scope.

Definition comparison_rows (a : state) (o : op) (holds : bool) (l r : expr) : option state :=
  match o with
  | OLt => if holds then native_before_row a l r 1 else native_before_row a r l 0
  | OLe => if holds then native_before_row a l r 0 else native_before_row a r l 1
  | OGt => if holds then native_before_row a r l 1 else native_before_row a l r 0
  | OGe => if holds then native_before_row a r l 0 else native_before_row a l r 1
  | OEq => if holds then native_equal_rows a l r else native_differ_rows a l r
  | ONe => if holds then native_differ_rows a l r else native_equal_rows a l r
  | _ => None end.
Lemma comparison_rows_refines : forall a b o holds l r out,
  builder_state_equiv a b -> comparison_rows a o holds l r = Some out ->
  builder_state_equiv out (match o with
    | OLt => if holds then before b l r 1 else before b r l 0
    | OLe => if holds then before b l r 0 else before b r l 1
    | OGt => if holds then before b r l 1 else before b l r 0
    | OGe => if holds then before b r l 0 else before b l r 1
    | OEq => if holds then Linear.equal b l r else differ b l r
    | _ => if holds then differ b l r else Linear.equal b l r end).
Proof.
  intros a b o holds l r out R E. destruct o, holds; cbn [comparison_rows] in E; try discriminate E;
    eauto using native_before_row_refines, native_equal_rows_refines, native_differ_rows_refines.
Qed.
Definition boolean_fallback (run : value_procedure) fuel a cond holds : option state :=
  match run fuel a cond 1%nat false with
  | Some (next,e) => native_equal_rows next e (enone (if holds then 1 else 0))
  | None => None end.
Lemma boolean_fallback_refines : forall sig body G normal_fuel run,
  value_corresponds sig body G normal_fuel run -> forall fuel a b cond holds out,
  builder_state_equiv a b -> boolean_fallback run fuel a cond holds = Some out ->
  exists next, (match Linear.value sig body G normal_fuel fuel b cond 1%nat false with
    | Some (s,e) => Some (Linear.equal s e (enone (if holds then 1 else 0)))
    | None => None end) = Some next /\ builder_state_equiv out next.
Proof.
  intros sig body G normal_fuel run V fuel a b cond holds out R E. unfold boolean_fallback in E.
  destruct (run fuel a cond 1%nat false) as [[s e]|] eqn:C; [|discriminate].
  destruct (V _ _ _ _ _ _ _ _ R C) as [s' [C' R']]. rewrite C'.
  exists (Linear.equal s' e (enone (if holds then 1 else 0))).
  split; [reflexivity|eapply native_equal_rows_refines; eauto].
Qed.
Definition fits_truth_run (run : value_procedure) fuel a cond o w s l r holds : option state :=
  match run fuel a l w s with
  | Some (a1,le) => match run fuel a1 r w s with
    | Some (a2,re) => match exact_expression_run o le re with
      | Some (Some e) => if holds then native_bound_rows a2 e w s else native_outside_rows a2 e w s
      | Some None => match product_fits_run a2 le re w s with
        | Some true => if holds then Some a2 else native_constrain_row a2 (enone 0) 1
        | Some false => boolean_fallback run fuel a2 cond holds
        | None => None end
      | None => None end
    | None => None end
  | None => None end.
Lemma fits_truth_run_refines : forall sig body G normal_fuel run,
  value_corresponds sig body G normal_fuel run -> forall fuel a b cond o w s l r holds out,
  builder_state_equiv a b -> fits_truth_run run fuel a cond o w s l r holds = Some out ->
  exists next, (match Linear.value sig body G normal_fuel fuel b l w s with
    | None => None
    | Some (b1,le) => match Linear.value sig body G normal_fuel fuel b1 r w s with
      | None => None
      | Some (b2,re) => match Linear.exact o le re with
        | Some e => Some (if holds then bound b2 e w s else outside b2 e w s)
        | None => if product_fits b2 le re w s then Some (if holds then b2 else constrain b2 (enone 0) 1)
          else match Linear.value sig body G normal_fuel fuel b2 cond 1%nat false with
            | Some (b3,e) => Some (Linear.equal b3 e (enone (if holds then 1 else 0)))
            | None => None end end end end) = Some next /\ builder_state_equiv out next.
Proof.
  intros sig body G normal_fuel run V fuel a b cond o w s l r holds out R E. unfold fits_truth_run in E.
  destruct (run fuel a l w s) as [[a1 le]|] eqn:A; [|discriminate].
  destruct (run fuel a1 r w s) as [[a2 re]|] eqn:B; [|discriminate].
  destruct (V _ _ _ _ _ _ _ _ R A) as [b1 [A' R1]].
  destruct (V _ _ _ _ _ _ _ _ R1 B) as [b2 [B' R2]]. rewrite A',B'.
  destruct (exact_expression_run o le re) as [[ex|]|] eqn:X; [| |discriminate].
  - pose proof (exact_expression_refines _ _ _ _ X) as X'.
    destruct (Linear.exact o le re) as [ey|] eqn:Y; [|contradiction].
    cbn [optional_expr_equiv] in X'. destruct holds.
    + exists (bound b2 ey w s). split; [reflexivity|eapply native_bound_equiv; eauto].
    + exists (outside b2 ey w s). split; [reflexivity|eapply native_outside_equiv; eauto].
  - pose proof (exact_expression_refines _ _ _ _ X) as X'.
    destruct (Linear.exact o le re) as [ey|] eqn:Y; [contradiction|].
    destruct (product_fits_run a2 le re w s) as [fits|] eqn:F; [|discriminate].
    pose proof (product_fits_run_refines _ _ _ _ _ _ _ R2 F) as F'. rewrite <- F'.
    destruct fits.
    + destruct holds.
      * inversion E; subst. exists b2. auto.
      * exists (constrain b2 (enone 0) 1). split; [reflexivity|].
        eapply native_constrain_row_refines; [exact R2|intros sg; reflexivity|exact E].
    + eapply boolean_fallback_refines; eauto.
Qed.
Fixpoint truth_run (run : value_procedure) (fuel : nat) (a : state) (cond : term) (holds : bool) : option state :=
  match fuel with
  | O => None
  | S k => match cond with
    | Lit _ _ v => if Bool.eqb (negb (v =? 0)) holds then Some a else native_constrain_row a (enone 0) 1
    | Prim ONot _ _ [t] => truth_run run k a t (negb holds)
    | Prim o w s [l;r] => if is_comparison o then
        match run k a l w s with
        | Some (a1,le) => match run k a1 r w s with
          | Some (a2,re) => comparison_rows a2 o holds le re
          | None => None end
        | None => None end
      else if is_fits o then fits_truth_run run k a cond o w s l r holds else boolean_fallback run k a cond holds
    | _ => boolean_fallback run k a cond holds end
  end.
Theorem truth_run_refines : forall sig body G normal_fuel run,
  value_corresponds sig body G normal_fuel run -> forall fuel a b cond holds out,
  builder_state_equiv a b -> truth_run run fuel a cond holds = Some out ->
  exists next, Linear.truth sig body G normal_fuel fuel b cond holds = Some next /\ builder_state_equiv out next.
Proof.
  intros sig body G normal_fuel run V fuel. induction fuel as [|k IH]; intros a b cond holds out R E; [discriminate|].
  destruct cond as [i|w s v|d ts|o w s ts|D i t|D t x|F bits|o T ts];
    cbn [truth_run Linear.truth] in *;
    try solve [eapply boolean_fallback_refines; [exact V|exact R|exact E]].
  - destruct (Bool.eqb (negb (v =? 0)) holds).
    + inversion E; subst. exists b. auto.
    + exists (constrain b (enone 0) 1). split; [reflexivity|].
      eapply native_constrain_row_refines; [exact R|intros sg; reflexivity|exact E].
  - destruct ts as [|l [|r [|x ts]]];
      try solve [destruct o; cbn [truth_run Linear.truth] in *;
        eapply boolean_fallback_refines; [exact V|exact R|exact E]].
    + destruct o; cbn [truth_run Linear.truth] in *;
        try solve [eapply boolean_fallback_refines; [exact V|exact R|exact E]].
      eapply IH; eauto.
    + destruct o; cbn [truth_run Linear.truth is_comparison is_fits] in *;
        try solve [eapply boolean_fallback_refines; [exact V|exact R|exact E]];
        try solve [eapply fits_truth_run_refines; [exact V|exact R|exact E]];
        match type of E with
        | context [run k a l w s] =>
          destruct (run k a l w s) as [[a1 le]|] eqn:L; [|discriminate E];
          destruct (run k a1 r w s) as [[a2 re]|] eqn:RR; [|discriminate E];
          destruct (V _ _ _ _ _ _ _ _ R L) as [b1 [L' R1]];
          destruct (V _ _ _ _ _ _ _ _ R1 RR) as [b2 [R' R2]];
          rewrite L',R'; eexists; split; [reflexivity|eapply comparison_rows_refines; [exact R2|exact E]]
        end.
Qed.

(* Both Boolean sides are evaluated before deciding which literal branch to
   take. A refusal of either normalizer is not a Boolean value. *)
Definition boolean_eq_run_with_terms (C : context) depth degree limit max_terms (run : value_procedure) (goal : bool) fuel a l r : option state :=
  match builder_normal_configured C depth degree limit max_terms l with
  | Some ln => match builder_normal_configured C depth degree limit max_terms r with
    | Some rn => match rn with
      | Lit _ _ v => truth_run run fuel a ln (if goal then v =? 0 else negb (v =? 0))
      | _ => match ln with
        | Lit _ _ v => truth_run run fuel a rn (if goal then v =? 0 else negb (v =? 0))
        | _ => match run fuel a l 1%nat false with
          | Some (a1,le) => match run fuel a1 r 1%nat false with
            | Some (a2,re) => if goal then native_differ_rows a2 le re else native_equal_rows a2 le re
            | None => None end
          | None => None end end end
    | None => None end
  | None => None end.
Definition extended_eq_run_with_terms C depth degree limit max_terms (run : value_procedure) goal fuel a (P : prop) : option state :=
  match P with
  | PEq (TInt w s) l r => if Nat.eqb w 1 && negb s then boolean_eq_run_with_terms C depth degree limit max_terms run goal fuel a l r
      else execute_eq run goal fuel a P
  | _ => execute_eq run goal fuel a P end.

(* General value/equality continuation; case analysis of the normalized
   literal on the right precedes that of the left, as in Linear.fact. *)
Lemma boolean_eq_run_with_terms_refines : forall C depth degree limit max_terms G run goal fuel a b l r out,
  0 <= limit <= uint64_max -> value_corresponds (c_sig C) (c_body C) G (S depth) run -> builder_state_equiv a b ->
  boolean_eq_run_with_terms C depth degree limit max_terms run goal fuel a l r = Some out ->
  exists next, (if goal then Linear.refuted (c_sig C) (c_body C) G (S depth) fuel b (PEq (TInt 1 false) l r)
    else Linear.fact (c_sig C) (c_body C) G (S depth) fuel b (PEq (TInt 1 false) l r)) = Some next /\ builder_state_equiv out next.
Proof.
  intros C depth degree limit max_terms G run goal fuel a b l r out L V R E.
  unfold boolean_eq_run_with_terms in E.
  destruct (builder_normal_configured C depth degree limit max_terms l) as [ln|] eqn:NL; [|discriminate].
  destruct (builder_normal_configured C depth degree limit max_terms r) as [rn|] eqn:NR; [|discriminate].
  apply builder_normal_configured_exact in NL,NR; try exact L.
  destruct goal; cbn [Linear.refuted Linear.fact Nat.eqb negb andb]; rewrite <- NL, <- NR;
    destruct rn; try (eapply truth_run_refines; [exact V|exact R|exact E]);
    destruct ln; try (eapply truth_run_refines; [exact V|exact R|exact E]);
    match type of E with
    | context [run fuel a l 1%nat false] =>
        destruct (run fuel a l 1%nat false) as [[a1 le]|] eqn:A; [|discriminate E];
        destruct (run fuel a1 r 1%nat false) as [[a2 re]|] eqn:B; [|discriminate E];
        destruct (V _ _ _ _ _ _ _ _ R A) as [b1 [A' R1]];
        destruct (V _ _ _ _ _ _ _ _ R1 B) as [b2 [B' R2]];
        rewrite A',B'; eexists; split; [reflexivity|eauto using native_equal_rows_refines,native_differ_rows_refines]
    end.
Qed.
Theorem extended_eq_with_terms_refines : forall C depth degree limit max_terms G run goal fuel a b P out,
  0 <= limit <= uint64_max -> value_corresponds (c_sig C) (c_body C) G (S depth) run -> builder_state_equiv a b -> extended_eq_run_with_terms C depth degree limit max_terms run goal fuel a P = Some out ->
  exists next, (if goal then Linear.refuted (c_sig C) (c_body C) G (S depth) fuel b P
    else Linear.fact (c_sig C) (c_body C) G (S depth) fuel b P) = Some next /\ builder_state_equiv out next.
Proof.
  intros C depth degree limit max_terms G run goal fuel a b P out L V R E.
  destruct P as [T l r|T Q|T Q|Q S|Q S|Q S|];
    try solve [eapply execute_eq_refines; [exact V|exact R|exact E]].
  destruct T as [w s|id obs|U k|F];
    try solve [eapply execute_eq_refines; [exact V|exact R|exact E]].
  cbn [extended_eq_run_with_terms] in E. destruct (Nat.eqb w 1 && negb s) eqn:B.
  - apply andb_true_iff in B as [W Sg]. apply Nat.eqb_eq in W. apply negb_true_iff in Sg. subst w s.
    eapply boolean_eq_run_with_terms_refines; eauto.
  - eapply execute_eq_refines; [exact V|exact R|exact E].
Qed.
Fixpoint extended_facts_run_with_terms C depth degree limit max_terms (run : value_procedure) fuel a Fs : option state :=
  match Fs with
  | [] => Some a
  | F::rest => match extended_eq_run_with_terms C depth degree limit max_terms run false fuel a F with
    | Some a1 => extended_facts_run_with_terms C depth degree limit max_terms run fuel a1 rest | None => None end
  end.
Lemma extended_facts_with_terms_refines : forall C depth degree limit max_terms G run fuel Fs a b out,
  0 <= limit <= uint64_max -> value_corresponds (c_sig C) (c_body C) G (S depth) run -> builder_state_equiv a b -> extended_facts_run_with_terms C depth degree limit max_terms run fuel a Fs = Some out ->
  exists next, Linear.facts (c_sig C) (c_body C) G (S depth) fuel b Fs = Some next /\ builder_state_equiv out next.
Proof.
  intros C depth degree limit max_terms G run fuel Fs. induction Fs as [|F Fs IH]; intros a b out L V R E; cbn [extended_facts_run_with_terms] in E.
  - inversion E; subst. exists b. auto.
  - destruct (extended_eq_run_with_terms C depth degree limit max_terms run false fuel a F) as [a1|] eqn:A; [|discriminate].
    destruct (extended_eq_with_terms_refines C depth degree limit max_terms G run false fuel a b F a1 L V R A) as [b1 [B R1]].
    change (Linear.fact (c_sig C) (c_body C) G (S depth) fuel b F = Some b1) in B.
    destruct (IH a1 b1 out L V R1 E) as [next [N RN]].
    exists next. split; [cbn [Linear.facts]; now rewrite B|exact RN].
Qed.
Definition boolean_builder_with_terms C depth degree limit max_terms fuel : builder_procedure := fun G Fs P =>
  let run := recursive_value_run_with_terms C depth degree limit max_terms G in
  match extended_facts_run_with_terms C depth degree limit max_terms run fuel Linear.empty Fs with
  | Some a => option_map builder_system (extended_eq_run_with_terms C depth degree limit max_terms run true fuel a P)
  | None => None end.
Theorem boolean_builder_with_terms_correspondence : forall C depth degree limit max_terms fuel,
  0 <= limit <= uint64_max -> builder_correspondence_at C (S depth) fuel (boolean_builder_with_terms C depth degree limit max_terms fuel).
Proof.
  intros C depth degree limit max_terms fuel L G Fs P sys E. unfold boolean_builder_with_terms in E. cbn beta zeta in E.
  set (run := recursive_value_run_with_terms C depth degree limit max_terms G) in *.
  pose proof (recursive_value_with_terms_corresponds C depth degree limit max_terms G L) as V.
  change (value_corresponds (c_sig C) (c_body C) G (S depth) run) in V.
  destruct (extended_facts_run_with_terms C depth degree limit max_terms run fuel Linear.empty Fs) as [a|] eqn:A; [|discriminate].
  destruct (extended_eq_run_with_terms C depth degree limit max_terms run true fuel a P) as [out|] eqn:O; cbn [option_map] in E; [|discriminate].
  inversion E; subst sys.
  destruct (extended_facts_with_terms_refines C depth degree limit max_terms G run fuel Fs Linear.empty Linear.empty a L V (builder_state_refl _) A) as [b [B R]].
  destruct (extended_eq_with_terms_refines C depth degree limit max_terms G run true fuel a b P out L V R O) as [next [N RN]].
  change (Linear.refuted (c_sig C) (c_body C) G (S depth) fuel b P = Some next) in N.
  exists (builder_system next). split; [unfold arithmetic_system_at; rewrite B,N; reflexivity|now apply builder_system_refines].
Qed.

Definition boolean_eq_run C degree limit :=
  boolean_eq_run_with_terms C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition boolean_eq_run_refines C degree limit :=
  boolean_eq_run_with_terms_refines C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition extended_eq_run C degree limit :=
  extended_eq_run_with_terms C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition extended_eq_refines C degree limit :=
  extended_eq_with_terms_refines C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition extended_facts_run C degree limit :=
  extended_facts_run_with_terms C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition extended_facts_refines C degree limit :=
  extended_facts_with_terms_refines C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition boolean_builder C degree limit :=
  boolean_builder_with_terms C (Nat.pred max_depth) degree limit native_default_polynomial_terms.
Definition boolean_builder_correspondence C degree limit :=
  boolean_builder_with_terms_correspondence C (Nat.pred max_depth) degree limit native_default_polynomial_terms.

Definition boolean_builder_at_depth C depth degree limit :=
  boolean_builder_with_terms C depth degree limit native_default_polynomial_terms.
Theorem boolean_builder_at_depth_correspondence : forall C depth degree limit fuel,
  0 <= limit <= uint64_max -> builder_correspondence_at C (S depth) fuel
    (boolean_builder_at_depth C depth degree limit fuel).
Proof.
  intros C depth degree limit fuel L. unfold boolean_builder_at_depth.
  exact (@boolean_builder_with_terms_correspondence C depth degree limit native_default_polynomial_terms fuel L).
Qed.

Definition boolean_kernel (C : context) depth degree limit l m facts fuel P e : bool :=
  execute_public (c_sig C)
    (normalize_public (c_sig C) (c_body C) (extended_integer_leaf depth degree limit) extended_float_leaf limit depth)
    (transported_arithmetic (boolean_builder_at_depth C depth degree limit l)) m facts fuel P e.
Theorem boolean_kernel_refines : forall C depth degree limit l m facts fuel P e,
  0 <= limit <= uint64_max -> boolean_kernel C depth degree limit l m facts fuel P e = true ->
  kernel_check_at_normal C (S depth) l check_certificate P e = true.
Proof.
  intros C depth degree limit l m facts fuel P e L E. unfold boolean_kernel in E.
  unfold kernel_check_at_normal.
  eapply normalized_control_refines_at; [exact L|now apply extended_primitive_contract|now apply boolean_builder_at_depth_correspondence|exact E].
Qed.
Theorem boolean_kernel_sound : forall (C : context) (M : model C) depth degree limit l m facts fuel P e,
  0 <= limit <= uint64_max -> boolean_kernel C depth degree limit l m facts fuel P e = true ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M depth degree limit l m facts fuel P e L E.
  eapply kernel_check_at_normal_sound; [exact check_certificate_sound|]. eapply boolean_kernel_refines; eauto.
Qed.

Definition bool_fact (t : term) := PEq (TInt 1 false) t (Lit 1 false 1).
Example comparison_contradiction :
  transported_arithmetic (boolean_builder chain_context 8 100 8) [TInt 8 true]
    [bool_fact (Prim OLt 8 true [Var 0;Lit 8 true 1]);
     bool_fact (Prim OGe 8 true [Var 0;Lit 8 true 1])] PFalse
    (FarkasSum [(2%nat,1);(3%nat,1)]) = true.
Proof. vm_compute. reflexivity. Qed.
Example boolean_literal_contradiction :
  transported_arithmetic (boolean_builder chain_context 8 100 8) []
    [bool_fact (Lit 1 false 0)] PFalse (FarkasSum [(0%nat,1)]) = true.
Proof. vm_compute. reflexivity. Qed.
Example representability_rows :
  match boolean_builder chain_context 8 100 8 [TInt 8 true]
    [bool_fact (Prim AddFits 8 true [Var 0;Lit 8 true 1])] PFalse with
  | Some sys => constraints sys =
      [{| terms := [(0%nat,-1)]; constant := -128 |};
       {| terms := [(0%nat,1)]; constant := -127 |};
       {| terms := [(0%nat,-1)]; constant := -129 |};
       {| terms := [(0%nat,1)]; constant := -126 |}]
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

(* Native-order regression certificates shared with native_budget.cpp. These
   examples exercise recursive registration rather than merely the isolated
   row helpers. The two contradictions use positional native row numbers. *)
Definition conversion_fact := PEq z_ty (Prim OConvert 0 true [Var 0]) (Lit 0 true (-129)).
Example recursive_conversion_contradiction :
  transported_arithmetic (boolean_builder chain_context 8 100 16) [TInt 8 true]
    [conversion_fact] PFalse (FarkasSum [(0%nat,1);(3%nat,1);(4%nat,1)]) = true.
Proof. vm_compute. reflexivity. Qed.
Example recursive_narrow_conversion_wrap :
  match boolean_builder chain_context 8 100 16 [TInt 16 true]
    [PEq (TInt 8 true) (Prim OConvert 8 true [Var 0]) (Lit 8 true 0)] PFalse with
  | Some sys => nvars sys = 3%nat /\ length (constraints sys) = 8%nat
  | None => False end.
Proof. vm_compute. split; reflexivity. Qed.
Definition division_facts :=
  [PEq (TInt 8 true) (Prim OQuot 8 true [Var 0;Lit 8 true 3]) (Lit 8 true 0);
   PEq (TInt 8 true) (Var 0) (Lit 8 true 4)].
Example recursive_division_contradiction :
  transported_arithmetic (boolean_builder chain_context 8 100 16) [TInt 8 true]
    division_facts PFalse (FarkasSum [(6%nat,1);(8%nat,1);(10%nat,3);(13%nat,1)]) = true.
Proof. vm_compute. reflexivity. Qed.
Example remainder_first_registers_pair :
  match boolean_builder chain_context 8 100 16 [TInt 8 true]
    [PEq (TInt 8 true) (Prim ORem 8 true [Var 0;Lit 8 true 3]) (Lit 8 true 1)] PFalse with
  | Some sys => nvars sys = 3%nat /\ length (constraints sys) = 12%nat /\ length (disjunctions sys) = 2%nat
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example unknown_signed_divisor_registers_pair :
  match boolean_builder chain_context 8 100 16 [TInt 8 true;TInt 8 true]
    [PEq (TInt 8 true) (Prim ORem 8 true [Var 0;Var 1]) (Lit 8 true 1)] PFalse with
  | Some sys => nvars sys = 4%nat /\ length (constraints sys) = 10%nat /\ length (disjunctions sys) = 4%nat
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition reversed_registration_facts :=
  [PEq z_ty (Var 1) (Lit 0 true 0);
   PEq z_ty (Prim AddWrap 0 true [Var 0;Var 1]) (Lit 0 true 1);
   PEq z_ty (Var 0) (Lit 0 true 0)].
Example reused_variable_native_rows :
  match boolean_builder chain_context 8 100 16 [z_ty;z_ty] reversed_registration_facts PFalse with
  | Some sys => nvars sys = 2%nat /\ length (constraints sys) = 6%nat /\
      nth_error (constraints sys) 2 = Some {| terms := [(0%nat,1);(1%nat,1)]; constant := -1 |}
  | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example reused_variable_certificate :
  transported_arithmetic (boolean_builder chain_context 8 100 16) [z_ty;z_ty]
    reversed_registration_facts PFalse (FarkasSum [(0%nat,1);(3%nat,1);(4%nat,1)]) = true.
Proof. vm_compute. reflexivity. Qed.
