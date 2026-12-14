(* Primitive dispatch over represented values. The finite floating-point
   arithmetic invokes the checked cell algorithms, not nfprim; polynomial
   negation for division by -1 uses the same counted Reader as subtraction.
   Success is refinement to the reference leaf, not yet native C++ execution. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeBudget
  NativeArithmeticCertificate NativePolynomialExecution NativePolynomialReader
  NativeNormalizerExecution NativeFloatExecution.
From CppL Require FloatKernel FloatRound FloatEncode.
Import ListNotations.
Local Open Scope Z_scope.

Definition integer_return (used : Z) (t : term) : option normal_result := Some (t,used).
Definition integer_literal_return w s used z : option normal_result :=
  match w with
  | O => option_map (fun v => (Lit w s v,used)) (math_coefficient z)
  | S _ => integer_return used (Lit w s z)
  end.
Lemma integer_literal_return_exact : forall w s used z t after,
  integer_literal_return w s used z = Some (t,after) -> t = Lit w s z /\ after = used.
Proof.
  intros [|w] s used z t after E; cbn [integer_literal_return] in E.
  - destruct (math_coefficient z) as [v|] eqn:V; cbn [option_map] in E; [|discriminate].
    apply math_coefficient_exact in V. inversion E; subst. auto.
  - inversion E; auto.
Qed.

(* The same literal reading as integer_at on represented integer values. *)
Definition primitive_literal w s (t : term) : option Z :=
  match t with Lit w' s' v => if same_int w s w' s' then Some (twrap w s v) else None
  | _ => None end.
Lemma primitive_literal_exact : forall w s t, primitive_literal w s t = Normalize.lit_value w s t.
Proof. intros w s t. destruct t; reflexivity. Qed.

(* Quotient/remainder dispatch. The -1 symbolic quotient must enter the
   polynomial reader, and can fail its shared step budget. *)
Definition divide_run_at depth degree limit max_terms w s (quot : bool) used a b : option normal_result :=
  let opaque := Prim (if quot then OQuot else ORem) w s [a;b] in
  match primitive_literal w s b with
  | Some y => if y =? 0 then integer_return used (if quot then Lit w s 0 else a)
      else match primitive_literal w s a with
      | Some x => integer_literal_return w s used (if quot then twrap w s (Z.quot x y) else Z.rem x y)
      | None => if y =? 1 then integer_return used (if quot then a else Lit w s 0)
        else if y =? -1 then
          if quot then reader_render_at depth degree limit max_terms w s used (Prim SubWrap w s [Lit w s 0;a])
          else integer_return used (Lit w s 0)
        else integer_return used opaque end
  | None => match primitive_literal w s a with
    | Some x => integer_return used (if x =? 0 then Lit w s 0 else opaque)
    | None => integer_return used opaque end
  end.
Theorem divide_run_refines_at : forall depth degree limit max_terms w s quot used a b t after,
  0 <= limit <= uint64_max -> coefficient_modulus (tmod w) -> 0 <= used <= limit ->
  divide_run_at depth degree limit max_terms w s quot used a b = Some (t,after) ->
  t = Normalize.divide w s quot a b /\ used <= after <= limit.
Proof.
  intros depth degree limit max_terms w s quot used a b t after L M B E.
  unfold divide_run_at in E. rewrite (primitive_literal_exact w s a), (primitive_literal_exact w s b) in E. unfold Normalize.divide.
  destruct (Normalize.lit_value w s b) as [y|] eqn:Y.
  - destruct (y =? 0); [inversion E; subst; split; [reflexivity|lia]|].
    destruct (Normalize.lit_value w s a) as [x|] eqn:X.
    + apply integer_literal_return_exact in E as [-> ->]. split; [reflexivity|lia].
    + destruct (y =? 1); [inversion E; subst; split; [reflexivity|lia]|].
      destruct (y =? -1); [|inversion E; subst; split; [reflexivity|lia]].
      destruct quot; [eapply reader_render_refines_at; eauto|inversion E; subst; split; [reflexivity|lia]].
  - destruct (Normalize.lit_value w s a) as [x|];
      inversion E; subst; split; try reflexivity; lia.
Qed.

(* A supported machine integer fits inside signed Wide. Prove this once,
   including unsigned 64-bit, rather than treating overflow as a refusal. *)
Lemma machine_range_fits_wide : forall w s z,
  int_ok w = true -> tin_rangeb w s z = true -> fits_wide z = true.
Proof.
  intros w s z W R. unfold int_ok in W.
  apply andb_true_iff in W as [L U]. apply Nat.leb_le in L,U.
  destruct w as [|w]; [lia|].
  apply tin_rangeb_iff in R.
  change (in_range (S w) s z) in R.
  unfold in_range, min_int, max_int in R.
  assert (P : 2 ^ Z.of_nat (S w) <= 2 ^ 127)
    by (apply Z.pow_le_mono_r; lia).
  assert (Q : 2 ^ (Z.of_nat (S w) - 1) <= 2 ^ 127)
    by (apply Z.pow_le_mono_r; lia).
  unfold fits_wide, ReplayLimits.wide. apply andb_true_iff.
  destruct s; split; [apply Z.leb_le|apply Z.ltb_lt|apply Z.leb_le|apply Z.ltb_lt]; lia.
Qed.

(* C++ returns Boolean false when an exact sum/product exceeds signed Wide.
   For unsupported widths retain the previous conservative refusal. *)

Definition fits_run o w s used a b : option normal_result :=
  match primitive_literal w s a, primitive_literal w s b with
  | Some x, Some y =>
      match checked_wide (match o with AddFits => x+y | SubFits => x-y | _ => x*y end) with
      | Some z => integer_return used (Lit 1 false (b2z (tin_rangeb w s z)))
      | None => if int_ok w then integer_return used (Lit 1 false 0) else None
      end
  | _,_ => integer_return used
      (if negb (op_eqb o SubFits) && tlt b a then Prim o w s [b;a] else Prim o w s [a;b])
  end.
Lemma fits_run_refines : forall o w s used a b t after,
  fits_run o w s used a b = Some (t,after) -> t = Normalize.fits w s o a b /\ after = used.
Proof.
  intros o w s used a b t after E. unfold fits_run in E. rewrite (primitive_literal_exact w s a), (primitive_literal_exact w s b) in E.
  unfold Normalize.fits. destruct (Normalize.lit_value w s a) as [x|];
    destruct (Normalize.lit_value w s b) as [y|]; try (inversion E; auto; fail).
  set (exact_value := match o with AddFits => x+y | SubFits => x-y | _ => x*y end) in *.
  destruct (checked_wide exact_value) as [z|] eqn:C.
  - apply checked_wide_exact in C as [C _]. inversion E; subst. auto.
  - destruct (int_ok w) eqn:W; [|discriminate].
    assert (F : tin_rangeb w s exact_value = false).
    { destruct (tin_rangeb w s exact_value) eqn:R; [|reflexivity].
      pose proof (machine_range_fits_wide w s exact_value W R) as H.
      unfold checked_wide in C. rewrite H in C. discriminate. }
    rewrite F. inversion E; subst. split; reflexivity.
Qed.

Definition extended_integer_leaf_at depth degree limit max_terms : integer_normalizer :=
  fun o w s ts used =>
    if negb (int_ty_ok w s) || negb (Nat.eqb (length ts) (arity o)) then integer_return used (Prim o w s ts)
    else match o,ts with
    | ONot,[a] => integer_return used (Normalize.negate a)
    | OSelect,[c;a;b] => integer_return used (Normalize.select w s c a b)
    | OLt,[a;b] => integer_return used (Normalize.less w s a b)
    | OGt,[a;b] => integer_return used (Normalize.less w s b a)
    | OLe,[a;b] => integer_return used (Normalize.negate (Normalize.less w s b a))
    | OGe,[a;b] => integer_return used (Normalize.negate (Normalize.less w s a b))
    | AddFits,[a;b] | SubFits,[a;b] | MulFits,[a;b] =>
        if Nat.eqb w 0 then None else fits_run o w s used a b
    | OQuot,[a;b] => divide_run_at depth degree limit max_terms w s true used a b
    | ORem,[a;b] => divide_run_at depth degree limit max_terms w s false used a b
    | OConvert,[a] => integer_return used (Normalize.convert w s a)
    | _,_ => arithmetic_integer_leaf_at depth degree limit max_terms o w s ts used
    end.
Theorem extended_integer_contract_at : forall depth degree limit max_terms,
  0 <= limit <= uint64_max ->
  forall o w s ts used t after, 0 <= used <= limit ->
    extended_integer_leaf_at depth degree limit max_terms o w s ts used = Some (t,after) ->
    t = nprim o w s ts /\ used <= after <= limit.
Proof.
  intros depth degree limit max_terms L o w s ts used t after B E.
  pose proof (proj1 (arithmetic_integer_leaf_contract_at depth degree limit max_terms L)) as Base.
  unfold extended_integer_leaf_at in E. unfold nprim.
  destruct (negb (int_ty_ok w s) || negb (Nat.eqb (length ts) (arity o))) eqn:G.
  - inversion E; subst. split; [reflexivity|lia].
  - apply orb_false_iff in G as [Ty Len]. apply negb_false_iff in Ty,Len.
    pose proof (admitted_coefficient_modulus w s Ty) as M.
    assert (G' : negb (int_ty_ok w s) || negb (Nat.eqb (length ts) (arity o)) = false)
      by (rewrite Ty,Len; reflexivity).
    destruct o; destruct ts as [|a [|b [|c [|d ts]]]]; cbn [length arity Nat.eqb] in Len; try discriminate Len;
      try solve [inversion E; subst; split; [reflexivity|lia]];
      try solve [specialize (Base _ _ _ _ _ _ _ B E); unfold nprim in Base; rewrite G' in Base; exact Base];
      try solve [destruct (Nat.eqb w 0); [discriminate E|];
        apply fits_run_refines in E as [-> ->]; split; [reflexivity|lia]];
      eapply divide_run_refines_at; eauto.
Qed.

(* IEEE dispatch mirrors the special cases in FloatKernel, but the finite
   branches are the earlier bounded arithmetic executions. No finite binary
   operation calls kadd/kmul/kdiv as its evaluator. *)
Import FloatKernel FloatRound FloatEncode.
Definition float_add_run (f : format) (x y : Z) : option Z :=
  match classify f x, classify f y with
  | CNaN,_ | _,CNaN => Some (knan f)
  | CInf,CInf => Some (if Bool.eqb (fsign f x) (fsign f y) then x else knan f)
  | CInf,_ => Some x | _,CInf => Some y
  | CZero,CZero => Some (sbit f (fsign f x && fsign f y))
  | CZero,CFin => Some y | CFin,CZero => Some x
  | CFin,CFin => execute_float_add_fin f (fsign f x) (kfin_m f x) (kfin_q f x)
      (fsign f y) (kfin_m f y) (kfin_q f y)
  end.
Definition float_mul_run (f : format) (x y : Z) : option Z :=
  match classify f x, classify f y with
  | CNaN,_ | _,CNaN => Some (knan f)
  | CInf,CZero | CZero,CInf => Some (knan f)
  | CInf,_ | _,CInf => Some (kinf f (xorb (fsign f x) (fsign f y)))
  | CZero,_ | _,CZero => Some (sbit f (xorb (fsign f x) (fsign f y)))
  | CFin,CFin => execute_float_mul_fin f (fsign f x) (kfin_m f x) (kfin_q f x)
      (fsign f y) (kfin_m f y) (kfin_q f y)
  end.
Definition float_div_run (f : format) (x y : Z) : option Z :=
  match classify f x, classify f y with
  | CNaN,_ | _,CNaN => Some (knan f)
  | CInf,CInf => Some (knan f)
  | CInf,_ => Some (kinf f (xorb (fsign f x) (fsign f y)))
  | _,CInf => Some (sbit f (xorb (fsign f x) (fsign f y)))
  | CZero,CZero => Some (knan f)
  | _,CZero => Some (kinf f (xorb (fsign f x) (fsign f y)))
  | CZero,CFin => Some (sbit f (xorb (fsign f x) (fsign f y)))
  | CFin,CFin => execute_float_div_fin f (fsign f x) (kfin_m f x) (kfin_q f x)
      (fsign f y) (kfin_m f y) (kfin_q f y)
  end.
Definition float_convert_run (g f : format) (x : Z) : option Z :=
  match classify g x with
  | CNaN => Some (knan f) | CInf => Some (kinf f (fsign g x))
  | CZero => Some (sbit f (fsign g x))
  | CFin => execute_float_convert_fin g f (fsign g x) (kfin_m g x) (kfin_q g x)
  end.
Lemma float_add_run_exact : forall f x y z, float_add_run f x y = Some z -> z = kadd f x y.
Proof. intros f x y z E. unfold float_add_run in E. unfold kadd.
  destruct (classify f x), (classify f y); try solve [inversion E; reflexivity].
  eapply execute_float_add_fin_refines; exact E. Qed.
Lemma float_mul_run_exact : forall f x y z, float_mul_run f x y = Some z -> z = kmul f x y.
Proof. intros f x y z E. unfold float_mul_run in E. unfold kmul.
  destruct (classify f x), (classify f y); try solve [inversion E; reflexivity].
  eapply execute_float_mul_fin_refines; exact E. Qed.
Lemma float_div_run_exact : forall f x y z, float_div_run f x y = Some z -> z = kdiv f x y.
Proof. intros f x y z E. unfold float_div_run in E. unfold kdiv.
  destruct (classify f x), (classify f y); try solve [inversion E; reflexivity].
  eapply execute_float_div_fin_refines; exact E. Qed.
Lemma float_convert_run_exact : forall g f x z, float_convert_run g f x = Some z -> z = kconvert g f x.
Proof. intros g f x z E. unfold float_convert_run in E. unfold kconvert.
  destruct (classify g x); try solve [inversion E; reflexivity].
  eapply execute_float_convert_fin_refines; exact E. Qed.
Lemma float_sub_run_exact : forall f x y z, float_add_run f x (kneg f y) = Some z -> z = ksub f x y.
Proof. intros. unfold ksub. eapply float_add_run_exact; eauto. Qed.

Definition float_binary_run (o : fop) (F : fmt) (x y : Z) (fallback : term) : option term :=
  let f := fformat F in
  match o with
  | FAdd => option_map (FLit F) (float_add_run f x y)
  | FSub => option_map (FLit F) (float_add_run f x (kneg f y))
  | FMul => option_map (FLit F) (float_mul_run f x y)
  | FDiv => option_map (FLit F) (float_div_run f x y)
  | FEq | FLt | FLe | FUnord => Some (ubit (fcmp o (kcompare f x y)))
  | _ => Some fallback end.
Lemma option_float_exact : forall F (result : option Z) (expected : Z) t,
  (forall z, result = Some z -> z = expected) ->
  option_map (FLit F) result = Some t -> t = FLit F expected.
Proof. intros F [z|] expected t H E; cbn [option_map] in E; [|discriminate].
  inversion E; subst. rewrite (H z eq_refl). reflexivity. Qed.
Lemma float_binary_run_exact : forall o F x y fallback t,
  float_binary_run o F x y fallback = Some t -> t = fold2 o F x y fallback.
Proof.
  intros o F x y fallback t E. destruct o; cbn [float_binary_run fold2] in *;
    try solve [inversion E; reflexivity]. all: eapply option_float_exact; [|exact E].
  - apply float_add_run_exact.
  - apply float_sub_run_exact.
  - apply float_mul_run_exact.
  - apply float_div_run_exact.
Qed.
Definition float_unary_run (o : fop) (T : ty) (a fallback : term) : option term :=
  match o,T,a with
  | FNeg,TFloat F,FLit _ x => Some (FLit F (kneg (fformat F) x))
  | (IsNan | IsInf | IsFinite),TFloat F,FLit _ x => Some (ubit (fclass o (classify (fformat F) x)))
  | Signbit,TFloat F,FLit _ x => Some (ubit (ksignbit (fformat F) x))
  | FOfInt,TFloat F,Lit _ _ v => option_map (FLit F) (execute_float_of_int (fformat F) v)
  | FConvert,TFloat F,FLit G x => option_map (FLit F) (float_convert_run (fformat G) (fformat F) x)
  | FTrunc,TInt w s,FLit G x => Some (Lit w s (twrap w s (ktrunc (fformat G) x)))
  | _,_,_ => Some fallback end.
Lemma float_unary_run_exact : forall o T a fallback t,
  float_unary_run o T a fallback = Some t -> t = fold1 o T a fallback.
Proof.
  intros o T a fallback t E. destruct o, T, a; cbn [float_unary_run fold1] in *;
    try solve [inversion E; reflexivity]. all: eapply option_float_exact; [|exact E].
  - apply execute_float_of_int_refines.
  - apply float_convert_run_exact.
Qed.
Definition extended_float_leaf : float_normalizer := fun o T ts =>
  match ts with
  | [a;b] => match T,flit_bits a,flit_bits b with
      | TFloat F,Some x,Some y => float_binary_run o F x y (FPrim o T ts)
      | _,_,_ => Some (order2 o T a b) end
  | [a] => float_unary_run o T a (FPrim o T ts)
  | _ => Some (FPrim o T ts) end.
Theorem extended_float_contract : forall o T ts t,
  extended_float_leaf o T ts = Some t -> t = nfprim o T ts.
Proof.
  intros o T [|a [|b [|c ts]]] t E; cbn [extended_float_leaf nfprim] in *;
    try solve [inversion E; reflexivity].
  - eapply float_unary_run_exact; exact E.
  - destruct T; try solve [inversion E; reflexivity].
    destruct (flit_bits a), (flit_bits b); try solve [inversion E; reflexivity].
    eapply float_binary_run_exact; exact E.
Qed.
Theorem extended_primitive_contract_at : forall depth degree limit max_terms,
  0 <= limit <= uint64_max ->
  primitive_contract (extended_integer_leaf_at depth degree limit max_terms) extended_float_leaf limit.
Proof. intros. split; [now apply extended_integer_contract_at|apply extended_float_contract]. Qed.

Definition divide_run depth degree limit := divide_run_at depth degree limit native_default_polynomial_terms.
Definition divide_run_refines depth degree limit := divide_run_refines_at depth degree limit native_default_polynomial_terms.
Definition extended_integer_leaf depth degree limit := extended_integer_leaf_at depth degree limit native_default_polynomial_terms.
Definition extended_integer_contract depth degree limit := extended_integer_contract_at depth degree limit native_default_polynomial_terms.
Definition extended_primitive_contract depth degree limit := extended_primitive_contract_at depth degree limit native_default_polynomial_terms.

Example unsigned_wide_product_is_false_not_refused :
  extended_integer_leaf 4 8 10 MulFits 64%nat false
    [Lit 64 false 18446744073709551615;Lit 64 false 18446744073709551615] 0 =
    Some (Lit 1 false 0,0).
Proof. vm_compute. reflexivity. Qed.
Example unsigned_wide_boundary_fits :
  extended_integer_leaf 4 8 10 MulFits 64%nat false
    [Lit 64 false 18446744073709551615;Lit 64 false 1] 0 = Some (Lit 1 false 1,0).
Proof. vm_compute. reflexivity. Qed.

Example quotient_negative_one_charged :
  extended_integer_leaf 4 8 2 OQuot 8%nat true [Var 0;Lit 8 true (-1)] 0 = None.
Proof. vm_compute. reflexivity. Qed.
Example quotient_negative_one_exact :
  extended_integer_leaf 4 8 3 OQuot 8%nat true [Var 0;Lit 8 true (-1)] 0 =
  Some (Prim SubWrap 8 true [Lit 8 true 0;Var 0],3).
Proof. vm_compute. reflexivity. Qed.
Example integer_select_charges_no_reader :
  extended_integer_leaf 4 8 0 OSelect 8%nat true [Lit 1 false 1;Var 0;Var 1] 0 = Some (Var 0,0).
Proof. vm_compute. reflexivity. Qed.
Example finite_float_add :
  extended_float_leaf FAdd (TFloat Binary32) [FLit Binary32 1065353216;FLit Binary32 1065353216] = Some (FLit Binary32 1073741824).
Proof. vm_compute. reflexivity. Qed.
Example float_division_by_zero :
  extended_float_leaf FDiv (TFloat Binary32) [FLit Binary32 1065353216;FLit Binary32 0] = Some (FLit Binary32 2139095040).
Proof. vm_compute. reflexivity. Qed.
