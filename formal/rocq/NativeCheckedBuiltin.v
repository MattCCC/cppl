(* Executable semantics of the checked integer helpers used by linear.cpp.
   Unlike checked_wide, the compiler builtins write a destination even on
   overflow. Model that write, and the boolean returned by the actual helper.
   The builtin contract is the GCC/Clang extension for signed __int128 on the
   admitted host; this is not a proof of the compiler implementing it. *)
From Stdlib Require Import ZArith Bool List String Lia.
From CppL Require Import NativeArithmeticCertificate NativeLinearSafety
  NativeExecution NativeBuilderSource NativeBoxSource.
From CppL Require ReplayLimits.
Import ListNotations.
Local Open Scope Z_scope.

Inductive wide_builtin := WideAdd | WideMultiply | WideSubtract.
Definition builtin_integer op a b :=
  match op with WideAdd => a+b | WideMultiply => a*b | WideSubtract => a-b end.
Definition wide_representable x := -wide_limit <= x < wide_limit.
Definition wide_residue x := (x + wide_limit) mod (2*wide_limit) - wide_limit.
Lemma wide_limit_positive : 0 < wide_limit.
Proof. unfold wide_limit. apply Z.pow_pos_nonneg; lia. Qed.
Lemma wide_residue_range : forall x, wide_representable (wide_residue x).
Proof.
  intro x. unfold wide_residue, wide_representable.
  pose proof (Z.mod_pos_bound (x+wide_limit) (2*wide_limit) ltac:(pose proof wide_limit_positive; lia)). lia.
Qed.
Lemma wide_residue_exact : forall x, wide_representable x -> wide_residue x = x.
Proof. intros x H. unfold wide_residue, wide_representable in *. rewrite Z.mod_small by lia. lia. Qed.
Lemma checked_wide_complete_builtin : forall x, wide_representable x -> checked_wide x = Some x.
Proof.
  intros x [L U]. unfold checked_wide, fits_wide, ReplayLimits.wide. fold wide_limit.
  apply Z.leb_le in L. apply Z.ltb_lt in U. now rewrite L,U.
Qed.
Lemma checked_wide_none_builtin : forall x, checked_wide x = None <-> ~ wide_representable x.
Proof.
  intro x. split.
  - intros E R. rewrite (checked_wide_complete_builtin x R) in E. discriminate.
  - intros R. destruct (checked_wide x) eqn:E; [|reflexivity].
    exfalso. apply R. apply checked_wide_exact in E as [-> B]. exact B.
Qed.

(* The wrapper returns true on success, reversing the builtin's overflow bit.
   All input reads occur before the output write, including the aliasing
   destination in add(into,value). The initial output of multiply is unused. *)
Definition builtin_store op a b : Z * bool :=
  let exact := builtin_integer op a b in
  match checked_wide exact with
  | Some x => (x,true)
  | None => (wide_residue exact,false)
  end.
Definition builtin_call op a b : computation Z bool := fun _ =>
  let '(x,ok) := builtin_store op a b in Returned x ok.
Definition builtin_inout op b : computation Z bool := fun a => builtin_call op a b a.
Definition discard_overflow (r : Z * bool) : option Z :=
  if snd r then Some (fst r) else None.
Theorem builtin_store_refines : forall op a b,
  discard_overflow (builtin_store op a b) = checked_wide (builtin_integer op a b).
Proof. intros. unfold discard_overflow,builtin_store. now destruct (checked_wide (builtin_integer op a b)). Qed.
Theorem builtin_store_range : forall op a b, wide_representable (fst (builtin_store op a b)).
Proof.
  intros. unfold builtin_store. destruct (checked_wide (builtin_integer op a b)) eqn:E; simpl.
  - apply checked_wide_exact in E as [_ B]. exact B.
  - apply wide_residue_range.
Qed.
Theorem builtin_success_exact : forall op a b x,
  builtin_store op a b = (x,true) <-> x = builtin_integer op a b /\ wide_representable x.
Proof.
  intros. unfold builtin_store. destruct (checked_wide (builtin_integer op a b)) eqn:E.
  - apply checked_wide_exact in E as [-> R]. split; intros H.
    + inversion H; subst. auto.
    + destruct H as [-> _]. reflexivity.
  - split; [discriminate|]. intros [-> R]. rewrite (checked_wide_complete_builtin _ R) in E. discriminate.
Qed.
Theorem builtin_failure_exact : forall op a b x,
  builtin_store op a b = (x,false) <->
    x = wide_residue (builtin_integer op a b) /\ ~ wide_representable (builtin_integer op a b).
Proof.
  intros. unfold builtin_store. destruct (checked_wide (builtin_integer op a b)) eqn:E.
  - split; [discriminate|]. intros [_ N]. apply checked_wide_exact in E as [-> R]. exfalso. exact (N R).
  - apply checked_wide_none_builtin in E. split; intros H.
    + inversion H; subst. auto.
    + destruct H as [-> _]. reflexivity.
Qed.
Theorem builtin_call_defined : forall op a b old,
  exists x ok, builtin_call op a b old = Returned x ok /\ wide_representable x.
Proof.
  intros. unfold builtin_call. destruct (builtin_store op a b) as [x ok] eqn:E.
  exists x,ok. split; [reflexivity|]. pose proof (builtin_store_range op a b) as R. now rewrite E in R.
Qed.
Theorem builtin_call_never_undefined : forall op a b old,
  builtin_call op a b old <> Undefined.
Proof. intros. destruct (builtin_call_defined op a b old) as [x [ok [E _]]]. rewrite E. discriminate. Qed.
Theorem builtin_inout_reads_old : forall op a b,
  builtin_inout op b a = builtin_call op a b a.
Proof. reflexivity. Qed.
Theorem builtin_multiply_does_not_read_output : forall a b x y,
  builtin_call WideMultiply a b x = builtin_call WideMultiply a b y.
Proof. reflexivity. Qed.

(* Sequential multiply and add with short-circuit failure, as used in the
   native coefficient accumulation. The output of a failed builtin is not a
   mathematical coefficient; the helper must branch before consuming it. *)
Definition builtin_madd (acc a k : Z) : option Z :=
  match discard_overflow (builtin_store WideMultiply a k) with
  | Some scaled => discard_overflow (builtin_store WideAdd acc scaled)
  | None => None end.
Theorem builtin_madd_refines : forall acc a k, builtin_madd acc a k = checked_madd acc a k.
Proof. intros. unfold builtin_madd,checked_madd. rewrite builtin_store_refines. cbn [builtin_integer].
  destruct (checked_wide (a*k)); [rewrite builtin_store_refines; reflexivity|reflexivity]. Qed.
Theorem builtin_subtract_refines : forall a b,
  discard_overflow (builtin_store WideSubtract a b) = checked_subtract a b.
Proof. intros. rewrite builtin_store_refines. reflexivity. Qed.
Theorem builtin_negation_refines : forall a,
  discard_overflow (builtin_store WideMultiply a (-1)) = checked_negation a.
Proof. intros. rewrite builtin_store_refines. reflexivity. Qed.

(* Reuse the exact source fragments already pinned in NativeBuilderSource.
   A source mutation cannot silently select a different arithmetic operator. *)
Definition builtin_source op := match op with
  | WideAdd => support_add | WideMultiply => support_multiply | WideSubtract => support_subtract end.
Definition compile_builtin src : option wide_builtin :=
  if lines_eqb src support_add then Some WideAdd else
  if lines_eqb src support_multiply then Some WideMultiply else
  if lines_eqb src support_subtract then Some WideSubtract else None.
Theorem compile_builtin_exact : forall src op,
  compile_builtin src = Some op <-> src = builtin_source op.
Proof.
  intros src op. split.
  - unfold compile_builtin. destruct (lines_eqb src support_add) eqn:A.
    + intro E. inversion E; subst. now apply lines_eqb_exact.
    + destruct (lines_eqb src support_multiply) eqn:M.
      * intro E. inversion E; subst. now apply lines_eqb_exact.
      * destruct (lines_eqb src support_subtract) eqn:S; [|discriminate].
        intro E. inversion E; subst. now apply lines_eqb_exact.
  - intros ->. destruct op; reflexivity.
Qed.
Definition execute_builtin_source src a b old : option (outcome Z bool) :=
  match compile_builtin src with Some op => Some (builtin_call op a b old) | None => None end.
Theorem builtin_source_returns : forall src op a b old,
  compile_builtin src = Some op ->
  exists x ok, execute_builtin_source src a b old = Some (Returned x ok) /\
    wide_representable x /\ discard_overflow (x,ok) = checked_wide (builtin_integer op a b).
Proof.
  intros src op a b old C. unfold execute_builtin_source. rewrite C. unfold builtin_call.
  destruct (builtin_store op a b) as [x ok] eqn:E. exists x,ok. split; [reflexivity|].
  pose proof (builtin_store_range op a b) as R. pose proof (builtin_store_refines op a b) as F.
  rewrite E in R,F. auto.
Qed.
Theorem builtin_source_never_undefined : forall src a b old,
  execute_builtin_source src a b old <> Some Undefined.
Proof.
  intros. unfold execute_builtin_source. destruct (compile_builtin src) eqn:E; [|discriminate].
  intros H. injection H as E0. eapply builtin_call_never_undefined; exact E0.
Qed.
Example builtin_add_maximum_overflows : builtin_store WideAdd (wide_limit-1) 1 = (-wide_limit,false).
Proof. vm_compute. reflexivity. Qed.
Example builtin_subtract_minimum_overflows : builtin_store WideSubtract (-wide_limit) 1 = (wide_limit-1,false).
Proof. vm_compute. reflexivity. Qed.
Example builtin_multiply_minimum_overflows : builtin_store WideMultiply (-wide_limit) (-1) = (-wide_limit,false).
Proof. vm_compute. reflexivity. Qed.
Example builtin_failed_multiply_not_consumed : builtin_madd 1 (-wide_limit) (-1) = None.
Proof. vm_compute. reflexivity. Qed.
