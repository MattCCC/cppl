(* product_always_fits, judged from the ranges the operands' variables are
   always in: the kernel's 128-bit arithmetic and the model's integers agree. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearStatic NativeKernelLinearWrap
  NativeKernelLinearValueModel.
Import ListNotations.
Local Open Scope nat_scope.

(* No wider than a machine value, or a step next to one. *)
Lemma twrap_narrow : forall w s z, int_ty_ok w s = true -> w <> 0 -> narrow (twrap w s z).
Proof.
  intros w s z Ok N. destruct (admitted_cases _ _ Ok) as [[E _]|W]; [contradiction|].
  pose proof (machine_value_bounds w s W) as (B1 & B2). pose proof (twrap_in_range w s z) as T.
  destruct w as [|w]; [contradiction N; reflexivity|]. cbn [tin_range] in T. unfold Semantics.in_range in T. unfold narrow. lia.
Qed.
Lemma var_range_narrow : forall St i x r, state_fits St -> nth_error (svars St) i = Some x -> var_range St i x = Some r -> narrow (fst r) /\ narrow (snd r).
Proof.
  intros St i x r SF E V. destruct SF as (_ & _ & _ & _ & _ & _ & Ty & _ & Su). unfold var_range in V.
  destruct (find_range (sranges St) i) as [r'|] eqn:F; [injection V as <-; exact (proj2 Su _ _ F)|].
  pose proof (every_nth _ _ _ _ _ Ty E) as Ok. cbv beta in Ok. destruct (admitted_cases _ _ Ok) as [[Ew _]|W]; [rewrite Ew in V; discriminate V|].
  pose proof (machine_value_bounds _ (asg x) W) as (B1 & B2). destruct (aw x) as [|w] eqn:Aw; [discriminate V|]. injection V as <-. cbn [fst snd]. unfold narrow. lia.
Qed.

(* An operand at a machine type is small enough for 128-bit sums, or it has no range at all. *)
Lemma operand_agrees : forall St w s u rows k e, state_fits St -> described St w s u e -> int_ty_ok w s = true -> w <> 0 ->
  expr_same rows k e -> (Z.abs k + magnitude St rows < 2 ^ 127)%Z \/ static_range St e = None.
Proof.
  intros St w s u rows k e SF (_ & D) Ok N X. pose proof X as (_ & P & Ek).
  destruct (fst (Normalize.read w s u)) as [|m ms] eqn:R.
  - subst e. cbn [eterms enone econst] in *. apply Permutation_sym, Permutation_nil in P. subst rows k. left. cbn [magnitude fold_right].
    pose proof (twrap_narrow w s (snd (Normalize.read w s u)) Ok N) as H. unfold narrow in H. change (2 ^ 127)%Z with 170141183460469231731687303715884105728%Z. lia.
  - destruct (single (m :: ms) _) as [fs|].
    + destruct D as (i & _ & ->). cbn [eterms evar econst] in *. apply Permutation_sym, Permutation_length_1_inv in P. subst rows k. left.
      cbn [magnitude fold_right]. unfold term_size. cbn [fst snd].
      assert (H : forall z, (z <= 18446744073709551616)%Z -> (Z.abs 0 + (Z.abs 1 * z + 0) < 2 ^ 127)%Z)
        by (intros z Hz; change (2 ^ 127)%Z with 170141183460469231731687303715884105728%Z; lia).
      destruct (nth_error (svars St) i) as [x|] eqn:E; [|vm_compute; reflexivity]. destruct (arole x); [|vm_compute; reflexivity].
      destruct (var_range St i x) as [r|] eqn:V; [|vm_compute; reflexivity]. apply H.
      destruct (var_range_narrow _ _ _ _ SF E V) as (N1 & N2). unfold narrow in *. lia.
    + destruct D as [D | (i & c & v & Hi & E & Ro)]; [contradiction|]. right.
      apply (Permutation_in _ (Permutation_sym P)) in Hi. apply In_nth_error in Hi as (j & Hj).
      eapply (static_range_missing _ _ _ _ j (i, c)); [exact X | exact Hj|]. unfold term_range. cbn [fst]. rewrite E, Ro. reflexivity.
Qed.

(* The four products, as the kernel tests them one after the other. *)
Definition product_within (w : nat) (s : bool) (a b : Z) : bool := ((min_int w s <=? a * b) && (a * b <=? max_int w s))%Z.
Definition products_within (w : nat) (s : bool) (l r : Z * Z) : bool :=
  product_within w s (fst l) (fst r) && product_within w s (fst l) (snd r) && product_within w s (snd l) (fst r) && product_within w s (snd l) (snd r).
Lemma product_fits_some : forall St l r w s p q, static_range St l = Some p -> static_range St r = Some q ->
  product_fits St l r w s = products_within w s p q.
Proof.
  intros St l r w s [l0 l1] [r0 r1] El Er. unfold product_fits. rewrite El, Er. unfold products_within, product_within. cbn [forallb fst snd].
  rewrite andb_true_r, !andb_assoc. reflexivity.
Qed.
Lemma product_fits_left : forall St l r w s, static_range St l = None -> product_fits St l r w s = false.
Proof. intros St l r w s E. unfold product_fits. rewrite E. reflexivity. Qed.
Lemma product_fits_right : forall St l r w s, static_range St r = None -> product_fits St l r w s = false.
Proof. intros St l r w s E. unfold product_fits. rewrite E. destruct (static_range St l) as [[a b]|]; reflexivity. Qed.
(* At z the range of the type is empty, so nothing lies within it. *)
Lemma product_fits_unbounded : forall St l r s, int_ty_ok 0 s = true -> product_fits St l r 0 s = false.
Proof.
  intros St l r s Ok. destruct s; [|discriminate Ok]. unfold product_fits. destruct (static_range St l) as [[a b]|]; [|reflexivity].
  destruct (static_range St r) as [[c d]|]; [|reflexivity]. cbn [forallb]. change (min_int 0 true) with 0%Z. change (max_int 0 true) with (-1)%Z.
  destruct (Z.leb_spec 0 (a * c)), (Z.leb_spec (a * c) (-1)); cbn [andb]; try reflexivity. lia.
Qed.
Lemma product_unfit : forall w s a b, int_ty_ok w s = true -> ~ fits_wide (a * b) -> product_within w s a b = false.
Proof.
  intros w s a b Ok N. pose proof (admitted_bounds _ _ Ok) as (B1 & B2). unfold product_within.
  destruct (Z.leb_spec (min_int w s) (a * b)), (Z.leb_spec (a * b) (max_int w s)); try reflexivity. exfalso. apply N. unfold fits_wide. lia.
Qed.
