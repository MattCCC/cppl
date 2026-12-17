(* A polynomial computed by the native reader has distinct keys after
   rendering its factors as terms in the linear builder. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelLinear NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelFactSteps NativeKernelReader NativeKernelWork NativeKernelReading NativeKernelPolynomialFinish NativeKernelFactors.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Lemma coefficient_residue : forall w x, coefficient_range w x -> NativeKernelLinear.residue w x.
Proof. intros [|w] x H; [unfold NativeKernelLinear.residue, fits_wide; cbn [coefficient_range] in H; lia | exact H]. Qed.

Lemma distinct_keys : forall w s rows,
  ordered rows -> every (mono_fits w) rows ->
  Forall (fun x => Forall (no_product w s) (fst x)) rows ->
  NoDup (map (fun m => rfactors w s (fst m)) rows).
Proof.
  intros w s rows. induction rows as [|m rows IH]; intros O F A; [constructor|].
  destruct O as [Lt O]. destruct F as [Fm F]. inversion A as [|? ? Am Ar]; subst.
  constructor; [|exact (IH O F Ar)].
  intros H. apply in_map_iff in H. destruct H as (m' & E & In').
  apply every_forall in F. rewrite Forall_forall in F, Ar.
  pose proof (rfactors_injective w s _ _ (proj1 (F _ In')) (proj1 Fm) (Ar _ In') Am E) as Eq.
  specialize (Lt _ In'). rewrite Eq, flt_irreflexive in Lt. discriminate.
Qed.

Lemma read_polynomial_fits : forall w s t,
  poly_fits w (Normalize.read w s t) -> polynomial_fits w s (Normalize.read w s t).
Proof.
  intros w s t (O & F & L & C).
  split; [exact L | ]. split; [apply coefficient_residue, C | ].
  split; [|apply distinct_keys; [exact O | exact F | apply read_factors]].
  apply every_forall. apply every_forall in F. rewrite Forall_forall in *.
  intros m H. destruct (F _ H) as (_ & Lm & Tm & Nm & R).
  split; [exact Lm | ]. split; [exact Tm | ]. split; [apply coefficient_residue, R | exact Nm].
Qed.

#[local] Hint Resolve inlined_fail : inlined_functions.
Lemma read_from_zero : forall refuse a b, alike refuse (arithmetic_function "Reader::read" 0)
  [a; b; RVal (VInt (KI 32) 0)] [a; b; RVal (VInt (KU 32) (Z.of_nat 0))].
Proof. literal_arguments. Qed.

Theorem polynomial_refines_proof : polynomial_refines.
Proof.
  intros refuse a b c t w s L M n B A Ft Bb Ok [Lf Fc].
  assert (W : fits_width w) by (destruct (supported_cases w s Ok) as [[-> _] | H]; unfold fits_width; lia).
  numerals. enter. bind.
  unfold pure. apply wp_chain. apply wp_chain. obtain_once.
  2: { leave. assumption. }
  apply wp_initialize_same; [reflexivity|]. cbv beta iota.
  eapply pure_later; [eassumption|]. apply pure_cell; [below_tac | ].
  rename m into start. intros M1 p0 n1 B1 Lcell X0 F0. bind. shapes.
  all: repeat (first [progress (rewrite ?supported_sign, ?Ok) | own_step]).
  all: try solve [leave; assumption].
  (* Construct the reader. Its limits are borrowed and its step counter is local. *)
  1: enter. all: own_run.
  all: try solve [leave; assumption].
  1: {
    apply (wp_alike _ _ _ _ _ _ _ (read_from_zero refuse _ _)).
    pose proof (fetch_extends _ _ _ _ F X0) as FT1.
    pose proof (fetch_extends _ _ _ _ FT1 X1) as FT2.
    pose proof (fetch_root _ _ _ _ FT2 B2) as Rp.
    pose proof (fetch_root _ _ _ _ F1 B2) as Rl.
    eapply wp_mono.
    1: { eapply (read_spec refuse w s L Ok W Lf t 0 p1 n3).
      - below_tac.
      - cbn [memory]. own_fetch.
      - cbn [memory]. own_fetch.
      - cbn [memory]. own_fetch.
      - exact Ft.
      - lookup_tac.
      - unfold fits_word. lia.
      - cbn [root at_cell]. lia.
      - lia.
      - lia.
      - lia.
    }
    (* The caller keeps its heap even if reading or materializing the rows fails. *)
    2: { intros [N k] e ((z & Z & E & Dk) & Xk).
         cbn [memory next] in *. rewrite update_cons in E by lia. cbn [update] in E. rewrite Nat.eqb_refl in E. subst N.
         own_run. all: try solve [assumption | leave; assumption]. }
    intros [N k] rv0 ((z & Z & E & Dk) & [(row & -> & P & ->) | (err & -> & ke & se & Ke & ->)]).
    all: cbn [memory next] in E, Dk; rewrite update_cons in E by lia;
         cbn [update] in E; rewrite Nat.eqb_refl in E; subst N; own_run.
    2: { leave. right. eexists. split; [reflexivity|]. do 2 eexists. split; [exact Ke | reflexivity]. }
    eapply wp_mono.
    - eapply (finish_spec refuse _ w s (Normalize.read w s t)); [below_tac | cbn [memory]; own_fetch | exact P | exact Ok].
    - intros [N j] result (E & Lj & ->). cbn [memory next] in E, Lj. subst N. remember (Normalize.read w s t) as v in *. own_run. all: subst v.
      all: try solve [leave; assumption].
      leave. left. exists (Normalize.read w s t). split; [reflexivity | ].
      split; [reflexivity | exact (read_polynomial_fits _ _ _ P)].
    - intros [N j] e (E & Lj & Xk). cbn [memory next] in E, Lj. subst N. own_run.
  }
Qed.
