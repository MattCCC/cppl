From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelLinearConstraints.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
From CppL Require Import NativeKernelMemberOrder.

Ltac outside_step :=
  first [lazymatch goal with |- context [spent (Operand _ _ _)] => cbn [spent] end | selected_member_step].

Theorem selected_outside : forall pick ds L G N n c0 r St a e b w s refuse,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e ->
  gives N b (enc_int w (sign_number s)) -> apart c0 b -> int_ty_ok w s = true ->
  member_execution ds L G N n c0 r RUnit
    (fun v S2 => v = VUnit /\ S2 = Linear.outside St e w s)
    (helper_call outside_body pick refuse [RLoc (at_cell c0); a; b]).
Proof.
  intros pick ds L G N n c0 r St a e b w s refuse B C0 BA X Bb Abb Ok.
  pose proof X as (rows & k & A & Ap & E & R & K).
  pose proof (proj1 E) as Inc.
  pose proof (type_width w s Ok) as Fw.
  pose proof (builder_state_fits ds L G _ _ _ _ BA) as SF.
  destruct (builder_at_open ds L G _ _ _ _ BA) as (g & pc & pl & lv & vars & vt & xt & dt & rt & Lk & Kb).
  destruct w as [|w'].
  - destruct s; [|discriminate Ok].
    pose proof equiv_none as En.
    enter_member. unfold located. cbv beta iota.
    destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
    all: destruct b as [vb|pb|pb]; cbn [gives apart] in Bb, Abb; [subst vb | | destruct Bb].
    all: clear X.
    all: try pose proof (fetch_root_below _ _ _ _ B A).
    all: try pose proof (fetch_root_below _ _ _ _ B Bb).
    all: repeat outside_step.
    all: try unchanged.
    all: eapply (wp_member ds L G); [eapply (constrain_at ds L G _ _ c0 r St _ (enone 0) _ _ 1%Z) | | |].
    all: try (exists [], 0%Z; split; [reflexivity | split; [exact Logic.I | split; [exact En | split;
           [first [exact Logic.I | constructor | cbn; tauto] | unfold fits_wide; lia]]]]).
    all: try call_here.
    all: after_call.
    all: repeat outside_step.
    all: try unchanged.
    all: settled.
  - pose proof (type_machine (S w') s Ok ltac:(lia)) as W.
    pose proof (bounds_wide (S w') s W) as Bw.
    assert (T1 : in_kind (KI 128) (1 - min_int (S w') s) = true) by (apply wide_in_kind; unfold fits_wide; lia).
    assert (T2 : in_kind (KI 128) (max_int (S w') s + 1) = true) by (apply wide_in_kind; unfold fits_wide; lia).
    assert (F1 : fits_wide (1 - min_int (S w') s)) by (unfold fits_wide; lia).
    assert (F2 : fits_wide (max_int (S w') s + 1)) by (unfold fits_wide; lia).
    enter_member. unfold located. cbv beta iota.
    destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
    all: destruct b as [vb|pb|pb]; cbn [gives apart] in Bb, Abb; [subst vb | | destruct Bb].
    all: clear X.
    all: try pose proof (fetch_root_below _ _ _ _ B A).
    all: try pose proof (fetch_root_below _ _ _ _ B Bb).
    all: repeat (rewrite ?T1, ?T2, ?(convert_in_kind _ _ T1), ?(convert_in_kind _ _ T2); flat_places; outside_step).
    all: try unchanged.
    all: destruct Y as [(c1 & -> & (Ec1 & Fc1)) | (ee & -> & (kk & ss & Hk & ->))].
    all: repeat (rewrite ?T1, ?T2, ?(convert_in_kind _ _ T1), ?(convert_in_kind _ _ T2); flat_places; outside_step).
    all: try unchanged.
    all: try failed.
    all: destruct Y as [(d & -> & (Ed & Ek & RD & KD)) | (ee & -> & (kk & ss & Hk & ->))].
    all: repeat (rewrite ?T1, ?T2, ?(convert_in_kind _ _ T1), ?(convert_in_kind _ _ T2); flat_places; outside_step).
    all: try unchanged.
    all: try failed.
    all: destruct Y as [(c2 & -> & (Ec2 & Fc2)) | (ee & -> & (kk & ss & Hk & ->))].
    all: repeat (rewrite ?T1, ?T2, ?(convert_in_kind _ _ T1), ?(convert_in_kind _ _ T2); flat_places; outside_step).
    all: try unchanged.
    all: try failed.
    all: repeat first [outside_step | part_below].
    all: try unchanged.
    all: rewrite (equiv_finish rows k e _ E) in Ec1; subst c1.
    all: assert (En : expr_equiv (fst d) (snd d) (eneg e)) by (rewrite Ed, Ek; apply equiv_negated; exact E).
    all: rewrite (equiv_finish (fst d) (snd d) (eneg e) _ En) in Ec2; subst c2.
    all: assert (Cf1 : constraint_fits (canonical (Linear.finish e (1 - min_int (S w') s))))
           by (rewrite <- (equiv_finish rows k e _ E); apply canonical_fits; [exact Inc | exact R | exact Fc1]).
    all: assert (Cf2 : constraint_fits (canonical (Linear.finish (eneg e) (max_int (S w') s + 1))))
           by (rewrite <- (equiv_finish (fst d) (snd d) (eneg e) _ En); apply canonical_fits; [apply En | exact RD | exact Fc2]).
    all: pose proof (Kb (with_disj St (Linear.finish e (1 - min_int (S w') s), Linear.finish (eneg e) (max_int (S w') s + 1)))
           (S g) eq_refl eq_refl eq_refl eq_refl eq_refl
           (state_fits_disj St (Linear.finish e (1 - min_int (S w') s), Linear.finish (eneg e) (max_int (S w') s + 1))
              SF Cf1 Cf2 ltac:(assumption))) as Kc.
    all: rewrite enc_builder_disj in Kc.
    all: cbn [memory next] in *; rewrite ?update_update in *.
    all: eexists; split; [reflexivity | split; [lia | left; exists VUnit, (Linear.outside St e (S w') s)]].
    all: split; [reflexivity | split; [exact Kc | split; reflexivity]].
Qed.
