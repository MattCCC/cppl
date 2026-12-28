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

Theorem selected_bound : forall pick ds L G N n c0 r St a e b w s refuse,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e ->
  gives N b (enc_int w (sign_number s)) -> apart c0 b -> int_ty_ok w s = true ->
  member_execution ds L G N n c0 r RUnit
    (fun v S2 => v = VUnit /\ S2 = Linear.bound St e w s)
    (helper_call bound_body pick refuse [RLoc (at_cell c0); a; b]).
Proof.
  intros pick ds L G N n c0 r St a e b w s refuse B C0 BA X Bb Abb Ok.
  pose proof X as (rows & k & A & Ap & E & R & K).
  pose proof (proj1 E) as Inc.
  pose proof (type_width w s Ok) as Fw.
  destruct (builder_at_open ds L G _ _ _ _ BA) as (g & pc & pl & lv & vars & vt & xt & dt & rt & Lk & _).
  destruct w as [|w'].
  - enter_member. unfold located. cbv beta iota.
    destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
    all: destruct b as [vb|pb|pb]; cbn [gives apart] in Bb, Abb; [subst vb | | destruct Bb].
    all: clear X.
    all: repeat selected_member_step.
    all: try unchanged.
    all: kept BA.
  - pose proof (type_machine (S w') s Ok ltac:(lia)) as W.
    pose proof (bounds_wide (S w') s W) as Bw.
    assert (Mt : machine (S w') (sign_number s) = true).
    { unfold machine_width in W. unfold machine, int_ok. apply andb_true_iff. split; [|destruct s; reflexivity].
      apply andb_true_iff. split; apply Nat.leb_le; lia. }
    enter_member. unfold located. cbv beta iota.
    destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
    all: destruct b as [vb|pb|pb]; cbn [gives apart] in Bb, Abb; [subst vb | | destruct Bb].
    all: clear X.
    all: try pose proof (fetch_root_below _ _ _ _ B A).
    all: try pose proof (fetch_root_below _ _ _ _ B Bb).
    all: repeat selected_member_step.
    all: try unchanged.
    all: rewrite Mt.
    all: repeat selected_member_step.
    all: try unchanged.
    all: destruct Y as [(d & -> & (Ed & Ek & RD & KD)) | (ee & -> & (kk & ss & Hk & ->))]; repeat selected_member_step.
    all: try unchanged.
    all: try failed.
    all: assert (En : expr_equiv (fst d) (snd d) (eneg e)) by (rewrite Ed, Ek; apply equiv_negated; exact E).
    all: eapply (wp_member ds L G); [eapply (constrain_at ds L G _ _ c0 r St _ (eneg e) _ _ (min_int (S w') s)); call_side | | |].
    all: after_call.
    all: try unchanged.
    all: opened.
    all: kept_args.
    all: assert (Tf : in_kind (KI 128) (max_int (S w') s * -1) = true) by (apply wide_in_kind; unfold fits_wide; lia).
    all: repeat (rewrite ?Tf, ?(convert_in_kind _ _ Tf); first [selected_member_step | independent_arguments]).
    all: try unchanged.
    all: try failed.
    all: try solve [split; [reflexivity | split; [cbn [next]; lia | exact Logic.I]]].
    all: replace (max_int (S w') s * -1)%Z with (- max_int (S w') s)%Z by lia.
    all: eapply (wp_member ds L G);
      [eapply (constrain_at ds L G _ _ c0 r (Linear.constrain St (eneg e) (min_int (S w') s)) _ e _ _ (- max_int (S w') s));
       call_here | | |].
    all: after_call.
    all: repeat selected_member_step.
    all: try unchanged.
    all: settled.
Qed.
