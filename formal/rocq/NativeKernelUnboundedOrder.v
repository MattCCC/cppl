From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearMembers
  NativeKernelLinearStatic NativeKernelLinearWrap NativeKernelLinearSteps.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelMemberOrder NativeKernelLinearOperands.
From CppL Require Import NativeKernelBuilderTargets NativeKernelTruthTargets.
From CppL Require Import NativeKernelSubtractWords.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.

Definition unbounded_body : helper (builder_id "Builder::unbounded") 2 := ltac:(capture_helper).

Lemma captured_unbounded : forall E p b,
  grouped_body unbounded_body (@among rv) E [p; b] =
    kernel_body E (kernel E) (builder_id "Builder::unbounded") [p; b].
Proof. intros. apply as_captured. reflexivity. Qed.

(* Each of the two arguments reads the post-value state without
   allocating. Discharge its safety even when it would be evaluated
   after the other argument. The continuation consumes both results. *)
Ltac builder_arguments X :=
  lazymatch goal with
  | |- wp (selected _ _ _) _ _ _ =>
      first [apply selected_single;
               [solve [at_most_one] | cbv beta iota zeta delta [in_turn spread act]]
            | eapply (choose_arguments _ _ X);
              [repeat lazymatch goal with
               | |- Forall _ [] => apply Forall_nil
               | |- Forall _ (_ :: _) => apply Forall_cons
               end; unfold argument_contract; later_row; cbn [act]; unfold pure
              |reflexivity
              |idtac
              |intros ? ? ? ?; first [contradiction | solve [raised] | solve [leave; assumption]]]]
  | |- feed _ _ _ [] _ => later_row; cbn [spread]
  | |- feed _ _ _ (Operand _ (NativeCxxMachine.ret _) [] :: _) _ => apply feed_known
  | |- feed _ _ _ (_ :: _) _ => later_row; cbn [act]; unfold pure
  | |- returns _ _ _ _ _ => leave; cbv beta
  | |- _ <= _ /\ _ => split; [lia | cbv beta]
  | |- True => exact Logic.I
  | |- only_allocation _ => assumption
  end.

Ltac builder_feed := builder_arguments nothing.

Ltac ordered_define :=
  repeat (first [builder_feed | kind_test | row_step | element_step | builder_step | decide_test
                | split_if; try (exfalso; congruence)]).

Definition unbounded_with_values (E : platform) (pick : selection) : method -> method :=
  ltac:(let src := eval lazy beta iota zeta delta [helper_call grouped_body unbounded_body table_group]
          in (helper_call unbounded_body pick E) in route_values E src).

Lemma original_unbounded_values : forall E pick,
  unbounded_with_values E pick (kernel E (builder_id "Builder::value")) =
  helper_call unbounded_body pick E.
Proof. reflexivity. Qed.

Section OperandOrder.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : platform) (pick : selection).

Definition ordered_unbounded : Prop := forall N n c0 r St b o w s x y,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> is_fits o = true ->
  gives N b (enc_prim o w s [x; y]) -> apart c0 b -> fits_width w -> term_fits x -> term_fits y ->
  member_execution ds L G N n c0 r (ROpt (RClass C_Expression)) (fun v St' =>
    int_ty_ok w s = true /\ unbounded_result ds L G St o w s x y v St')
    (helper_call unbounded_body pick refuse [RLoc (at_cell c0); b]).

Lemma selected_operand_reads : forall values, (forall r, value_via ds L G values r) ->
  exact_via ds L G (unbounded_with_values refuse pick values).
Proof.
  intros values Vok N n c0 r St b o w s x y B C0 BA Op Bb Abb Fw Fx Fy.
  unfold unbounded_with_values. cbv beta iota.
  fold (ends_badly N n c0 r).
  fold (ends_well ds L G N n c0 r (ROpt (RClass C_Expression)) (fun v St' =>
    int_ty_ok w s = true /\ unbounded_result ds L G St o w s x y v St')).
  unfold located. cbv beta iota.
  eapply (member_reference ds L G refuse); [exact B | exact C0 | exact BA | exact Bb | exact Abb | reflexivity | reflexivity |].
  intros M m p Bm Cm Lm W BA0 Rp Fp. clear N n b B C0 BA Bb Abb W Lm.
  pose proof (moved_refl ds L G _ _ _ _ BA0) as Mv.
  unfold enc_prim in Fp.
  ordered_define. all: try solve [raised].
  read_value ds L G c0 r Vok x w s Fx Fw.
  match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (Ok & rx & kx & ex & -> & Hx & Rfx & Kfx & Vx) end.
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into Sx, H into BAx end.
  ordered_define. all: try solve [raised]. all: try solve [exfalso; cbn [List.length map] in *; lia].
  read_value ds L G c0 r Vok y w s Fy Fw.
  match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & ry & ky & ey & -> & Hy & Rfy & Kfy & Vy) end.
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into Sy, H into BAy end.
  pose proof (operands_both ds L G St Sx Sy x y w s ex ey Vx Vy) as Both.
  pose proof (same_equiv _ _ _ Hx) as Ex. pose proof (same_equiv _ _ _ Hy) as Ey.
  ordered_define. all: try solve [raised].
  1: assert (o = AddFits) by (destruct o; first [reflexivity|discriminate D]); subst o.
  2: assert (o = SubFits) by (destruct o; first [reflexivity|discriminate D0]); subst o.
  3-5: assert (o = MulFits) by (destruct o; first [reflexivity|discriminate Op|exfalso;apply D;reflexivity|exfalso;apply D0;reflexivity]); subst o.
  { (* Addition subtracts the negated second operand. *)
    eapply wp_pure; [eapply (negated_spec refuse _ ry ky);
      [below_tac | cbn [gives]; own_fetch | exact Rfy | apply Ey | exact Kfy] | | intros; ordered_define; raised].
    intros ny vy Ly [([ty zy] & -> & Ery & Eky & Rty & Kzy) | (e & -> & ke & se & Ke & ->)].
    2: solve [ordered_define; first [member_failed | raised]].
    cbn [fst snd] in *. subst ty zy.
    pose proof (equiv_negated _ _ _ Ey) as Negy.
    ordered_define. all: try raised.

    eapply wp_pure; [eapply (word_subtraction refuse _ _ rx kx _ _);
      [below_tac | cbn [gives]; own_fetch | gives_arg |
       exact Rfx | apply Ex | exact Kfx | exact Rty | apply Negy | exact Kzy] | | intros; ordered_define; raised].
    intros ns vs Ls Words.
    split_word_result Words Is Rts Kzs.
    solve [ordered_define; first [member_failed | raised]].
    cbn [fst snd] in *.
    pose proof (equiv_subtract _ _ _ _ _ _ Ex Negy) as Subs.
    ordered_define. all: try raised.
    member_good. split; [exact Ok|]. eexists ex, ey, (Some (_, _)). split; [reflexivity|]. split; [exact Both|].
    eexists; split; [reflexivity|]. split; [exact Subs|]. split; [exact Rts|exact Kzs]. }
  { (* Subtraction. *)
    eapply wp_pure; [eapply (word_subtraction refuse _ _ rx kx ry ky);
      [below_tac | cbn [gives]; own_fetch | gives_arg |
       exact Rfx | apply Ex | exact Kfx | exact Rfy | apply Ey | exact Kfy] | | intros; ordered_define; raised].
    intros ns vs Ls Words.
    split_word_result Words Is Rts Kzs.
    solve [ordered_define; first [member_failed | raised]].
    cbn [fst snd] in *.
    pose proof (equiv_subtract _ _ _ _ _ _ Ex Ey) as Subs.
    ordered_define. all: try raised.
    member_good. split; [exact Ok|]. eexists ex, ey, (Some (_, _)). split; [reflexivity|]. split; [exact Both|].
    eexists; split; [reflexivity|]. split; [exact Subs|]. split; [exact Rts|exact Kzs]. }

  all: pose proof (Permutation_length (proj1 (proj2 Hx))) as Lrx.
  all: pose proof (Permutation_length (proj1 (proj2 Hy))) as Lry.
  all: rewrite ?length_terms in *.
  { (* The first operand is constant. *)
    assert (Cx : eterms ex = []) by (apply length_zero_iff_nil; lia).
    eapply wp_pure; [eapply (scaled_spec refuse _ _ ry ky _ kx);
      [below_tac | cbn [gives]; own_fetch | cbn [gives]; rewrite (wide_wrap kx) by exact Kfx; reflexivity |
       exact Rfy | apply Ey | exact Kfy | exact Kfx] | | intros; raised].
    intros ns vs Ls [([ts zs] & -> & Ers & Eks & Rts & Kzs) | (e & -> & ke & se & Ke & ->)].
    2: solve [ordered_define; first [member_failed | raised]].
    cbn [fst snd] in *. subst ts zs.
    pose proof (equiv_scaled _ _ _ kx Ey) as Sc.
    ordered_define. all: try solve [raised].
    member_good. split; [exact Ok|]. eexists ex, ey, (Some (_, _)). split; [reflexivity|]. split; [exact Both|].
    exists (escale ey kx); split; [unfold Linear.exact; rewrite Cx, (proj2 (proj2 Hx)); reflexivity|].
    split; [exact Sc|]. split; [exact Rts|exact Kzs]. }
  { (* Only the second operand is constant. *)
    assert (Nx : eterms ex <> []) by (intros E; rewrite E in Lrx; cbn in Lrx; lia).
    assert (Cy : eterms ey = []) by (apply length_zero_iff_nil; lia).
    eapply wp_pure; [eapply (scaled_spec refuse _ _ rx kx _ ky);
      [below_tac | cbn [gives]; own_fetch | cbn [gives]; rewrite (wide_wrap ky) by exact Kfy; reflexivity |
       exact Rfx | apply Ex | exact Kfx | exact Kfy] | | intros; raised].
    intros ns vs Ls [([ts zs] & -> & Ers & Eks & Rts & Kzs) | (e & -> & ke & se & Ke & ->)].
    2: solve [ordered_define; first [member_failed | raised]].
    cbn [fst snd] in *. subst ts zs.
    pose proof (equiv_scaled _ _ _ ky Ex) as Sc.
    ordered_define. all: try solve [raised].
    member_good. split; [exact Ok|]. eexists ex, ey, (Some (_, _)). split; [reflexivity|]. split; [exact Both|].
    exists (escale ex ky); split; [unfold Linear.exact; rewrite Cy, (proj2 (proj2 Hy)); destruct (eterms ex); [contradiction|reflexivity]|].
    split; [exact Sc|]. split; [exact Rts|exact Kzs]. }
  member_good. split; [exact Ok|]. exists ex, ey, None. split; [reflexivity|]. split; [exact Both|].
  change (Linear.exact MulFits ex ey = None).
  unfold Linear.exact. destruct (eterms ex), (eterms ey); cbn [List.length] in Lrx, Lry; first [reflexivity|lia].
Qed.

Lemma unbounded_order_from_values : (forall r, value_at_level ds L G refuse r) -> ordered_unbounded.
Proof. intros Vok. exact (selected_operand_reads _ Vok). Qed.

End OperandOrder.
