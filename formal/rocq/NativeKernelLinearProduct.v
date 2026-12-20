(* Builder::product_always_fits tests the four products of the range endpoints. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearMembers
  NativeKernelLinearStatic NativeKernelLinearWrap NativeKernelLinearSteps NativeKernelLinearProductModel NativeKernelLinearOperands.
From CppL Require Import NativeKernelBuilderTargets NativeKernelTruthTargets.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

(* Each of the two loops visits exactly the two endpoints, even for
   singleton ranges. Keep the checked multiplication as a separate step. *)
Local Ltac corners X0 X1 Y0 Y1 :=
  repeat first [
    lazymatch goal with
    | |- wp (chain (elements _) _) _ _ _ => apply wp_chain; unfold elements
    | |- wp (for_each ?ps ?f) ?Q ?E ?s =>
      let l := eval cbn [map seq List.length] in ps in
      let l' := eval cbv beta iota delta [extend is_dynamic at_cell root version path List.app] in l in
      change (wp (for_each l' f) Q E s); cbn [for_each]
    | |- wp (overflowing _ _ _ _) _ _ _ => fail
    | _ => first [builder_step | part_below] end
  | progress rewrite ?(wide_wrap _ X0), ?(wide_wrap _ X1), ?(wide_wrap _ Y0), ?(wide_wrap _ Y1) ].

Local Ltac corner_done Both Corners :=
  member_good; do 2 eexists; split; [exact Both|]; rewrite Corners; reflexivity.

Local Ltac check_corner a b w s Ok X0 X1 Y0 Y1 Both Corners :=
  let Small := fresh "Small" in let P := fresh "P" in
  overflow_split;
  [ match goal with Fit : in_kind (KI 128) _ = true |- _ =>
      pose proof (proj1 (wide_in_kind _) Fit) as Small end
  | match goal with Fit : in_kind (KI 128) _ = false |- _ =>
      pose proof (product_unfit w s a b Ok ltac:(rewrite <- wide_in_kind; congruence)) as P end;
    rewrite P in Corners; cbn [andb] in Corners;
    corners X0 X1 Y0 Y1; first [raised | corner_done Both Corners] ];
  corners X0 X1 Y0 Y1; try solve [raised];
  eapply wp_pure; [eapply (lowest_admitted_spec _ _ w s); [below_tac | cbn [gives]; own_fetch | exact Ok] | result_tac; shapes | intros; raised];
  corners X0 X1 Y0 Y1; try solve [raised | unfold fits_wide in Small; numerals; lia];
  split_if;
  [ assert (P : product_within w s a b = false) by (unfold product_within; rewrite (proj2 (Z.leb_gt _ _)) by assumption; reflexivity);
    rewrite P in Corners; cbn [andb] in Corners;
    corners X0 X1 Y0 Y1; first [raised | corner_done Both Corners]
  | corners X0 X1 Y0 Y1; try solve [raised] ];
  eapply wp_pure; [eapply (highest_admitted_spec _ _ w s); [below_tac | cbn [gives]; own_fetch | exact Ok] | result_tac; shapes | intros; raised];
  corners X0 X1 Y0 Y1; try solve [raised | unfold fits_wide in Small; numerals; lia];
  split_if;
  [ assert (P : product_within w s a b = false) by (unfold product_within; rewrite (proj2 (Z.leb_gt (a * b) (max_int w s))) by assumption; apply andb_false_r)
  | assert (P : product_within w s a b = true) by (unfold product_within; apply andb_true_intro; split; apply Z.leb_le; assumption) ];
  rewrite P in Corners; cbn [andb] in Corners;
  corners X0 X1 Y0 Y1; try solve [raised | corner_done Both Corners].

Section Products.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : platform).
Hypothesis Vok : forall r, value_at_level ds L G refuse r.

Lemma product_from_values : forall values,
  (forall r, value_via ds L G values r) -> product_via ds L G (product_call refuse values).
Proof.
  intros values Reads N n c0 r St b o w s x y B C0 BA Bb Abb Ok Fx Fy.
  unfold product_call, product_code, located. cbv beta iota.
  eapply (member_reference ds L G refuse); [exact B | exact C0 | exact BA | exact Bb | exact Abb | reflexivity | reflexivity |].
  intros M m p Bm Cm Lm W BA0 Rp Fp. clear N n b B C0 BA Bb Abb W Lm.
  pose proof (moved_refl ds L G _ _ _ _ BA0) as Mv.
  pose proof (int_ty_ok_width w s Ok) as Fw.
  assert (Cst : consistent St) by (apply (builder_state_fits _ _ _ _ _ _ _ BA0)).
  unfold enc_prim in Fp.
  define_run. all: try solve [raised].
  all: try solve [exfalso; cbn [List.length map] in *; lia].
  all: try solve [cbn [List.length]; lia].
  all: try solve [member_good; destruct o; first [split; reflexivity| discriminate D|contradiction D; reflexivity]].

  assert (o = MulFits) by (destruct o; first [reflexivity|discriminate D]); subst o.
  read_value ds L G c0 r Reads x w s Fx Fw.
  match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & rx & kx & ex & -> & Hx & Rfx & Kfx & Vx) end.
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into Sx, H into BAx end.
  define_run. all: try solve [raised]. all: try solve [exfalso; cbn [List.length map] in *; lia].
  read_value ds L G c0 r Reads y w s Fy Fw.
  match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & ry & ky & ey & -> & Hy & Rfy & Kfy & Vy) end.
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into Sy, H into BAy end.
  define_run. all: try solve [raised]. all: try solve [exfalso; cbn [List.length map] in *; lia].

  eapply wp_pure; [eapply (static_range_wide ds L G refuse _ _ c0 r Sy _ rx kx ex);
    [below_tac | lia | builder_here | cbn [gives]; own_fetch | part_apart | exact Hx | exact Rfx | exact Kfx] | | intros; raised].
  intros nx vx Lx (ox & -> & Rox).
  define_run. all: try solve [raised].
  eapply wp_pure; [eapply (static_range_wide ds L G refuse _ _ c0 r Sy _ ry ky ey);
    [below_tac | lia | builder_here | cbn [gives]; own_fetch | part_apart | exact Hy | exact Rfy | exact Kfy] | | intros; raised].
  intros ny vy Ly (oy & -> & Roy).
  define_run. all: try solve [raised].

  pose proof (operands_both ds L G St Sx Sy x y w s ex ey Vx Vy) as Both.
  destruct Vx as (ix & Vx). destruct Vy as (iy & Vy).
  destruct (proj1 (translation_keeps _ _ _ _ ix) _ _ _ _ _ _ (Vx ix (le_n ix)) Cst) as (Cx & _ & Dx & _).
  destruct (proj1 (translation_keeps _ _ _ _ iy) _ _ _ _ _ _ (Vy iy (le_n iy)) Cx) as (_ & Gr & Dy & _).
  apply (described_grows _ _ _ _ _ _ Gr) in Dx.
  pose proof (builder_state_fits _ _ _ _ _ _ _ BAy) as SFy.
  destruct ox as [[x0 x1]|], oy as [[y0 y1]|]; cbn [option_map fst snd] in *.
  all: define_run. all: try solve [raised].
  (* An absent range may also report overflow in the range calculation.
     At machine width, operand_agrees rules that out for a defined range. *)
  2-4: member_good; exists ex, ey; split; [exact Both|].
  2-4: destruct (Nat.eq_dec w 0) as [-> | Nz]; [rewrite (product_fits_unbounded _ _ _ _ Ok); reflexivity|].
  2: { assert (Ry : static_range Sy ey = None).
       { destruct (operand_agrees _ _ _ _ _ _ _ SFy Dy Ok Nz Hy) as [Lt|E]; [destruct Roy; [assumption|lia]|exact E]. }
       rewrite (product_fits_right _ _ _ _ _ Ry). reflexivity. }
  2-3: assert (Rx : static_range Sy ex = None) by
       (destruct (operand_agrees _ _ _ _ _ _ _ SFy Dx Ok Nz Hx) as [Lt|E]; [destruct Rox; [assumption|lia]|exact E]).
  2-3: rewrite (product_fits_left _ _ _ _ _ Rx); reflexivity.
  destruct Rox as (Rx & X0 & X1), Roy as (Ry & Y0 & Y1).
  pose proof (product_fits_some _ _ _ w s _ _ Rx Ry) as Corners.
  unfold products_within in Corners. cbn [fst snd] in Corners.
  corners X0 X1 Y0 Y1. all: try solve [raised].

  pose proof (admitted_bounds _ _ Ok) as (Lo & Hi).
  check_corner x0 y0 w s Ok X0 X1 Y0 Y1 Both Corners.

  check_corner x0 y1 w s Ok X0 X1 Y0 Y1 Both Corners.
  check_corner x1 y0 w s Ok X0 X1 Y0 Y1 Both Corners.
  check_corner x1 y1 w s Ok X0 X1 Y0 Y1 Both Corners.
Qed.

Lemma product_always_fits_at : product_always_fits_refines_at ds L G refuse.
Proof using Vok.
  intros N n c0 r St b o w s x y B C0 BA Bb Abb Ok Fx Fy.
  rewrite (member_call_ends ds L G refuse). apply wp_enter.
  rewrite <- original_product.
  exact (product_from_values _ Vok N n c0 r St b o w s x y B C0 BA Bb Abb Ok Fx Fy).
Qed.
End Products.
