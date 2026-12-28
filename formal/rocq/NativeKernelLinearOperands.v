(* Reading operands and constructing the exact expression, before any machine wrap. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearMembers
  NativeKernelLinearStatic NativeKernelLinearWrap NativeKernelLinearSteps.
From CppL Require Import NativeKernelSubtractWords.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

Ltac member_failed :=
  cbn [popping memory next]; repeat (split; [reflexivity|]);
  unfold ends_well; cbn [memory next];
  match goal with Mv : moved _ _ _ |- _ => destruct Mv as (cm & Em);
    exists cm; split; [exact Em | split; [lia | right; eexists;
      split; [reflexivity | split; [an_error | level_known]]]]
  end.

Ltac member_good :=
  cbn [popping memory next]; repeat (split; [reflexivity|]);
  unfold ends_well; cbn [memory next];
  match goal with Mv : moved _ _ _ |- _ => destruct Mv as (cm & Em);
    exists cm; split; [exact Em | split; [lia | left; do 2 eexists;
      split; [reflexivity | split; [eassumption | cbv beta]]]]
  end.

Lemma equiv_scaled : forall rows k e f, expr_equiv rows k e ->
  expr_equiv (filter (fun r => negb (Z.eqb (snd r) 0)) (map (fun r => (fst r, (snd r * f)%Z)) rows)) (k * f)%Z (escale e f).
Proof.
  intros rows k e f (I & C & ->). split; [apply increasing_scale; exact I|]. split; [|reflexivity].
  intros v. cbn [escale eterms]. rewrite coeff_filter, !coeff_scaled, C. reflexivity.
Qed.

Lemma operands_both : forall ds L G St Sx Sy x y w s ex ey,
  eventually (fun l => Linear.value (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St x w s) (Sx, ex) ->
  eventually (fun l => Linear.value (signature_of ds) (body_of ds) G (S (max_term_depth L)) l Sx y w s) (Sy, ey) ->
  eventually (fun l => operands ds L G l St x y w s) (Sy, (ex, ey)).
Proof.
  intros ds L G St Sx Sy x y w s ex ey (i & X) (j & Y).
  exists (i+j). intros l Le. unfold operands. rewrite X, Y by lia. reflexivity.
Qed.

(* Reading either operand can change the Builder and can fail. The
   second call uses the updated state, and both keep the caller's level. *)
Ltac read_operand ds L G c0 r Vok t w s Ft Fw :=
  eapply (wp_member ds L G); [eapply (Vok r _ _ c0 _ _ t _ w s);
    [below_tac | lia | builder_here | cbn [gives]; own_fetch | part_apart | exact Ft |
     gives_tac | part_apart | exact Fw] | | |];
  [called | called; define_run; first [member_failed | raised] | called; raised].

Section Operands.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : platform).
Hypothesis Vok : forall r, value_at_level ds L G refuse r.

(* truth sees a width in the encoding of a term. The first call of value
   establishes that the operand type is admitted before any successful return. *)
Definition unbounded_checked : Prop := forall N n c0 r St b o w s x y,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> is_fits o = true ->
  gives N b (enc_prim o w s [x; y]) -> apart c0 b -> fits_width w -> term_fits x -> term_fits y ->
  member_call_at ds L G refuse (here "Builder::unbounded" 0) [b] N n c0 r (ROpt (RClass C_Expression)) (fun v St' =>
    int_ty_ok w s = true /\ unbounded_result ds L G St o w s x y v St').

Lemma unbounded_from_width : unbounded_checked.
Proof using Vok.
  intros N n c0 r St b o w s x y B C0 BA Op Bb Abb Fw Fx Fy.
  rewrite (member_call_ends ds L G refuse).
  enter. unfold located. cbv beta iota.
  eapply (member_reference ds L G refuse); [exact B | exact C0 | exact BA | exact Bb | exact Abb | reflexivity | reflexivity |].
  intros M m p Bm Cm Lm W BA0 Rp Fp. clear N n b B C0 BA Bb Abb W Lm.
  pose proof (moved_refl ds L G _ _ _ _ BA0) as Mv.
  unfold enc_prim in Fp.
  define_run. all: try solve [raised].
  read_operand ds L G c0 r Vok x w s Fx Fw.
  match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (Ok & rx & kx & ex & -> & Hx & Rfx & Kfx & Vx) end.
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into Sx, H into BAx end.
  define_run. all: try solve [raised]. all: try solve [exfalso; cbn [List.length map] in *; lia].
  read_operand ds L G c0 r Vok y w s Fy Fw.
  match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & ry & ky & ey & -> & Hy & Rfy & Kfy & Vy) end.
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into Sy, H into BAy end.
  pose proof (operands_both ds L G St Sx Sy x y w s ex ey Vx Vy) as Both.
  pose proof (same_equiv _ _ _ Hx) as Ex. pose proof (same_equiv _ _ _ Hy) as Ey.
  define_run. all: try solve [raised].
  1: assert (o = AddFits) by (destruct o; first [reflexivity|discriminate D]); subst o.
  2: assert (o = SubFits) by (destruct o; first [reflexivity|discriminate D0]); subst o.
  3-5: assert (o = MulFits) by (destruct o; first [reflexivity|discriminate Op|exfalso;apply D;reflexivity|exfalso;apply D0;reflexivity]); subst o.
  { (* Addition subtracts the negated second operand. *)
    eapply wp_pure; [eapply (negated_spec refuse _ ry ky);
      [below_tac | cbn [gives]; own_fetch | exact Rfy | apply Ey | exact Kfy] | | intros; define_run; raised].
    intros ny vy Ly [([ty zy] & -> & Ery & Eky & Rty & Kzy) | (e & -> & ke & se & Ke & ->)].
    2: solve [define_run; first [member_failed | raised]].
    cbn [fst snd] in *. subst ty zy.
    pose proof (equiv_negated _ _ _ Ey) as Negy.
    define_run. all: try raised.

    eapply wp_pure; [eapply (word_subtraction refuse _ _ rx kx _ _);
      [below_tac | cbn [gives]; own_fetch | gives_arg |
       exact Rfx | apply Ex | exact Kfx | exact Rty | apply Negy | exact Kzy] | | intros; define_run; raised].
    intros ns vs Ls Words.
    split_word_result Words Is Rts Kzs.
    solve [define_run; first [member_failed | raised]].
    cbn [fst snd] in *.
    pose proof (equiv_subtract _ _ _ _ _ _ Ex Negy) as Subs.
    define_run. all: try raised.
    member_good. split; [exact Ok|]. eexists ex, ey, (Some (_, _)). split; [reflexivity|]. split; [exact Both|].
    eexists; split; [reflexivity|]. split; [exact Subs|]. split; [exact Rts|exact Kzs]. }
  { (* Subtraction. *)
    eapply wp_pure; [eapply (word_subtraction refuse _ _ rx kx ry ky);
      [below_tac | cbn [gives]; own_fetch | gives_arg |
       exact Rfx | apply Ex | exact Kfx | exact Rfy | apply Ey | exact Kfy] | | intros; define_run; raised].
    intros ns vs Ls Words.
    split_word_result Words Is Rts Kzs.
    solve [define_run; first [member_failed | raised]].
    cbn [fst snd] in *.
    pose proof (equiv_subtract _ _ _ _ _ _ Ex Ey) as Subs.
    define_run. all: try raised.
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
    2: solve [define_run; first [member_failed | raised]].
    cbn [fst snd] in *. subst ts zs.
    pose proof (equiv_scaled _ _ _ kx Ey) as Sc.
    define_run. all: try solve [raised].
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
    2: solve [define_run; first [member_failed | raised]].
    cbn [fst snd] in *. subst ts zs.
    pose proof (equiv_scaled _ _ _ ky Ex) as Sc.
    define_run. all: try solve [raised].
    member_good. split; [exact Ok|]. eexists ex, ey, (Some (_, _)). split; [reflexivity|]. split; [exact Both|].
    exists (escale ex ky); split; [unfold Linear.exact; rewrite Cy, (proj2 (proj2 Hy)); destruct (eterms ex); [contradiction|reflexivity]|].
    split; [exact Sc|]. split; [exact Rts|exact Kzs]. }
  member_good. split; [exact Ok|]. exists ex, ey, None. split; [reflexivity|]. split; [exact Both|].
  change (Linear.exact MulFits ex ey = None).
  unfold Linear.exact. destruct (eterms ex), (eterms ey); cbn [List.length] in Lrx, Lry; first [reflexivity|lia].
Qed.

Lemma unbounded_at : unbounded_refines_at ds L G refuse.
Proof using Vok.
  intros N n c0 r St b o w s x y B C0 BA Op Bb Abb Ok Fx Fy.
  eapply wp_mono; [eapply (unbounded_from_width N n c0 r St b o w s x y B C0 BA Op Bb Abb (int_ty_ok_width _ _ Ok) Fx Fy)
                 | | intros u e H; exact H].
  intros u a (c & Em & Ln & [(v & St' & E & A & _ & P) | H]).
  - exists c. split; [exact Em|]. split; [exact Ln|]. left. exists v, St'. tauto.
  - exists c. split; [exact Em|]. split; [exact Ln|]. right. exact H.
Qed.
End Operands.
