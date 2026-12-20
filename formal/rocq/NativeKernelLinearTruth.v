(* Translating a Boolean condition in the native linear builder. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearMembers
  NativeKernelLinearStatic NativeKernelLinearWrap NativeKernelLinearSteps NativeKernelLinearProductModel
  NativeKernelLinearOperands NativeKernelLinearProduct NativeKernelSizes.
From CppL Require Import NativeKernelBuilderTargets NativeKernelTruthTargets.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

(* A second reading can select an earlier expression for the same key.
   The range is determined by the key for machine integers, even in this
   case. Unbounded operands never pass the four-corner test. *)
Lemma wrapped_range : forall St e, wraps St e -> static_range St e = None.
Proof.
  intros St e (i & c & v & InE & At & Role).
  unfold static_range. rewrite range_terms_sum, (sum_ranges_missing _ _ _ InE).
  - reflexivity.
  - unfold term_range. cbn [fst]. rewrite At, Role. reflexivity.
Qed.

Lemma described_range : forall St w s t a b, w <> 0 ->
  described St w s t a -> described St w s t b -> static_range St a = static_range St b.
Proof.
  intros St w s t a b N (_ & A) (_ & B).
  destruct (fst (Normalize.read w s t)) as [|m ms]; [congruence|].
  destruct (single (m :: ms) _) as [fs|].
  - destruct A as (i & E & ->), B as (j & F & ->). congruence.
  - destruct A as [|A], B as [|B]; try contradiction. rewrite !wrapped_range by assumption. reflexivity.
Qed.

Lemma operands_repeated : forall ds L G St S1 S2 x y w s a b c d,
  consistent St -> int_ty_ok w s = true ->
  eventually (fun l => operands ds L G l St x y w s) (S1,(a,b)) ->
  eventually (fun l => operands ds L G l S1 x y w s) (S2,(c,d)) ->
  S2 = S1 /\ product_fits S2 c d w s = product_fits S1 a b w s.
Proof.
  intros ds L G St S1 S2 x y w s a b c d C Ok (i & F) (j & R).
  specialize (F i (le_n i)). specialize (R (S j) (le_S j j (le_n j))).
  unfold operands in F, R.
  destruct (Linear.value _ _ _ _ i St x w s) as [[Sx a']|] eqn:Vx; [|discriminate].
  destruct (Linear.value _ _ _ _ i Sx y w s) as [[Sy b']|] eqn:Vy; [|discriminate].
  injection F as -> -> ->.
  destruct (proj1 (translation_keeps _ _ _ _ i) _ _ _ _ _ _ Vx C) as (Cx & _ & Dx & ax & Ax).
  destruct (proj1 (translation_keeps _ _ _ _ i) _ _ _ _ _ _ Vy Cx) as (Cy & Gr & Dy & by' & By).
  apply (described_grows _ _ _ _ _ _ Gr) in Dx.
  apply (proj2 (proj2 Gr)) in Ax.
  rewrite (value_recorded _ _ G _ j _ _ _ _ _ Ax), (value_recorded _ _ G _ j _ _ _ _ _ By) in R.
  injection R as <- <- <-. split; [reflexivity|].
  destruct (Nat.eq_dec w 0) as [->|N]; [rewrite !product_fits_unbounded by assumption; reflexivity|].
  unfold product_fits.
  rewrite (described_range _ _ _ _ _ _ N (proj2 Cy _ _ _ _ Ax) Dx),
          (described_range _ _ _ _ _ _ N (proj2 Cy _ _ _ _ By) Dy). reflexivity.
Qed.
Lemma truth_fits_step : forall ds L G i St o w s x y h S1 ex ey,
  Linear.is_fits o = true ->
  operands ds L G i St x y w s = Some (S1,(ex,ey)) ->
  Linear.truth (signature_of ds) (body_of ds) G (S (max_term_depth L)) (S i) St (Prim o w s [x; y]) h =
  match Linear.exact o ex ey with
  | Some e => Some (if h then Linear.bound S1 e w s else outside S1 e w s)
  | None =>
      if product_fits S1 ex ey w s then Some (if h then S1 else constrain S1 (enone 0) 1)
      else
        match Linear.value (signature_of ds) (body_of ds) G (S (max_term_depth L)) i S1 (Prim o w s [x; y]) 1 false with
        | Some (Sb, eb) => Some (equal Sb eb (enone (if h then 1 else 0)))
        | None => None end
  end.
Proof.
  intros ds L G i St o w s x y h S1 ex ey Op H. unfold operands in H.
  destruct (Linear.value _ _ _ _ i St x w s) as [[Sx a]|] eqn:Vx; [|discriminate].
  destruct (Linear.value _ _ _ _ i Sx y w s) as [[Sy b]|] eqn:Vy; [|discriminate].
  injection H as -> -> ->. destruct o; try discriminate Op.
  all: cbn [Linear.truth Linear.is_fits Linear.is_comparison];
    fold (Linear.value (signature_of ds) (body_of ds) G (S (max_term_depth L))); rewrite Vx, Vy; reflexivity.
Qed.
(* A condition without a special translation is a value at the Boolean
   type. Its linear expression is equated to the requested truth value. *)
Local Ltac truth_as_value ds L G c0 r Vok t h Ft :=
  let Wb := fresh "Wb" in
  assert (Wb : fits_width 1) by (unfold fits_width; cbn; lia);
  read_value ds L G c0 r Vok t 1 false Ft Wb;
  match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ =>
    destruct H as (_ & rb & kb & eb & -> & Hb & Rfb & Kfb & Vb) end;
  define_run; try solve [raised];
  subst h;
  match goal with
  | Hb : expr_same _ _ ?eb, BA : builder_at _ c0 _ _ _ _ ?Sb |- _ =>
    pose proof (same_equiv _ _ _ Hb) as Eb;
    eapply (wp_member ds L G); [eapply (equal_at ds L G _ _ c0 r Sb _ _ eb _);
      [below_tac | lia | builder_here | expression_here |
        eexists [], _; split; [cbn [gives]; own_fetch|]; split; [part_apart|];
        match goal with |- expr_equiv [] ?z ?e /\ _ =>
          split; [unify e (enone z); split; [constructor|split; reflexivity] |
                  split; [exact I|unfold fits_wide; numerals; lia]] end] | | |]
  end;
  called; define_run; try solve [raised|member_failed];
  member_good; (split; [reflexivity|]).

(* A false constant condition contributes the impossible row 1 <= 0. *)
Local Ltac impossible_constraint ds L G c0 r :=
  eapply (wp_member ds L G); [eapply (constrain_at ds L G _ _ c0 r _ _ (enone 0) _ _ 1);
    [below_tac | lia | builder_here |
     exists [], 0%Z; split; [reflexivity|]; split; [exact I|]; split; [exact equiv_none|];
       split; [exact I|unfold fits_wide; numerals; lia] |
     gives_tac | exact I | unfold fits_wide; numerals; lia] | | |].

Section Truth.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : platform).
Hypothesis Vok : forall r, value_at_level ds L G refuse r.

Definition truth_at_term (t : term) : Prop := forall N n c0 r St a h,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (enc_of_term t) -> apart c0 a -> term_fits t ->
  member_call_at ds L G refuse (here "Builder::truth" 0) [a; RVal (VBool h)] N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.truth (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St t h) St').

Definition as_boolean (t : term) : Prop := forall i St h,
  Linear.truth (signature_of ds) (body_of ds) G (S (max_term_depth L)) (S i) St t h =
  match Linear.value (signature_of ds) (body_of ds) G (S (max_term_depth L)) i St t 1 false with
  | Some (Sb, eb) => Some (equal Sb eb (enone (if h then 1 else 0)))
  | None => None end.

(* The only recursive edge of truth consumes the argument of a unary
   negation. Require the child contract only for that smaller term. *)
Definition term_via (call : method) (t : term) : Prop := forall N n c0 r St a h,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (enc_of_term t) -> apart c0 a -> term_fits t ->
  wp (call [RLoc (at_cell c0);a;RVal (VBool h)]) (ends_well ds L G N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.truth (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St t h) St'))
    (ends_badly N n c0 r) (State N n).

Section Step.
Variables (child values arithmetic inside beyond products : method).
Hypothesis Reads : forall r, value_via ds L G values r.
Hypothesis Exact : exact_via ds L G arithmetic.
Hypothesis Bound : bound_via ds L G inside.
Hypothesis Outside : outside_via ds L G beyond.
Hypothesis Product : product_via ds L G products.

Local Notation tested := (term_via (truth_call refuse child values arithmetic inside beyond products)).

Lemma step_literal : forall w s v, tested (Lit w s v).
Proof.
  intros w s v.
  intros N n c0 r St a h B C0 BA A Ap Ft.
  unfold truth_call, truth_code, located. cbv beta iota.
  eapply (member_reference ds L G refuse); [exact B | exact C0 | exact BA | exact A | exact Ap | reflexivity | reflexivity |].
  intros M m p Bm Cm Lm W BA0 Rp Fp. clear N n a B C0 BA A Ap W Lm.
  pose proof (moved_refl ds L G _ _ _ _ BA0) as Mv.
  change (fetch M p = Some (VObj C_Term [(F_node, VAlt 1 (VObj C_Literal [(F_type, enc_int w (sign_number s)); (F_value, V_wide v)]))])) in Fp.
  destruct Ft as [Fw Fv]. unfold fits_wide in Fv. define_run. all: try solve [raised | numerals; lia].
  { member_good. split; [reflexivity|]. exists 1. intros [|l] Ll; [lia|]. cbn [Linear.truth]. rewrite D. reflexivity. }
  eapply (wp_member ds L G); [eapply (constrain_at ds L G _ _ c0 r St _ (enone 0) _ _ 1);
    [below_tac | lia | builder_here | exists [], 0%Z; split; [reflexivity|]; split; [exact I|]; split; [exact equiv_none|]; split; [exact I|unfold fits_wide; numerals; lia] |
     gives_tac | exact I | unfold fits_wide; numerals; lia] | | |].
  all: called; define_run; try solve [raised|member_failed].
  member_good. split; [reflexivity|]. exists 1. intros [|l] Ll; [lia|]. cbn [Linear.truth]. rewrite D. reflexivity.
Qed.

Lemma step_not : forall w s x, term_via child x -> tested (Prim ONot w s [x]).
Proof.
  intros w s x IH.
  intros N n c0 r St a h B C0 BA A Ap Ft.
  unfold truth_call, truth_code, located. cbv beta iota.
  eapply (member_reference ds L G refuse); [exact B | exact C0 | exact BA | exact A | exact Ap | reflexivity | reflexivity |].
  intros M m p Bm Cm Lm W BA0 Rp Fp. clear N n a B C0 BA A Ap W Lm.
  pose proof (moved_refl ds L G _ _ _ _ BA0) as Mv.
  change (fetch M p = Some (VObj C_Term [(F_node, VAlt 3 (enc_prim ONot w s [x]))])) in Fp.
  unfold enc_prim, op_number in Fp. cbn [term_fits every] in Ft. destruct Ft as (Fw & Len & Fx & _).
  define_run. all: try solve [raised|cbn [List.length map]; lia|exfalso; cbn [List.length map] in *; lia].
  cbn [root member extend is_dynamic version path] in R.
  assert (Rq : root q <> c0) by congruence.
  eapply (wp_method ds L G); [eapply (IH _ _ c0 r St _ (negb h));
    [below_tac | lia | builder_here | cbn [gives]; own_fetch | part_apart | exact Fx] | | |].
  all: called; define_run; try solve [raised|member_failed].
  member_good. split; [reflexivity|].
  match goal with H : eventually _ _ |- _ => destruct H as (i & Ev) end.
  exists (S i). intros [|l] Ll; [lia|]. apply (Ev l). lia.
Qed.

Lemma step_comparison : forall o w s x y, Linear.is_comparison o = true -> tested (Prim o w s [x; y]).
Proof using Reads.
  intros o w s x y Comp.
  assert (No : Z.of_nat (op_number o) <> 7%Z) by (destruct o; first [discriminate Comp|discriminate]).
  assert (Cn : comparison_number (op_number o) = true) by (destruct o; first [discriminate Comp|reflexivity]).
  assert (Ofit : fits_byte (op_number o)) by (destruct o; vm_compute; reflexivity).
  intros N n c0 r St a h B C0 BA A Ap Ft.
  unfold truth_call, truth_code, located. cbv beta iota.
  eapply (member_reference ds L G refuse); [exact B | exact C0 | exact BA | exact A | exact Ap | reflexivity | reflexivity |].
  intros M m p Bm Cm Lm W BA0 Rp Fp. clear N n a B C0 BA A Ap W Lm.
  pose proof (moved_refl ds L G _ _ _ _ BA0) as Mv.
  change (fetch M p = Some (VObj C_Term [(F_node, VAlt 3 (enc_prim o w s [x; y]))])) in Fp.
  unfold enc_prim in Fp. cbn [term_fits every] in Ft. destruct Ft as (Fw & Len & Fx & Fy & _).
  define_run. all: try solve [raised|cbn [List.length map]; lia|exfalso; cbn [List.length map] in *; lia].

  cbn [root member extend is_dynamic version path] in R.
  assert (Rq : root q <> c0) by congruence.
  read_value ds L G c0 r Reads x w s Fx Fw.
  match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & rx & kx & ex & -> & Hx & Rfx & Kfx & Vx) end.
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into Sx, H into BAx end.
  define_run. all: try solve [raised|exfalso; cbn [List.length map] in *; lia].
  read_value ds L G c0 r Reads y w s Fy Fw.
  match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & ry & ky & ey & -> & Hy & Rfy & Kfy & Vy) end.
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into Sy, H into BAy end.
  pose proof (same_equiv _ _ _ Hx) as Ex. pose proof (same_equiv _ _ _ Hy) as Ey.
  repeat (lazymatch goal with |- wp (switch _ _) _ _ _ => fail | _ => builder_step end).
  all: try solve [raised].
  destruct o; try discriminate Comp.
  all: destruct h; define_run; try solve [raised].
  all: eapply (wp_member ds L G);
    [first [eapply before_at | eapply equal_at | eapply differ_at]; call_side | | |].
  all: called; define_run; try solve [raised|member_failed].
  all: member_good; split; [reflexivity|].
  all: destruct Vx as (ix & Vx), Vy as (iy & Vy).
  all: exists (S (ix + iy)); intros [|l] Ll; [lia|]; cbn [Linear.truth Linear.is_comparison]; rewrite Vx, Vy by lia; reflexivity.
Qed.

Lemma step_representable : forall o w s x y, Linear.is_fits o = true -> tested (Prim o w s [x; y]).
Proof using Reads Exact Bound Outside Product.
  intros o w s x y Comp.
  assert (No : Z.of_nat (op_number o) <> 7%Z) by (destruct o; first [discriminate Comp|discriminate]).
  assert (Cn : comparison_number (op_number o) = false) by (destruct o; first [discriminate Comp|reflexivity]).
  assert (Rn : representability_number (op_number o) = true) by (destruct o; first [discriminate Comp|reflexivity]).
  assert (Ofit : fits_byte (op_number o)) by (destruct o; vm_compute; reflexivity).
  intros N n c0 r St a h B C0 BA A Ap Ft.
  unfold truth_call, truth_code, located. cbv beta iota.
  eapply (member_reference ds L G refuse); [exact B | exact C0 | exact BA | exact A | exact Ap | reflexivity | reflexivity |].
  intros M m p Bm Cm Lm W BA0 Rp Fp. clear N n a B C0 BA A Ap W Lm.
  pose proof (moved_refl ds L G _ _ _ _ BA0) as Mv.
  change (fetch M p = Some (VObj C_Term [(F_node, VAlt 3 (enc_prim o w s [x; y]))])) in Fp.
  unfold enc_prim in Fp. cbn [term_fits every] in Ft. destruct Ft as (Fw & Len & Fx & Fy & _).
  define_run. all: try solve [raised|cbn [List.length map]; lia|exfalso; cbn [List.length map] in *; lia].

  pose proof (conj Fw (conj Len (conj Fx (conj Fy I)))) as Ft.
  cbn [root member extend is_dynamic version path] in R.
  assert (Rq : root q <> c0) by congruence.
  assert (Cst : consistent St) by apply (builder_state_fits _ _ _ _ _ _ _ BA0).
  eapply (wp_method ds L G); [eapply (Exact _ _ c0 r St _ o w s x y);
    [below_tac | lia | builder_here | exact Comp | cbn [gives]; own_fetch | part_apart | exact Fw | exact Fx | exact Fy] | | |].
  all: called. all: try solve [raised]. 2: solve [define_run; first [member_failed | raised]].
  match goal with H : int_ty_ok w s = true /\ unbounded_result _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    destruct H as (Ok & ex & ey & [[rows k]|] & -> & Both & E) end.
  all: unfold enc_optional_expression; cbn [option_map fst snd] in *.
  all: define_run. all: try solve [raised].
  1-2: destruct E as (e & Et & Eeq & Rf & Kf); subst h.
  1-2: eapply (wp_method ds L G);
    [first [eapply (Bound _ _ c0 r _ _ e _ w s) | eapply (Outside _ _ c0 r _ _ e _ w s)];
      [below_tac | lia | builder_here | expression_here | gives_tac | part_apart | exact Ok ] | | |].
  1-6: called; define_run; try solve [raised|member_failed].
  1-2: member_good; split; [reflexivity|]; destruct Both as (i & B); exists (S i); intros [|l] Ll; [lia|];
    rewrite (truth_fits_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Comp (B l ltac:(lia))), Et; reflexivity.
  assert (Op : o = MulFits) by (destruct o; first [discriminate Comp|discriminate E|reflexivity]).
  subst o.
  eapply (wp_method ds L G); [eapply (Product _ _ c0 r _ _ MulFits w s x y);
    [below_tac | lia | builder_here | cbn [gives]; own_fetch | part_apart | exact Ok | exact Fx | exact Fy] | | |].
  all: called. all: try solve [raised]. 2: solve [define_run; first [member_failed | raised]].
  (* A nonlinear product is read again by product_always_fits. *)
  cbn [op_eqb] in *.
  match goal with H : exists _ _, eventually _ _ /\ _ |- _ => destruct H as (a & b & Next & ->) end.
  destruct (operands_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cst Ok Both Next) as [Esame Ep].
  subst St'0. rewrite Ep.
  define_run. all: try solve [raised].
  2: { eapply (wp_member ds L G); [eapply (constrain_at ds L G _ _ c0 r _ _ (enone 0) _ _ 1);
    [below_tac | lia | builder_here | exists [], 0%Z; split; [reflexivity|]; split; [exact I|]; split; [exact equiv_none|]; split; [exact I|unfold fits_wide; numerals; lia] |
     gives_tac | exact I | unfold fits_wide; numerals; lia] | | |].
  all: called; define_run; try solve [raised|member_failed].
  member_good. split; [reflexivity|]. subst h. destruct Both as (i & B). exists (S i). intros [|l] Ll; [lia|].
  rewrite (truth_fits_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Comp (B l ltac:(lia))), E, D0. reflexivity. }
  { member_good. split; [reflexivity|]. subst h. destruct Both as (i & B). exists (S i). intros [|l] Ll; [lia|].
    rewrite (truth_fits_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Comp (B l ltac:(lia))), E, D0. reflexivity. }
  change (fetch N0 p = Some (enc_of_term (Prim MulFits w s [x; y]))) in Fp.
  all: truth_as_value ds L G c0 r Reads (Prim MulFits w s [x; y]) h Ft.

  all: destruct Both as (i & B), Vb as (ib & Vb); exists (S (i + ib)); intros [|l] Ll; [lia|];
    rewrite (truth_fits_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Comp (B l ltac:(lia))), E, D0, Vb by lia; reflexivity.
Qed.

Lemma step_other : forall t j z, enc_of_term t = VObj C_Term [(F_node,VAlt j z)] ->
  has_type (RClass C_Literal) z = false -> has_type (RClass C_Prim) z = false -> as_boolean t -> tested t.
Proof using Reads.
  intros t j z Ez Nl Np Plain.
  intros N n c0 r St a h B C0 BA A Ap Ft.
  unfold truth_call, truth_code, located. cbv beta iota.
  eapply (member_reference ds L G refuse); [exact B | exact C0 | exact BA | exact A | exact Ap | rewrite Ez; reflexivity | rewrite Ez; reflexivity |].
  intros M m p Bm Cm Lm W BA0 Rp Fp. clear N n a B C0 BA A Ap W Lm.
  pose proof (moved_refl ds L G _ _ _ _ BA0) as Mv.
  rewrite Ez in Fp. define_run. all: try solve [raised].
  rewrite <- Ez in Fp.
  all: truth_as_value ds L G c0 r Reads t h Ft.

  all: destruct Vb as (ib & Vb); exists (S ib); intros [|l] Ll; [lia|]; rewrite Plain, Vb by lia; reflexivity.
Qed.

Lemma step_ordinary_primitive : forall o w s ts,
  (Z.of_nat (op_number o) = 7%Z -> List.length ts <> 1) ->
  (comparison_number (op_number o) = true -> List.length ts <> 2) ->
  (representability_number (op_number o) = true -> List.length ts <> 2) ->
  as_boolean (Prim o w s ts) -> tested (Prim o w s ts).
Proof using Reads.
  intros o w s ts Not Cmp Fit Plain.
  assert (Ofit : fits_byte (op_number o)) by (destruct o; vm_compute; reflexivity).
  intros N n c0 r St a h B C0 BA A Ap Ft.
  unfold truth_call, truth_code, located. cbv beta iota.
  eapply (member_reference ds L G refuse); [exact B | exact C0 | exact BA | exact A | exact Ap | reflexivity | reflexivity |].
  intros M m p Bm Cm Lm W BA0 Rp Fp. clear N n a B C0 BA A Ap W Lm.
  pose proof (moved_refl ds L G _ _ _ _ BA0) as Mv.
  rewrite enc_term_prim in Fp.
  change (fetch M p = Some (VObj C_Term [(F_node, VAlt 3 (enc_prim o w s ts))])) in Fp.
  unfold enc_prim in Fp. cbn [term_fits every] in Ft. pose proof (proj1 (proj2 Ft)) as Len. unfold fits_size in Len. numerals.
  define_run. all: try solve [raised|rewrite ?length_map; lia|exfalso; rewrite ?length_map in *; intuition lia].

  all: rewrite <- enc_term_prim in Fp.
  all: truth_as_value ds L G c0 r Reads (Prim o w s ts) h Ft.
  all: destruct Vb as (ib & Vb); exists (S ib); intros [|l] Ll; [lia|]; rewrite Plain, Vb by lia; reflexivity.
Qed.

End Step.

Lemma captured_step : forall t, term_via (captured_truth refuse) t -> truth_at_term t.
Proof.
  intros t Step N n c0 r St a h B C0 BA A Ap Ft.
  rewrite (member_call_ends ds L G refuse). apply wp_enter. rewrite <- original_truth.
  exact (Step N n c0 r St a h B C0 BA A Ap Ft).
Qed.

Lemma truth_literal : forall w s v, truth_at_term (Lit w s v).
Proof.
  intros w s v. apply captured_step. unfold captured_truth.
  apply step_literal.
Qed.

Lemma truth_not : forall w s x, truth_at_term x -> truth_at_term (Prim ONot w s [x]).
Proof.
  intros w s x IH. apply captured_step. unfold captured_truth.
  apply step_not. exact IH.
Qed.

Lemma truth_comparison : forall o w s x y, Linear.is_comparison o = true -> truth_at_term (Prim o w s [x; y]).
Proof using Vok.
  intros o w s x y Cmp. apply captured_step. unfold captured_truth.
  apply step_comparison; assumption.
Qed.

Lemma truth_representable : forall o w s x y, Linear.is_fits o = true -> truth_at_term (Prim o w s [x; y]).
Proof using Vok.
  intros o w s x y Fits. apply captured_step. unfold captured_truth.
  apply step_representable.
  - exact Vok.
  - exact (unbounded_from_width ds L G refuse Vok).
  - exact (original_bound ds L G refuse).
  - intros N n c0 r St a e b i sign. exact (outside_at ds L G N n c0 r St a e b i sign refuse).
  - exact (product_always_fits_at ds L G refuse Vok).
  - exact Fits.
Qed.

Lemma truth_other : forall t j z, enc_of_term t = VObj C_Term [(F_node,VAlt j z)] ->
  has_type (RClass C_Literal) z = false -> has_type (RClass C_Prim) z = false -> as_boolean t -> truth_at_term t.
Proof using Vok.
  intros t j z Shape Nl Np Plain. apply captured_step. unfold captured_truth.
  eapply step_other; eassumption.
Qed.

Lemma truth_ordinary_primitive : forall o w s ts,
  (Z.of_nat (op_number o) = 7%Z -> List.length ts <> 1) ->
  (comparison_number (op_number o) = true -> List.length ts <> 2) ->
  (representability_number (op_number o) = true -> List.length ts <> 2) ->
  as_boolean (Prim o w s ts) -> truth_at_term (Prim o w s ts).
Proof using Vok.
  intros o w s ts Not Cmp Fit Plain. apply captured_step. unfold captured_truth.
  apply step_ordinary_primitive; assumption.
Qed.

Lemma truth_terms : forall j t, NativeKernelSizes.term_size t <= j -> truth_at_term t.
Proof using Vok.
  induction j as [|j IH]; intros t H.
  { destruct t; cbn [NativeKernelSizes.term_size] in H; lia. }
  destruct t as [i|w s v|d ts|o w s ts|D i t|D t u|F b|o T ts].
  all: try solve [eapply truth_other; [reflexivity|reflexivity|reflexivity|intros l St h; reflexivity]].
  - apply truth_literal.
  - destruct ts as [|x [|y [|z ts]]].
    + apply truth_ordinary_primitive; try discriminate. intros l St h. destruct o; reflexivity.
    + destruct o; first [apply truth_not; apply IH; cbn [NativeKernelSizes.term_size fold_right] in H; lia |
        apply truth_ordinary_primitive; first [discriminate|intros l St h; reflexivity]].
    + destruct o; first [apply truth_comparison; reflexivity | apply truth_representable; reflexivity |
        apply truth_ordinary_primitive; first [discriminate|intros l St h; reflexivity]].
    + apply truth_ordinary_primitive; try discriminate. intros l St h. destruct o; reflexivity.
Qed.

Lemma truth_at : truth_refines_at ds L G refuse.
Proof using Vok.
  intros N n c0 r St a t h. exact (truth_terms _ t (le_n _) N n c0 r St a h).
Qed.
End Truth.
