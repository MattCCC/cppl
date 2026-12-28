(* Builder::define_division: what relates a quotient and a remainder to their operands. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearMembers
  NativeKernelLinearVariable NativeKernelLinearStatic NativeKernelLinearWrap NativeKernelLinearSteps NativeKernelLinearDivisionModel
  NativeKernelLiteral NativeKernelLinearRemainder.
From CppL Require Import NativeKernelBuilderTargets.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

Lemma inlined_term_primitive : inlined ltac:(function_number "kernel/include/cppl/kernel/term.hpp" "Term::primitive" 0).
Proof. constructor. Qed.
#[local] Hint Resolve inlined_term_primitive : inlined_functions.

(* The kernel's object for a primitive it has just made. *)
Ltac folded_term o w s x y := repeat match goal with |- context [VObj ?c [(?f, VAlt 3 (VObj ?c2 [(?f1, VEnum ?e ?k); ?T; (?f3, VVec ?r (map enc_of_term [x; y]))]))]] =>
  change (VObj c [(f, VAlt 3 (VObj c2 [(f1, VEnum e k); T; (f3, VVec r (map enc_of_term [x; y]))]))]) with (enc_of_term (Prim o w s [x; y])) end.

Section Division_of.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : platform).
Hypothesis compare_ok : compare_refines.
Hypothesis literal_ok : literal_integer_refines.

Lemma division_from_calls : forall variables values r, beneath (variable_via ds L G variables) r ->
  beneath (value_via ds L G values) r -> division_via ds L G (division_dispatch refuse variables values) r.
Proof.
  intros variables values r Xok Vok N n c0 St b o w s x y B C0 BA Do Bb Abb Ok Fx Fy.
  change (wp (division_code refuse variables values (RLoc (at_cell c0)) b)
    (ends_well ds L G N n c0 r RUnit (fun v St' =>
      v = VUnit /\ eventually (fun l => Linear.define_division (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St w s x y) St'))
    (ends_badly N n c0 r) (State N n)).
  unfold division_code, located. cbv beta iota.
  eapply (member_reference ds L G refuse); [exact B | exact C0 | exact BA | exact Bb | exact Abb | reflexivity | reflexivity |].
  intros M2 m2 p2 B2 C2 L2 W2 BA2 R2 F2. clear b Bb Abb BA N n B C0 L2 W2.
  eapply (member_scope ds L G refuse); [reflexivity | exact B2 | exact C2 | exact BA2 | apply refuses_text |].
  intros r' M0 M m p Er Mv B0 C0 Lm W BA. specialize (Xok r' Er). specialize (Vok r' Er). subst r. apply W in F2; [|exact R2].
  clear M2 m2 B2 C2 BA2 Lm W.
  destruct (builder_at_parts ds L G _ _ _ _ BA) as (g & pc & pl & lv & hints & vt & xt & dt & rt & Lk & Ps & Kb).
  pose proof Ps as (Hl & Vt & Xt & Dt & Rt & SF & TF & HF & Fb).
  pose proof (int_ty_ok_width w s Ok) as Fw.
  unfold enc_builder, enc_system in Lk.
  remember (enc_vars (svars St) hints) as vars eqn:Ev.
  remember (returns_well ds L G M0 m c0 r' RUnit (fun v St' =>
      v = VUnit /\ eventually (fun l => Linear.define_division (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St w s x y) St')) as QQ eqn:HQ.
  remember (ends_badly M0 m c0 r') as EE eqn:HE.
  unfold enc_prim in F2. builder_run. all: try solve [raised].
  all: folded_term OQuot w s x y.
  assert (Fq : term_fits (Prim OQuot w s [x; y])) by (cbn [term_fits every List.length]; split; [exact Fw | split; [vm_compute; reflexivity | tauto]]).
  remember (Prim OQuot w s [x; y]) as qt eqn:Eqt.
  builder_run. all: try solve [raised].
  all: folded_term OQuot w s x y.
  all: rewrite <- ?Eqt.
  { (* The pair is defined already. *)
    returned. split; [reflexivity|]. exists 1. intros [|l'] Hl'; [lia|]. rewrite division_unfolded. cbv zeta. rewrite <- Eqt, Hf. reflexivity. }
  match goal with |- context [update c0 (Cell ?g1 ?cont) M] => set (CONT := cont);
    assert (Kn : builder_at (update c0 (Cell g1 CONT) M) c0 ds L G r' (with_div St w s qt)) end.
  { pose proof (Kb (S g) _ _ _ _ _ _ _ (parts_div _ _ _ _ _ _ _ w s qt Ps Hf Fw Fq)) as P3. unfold CONT. unfold enc_builder, enc_system in P3.
    rewrite map_insert_at in P3. subst vars. exact P3. }
  clearbody CONT. renew.
  eapply (wp_method ds L G); [eapply (Xok _ _ c0 _ _ _ w s [qt]);
    [below_tac | lia | builder_here | gives_tac | part_apart | exact Ok | left; reflexivity | exact Logic.I | discriminate | vm_compute; reflexivity | cbn [every]; tauto] | | |].
  all: called.
  all: try solve [raised].
  2: solve [builder_run; first [errs | raised]].
  match goal with H : variable_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (q1 & -> & Q1) end.
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into S1 end.
  builder_run. all: try solve [raised].
  all: folded_term ORem w s x y.
  assert (Fr : term_fits (Prim ORem w s [x; y])) by (cbn [term_fits every List.length]; split; [exact Fw | split; [vm_compute; reflexivity | tauto]]).
  remember (Prim ORem w s [x; y]) as mt eqn:Emt.
  eapply (wp_method ds L G); [eapply (Xok _ _ c0 _ _ _ w s [mt]);
    [below_tac | lia | builder_here | gives_tac | part_apart | exact Ok | left; reflexivity | exact Logic.I | discriminate | vm_compute; reflexivity | cbn [every]; tauto] | | |].
  all: called.
  all: try solve [raised].
  2: solve [builder_run; first [errs | raised]].
  match goal with H : variable_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (q2 & -> & Q2) end.
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into S2 end.
  builder_run. all: try solve [raised]. all: try solve [exfalso; cbn [List.length map] in *; lia].
  eapply (wp_method ds L G); [eapply (Vok _ _ c0 _ _ x _ w s);
    [below_tac | lia | builder_here | cbn [gives]; own_fetch | part_apart | exact Fx | gives_tac | part_apart | exact Fw] | | |].
  all: called.
  all: try solve [raised].
  2: solve [builder_run; first [errs | raised]].
  match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & rx & kx & ex & -> & Hx & Rfx & Kfx & Vx) end.
  destruct (division_variables (signature_of ds) (body_of ds) G (S (max_term_depth L)) St w s x y S1 q1 S2 q2 ltac:(apply SF) ltac:(rewrite <- Eqt; exact Q1) ltac:(rewrite <- Emt; exact Q2)) as (C2 & Nq & Lq1 & Lq2).
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into S3, H into BA3 end.
  assert (Gr : grows S2 S3 /\ described S3 w s (norm (signature_of ds) (body_of ds) (S (max_term_depth L)) x) ex).
  { destruct Vx as (l & Vx). destruct (proj1 (translation_keeps _ _ _ _ l) _ _ _ _ _ _ (Vx l (le_n l)) C2) as (_ & Gr & Dex & _). split; assumption. }
  define_run. all: try solve [raised].
  destruct (term_literal_cases y) as [(w' & s' & v & ->) | [(k & alt & Ey & Nk) Ny]].
  1: change (enc_of_term (Lit w' s' v)) with (VObj C_Term [(F_node, VAlt 1 (VObj C_Literal [(F_type, enc_int w' (sign_number s')); (F_value, V_wide v)]))]) in F2.
  2: match goal with F : fetch _ ?q = Some (enc_of_term y) |- wp (load (member ?q _)) _ _ _ => rewrite Ey in F end.
  all: assert (SF3 := builder_state_fits _ _ _ _ _ _ _ BA3).
  all: assert (Fq1 : fits_index q1) by (apply (state_index_fits S3); [exact SF3 | pose proof (grows_length _ _ (proj1 Gr)); lia]).
  all: assert (Fq2 : fits_index q2) by (apply (state_index_fits S3); [exact SF3 | pose proof (grows_length _ _ (proj1 Gr)); lia]).
  all: assert (Er2 : insert_at (fst (0, false)) (VInt (KU 32) (convert (KU 32) (Z.of_nat q2)), V_wide (convert (KI 128) 1)) [] = enc_terms [(q2, 1%Z)])
    by (cbn [fst]; rewrite (convert_index q2 Fq2); reflexivity); rewrite ?Er2.
  all: assert (F0w : fits_wide 0) by (unfold fits_wide; cbn; lia).
  all: define_run.
  all: try solve [raised].
  Ltac an_expression rows k X Rf Fk := exists rows, k; split; [cbn [gives]; own_fetch|]; split; [part_apart|]; split; [exact X | split; [exact Rf | exact Fk]].
  { (* Literal of the operand type. *)
    destruct (proj1 D0 D1) as [Ew Es]; assert (Es' : s' = s) by (destruct s', s; first [reflexivity | discriminate Es]); subst w' s'; clear D0 D1 Es.
    assert (Fv : fits_wide v) by apply Fy.
    eapply wp_pure; [eapply (literal_ok refuse _ w s v); [below_tac | cbn [gives]; own_fetch | exact Ok | exact Fv] | result_tac; shapes | intros].
    2: solve [raised].
    assert (Fd := twrap_wide w s v Ok Fv); remember (twrap w s v) as d eqn:Ed.
    until_test.
    rewrite ?(wide_wrap d) by exact Fd.
    eapply (wp_tested_at _ ((-1 <=? d) && (d <=? 1))%Z).
    { value_run. all: try solve [unfold fits_wide in Fd; numerals; lia]. all: try (split; [reflexivity|]). all: apply (f_equal (fun b => RVal (VBool b))); cbn [Z.opp] in *; destruct (Z.leb_spec (-1) d), (Z.leb_spec d 1); try reflexivity; try discriminate; lia. }
    destruct ((-1 <=? d) && (d <=? 1))%Z eqn:Td.
    { define_run. returned. split; [reflexivity|].
      eapply (division_known _ _ _ _ _ _ _ _ _ S1 q1 S2 q2 S3 ex v); [rewrite <- Eqt; exact Hf | reflexivity | rewrite <- Eqt; exact Q1 | rewrite <- Emt; exact Q2 | exact Vx|].
      rewrite <- Ed. unfold known_divisor. rewrite Td. reflexivity. }
  assert (Er1 : insert_at (fst (0, false)) (VInt (KU 32) (convert (KU 32) (Z.of_nat q1)), V_wide (convert (KI 128) d)) [] = enc_terms [(q1, d)])
    by (cbn [fst]; rewrite (convert_index q1 Fq1), (convert_wide d Fd); reflexivity).
  destruct (identity_same q1 q2 d Nq Fq1 Fq2 Fd) as (Hk & Xi & Rfi); assert (I1 : increasing [(q1, d)]) by (repeat constructor).
  define_run. all: try solve [raised].
  rewrite ?Er1, ?(convert_index q2 Fq2); row_step; rewrite ?Hk; cbn [fst snd]; cbv iota.
  define_run. all: try solve [raised].
  assert (E1w : convert (KI 128) 1 = 1%Z) by reflexivity.
  rewrite ?(convert_index q2 Fq2), ?E1w. cbn [fst] in Er1 |- *. rewrite ?Er1, ?insert_terms.
  remember (insert_at (below_count q2 [(q1, d)]) (q2, 1%Z) [(q1, d)]) as idr eqn:Eidr.
  eapply (wp_member ds L G); [eapply (equal_at ds L G _ _ c0 r' S3 _ _ ex (mkE [(q1, d); (q2, 1%Z)] 0));
      [below_tac | lia | builder_here | an_expression rx kx (same_equiv _ _ _ Hx) Rfx Kfx | an_expression idr 0%Z (same_equiv _ _ _ Xi) Rfi F0w] | | |].
  all: called. all: try solve [raised]. 2: solve [define_run; first [errs | raised]].
  define_run. all: try solve [raised].
  remember (equal S3 ex (mkE [(q1, d); (q2, 1%Z)] 0)) as S4 eqn:ES4.
  eapply (wp_member ds L G); [eapply (known_remainder_given ds L G _ _ c0 r' S4 _ ex _ (evar q2) _ d _ s);
    [below_tac | lia | builder_here | an_expression rx kx (same_equiv _ _ _ Hx) Rfx Kfx |
     an_expression [(q2, 1%Z)] 0%Z (same_equiv _ _ _ (evar_same q2)) (evar_rows_fit q2 Fq2) F0w |
     cbn [gives]; rewrite (wide_wrap d Fd); reflexivity | exact Fd | destruct s; reflexivity] | | |].
  all: called. all: define_run. all: try solve [raised|errs].
  returned. split; [reflexivity|].
  eapply (division_known _ _ _ _ _ _ _ _ _ S1 q1 S2 q2 S3 ex v);
    [rewrite <- Eqt; exact Hf | reflexivity | rewrite <- Eqt; exact Q1 | rewrite <- Emt; exact Q2 | exact Vx|].
  rewrite <- Ed. unfold known_divisor. rewrite Td, <- ES4. destruct s; reflexivity. }
  (* A different literal type, or a nonliteral divisor. *)
  1: assert (Other : forall v0, Lit w' s' v <> Lit w s v0)
       by (intros v0 Hlit; inversion Hlit; assert (b = true) by (apply D0; split; congruence); congruence).
  1: remember (Lit w' s' v) as y in *.
  2: pose proof (Ny w s) as Other.
  2: rewrite <- Ey in *.
  all: eapply (wp_method ds L G); [eapply (Vok _ _ c0 _ _ y _ w s);
    [below_tac | lia | builder_here | cbn [gives]; own_fetch | part_apart | exact Fy | gives_tac | part_apart | exact Fw] | | |].
  all: called. all: try solve [raised | builder_run; first [errs | raised]].
  all: match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & ry & ky & ey & -> & Hy & Rfy & Kfy & Vy) end.
  all: match goal with H : builder_at _ ?cc _ _ _ _ ?S9 |- _ => rename S9 into S4, H into BA4 end.
  all: define_run. all: try solve [raised].
  all: eapply (wp_member ds L G); [eapply (unknown_remainder_given ds L G _ _ c0 r' S4 _ ex _ (evar q2) _ ey _ s);
    [below_tac | lia | builder_here | an_expression rx kx (same_equiv _ _ _ Hx) Rfx Kfx |
     an_expression [(q2, 1%Z)] 0%Z (same_equiv _ _ _ (evar_same q2)) (evar_rows_fit q2 Fq2) F0w |
     an_expression ry ky (same_equiv _ _ _ Hy) Rfy Kfy | destruct s; reflexivity] | | |].
  all: called. all: define_run. all: try solve [raised|errs].
  all: returned; split; [reflexivity|].
  all: eapply (division_unknown _ _ _ _ _ _ _ _ _ S1 q1 S2 q2 S3 ex S4 ey);
    [rewrite <- Eqt; exact Hf | exact Other | rewrite <- Eqt; exact Q1 | rewrite <- Emt; exact Q2 | exact Vx | exact Vy | destruct s; reflexivity].
Qed.

Lemma division_level : forall r, beneath (variable_at_level ds L G refuse) r -> beneath (value_at_level ds L G refuse) r ->
  division_at_level ds L G refuse r.
Proof.
  intros r Xok Vok N n c0 St b o w s x y B C0 BA Do Bb Abb Ok Fx Fy.
  unfold member_call_at. apply wp_enter. rewrite <- original_division_code.
  exact (division_from_calls (kernel refuse (here "Builder::variable" 0))
    (kernel refuse (here "Builder::value" 0)) r Xok Vok
    N n c0 St b o w s x y B C0 BA Do Bb Abb Ok Fx Fy).
Qed.
End Division_of.
