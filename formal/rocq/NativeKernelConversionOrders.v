From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Typing NativeTypeAdmission Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearMembers NativeKernelLinearVariable
  NativeKernelLinearStatic NativeKernelLinearWrap NativeKernelLinearSteps.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelMemberOrder NativeKernelLinearConversion NativeKernelUnboundedOrder.
From CppL Require Import NativeKernelBuilderTargets.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
#[local] Hint Resolve inlined_term_primitive : inlined_functions.
#[local] Opaque min_int max_int.

Definition conversion_body : helper (builder_id "Builder::define_conversion") 3 := ltac:(capture_helper).

Lemma captured_conversion : forall E p a b,
  grouped_body conversion_body (@among rv) E [p; a; b] =
    kernel_body E (kernel E) (builder_id "Builder::define_conversion") [p; a; b].
Proof. intros. apply as_captured. reflexivity. Qed.

(* At the type query and the two floor divisions the operands are
   independent reads. In particular the type query can start at any
   position without first acquiring a new frame for another argument. *)
Ltac conversion_group :=
  first [builder_arguments only_allocation
        | lazymatch goal with
          | |- memory _ = _ /\ _ /\ _ =>
              split; [reflexivity | split; [cbn [next]; lia | cbv beta]]
          end].
Ltac conversion_steps :=
  repeat (first [conversion_group | kind_test | row_step | element_step | builder_step | decide_test
                | split_if; try (exfalso; congruence)]).
Ltac ordered_build := repeat (repeat first [conversion_group | builder_step]; try (split_if; try (exfalso; congruence))).

(* Keep the automation outside the proof so that the interface can be
   loaded without executing the conversion cases. *)
Ltac concluded := lazymatch goal with V1 : forall l, _ -> _ = _ |- returns_well _ _ _ _ _ _ _ _ _ _ _ => idtac | V1 : forall l, ?l0 <= l -> _ = Some _ |- _ =>
  value_run; returned; split; [reflexivity|]; exists (S l0); intros [|l'] Hl'; [lia|]; rewrite V1 by lia; f_equal end.

Ltac equated i Fi S2 op rows k X Rf Fk := lazymatch goal with BB : builder_at _ ?c0 ?ds ?L ?G ?r _ |- _ =>
  eapply (wp_member ds L G); [eapply (equal_at ds L G _ _ c0 r S2 _ _ (evar i) op);
    [below_tac | lia | builder_here
    | exists [(i, 1%Z)], 0%Z; split; [cbn [gives]; own_fetch|]; split; [part_apart|]; split; [apply same_equiv, evar_same | split; [apply evar_rows_fit; exact Fi | unfold fits_wide; lia]]
    | exists rows, k; split; [cbn [gives]; own_fetch|]; split; [part_apart|]; split; [apply same_equiv; exact X | split; [exact Rf | exact Fk]]] | | |] end.

Ltac range_kept p := lazymatch goal with Rt1 : range_table ?rt1 ?S1, Kr : index_in ?i ?rt1 = true, Ps1 : builder_parts _ ?S1 _ _ _ _ ?rt1,
    Lk1 : lookup ?c0 ?N = Some (Cell ?g1 _), Kb1 : forall _ _ _ _ _ _ _ _, _ -> _, BA1 : builder_at ?N ?c0 ?ds ?L ?G ?r ?S1 |- _ =>
  assert (Kn : builder_at N c0 ds L G r (with_range S1 i p)) by
    (destruct (range_table_found _ _ _ Rt1 Kr) as (p0 & _ & Fp); eapply kept_builder; [exact Lk1 | subst; exact (Kb1 g1 _ _ _ _ _ _ _ (parts_range_kept _ _ _ _ _ _ _ i p _ Ps1 Fp))]);
  clear BA1 end.

Ltac range_new p := lazymatch goal with Rt1 : range_table ?rt1 ?S1, Kr : index_in ?i ?rt1 = false, Ps1 : builder_parts _ ?S1 _ _ _ _ ?rt1, Fi : fits_index ?i,
    Kb1 : forall _ _ _ _ _ _ _ _, _ -> _, BA1 : builder_at ?N ?c0 ?ds ?L ?G ?r ?S1 |- context [update ?c0 (Cell ?g2 ?cont) ?N] =>
  let CONT := fresh "CONT" in set (CONT := cont);
  assert (Kn : builder_at (update c0 (Cell g2 CONT) N) c0 ds L G r (with_range S1 i p)) by
    (let P3 := fresh "P3" in
     assert (P3 := Kb1 g2 _ _ _ _ _ _ _ (parts_range _ _ _ _ _ _ _ i p Ps1 (range_table_missing _ _ _ Rt1 Kr) Fi ltac:(cbn [fst snd]; unfold narrow; lia) ltac:(cbn [fst snd]; unfold narrow; lia)));
     unfold CONT; unfold enc_builder, enc_system in P3; rewrite ?map_insert_at in P3; subst; exact P3);
  clearbody CONT; clear BA1; renew end.

Ltac floored w x := let Q := fresh "Q" in let Q' := fresh "Q'" in
  assert (Q := quotient_small x (2 ^ Z.of_nat w) ltac:(unfold fits_wide; lia) ltac:(lia)); destruct Q as [Q Q'];
  eapply wp_pure; [eapply (floor_divide_spec _ _ _ x (2 ^ Z.of_nat w));
    [below_tac | cbn [gives]; rewrite ?(wide_wrap x) by (unfold fits_wide; lia); reflexivity
    | cbn [gives]; rewrite ?(wide_wrap (2 ^ Z.of_nat w)) by (unfold fits_wide; lia); reflexivity
    | unfold fits_wide; lia | unfold fits_wide; lia | lia | unfold fits_wide; lia | unfold fits_wide; lia]
    | result_tac; shapes | intros; raised].

Ltac pushed v0 := lazymatch goal with Ps1 : builder_parts _ ?S1 ?hints1 _ _ _ _, Fv : avar_fits v0, Hl1 : List.length ?hints1 = List.length (svars ?S1), Ev1 : _ = enc_vars (svars ?S1) ?hints1,
    Kb1 : forall _ _ _ _ _ _ _ _, _ -> _, BA1 : builder_at ?N ?c0 ?ds ?L ?G ?r ?S1 |- context [update ?c0 (Cell ?g2 ?cont) ?N] =>
  lazymatch cont with context [[(134%positive, VInt (KI 128) ?lo); (135%positive, VInt (KI 128) ?hi)]] =>
    let P1 := fresh "P1" in let P3 := fresh "P3" in let CONT := fresh "CONT" in
    assert (P1 := parts_var _ _ _ _ _ _ _ v0 (lo, hi) Ps1 Fv ltac:(subst v0; assumption) ltac:(hint_fit) ltac:(numerals; lia));
    set (CONT := cont);
    assert (Kn : builder_at (update c0 (Cell g2 CONT) N) c0 ds L G r (with_var S1 v0)) by
      (assert (P3 := Kb1 g2 _ _ _ _ _ _ _ P1); rewrite (enc_vars_snoc S1 hints1 v0 _ Hl1), <- Ev1 in P3; subst v0; exact P3);
    clear P1 BA1 Kb1 Ps1; keep_state end end.

(* The target and the computed type of the operand determine whether
   both ranges are finite. A failed query is handled by the same
   error branch as in the source, before any use of a range. *)
Definition machine_pair ds G w x :=
  match type_of (signature_of ds) G x with
  | Some (TInt fw _) => negb (Nat.eqb fw 0) && negb (Nat.eqb w 0)
  | _ => false
  end.

Section ConversionOrder.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : NativeCxxPlatform.platform) (pick : selection).

Definition conversion_case (r : nat) (both : bool) : Prop := forall N n c0 St a i b w s x,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (V_index i) -> apart c0 a -> fits_index i ->
  i < List.length (svars St) -> gives N b (enc_prim OConvert w s [x]) -> apart c0 b -> int_ty_ok w s = true -> term_fits x ->
  machine_pair ds G w x = both ->
  member_execution ds L G N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.define_conversion (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St i w s x) St')
    (helper_call conversion_body pick refuse [RLoc (at_cell c0); a; b]).

End ConversionOrder.

Ltac conversion_start_with ds L G refuse opener lookup_query :=
  intros type_ok r Vok N n c0 St a i b w s x B C0 BA A Ap Fi Li Bb Abb Ok Fx Mode;
  opener tt;
  fold (ends_badly N n c0 r);
  fold (ends_well ds L G N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.define_conversion (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St i w s x) St'));
  unfold located; cbv beta iota;
  eapply (member_number ds L G refuse); [exact B | exact C0 | exact BA | exact A | exact Fi |];
  intros M1 m1 p1 B1 C1 L1 W1 BA1 R1 F1;
  eapply (member_reference ds L G refuse); [exact B1 | exact C1 | exact BA1 | exact (gives_away _ _ _ _ _ W1 Abb Bb) | exact Abb | reflexivity | reflexivity |];
  intros M2 m2 p2 B2 C2 L2 W2 BA2 R2 F2; apply W2 in F1; [|exact R1]; clear M1 m1 B1 C1 L1 W1 W2 BA1 L2 a b A Ap Bb Abb BA N n B C0;
  eapply (member_scope ds L G refuse); [reflexivity | exact B2 | exact C2 | exact BA2 | apply refuses_text |];
  intros r' M0 M m p Er Mv B0 C0 Lm W BA; specialize (Vok r' Er); subst r; apply W in F1; [|exact R1]; apply W in F2; [|exact R2];
  clear M2 m2 B2 C2 BA2 Lm W;
  destruct (builder_at_parts ds L G _ _ _ _ BA) as (g & pc & pl & lv & hints & vt & xt & dt & rt & Lk & Ps & Kb);
  pose proof Ps as (Hl & Vt & Xt & Dt & Rt & SF & TF & HF & Fb);
  pose proof (int_ty_ok_width w s Ok) as Fw;
  unfold enc_builder, enc_system in Lk;
  remember (enc_vars (svars St) hints) as vars eqn:Ev;
  remember (returns_well ds L G M0 m c0 r' RUnit (fun v St' =>
      v = VUnit /\ eventually (fun l => Linear.define_conversion (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St i w s x) St')) as QQ eqn:HQ;
  remember (ends_badly M0 m c0 r') as EE eqn:HE;
  destruct (builder_span _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BA Lk) as (sp & first & ->);
  unfold enc_prim in F2; ordered_build;
  try solve [raised];
  try solve [exfalso; match goal with H : context [List.length (map enc_of_term [x])] |- _ =>
    cbn [List.length map] in H; solve [lia] end];
  eapply wp_pure; [eapply (lookup_query refuse ds L G _ _ c0 r' St _ _ _ _ _ _ _ _ _ _ _ _ x _ type_ok);
    [below_tac | exact BA | exact Lk | reflexivity | cbn [gives]; own_fetch | exact Fx] | result_tac; shapes | intros; raised];
  let Y := lazymatch goal with Y : expects _ _ _ _ |- _ => Y end in
  destruct Y as [(T & -> & (Tf & ET)) | (u & -> & Ce)]; [|opened; ordered_build; first [errs | raised]];
  destruct T as [fw fs | ? | ? | ?]; cbn [enc_ty] in *;
  ordered_build;
  (eapply wp_pure; [eapply is_integer_spec; [below_tac | cbn [gives]; unfold enc_ty; own_fetch | apply (proj2 (ty_fits_iff _)); exact Tf] | result_tac; shapes | cbv beta; intros ? ? ? []]);
  cbn [encode_native_type form Nat.eqb];
  ordered_build;
  try solve [first [errs | raised]];
  lazymatch goal with |- wp (kernel _ _ (RLoc _ :: nil)) _ _ ?st =>
    eapply wp_pure; [eapply (integer_type_spec refuse _ fw (sign_number fs) (memory st) (memory st));
      [cbn [memory]; unfold enc_ty; own_fetch | apply extends_refl | cbn [memory]; below_tac] | result_tac; shapes | intros; raised] end;
  ordered_build;
  try solve [raised];
  try solve [exfalso; match goal with H : context [List.length (map enc_of_term [x])] |- _ =>
    cbn in H; solve [lia] end];
  assert (Ffw : fits_width fw) by (cbn [ty_fits] in Tf; tauto);
  eapply (wp_method ds L G); [eapply (Vok _ _ c0 _ _ x _ fw fs);
    [below_tac | lia | builder_here | cbn [gives]; own_fetch | part_apart | exact Fx | cbn [gives]; own_fetch | part_apart | exact Ffw] | | |];
  called;
  try solve [raised];
  try solve [ordered_build; first [errs | raised]];
  let Post := match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ => H end in
  destruct Post as (Okf & rx & kx & ex & -> & Hx & Rfx & Kfx & Vx);
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into S1, H into BA1 end;
  clear Kb Ps Vt Xt Dt Rt TF HF Hl Ev;
  let BA1 := match goal with H : builder_at _ c0 _ _ _ _ _ |- _ => H end in
  let S1 := match type of BA1 with builder_at _ _ _ _ _ _ ?st => st end in
  destruct (builder_at_parts ds L G _ _ _ _ BA1) as (g1 & pc1 & pl1 & lv1 & hints1 & vt1 & xt1 & dt1 & rt1 & Lk1 & Ps1 & Kb1);
  pose proof Ps1 as (Hl1 & _ & _ & _ & Rt1 & SF1 & _ & _ & _);
  unfold enc_builder, enc_system in Lk1; remember (enc_vars (svars S1) hints1) as vars1 eqn:Ev1;
  assert (Nv : List.length vars1 = List.length (svars S1)) by (subst vars1; apply enc_vars_length; exact Hl1);
  assert (Bv : (Z.of_nat (List.length vars1) <= 4294967296)%Z) by (rewrite Nv; exact (proj1 SF1));
  destruct Vx as (l0 & Vx);
  destruct (proj1 (translation_keeps (signature_of ds) (body_of ds) G (S (max_term_depth L)) l0) _ _ _ _ _ _ (Vx l0 (le_n l0)) ltac:(apply SF)) as (_ & Gr & D1 & _);
  pose proof (same_bounded _ _ _ _ Hx (proj1 D1)) as Bx; pose proof (grows_length _ _ Gr) as Li1;
  assert (V1 : forall l, l0 <= l -> Linear.define_conversion (signature_of ds) (body_of ds) G (S (max_term_depth L)) (S l) St i w s x =
      Some (converted S1 i w s x fw fs ex)) by (intros l Hl'; apply conversion_model; [exact ET | apply Vx; exact Hl']);
  pose proof (proj1 Hx) as Ir;
  unfold machine_pair in Mode; rewrite ET in Mode; cbv iota in Mode.

Ltac conversion_start ds L G refuse :=
  conversion_start_with ds L G refuse ltac:(fun _ => enter_member) type_supplied.

Ltac conversion_kinds Okf Ok Mode fw fs w s i Fi :=
  destruct (type_kind _ _ Okf) as [(Wf & Sf & Uf & Kf)|(Wf & Zf & Uf & Kf)], (type_kind _ _ Ok) as [(Ww & Sw & Uw & Kw)|(Ww & Zw & Uw & Kw)];
  try rewrite Wf in Mode; try rewrite Ww in Mode;
  try rewrite (proj2 (Nat.eqb_neq fw 0) Zf) in Mode;
  try rewrite (proj2 (Nat.eqb_neq w 0) Zw) in Mode;
  cbn [Nat.eqb negb andb] in Mode; try discriminate Mode; clear Mode;
  try (pose proof (machine_value_bounds fw fs Wf) as (Bf1 & Bf2)); try (pose proof (machine_value_bounds w s Ww) as (Bw1 & Bw2));
  do 2 (conversion_steps; rewrite ?(convert_index i Fi), ?(index_mod i Fi));
  try solve [raised];
  try solve [errs];
  try solve [numerals; lia];
  assert (Rn : fw <> 0 -> narrow (min_int fw fs) /\ narrow (max_int fw fs))
    by (intros N0; destruct (admitted_cases _ _ Okf) as [[E _]|Mf]; [contradiction|]; pose proof (machine_value_bounds fw fs Mf); unfold narrow; lia).

Ltac conversion_ranges fw fs i Fi S1 ex rx kx Hx Rfx Kfx :=
  (* The range of the source, for a value that keeps within it. *)
  lazymatch goal with
    | Kr : index_in _ _ = true |- _ => range_kept (min_int fw fs, max_int fw fs); equated i Fi (with_range S1 i (min_int fw fs, max_int fw fs)) ex rx kx Hx Rfx Kfx
    | Kr : index_in _ _ = false |- _ => rewrite ?(wide_wrap (min_int fw fs)), ?(wide_wrap (max_int fw fs)), ?(convert_wide (min_int fw fs)), ?(convert_wide (max_int fw fs)) by (unfold fits_wide; lia);
        range_new (min_int fw fs, max_int fw fs); equated i Fi (with_range S1 i (min_int fw fs, max_int fw fs)) ex rx kx Hx Rfx Kfx
    | |- _ => idtac end;
  lazymatch goal with Kr : index_in _ _ = _ |- _ => called | |- _ => idtac end;
  lazymatch goal with Kr : index_in _ _ = _ |- _ =>
      try solve [raised]; try solve [value_run; errs];
      try solve [concluded; first [apply converted_lifted; assumption | apply converted_within; first [assumption | lia]]]
    | |- _ => idtac end.

Ltac conversion_modulus w Ww :=
  assert (Pw : (2 <= 2 ^ Z.of_nat w <= 18446744073709551616)%Z)
    by (destruct Ww; split; [change 2%Z with (2 ^ 1)%Z at 1 | change 18446744073709551616%Z with (2 ^ 64)%Z]; apply Z.pow_le_mono_r; lia).

Ltac conversion_variable S1 w s x ex Fw :=
  assert (Fk : fits_index (List.length (svars S1))) by (unfold fits_index; numerals; lia);
  remember (mkV RWrap w s (Prim OConvert w s [x]) ex) as v0 eqn:Ev0;
  assert (Fv0 : avar_fits v0) by (subst v0; split; [exact Fw | cbn [aterm term_fits every List.length]; split; [exact Fw | split; [vm_compute; reflexivity | tauto]]]).

Ltac conversion_rows v0 vars1 S1 Nv Fk rx w Ir Bx Hx Rfx :=
  pushed v0;
  assert (Cv : convert (KU 32) (Z.of_nat (List.length vars1)) = Z.of_nat (List.length (svars S1))) by (rewrite Nv; apply convert_index; exact Fk);
  rewrite ?Cv; remember (List.length (svars S1)) as k eqn:Ek;
  destruct (rows_beyond rx k (- modulus w) Ir Bx) as (Bk & Hk & _);
  pose proof (same_plus _ _ _ k (- modulus w) Hx Bx) as X1;
  assert (Fm2 : fits_wide (- modulus w)) by (unfold modulus, fits_wide; lia);
  assert (Rf2 : rows_fit (rx ++ [(k, (- modulus w)%Z)])) by (apply every_app; [exact Rfx | split; [exact Fk | exact Fm2]]);
  define_run; try solve [raised]; try solve [numerals; lia]; fold_rows;
  do 2 (loop_run; rewrite ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; cbv iota); loop_run; try solve [raised];
  change (- 2 ^ Z.of_nat w)%Z with (- modulus w)%Z; rewrite ?(convert_wide _ Fm2), ?(wide_wrap (- modulus w)) by exact Fm2; rewrite ?insert_terms, ?insert_last.

Ltac conversion_term Fi Cv Fk Bk Hk w Fm2 currentN CONT :=
  repeat (apply NativeCxxOrder.wp_steady_here;
    [cbn [memory]; rewrite ?(convert_index _ Fi), ?Cv, ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; reflexivity |
     cbv beta iota; loop_run; rewrite ?(convert_index _ Fi), ?Cv, ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; cbv iota]);
  value_run;
  try solve [raised];
  do 2 (rewrite ?Cv; loop_run; rewrite ?Cv, ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; cbv iota);
  loop_run;
  try solve [raised];
  change (- 2 ^ Z.of_nat w)%Z with (- modulus w)%Z; rewrite ?(convert_wide _ Fm2), ?(wide_wrap (- modulus w)) by exact Fm2; rewrite ?insert_terms, ?insert_last;
  clearbody currentN; clear CONT.

Ltac conversion_result i Fi ex k w rx kx X1 Rf2 Kfx v0 :=
  lazymatch goal with Kn : builder_at _ _ _ _ _ _ ?S2 |- _ => equated i Fi S2 (eplus ex k (- modulus w)) (rx ++ [(k, (- modulus w)%Z)])%list kx X1 Rf2 Kfx end;
  called;
  try solve [raised];
  try solve [value_run; errs];
  concluded; subst v0 k; apply converted_wrapped; [assumption | first [left; assumption | right; lia]].
