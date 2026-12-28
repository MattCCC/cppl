(* Builder::define_conversion: the value of a conversion, from its operand's. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Typing NativeTypeAdmission Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearMembers NativeKernelLinearVariable
  NativeKernelLinearStatic NativeKernelLinearWrap NativeKernelLinearSteps.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

(* A number given to a member by value. *)
Lemma member_number : forall ds L G refuse N n c0 r St t good a i (f : place -> exec rv),
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (V_index i) -> fits_index i ->
  (forall M m p, below m M -> c0 < m -> n <= m -> away c0 N M -> builder_at M c0 ds L G r St -> root p <> c0 -> fetch M p = Some (V_index i) ->
     wp (f p) (ends_well ds L G M m c0 r t good) (ends_badly M m c0 r) (State M m)) ->
  wp (v <- into refuse kernel_layout (RInt (KU 32)) a ; with_cell v f) (ends_well ds L G N n c0 r t good) (ends_badly N n c0 r) (State N n).
Proof.
  intros ds L G refuse N n c0 r St t good a i f B C0 BA A Fi H.
  assert (W : wp (f (at_cell n)) (popping n (ends_well ds L G N n c0 r t good)) (popping n (ends_badly N n c0 r)) (State ((n, Cell 0 (V_index i)) :: N) (S n))).
  { eapply wp_mono.
    + apply (H ((n, Cell 0 (V_index i)) :: N) (S n) (at_cell n)); [apply below_cons; [eapply below_later; [exact B | lia] | lia] | lia | lia
        | eapply away_cons; [exact B | lia] | | cbn [root at_cell]; lia | unfold at_cell; rewrite fetch_here; reflexivity].
      eapply builder_at_extends; [exact BA | apply (extends_cons N N n _ n); [apply extends_refl | exact B | lia]].
    + intros u x W. exact (popped_well ds L G N n c0 r t good n _ (S n) u x C0 ltac:(lia) W).
    + intros u x W. exact (popped_badly N n c0 r n _ (S n) u x C0 ltac:(lia) W). }
  destruct a as [va|p|p]; cbn [gives] in A; [subst va | | destruct A].
  - unfold into, obtain. go. rewrite Z.mod_small by (unfold fits_index in Fi; numerals; lia). unfold wp in *. exact W.
  - unfold into, obtain. go. rewrite Z.mod_small by (unfold fits_index in Fi; numerals; lia). unfold wp in *. exact W.
Qed.

Lemma inlined_term_primitive : inlined ltac:(function_number "kernel/include/cppl/kernel/term.hpp" "Term::primitive" 0).
Proof. constructor. Qed.
#[local] Hint Resolve inlined_term_primitive : inlined_functions.

(* What define_conversion makes of the operand's value. *)
Definition converted (S1 : Linear.state) (i w : nat) (s : bool) (a : term) (fw : nat) (fs : bool) (op : Linear.expr) : Linear.state :=
  let wrapped := equal (with_var S1 (mkV RWrap w s (Prim OConvert w s [a]) op)) (evar i) (eplus op (List.length (svars S1)) (- modulus w)) in
  let within := equal (with_range S1 i (min_int fw fs, max_int fw fs)) (evar i) op in
  match fw, w with
  | O, O => equal S1 (evar i) op
  | O, Datatypes.S _ => wrapped
  | Datatypes.S _, O => within
  | Datatypes.S _, Datatypes.S _ => if ((min_int w s <=? min_int fw fs) && (max_int fw fs <=? max_int w s))%Z then within else wrapped
  end.
Lemma conversion_model : forall sig body G nf l St i w s a fw fs S1 op, type_of sig G a = Some (TInt fw fs) ->
  Linear.value sig body G nf l St a fw fs = Some (S1, op) ->
  Linear.define_conversion sig body G nf (S l) St i w s a = Some (converted S1 i w s a fw fs op).
Proof.
  intros sig body G nf l St i w s a fw fs S1 op T V.
  change (Linear.define_conversion sig body G nf (S l) St i w s a) with
    (match type_of sig G a with
     | Some (TInt fw fs) => match Linear.value sig body G nf l St a fw fs with
         | Some (S1, op) =>
             let j := List.length (svars S1) in
             let wrapped := Some (equal (with_var S1 (mkV RWrap w s (Prim OConvert w s [a]) op)) (evar i) (eplus op j (- modulus w))) in
             match fw, w with
             | O, O => Some (equal S1 (evar i) op)
             | O, Datatypes.S _ => wrapped
             | Datatypes.S _, O => Some (equal (with_range S1 i (min_int fw fs, max_int fw fs)) (evar i) op)
             | Datatypes.S _, Datatypes.S _ => if ((min_int w s <=? min_int fw fs) && (max_int fw fs <=? max_int w s))%Z then
                   Some (equal (with_range S1 i (min_int fw fs, max_int fw fs)) (evar i) op) else wrapped
             end
         | None => None end
     | _ => None end).
  rewrite T, V. cbv zeta. unfold converted. cbv zeta. destruct fw, w; try reflexivity. destruct (_ && _); reflexivity.
Qed.

Lemma converted_exact : forall S1 i w s a fw fs op, fw = 0 -> w = 0 -> converted S1 i w s a fw fs op = equal S1 (evar i) op.
Proof. intros S1 i w s a fw fs op -> ->. reflexivity. Qed.
Lemma converted_lifted : forall S1 i w s a fw fs op, fw <> 0 -> w = 0 ->
  converted S1 i w s a fw fs op = equal (with_range S1 i (min_int fw fs, max_int fw fs)) (evar i) op.
Proof. intros S1 i w s a [|fw] fs op N ->; [congruence | reflexivity]. Qed.
Lemma converted_within : forall S1 i w s a fw fs op, fw <> 0 -> w <> 0 -> (min_int w s <= min_int fw fs)%Z -> (max_int fw fs <= max_int w s)%Z ->
  converted S1 i w s a fw fs op = equal (with_range S1 i (min_int fw fs, max_int fw fs)) (evar i) op.
Proof.
  intros S1 i [|w] s a [|fw] fs op N1 N2 H1 H2; try congruence. unfold converted. cbv zeta.
  rewrite (proj2 (Z.leb_le _ _) H1), (proj2 (Z.leb_le _ _) H2). reflexivity.
Qed.
Lemma converted_wrapped : forall S1 i w s a fw fs op, w <> 0 ->
  fw = 0 \/ (min_int fw fs < min_int w s)%Z \/ (max_int w s < max_int fw fs)%Z ->
  converted S1 i w s a fw fs op =
  equal (with_var S1 (mkV RWrap w s (Prim OConvert w s [a]) op)) (evar i) (eplus op (List.length (svars S1)) (- modulus w)).
Proof.
  intros S1 i [|w] s a fw fs op N H; [congruence|]. destruct fw as [|fw]; [reflexivity|]. unfold converted. cbv zeta.
  destruct (Z.leb_spec (min_int (S w) s) (min_int (S fw) fs)), (Z.leb_spec (max_int (S fw) fs) (max_int (S w) s)); cbn [andb]; try reflexivity. lia.
Qed.

(* type_of, as the Builder calls it: in its context and under its binders. *)
Lemma type_supplied : forall refuse ds L G M n c0 r St g pc pl lv r2 vars St2 vt xt dt rt a t view, type_of_refines ->
  below n M -> builder_at M c0 ds L G r St -> lookup c0 M = Some (Cell g (enc_builder pc pl lv r2 vars St2 vt xt dt rt)) ->
  gives M view lv -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse (context_function "type_of" 0) [RLoc pc; view; a; RLoc pl]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\ type_of (signature_of ds) G t = Some T)) only_allocation.
Proof.
  intros refuse ds L G M n c0 r St g pc pl lv r2 vars St2 vt xt dt rt a t view Tk B BA Lk' Ready A Ft.
  destruct BA as (g' & b & pc' & pl' & lv' & rv & q & first & tq & before & after & Lk & Bo & Rc & Fc & Cf & Rl & Fl & Lf & Elv & Rq & Lb & Fq & Gs & Gf).
  destruct Bo as (hints & vt' & xt' & dt' & rt' & _ & -> & _). rewrite Lk in Lk'. injection Lk' as ? ? ? ? ? ? ? ? ? ? ? ?. subst pc' pl'.
  eapply pure_weaken; [eapply (Tk refuse _ _ _ _ ds G (native_of_term t) L M n B);
    [split; [exact Cf | exists rv; exact Fc] | | exact A | apply (proj2 (term_fits_iff _)); exact Ft | split; [exact Lf | exact Fl]] | | intros e He; exact He].
  - split; [exact Gs | split; [exact Gf | right]]. exists q, first, tq, before, after. rewrite length_map, length_rev.
    split; [subst; exact Ready | split; [exact Lb | exact Fq]].
  - intros res [(T & -> & Tf & u & Eu & ET) | He]; [left | right; exact He]. exists T. split; [reflexivity | split; [exact Tf|]].
    rewrite term_of_encoded in Eu. injection Eu as ->. exact ET.
Qed.

Lemma type_at : forall refuse ds L G M n c0 r St g pc pl lv r2 vars St2 vt xt dt rt a t, type_of_refines ->
  below n M -> builder_at M c0 ds L G r St -> lookup c0 M = Some (Cell g (enc_builder pc pl lv r2 vars St2 vt xt dt rt)) ->
  gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse (context_function "type_of" 0) [RLoc pc; RLoc (member (at_cell c0) F_locals_); a; RLoc pl]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\ type_of (signature_of ds) G t = Some T)) only_allocation.
Proof.
  intros * Tk B BA Lk A Ft.
  eapply type_supplied; [exact Tk|exact B|exact BA|exact Lk| |exact A|exact Ft].
  cbn [gives]. eapply fetch_member; [eapply fetch_cell; exact Lk|reflexivity].
Qed.

Lemma builder_span : forall ds L G c0 M r St g pc pl lv r2 vars St2 vt xt dt rt,
  builder_at M c0 ds L G r St -> lookup c0 M = Some (Cell g (enc_builder pc pl lv r2 vars St2 vt xt dt rt)) ->
  exists q first, lv = VSpan q first (List.length G).
Proof.
  intros * (g' & b & pc' & pl' & lv' & rv & q & first & tq & before & after & Lk & Bo & Rc & Fc & Cf & Rl & Fl & Lf & Elv & _) Lk'.
  destruct Bo as (hints & vt' & xt' & dt' & rt' & _ & -> & _).
  rewrite Lk in Lk'. injection Lk' as ? ? ? ? ? ? ? ? ? ? ? ?. subst. now exists q, first.
Qed.

#[local] Opaque min_int max_int.
Section Conversion_of.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : NativeCxxPlatform.platform).
Hypothesis type_ok : type_of_refines.

Lemma conversion_level : forall r, beneath (value_at_level ds L G refuse) r -> conversion_at_level ds L G refuse r.
Proof using type_ok.
  intros r Vok N n c0 St a i b w s x B C0 BA A Ap Fi Li Bb Abb Ok Fx.
  change (wp (kernel refuse (here "Builder::define_conversion" 0) (RLoc (at_cell c0) :: [a; b]))
    (ends_well ds L G N n c0 r RUnit (fun v St' =>
      v = VUnit /\ eventually (fun l => Linear.define_conversion (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St i w s x) St'))
    (ends_badly N n c0 r) (State N n)).
  enter. unfold located. cbv beta iota.
  eapply (member_number ds L G refuse); [exact B | exact C0 | exact BA | exact A | exact Fi |].
  intros M1 m1 p1 B1 C1 L1 W1 BA1 R1 F1.
  eapply (member_reference ds L G refuse); [exact B1 | exact C1 | exact BA1 | exact (gives_away _ _ _ _ _ W1 Abb Bb) | exact Abb | reflexivity | reflexivity |].
  intros M2 m2 p2 B2 C2 L2 W2 BA2 R2 F2. apply W2 in F1; [|exact R1]. clear M1 m1 B1 C1 L1 W1 W2 BA1 L2 a b A Ap Bb Abb BA N n B C0.
  eapply (member_scope ds L G refuse); [reflexivity | exact B2 | exact C2 | exact BA2 | apply refuses_text |].
  intros r' M0 M m p Er Mv B0 C0 Lm W BA. specialize (Vok r' Er). subst r. apply W in F1; [|exact R1]. apply W in F2; [|exact R2].
  clear M2 m2 B2 C2 BA2 Lm W.
  destruct (builder_at_parts ds L G _ _ _ _ BA) as (g & pc & pl & lv & hints & vt & xt & dt & rt & Lk & Ps & Kb).
  pose proof Ps as (Hl & Vt & Xt & Dt & Rt & SF & TF & HF & Fb).
  pose proof (int_ty_ok_width w s Ok) as Fw.
  unfold enc_builder, enc_system in Lk.
  remember (enc_vars (svars St) hints) as vars eqn:Ev.
  remember (returns_well ds L G M0 m c0 r' RUnit (fun v St' =>
      v = VUnit /\ eventually (fun l => Linear.define_conversion (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St i w s x) St')) as QQ eqn:HQ.
  remember (ends_badly M0 m c0 r') as EE eqn:HE.
  destruct (builder_span _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BA Lk) as (sp & first & ->).
  unfold enc_prim in F2. builder_run. all: try solve [raised].
  all: try solve [exfalso; cbn in D; lia].
  eapply wp_pure; [eapply (type_supplied refuse ds L G _ _ c0 r' St _ _ _ _ _ _ _ _ _ _ _ _ x _ type_ok);
    [below_tac | exact BA | exact Lk | reflexivity | cbn [gives]; own_fetch | exact Fx] | result_tac; shapes | intros; raised].
  destruct Y as [(T & -> & (Tf & ET)) | (u & -> & Ce)]; [|opened; builder_run; first [errs | raised]].
  destruct T as [fw fs | ? | ? | ?]; cbn [enc_ty] in *.
  all: builder_run.
  all: eapply wp_pure; [eapply is_integer_spec; [below_tac | cbn [gives]; unfold enc_ty; own_fetch | apply (proj2 (ty_fits_iff _)); exact Tf] | result_tac; shapes | cbv beta; intros ? ? ? []].
  all: cbn [encode_native_type form Nat.eqb].
  all: builder_run.
  all: try solve [first [errs | raised]].
  lazymatch goal with |- wp (kernel _ _ (RLoc _ :: nil)) _ _ ?st =>
    eapply wp_pure; [eapply (integer_type_spec refuse _ fw (sign_number fs) (memory st) (memory st));
      [cbn [memory]; unfold enc_ty; own_fetch | apply extends_refl | cbn [memory]; below_tac] | result_tac; shapes | intros; raised] end.
  builder_run. all: try solve [raised].
  2: { exfalso. match goal with H : context [List.length (map enc_of_term [x])] |- _ =>
         cbn in H; solve [lia] end. }
  assert (Ffw : fits_width fw) by (cbn [ty_fits] in Tf; tauto).
  eapply (wp_member ds L G); [eapply (Vok _ _ c0 _ _ x _ fw fs);
    [below_tac | lia | builder_here | cbn [gives]; own_fetch | part_apart | exact Fx | cbn [gives]; own_fetch | part_apart | exact Ffw] | | |].
  all: called.
  all: try solve [raised].
  2: solve [builder_run; first [errs | raised]].
  match goal with H : value_good _ _ _ _ _ _ _ _ _ |- _ => destruct H as (Okf & rx & kx & ex & -> & Hx & Rfx & Kfx & Vx) end.
  match goal with H : builder_at _ c0 _ _ _ _ ?S9 |- _ => rename S9 into S1, H into BA1 end.
  clear Kb Ps Vt Xt Dt Rt TF HF Hl F F0 F3 Ev.
  destruct (builder_at_parts ds L G _ _ _ _ BA1) as (g1 & pc1 & pl1 & lv1 & hints1 & vt1 & xt1 & dt1 & rt1 & Lk1 & Ps1 & Kb1).
  pose proof Ps1 as (Hl1 & _ & _ & _ & Rt1 & SF1 & _ & _ & _).
  unfold enc_builder, enc_system in Lk1. remember (enc_vars (svars S1) hints1) as vars1 eqn:Ev1.
  assert (Nv : List.length vars1 = List.length (svars S1)) by (subst vars1; apply enc_vars_length; exact Hl1).
  assert (Bv : (Z.of_nat (List.length vars1) <= 4294967296)%Z) by (rewrite Nv; exact (proj1 SF1)).
  destruct Vx as (l0 & Vx).
  destruct (proj1 (translation_keeps (signature_of ds) (body_of ds) G (S (max_term_depth L)) l0) _ _ _ _ _ _ (Vx l0 (le_n l0)) ltac:(apply SF)) as (_ & Gr & D1 & _).
  pose proof (same_bounded _ _ _ _ Hx (proj1 D1)) as Bx. pose proof (grows_length _ _ Gr) as Li1.
  assert (V1 : forall l, l0 <= l -> Linear.define_conversion (signature_of ds) (body_of ds) G (S (max_term_depth L)) (S l) St i w s x =
      Some (converted S1 i w s x fw fs ex)) by (intros l Hl'; apply conversion_model; [exact ET | apply Vx; exact Hl']).
  pose proof (proj1 Hx) as Ir.
  Optimize Proof.
  destruct (type_kind _ _ Okf) as [(Wf & Sf & Uf & Kf)|(Wf & Zf & Uf & Kf)], (type_kind _ _ Ok) as [(Ww & Sw & Uw & Kw)|(Ww & Zw & Uw & Kw)].
  all: try (pose proof (machine_value_bounds fw fs Wf) as (Bf1 & Bf2)); try (pose proof (machine_value_bounds w s Ww) as (Bw1 & Bw2)).
  all: do 2 (define_run; rewrite ?(convert_index i Fi), ?(index_mod i Fi)).
  all: try solve [raised]. all: try solve [errs]. all: try solve [numerals; lia].
  all: assert (Rn : fw <> 0 -> narrow (min_int fw fs) /\ narrow (max_int fw fs))
    by (intros N0; destruct (admitted_cases _ _ Okf) as [[E _]|Mf]; [contradiction|]; pose proof (machine_value_bounds fw fs Mf); unfold narrow; lia).
  (* The operand's value itself. *)
  Ltac concluded := lazymatch goal with V1 : forall l, _ -> _ = _ |- returns_well _ _ _ _ _ _ _ _ _ _ _ => idtac | V1 : forall l, ?l0 <= l -> _ = Some _ |- _ =>
    value_run; returned; split; [reflexivity|]; exists (S l0); intros [|l'] Hl'; [lia|]; rewrite V1 by lia; f_equal end.
  Ltac equated i Fi S2 op rows k X Rf Fk := lazymatch goal with BB : builder_at _ ?c0 ?ds ?L ?G ?r _ |- _ =>
    eapply (wp_member ds L G); [eapply (equal_at ds L G _ _ c0 r S2 _ _ (evar i) op);
      [below_tac | lia | builder_here
      | exists [(i, 1%Z)], 0%Z; split; [cbn [gives]; own_fetch|]; split; [part_apart|]; split; [apply same_equiv, evar_same | split; [apply evar_rows_fit; exact Fi | unfold fits_wide; lia]]
      | exists rows, k; split; [cbn [gives]; own_fetch|]; split; [part_apart|]; split; [apply same_equiv; exact X | split; [exact Rf | exact Fk]]] | | |] end.
  { equated i Fi S1 ex rx kx Hx Rfx Kfx.
    all: called. all: try solve [raised]. 2: solve [value_run; first [errs | raised]].
    concluded. apply converted_exact; assumption. }
  (* The range of the source, for a value that keeps within it. *)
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
  all: lazymatch goal with
    | Kr : index_in _ _ = true |- _ => range_kept (min_int fw fs, max_int fw fs); equated i Fi (with_range S1 i (min_int fw fs, max_int fw fs)) ex rx kx Hx Rfx Kfx
    | Kr : index_in _ _ = false |- _ => rewrite ?(wide_wrap (min_int fw fs)), ?(wide_wrap (max_int fw fs)), ?(convert_wide (min_int fw fs)), ?(convert_wide (max_int fw fs)) by (unfold fits_wide; lia);
        range_new (min_int fw fs, max_int fw fs); equated i Fi (with_range S1 i (min_int fw fs, max_int fw fs)) ex rx kx Hx Rfx Kfx
    | |- _ => idtac end.
  all: lazymatch goal with Kr : index_in _ _ = _ |- _ => called | |- _ => idtac end.
  all: lazymatch goal with Kr : index_in _ _ = _ |- _ =>
      try solve [raised]; try solve [value_run; errs];
      try solve [concluded; first [apply converted_lifted; assumption | apply converted_within; first [assumption | lia]]]
    | |- _ => idtac end.
  (* Otherwise a new variable counts the multiples of the modulus. *)
  all: assert (Pw : (2 <= 2 ^ Z.of_nat w <= 18446744073709551616)%Z)
    by (destruct Ww; split; [change 2%Z with (2 ^ 1)%Z at 1 | change 18446744073709551616%Z with (2 ^ 64)%Z]; apply Z.pow_le_mono_r; lia).
  Ltac floored w x := let Q := fresh "Q" in let Q' := fresh "Q'" in
    assert (Q := quotient_small x (2 ^ Z.of_nat w) ltac:(unfold fits_wide; lia) ltac:(lia)); destruct Q as [Q Q'];
    eapply wp_pure; [eapply (floor_divide_spec _ _ _ x (2 ^ Z.of_nat w));
      [below_tac | cbn [gives]; rewrite ?(wide_wrap x) by (unfold fits_wide; lia); reflexivity
      | cbn [gives]; rewrite ?(wide_wrap (2 ^ Z.of_nat w)) by (unfold fits_wide; lia); reflexivity
      | unfold fits_wide; lia | unfold fits_wide; lia | lia | unfold fits_wide; lia | unfold fits_wide; lia]
      | result_tac; shapes | intros; raised].
  Optimize Proof. Optimize Heap.
  2, 3: floored w (max_int w s - min_int fw fs)%Z; define_run; try solve [raised]; try solve [numerals; lia].
  Optimize Proof.
  2, 3: floored w (max_int fw fs - min_int w s)%Z; define_run; try solve [raised]; try solve [errs]; try solve [numerals; lia].
  all: try solve [raised]. all: try solve [errs].
  all: assert (Fk : fits_index (List.length (svars S1))) by (unfold fits_index; numerals; lia).
  all: remember (mkV RWrap w s (Prim OConvert w s [x]) ex) as v0 eqn:Ev0.
  all: assert (Fv0 : avar_fits v0) by (subst v0; split; [exact Fw | cbn [aterm term_fits every List.length]; split; [exact Fw | split; [vm_compute; reflexivity | tauto]]]).
  Ltac pushed v0 := lazymatch goal with Ps1 : builder_parts _ ?S1 ?hints1 _ _ _ _, Fv : avar_fits v0, Hl1 : List.length ?hints1 = List.length (svars ?S1), Ev1 : _ = enc_vars (svars ?S1) ?hints1,
      Kb1 : forall _ _ _ _ _ _ _ _, _ -> _, BA1 : builder_at ?N ?c0 ?ds ?L ?G ?r ?S1 |- context [update ?c0 (Cell ?g2 ?cont) ?N] =>
    lazymatch cont with context [[(134%positive, VInt (KI 128) ?lo); (135%positive, VInt (KI 128) ?hi)]] =>
      let P1 := fresh "P1" in let P3 := fresh "P3" in let CONT := fresh "CONT" in
      assert (P1 := parts_var _ _ _ _ _ _ _ v0 (lo, hi) Ps1 Fv ltac:(subst v0; assumption) ltac:(hint_fit) ltac:(numerals; lia));
      set (CONT := cont);
      assert (Kn : builder_at (update c0 (Cell g2 CONT) N) c0 ds L G r (with_var S1 v0)) by
        (assert (P3 := Kb1 g2 _ _ _ _ _ _ _ P1); rewrite (enc_vars_snoc S1 hints1 v0 _ Hl1), <- Ev1 in P3; subst v0; exact P3);
      clear P1 BA1 Kb1 Ps1; keep_state end end.
  Optimize Proof.
  all: pushed v0.
  all: assert (Cv : convert (KU 32) (Z.of_nat (List.length vars1)) = Z.of_nat (List.length (svars S1))) by (rewrite Nv; apply convert_index; exact Fk).
  all: rewrite ?Cv; remember (List.length (svars S1)) as k eqn:Ek.
  all: destruct (rows_beyond rx k (- modulus w) Ir Bx) as (Bk & Hk & _).
  all: pose proof (same_plus _ _ _ k (- modulus w) Hx Bx) as X1.
  all: assert (Fm2 : fits_wide (- modulus w)) by (unfold modulus, fits_wide; lia).
  all: assert (Rf2 : rows_fit (rx ++ [(k, (- modulus w)%Z)])) by (apply every_app; [exact Rfx | split; [exact Fk | exact Fm2]]).
  all: define_run; try solve [raised]; try solve [numerals; lia]; fold_rows.
  all: do 2 (loop_run; rewrite ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; cbv iota); loop_run; try solve [raised].
  all: change (- 2 ^ Z.of_nat w)%Z with (- modulus w)%Z; rewrite ?(convert_wide _ Fm2), ?(wide_wrap (- modulus w)) by exact Fm2; rewrite ?insert_terms, ?insert_last.
  Optimize Proof.
  all: repeat (first [apply NativeCxxOrder.wp_steady_here;
      [cbn [memory]; rewrite ?(convert_index _ Fi), ?Cv, ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; reflexivity | idtac]
    | moved_by ltac:(cbn [memory]; rewrite ?(convert_index _ Fi), ?Cv, ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; reflexivity)];
     cbv beta iota; loop_run; rewrite ?(convert_index _ Fi), ?Cv, ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; cbv iota).
  all: value_run. all: try solve [raised].
  all: do 2 (rewrite ?Cv; loop_run; rewrite ?Cv, ?(convert_index _ Fk), ?(index_mod _ Fk), ?Bk, ?Hk; cbn [fst snd]; cbv iota).
  all: loop_run. all: try solve [raised].
  all: change (- 2 ^ Z.of_nat w)%Z with (- modulus w)%Z; rewrite ?(convert_wide _ Fm2), ?(wide_wrap (- modulus w)) by exact Fm2; rewrite ?insert_terms, ?insert_last.
  all: clearbody currentN; clear CONT.
  Optimize Proof.
  all: lazymatch goal with Kn : builder_at _ _ _ _ _ _ ?S2 |- _ => equated i Fi S2 (eplus ex k (- modulus w)) (rx ++ [(k, (- modulus w)%Z)])%list kx X1 Rf2 Kfx end.
  all: called. all: try solve [raised]. all: try solve [value_run; errs].
  all: concluded; subst v0 k; apply converted_wrapped; [assumption | first [left; assumption | right; lia]].
Qed.
End Conversion_of.
