(* The translation of kernel/src/linear.cpp: fact, refuted, take and arithmetic_system. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearConstraints
  NativeKernelLinearTranslation NativeKernelLinearMembers NativeKernelLiteral.
From CppL Require Import NativeKernelBuilderTargets NativeKernelFactTargets.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

(* Type::integer_type of a type inside an object the caller made. *)
Ltac integer_here := lazymatch goal with |- wp (kernel _ _ (RLoc _ :: nil)) _ _ ?s =>
  eapply wp_pure; [eapply (integer_of_type_spec _ _ _ _ (memory s) (memory s)); [cbn [List.app memory]; rewrite ?enc_prop_eq; fetch_tac | apply extends_refl | cbn [memory]; below_tac]
                  | result_tac; shapes | cbv beta; intros; try match goal with H : nothing _ |- _ => destruct H end] end.
(* Integer types written out, folded back for the comparison of types. *)
Ltac fold_ints := match goal with |- context [VObj ?c [(?f1, VInt (KU 16) ?w); (?f2, VEnum ?e ?s)]] =>
  let w' := lazymatch w with Z.of_nat ?v => v | _ => eval compute in (Z.to_nat w) end in
  let s' := lazymatch s with Z.of_nat ?v => v | _ => eval compute in (Z.to_nat s) end in
  progress change (VObj c [(f1, VInt (KU 16) w); (f2, VEnum e s)]) with (enc_int w' s') end.

Lemma match_not_lit : forall A u (f : nat -> bool -> Z -> A) g, (forall w s v, u <> Lit w s v) ->
  match u with Lit w s v => f w s v | _ => g end = g.
Proof. intros A u f g H. destruct u; try reflexivity. exfalso. eapply H. reflexivity. Qed.
Ltac literal_case u := let w := fresh "w" in let s := fresh "s" in let v := fresh "v" in let i := fresh "i" in
  let x := fresh "x" in let E := fresh "E" in let H := fresh "H" in let M := fresh "Mt" in
  destruct (term_literal_cases u) as [(w & s & v & ->) | ((i & x & E & H) & M)];
  [rewrite ?enc_term_lit in * | rewrite ?E in *].

(* The end of a member: the Builder the last call left, and the model's state. *)
Ltac pop_builder := repeat match goal with Hb : builder_at ((?a, _) :: _) ?c0 _ _ _ _ _ |- _ => apply builder_at_pop in Hb; [|lia] end;
  cbn [memory next] in *; rewrite ?update_update in *.
Ltac good_end := pop_builder;
  match goal with Hg : ?v = VUnit /\ _ |- _ => let Hev := fresh "Hev" in destruct Hg as [-> Hev] end;
  eexists; split; [reflexivity|]; split; [lia|]; left; do 2 eexists; split; [reflexivity|];
  split; [eassumption|]; split; [reflexivity|].
Ltac alloc_end := unchanged.
(* The model's fact or refuted at a fuel: the normal forms as the kernel found them. *)
Ltac model_forms := cbv zeta; repeat match goal with E : _ = norm _ _ _ _ |- context [norm _ _ _ _] => progress rewrite <- E end;
  cbn [Nat.eqb andb negb];
  repeat (erewrite match_not_lit by eassumption); cbv iota beta.
Ltac eventual_truth := match goal with Hev : eventually (fun l => Linear.truth _ _ _ _ l _ _ _) _ |- eventually _ _ =>
  let l0 := fresh "l0" in let H0 := fresh "H0" in let l' := fresh "l'" in let Hl := fresh "Hl" in
  destruct Hev as [l0 H0]; exists l0; intros l' Hl; unfold Linear.fact, Linear.refuted; model_forms; exact (H0 l' Hl) end.
Ltac eventual_general := match goal with
  E1 : eventually (fun l => Linear.value _ _ _ _ l _ _ _ _) (?S1, _), E2 : eventually (fun l => Linear.value _ _ _ _ l ?S1 _ _ _) _ |- eventually _ _ =>
  let l1 := fresh "l1" in let H1 := fresh "H1" in let l2 := fresh "l2" in let H2 := fresh "H2" in
  let l' := fresh "l'" in let Hl := fresh "Hl" in
  destruct E1 as [l1 H1]; destruct E2 as [l2 H2]; exists (Nat.max l1 l2); intros l' Hl; unfold Linear.fact, Linear.refuted;
  cbv zeta; rewrite (H1 l') by lia; rewrite (H2 l') by lia; try match goal with Hb : (_ && _)%bool = false |- _ => rewrite Hb end; model_forms; first [subst; reflexivity | reflexivity] end.
Ltac error_end := failed.

(* A load through a result the step tactic leaves as an extended place. *)
Ltac load_extended := lazymatch goal with |- wp (load (member (extend _ _ _) _)) _ _ _ =>
  eapply wp_load; [cbn [memory]; unfold extend, at_cell; cbn [root version path List.app is_dynamic]; fetch_tac | reflexivity | cbv beta] end.
Ltac not_literal := match goal with Hh : has_type ?t ?x = false |- wp (if has_type ?t ?x then _ else _) _ _ _ => rewrite Hh end.
Ltac wide_literal := lazymatch goal with |- (_ <= ?v <= _)%Z =>
  match goal with Hf : term_fits (Lit _ _ v) |- _ => destruct Hf as [_ Hf]; unfold fits_wide in Hf; lia end end.
Ltac part_extended := lazymatch goal with |- wp (part (member (extend _ _ _) _) _) _ _ _ =>
  unfold member, extend, at_cell; cbn [root version path List.app is_dynamic]; part_below end.
Ltac open_error := match goal with Hc : core_error _ |- _ =>
  let k := fresh "k" in let s := fresh "s" in let Hk := fresh "Hk" in destruct Hc as (k & s & Hk & ->) end.
Ltac run := repeat progress (go; try load_extended; try part_below; try part_extended; try not_literal; try open_error).

(* Builder::normal and Builder::value, by their specifications. *)
Ltac normal_call normal_ok := lazymatch goal with |- wp (kernel _ _ (RLoc (at_cell ?c0) :: _ :: nil)) _ _ ?s =>
  eapply wp_pure; [eapply (normal_at _ _ _ (memory s) (next s) c0); [exact normal_ok | cbn [memory next]; below_tac | cbn [next]; lia
      | cbn [memory]; builder_here | cbn [memory List.app]; gives_arg | assumption]
    | let n := fresh "n" in let u := fresh "u" in let L := fresh "L" in let Y := fresh "Y" in intros n u L Y; cbv beta in Y
    | cbv beta; intros ] end.
Ltac apart_deep := cbn [apart]; unfold member, extend, at_cell in *; cbn [root version path List.app is_dynamic] in *;
  first [exact Logic.I | assumption | lia | congruence].
Ltac builder_pushed := match goal with H : builder_at ?M ?c0 _ _ _ _ _ |- builder_at ((?a, _) :: ?M) ?c0 _ _ _ _ _ =>
  let Bm := fresh "Bm" in
  assert (Bm : below a M) by (repeat (apply below_cons; [|lia]); repeat apply below_update;
                              first [below_tac | eapply below_later; [eassumption | lia]]);
  eapply builder_at_extends; [exact H | apply (extends_cons _ _ _ _ a); [apply extends_refl | exact Bm | lia]] end.
(* A member of the caller's object, read past the cells above it and the Builder's update. *)
Ltac operand_away := lazymatch goal with Lk : lookup ?c0 ?N = Some _ |- gives _ (RLoc (member ?q _)) _ =>
  cbn [gives]; eapply fetch_member;
  [repeat rewrite fetch_there by (cbn [root]; lia); rewrite (fetch_update_away _ _ _ _ N Lk) by assumption; eassumption
  | step_get_tac] end.
Ltac side := first [below_tac | lia | builder_here | builder_pushed | operand_away | expression_here | gives_arg | apart_deep | unfold fits_wide; lia | assumption].

Ltac expression_side := unfold expression_at; do 2 eexists; split; [gives_arg|]; split; [apart_deep|];
  split; [apply same_equiv; eassumption | split; eassumption].
Ltac open_value := unfold value_good in *; try match goal with Hg : int_ty_ok _ _ = true /\ exists rows k e, _ |- _ => let Ok := fresh "Okv" in destruct Hg as [Ok Hg] end;
  match goal with Hg : exists rows k e, ?v = enc_expression rows k /\ _ |- _ =>
  let rows := fresh "rows" in let k := fresh "k" in let e := fresh "e" in
  let Es := fresh "Es" in let Rf := fresh "Rf" in let Kf := fresh "Kf" in let Ee := fresh "Ee" in
  destruct Hg as (rows & k & e & -> & Es & Rf & Kf & Ee) end.

(* A member taking a term the proof has written out as its alternative. *)
Ltac member_written spec u E := eapply wp_method; [eapply (spec _ _ _ _ _ _ u); first [side |
  cbn [gives]; rewrite E; unfold extend, at_cell; cbn [root version path List.app is_dynamic]; fetch_tac] | | |]; after_call.
Ltac member_spec spec := eapply wp_method; [eapply spec; side | | |]; after_call.

(* What arithmetic_system admits before the Builder sees a proposition: an
   equality has a supported integer type. *)
Definition admitted (P : prop) : Prop :=
  match P with PEq (TInt w s) _ _ => int_ty_ok w s = true | PFalse => True | _ => False end.

Section Entry.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : platform).
Hypothesis normal_ok : normalize_refines.
Hypothesis value_ok : forall r, value_at_level ds L G refuse r.
Hypothesis truth_ok : truth_refines_at ds L G refuse.

Lemma fact_from_calls : forall values test,
  (forall r, value_via ds L G values r) -> truth_via ds L G test ->
  forall N n c0 r St a P,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (enc_of_prop P) -> apart c0 a -> prop_fits P ->
  wp (proposition_call (fact_code refuse values test) [RLoc (at_cell c0);a])
    (ends_well ds L G N n c0 r RUnit (fun v St' =>
      v = VUnit /\ eventually (fun l => Linear.fact (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St P) St'))
    (ends_badly N n c0 r) (State N n).
Proof using normal_ok.
  intros values test Values Test.
  intros N n c0 r St a P B C0 BA A Ap PF.
  destruct (builder_at_open ds L G _ _ _ _ BA) as (g & pc & pl & lv & vars & vt & xt & dt & rt & Lk & _).
  unfold proposition_call, fact_code, ends_well, ends_badly, located. cbv beta iota.
  destruct a as [va|pa|pa]; cbn [gives apart] in A, Ap; [subst va | | destruct A].
  all: try pose proof (fetch_root_below _ _ _ _ B A).
  all: destruct P as [T x y|T Q|T Q|Q R|Q R|Q R|]; [destruct PF as (FT & Fx & Fy); destruct T as [w s| | |] | ..].
  all: go.
  all: try integer_here.
  all: go.
  all: try (repeat fold_ints; go).
  all: try unchanged.
  all: try failed.
  all: try match goal with D : ?b = true <-> _ = 1 /\ _ = 1 |- _ => destruct b;
         [destruct (proj1 D eq_refl) as [-> Hs]; destruct s; [discriminate Hs|]; clear D Hs
         | assert (Hb : (Nat.eqb w 1 && negb s)%bool = false)
             by (destruct (Nat.eqb_spec w 1), s; try reflexivity; subst; discriminate (proj2 D (conj eq_refl eq_refl))); clear D] end.
  all: go.
  all: try (match goal with R : root ?q = root (member ?pa _) |- _ =>
         assert (root q <> c0) by (unfold member in R; cbn [root] in R; congruence);
         assert (root q < n) by (unfold member in R; cbn [root] in R; lia) end).
  all: try normal_call normal_ok.
  all: try match goal with Y : expects _ _ _ _ |- _ => destruct Y as [(u0 & -> & (Fu & Eu)) | (u0 & -> & (k0 & s0 & Hk0 & ->))] end.
  all: go.
  all: try unchanged.
  all: try failed.
  all: try normal_call normal_ok.
  all: try match goal with Y : expects _ _ _ _ |- _ => destruct Y as [(u1 & -> & (Fv & Ev)) | (u1 & -> & (k1 & s1 & Hk1 & ->))] end.
  all: go.
  all: try unchanged.
  all: try failed.
  all: try literal_case u1.
  all: run.
  all: try (assert_succeeds (pose proof Mt); literal_case u0).
  all: run.
  all: try wide_literal.
  all: try (first [match goal with E : _ = VObj _ [(_, VAlt _ _)] |- _ => member_written Test u1 E end | member_spec Test]).
  all: run.
  all: try wide_literal.
  all: try (first [match goal with E : _ = VObj _ [(_, VAlt _ _)] |- _ => member_written Test u1 E end | member_spec Test]).
  all: run.
  all: try (member_spec Values).
  all: try open_value.
  all: run.
  all: try unchanged.
  all: try failed.
  all: try (member_spec Values).
  all: try open_value.
  all: run.
  all: try unchanged.
  all: try failed.
  all: try (lazymatch goal with |- wp (kernel _ _ (_ :: _ :: _ :: nil)) _ _ _ =>
         eapply wp_member; [eapply equal_at; first [expression_side | side] | | |]; after_call end).
  all: run.
  all: first [error_end | alloc_end | good_end | idtac].
  all: try eventual_truth.
  all: try eventual_general.
Qed.

Lemma fact_at : forall N n c0 r St a P,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (enc_of_prop P) -> apart c0 a -> prop_fits P ->
  member_call_at ds L G refuse (here "Builder::fact" 0) [a] N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.fact (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St P) St').
Proof.
  intros N n c0 r St a P B C0 BA A Ap PF. unfold member_call_at. apply wp_enter.
  rewrite <- original_fact.
  exact (fact_from_calls (kernel refuse (here "Builder::value" 0))
    (kernel refuse (here "Builder::truth" 0)) value_ok truth_ok N n c0 r St a P B C0 BA A Ap PF).
Qed.
End Entry.

(* A span over the binders, as the kernel passes them on. *)
Definition span_argument (M : heap) (pb : rv) (G : list ty) : Prop :=
  exists q first t before after, gives M pb (VSpan q first (List.length G)) /\ List.length before = first /\
    fetch M q = Some (VVec t (before ++ map enc_ty (rev G) ++ after)) /\ fits_size (List.length G) /\ every ty_fits G.

Definition locals_span (M : heap) (pb : place) (G : list ty) : Prop :=
  exists q first t before after, fetch M pb = Some (VSpan q first (List.length G)) /\ List.length before = first /\
    fetch M q = Some (VVec t (before ++ map enc_ty (rev G) ++ after)) /\ fits_size (List.length G) /\ every ty_fits G.
Lemma locals_span_at : forall M pb G, locals_span M pb G -> locals_at M (RLoc pb) G.
Proof.
  intros M pb G (q & first & t & before & after & Fb & Lb & Fq & Gs & Gf). split; [exact Gs|]. split; [exact Gf|].
  right. exists q, first, t, before, after. rewrite length_map, length_rev. auto.
Qed.

Lemma locals_span_value : forall M q first t before after G,
  List.length before = first -> fetch M q = Some (VVec t (before ++ map enc_ty (rev G) ++ after)) ->
  fits_size (List.length G) -> every ty_fits G ->
  locals_at M (RVal (VSpan q first (List.length G))) G.
Proof.
  intros * L F S V. split; [exact S|]. split; [exact V|].
  right. exists q, first, t, before, after. rewrite length_map, length_rev.
  exact (conj eq_refl (conj L F)).
Qed.

Lemma supported_int_sign : forall w s, supported_int w (sign_number s) = int_ty_ok w s.
Proof.
  intros w []; unfold supported_int, NativeKernelTypes.machine, unbounded, int_ty_ok; cbn [sign_number Nat.ltb Nat.leb Nat.eqb];
    destruct (int_ok w), (Nat.eqb w 0); reflexivity.
Qed.

Ltac type_call type_of_ok ds G L := lazymatch goal with |- wp (kernel _ _ (_ :: RVal (VSpan _ _ _) :: _ :: _ :: nil)) _ _ ?s =>
  eapply wp_pure; [eapply (type_of_ok _ _ _ _ _ ds G _ L);
      [ cbn [memory next]; below_tac
      | split; [assumption | eexists; cbn [gives memory]; repeat rewrite fetch_there by (cbn [root]; lia); eassumption]
      | eapply locals_span_value; [eassumption | cbn [memory]; repeat rewrite fetch_there by (cbn [root]; lia); eassumption | assumption | assumption]
      | cbn [gives memory]; unfold enc_of_term; fetch_tac
      | apply (proj2 (term_fits_iff _)); assumption
      | split; [assumption | cbn [gives memory]; repeat rewrite fetch_there by (cbn [root]; lia); eassumption] ]
    | let n := fresh "n" in let u := fresh "u" in let L := fresh "L" in let Y := fresh "Y" in intros n u L Y; cbv beta in Y
    | cbv beta; intros ] end.

Section Admission.
Variables (refuse : platform).
Hypothesis type_of_ok : type_of_refines.

Lemma admit_at_given : forall pa pb pc pd ds G P L M n,
  below n M -> context_at M (RLoc pa) ds -> span_argument M pb G -> fetch M pc = Some (enc_of_prop P) -> prop_fits P ->
  limits_at M (RLoc pd) L ->
  pure (kernel refuse (here "admit_arithmetic_equality" 0) [RLoc pa; pb; RLoc pc; RLoc pd]) M n
    (fun res => (res = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\ admitted P) \/
                (exists v, res = RVal (VExp RUnit (RClass C_CoreError) false v) /\ core_error v)) only_allocation.
Proof.
  intros pa pb pc pd ds G P L M n B Ca Lb Pc PF Ld.
  pose proof (fetch_root_below _ _ _ _ B Pc).
  destruct Ca as (Cf & rv & Fa); cbn [gives] in Fa. destruct Ld as (Lf & Fd); cbn [gives] in Fd.
  pose proof (fetch_root_below _ _ _ _ B Fa). pose proof (fetch_root_below _ _ _ _ B Fd).
  destruct Lb as (q & first & t & before & after & Fb & Lq & Fq & Gs & Gf).
  pose proof (fetch_root_below _ _ _ _ B Fq).
  enter.
  destruct pb as [v|p0|p0]; cbn [gives] in Fb; [subst v| |contradiction].
  all: destruct P as [T x y|T Q|T Q|Q R|Q R|Q R|]; [destruct PF as (FT & Fx & Fy); destruct T as [w s| | |] | ..].
  all: go.
  all: rewrite ?supported_int_sign.
  all: try (destruct (int_ty_ok w s) eqn:Hw; cbn [negb]).
  all: go.
  all: try (leave; cbv beta; right; eexists; split; [reflexivity | unfold core_error; do 2 eexists; refine (conj _ eq_refl); lia]).
  all: try type_call type_of_ok ds G L.
  all: try match goal with Y : expects _ _ _ _ |- _ => destruct Y as [(T0 & -> & (FT0 & u0 & Eu0 & HT0)) | (e0 & -> & (k0 & s0 & Hk0 & ->))] end.
  all: go.
  all: try match goal with D : ?b = true <-> _ |- _ => let Dt := fresh "Dt" in let Df := fresh "Df" in destruct b; [pose proof (proj1 D eq_refl) as Dt | assert (Df : ~ _) by (let Dq := fresh in intro Dq; discriminate (proj2 D Dq))]; clear D end.
  all: go.
  all: try type_call type_of_ok ds G L.
  all: try match goal with Y : expects _ _ _ _ |- _ => destruct Y as [(T1 & -> & (FT1 & u1 & Eu1 & HT1)) | (e1 & -> & (k1 & s1 & Hk1 & ->))] end.
  all: go.
  all: try match goal with D : ?b = true <-> _ |- _ => let Dt := fresh "Dt" in let Df := fresh "Df" in destruct b; [pose proof (proj1 D eq_refl) as Dt | assert (Df : ~ _) by (let Dq := fresh in intro Dq; discriminate (proj2 D Dq))]; clear D end.
  all: go.
  all: try (leave; cbv beta; right; eexists; split; [reflexivity | unfold core_error; do 2 eexists; refine (conj _ eq_refl); lia]).
  all: try (leave; cbv beta; right; eexists; split; [reflexivity | unfold core_error; do 2 eexists; refine (conj _ eq_refl); eassumption]).
  all: try (leave; cbv beta; left; split; [reflexivity | exact Hw]).
Qed.

Lemma admit_at : forall pa pb pc pd ds G P L M n,
  below n M -> context_at M (RLoc pa) ds -> locals_span M pb G -> fetch M pc = Some (enc_of_prop P) -> prop_fits P ->
  limits_at M (RLoc pd) L ->
  pure (kernel refuse (here "admit_arithmetic_equality" 0) [RLoc pa; RLoc pb; RLoc pc; RLoc pd]) M n
    (fun res => (res = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\ admitted P) \/
                (exists v, res = RVal (VExp RUnit (RClass C_CoreError) false v) /\ core_error v)) only_allocation.
Proof.
  intros pa pb. exact (admit_at_given pa (RLoc pb)).
Qed.
End Admission.
