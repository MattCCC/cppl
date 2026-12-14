(* Connect the checked Builder row operations to the existing stateful
   translator. Native sparse rows and reference coefficient lists may differ
   structurally (cancellation, duplicates), so relate their values and keep
   the same positional row/disjunction order. No native source-to-machine
   correctness theorem is inferred from this relation. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Semantics Normalize Linear Certificate
  NativeBuilderArithmetic NativeBuilderMachine NativeSystemTransport NativeArithmeticCertificate.
Import ListNotations.
Local Open Scope Z_scope.

Record builder_state_equiv (a b : state) : Prop := {
  bs_vars : svars a = svars b;
  bs_values : svalues a = svalues b;
  bs_map : svarmap a = svarmap b;
  bs_divs : sdivs a = sdivs b;
  bs_ranges : sranges a = sranges b;
  bs_rows : Forall2 constraint_equiv (scons a) (scons b);
  bs_disjunctions : Forall2 equivalent_disjunction (sdisj a) (sdisj b)
}.
Lemma builder_state_refl : forall a, builder_state_equiv a a.
Proof.
  intros a. constructor; try reflexivity.
  - induction (scons a) as [|c rows IH]; [constructor|].
    constructor; [apply equivalent_refl|exact IH].
  - induction (sdisj a) as [|[l r] ds IH]; [constructor|].
    constructor; [split; apply equivalent_refl|exact IH].
Qed.
Lemma builder_state_row : forall a b c d,
  builder_state_equiv a b -> constraint_equiv c d ->
  builder_state_equiv (with_cons a c) (with_cons b d).
Proof.
  intros a b c d R E. destruct R. constructor; cbn [with_cons svars svalues svarmap sdivs sranges scons sdisj]; try assumption.
  apply rows_snoc; assumption.
Qed.
Lemma builder_state_disjunction : forall a b c d,
  builder_state_equiv a b -> equivalent_disjunction c d ->
  builder_state_equiv (with_disj a c) (with_disj b d).
Proof.
  intros a b c d R E. destruct R. constructor; cbn [with_disj svars svalues svarmap sdivs sranges scons sdisj]; try assumption.
  match goal with H : Forall2 equivalent_disjunction _ _ |- _ => induction H; cbn [app] end.
  - constructor; [exact E|constructor].
  - constructor; assumption.
Qed.
Lemma builder_state_cache : forall a b w s t e,
  builder_state_equiv a b -> builder_state_equiv (with_value a w s t e) (with_value b w s t e).
Proof.
  intros a b w s t e R. destruct R. constructor;
    cbn [with_value svars svalues svarmap sdivs sranges scons sdisj]; try assumption; congruence.
Qed.
Lemma builder_state_variables : forall a b v,
  builder_state_equiv a b -> builder_state_equiv (with_var a v) (with_var b v).
Proof.
  intros a b v R. destruct R. constructor;
    cbn [with_var svars svalues svarmap sdivs sranges scons sdisj]; try assumption; congruence.
Qed.
Lemma builder_state_registration : forall a b w s t i,
  builder_state_equiv a b -> builder_state_equiv (with_varmap a w s t i) (with_varmap b w s t i).
Proof.
  intros a b w s t i R. destruct R. constructor;
    cbn [with_varmap svars svalues svarmap sdivs sranges scons sdisj]; try assumption; congruence.
Qed.

Definition native_before_row (a : state) (l r : expr) (margin : Z) : option state :=
  option_map (with_cons a) (machine_linear l r margin).
Definition native_equal_rows (a : state) (l r : expr) : option state :=
  match native_before_row a l r 0 with Some next => native_before_row next r l 0 | None => None end.
Definition native_differ_rows (a : state) (l r : expr) : option state :=
  match machine_linear l r 1 with
  | Some c => option_map (fun d => with_disj a (c,d)) (machine_linear r l 1)
  | None => None end.
Theorem native_before_row_refines : forall a b l r margin out,
  builder_state_equiv a b -> native_before_row a l r margin = Some out ->
  builder_state_equiv out (before b l r margin).
Proof.
  intros a b l r margin out R E. unfold native_before_row in E.
  destruct (machine_linear l r margin) as [c|] eqn:C; cbn [option_map] in E; [|discriminate].
  inversion E; subst out. unfold before, constrain. apply builder_state_row; [exact R|].
  now apply machine_linear_refines in C.
Qed.
Theorem native_equal_rows_refines : forall a b l r out,
  builder_state_equiv a b -> native_equal_rows a l r = Some out ->
  builder_state_equiv out (Linear.equal b l r).
Proof.
  intros a b l r out R E. unfold native_equal_rows in E.
  destruct (native_before_row a l r 0) as [next|] eqn:N; [|discriminate].
  unfold Linear.equal. eapply native_before_row_refines; [|exact E].
  eapply native_before_row_refines; eauto.
Qed.
Theorem native_differ_rows_refines : forall a b l r out,
  builder_state_equiv a b -> native_differ_rows a l r = Some out ->
  builder_state_equiv out (differ b l r).
Proof.
  intros a b l r out R E. unfold native_differ_rows in E.
  destruct (machine_linear l r 1) as [c|] eqn:C; [|discriminate].
  destruct (machine_linear r l 1) as [d|] eqn:D; cbn [option_map] in E; [|discriminate].
  inversion E; subst out. unfold differ. apply builder_state_disjunction; [exact R|].
  split; cbn [fst snd]; now apply machine_linear_refines.
Qed.

Definition builder_system (a : state) : system :=
  {| nvars := length (svars a); constraints := scons a; disjunctions := sdisj a |}.
Lemma builder_system_refines : forall a b,
  builder_state_equiv a b -> system_equiv (builder_system a) (builder_system b).
Proof.
  intros a b [V C M D R Rows Disj]. split; [cbn [builder_system nvars]; now rewrite V|].
  split; assumption.
Qed.

(* Concrete restricted Builder: non-boolean equalities of represented
   literals, in fact order, and False as a goal. This deliberately refuses
   other inputs rather than delegating their translation to Linear.value.
   The same state carries the value cache and the ordered sparse rows. *)
Definition literal_value_run (fuel : nat) (a : state) (t : term) (w : nat) (s : bool)
    : option (state*expr) :=
  match fuel,t with
  | S _,Lit w' s' v => if same_int w s w' s' then
      match find_value (svalues a) w s t with
      | Some e => Some (a,e)
      | None => match checked_wide (twrap w s (v mod tmod w)) with
        | Some c => let e := enone c in Some (with_value a w s t e,e)
        | None => None end
      end else None
  | _,_ => None end.
Theorem literal_value_refines : forall sig body G fuel a b t w s out e,
  builder_state_equiv a b -> literal_value_run fuel a t w s = Some (out,e) ->
  exists next, Linear.value sig body G max_depth fuel b t w s = Some (next,e) /\ builder_state_equiv out next.
Proof.
  intros sig body G [|k] a b t w s out e R E; [discriminate|].
  destruct t as [i|w' s' v|d ts|o w' s' ts|D i u|D u x|F bits|o T ts]; try discriminate E.
  cbn [literal_value_run] in E. destruct (same_int w s w' s') eqn:T; [|discriminate].
  cbn [Linear.value].
  assert (N : norm sig body max_depth (Lit w' s' v) = Lit w' s' v) by reflexivity.
  rewrite N, <- (bs_values a b R).
  destruct (find_value (svalues a) w s (Lit w' s' v)) as [cached|] eqn:C.
  - inversion E; subst. exists b. split; [reflexivity|exact R].
  - destruct (checked_wide (twrap w s (v mod tmod w))) as [c|] eqn:K; [|discriminate].
    apply checked_wide_exact in K as [K _]. inversion E; subst out e. subst c.
    cbn [read]. rewrite T. cbn [fst snd].
    exists (with_value b w s (Lit w' s' v) (enone (twrap w s (v mod tmod w)))).
    split; [reflexivity|now apply builder_state_cache].
Qed.
Definition literal_eq_run (goal : bool) (fuel : nat) (a : state) (P : prop) : option state :=
  match P with
  | PFalse => if goal then Some a else None
  | PEq (TInt w s) l r =>
      if Nat.eqb w 1 && negb s then None else
      match literal_value_run fuel a l w s with
      | Some (a1,le) => match literal_value_run fuel a1 r w s with
        | Some (a2,re) => if goal then native_differ_rows a2 le re else native_equal_rows a2 le re
        | None => None end
      | None => None end
  | _ => None end.
Theorem literal_eq_refines : forall sig body G goal fuel a b P out,
  builder_state_equiv a b -> literal_eq_run goal fuel a P = Some out ->
  exists next, (if goal then Linear.refuted sig body G max_depth fuel b P else Linear.fact sig body G max_depth fuel b P) = Some next /\
    builder_state_equiv out next.
Proof.
  intros sig body G goal fuel a b P out R E.
  destruct P as [T l r|T Q|T Q|Q S|Q S|Q S|]; try discriminate E.
  - destruct T as [w s|id obs|U k|F]; try discriminate E.
    cbn [literal_eq_run] in E.
    destruct (Nat.eqb w 1 && negb s) eqn:B; [discriminate|].
    destruct (literal_value_run fuel a l w s) as [[a1 le]|] eqn:LE; [|discriminate].
    destruct (literal_value_run fuel a1 r w s) as [[a2 re]|] eqn:RE; [|discriminate].
    destruct (literal_value_refines sig body G _ _ _ _ _ _ _ _ R LE) as [b1 [L R1]].
    destruct (literal_value_refines sig body G _ _ _ _ _ _ _ _ R1 RE) as [b2 [RR R2]].
    destruct goal; cbn [Linear.refuted Linear.fact]; rewrite B,L,RR.
    + exists (differ b2 le re). split; [reflexivity|eapply native_differ_rows_refines; eauto].
    + exists (Linear.equal b2 le re). split; [reflexivity|eapply native_equal_rows_refines; eauto].
  - destruct goal; cbn [literal_eq_run] in E; [|discriminate].
    inversion E; subst. exists b. split; [reflexivity|exact R].
Qed.
Fixpoint literal_facts_run (fuel : nat) (a : state) (Fs : list prop) : option state :=
  match Fs with
  | [] => Some a
  | F::rest => match literal_eq_run false fuel a F with
    | Some a1 => literal_facts_run fuel a1 rest | None => None end
  end.
Theorem literal_facts_refines : forall sig body G fuel Fs a b out,
  builder_state_equiv a b -> literal_facts_run fuel a Fs = Some out ->
  exists next, Linear.facts sig body G max_depth fuel b Fs = Some next /\ builder_state_equiv out next.
Proof.
  intros sig body G fuel Fs. induction Fs as [|F Fs IH]; intros a b out R E; cbn [literal_facts_run] in E.
  - inversion E; subst. exists b. split; [reflexivity|exact R].
  - destruct (literal_eq_run false fuel a F) as [a1|] eqn:A; [|discriminate].
    destruct (literal_eq_refines sig body G false fuel a b F a1 R A) as [b1 [B R1]].
    change (Linear.fact sig body G max_depth fuel b F = Some b1) in B. destruct (IH a1 b1 out R1 E) as [next [N RN]].
    exists next. split; [cbn [Linear.facts]; now rewrite B|exact RN].
Qed.
Definition literal_builder (fuel : nat) : builder_procedure := fun _ Fs P =>
  match literal_facts_run fuel Linear.empty Fs with
  | Some a => option_map builder_system (literal_eq_run true fuel a P)
  | None => None end.
Theorem literal_builder_correspondence : forall C fuel,
  builder_correspondence C fuel (literal_builder fuel).
Proof.
  intros C fuel G Fs P sys E. unfold literal_builder in E.
  destruct (literal_facts_run fuel Linear.empty Fs) as [a|] eqn:A; [|discriminate].
  destruct (literal_eq_run true fuel a P) as [out|] eqn:O; cbn [option_map] in E; [|discriminate].
  inversion E; subst sys.
  destruct (literal_facts_refines (c_sig C) (c_body C) G fuel Fs Linear.empty Linear.empty a
    (builder_state_refl _) A) as [b [B R]].
  destruct (literal_eq_refines (c_sig C) (c_body C) G true fuel a b P out R O) as [next [N RN]].
  change (Linear.refuted (c_sig C) (c_body C) G max_depth fuel b P = Some next) in N. exists (builder_system next). split.
  - unfold arithmetic_system, arithmetic_system_at. rewrite B,N. reflexivity.
  - now apply builder_system_refines.
Qed.
Example literal_builder_refutes_constant_fact :
  transported_arithmetic (literal_builder 1) [] [PEq (TInt 8 true) (Lit 8 true 1) (Lit 8 true 0)]
    PFalse (FarkasSum [(0%nat,1)]) = true.
Proof. vm_compute. reflexivity. Qed.

From CppL Require Import NativeNormalizerExecution NativePolynomialReader NativeControlExecution KernelFuel NativeBudget.
Definition restricted_kernel (C : context) depth degree limit l m facts fuel P e : bool :=
  execute_public (c_sig C)
    (normalize_public (c_sig C) (c_body C) (arithmetic_integer_leaf depth degree limit) refuse_float limit depth)
    (transported_arithmetic (literal_builder l)) m facts fuel P e.
Theorem restricted_kernel_refines : forall C depth degree limit l m facts fuel P e,
  0 <= limit <= uint64_max -> restricted_kernel C depth degree limit l m facts fuel P e = true ->
  kernel_check_at C (S depth) l check_certificate P e = true.
Proof.
  intros C depth degree limit l m facts fuel P e L E. unfold restricted_kernel in E.
  eapply normalized_control_refines; [exact L|now apply arithmetic_integer_leaf_contract|apply literal_builder_correspondence|exact E].
Qed.
Theorem restricted_kernel_sound : forall (C : context) (M : model C) depth degree limit l m facts fuel P e,
  0 <= limit <= uint64_max -> restricted_kernel C depth degree limit l m facts fuel P e = true ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M depth degree limit l m facts fuel P e L E.
  eapply kernel_check_at_sound; [exact check_certificate_sound|].
  eapply restricted_kernel_refines; eauto.
Qed.
