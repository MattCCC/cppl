(* The obligations of NativeObligations.v that do not wait for the refinement:
   that its premises can be met, that every outcome and every rule is reached,
   and that the specification says something. Rows are those of CheckRows.v,
   the kernel's rule table as data. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel Consistency EvidenceReplay
  NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxMachine NativeKernelProgram
  NativeKernelEncoding NativeCxxLogic NativeKernelInterface NativeRecursiveLifetime KernelEntry NativeObligations CheckRows FactRows.
From CppL Require NativeBudget NativePolynomialBuilder NativeRecursiveBuilder.
Import ListNotations.

Definition rule_number (r : rule) : nat :=
  match r with
  | Refl => 0 | AllI => 1 | AllE => 2 | Hyp => 3 | ImpI => 4 | ImpE => 5 | EqE => 6 | Cond => 7 | Lin => 8 | AndI => 9
  | AndE => 10 | OrI => 11 | OrE => 12 | FalseE => 13 | Ind => 14 | ExI => 15 | ExE => 16 | FloatRow => 17 | IntRow => 18
  end.
Lemma rule_number_injective : forall a b, rule_number a = rule_number b -> a = b.
Proof. destruct a, b; intro H; try reflexivity; discriminate. Qed.
Definition applies (r : rule) (e : evid certificate) : bool :=
  existsb (fun x => Nat.eqb (rule_number r) (rule_number x)) (applied e).
Lemma applies_sound : forall r e, applies r e = true -> In r (applied e).
Proof.
  intros r e H. apply existsb_exists in H. destruct H as [x [Hx E]].
  apply Nat.eqb_eq in E. apply rule_number_injective in E. now subst.
Qed.

Theorem every_rule_is_listed : every_rule_listed.
Proof. intro r. destruct r; cbn; tauto. Qed.

Definition evidence_rows := check_rows ++ fact_rows.

(* existsb that stops at the first row: the ones after it cost a run each. *)
Fixpoint some {A} (f : A -> bool) (l : list A) : bool :=
  match l with [] => false | a :: l => if f a then true else some f l end.
Lemma some_existsb : forall A (f : A -> bool) l, some f l = existsb f l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. now destruct (f a). Qed.

Section Rows.
  Variable good : prop * evid certificate * bool -> bool.
  Definition has_row (r : rule) : bool :=
    some (fun row => if applies r (snd (fst row)) then good row else false) evidence_rows.
  Lemma row_for_some : forall rules, forallb has_row rules = true -> forall r, In r rules -> exists P e b,
    In r (applied e) /\ good (P, e, b) = true.
  Proof.
    intros rules H r Listed. rewrite forallb_forall in H. specialize (H r Listed).
    unfold has_row in H. rewrite some_existsb in H. apply existsb_exists in H. destruct H as [[[P e] b] [_ H]]. cbn [fst snd] in H.
    destruct (applies r e) eqn:E; [|discriminate]. exists P, e, b. split; [now apply applies_sound|exact H].
  Qed.
  Lemma row_for : forallb has_row all_rules = true -> forall r, exists P e b,
    In r (applied e) /\ good (P, e, b) = true.
  Proof. intros H r. exact (row_for_some all_rules H r (every_rule_is_listed r)). Qed.
End Rows.

Theorem rules_accept : every_rule_accepts.
Proof.
  intro r. destruct (row_for (fun row => if snd row then kernel_check empty_context (fst (fst row)) (snd (fst row)) else false)
    ltac:(vm_cast_no_check (eq_refl true)) r) as [P [e [b [Hr H]]]].
  cbn [fst snd] in H. destruct b; [|discriminate]. exists P, e. now split.
Qed.
Theorem rules_refuse : every_rule_refuses.
Proof.
  intro r. destruct (row_for (fun row => if snd row then false else negb (kernel_check empty_context (fst (fst row)) (snd (fst row))))
    ltac:(vm_cast_no_check (eq_refl true)) r) as [P [e [b [Hr H]]]].
  cbn [fst snd] in H. destruct b; [discriminate|]. exists P, e. split; [exact Hr|now apply negb_true_iff in H].
Qed.
Theorem rules_publish : every_rule_publishes.
Proof.
  intro r. destruct (row_for (fun row => if snd row then
      match source_says (plain_call (fst (fst row)) (snd (fst row))) with Publishes _ => true | _ => false end else false)
    ltac:(vm_cast_no_check (eq_refl true)) r) as [P [e [b [Hr H]]]].
  cbn [fst snd] in H. destruct b; [|discriminate].
  destruct (source_says (plain_call P e)) as [v| |] eqn:E; try discriminate. now exists P, e, v.
Qed.

(* The goal 0 = 0 on reflexivity, and 0 = 1. *)
Definition byte : ty := TInt 8 false.
Definition same : prop := PEq byte (Lit 8 false 0) (Lit 8 false 0).
Definition different : prop := PEq byte (Lit 8 false 0) (Lit 8 false 1).
Lemma empty_is_empty : context_of [] empty_context.
Proof. split; reflexivity. Qed.
Lemma empty_fits : context_fits [].
Proof. split; [reflexivity|exact I]. Qed.
Lemma nothing_below : forall n, below n [].
Proof. intros n a c H. discriminate H. Qed.
Lemma declared_fit : fits_limits declared_limits.
Proof. vm_compute. repeat split; discriminate. Qed.
Lemma same_fits : fits_prop (native_of_prop same) /\ fits_prop (native_of_prop different) /\ fits_evid (native_of_evid ERefl).
Proof. vm_compute. repeat split; discriminate. Qed.
Lemma plain_same_callable : callable (plain_call same ERefl).
Proof.
  destruct same_fits as [A [_ E]]. split; [apply nothing_below|]. split; [exact empty_fits|].
  split; [apply empty_is_empty|]. split; [exact A|]. split; [exact E|].
  split; [apply declared_fit|]. repeat split.
Qed.
Theorem accepts_somewhere : acceptance_reachable.
Proof. exists (plain_call same ERefl). eexists. split; [apply plain_same_callable|]. vm_compute. reflexivity. Qed.
Theorem refuses_somewhere : rejection_reachable.
Proof.
  exists (plain_call different ERefl). split; [|vm_compute; reflexivity].
  destruct same_fits as [_ [A E]]. split; [apply nothing_below|]. split; [exact empty_fits|].
  split; [apply empty_is_empty|]. split; [exact A|]. split; [exact E|].
  split; [apply declared_fit|]. repeat split.
Qed.

Definition object (a : nat) : place := Place a None [].
Definition held (P : prop) (e : evid certificate) : state :=
  State ([(0, Cell 0 (enc_context [] None)); (1, Cell 0 (enc_of_prop P)); (2, Cell 0 (enc_evid (native_of_evid e)));
         (3, Cell 0 (enc_limits declared_limits))]%nat) 4.
Definition call_by_reference (refused : nat -> nat -> bool) (P : prop) (e : evid certificate) : call :=
  Call refused (Z.to_nat 20000) (held P e) [] None empty_context (native_of_prop P) (native_of_evid e) declared_limits
    (RLoc (object 0)) (RLoc (object 1)) (RLoc (object 2)) (RLoc (object 3)).
Lemma by_reference_callable : forall refused P e, fits_prop (native_of_prop P) -> fits_evid (native_of_evid e) ->
  NativeKernelRequests.realizable (enc_prop (native_of_prop P)) -> NativeKernelRequests.realizable (enc_evid (native_of_evid e)) ->
  callable (call_by_reference refused P e).
Proof.
  intros refused P e A E RP RE. split.
  { intros a c H. cbn in *. destruct a as [|[|[|[|a]]]]; [lia..|discriminate H]. }
  split; [exact empty_fits|]. split; [apply empty_is_empty|]. split; [exact A|]. split; [exact E|].
  split; [apply declared_fit|]. do 5 (split; [repeat split|]). split; [exact RP|]. split; [exact RE|]. repeat split.
Qed.
Lemma same_realizable : NativeKernelRequests.realizable (enc_prop (native_of_prop same)) /\
  NativeKernelRequests.realizable (enc_evid (native_of_evid ERefl)).
Proof. vm_compute. repeat split. Qed.
(* A goal the published copy of which needs storage. *)
Definition every_byte : prop := PAll byte (PEq byte (Var 0) (Var 0)).
Lemma every_byte_fits : fits_prop (native_of_prop every_byte) /\ fits_evid (native_of_evid (EAllI byte ERefl)).
Proof. vm_compute. repeat split; discriminate. Qed.
Lemma every_byte_realizable : NativeKernelRequests.realizable (enc_prop (native_of_prop every_byte)) /\
  NativeKernelRequests.realizable (enc_evid (native_of_evid (EAllI byte ERefl))).
Proof. vm_compute. repeat split. Qed.
Theorem accepts_by_reference : acceptance_reachable_by_reference.
Proof.
  destruct same_fits as [A [_ E]]. exists (call_by_reference (fun _ _ => false) same ERefl). eexists.
  split; [exact (by_reference_callable _ _ _ A E (proj1 same_realizable) (proj2 same_realizable))|].
  split; [vm_compute; reflexivity|]. repeat constructor; eexists; reflexivity.
Qed.
Theorem runs_out_of_memory_somewhere : exhaustion_reachable.
Proof.
  destruct every_byte_fits as [A E]. exists (call_by_reference (fun _ _ => true) every_byte (EAllI byte ERefl)). eexists.
  split; [exact (by_reference_callable _ _ _ A E (proj1 every_byte_realizable) (proj2 every_byte_realizable))|]. vm_compute. reflexivity.
Qed.

Theorem falsity_holds_nowhere : falsity_is_false.
Proof. intros Abs I rho H. exact H. Qed.
Theorem empty_context_has_a_model : a_model_exists.
Proof.
  constructor. refine (Build_model empty_context unit (trivial_interp (fun _ => None)) _ _ _ _).
  - intros id obs i v T O _ N. simpl. rewrite N. apply inhabits. eapply ty_ok_observation; eauto.
  - intros D X U v x O E _ _. cbn [trivial_interp i_elem].
    rewrite (element_result_output D X U E). apply inhabits. eapply element_result_ok; eauto.
  - intros d ps R args H. discriminate H.
  - intros d ps R b args H. discriminate H.
Qed.
Theorem goals_differ_as_objects : goals_are_told_apart.
Proof.
  intros P Q H. assert (E : prop_of_native (native_of_prop P) = prop_of_native (native_of_prop Q)) by now rewrite H.
  rewrite !prop_of_encoded in E. now inversion E.
Qed.
Theorem acceptance_says_something : truth_is_not_trivial.
Proof.
  split.
  - exists same, ERefl. vm_compute. reflexivity.
  - intro e. destruct empty_context_has_a_model as [M]. now apply kernel_consistent.
Qed.

(* The premises of the endpoints can be met. Each is the statement of the
   endpoint with `exists` for `forall`, which the gate computes itself. *)
Theorem a_sound_acceptance : exists (C : context) (_ : model C) (P : prop) (e : evid certificate),
  exists _ : kernel_check C P e = true, True.
Proof.
  destruct empty_context_has_a_model as [M]. exists empty_context, M, same, ERefl.
  exists (proj1 (conj eq_refl I)). exact I.
Qed.
Theorem a_model_to_be_consistent_in : exists (C : context) (_ : model C) (_ : evid certificate), True.
Proof. destruct empty_context_has_a_model as [M]. now exists empty_context, M, ERefl. Qed.
Theorem a_call : exists (c : call) (_ : callable c), True.
Proof. exists (plain_call same ERefl). now exists plain_same_callable. Qed.

Definition the_run : option (outcome state rv) := Eval vm_compute in run (plain_call same ERefl).
Lemma the_run_is : run (plain_call same ERefl) = the_run.
Proof. vm_cast_no_check (eq_refl the_run). Qed.
Theorem a_published_call : exists (c : call) (after : state) (r : rv) (published : value) (_ : callable c)
  (_ : run c = Some (Returned after r)) (_ : verdict_of r = Publishes published), True.
Proof.
  destruct the_run as [[after r| | |]|] eqn:E; try (vm_compute in E; discriminate E).
  exists (plain_call same ERefl), after, r, (enc_of_prop same), plain_same_callable.
  exists (eq_trans the_run_is E).
  assert (V : verdict_of r = Publishes (enc_of_prop same)).
  { assert (S : source_says (plain_call same ERefl) = Publishes (enc_of_prop same)) by
      (vm_cast_no_check (eq_refl (Publishes (enc_of_prop same)))).
    unfold source_says in S. now rewrite the_run_is, E in S. }
  now exists V.
Qed.
Theorem a_published_consistent_call : exists (c : call) (after : state) (r : rv) (published : value) (_ : callable c)
  (_ : run c = Some (Returned after r)) (_ : verdict_of r = Publishes published)
  (_ : inhabited (model (model_context c))), True.
Proof.
  destruct the_run as [[after r| | |]|] eqn:E; try (vm_compute in E; discriminate E).
  exists (plain_call same ERefl), after, r, (enc_of_prop same), plain_same_callable.
  exists (eq_trans the_run_is E).
  assert (V : verdict_of r = Publishes (enc_of_prop same)).
  { assert (S : source_says (plain_call same ERefl) = Publishes (enc_of_prop same)) by
      (vm_cast_no_check (eq_refl (Publishes (enc_of_prop same)))).
    unfold source_says in S. now rewrite the_run_is, E in S. }
  exists V. now exists empty_context_has_a_model.
Qed.

Theorem accepted_certificates_refute : certificates_refute.
Proof. intros s k H [sg [F D]]. exact (check_certificate_sound s k H sg F D). Qed.
(* 1 <= 0, on one use of that constraint. *)
Theorem an_accepted_certificate : exists (s : system) (k : certificate) (_ : check_certificate s k = true), True.
Proof.
  exists (Build_system 1 [Build_constraint [] 1%Z] []), (FarkasSum [(0%nat, 1%Z)]).
  assert (H : check_certificate (Build_system 1 [Build_constraint [] 1%Z] []) (FarkasSum [(0%nat, 1%Z)]) = true) by (vm_compute; reflexivity).
  now exists H.
Qed.
Theorem empty_heap_is_well_formed : NativeRecursiveLifetime.recursive_heap_wf (NativeRecursiveLifetime.mkRecursiveHeap 0 []).
Proof. split; constructor. Qed.

(* The four steps of the arithmetic builder are proven together, as a record.
   Here is each alone, as the theorem relations.tsv names for its relation. *)
Section BuilderSteps.
  Variables (C : context) (depth degree : nat) (limit : Z) (max_terms : nat) (G : list ty) (k : nat).
  Hypothesis bounded : (0 <= limit <= NativeBudget.uint64_max)%Z.
  Let ops := NativeRecursiveBuilder.recursive_operations_with_terms C depth degree limit max_terms G k.
  Let refine := NativeRecursiveBuilder.recursive_operations_with_terms_refine C depth degree limit max_terms G k bounded.
  Theorem builder_value_step : NativeRecursiveBuilder.value_step_refines (c_sig C) (c_body C) G (S depth) k
    (NativeRecursiveBuilder.bo_value ops).
  Proof. apply refine. Qed.
  Theorem builder_variable_step : NativePolynomialBuilder.variable_step_refines (c_sig C) (c_body C) G (S depth) k
    (NativeRecursiveBuilder.bo_variable ops).
  Proof. apply refine. Qed.
  Theorem builder_conversion_step : NativePolynomialBuilder.conversion_step_refines (c_sig C) (c_body C) G (S depth) k
    (NativeRecursiveBuilder.bo_conversion ops).
  Proof. apply refine. Qed.
  Theorem builder_division_step : NativePolynomialBuilder.division_step_refines (c_sig C) (c_body C) G (S depth) k
    (NativeRecursiveBuilder.bo_division ops).
  Proof. apply refine. Qed.
End BuilderSteps.
