(* The obligations of NativeObligations.v that do not wait for the refinement:
   that its premises can be met, that every outcome and every rule is reached,
   and that the specification says something. Rows are those of CheckRows.v,
   the kernel's rule table as data. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel Consistency EvidenceReplay
  NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram
  NativeKernelEncoding NativeCxxRepresentation NativeKernelRepresentation NativeCxxLogic NativeKernelInterface NativeRecursiveLifetime KernelEntry NativeObligations CheckRows FactRows.
From CppL Require NativeBudget NativePolynomialBuilder NativeRecursiveBuilder.
Import ListNotations.

From CppL Require NativeRuleWitnesses.

Theorem every_rule_is_listed : every_rule_listed.
Proof. exact NativeRuleWitnesses.every_rule_is_listed. Qed.
Theorem rules_accept : every_rule_accepts.
Proof. exact NativeRuleWitnesses.rules_accept. Qed.
Theorem rules_refuse : every_rule_refuses.
Proof. exact NativeRuleWitnesses.rules_refuse. Qed.
Theorem rules_publish : every_rule_publishes.
Proof. exact NativeRuleWitnesses.rules_publish. Qed.

(* The goal 0 = 0 on reflexivity, and 0 = 1. *)
Definition byte : ty := TInt 8 false.
Definition same : prop := PEq byte (Lit 8 false 0) (Lit 8 false 0).
Definition different : prop := PEq byte (Lit 8 false 0) (Lit 8 false 1).
Lemma empty_is_empty : context_of [] empty_context.
Proof. split; reflexivity. Qed.
Lemma nothing_below : forall n, below n [].
Proof. intros n a c H. discriminate H. Qed.
(* Build the bytes and storage blocks of each concrete argument. No
   representation bound on the caller's objects is supplied by the witness. *)
Ltac concrete_arguments :=
  split; [apply empty_is_empty|];
  do 4 (split; [intro d; reflexivity|]);
  do 3 (split; [apply laid_out_native; vm_compute; reflexivity|]);
  apply laid_out_native; vm_compute; reflexivity.
Lemma plain_same_callable : callable (plain_call same ERefl).
Proof. split; [apply nothing_below|]. concrete_arguments. Qed.
Theorem accepts_somewhere : acceptance_reachable.
Proof. exists (plain_call same ERefl). eexists. split; [apply plain_same_callable|]. vm_compute. reflexivity. Qed.
Theorem refuses_somewhere : rejection_reachable.
Proof.
  exists (plain_call different ERefl). split; [|vm_compute; reflexivity].
  split; [apply nothing_below|]. concrete_arguments.
Qed.

Definition object (a : nat) : place := Place a None [].
Definition held (P : prop) (e : evid certificate) : state :=
  State ([(0, Cell 0 (enc_context [] None)); (1, Cell 0 (enc_of_prop P)); (2, Cell 0 (enc_evid (native_of_evid e)));
         (3, Cell 0 (enc_limits declared_limits))]%nat) 4.
Definition call_by_reference (E : platform) (P : prop) (e : evid certificate) : call :=
  Call E true (Z.to_nat 20000) (held P e) [] None empty_context (native_of_prop P) (native_of_evid e) declared_limits
    (RLoc (object 0)) (RLoc (object 1)) (RLoc (object 2)) (RLoc (object 3)).
Lemma held_below : forall P e, below (next (held P e)) (memory (held P e)).
Proof. intros P e a c H. cbn in *. destruct a as [|[|[|[|a]]]]; [lia..|discriminate H]. Qed.
(* Publishing the quantified goal requires a copy of the boxed proposition. *)
Definition every_byte : prop := PAll byte (PEq byte (Var 0) (Var 0)).
Theorem accepts_by_reference : acceptance_reachable_by_reference.
Proof.
  exists (call_by_reference plain_platform same ERefl). eexists.
  split; [split; [apply held_below|]; concrete_arguments|].
  split; [vm_compute; reflexivity|]. repeat constructor; eexists; reflexivity.
Qed.
Theorem runs_out_of_memory_somewhere : exhaustion_reachable.
Proof.
  exists (call_by_reference (example_platform true) every_byte (EAllI byte ERefl)). eexists.
  split; [split; [apply held_below|]; concrete_arguments|]. vm_compute. reflexivity.
Qed.

(* The platform contracts allow short strings. On this instance, formatting
   a rejection of 0 = 1 exceeds the text limit. The allocator never refuses.
   This witnesses a path in the interpreter, not a limit of a host library. *)
Definition short_strings : platform.
Proof.
  refine {| object_size := fun _ => 16; object_alignment := fun _ => 16;
     row_size := fun _ _ => 64; row_alignment := fun _ _ => 16; shared_size := 32; shared_alignment := 16;
     max_size := fun _ => difference_max / 16; text_limit := 15; inline_text := 15;
     spare := fun _ => 0; grown := fun _ wanted => 2 * wanted; buffer := fun _ => false;
     refuses := fun _ _ _ => false; turn := fun n => n |}%Z; intros;
    first [exists 4%Z; split; [lia | reflexivity] | exists 1%Z; reflexivity
      | vm_compute; intuition discriminate].
Defined.

Theorem text_length_exceeded : length_failure_reachable.
Proof.
  exists (call_by_reference short_strings different ERefl). do 3 eexists.
  split; [split; [apply held_below|]; concrete_arguments|].
  split; cycle 1; vm_compute; reflexivity.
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
