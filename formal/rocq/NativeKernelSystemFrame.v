(* Only replace the resolved arithmetic_system call. Keep the captured
   loop over facts, recursive check, refutation and failure paths. *)
From Stdlib Require Import String List.
From CppL Require Import NativeCxxPlatform NativeCxxValue NativeCxxMachine
  NativeCxxOperandSelection NativeKernelProgram NativeKernelInterface
  NativeKernelBranchOrder NativeKernelQueryFrame NativeKernelLinearSystemMain
  NativeKernelAdmissionQueries NativeKernelTranslationQueries NativeKernelTruthQueries.
Import ListNotations.
Local Open Scope string_scope.

Inductive linear_order :=
| AdmissionOrder (pick : selection)
| TranslationOrder (admission : option selection) (bounds conversions : selection)
                   (types : option selection)
| ConditionOrder (admission : option selection) (facts goal : condition_order).

Definition system_target (E : platform) (order : option linear_order) :=
  match order with
  | None => kernel E (linear_function "arithmetic_system" 0)
  | Some (AdmissionOrder pick) => system_dispatch E (admission_call E (Some pick))
  | Some (TranslationOrder admission bounds conversions types) =>
      selected_translation E admission bounds conversions types
  | Some (ConditionOrder admission facts goal) => selected_conditions E admission facts goal
  end.

(* Factor the target out of the existing interface. This also keeps
   the exceptional postcondition identical for the two executions. *)
Definition system_contract (E : platform) : (list rv -> exec rv) -> Prop :=
  ltac:(let T := type of (NativeKernelCheckRefinement.arithmetic_system_ok E) in
        let call := constr:(kernel E (linear_function "arithmetic_system" 0)) in
        let lifted := eval pattern call in T in
        lazymatch lifted with ?f _ => exact f end).

Lemma target_system : arithmetic_system_refines ->
  forall E order, system_contract E (system_target E order).
Proof.
  intros Original E [plan|]; [|exact (Original E)].
  intros a b c d e ds Fs P L G M n B C F A D U S T V.
  destruct plan as [pick|admission bounds conversions types|admission facts goal].
  - exact (queried_system (Some pick) E a b c d e ds Fs P L G M n
      B C (or_introl F) A D U S T V).
  - exact (queried_translation admission bounds conversions types E a b c d e ds Fs P L G M n
      B C (or_introl F) A D U S T V).
  - exact (queried_conditions admission facts goal E a b c d e ds Fs P L G M n
      B C (or_introl F) A D U S T V).
Qed.

Theorem selected_system : forall E order, system_contract E (system_target E order).
Proof. apply target_system. exact NativeKernelCheckRefinement.arithmetic_system_ok. Qed.

Example missing_system_locals : forall E pick a b c d,
  system_target E (Some pick) [a;b;c;d] = undefined.
Proof. intros E [pick|admission bounds conversions types|admission facts goal]; reflexivity. Qed.

Definition system_body E pick child fp ip traversal orders queries :
    (list rv -> exec rv) -> list rv -> exec rv :=
  ltac:(let src := eval lazy beta iota zeta delta [query_frame query_body] in
          (query_frame E pick child fp ip traversal orders queries) in
        let call := constr:(kernel E (linear_function "arithmetic_system" 0)) in
        let lifted := eval pattern call in src in
        lazymatch lifted with ?body _ => exact body end).

Definition system_frame E pick child fp ip traversal orders queries order :=
  system_body E pick child fp ip traversal orders queries (system_target E order).

Lemma original_system_frame : forall E pick child fp ip traversal orders queries,
  system_frame E pick child fp ip traversal orders queries None =
  query_frame E pick child fp ip traversal orders queries.
Proof. reflexivity. Qed.
