(* Every Context that define builds is a context of the model, and one with a
   model. So what check publishes under it holds in a model that exists, and
   is never falsity: soundness there does not depend on a premise about the
   context that a caller would have to establish.

   And the orders the machine takes for a group of operands are the
   permutations of the operands. *)
From Stdlib Require Import List Permutation.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear EvidenceReplay ContextAdmission ContextModels
  NativeCxxValue NativeCxxMachine NativeCxxOperands NativeCxxPermutations NativeCxxOrderBridge
  NativeKernelEncoding KernelEntry NativeObligations NativeKernelCheckRefinement.
Import ListNotations.

(* A Context holds no definitions to begin with. *)
Theorem nothing_admitted : nothing_is_admitted.
Proof. constructor. Qed.

(* The admitted definitions themselves are a context: each result type is
   supported and each body has its type over the whole list. *)
Theorem admitted_context_exists : admitted_contexts_exist.
Proof. intros ds A. exists (admitted_context (rows_of ds) A). split; intro d; reflexivity. Qed.

Theorem admitted_context_has_model : admitted_contexts_have_models.
Proof. intros ds C A [Sig Body]. exact (admitted_models (rows_of ds) C A Sig Body). Qed.

(* The model is there, so consistency needs no premise that one exists. *)
Theorem source_sound_when_admitted : native_kernel_sound_when_admitted.
Proof.
  intros c after r published Hc A Run V.
  assert (M : inhabited (model (model_context c))).
  { destruct Hc as (_ & Ctx & _). exact (admitted_context_has_model _ _ A Ctx). }
  split; [exact M|]. split.
  - exact (source_consistency c after r published Hc Run V M).
  - exact (source_soundness c after r published Hc Run V).
Qed.

Theorem arrangements_permute : arrangements_are_permutations.
Proof.
  intros A us order. split.
  - intros [run H]. exact (arrangement_permutation A us order run H).
  - intro P. exact (every_order A order us P).
Qed.
