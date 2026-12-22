(* Every Context that define builds is a context of the model, and one with a
   model. So what check publishes under it holds in a model that exists, and
   is never falsity: soundness there does not depend on a premise about the
   context that a caller would have to establish. The Contexts define builds
   are those reached from the default one by runs of define, and what such a
   Context holds is admitted.

   And the orders the machine takes for a group of operands are the
   permutations of the operands. *)
From Stdlib Require Import List Permutation.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear EvidenceReplay ContextAdmission ContextModels
  NativeCxxValue NativeCxxMachine NativeCxxOperands NativeCxxPermutations NativeCxxOrderBridge
  NativeKernelEncoding KernelEntry NativeObligations NativeKernelCheckRefinement.
From CppL Require NativeKernelDefinitionRefinement NativeKernelInputIdentity.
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

(* The definitions a Context holds are read from it alone: no two lists are
   encoded alike. *)
Lemma context_definitions_unique : forall ds ds' revision revision',
  enc_context ds revision = enc_context ds' revision' -> ds = ds'.
Proof.
  intros ds ds' revision revision' E.
  assert (Em : map enc_definition ds = map enc_definition ds') by (unfold enc_context in E; congruence).
  apply (NativeKernelInputIdentity.unique_map _ _ enc_definition); [|exact Em].
  apply Forall_forall. intros d _ e Ee. exact (NativeKernelInputIdentity.definition_identity d e Ee).
Qed.

(* Every Context that define builds holds admitted definitions: the default
   one holds none, and a run of define that returns leaves admitted ones. So
   each call of define in the chain is extendable without a premise about what
   the Context holds. *)
Theorem built_admitted : forall ds, define_builds ds -> admitted (rows_of ds).
Proof.
  intros ds B. induction B as [|x after r ds1 revision Bx IH Hx Run F].
  - exact nothing_admitted.
  - destruct (definition_refinement_suffices NativeKernelDefinitionRefinement.source_definition_refinement
      x after r (Hx IH) Run) as (ds2 & revision' & F' & A).
    rewrite F in F'.
    assert (E : ds1 = ds2) by (apply (context_definitions_unique ds1 ds2 revision revision'); congruence).
    rewrite E. exact A.
Qed.

(* check composed with the runs of define that built its Context. *)
Theorem source_sound_when_built : native_kernel_sound_when_built.
Proof.
  intros c after r published Hc B Run V.
  exact (source_sound_when_admitted c after r published Hc (built_admitted _ B) Run V).
Qed.

Theorem arrangements_permute : arrangements_are_permutations.
Proof.
  intros A us order. split.
  - intros [run H]. exact (arrangement_permutation A us order run H).
  - intro P. exact (every_order A order us P).
Qed.
