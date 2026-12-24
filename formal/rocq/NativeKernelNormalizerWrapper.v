(* The caller supplies three references. The entry wrapper creates
   the step counter and starts normalization at depth zero. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes NativeKernelNormalizationSubstitute
  NativeCxxPlatform NativeKernelNormalizationLeaves NativeKernelComparisonMoves
  NativeKernelExchangeOrder NativeKernelFloatSchedule NativeKernelNormalizerTargets NativeKernelNormalizerStep
  NativeKernelNormalizerComposite NativeKernelNormalizerFrames NativeKernelNormalization.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Abbreviation normalize_public := ltac:(function_number "kernel/src/context.cpp"
  "normalize" 0) (only parsing).

Definition normalize_entry (E : platform) : normalizer -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c => kernel_body E (kernel E) normalize_public [a;b;c]) in
        let body := eval residual in src in
        let lifted := eval pattern (kernel E normalize_id) in body in
        lazymatch lifted with ?f _ => exact f end).

Definition normalize_call (checked : platform -> normalizer) E : normalizer :=
  fun args => match args with
  | [a;b;c] => normalize_entry E (checked E) a b c
  | _ => undefined
  end.

Theorem normalize_wrapper_source : forall E a b c,
  normalize_call (fun F => kernel F normalize_id) E [a;b;c] =
    kernel_body E (kernel E) normalize_public [a;b;c].
Proof. reflexivity. Qed.

Definition normalization_api : (platform -> normalizer) -> Prop :=
  fun f => forall E a b c ds t L M n,
    below n M -> context_at M a ds -> gives M b (enc_of_term t) ->
    term_fits t -> limits_at M c L ->
    pure (f E [a;b;c]) M n
      (expects (RClass C_Term) enc_of_term (fun u => term_fits u /\
        u = norm (signature_of ds) (body_of ds) (S (max_term_depth L)) t)) only_allocation.

Lemma original_normalization_api :
  normalization_api (fun E => kernel E normalize_public) = normalize_refines.
Proof. reflexivity. Qed.

Theorem normalize_using : forall run : platform -> normalizer,
  (forall E t, normalizer_case (run E) t) -> normalization_api (normalize_call run).
Proof.
  intros run Checked.
  intros refuse a b c ds t L M n B [Hds [r Ga]] Gb Ht [HL Gc].
  pose proof HL as HL'. destruct HL' as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6). numerals.
  unfold normalize_call. cbv beta iota delta [normalize_entry]. repeat bind. shapes. known_members. numerals.
  crun. all: try (leave; errors).
  (* The handler of std::bad_variant_access lets the failure of a request for storage pass. *)
  all: try solve [uncaught_storage; leave; first [assumption | reflexivity]].
  all: lazymatch goal with |- wp (?run [RLoc ?pa; RLoc ?pb; RLoc ?pc; RLoc (at_cell ?q); RVal (VInt ?l ?z)]) _ _ (State ?N ?k) =>
    repeat match goal with
    | Bound : below ?m ?store, Read : fetch ?store ?p = Some _ |- _ =>
        lazymatch goal with _ : root p < m |- _ => fail
          | _ => pose proof (fetch_root_below _ _ _ _ Bound Read) end
    end;
    eapply wp_mono;
    [ eapply (Checked refuse t pa pb pc q l z ds r L 0%Z N k);
      [ below_tac | fetch_tac | assumption | fetch_tac | assumption | fetch_tac | assumption
      | numerals; lia | eauto with kernel_specs | lookup_tac | unfold fits_word; lia
      | cbn [root at_cell] in *; lia | cbn [root at_cell] in *; lia | cbn [root at_cell] in *; lia ]
    | let s0 := fresh "s" in let r0 := fresh "r" in let st := fresh "st" in let Hs := fresh "Hs" in let Lt := fresh "Lt" in
      let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros s0 r0 [(st & Hs & Lt & Et) Y]; destruct s0 as [mt nt]; cbn [memory next] in Et, Lt; subst mt; rewrite update_head
    | let s0 := fresh "s" in let r0 := fresh "e" in let st := fresh "st" in let Hs := fresh "Hs" in let Lt := fresh "Lt" in
      let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros s0 r0 [(st & Hs & Lt & Et) Y]; destruct s0 as [mt nt]; cbn [memory next] in Et, Lt; subst mt; rewrite update_head ] end.
  all: crun. all: try (leave; first [assumption | reflexivity | errors]).
  all: try solve [uncaught_storage; leave; first [assumption | reflexivity]].
  all: try (leave; left; eexists; split; [reflexivity|];
            match goal with HT : term_fits ?T /\ ?T = _ |- _ => cbn [Z.to_nat] in HT; rewrite ?Nat.sub_0_r in HT; exact HT end).
Qed.

Theorem normalize_with_depth : forall ints floats,
  (forall j, integer_dispatch_ok (ints j)) -> (forall j, float_dispatch_ok (floats j)) ->
  normalization_api (normalize_call (fun E => live_normalizer E ints floats)).
Proof.
  intros ints floats Int Float. apply normalize_using.
  intros E t. exact (normalization_from_limits E ints floats Int Float t).
Qed.
