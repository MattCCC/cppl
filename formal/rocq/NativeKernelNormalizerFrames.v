(* The depth guard is evaluated in the last frame. A stale
   limits pointer has no budget. Each level may choose its own
   integer and floating operation orders. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes NativeKernelNormalizationSubstitute
  NativeCxxPlatform NativeKernelNormalizationLeaves NativeKernelComparisonMoves
  NativeKernelExchangeOrder NativeKernelFloatSchedule NativeKernelNormalizerTargets NativeKernelNormalizerStep
  NativeKernelNormalizerComposite.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition available_frames (M : heap) p z :=
  match fetch M p with
  | Some (VObj tag fields) =>
      if Pos.eqb tag C_CoreLimits then match field_get F_max_term_depth fields with
      | Some (VInt (KU 32) n) => S (S (Z.to_nat n) - Z.to_nat z)
      | _ => 0
      end else 0
  | _ => 0
  end.

Theorem frames_for_limits : forall M p L z,
  fetch M p = Some (enc_limits L) ->
  available_frames M p z = S (S (max_term_depth L) - Z.to_nat z).
Proof.
  intros * Read. unfold available_frames. rewrite Read.
  change (S (S (Z.to_nat (Z.of_nat (max_term_depth L))) - Z.to_nat z) =
    S (S (max_term_depth L) - Z.to_nat z)). now rewrite Nat2Z.id.
Qed.

Lemma last_guard : forall M p L z,
  fetch M p = Some (enc_limits L) -> max_term_depth L < Z.to_nat z ->
  available_frames M p z = 1.
Proof. intros * Read Past. rewrite (frames_for_limits _ _ _ _ Read). lia. Qed.

Theorem next_level : forall M N p q L z,
  fetch M p = Some (enc_limits L) -> fetch N q = Some (enc_limits L) ->
  (0 <= z)%Z -> Z.to_nat z <= max_term_depth L ->
  available_frames M p z = S (available_frames N q (z+1)%Z).
Proof.
  intros * Read Child Nonneg Current.
  rewrite (frames_for_limits _ _ _ _ Read), (frames_for_limits _ _ _ _ Child). lia.
Qed.

Lemma wrong_receiver : forall M p tag fields z,
  fetch M p = Some (VObj tag fields) -> tag <> C_CoreLimits ->
  available_frames M p z = 0.
Proof.
  intros * Read Other. unfold available_frames. rewrite Read.
  now rewrite (proj2 (Pos.eqb_neq _ _) Other).
Qed.

Lemma stale_budget : forall M p c z,
  lookup (root p) M = Some c -> current p c = false ->
  available_frames M p z = 0.
Proof. intros * C Gone. unfold available_frames, fetch. now rewrite C, Gone. Qed.

Section Evaluation.
Variables (E : platform) (ints floats : nat -> dispatch).
Fixpoint normalizer_frames height : normalizer :=
  match height with
  | O => fun _ => undefined
  | S j => normalizer_step E (normalizer_frames j) (at_primitive_entry (ints j)) (at_primitive_entry (floats j))
  end.

Definition live_normalizer : normalizer := fun args =>
  match args with
  | [_; _; RLoc p; _; RVal (VInt _ z)] =>
      fun d s => normalizer_frames (available_frames (memory s) p z) args d s
  | _ => undefined
  end.

Example missing_limits : forall M p a b q l z n d, fetch M p = None ->
  live_normalizer [a;b;RLoc p;q;RVal (VInt l z)] d (State M n) = Some Undefined.
Proof. intros * Gone. cbn [live_normalizer memory]. unfold available_frames. now rewrite Gone. Qed.

Hypothesis Integer : forall j, integer_dispatch_ok (ints j).
Hypothesis Float : forall j, float_dispatch_ok (floats j).

Theorem frames_valid : forall j, normalizes_below E (normalizer_frames j) j.
Proof using Integer Float.
  induction j as [|j IH]; [apply empty_budget|].
  exact (normalize_layer E _ _ _ j (Integer j) (Float j) IH).
Qed.

Definition normalizer_case : normalizer -> term -> Prop :=
  ltac:(let T := eval unfold norm_case in (norm_case E) in
        let lifted := eval pattern (kernel E normalize_id) in T in
        lazymatch lifted with ?f _ => exact f end).

Theorem normalization_from_limits : forall t, normalizer_case live_normalizer t.
Proof using Integer Float.
  intros t pa pb pc q l z ds r L st M n B Fa Hds Fb Ht Fc HL HD Hdk Lq Hst Ra Rb Rc.
  pose proof (frames_for_limits _ _ _ z Fc) as Size.
  destruct (frames_valid (available_frames M pc z) t pa pb pc q l z ds r L st M n
    B Fa Hds Fb Ht Fc HL HD Hdk Lq Hst Ra Rb Rc ltac:(lia))
    as (o & End & Post). exists o. split; [exact End|exact Post].
Qed.
End Evaluation.
