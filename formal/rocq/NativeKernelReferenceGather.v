From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelReferenceActivation NativeKernelTransferCheck.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Read all the locations at the entry store. We use this result only
   for inspections, which cannot allocate or update an earlier place. *)
Fixpoint gather d s (us : list operand) : option (list rv) :=
  match us with
  | [] => Some []
  | u::tail =>
    match act u d s with
    | Some (Returned _ r) => option_map (cons r) (gather d s tail)
    | _ => None
    end
  end.

Theorem gather_exact : forall d s us, Forall (inspection d s) us ->
  forall k : list rv -> exec rv,
  in_turn false us k d s =
    match gather d s us with Some rs => k rs d s | None => Some Undefined end.
Proof.
  intros * Ins. induction Ins as [|u us U More IH]; intros k; [reflexivity|].
  cbn [in_turn gather]. unfold chain. destruct U as [[r Run]|Bad]; [rewrite Run|now rewrite Bad].
  rewrite IH. now destruct (gather d s us).
Qed.

Lemma gather_length : forall d s us rs,
  gather d s us = Some rs -> length us = length rs.
Proof.
  intros d s us. induction us as [|u us IH]; intros rs G; cbn [gather] in G.
  - now injection G as <-.
  - destruct (act u d s) as [[t r| | |]|]; try discriminate.
    destruct (gather d s us) as [tail|]; [|discriminate].
    injection G as <-. cbn [length]. now rewrite (IH tail eq_refl).
Qed.

Lemma gather_places : forall d s xs, Forall (ref_operand d s) xs ->
  forall rs, gather d s (map snd xs) = Some rs -> forallb place_input rs = true.
Proof.
  intros * Good. induction Good as [|a xs Here More IH]; intros rs Read; cbn [map gather] in Read.
  - now injection Read as <-.
  - destruct Here as [_ [[[r Run]|Bad] Direct]]; [rewrite Run in Read|rewrite Bad in Read; discriminate].
    destruct (gather d s (map snd xs)) as [tail|]; [|discriminate].
    injection Read as <-. cbn [forallb]. now rewrite (Direct r Run),(IH tail eq_refl).
Qed.

Lemma gather_kinds : forall d s xs, Forall (ref_operand d s) xs ->
  forallb (fun p => is_reference (par_type p)) (map fst xs) = true.
Proof.
  intros * Good. induction Good as [|a xs Here More IH]; [reflexivity|].
  cbn [map forallb]. now rewrite (proj1 Here), IH.
Qed.

Lemma gather_missing : forall d s us, Forall (inspection d s) us ->
  (gather d s us = None <-> exists u, In u us /\ act u d s = Some Undefined).
Proof.
  intros * Good. induction Good as [|u us Here More IH].
  - split; [discriminate|intros [v [[] _]]].
  - cbn [gather]. destruct Here as [[r Run]|Bad].
    + rewrite Run. split.
      * destruct (gather d s us); [discriminate|].
        intros _. destruct (proj1 IH eq_refl) as (v & Member & U). exists v. split; [now right|assumption].
      * intros [v [[Eq|Member] U]]; [subst v; congruence|].
        rewrite (proj2 IH (ex_intro _ v (conj Member U))). reflexivity.
    + rewrite Bad. split; [intros; exists u; split; [now left|exact Bad]|reflexivity].
Qed.
