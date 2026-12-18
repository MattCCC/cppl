From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker Linear LinearCanonical CheckedSubstitution
  NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory
  NativeKernelFactRange NativeKernelFactReplay NativeKernelEvidence NativeKernelChecker NativeKernelCheckLin
  NativeKernelFactEvidence NativeKernelFactSystem NativeKernelLinearSystemMain
  NativeKernelFactLifetime NativeKernelFactConsumption NativeKernelFrameBufferCheck
  NativeKernelFactProjection NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend NativeKernelFactLayout
  NativeKernelFactTeardown NativeKernelFactScope NativeKernelPropositions NativeKernelLogic.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The same two checker stacks stay live across every fact. They are
   installed once, above the reserved buffer and the proof. Only their
   generations may change on a normal return from a recursive call. *)
Definition row_context ds L G H depth :=
  context_fits ds /\ limits_fit L /\ (Z.of_nat (max_term_depth L) < 4294967295)%Z /\
  every ty_fits G /\ fits_size (length G) /\ every premise_fits H /\
  fits_size (length H) /\ (Z.of_nat depth < 4294967296)%Z.

Definition on_top n l a (M : heap) := (S n, a) :: (n, l) :: M.
Definition stacks_for n gl ga G H M :=
  on_top n (Cell gl (locals_value G)) (Cell ga (premises_value H)) M.
Definition fact_context ds rev := RVal (enc_context ds rev).
Definition fact_limits L := RVal (enc_limits L).

Lemma shared_row_state : forall ds rev L G H depth n gl ga M j,
  row_context ds L G H depth -> below n M -> S (S n) <= j ->
  proof_state ds L G H (fact_context ds rev) (fact_limits L)
    n (S n) (stacks_for n gl ga G H M) j.
Proof.
  intros ds rev L G H depth n gl ga M j [Ctx [Fit [Max [Types [Size [Prem [Num _]]]]]]] B Time.
  split.
  - apply below_cons; [apply below_cons; [eapply below_later; [exact B|lia]|lia]|lia].
  - split; [split; [exact Ctx|now exists rev]|].
    split; [exact (conj Fit eq_refl)|]. split; [exact Max|]. split; [lia|].
    split; [exists gl; apply lookup_there; [apply lookup_cons_eq|lia]|].
    split; [exists ga; apply lookup_cons_eq|]. split; [exact Types|]. split; [exact Size|]. split; [exact Prem|]. now split.
Qed.

Lemma update_top : forall n l a M x y,
  update n x (update (S n) y (on_top n l a M)) = on_top n x y M.
Proof.
  intros. unfold on_top. assert (U : forall i (z w : cell) rest, update i w ((i,z)::rest) = (i,w)::rest).
  { intros. cbn [update]. now rewrite Nat.eqb_refl. }
  rewrite U, update_cons by lia. now rewrite U.
Qed.

Lemma top_normal : forall n gl ga G H M s,
  framed (stacks_for n gl ga G H M) n (S n) (locals_value G) (premises_value H) s ->
  exists h i, memory s = stacks_for n h i G H M.
Proof. intros * [h [i Eq]]. exists h, i. unfold stacks_for in *. now rewrite Eq, update_top. Qed.

Lemma top_exception : forall n gl ga G H M s,
  disturbed (stacks_for n gl ga G H M) n (S n) s ->
  exists l a, memory s = on_top n l a M.
Proof.
  intros * (h & x & i & y & Eq). exists (Cell h x), (Cell i y).
  unfold stacks_for in Eq. now rewrite Eq, update_top.
Qed.

Lemma stacked_input : forall fs k n gl ga G H M, input_proof M fs k -> below n M ->
  input_proof (stacks_for n gl ga G H M) fs k.
Proof.
  intros * Inp B. pose proof (B _ _ Inp).
  apply lookup_there; [apply lookup_there; [exact Inp|lia]|lia].
Qed.

Definition evidence_at i := member (fact_row_at i) F_evidence.

Lemma fact_parts : forall fs k M i p e, input_proof M fs k -> nth_error fs i = Some (p,e) ->
  fetch M (proposition_at i) = Some (enc_prop p) /\
  fetch M (evidence_at i) = Some (box (enc_evid e)).
Proof.
  intros fs k M i p e Inp At. split.
  - eapply read_fact; [exact Inp|]. unfold statements. now rewrite !nth_error_map, At.
  - unfold input_proof in Inp. unfold fetch, evidence_at, member, fact_row_at.
    cbn [root]. rewrite Inp.
    change (match nth_error (fact_rows fs) i with
            | Some r => path_get [PField F_evidence] r | None => None end = Some (box (enc_evid e))).
    unfold fact_rows. rewrite nth_error_map, At. reflexivity.
Qed.

Definition equality_node v :=
  match v with VAlt 0 _ => true | _ => false end.

Lemma eq_node_correct : forall P, equality_node (enc_prop_node (native_of_prop P)) = is_eq P.
Proof. destruct P; reflexivity. Qed.
