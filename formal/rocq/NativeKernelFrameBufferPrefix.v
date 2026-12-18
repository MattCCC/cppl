(* The interleaving follows matching, supported universal introductions
   up to the configured depth. The first other case belongs to the
   captured validator and checker, including malformed evidence. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferCheck NativeKernelEvidence
  NativeKernelPropositions NativeKernelCheckRefinement NativeKernelFrameBufferNested NativeKernelFrameBufferStart
  NativeKernelFrameBufferValidation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition match_body (T : ty) (k : native_evid) :=
  match k with
  | NEAllI raw e =>
      match type_of_native raw with
      | Some U => if andb (ty_ok T) (ty_eqb T U) then Some e else None
      | None => None
      end
  | _ => None
  end.

Lemma match_body_some : forall T k e, match_body T k = Some e ->
  ty_ok T = true /\ k = NEAllI (encode_native_type T) e.
Proof.
  intros T k e. destruct k; try discriminate. unfold match_body.
  destruct (type_of_native T0) as [U|] eqn:Raw; [|discriminate].
  destruct (andb (ty_ok T) (ty_eqb T U)) eqn:Test; [|discriminate].
  apply Bool.andb_true_iff in Test as [Adm Same]. apply ty_eqb_eq in Same.
  injection 1 as <-. subst U. rewrite (encoded_type _ _ Raw). auto.
Qed.

Fixpoint peel (P : prop) (k : native_evid) (budget : nat) {struct P} : list ty * prop * native_evid :=
  match P, budget with
  | PAll T Q, S n =>
      match match_body T k with
      | Some e => let '(ts, R, a) := peel Q e n in (T :: ts, R, a)
      | None => ([], P, k)
      end
  | _, _ => ([], P, k)
  end.

Lemma peel_exact : forall P k budget ts Q e, peel P k budget = (ts, Q, e) ->
  P = quantified ts Q /\ k = introductions ts e /\ admissible ts /\ length ts <= budget.
Proof.
  induction P; intros k budget ts Q e; cbn [peel];
    try (injection 1 as <- <- <-; split; [reflexivity|]; split; [reflexivity|]; split; [constructor|cbn; lia]).
  destruct budget as [|n]; [injection 1 as <- <- <-; repeat split; constructor|].
  destruct (match_body t k) as [a|] eqn:Match; [|injection 1 as <- <- <-; repeat split; first [apply Nat.le_0_l|constructor]].
  destruct (peel P a n) as [[us R] b] eqn:Tail. injection 1 as <- <- <-.
  destruct (IHP _ _ _ _ _ Tail) as [-> [-> [OK Len]]].
  destruct (match_body_some _ _ _ Match) as [Good ->]. split; [reflexivity|]. split; [reflexivity|].
  split; [now constructor|now apply le_n_S].
Qed.

Lemma peel_layers : forall ts Q e, admissible ts ->
  peel (quantified ts Q) (introductions ts e) (length ts) = (ts, Q, e).
Proof.
  intros ts Q e Types. induction Types as [|T ts Good Tail IH].
  - destruct Q; reflexivity.
  - cbn [quantified introductions peel length match_body].
    rewrite type_of_encoded, Good, ty_eqb_refl. cbn [andb]. now rewrite IH.
Qed.

Example peel_unsupported :
  peel (PAll (TInt 0 false) PFalse) (NEAllI (encode_native_type (TInt 0 false)) NERefl) 1 =
  ([], PAll (TInt 0 false) PFalse, NEAllI (encode_native_type (TInt 0 false)) NERefl).
Proof. reflexivity. Qed.

Example peel_mismatch :
  let bad := NEAllI (encode_native_type (TInt 8 true)) (NEHyp 0) in
  peel (PAll u1 (PAll u1 PFalse)) (NEAllI (encode_native_type u1) bad) 2 =
  ([u1], PAll u1 PFalse, bad).
Proof. reflexivity. Qed.

Example peel_depth :
  peel (quantified [u1; u1] PFalse) (introductions [u1; u1] (NEHyp 0)) 1 =
    ([u1], PAll u1 PFalse, introductions [u1] (NEHyp 0)).
Proof. reflexivity. Qed.
