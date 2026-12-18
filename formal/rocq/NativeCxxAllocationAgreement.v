(* Comparing successful runs under different allocation policies. A
   non-storage exception can be caught and influence the answer, so it
   must agree too. Whether a run is defined, terminates, or runs out of
   storage is a separate obligation discharged by total correctness. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic.
Import ListNotations.
Local Open Scope exec_scope.

Definition stops {A} (o : option (outcome state A)) : Prop :=
  match o with
  | Some (Returned _ _) => False
  | Some (Raised _ e) => storage_failure e = true
  | _ => True
  end.

Definition compatible {A} (x y : option (outcome state A)) : Prop :=
  x = y \/ stops x \/ stops y.

Definition agrees {A} d (m m' : exec A) := forall s, compatible (m d s) (m' d s).

Lemma same_execution : forall A d (m : exec A), agrees d m m.
Proof. intros A d m s. now left. Qed.

Theorem successful_agreement : forall A (m m' : exec A) s t t' a b,
  (forall d, agrees d m m') -> ends m s (Returned t a) -> ends m' s (Returned t' b) ->
  t = t' /\ a = b.
Proof.
  intros A m m' s t t' a b Both [i R] [j R'].
  pose proof (Both (i+j) s) as H. rewrite (R (i+j) ltac:(lia)), (R' (i+j) ltac:(lia)) in H.
  destruct H as [Eq|[No|No]]; [now injection Eq | contradiction | contradiction].
Qed.

Section Comparison.
Variable d : nat.

Lemma agree_chain : forall A B (m m' : exec A) (f f' : A -> exec B),
  agrees d m m' -> (forall a, agrees d (f a) (f' a)) ->
  agrees d (chain m f) (chain m' f').
Proof.
  intros A B m m' f f' H F s. unfold chain.
  destruct (H s) as [->|[X|Y]].
  - destruct (m' d s) as [[t a| | |]|]; try now left. apply F.
  - right; left. destruct (m d s) as [[]|]; first [contradiction | exact X].
  - right; right. destruct (m' d s) as [[]|]; first [contradiction | exact Y].
Qed.

Lemma agree_catching : forall A (m m' : exec A) h h',
  agrees d m m' ->
  (forall e, match h e, h' e with
             | Some k, Some k' => storage_failure e = false /\ agrees d k k'
             | None, None => True | _, _ => False end) ->
  agrees d (catching m h) (catching m' h').
Proof.
  intros A m m' h h' H K s. unfold catching.
  destruct (H s) as [->|[X|Y]].
  - destruct (m' d s) as [[|t e| |]|]; try now left.
    specialize (K e). destruct (h e), (h' e); try contradiction; [apply (proj2 K)|now left].
  - right; left. destruct (m d s) as [[|t e| |]|]; try exact X.
    specialize (K e). destruct (h e), (h' e); try contradiction; [destruct K as [Bad _]; cbn [stops] in X; congruence|exact X].
  - right; right. destruct (m' d s) as [[|t e| |]|]; try exact Y.
    specialize (K e). destruct (h e), (h' e); try contradiction; [destruct K as [Bad _]; cbn [stops] in Y; congruence|exact Y].
Qed.

Lemma agree_quiet : forall A (m m' : exec A), agrees d m m' -> agrees d (quiet m) (quiet m').
Proof.
  intros A m m' H s. unfold quiet. destruct (H s) as [->|[X|Y]]; [now left|right; left|right; right].
  - destruct (m d s) as [[]|]; first [assumption | exact I].
  - destruct (m' d s) as [[]|]; first [assumption | exact I].
Qed.

Lemma agree_cell : forall A v (k k' : place -> exec A),
  (forall p, agrees d (k p) (k' p)) -> agrees d (with_cell v k) (with_cell v k').
Proof.
  intros A v k k' K s. unfold with_cell.
  specialize (K (at_cell (next s)) (State ((next s, Cell 0 v) :: memory s) (S (next s)))).
  cbv zeta. destruct K as [->|[X|Y]]; [now left|right; left|right; right].
  - destruct (k _ _ _) as [[|t e| |]|]; try contradiction; try exact X.
    destruct (release (next s) t); [exact X|exact I].
  - destruct (k' _ _ _) as [[|t e| |]|]; try contradiction; try exact Y.
    destruct (release (next s) t); [exact Y|exact I].
Qed.

Lemma agree_acquire : forall E F ds, agrees d (acquire E ds) (acquire F ds).
Proof.
  intros E F ds s. unfold acquire.
  destruct (serve E (next s) 0 ds) eqn:L; [right; left; exact (serve_kind _ _ _ _ _ L)|].
  destruct (serve F (next s) 0 ds) eqn:R; [right; right; exact (serve_kind _ _ _ _ _ R)|now left].
Qed.

End Comparison.
