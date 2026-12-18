(* A parameter bound to an existing object retains its exact place,
   including generation and path. Only a value acquires a temporary
   cell. Record the allocation and the next free cell for each binding. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes NativeKernelUnder NativeKernelValidation
  NativeKernelRefutes NativeKernelContextAgreement KernelEntry NativeObligations NativeKernelSoundness
  NativeCxxPlatform NativeKernelAcceptance.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition binding_at (r : rv) (v : value) (M : heap) n (N : heap) m p :=
  match r with
  | RVal w => w = v /\ p = at_cell n /\ N = (n, Cell 0 v) :: M /\ m = S n
  | RLoc q | RMove q => p = q /\ N = M /\ m = n
  end.

Lemma public_binding : forall A refuse layout t r v (k : place -> exec A) M n P X,
  below n M -> argument_is (State M n) v r -> initialize refuse layout t v = ret v ->
  (t = RAny \/ has_type t v = true) ->
  (forall M' p n', below n' M' -> n <= n' -> extends M M' -> fetch M' p = Some v ->
     binding_at r v M n M' n' p -> pure (k p) M' n' P X) ->
  pure (bind_reference refuse layout t r k) M n P X.
Proof.
  intros A refuse layout t r v k M n P X B G Init T K.
  assert (Place : forall p, argument_is (State M n) v (RLoc p) -> fetch M p = Some v).
  { intros p Ap. specialize (Ap 0). cbn [read] in Ap. unfold load in Ap. cbn [memory] in Ap.
    destruct (fetch M p) as [[]|]; try discriminate; injection Ap as ->; reflexivity. }
  destruct r as [w|p|p].
  { specialize (G 0). cbn in G. injection G as ->.
    unfold bind_reference. rewrite Init. apply wp_chain_ret, wp_cell.
    eapply wp_mono; [apply (K ((n, Cell 0 v) :: M) (at_cell n) (S n)) | |].
    + apply below_cons; [eapply below_later; eauto | lia].
    + lia.
    + eapply extends_cons; eauto using extends_refl.
    + apply fetch_here.
    + repeat split.
    + intros [m u] x [Em [Hu Hx]]. cbn in *. subst. cbn. repeat split; [cbn; lia | exact Hx].
    + intros [m u] x [Em [Hu Hx]]. cbn in *. subst. cbn. repeat split; [cbn; lia | exact Hx].
  }
  all: assert (H : pure (k p) M n P X) by
    (apply K; [exact B|lia|apply extends_refl|exact (Place p G)|repeat split]).
  all: change (pure (bind_reference refuse layout t (RLoc p) k) M n P X).
  all: unfold pure, bind_reference; destruct T as [->|T]; [returns_by H|].
  all: assert (Hp : wp (chain (peek p) (fun v0 => if has_type t v0 || match v0 with VMoved => true | _ => false end
                                            then k p else undefined)) (returns M n P) (returns M n X) (State M n))
    by (apply wp_chain; eapply wp_peek; [exact (Place p G)|]; rewrite T; returns_by H).
  all: destruct t; try exact Hp; returns_by H.
Qed.

Lemma record_return : forall A (m : exec A) (Q : state -> A -> Prop) X s,
  wp m (fun u x => ends m s (Returned u x) -> Q u x) X s ->
  wp m Q X s.
Proof.
  intros A m Q X s [o [Run Answer]]. exists o. split; [exact Run|].
  destruct o; auto.
Qed.
