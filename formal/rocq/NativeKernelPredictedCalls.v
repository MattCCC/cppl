From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeKernelLogic
  NativeKernelCondition NativeKernelPropositions NativeKernelCheckExits.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* None denotes a substitution failure. An empty optional value returned
   by the kernel is still a normal, encoded result. *)
Definition predicts (p : option rv) r := p = Some r.
Definition predicted_call M j p (m : exec rv) := pure m M j (predicts p) (overflows p).
Definition encoded_prediction {A} (enc : A -> value) (o : option A) :=
  option_map (fun v => RVal (enc v)) o.

Theorem predict_call : forall M j (Q : rv -> Prop) (X : exception_kind -> Prop) p m,
  (forall r, Q r -> predicts p r) -> (forall e, X e -> overflows p e) ->
  pure m M j Q X -> predicted_call M j p m.
Proof.
  intros * Value Except [[s r|s e| |] [End H]];try contradiction.
  - exists (Returned s r). split;[exact End|]. destruct H as [Mem [Le Done]].
    exact (conj Mem (conj Le (Value r Done))).
  - exists (Raised s e). split;[exact End|]. destruct H as [Mem [Le Done]].
    exact (conj Mem (conj Le (Except e Done))).
Qed.

Lemma predict_value : forall M j r m,
  pure m M j (eq r) only_allocation -> predicted_call M j (Some r) m.
Proof. intros * H. refine (predict_call M j _ _ _ _ _ _ H);[intros x <-;reflexivity|intros e Hx;now left]. Qed.

Lemma predict_computed : forall A (enc : A -> value) R o M j m,
  pure m M j (computes o enc R) (overflows o) ->
  predicted_call M j (encoded_prediction enc o) m.
Proof.
  intros * Run. refine (predict_call M j _ _ _ _ _ _ Run).
  - intros r (a & -> & -> & _). reflexivity.
  - intros e [Storage|[Sub ->]];[now left|right;now split].
Qed.

Lemma predict_encoded : forall M j v m, pure m M j (yields v) only_allocation ->
  predicted_call M j (Some (RVal v)) m.
Proof.
  intros * Run. refine (predict_call M j _ _ _ _ _ _ Run).
  - intros x ->. reflexivity.
  - intros e H. now left.
Qed.

Lemma predict_prop : forall M j P m, pure m M j (states P) only_allocation ->
  predicted_call M j (Some (RVal (NativeKernelEncoding.enc_of_prop P))) m.
Proof.
  intros * Run. refine (predict_call M j _ _ _ _ _ _ Run).
  - intros r [-> _]. reflexivity.
  - intros e H. now left.
Qed.

Lemma predict_result : forall m M j p s x, predicted_call M j p m ->
  ends m (State M j) (Returned s x) -> memory s = M /\ j <= next s /\ p = Some x.
Proof.
  intros * [o [[d Run] Post]] [h End]. specialize (Run (h+d) ltac:(lia)).
  rewrite (End (h+d) ltac:(lia)) in Run. injection Run as <-. exact Post.
Qed.

Lemma predict_exception : forall m M j p s e, predicted_call M j p m ->
  ends m (State M j) (Raised s e) -> memory s = M /\ j <= next s /\ overflows p e.
Proof.
  intros * [o [[d Run] Post]] [h End]. specialize (Run (h+d) ltac:(lia)).
  rewrite (End (h+d) ltac:(lia)) in Run. injection Run as <-. exact Post.
Qed.

Theorem predict_unique : forall a b M j k p s t x y,
  predicted_call M j p a -> predicted_call M k p b ->
  ends a (State M j) (Returned s x) -> ends b (State M k) (Returned t y) ->
  x = y /\ memory s = memory t /\ j <= next s /\ k <= next t.
Proof.
  intros * A B L R.
  destruct (predict_result _ _ _ _ _ _ A L) as [S [J X]].
  destruct (predict_result _ _ _ _ _ _ B R) as [T [K Y]].
  repeat split;congruence.
Qed.

Theorem predict_storage : forall a b M j k p s t x e,
  predicted_call M j p a -> predicted_call M k p b ->
  ends a (State M j) (Returned s x) -> ends b (State M k) (Raised t e) ->
  only_allocation e.
Proof.
  intros * A B L R.
  destruct (predict_result _ _ _ _ _ _ A L) as [_ [_ ->]].
  destruct (predict_exception _ _ _ _ _ _ B R) as [_ [_ [H|[_ Bad]]]];[exact H|discriminate].
Qed.
