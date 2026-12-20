(* A replayable witness for each edit of the caller store. Record the
   actual reply to a storage request, including the exception payload. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
Import ListNotations.
Local Open Scope nat_scope.

Definition reply_decision (a b : option exception_kind) : {a = b} + {a <> b}.
Proof. repeat decide equality. Defined.

Definition same_reply a b := if reply_decision a b then true else false.

Lemma same_reply_exact : forall a b, same_reply a b = true <-> a = b.
Proof.
  intros a b. unfold same_reply. destruct (reply_decision a b); split; congruence.
Qed.

Definition same_caller s t :=
  Nat.eqb (next s) (next t) && heap_same (memory s) (memory t).

Lemma same_caller_exact : forall s t, same_caller s t = true <-> s = t.
Proof.
  intros [M n] [N m]. unfold same_caller. cbn [next memory].
  rewrite andb_true_iff,Nat.eqb_eq,heap_same_iff. split.
  - intros [-> ->]. reflexivity.
  - intro Eq. injection Eq. auto.
Qed.

Inductive caller_instruction :=
| EnterScope (v : value)
| LeaveScope (a : nat)
| ChangeObject (structural : bool) (p : place) (v : value)
| RequestSpace (E : platform) (ds : list need) (result : option exception_kind).

Definition caller_step s op :=
  match op with
  | EnterScope v => Some (State ((next s,Cell 0 v)::memory s) (S (next s)))
  | LeaveScope a => release a s
  | ChangeObject b p v => option_map (fun M => State M (next s)) (assign b (memory s) p v)
  | RequestSpace E ds reply =>
      if same_reply (serve E (next s) 0 ds) reply
      then Some (State (memory s) (S (next s))) else None
  end.

Theorem change_exact : forall s b p v t d,
  caller_step s (ChangeObject b p v) = Some t <->
  store b p v d s = Some (Returned t tt).
Proof.
  intros. unfold caller_step, store. destruct (assign b (memory s) p v); cbn [option_map]; split; congruence.
Qed.

Theorem request_exact : forall s E ds reply t,
  caller_step s (RequestSpace E ds reply) = Some t <->
  serve E (next s) 0 ds = reply /\ t = State (memory s) (S (next s)).
Proof.
  intros. cbn [caller_step]. unfold same_reply.
  destruct (reply_decision (serve E (next s) 0 ds) reply); split; intuition congruence.
Qed.

Theorem request_acquired : forall s E ds t d,
  caller_step s (RequestSpace E ds None) = Some t <->
  acquire E ds d s = Some (Returned t tt).
Proof.
  intros. rewrite request_exact. unfold acquire.
  destruct (serve E (next s) 0 ds); split; intuition congruence.
Qed.

Theorem request_refused : forall s E ds t e d,
  caller_step s (RequestSpace E ds (Some e)) = Some t <->
  acquire E ds d s = Some (Raised t e).
Proof.
  intros. rewrite request_exact. unfold acquire.
  destruct (serve E (next s) 0 ds); split; intuition congruence.
Qed.

Theorem step_is_edit : forall s op t, caller_step s op = Some t -> edit s t.
Proof.
  intros s [v|a|b p v|E ds [e|]] t Run.
  - injection Run as <-. constructor.
  - exact (EndLocal _ _ _ Run).
  - exact (WriteLocal _ _ _ _ _ _ (proj1 (change_exact _ _ _ _ _ 0) Run)).
  - exact (Refused _ _ _ _ _ _ (proj1 (request_refused _ _ _ _ _ 0) Run)).
  - exact (Granted _ _ _ _ _ (proj1 (request_acquired _ _ _ _ 0) Run)).
Qed.

Theorem encode_edit : forall s t, edit s t <-> exists op, caller_step s op = Some t.
Proof.
  split.
  - intros One. destruct One.
    + now exists (EnterScope v).
    + now exists (LeaveScope a).
    + exists (ChangeObject b p w). now apply (change_exact _ _ _ _ _ d).
    + exists (RequestSpace E ds None). now apply (request_acquired _ _ _ _ d).
    + exists (RequestSpace E ds (Some e)). now apply (request_refused _ _ _ _ _ d).
  - intros [op Run]. exact (step_is_edit _ _ _ Run).
Qed.
