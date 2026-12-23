(* A small-step machine for the C++ subset. A configuration is the command
   under execution, an explicit stack of everything that waits for its end, and
   the store. One transition performs one operation and names it; the first
   operation without a meaning is a Fault. Neither a depth nor an outcome of the
   evaluator occurs: a loop and a call are stepped for as long as they go on, so
   a run without an end is one with infinitely many transitions. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeUnrTarget.
Import ListNotations.
Local Open Scope list_scope.

(* What a name stands for in a running function. A lambda is its text and the
   names it captured; one with a self parameter is also called by itself. *)
Inductive link : Type :=
| LObj (t : rty) (p : place)
| LRef (t : rty) (p : place)
| LFun (f : lambda)
| LType (t : rty)
| LTypeOf (p : place)
with lambda : Type :=
| Lambda (itself : bool) (sc : scope) (kind : result_kind) (ps : list param) (body : stmt)
    (captured : list (string * link)).
Definition links := list (string * link).

(* The first operation of a command and what follows its result. *)
Inductive command : Type :=
(* Accesses to the store. *)
| Load (p : place) (k : value -> command)
| Peek (p : place) (k : value -> command)
| Write (structural : bool) (p : place) (v : value) (k : command)
| Part (p : place) (st : NativeCxxValue.step) (k : place -> command)
| Anchor (p : place) (k : place -> command)
(* Questions to the platform: storage, a new token and the order of a group. *)
| Acquire (ds : list need) (k : command)
| Issue (k : nat -> command)
| Choose (k : nat -> command)
(* An operand of a built-in operator must not change what the other reads. *)
| Remember (k : list (nat * cell) -> command)
| Unchanged (M : list (nat * cell)) (k : command)
(* Scopes: an object with automatic storage, and the others by their frame. *)
| Begin (v : value) (k : place -> command)
| Enter (f : frame) (k : command)
| Leave (k : command)
| Cleaned
(* A loop repeats its turn until that ends with a way to leave. *)
| Loop (turn : command) (k : control -> command)
| Turn (leaving : option control)
| Invoke (i : positive) (args : list rv) (k : rv -> command)
| Apply (f : lambda) (args : list rv) (k : rv -> command)
| Return (r : rv)
| Raise (e : exception_kind)
| Stuck (op : operation)
with frame : Type :=
| Automatic (a : nat)                                  (* the object in cell a *)
| Handler (h : exception_kind -> option command)
| Noexcept
| Destructor (last : command)                          (* to run when unwound *)
| Unwinding (e : exception_kind)                       (* the exception it is run for *)
| Turns (turn : command) (k : control -> command)
| Caller (k : rv -> command).

Inductive config : Type :=
| Running (c : command) (K : list frame) (s : state)
| Unwound (e : exception_kind) (K : list frame) (s : state)
| Stopped (o : outcome state rv).

Definition tick (s : state) : state := State (memory s) (S (next s)).
Definition born (v : value) (s : state) : state := State ((next s, Cell 0 v) :: memory s) (S (next s)).
Definition wrong (op : operation) : event * config := (Fault op, Stopped Undefined).

Section Steps.
Variable E : platform.
(* The body of a function and of a lambda, on arguments. *)
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.

(* An exception leaves the innermost frame. No other may escape while an object
   is destroyed for it, nor from a function that says so. *)
Definition unwind (e : exception_kind) (K : list frame) (s : state) : event * config :=
  match K with
  | [] => (Action Unwind, Stopped (Raised s e))
  | Automatic a :: K => match release a s with
                        | Some t => (EndCell a, Unwound e K t) | None => wrong Destroy end
  | Handler h :: K => match h e with
                      | Some c => (if storage_failure e then CatchStorage else Action Control, Running c K s)
                      | None => (Action Unwind, Unwound e K s) end
  | Noexcept :: _ | Unwinding _ :: _ => (Action Unwind, Stopped Terminated)
  | Destructor last :: K => (Action Destroy, Running last (Unwinding e :: K) s)
  | Turns _ _ :: K | Caller _ :: K => (Action Unwind, Unwound e K s)
  end.

Definition perform (c : command) (K : list frame) (s : state) : event * config :=
  match c with
  | Load p k => match fetch (memory s) p with
      | Some VMoved | Some (VUninit _) | None => wrong Access
      | Some v => (Action Access, Running (k v) K s) end
  | Peek p k => match fetch (memory s) p with
      | Some v => (Action Access, Running (k v) K s) | None => wrong Access end
  | Write b p v k => match assign b (memory s) p v with
      | Some M => (ChangeCell b p v, Running k K (State M (next s))) | None => wrong Access end
  | Part p st k => match lookup (root p) (memory s) with
      | Some c => if current p c then (Action Access, Running (k (extend (generation c) p st)) K s) else wrong Access
      | None => wrong Access end
  | Anchor p k => match lookup (root p) (memory s) with
      | Some c => if current p c
          then (Action Access, Running (k (Place (root p)
                 (Some match version p with Some g => g | None => generation c end) (NativeCxxValue.path p))) K s)
          else wrong Access
      | None => wrong Access end
  | Acquire ds k => (RequestAt (next s) 0 ds,
      match serve E (next s) 0 ds with Some e => Unwound e K (tick s) | None => Running k K (tick s) end)
  | Issue k => (Tick, Running (k (next s)) K (tick s))
  | Choose k => (Tick, Running (k (turn E (next s))) K (tick s))
  | Remember k => (Action Access, Running (k (memory s)) K s)
  | Unchanged M k => if heap_same (memory s) M then (Action Access, Running k K s) else wrong Access
  | Begin v k => (BeginCell v, Running (k (at_cell (next s))) (Automatic (next s) :: K) (born v s))
  | Enter f k => (Action Control, Running k (f :: K) s)
  | Leave k => match K with
      | Automatic a :: K => match release a s with
                            | Some t => (EndCell a, Running k K t) | None => wrong Destroy end
      | (Handler _ | Noexcept | Destructor _) :: K => (Action Control, Running k K s)
      | _ => wrong Control end
  | Cleaned => match K with
      | Unwinding e :: K => (Action Destroy, Unwound e K s) | _ => wrong Control end
  | Loop turn k => (Action Control, Running turn (Turns turn k :: K) s)
  | Turn leaving => match K with
      | Turns turn k :: K => (Action Control, match leaving with
          | None => Running turn (Turns turn k :: K) s | Some c => Running (k c) K s end)
      | _ => wrong Control end
  | Invoke i args k => (Action Control, Running (enter i args) (Caller k :: K) s)
  | Apply f args k => (Action Control, Running (open f args) (Caller k :: K) s)
  | Return r => match K with
      | [] => (Action Control, Stopped (Returned s r))
      | Caller k :: K => (Action Control, Running (k r) K s)
      | _ => wrong Control end
  | Raise e => (Action Throw, Unwound e K s)
  | Stuck op => wrong op
  end.

Definition step (x : config) : option (event * config) :=
  match x with
  | Running c K s => Some (perform c K s)
  | Unwound e K s => Some (unwind e K s)
  | Stopped _ => None
  end.

(* Every configuration but an ending one has a next operation. *)
Theorem progress : forall x, (exists o, x = Stopped o) \/ exists e y, step x = Some (e, y).
Proof.
  intros [c K s|e K s|o]; [right | right | left; now exists o]; cbn [step].
  - destruct (perform c K s) as [e y]. eauto.
  - destruct (unwind e K s) as [a y]. eauto.
Qed.

(* An operation without a meaning ends the run there and then. *)
Theorem fault_stops : forall x op y, step x = Some (Fault op, y) -> y = Stopped Undefined.
Proof.
  intros [c K s|e K s|o] op y H; cbn [step] in H; [|  |discriminate].
  - destruct c; cbn [perform] in H;
      repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      unfold wrong in H; try discriminate H; injection H as; congruence.
  - unfold unwind in H.
    repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      unfold wrong in H; try discriminate H; injection H as; congruence.
Qed.

Inductive runs : config -> list event -> config -> Prop :=
| Rest x : runs x [] x
| Next x e y es z : step x = Some (e, y) -> runs y es z -> runs x (e :: es) z.

Lemma runs_one : forall x e y, step x = Some (e, y) -> runs x [e] y.
Proof. intros. eapply Next; [eassumption | constructor]. Qed.
Lemma runs_trans : forall x es y fs z, runs x es y -> runs y fs z -> runs x (es ++ fs) z.
Proof. intros x es y fs z H G. induction H; [exact G | cbn [app]; eapply Next; eauto]. Qed.
Lemma runs_last : forall x es y e z, runs x es y -> step y = Some (e, z) -> runs x (es ++ [e]) z.
Proof. intros. eapply runs_trans; [eassumption | apply runs_one; assumption]. Qed.

(* A run that has not ended in undefined behaviour met none on its way. *)
Theorem runs_defined : forall x es y, runs x es y -> y <> Stopped Undefined -> Forall defined es.
Proof.
  intros x es y H N. induction H as [|x e y es z S R IH]; [constructor|]. constructor; [|exact (IH N)].
  destruct e; try exact I. pose proof (fault_stops _ _ _ S) as ->.
  inversion R; subst; [contradiction N; reflexivity | discriminate].
Qed.

(* One run, of which every other is a beginning. *)
Theorem runs_split : forall x es z, runs x es z -> step z = None -> forall fs y, runs x fs y ->
  exists rest, es = fs ++ rest /\ runs y rest z.
Proof.
  intros x es z H N fs y G. revert es H. induction G as [x|x e y fs u S G IH]; intros es H; [exists es; split; [reflexivity | exact H]|].
  inversion H as [w|w a v rs w' S' H']; subst; [congruence|].
  rewrite S in S'. injection S' as <- <-. destruct (IH rs H') as (rest & -> & R). exists rest. split; [reflexivity | exact R].
Qed.
End Steps.
