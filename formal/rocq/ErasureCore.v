(* C++L 1.2.0: an executable erasure model for the first-order runtime core.

   The run-time AST contains assignment, sequencing, branching, loops and
   early return.  The proof AST adds proof, contract and ghost statements
   whose only valid operational effect is Skip.  Erasure recursively removes
   these nodes, and the theorem below states equality of executions for every
   bounded fuel, including divergence and early returns.

   The model deliberately does not pretend to cover arbitrary C++ expression
   side effects, ABI, exception unwinding, dynamic allocation or virtual
   dispatch.  Concrete C++ source-to-IR erasure is checked separately by the
   byte-for-byte projection validator. *)
From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Inductive value_expr : Type :=
| VConstant : Z -> value_expr
| VLocal : nat -> value_expr
| VAdd : value_expr -> value_expr -> value_expr
| VSub : value_expr -> value_expr -> value_expr
| VMul : value_expr -> value_expr -> value_expr.

Definition storage := list Z.

Fixpoint eval_value (e : value_expr) (st : storage) : option Z :=
  match e with
  | VConstant value => Some value
  | VLocal index => nth_error st index
  | VAdd x y =>
      match eval_value x st, eval_value y st with
      | Some a, Some b => Some (a + b)
      | _, _ => None
      end
  | VSub x y =>
      match eval_value x st, eval_value y st with
      | Some a, Some b => Some (a - b)
      | _, _ => None
      end
  | VMul x y =>
      match eval_value x st, eval_value y st with
      | Some a, Some b => Some (a * b)
      | _, _ => None
      end
  end.

Inductive guard : Type :=
| GEqual : value_expr -> value_expr -> guard
| GLess : value_expr -> value_expr -> guard
| GNot : guard -> guard
| GAnd : guard -> guard -> guard.

Fixpoint eval_guard (g : guard) (st : storage) : option bool :=
  match g with
  | GEqual x y =>
      match eval_value x st, eval_value y st with
      | Some a, Some b => Some (Z.eqb a b)
      | _, _ => None
      end
  | GLess x y =>
      match eval_value x st, eval_value y st with
      | Some a, Some b => Some (Z.ltb a b)
      | _, _ => None
      end
  | GNot x => option_map negb (eval_guard x st)
  | GAnd x y =>
      match eval_guard x st with
      | Some false => Some false
      | Some true => eval_guard y st
      | None => None
      end
  end.

Fixpoint store_at (index : nat) (value : Z) (st : storage) : option storage :=
  match index, st with
  | O, _ :: rest => Some (value :: rest)
  | S index, old :: rest =>
      option_map (cons old) (store_at index value rest)
  | _, _ => None
  end.

(* The proof-only statements carry no runtime expressions and therefore
   cannot smuggle an operation with a side effect into the emitted program.
   Source expressions are validated by the C++L frontend before projection. *)
Inductive command : Type :=
| CSkip : command
| CAssignment : nat -> value_expr -> command
| CSequence : command -> command -> command
| CConditional : guard -> command -> command -> command
| CLoop : guard -> command -> command
| CReturn : value_expr -> command
| CProof : nat -> command
| CGhost : nat -> command
| CContract : nat -> command.

Fixpoint erase_command (c : command) : command :=
  match c with
  | CSkip => CSkip
  | CAssignment slot expr => CAssignment slot expr
  | CSequence a b => CSequence (erase_command a) (erase_command b)
  | CConditional condition yes no =>
      CConditional condition (erase_command yes) (erase_command no)
  | CLoop condition body => CLoop condition (erase_command body)
  | CReturn expr => CReturn expr
  | CProof _ | CGhost _ | CContract _ => CSkip
  end.

(* An outcome distinguishes a normal continuation from a return; this is
   necessary for erasure to commute with sequencing, not just for arithmetic
   values.  None means a malformed expression, invalid storage index or fuel
   exhaustion, all of which must be preserved too. *)
Definition outcome := (storage * option Z)%type.

Fixpoint execute (fuel : nat) (c : command) (st : storage) : option outcome :=
  match fuel with
  | O => None
  | S next =>
      match c with
      | CSkip | CProof _ | CGhost _ | CContract _ => Some (st, None)
      | CAssignment slot expr =>
          match eval_value expr st with
          | None => None
          | Some value =>
              match store_at slot value st with
              | None => None
              | Some changed => Some (changed, None)
              end
          end
      | CReturn expr =>
          match eval_value expr st with
          | Some value => Some (st, Some value)
          | None => None
          end
      | CSequence first second =>
          match execute next first st with
          | Some (changed, None) => execute next second changed
          | Some (changed, Some value) => Some (changed, Some value)
          | None => None
          end
      | CConditional condition yes no =>
          match eval_guard condition st with
          | Some true => execute next yes st
          | Some false => execute next no st
          | None => None
          end
      | CLoop condition body =>
          match eval_guard condition st with
          | Some false => Some (st, None)
          | Some true =>
              match execute next body st with
              | Some (changed, None) => execute next (CLoop condition body) changed
              | Some (changed, Some value) => Some (changed, Some value)
              | None => None
              end
          | None => None
          end
      end
  end.

(* This theorem is independent of every proof ID and ghost ID and preserves
   both the final state and a return value.  It also preserves refusal and
   exhaustion (None); erasing a proof cannot manufacture a successful run. *)
Theorem execute_erasure : forall fuel c st,
  execute fuel (erase_command c) st = execute fuel c st.
Proof.
  induction fuel as [|fuel IH]; intros cmd st; [now destruct cmd|].
  destruct cmd as
    [|slot expr|first second|condition yes no|condition body
     |expr|proof_id|ghost_id|contract_id]; simpl; try reflexivity.
  - rewrite (IH first st).
    destruct (execute fuel first st) as [[changed returned]|] eqn:First;
      try reflexivity.
    destruct returned; [reflexivity|].
    exact (IH second changed).
  - destruct (eval_guard condition st) as [taken|] eqn:Selected;
      try reflexivity.
    destruct taken; [apply IH|apply IH].
  - destruct (eval_guard condition st) as [taken|] eqn:Selected;
      try reflexivity.
    destruct taken; [|reflexivity].
    rewrite (IH body st).
    destruct (execute fuel body st) as [[changed returned]|] eqn:Body;
      try reflexivity.
    destruct returned; [reflexivity|].
    exact (IH (CLoop condition body) changed).
Qed.

Theorem erase_command_idempotent : forall c,
  erase_command (erase_command c) = erase_command c.
Proof.
  induction c as
    [|slot expr|first IHfirst second IHsecond
     |condition yes IHyes no IHno|condition body IHbody
     |expr|proof_id|ghost_id|contract_id]; simpl; try reflexivity;
    try (rewrite IHfirst, IHsecond; reflexivity);
    try (rewrite IHyes, IHno; reflexivity);
    try (rewrite IHbody; reflexivity).
Qed.

Theorem erased_execution_same_return : forall fuel c st result,
  execute fuel c st = Some result ->
  execute fuel (erase_command c) st = Some result.
Proof.
  intros fuel c st result H.
  rewrite execute_erasure. exact H.
Qed.

Theorem erased_execution_same_refusal : forall fuel c st,
  execute fuel c st = None ->
  execute fuel (erase_command c) st = None.
Proof.
  intros fuel c st H.
  rewrite execute_erasure. exact H.
Qed.
