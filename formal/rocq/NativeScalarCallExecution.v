(* Concrete scalar function bodies for the existing call machine. Function and
   slot identities are indices, never names. Arguments are pure expressions;
   side-effecting or unsequenced arguments are outside this fragment. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeStatementSimulation NativeCallMachine
  NativeArithmeticExecution NativeClangExpressions.
Import ListNotations ArithmeticExecution CallMachineRefinement.
Local Open Scope nat_scope.

Module ScalarCallExecution.
Definition store := list (option value).
Definition environment_of (s : store) : environment := fun i =>
  match nth_error s i with Some x => x | None => None end.
Fixpoint replace_slot (s : store) (i : nat) (v : value) : option store :=
  match s, i with
  | _::rest, O => Some (Some v::rest)
  | x::rest, S j => option_map (cons x) (replace_slot rest j v)
  | [], _ => None end.
Lemma replace_slot_length : forall s i v t,
  replace_slot s i v = Some t -> length t = length s.
Proof.
  induction s as [|x xs IH]; intros [|i] v t E; cbn [replace_slot] in E; try discriminate.
  - inversion E; reflexivity.
  - destruct (replace_slot xs i v) as [ys|] eqn:Y; [|discriminate].
    inversion E; subst t. cbn. f_equal. eapply IH; eauto.
Qed.
Lemma replace_slot_at : forall s i v t,
  replace_slot s i v = Some t -> nth_error t i = Some (Some v).
Proof.
  induction s as [|x xs IH]; intros [|i] v t E; cbn [replace_slot] in E; try discriminate.
  - inversion E; reflexivity.
  - destruct (replace_slot xs i v) as [ys|] eqn:Y; [|discriminate].
    inversion E; subst t. cbn. eapply IH; eauto.
Qed.
Lemma replace_slot_other : forall s i j v t,
  replace_slot s i v = Some t -> i <> j -> nth_error t j = nth_error s j.
Proof.
  induction s as [|x xs IH]; intros [|i] [|j] v t E N; cbn [replace_slot] in E; try discriminate; try contradiction.
  - inversion E; reflexivity.
  - destruct (replace_slot xs i v) as [ys|] eqn:Y; [|discriminate]. inversion E; reflexivity.
  - destruct (replace_slot xs i v) as [ys|] eqn:Y; [|discriminate].
    inversion E; subst t. cbn. eapply IH; [exact Y|congruence].
Qed.

Inductive instruction :=
| Assign : nat -> expression -> nat -> instruction
| Branch : expression -> nat -> nat -> instruction
| Evaluate : expression -> nat -> instruction
| FallOff : instruction
| Jump : nat -> instruction
| Invoke : nat -> list expression -> nat -> nat -> option nat -> instruction
| Return : expression -> instruction
| Throw : exception_kind -> instruction.
Record function_body := FunctionBody {
  parameter_types : list integer_type;
  local_types : list integer_type;
  result_type : integer_type;
  code : list instruction;
  entry : nat;
  is_noexcept : bool
}.
Definition program := list function_body.
Definition slot_types f := parameter_types f ++ local_types f.
Definition type_of_expr := ClangExpressionLowering.expression_type.
Definition type_supported := ClangExpressionLowering.supported_type.
Definition slot_type f i := nth_error (slot_types f) i.
Definition expression_matches t e := same_type t (type_of_expr e).
Definition slot_matches f i t :=
  match slot_type f i with Some ty => same_type ty t | None => false end.
Definition target_valid f i := i <? length (code f).

(* This pass independently traverses every expression, including untaken
   branches. Runtime evaluation may short-circuit but static validation may not. *)
Fixpoint expression_valid f e : bool :=
  match e with
  | Literal t z => type_supported t && fits t z
  | Local t i => type_supported t && slot_matches f i t
  | ConvertExact t a => type_supported t && expression_valid f a
  | Binary t _ a b | Compare t _ a b =>
      type_supported t && expression_matches t a && expression_matches t b &&
      expression_valid f a && expression_valid f b
  | Not a => expression_valid f a
  | And a b | Or a b => expression_valid f a && expression_valid f b
  | Select t c a b => type_supported t && expression_matches t a && expression_matches t b &&
      expression_valid f c && expression_valid f a && expression_valid f b
  end.
Fixpoint arguments_valid f ts es :=
  match ts, es with
  | [], [] => true
  | t::ts', e::es' => expression_matches t e && expression_valid f e && arguments_valid f ts' es'
  | _, _ => false end.
Definition handler_valid f h := match h with Some i => target_valid f i | None => true end.
Definition instruction_valid (p : program) f ins :=
  match ins with
  | Assign dst e next => expression_valid f e && slot_matches f dst (type_of_expr e) && target_valid f next
  | Branch e yes no => expression_valid f e && target_valid f yes && target_valid f no
  | Evaluate e next => expression_valid f e && target_valid f next
  | FallOff => true
  | Jump next => target_valid f next
  | Invoke callee es dst next handler =>
      match nth_error p callee with
      | Some g => arguments_valid f (parameter_types g) es && slot_matches f dst (result_type g) &&
                  target_valid f next && handler_valid f handler
      | None => false end
  | Return e => expression_valid f e && expression_matches (result_type f) e
  | Throw _ => true end.
Definition function_valid p f :=
  forallb type_supported (slot_types f) && type_supported (result_type f) &&
  target_valid f (entry f) && forallb (instruction_valid p f) (code f).
Definition program_valid p := forallb (function_valid p) p.

Theorem program_instruction_valid : forall p fid f pc ins,
  program_valid p = true -> nth_error p fid = Some f -> nth_error (code f) pc = Some ins ->
  instruction_valid p f ins = true.
Proof.
  intros p fid f pc ins V F I. unfold program_valid in V. rewrite forallb_forall in V.
  assert (Member : In f p) by (eapply nth_error_In; eauto).
  specialize (V f Member). unfold function_valid in V.
  apply andb_true_iff in V as [_ V]. rewrite forallb_forall in V. apply V. eapply nth_error_In; eauto.
Qed.
Theorem checked_entry_exists : forall p fid f,
  program_valid p = true -> nth_error p fid = Some f -> exists ins, nth_error (code f) (entry f) = Some ins.
Proof.
  intros p fid f V F. unfold program_valid in V. rewrite forallb_forall in V.
  assert (Member : In f p) by (eapply nth_error_In; eauto).
  specialize (V f Member). unfold function_valid in V.
  apply andb_true_iff in V as [V _]. apply andb_true_iff in V as [_ E].
  unfold target_valid in E. apply Nat.ltb_lt in E.
  destruct (nth_error (code f) (entry f)) as [ins|] eqn:N; [eauto|].
  apply nth_error_None in N. lia.
Qed.
Theorem checked_call_resolves : forall p f callee es dst next handler,
  instruction_valid p f (Invoke callee es dst next handler) = true ->
  exists g, nth_error p callee = Some g /\ arguments_valid f (parameter_types g) es = true /\
    slot_matches f dst (result_type g) = true /\ target_valid f next = true /\ handler_valid f handler = true.
Proof.
  intros p f callee es dst next handler E. cbn [instruction_valid] in E.
  destruct (nth_error p callee) as [g|] eqn:G; [|discriminate].
  repeat rewrite andb_true_iff in E. destruct E as [[[A B] C] D]. exists g. auto.
Qed.

Fixpoint evaluate_arguments (s : store) (es : list expression) : option (list value) :=
  match es with
  | [] => Some []
  | e::rest => match evaluate (environment_of s) e, evaluate_arguments s rest with
      | Some v, Some vs => Some (v::vs) | _, _ => None end end.
Fixpoint bind_parameters (ts : list integer_type) (vs : list value) : option store :=
  match ts, vs with
  | [], [] => Some []
  | t::rest, v::values => match as_type t v, bind_parameters rest values with
      | Some _, Some bound => Some (Some v::bound) | _, _ => None end
  | _, _ => None end.
Lemma bind_parameters_length : forall ts vs bound,
  bind_parameters ts vs = Some bound -> length ts = length vs /\ length bound = length ts.
Proof.
  induction ts as [|t ts IH]; intros [|v vs] bound E; cbn [bind_parameters] in E; try discriminate.
  - inversion E; auto.
  - destruct (as_type t v); [|discriminate]. destruct (bind_parameters ts vs) as [s|] eqn:S0; [|discriminate].
    inversion E; subst bound. destruct (IH vs s S0) as [A B]. cbn. now rewrite B, A.
Qed.
Definition write_slot f s i v :=
  match slot_type f i with
  | Some t => match as_type t v with Some _ => replace_slot s i v | None => None end
  | None => None end.
Theorem write_slot_exact : forall f s i v t,
  write_slot f s i v = Some t ->
  (exists ty z, slot_type f i = Some ty /\ as_type ty v = Some z) /\
  length t = length s /\ nth_error t i = Some (Some v) /\
  (forall j, i <> j -> nth_error t j = nth_error s j).
Proof.
  intros f s i v t E. unfold write_slot in E.
  destruct (slot_type f i) as [ty|] eqn:T; [|discriminate].
  destruct (as_type ty v) as [z|] eqn:Z0; [|discriminate].
  split; [exists ty,z; auto|]. split; [eapply replace_slot_length; eauto|].
  split; [eapply replace_slot_at; eauto|intros; eapply replace_slot_other; eauto].
Qed.

Record frame := Frame { owner : nat; pc : nat; locals : store }.
Record continuation := Continuation { caller : frame; destination : nat; normal_pc : nat; exception_pc : option nat }.
Definition at_pc f next s := Frame (owner f) next s.
Definition call_signal := signal nat (list value) frame continuation unit value.
Definition finish (f : function_body) (o : outcome unit value) : call_signal :=
  CallDone (if is_noexcept f then match o with Raised _ _ => Terminated | _ => o end else o).
Definition enter (p : program) fid args : computation unit frame := fun u =>
  match nth_error p fid with
  | Some f => match bind_parameters (parameter_types f) args with
      | Some s => Returned u (Frame fid (entry f) (s ++ repeat None (length (local_types f))))
      | None => Undefined end
  | None => Undefined end.
Definition advance (p : program) (fr : frame) (u : unit) : call_signal :=
  match nth_error p (owner fr) with
  | None => CallDone Undefined
  | Some f => match nth_error (code f) (pc fr) with
    | None => CallDone Undefined
    | Some ins => match ins with
      | Assign dst e next => match evaluate (environment_of (locals fr)) e with
          | Some v => match write_slot f (locals fr) dst v with
              | Some s => CallLocal u (at_pc fr next s) | None => CallDone Undefined end
          | None => CallDone Undefined end
      | Branch e yes no => match evaluate (environment_of (locals fr)) e with
          | Some v => CallLocal u (at_pc fr (if truth v then yes else no) (locals fr))
          | None => CallDone Undefined end
      | Evaluate e next => match evaluate (environment_of (locals fr)) e with
          | Some _ => CallLocal u (at_pc fr next (locals fr)) | None => CallDone Undefined end
      | FallOff => CallDone Undefined
      | Jump next => CallLocal u (at_pc fr next (locals fr))
      | Invoke callee es dst next handler => match evaluate_arguments (locals fr) es with
          | Some args => CallInvoke u callee args (Continuation fr dst next handler)
          | None => CallDone Undefined end
      | Return e => match evaluate (environment_of (locals fr)) e with
          | Some v => match as_type (result_type f) v with
              | Some _ => finish f (Returned u v) | None => CallDone Undefined end
          | None => CallDone Undefined end
      | Throw ex => finish f (Raised u ex)
      end end end.
Definition resume (p : program) k v : computation unit frame := fun u =>
  let fr := caller k in
  match nth_error p (owner fr) with
  | Some f => match write_slot f (locals fr) (destination k) v with
      | Some s => Returned u (at_pc fr (normal_pc k) s) | None => Undefined end
  | None => Undefined end.
Definition unwind (p : program) k ex : computation unit frame := fun u =>
  let fr := caller k in
  match nth_error p (owner fr) with
  | Some f => match exception_pc k with
      | Some next => Returned u (at_pc fr next (locals fr))
      | None => if is_noexcept f then Terminated else Raised u ex end
  | None => Undefined end.
Definition execute_step p := step (enter p) (advance p) (resume p) (unwind p).
Definition initial_frame p fid args : config frame continuation unit value := initial (enter p) fid args tt.
Definition run p fid args o := reaches (execute_step p) (initial_frame p fid args) (Complete o).

Theorem enter_exact : forall p fid args u t fr,
  enter p fid args u = Returned t fr -> exists f bound,
  nth_error p fid = Some f /\ bind_parameters (parameter_types f) args = Some bound /\
  owner fr = fid /\ pc fr = entry f /\ locals fr = bound ++ repeat None (length (local_types f)) /\ t = u.
Proof.
  intros p fid args u t fr E. unfold enter in E.
  destruct (nth_error p fid) as [f|] eqn:F; [|discriminate].
  destruct (bind_parameters (parameter_types f) args) as [s|] eqn:B; [|discriminate].
  inversion E; subst. exists f,s. repeat split; auto.
Qed.
Theorem resume_exact : forall p k v u t fr,
  resume p k v u = Returned t fr -> owner fr = owner (caller k) /\ pc fr = normal_pc k /\
  nth_error (locals fr) (destination k) = Some (Some v) /\
  (forall j, destination k <> j -> nth_error (locals fr) j = nth_error (locals (caller k)) j).
Proof.
  intros p k v u t fr E. unfold resume in E.
  destruct (nth_error p (owner (caller k))) as [f|]; [|discriminate].
  destruct (write_slot f (locals (caller k)) (destination k) v) as [s|] eqn:S0; [|discriminate].
  inversion E; subst. cbn. apply write_slot_exact in S0 as [_ [_ [A B]]]. auto.
Qed.
Theorem unwind_noexcept : forall p k ex u f,
  nth_error p (owner (caller k)) = Some f -> exception_pc k = None -> is_noexcept f = true ->
  unwind p k ex u = Terminated.
Proof. intros. unfold unwind. now rewrite H,H0,H1. Qed.
Theorem unwind_preserves_locals : forall p k ex u t fr,
  unwind p k ex u = Returned t fr -> locals fr = locals (caller k) /\ owner fr = owner (caller k).
Proof.
  intros p k ex u t fr E. unfold unwind in E.
  destruct (nth_error p (owner (caller k))) as [f|]; [|discriminate].
  destruct (exception_pc k); [inversion E; auto|]. destruct (is_noexcept f); discriminate.
Qed.
Theorem run_unique : forall p fid args a b, run p fid args a -> run p fid args b -> a = b.
Proof.
  intros p fid args a b A B. unfold run, execute_step in *.
  eapply terminal_outcome_unique; eauto.
Qed.
End ScalarCallExecution.
