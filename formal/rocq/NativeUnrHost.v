(* The host of the refinement theorem, fixed here before anything is proven of
   it: the C++ text of some bytes, run by the machine of NativeUnrMachine from
   every state in which a caller may enter check or Context::define. The bytes
   are lexed, parsed and resolved, and the two functions found by their names,
   when a run starts; the evaluator of that text does not occur, nor a depth or
   an outcome of one. The answers of the allocator and the orders the machine
   asks the platform for belong to the platform of a start, the orders it asks
   nobody for (NativeUnrMachine.Arrange) to a sequence of picks of the start,
   and every platform and every sequence has its starts. A Context is made by a
   run in which the picks are any. *)
From Stdlib Require Import String List ZArith Bool Arith.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxElaboration NativeCxxSemantics NativeKernelEncoding NativeKernelPublicStack
  NativeKernelSourceDispatch KernelEntry NativeObligations NativeKernelOpenCaller NativeUnrMachine NativeUnrCompose NativeUnrHistory.
From CppL Require NativeUnrMarks NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition define_index (d : dispatch) : option positive :=
  match filter (fun f => String.eqb (fn_name (snd f)) "Context::define" && defined (snd f) &&
    String.eqb "kernel/src/context.cpp" (fn_file (snd f))) (functions d) with
  | (i, _) :: _ => Some i
  | [] => None
  end.
Definition entry (d : dispatch) (i : invocation) : option positive :=
  match i with Check _ _ | CheckGap _ _ => check_index d | Define _ | DefineGap _ => define_index d end.

(* The physical part of an invocation: what is passed, and the store. *)
Definition arguments (i : invocation) : list rv :=
  match i with
  | Check c _ => [context_argument c; goal_argument c; evidence_argument c; limits_argument c]
  | Define x => [RLoc (context_place x); definition_argument x]
  | CheckGap c _ => [open_context_argument c; open_goal_argument c; open_evidence_argument c; open_limits_argument c]
  | DefineGap x => [RLoc (open_context_place x); open_definition_argument x]
  end.
Definition store_at (i : invocation) : state :=
  match i with
  | Check c _ => before c
  | Define x => store_before x
  | CheckGap c _ => open_before c
  | DefineGap x => open_store x
  end.
Definition launched (i : invocation) (f : positive) : config := Running (Invoke f (arguments i) Return) [] (store_at i).

(* The text of a function and of a lambda in the program of d. The classes
   whose own text a host runs are marked (NativeUnrMarks): where the text makes
   an object of one, lets it end or calls a member of it, the machine calls the
   member by its number, and what that number enters is the operation of the
   library on the object. *)
Definition entered (d : dispatch) : positive -> list rv -> command :=
  NativeUnrSource.function_body (symbols d) (fun n => look (constants d) n) (fun c => table_lookup c (fields d))
    (operations d) (NativeUnrMarks.program_marks (symbols d) (functions d)) (dispatch_function d).
Definition opened (d : dispatch) : lambda -> list rv -> command :=
  NativeUnrSource.lambda_body (symbols d) (fun n => look (constants d) n) (fun c => table_lookup c (fields d))
    (operations d) (NativeUnrMarks.program_marks (symbols d) (functions d)).

(* What a caller owes. The objects it names are alive, are objects of the
   declared types and lie in memory as the image says; the logical context of a
   check is the one its definitions denote. What define moves from is no part of
   the Context, whose definitions C++ lets nobody else change. Nothing is owed
   about the parts of an object: with a gap in the goal, the evidence or the
   Definition the call is one of the last two. So what a move left behind can be
   passed as well, being an object of its class with an empty Box, an empty
   vector or an empty string in it; what cannot is a place the semantics gives
   no value at all (VMoved), which no read of a caller inside it gets past. *)
Definition owed (i : invocation) : Prop :=
  match i with
  | Check c im => check_caller c im (before c) = true /\ context_of (definitions c) (model_context c)
  | Define x =>
      below (next (store_before x)) (memory (store_before x)) /\
      (forall p, definition_argument x = RMove p -> root p = context_cell x ->
        forall rest, NativeCxxValue.path p <> context_path x ++ rest) /\
      exists owners im, definition_image x owners im
  | CheckGap c im => open_caller c im (open_before c) = true /\ has_gap c /\ context_of (open_definitions c) (open_model c)
  | DefineGap x =>
      below (next (open_store x)) (memory (open_store x)) /\ definition_has_gap x /\
      (forall p, open_definition_argument x = RMove p -> root p = open_context_cell x ->
        forall rest, NativeCxxValue.path p <> open_context_path x ++ rest) /\
      exists owners im, open_definition_image x owners im
  end.

(* The Contexts there are. The members of a Context are private: a caller gets
   one without definitions from the default constructor, and one that holds more
   only out of a call of define on one it already had, however that call ended.
   A copy, and the target of a move, hold what the source held. *)
Inductive made (d : dispatch) : value -> Prop :=
| Empty : made d (enc_context [] None)
| Defined x f es o t v :
    made d (context_before x) -> owed (Define x) -> define_index d = Some f ->
    runs (host x) (entered d) (opened d) (launched (Define x) f) es (Stopped o) ->
    final_store o = Some t -> fetch (memory t) (context_place x) = Some v ->
    made d v
| Refused x f es o t v :
    made d (open_context_before x) -> owed (DefineGap x) -> define_index d = Some f ->
    runs (open_host x) (entered d) (opened d) (launched (DefineGap x) f) es (Stopped o) ->
    final_store o = Some t -> fetch (memory t) (open_context_place x) = Some v ->
    made d v.
Definition context_given (i : invocation) : value :=
  match i with
  | Check c _ => enc_context (definitions c) (revision c)
  | Define x => context_before x
  | CheckGap c _ => enc_context (open_definitions c) (open_revision c)
  | DefineGap x => open_context_before x
  end.

(* Before the call, and the machine from then on. The orders the platform is
   not asked for are those of sigma, a sequence fixed in the start: the n-th
   transition of the machine takes sigma n for its pick. So a start has one
   run, and there is a start for every sequence. *)
Inductive situation : Type :=
| Entry (d : dispatch) (f : positive) (i : invocation) (sigma : nat -> nat)
| At (d : dispatch) (E : platform) (sigma : nat -> nat) (n : nat) (x : config).

Definition begins (octets : list (list N * list N)) (f : positive) (s : situation) : Prop :=
  exists d checker i sigma, load_dispatch octets = Some (d, checker) /\ entry d i = Some f /\
    owed i /\ made d (context_given i) /\ s = Entry d f i sigma.
Definition moves (s : situation) (e : event) (t : situation) : Prop :=
  match s with
  | Entry d f i sigma => e = Action Control /\ t = At d (NativeUnrTarget.environment i) sigma 0 (launched i f)
  | At d E sigma n x => exists y, step E (entered d) (opened d) (sigma n) x = Some (e, y) /\ t = At d E sigma (S n) y
  end.

Definition source_host : semantics := {|
  configuration := situation;
  start := begins;
  observe_arguments := fun s => match s with Entry _ _ i _ => Some i | At _ _ _ _ _ => None end;
  transition := moves;
  observe_exit := fun s => match s with At _ _ _ _ (Stopped o) => Some o | _ => None end |}.
