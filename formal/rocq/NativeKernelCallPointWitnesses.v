(* A caller that calls define in the middle of its run.

   The text is a file of a caller. `extend_kept` copies the Context it is given
   and calls `extend`, which copies it again, calls define and copies the first
   copy: define is called between two writes of objects that carry the first
   revision, by a function that another function of the caller called. The text
   is read with the kernel's sources by what reads the kernel, and it is run on
   the store that a witnessed run of define left. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics NativeExecution NativeTypeAdmission NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxElaboration NativeCxxRepresentation NativeKernelText NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeObligations NativeKernelDefinitionWitnesses.
From CppL Require Import NativeCxxCallPoints NativeKernelReachedTokens NativeKernelCallPoints.
Import ListNotations.
Local Open Scope string_scope.

Definition caller_file : string * list string := ("caller.cpp", [
  "#include ""cppl/kernel/context.hpp""";
  "";
  "namespace cppl::kernel {";
  "";
  "namespace {";
  "";
  "std::expected<void, CoreError> extend(Context& context, const Definition& given) {";
  "    const Context first = context;";
  "    auto outcome = context.define(given);";
  "    const Context second = first;";
  "    return outcome;";
  "}";
  "";
  "}  // namespace";
  "";
  "std::expected<void, CoreError> extend_kept(Context& context, const Definition& given) {";
  "    const Context kept = context;";
  "    return extend(context, given);";
  "}";
  "";
  "}  // namespace cppl::kernel"]).

(* The program of the kernel's sources and this file: the kernel's program and
   two functions more, whose calls name what overload resolution chose. The
   type is left out: with it Rocq computes for a minute, not ten seconds. *)
Definition caller_program := Eval vm_compute in
  match source_program (kernel_sources ++ [caller_file]) with
  | Fine p => Program (skipn (List.length kernel_functions) (prg_functions p)) [] [] [] []
  | Refused _ => empty_program
  end.
Definition whole_program : program := append_program kernel_program caller_program.
Theorem whole_program_is_source : source_program (kernel_sources ++ [caller_file]) = Fine whole_program.
Proof. vm_cast_no_check (eq_refl (Fine whole_program)). Qed.

(* Its names, constants and layouts are the kernel's. What it has of its own
   are the numbers of the two functions and the types of their results. *)
Lemma whole_names : names_of whole_program = kernel_names.
Proof. vm_cast_no_check (eq_refl kernel_names). Qed.
Lemma whole_globals :
  global_table whole_program kernel_names kernel_tables (fun c => table_lookup c first_layout) = kernel_globals.
Proof. vm_cast_no_check (eq_refl kernel_globals). Qed.
Lemma whole_layouts :
  layout_table whole_program kernel_names kernel_tables (fun n => assoc n kernel_globals)
    (fun c => table_lookup c first_layout) = kernel_layouts.
Proof. vm_cast_no_check (eq_refl kernel_layouts). Qed.
Definition caller_functions : list (positive * func) := Eval vm_compute in
  skipn (List.length kernel_functions) (function_table whole_program).
Lemma whole_functions : function_table whole_program = (kernel_functions ++ caller_functions)%list.
Proof. vm_cast_no_check (eq_refl (kernel_functions ++ caller_functions)%list). Qed.
Definition caller_tables : tables := Eval vm_compute in program_tables whole_program kernel_names.
Definition caller_function (i : positive) : option func := table_lookup i caller_functions.
Definition caller_named (name : string) : positive :=
  match find (fun f => String.eqb (fn_name (snd f)) name) caller_functions with Some f => fst f | None => missing_function end.
Definition extend : positive := Eval vm_compute in caller_named "extend".
Definition extend_kept : positive := Eval vm_compute in caller_named "extend_kept".

(* The caller holds the Context to which define appended five, and beside it
   the Definition object of six. *)
Definition six : definition := Def 1 "six" [] byte (Lit 8 false 6).
Definition six_object : value :=
  definition_object 1 "six" [] (encode_native_type byte) (native_of_term (Lit 8 false 6)).
Definition six_cell : nat := next appended.
Definition begun : state := State ((six_cell, Cell 0 six_object) :: memory appended) (S six_cell).
Definition caller_args : list rv := [RLoc (Place 0 None []); RLoc (Place six_cell None [])].
Lemma begun_reached : reached begun.
Proof.
  apply (reached_keep appended six_object appended_reached). intros k C. vm_compute in C. discriminate C.
Qed.
Lemma caller_args_pass : Forall (passes_below (next begun)) caller_args.
Proof. repeat constructor. Qed.

(* `extend_kept` runs at the depth `deep`, `extend` one level below it, and
   define at `level`. *)
Definition level : nat := 57.
Definition deep : nat := S (S (S level)).
Local Abbreviation caller :=
  (caller_at plain_platform kernel_names kernel_global kernel_layout caller_tables caller_function (kernel_at plain_platform)).
Local Abbreviation caller_from :=
  (caller_above plain_platform kernel_names kernel_global kernel_layout caller_tables caller_function (kernel_at plain_platform)).
Definition caller_run : option (outcome state rv) := caller deep extend_kept caller_args deep begun.
Definition ended : state := match caller_run with Some (Returned t _) => t | _ => begun end.

(* The call of define for six, on a store t of the caller. *)
Definition extended_on (t : state) : extension :=
  Extension plain_platform true deep t 0 [] [five] (Some five_revision)
    1 "six" [] (encode_native_type byte) (native_of_term (Lit 8 false 6)) (RLoc (Place six_cell None [])).
Definition called_on (t : state) : Prop :=
  calls_define (extended_on t) kernel_names kernel_global kernel_layout caller_tables caller_function
    2 extend_kept caller_args deep begun level deep.
(* The run that call is looked for in is the one of the caller. *)
Lemma caller_run_from_level : caller_from (S level) (caller (S level)) 2 extend_kept caller_args deep begun = caller_run.
Proof. unfold caller_run. rewrite caller_above_level. reflexivity. Qed.

(* The store it is called on: the two copies lie on it, `first` before `kept`.
   The constructor of Context made each in an object that is gone, so the
   counter has passed four. *)
Definition five_kept : value := enc_context [five] (Some five_revision).
Definition kept_cell : nat := (1 + next begun)%nat.
Definition first_cell : nat := (2 + kept_cell)%nat.
Definition within : state :=
  State ((first_cell, Cell 0 five_kept) :: (kept_cell, Cell 0 five_kept) :: memory begun) (S first_cell).
Theorem define_called_within : called_on within.
Proof. exists (halted HaltDeep). vm_compute. discriminate. Qed.
(* It is neither the store the run starts on nor the one it ends on, which have
   no copy of the Context. *)
Theorem within_the_run : exists r, caller_run = Some (Returned ended r) /\
  store_objects ended = store_objects begun /\ store_objects within = (first_cell :: kept_cell :: store_objects begun)%list.
Proof. eexists. vm_compute. repeat split; reflexivity. Qed.
Lemma ended_reached : reached ended.
Proof.
  destruct within_the_run as (r & Run & _).
  exact (reached_caller _ _ _ _ _ _ _ _ _ _ _ _ ended begun_reached kernel_token_free caller_args_pass Run eq_refl).
Qed.

(* The call before it, of `extend` by `extend_kept`, is on the store with the
   first copy, which is reached as well. *)
Definition one_copy : state := State ((kept_cell, Cell 0 five_kept) :: memory begun) (S kept_cell).
Theorem extend_called_on_one_copy :
  makes_call (fun call => caller_from (S (S level)) call 1 extend_kept caller_args deep begun) (caller (S (S level)))
    extend caller_args deep one_copy.
Proof. exists (halted HaltDeep). vm_compute. discriminate. Qed.
Theorem one_copy_reached : reached one_copy.
Proof.
  exact (proj1 (caller_calls_reached _ _ _ _ _ _ _ kernel_token_free (kernel_keeps plain_platform) _ _ _ _ _ _ _ _ _ _ begun_reached
    caller_args_pass extend_called_on_one_copy)).
Qed.

(* The store define is called on is reached, define can extend the Context
   there, and does. *)
Local Definition begun_tables := tables_later 0 (next begun) _ _ _ (Nat.le_0_l _) kernel_token_free.
Theorem within_reached : reached within.
Proof.
  exact (middle_reached (extended_on within) _ _ _ _ _ _ _ _ _ _ _ _ begun_tables begun_reached caller_args_pass define_called_within).
Qed.
Theorem within_extendable : extendable (extended_on within).
Proof.
  apply (middle_extendable (extended_on within) _ _ _ _ _ _ _ _ _ _ _ _ begun_tables begun_reached caller_args_pass define_called_within).
  - exact five_built.
  - vm_compute. reflexivity.
  - intros d. vm_compute. reflexivity.
  - intros p M. discriminate M.
  - apply laid_out_native. vm_compute. reflexivity.
  - apply laid_out_native. vm_compute. reflexivity.
Qed.
Definition define_within : option (outcome state rv) :=
  kernel_at plain_platform level define_point
    [RLoc (context_place (extended_on within)); definition_argument (extended_on within)] deep within.
Definition within_after : state := match define_within with Some (Returned t _) => t | _ => within end.
Definition six_revision : nat :=
  match fetch (memory within_after) (Place 0 None []) with
  | Some (VObj _ [_; (_, VShared (Some k))]) => k
  | _ => 0%nat
  end.
Lemma define_extends_within : exists r, define_within = Some (Returned within_after r) /\
  fetch (memory within_after) (Place 0 None []) = Some (enc_context [five; six] (Some six_revision)).
Proof. eexists. vm_compute. split; reflexivity. Qed.

(* The revision it issues is new there. The copies carry the first one, before
   the call and after it, and the caller ends with the Context of the call. *)
Theorem six_revision_is_new : forall a c, lookup a (memory within) = Some c -> carries six_revision (contents c) = false.
Proof.
  destruct define_extends_within as (r & Run & After).
  exact (middle_revision_is_new (extended_on within) _ _ _ _ _ _ _ _ _ _ _ _ within_after r six six_revision
    begun_tables begun_reached caller_args_pass define_called_within within_extendable Run After).
Qed.
Lemma copies_carry_five_revision :
  lookup first_cell (memory within) = Some (Cell 0 five_kept) /\ lookup kept_cell (memory within) = Some (Cell 0 five_kept) /\
  carries five_revision five_kept = true.
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma ended_with_six : fetch (memory ended) (Place 0 None []) = Some (enc_context [five; six] (Some six_revision)).
Proof. vm_compute. reflexivity. Qed.

(* The same call is not made on either end of the run, though both are reached:
   where define halts on one of them, the caller goes on to its end. *)
Theorem not_called_at_the_ends : forall t, In t [begun; ended] -> ~ called_on t.
Proof.
  intros t I M.
  pose proof (caller_call_halts _ _ _ _ _ _ _ kernel_token_free (kernel_keeps plain_platform) _ _ _ _ _ _ _ _ _ _ begun_reached
    caller_args_pass M HaltDeep) as H.
  destruct I as [<-|[<-|[]]]; vm_compute in H; discriminate H.
Qed.
(* Nor on a store with an object whose revision the counter has not passed:
   that is the theorem, and needs no run. *)
Theorem not_called_on_a_stale_store : ~ called_on (State (memory within) five_revision).
Proof.
  intros M.
  pose proof (reached_below _ (middle_reached _ _ _ _ _ _ _ _ _ _ _ _ _ begun_tables begun_reached caller_args_pass M)) as B.
  destruct copies_carry_five_revision as (L & _ & C). exact (Nat.lt_irrefl _ (B _ _ L five_revision C)).
Qed.
