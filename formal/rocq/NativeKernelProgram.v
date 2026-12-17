(* The production kernel as a program of NativeCxxSemantics: the tree of the
   32 pinned sources, the tables its semantics needs, and `kernel`, which runs
   one of its functions. Every table is computed here from the text in
   NativeKernelText; no host tool proposes one. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxLexer NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxElaboration NativeKernelText.
Import ListNotations.
Local Open Scope string_scope.

(* The elaborated program: every call of a function of the kernel names the
   function that C++ overload resolution chooses for it. *)
Definition kernel_source : checked program := Eval vm_compute in source_program kernel_sources.
Definition kernel_program : program := Eval vm_compute in
  match kernel_source with Fine p => p | Refused _ => empty_program end.
(* No call of the kernel is without a viable function or ambiguous. *)
Theorem kernel_program_is_source : source_program kernel_sources = Fine kernel_program.
Proof. vm_cast_no_check (eq_refl (Fine kernel_program)). Qed.

Definition kernel_names : names := Eval vm_compute in names_of kernel_program.
Definition kernel_tables : tables := Eval vm_compute in program_tables kernel_program kernel_names.

Definition layout := sym -> option (list (sym * rty * option value)).
(* Member defaults and constants may name one another once. *)
Definition bare_layout := Eval vm_compute in
  layout_table kernel_program kernel_names kernel_tables (fun _ => None) (fun _ => None).
Definition bare_globals : list (string * value) := Eval vm_compute in
  global_table kernel_program kernel_names kernel_tables (fun c => table_lookup c bare_layout).
Definition first_layout := Eval vm_compute in
  layout_table kernel_program kernel_names kernel_tables (fun n => assoc n bare_globals) (fun c => table_lookup c bare_layout).
Definition kernel_globals : list (string * value) := Eval vm_compute in
  global_table kernel_program kernel_names kernel_tables (fun c => table_lookup c first_layout).
Definition kernel_layouts := Eval vm_compute in
  layout_table kernel_program kernel_names kernel_tables (fun n => assoc n kernel_globals) (fun c => table_lookup c first_layout).
Definition kernel_layout : layout := fun c => table_lookup c kernel_layouts.
Definition kernel_constants : dictionary value := Eval vm_compute in dictionary_of kernel_globals.
Definition kernel_global (n : string) : option value := look kernel_constants n.

Definition kernel_functions : list (positive * func) := Eval vm_compute in function_table kernel_program.
(* The functions of FrameBuffer and OrderedTable have no run at this level: the
   machine runs their operations, and NativeCxxHeap their sources. *)
Definition at_heap_level (f : func) : bool := member_of (fn_class f) container_classes.
Definition kernel_function (i : positive) : option func :=
  match table_lookup i kernel_functions with
  | Some f => if at_heap_level f then None else Some f
  | None => None
  end.

(* One function, given what the functions it calls do. *)
Definition kernel_body (refuse : platform) (call : positive -> list rv -> exec rv) (i : positive) (args : list rv) : exec rv :=
  match kernel_function i with
  | Some f => run_function kernel_names kernel_global kernel_layout refuse kernel_tables call f args
  | None => undefined
  end.
(* Every call is one deeper. *)
Fixpoint kernel_at (refuse : platform) (depth : nat) (i : positive) (args : list rv) : exec rv :=
  match depth with
  | O => diverge
  | S depth => kernel_body refuse (kernel_at refuse depth) i args
  end.
Definition kernel (refuse : platform) (i : positive) (args : list rv) : exec rv := fun d => kernel_at refuse d i args d.

(* A name for a function: by its qualified name, file and position among its overloads. *)
Definition kernel_lookup (file name : string) (nth : nat) : option positive :=
  match nth_error (filter (fun f => String.eqb (fn_name (snd f)) name && defined (snd f)
                                    && (String.eqb file "" || String.eqb (fn_file (snd f)) file))
                     kernel_functions) nth with
  | Some (i, _) => Some i
  | None => None
  end.

(* A failed lookup cannot dispatch to an unrelated function. *)
Definition missing_function : positive := Eval vm_compute in
  Pos.succ (fold_right (fun entry n => Pos.max (fst entry) n) 1%positive kernel_functions).
Lemma missing_function_undefined : kernel_function missing_function = None.
Proof. vm_compute. reflexivity. Qed.

Definition kernel_named (file name : string) (nth : nat) : positive :=
  match kernel_lookup file name nth with Some i => i | None => missing_function end.
Lemma primitive_header_resolves :
  kernel_lookup "kernel/include/cppl/kernel/term.hpp" "Term::primitive" 0 <> None /\
  kernel_lookup "kernel/src/term.cpp" "Term::primitive" 0 = None.
Proof. vm_compute. split; [discriminate | reflexivity]. Qed.

Definition kernel_sym (s : string) : sym :=
  match intern kernel_names s with Some i => i | None => 1%positive end.
