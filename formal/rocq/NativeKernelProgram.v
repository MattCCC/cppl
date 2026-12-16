(* The production kernel as a program of NativeCxxSemantics: the tree of the
   32 pinned sources, the tables its semantics needs, and `kernel`, which runs
   one of its functions. Every table is computed here from the text in
   NativeKernelText; no host tool proposes one. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxLexer NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeKernelText.
Import ListNotations.
Local Open Scope string_scope.

Definition kernel_program : program := Eval vm_compute in
  match parse_files kernel_sources with POk p _ => p | PErr _ _ => empty_program end.
Theorem kernel_program_is_source : parse_files kernel_sources = POk kernel_program nil.
Proof. vm_cast_no_check (eq_refl (POk kernel_program (@nil token))). Qed.

Definition kernel_names : list string := Eval vm_compute in deduplicate (names_of kernel_program) [].

Definition layout := sym -> option (list (sym * rty * option value)).
(* Member defaults and constants may name one another once. *)
Definition bare_layout := Eval vm_compute in
  layout_table kernel_program kernel_names (fun _ => None) (fun _ => None).
Definition bare_globals : list (string * value) := Eval vm_compute in
  global_table kernel_program kernel_names (fun c => table_lookup c bare_layout).
Definition first_layout := Eval vm_compute in
  layout_table kernel_program kernel_names (fun n => assoc n bare_globals) (fun c => table_lookup c bare_layout).
Definition kernel_globals : list (string * value) := Eval vm_compute in
  global_table kernel_program kernel_names (fun c => table_lookup c first_layout).
Definition kernel_layouts := Eval vm_compute in
  layout_table kernel_program kernel_names (fun n => assoc n kernel_globals) (fun c => table_lookup c first_layout).
Definition kernel_layout : layout := fun c => table_lookup c kernel_layouts.
Definition kernel_global (n : string) : option value := assoc n kernel_globals.

Definition kernel_functions : list (positive * func) := Eval vm_compute in function_table kernel_program.
Definition kernel_signatures : list signature := Eval vm_compute in signature_table kernel_program kernel_names.
Definition kernel_members : member_index := Eval vm_compute in
  member_table kernel_program kernel_names kernel_signatures.
Definition kernel_function (i : positive) : option func := table_lookup i kernel_functions.

(* Every call is one deeper. Out of fuel is no outcome, so a statement about
   all the outcomes of `kernel refuse n` for every n is about every run that
   ends. *)
Fixpoint kernel (refuse : nat -> bool) (fuel : nat) (i : positive) (args : list rv) : exec rv :=
  match fuel with
  | O => diverge
  | S fuel =>
      match kernel_function i with
      | Some f => run_function kernel_program kernel_names kernel_global kernel_layout refuse
                    kernel_signatures kernel_members (kernel refuse fuel) fuel f args
      | None => undefined
      end
  end.

(* A name for a function: by its qualified name, file and position among its overloads. *)
Definition kernel_named (file name : string) (nth : nat) : positive :=
  match nth_error (filter (fun f => String.eqb (fn_name (snd f)) name && defined (snd f)
                                    && (String.eqb file "" || String.eqb (fn_file (snd f)) file))
                     kernel_functions) nth with
  | Some (i, _) => i
  | None => 1%positive
  end.
Definition kernel_sym (s : string) : sym :=
  match intern kernel_names s with Some i => i | None => 1%positive end.
