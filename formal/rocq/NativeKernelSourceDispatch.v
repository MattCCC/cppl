(* Rebuild the interpreter environment from the parsed program, including
   both passes over member defaults and the public symbol lookup. *)
From Stdlib Require Import List String ZArith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxLexer NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxElaboration
  NativeKernelProgram NativeKernelSourceBytes NativeSourceOctets KernelEntry.
Import ListNotations.
Local Open Scope string_scope.

Record dispatch := Dispatch {
  symbols : names;
  operations : tables;
  fields : list (positive * list (sym * rty * option value));
  constants : dictionary value;
  functions : list (positive * func)
}.

Definition prepare p :=
  let ns := names_of p in
  let ops := program_tables p ns in
  let layouts := layout_table p ns ops in
  let globals := fun ls => global_table p ns ops (fun c => table_lookup c ls) in
  let bare := layouts (fun _ => None) (fun _ => None) in
  let first := layouts (fun n => assoc n (globals bare)) (fun c => table_lookup c bare) in
  let gs := globals first in
  Dispatch ns ops (layouts (fun n => assoc n gs) (fun c => table_lookup c first))
    (dictionary_of gs) (function_table p).

Definition check_index d :=
  match filter (fun f => String.eqb (fn_name (snd f)) "check" && defined (snd f) &&
    String.eqb "kernel/src/check.cpp" (fn_file (snd f))) (functions d) with
  | (i,_)::_ => Some i
  | [] => None
  end.

Definition load_dispatch bytes :=
  match read_sources bytes with
  | Some files =>
    match source_program files with
    | Fine p => let d := prepare p in
        match check_index d with Some i => Some (d,i) | None => None end
    | Refused _ => None
    end
  | None => None
  end.

Definition captured := Dispatch kernel_names kernel_tables kernel_layouts kernel_constants kernel_functions.

Theorem dispatch_exact : load_dispatch source_octets = Some (captured,entry_point).
Proof.
  destruct program_from_bytes as [files [Read Program]].
  unfold load_dispatch. rewrite Read,Program.
  assert (Tables : prepare kernel_program = captured) by (vm_compute;reflexivity).
  rewrite Tables. vm_compute. reflexivity.
Qed.

Definition dispatch_function d i :=
  match table_lookup i (functions d) with
  | Some f => if at_heap_level f then None else Some f
  | None => None
  end.

Fixpoint dispatch_at d E depth i args : exec rv :=
  match depth with
  | O => diverge
  | S k =>
      match dispatch_function d i with
      | None => undefined
      | Some f =>
          run_function (symbols d) (fun n => look (constants d) n)
            (fun c => table_lookup c (fields d)) E (operations d) (dispatch_at d E k) f args
      end
  end.

Lemma dispatch_depth : forall E depth, dispatch_at captured E depth = kernel_at E depth.
Proof.
  intros E depth. induction depth as [|k IH];[reflexivity|].
  cbn [dispatch_at kernel_at]. rewrite IH.
  reflexivity.
Qed.

Definition byte_call bytes E args : exec rv :=
  match load_dispatch bytes with
  | Some (d,i) => fun depth => dispatch_at d E depth i args depth
  | None => undefined
  end.

Theorem byte_call_exact : forall E args depth,
  byte_call source_octets E args depth = kernel E entry_point args depth.
Proof.
  intros E args depth. unfold byte_call. rewrite dispatch_exact,dispatch_depth. reflexivity.
Qed.
