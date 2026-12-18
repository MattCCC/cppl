(* Bounded data-only input for the extracted checker. The parser is transport
   code: all proof decisions, reconstructed goals and coverage checks are
   performed by the extracted Rocq model. *)
open Cppl_refinement
open CompilationValidationEntry

exception Refused of string
let refuse why = raise (Refused why)
let max_bytes = 128 * 1024 * 1024
let max_field = 16 * 1024 * 1024
let max_nodes = 16 * 1024 * 1024
let max_depth = 1024
let semantic_fuel = Big_int_Z.big_int_of_int 4096
let require_some reason = function Some x -> x | None -> refuse reason
(* The model's strings are lists of characters; the wire's are native. *)
let characters s = Stdlib.List.init (Stdlib.String.length s) (Stdlib.String.get s)
let native characters =
  let out = Buffer.create 64 in
  Stdlib.List.iter (Buffer.add_char out) characters; Buffer.contents out

let read_file path =
  let ic = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr ic) (fun () ->
    let len = in_channel_length ic in
    if len <= 0 || len > max_bytes then refuse "input size outside bound";
    let data = really_input_string ic len in
    (match input_char ic with _ -> refuse "input changed during read" | exception End_of_file -> ());
    data)

let parse s =
  let size = Stdlib.String.length s in
  let pos = ref 0 and nodes = ref 0 in
  let white = function ' ' | '\n' | '\r' | '\t' -> true | _ -> false in
  let skip () = while !pos < size && white s.[!pos] do incr pos done in
  let peek () = skip (); if !pos = size then refuse "unexpected end of input"; s.[!pos] in
  let take c = if peek () <> c then refuse "unexpected delimiter"; incr pos in
  let atom limit =
    skip ();
    let start = !pos in
    while !pos < size && not (white s.[!pos]) && s.[!pos] <> '(' && s.[!pos] <> ')' do
      incr pos;
      if !pos - start > limit then refuse "atom exceeds bound"
    done;
    if !pos = start then refuse "expected atom";
    Stdlib.String.sub s start (!pos-start) in
  let tag () =
    let t = atom 96 in
    if not (Stdlib.String.for_all (function 'a'..'z'|'A'..'Z'|'0'..'9'|'_' -> true | _ -> false) t)
    then refuse "invalid record tag";
    t in
  let number signed =
    let t = atom 40 in
    let len = Stdlib.String.length t in
    let start = if t.[0] = '-' then 1 else 0 in
    if start = len || (start <> 0 && not signed) || len-start > 39 ||
       (t.[start] = '0' && (len <> 1 || start <> 0)) then refuse "noncanonical integer";
    for i = start to len-1 do if t.[i] < '0' || t.[i] > '9' then refuse "invalid integer" done;
    let z = Big_int_Z.big_int_of_string t in
    require_some "integer outside transport bound" (if signed then wire_integer z else wire_natural z) in
  let bytes () =
    let t = atom (2*max_field+1) in
    let len = Stdlib.String.length t in
    if t.[0] <> 'x' || len mod 2 <> 1 then refuse "invalid bytes";
    let digit = function
      | '0'..'9' as c -> Char.code c - Char.code '0'
      | 'a'..'f' as c -> Char.code c - Char.code 'a' + 10
      | _ -> refuse "noncanonical hex byte" in
    let value = Stdlib.List.init ((len-1)/2) (fun i ->
      Char.chr ((digit t.[2*i+1] lsl 4) lor digit t.[2*i+2])) in
    wire_bytes value in
  let rec item depth =
    if depth > max_depth then refuse "record depth exceeds bound";
    incr nodes;
    if !nodes > max_nodes then refuse "record node budget exhausted";
    match peek () with
    | '(' ->
        incr pos;
        let form = atom 1 in
        (match form with
         | "R" -> let t = tag () in wire_record (characters t) (children depth [])
         | "L" -> wire_list (children depth [])
         | "S" -> let x = item (depth+1) in take ')'; wire_some x
         | "N" -> let x = number false in take ')'; x
         | "I" -> let x = number true in take ')'; x
         | "B" -> let x = bytes () in take ')'; x
         | _ -> refuse "unknown wire constructor")
    | ')' -> refuse "unexpected closing delimiter"
    | _ -> (match atom 5 with
      | "none" -> wire_none | "true" -> wire_bool true | "false" -> wire_bool false
      | _ -> refuse "unknown wire atom")
  and children depth acc =
    if peek () = ')' then (incr pos; Stdlib.List.rev acc)
    else let x = item (depth+1) in children depth (x::acc) in
  let result = item 0 in
  skip ();
  if !pos <> size then refuse "trailing input";
  result

let render datum =
  let out = Buffer.create 4096 and nodes = ref 0 in
  let add text =
    if Stdlib.String.length text > max_bytes - Buffer.length out then refuse "output exceeds bound";
    Buffer.add_string out text in
  let rec item depth d =
    if depth > max_depth then refuse "output depth exceeds bound";
    incr nodes;
    if !nodes > max_nodes then refuse "output node budget exhausted";
    match wire_view d with
    | RecordView (tag,xs) -> add "(R "; add (native tag); children depth xs; add ")"
    | ListView xs -> add "(L"; children depth xs; add ")"
    | NoneView -> add "none"
    | SomeView x -> add "(S "; item (depth+1) x; add ")"
    | NaturalView n -> add "(N "; add (Big_int_Z.string_of_big_int n); add ")"
    | IntegerView n -> add "(I "; add (Big_int_Z.string_of_big_int n); add ")"
    | BooleanView b -> add (if b then "true" else "false")
    | BytesView s ->
        if Stdlib.List.compare_length_with s max_field > 0 then refuse "output byte field exceeds bound";
        add "(B x";
        let digits = "0123456789abcdef" in
        Stdlib.List.iter (fun c -> let b = Char.code c in
          add (Stdlib.String.make 1 digits.[b lsr 4]); add (Stdlib.String.make 1 digits.[b land 15])) s;
        add ")"
    | InvalidView -> refuse "invalid byte observation"
  and children depth xs = Stdlib.List.iter (fun x -> add " "; item (depth+1) x) xs in
  item 0 datum; add "\n"; Buffer.contents out

(* A portable Rocq proof input, not a proof emitted by the C++ compiler.
   Re-evaluation in Rocq is independent of the OCaml extraction result. *)
let render_rocq data certificate =
  let out = Buffer.create 4096 and nodes = ref 0 in
  let add text =
    if Stdlib.String.length text > max_bytes - Buffer.length out then
      refuse "Rocq export exceeds bound";
    Buffer.add_string out text in
  let bigint = Big_int_Z.string_of_big_int in
  let rec item depth d =
    if depth > max_depth then refuse "Rocq export depth exceeds bound";
    incr nodes;
    if !nodes > max_nodes then refuse "Rocq export node budget exhausted";
    match wire_view d with
    | RecordView (tag,xs) ->
        add "(DRecord \""; add (native tag); add "\"%string "; children depth xs; add ")"
    | ListView xs -> add "(DList "; children depth xs; add ")"
    | NoneView -> add "DNone"
    | SomeView x -> add "(DSome "; item (depth+1) x; add ")"
    | NaturalView n -> add "(DNat ("; add (bigint n); add ")%N)"
    | IntegerView n -> add "(DInt ("; add (bigint n); add ")%Z)"
    | BooleanView b -> add (if b then "(DBool true)" else "(DBool false)")
    | BytesView bytes ->
        if Stdlib.List.compare_length_with bytes max_field > 0 then refuse "Rocq byte field exceeds bound";
        add "(DBytes [";
        Stdlib.List.iteri (fun i c ->
          if i <> 0 then add ";";
          add (string_of_int (Char.code c)); add "%N") bytes;
        add "])"
    | InvalidView -> refuse "invalid Rocq byte observation"
  and children depth xs =
    add "[";
    Stdlib.List.iteri (fun i x -> if i <> 0 then add ";"; item (depth+1) x) xs;
    add "]" in
  add "(* Untrusted observation; checked by Rocq, not by the exporter. *)\n";
  add "From Stdlib Require Import List String NArith ZArith.\n";
  add "From CppL Require Import RefinementWire CompilationTypedData CompilationValidationEntry.\n";
  add "Import ListNotations RefinementWire.\n";
  add "Definition observed : datum := "; item 0 data; add ".\n";
  add "Definition observation_fuel : nat := "; add (bigint semantic_fuel); add "%nat.\n";
  add "Definition typed_observation := CompilationValidationEntry.typed_observation observation_fuel observed.\n";
  add "Definition resolved_ast := option_map CompilationTypedData.Compilation_resolved_ast typed_observation.\n";
  add "Definition verification_ir := option_map CompilationTypedData.Compilation_f_module typed_observation.\n";
  add "Definition obligations := option_map CompilationTypedData.Compilation_program typed_observation.\n";
  add "Definition reconstructed_goals := CompilationValidationEntry.goals observation_fuel observed.\n";
  add "Definition observed_certificate := CompilationValidationEntry.certify observation_fuel observed.\n";
  (match certificate with
   | None -> ()
   | Some (claims, functions) ->
       add "Example observed_scalar_certificate :\n  observed_certificate = Some (";
       add (bigint claims); add "%nat, "; add (bigint functions); add "%nat).\n";
       (* By need: the checker's index bound is the unary number 2^32. *)
       add "Proof. lazy. reflexivity. Qed.\n";
       add "Print Assumptions observed_scalar_certificate.\n");
  Buffer.contents out

let run mode data =
  match mode with
  | "--observe" ->
      let statuses = require_some "observation refused" (observe semantic_fuel data) in
      if Stdlib.List.exists (function ReplayRejected -> true | _ -> false) statuses then refuse "replay rejected";
      let count f = Stdlib.List.fold_left (fun n x -> if f x then n+1 else n) 0 statuses in
      Printf.sprintf "OBSERVATION-MATCH claims=%d proven=%d relative=%d trusted=%d\n"
        (Stdlib.List.length statuses) (count (function ReplayProven -> true | _ -> false))
        (count (function ReplayRelative -> true | _ -> false)) (count (function ReplayTrusted -> true | _ -> false))
  | "--certify-scalar" ->
      let n,f = require_some "scalar semantic certification refused" (certify semantic_fuel data) in
      Printf.sprintf "SCALAR-FRAGMENT-CERTIFIED claims=%s functions=%s\n"
        (Big_int_Z.string_of_big_int n) (Big_int_Z.string_of_big_int f)
  | "--rocq-scalar" ->
      let n,f = require_some "scalar semantic certification refused" (certify semantic_fuel data) in
      render_rocq data (Some (n,f))
  | "--emit-rocq" -> render_rocq data None
  | "--goals" -> render (require_some "independent goals unavailable" (goals semantic_fuel data))
  | _ -> refuse "unknown mode"

let () =
  let erasure = Array.length Sys.argv = 4 && Sys.argv.(1) = "--erasure" in
  let program = Array.length Sys.argv = 5 && Sys.argv.(1) = "--erasure-program" in
  let paired = Array.length Sys.argv = 4 && Sys.argv.(1) = "--certify-erasure" in
  if not (erasure || program || paired) && Array.length Sys.argv <> 3 then (
    prerr_endline "usage: cppl-refinement-checker (--observe|--certify-scalar|--goals|--emit-rocq|--rocq-scalar) <wire-file> | --erasure <wire-file> <source-path> | --erasure-program <wire-file> <source-path> <source-syntax> | --certify-erasure <certificate> <erased-execution>"; exit 2);
  try
    let data = parse (read_file Sys.argv.(2)) in
    let result =
      if erasure then (
        if not (ErasureUnit.check_unit (characters Sys.argv.(3)) data) then refuse "erasure refused";
        "ERASURE-MATCH\n")
      else if program then (
        let source = parse (read_file Sys.argv.(4)) in
        if not (ErasureSource.check_program (characters Sys.argv.(3)) source data) then
          refuse "source erasure refused";
        "ERASURE-CERTIFIED\n")
      else if paired then (
        let runtime = parse (read_file Sys.argv.(3)) in
        let n,f = require_some "erased execution refused"
          (ErasedExecution.certify_erasure semantic_fuel data runtime) in
        Printf.sprintf "SCALAR-ERASURE-CERTIFIED claims=%s functions=%s\n"
          (Big_int_Z.string_of_big_int n) (Big_int_Z.string_of_big_int f))
      else run Sys.argv.(1) data in
    (* Publish only the complete report; a refused check never emits a prefix. *)
    print_string result; flush stdout
  with
  | Refused why -> prerr_endline why; exit 1
  | Replay_limits.Coefficient_out_of_range -> prerr_endline "arithmetic representation refused"; exit 1
  | Sys_error why -> prerr_endline why; exit 2
  | Stack_overflow | Out_of_memory -> prerr_endline "resource budget exhausted"; exit 2
  | _ -> prerr_endline "refinement checker failed"; exit 2
