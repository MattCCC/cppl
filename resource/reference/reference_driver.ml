(* Bounded data-only input for the extracted reference resource checker
   (TRUST.md TCB-RES-005). The reader is transport code: it builds the model's
   datum with the model's constructors and nothing else. Whether a record's
   certificate is accepted, and whether that disagrees with the native verdict
   the record states, are decided by the extracted model
   (formal/rocq/ResourceReference.v). A record that cannot be read, or whose
   decision raises, counts as a disagreement. *)
open Cppl_resource_reference

exception Refused of string
let refuse why = raise (Refused why)
let max_bytes = 128 * 1024 * 1024
let max_field = 16 * 1024 * 1024
let max_nodes = 16 * 1024 * 1024
let max_depth = 1024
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

(* One record: the grammar of compiler/driver/src/refinement_snapshot.hpp. *)
let parse s =
  let size = Stdlib.String.length s in
  let pos = ref 0 and nodes = ref 0 in
  let white = function ' ' | '\r' | '\t' -> true | _ -> false in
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

let number n = Big_int_Z.string_of_big_int n
let assurance n = match number n with
  | "0" -> "checked" | "1" -> "conditional" | "2" -> "rejected" | other -> "unknown-" ^ other
let assumption n = match number n with
  | "0" -> "imported-summary" | "1" -> "asserted-summary" | "2" -> "trusted-boundary"
  | "3" -> "relative-evidence" | other -> "unknown-" ^ other
let listed f xs = if xs = [] then "-" else Stdlib.String.concat "," (Stdlib.List.map f xs)

let describe = function
  | ReferenceMalformed -> "malformed"
  | ReferenceDecided (accepted, native_assurance, kinds, symbols) ->
      Printf.sprintf "%s native=%s assumptions=%s functions=%s"
        (if accepted then "accepted" else "refused") (assurance native_assurance)
        (listed assumption kinds) (listed native symbols)

let () =
  match Sys.argv with
  | [| _; path |] ->
      (try
        let lines = Stdlib.String.split_on_char '\n' (read_file path) in
        let records = ref 0 and disagreements = ref 0 in
        Stdlib.List.iter (fun line ->
          if line <> "" then begin
            incr records;
            let outcome =
              try
                let result = reference_check (parse line) in
                Some (describe result, reference_disagrees result)
              with
              | Refused why -> prerr_endline ("cppl-resource-checker: record refused: " ^ why); None
              | Stack_overflow | Out_of_memory | Replay_limits.Coefficient_out_of_range | Failure _
              | Invalid_argument _ | Not_found | Division_by_zero ->
                  prerr_endline "cppl-resource-checker: record exceeds a bound of the replay"; None in
            match outcome with
            | Some (text, disagrees) ->
                if disagrees then incr disagreements;
                Printf.printf "record %d: %s agreement=%s\n" !records text (if disagrees then "NO" else "yes")
            | None -> incr disagreements; Printf.printf "record %d: unread agreement=NO\n" !records
          end) lines;
        if !records = 0 then refuse "no record";
        Printf.printf "records=%d disagreements=%d\n" !records !disagreements;
        exit (if !disagreements = 0 then 0 else 1)
      with
      | Refused why -> prerr_endline ("cppl-resource-checker: " ^ why); exit 2
      | Sys_error why -> prerr_endline ("cppl-resource-checker: " ^ why); exit 2)
  | _ -> prerr_endline "usage: cppl-resource-checker <resource-check-records>"; exit 2
