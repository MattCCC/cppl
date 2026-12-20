(* Loaded after the requested libraries in a disposable Rocq session. *)
open Names
open Declarations
module S = Set.Make(String)

let atom s =
  String.iter (function '\t' | '\r' | '\n' | ' ' | ',' -> failwith "invalid identifier" | _ -> ()) s;
  s

let name c = atom (Constant.to_string c)
let ind (m,i) = atom (MutInd.to_string m) ^ ":" ^ string_of_int i
let reference t = match Constr.kind t with
  | Const (c,_) -> Some (name c)
  | Ind (i,_) | Construct ((i,_),_) -> Some (ind i)
  | _ -> None

let dependencies t =
  let rec walk s t =
    let s = match reference t with Some r -> S.add r s | None -> s in
    Constr.fold walk s t
  in
  match S.elements (walk S.empty t) with [] -> "-" | xs -> String.concat "," xs

let syntax t =
  let b = Buffer.create 128 in
  let emit x = Buffer.add_string b x; Buffer.add_char b ' ' in
  let rec visit t = match Constr.kind t with
    | Prod (n,a,r) ->
        let id = match n.Context.binder_name with Anonymous -> "_" | Name n -> atom (Id.to_string n) in
        emit ("p:" ^ id); visit a; visit r
    | Rel n -> emit ("v:" ^ string_of_int (n-1))
    | App (f,args) -> emit ("a:" ^ string_of_int (Array.length args)); visit f; Array.iter visit args
    | Const (c,u) when UVars.Instance.is_empty u -> emit ("c:" ^ name c)
    | Ind (i,u) when UVars.Instance.is_empty u -> emit ("i:" ^ ind i)
    | Construct ((i,n),u) when UVars.Instance.is_empty u ->
        emit ("k:" ^ ind i ^ ":" ^ string_of_int n)
    | Lambda (_,a,r) -> emit "l:_"; visit a; visit r
    | LetIn (_,v,a,r) -> emit "d:_"; visit a; visit v; visit r
    | Sort s when Sorts.is_prop s -> emit "u:Prop"
    | Sort _ -> emit "x:sort"
    | Const (c,_) -> emit ("x:polymorphic:" ^ name c)
    | Ind (i,_) -> emit ("x:polymorphic:" ^ ind i)
    | Construct ((i,n),_) -> emit ("x:polymorphic:" ^ ind i ^ ":" ^ string_of_int n)
    | _ ->
        (* Preserve child boundaries for diagnostics. No conversion rule for x. *)
        emit ("x:unsupported:" ^ string_of_int (Constr.fold (fun n _ -> n+1) 0 t));
        Constr.iter visit t
  in
  visit t; String.trim (Buffer.contents b)

let extract () =
  let env = Global.env () in
  let ch = open_out (Sys.getenv "CPPL_DECLS") in
  let rows = Environ.fold_constants (fun c d acc ->
    let id = name c in
    if String.starts_with ~prefix:"Stdlib." id || String.starts_with ~prefix:"mathcomp." id
    then (id,d)::acc else acc) env [] in
  List.iter (fun (id,d) ->
    let kind = match d.const_body with
      | OpaqueDef _ -> "opaque" | Def _ -> "definition" | _ -> "external" in
    let proof = match Global.body_of_constant_body Library.indirect_accessor d with
      | Some (t,_,_) -> dependencies t | None -> "-" in
    Printf.fprintf ch "D1\trocq\t%s\t%s\t%s\t%s\t%s\n"
      id kind (syntax d.const_type) (dependencies d.const_type) proof
  ) (List.sort (fun (a,_) (b,_) -> String.compare a b) rows);
  close_out ch

let () =
  if Sys.getenv_opt "CPPL_DECLS" <> None then
    Mltop.declare_cache_obj_full (Mltop.interp_only_obj extract) "cppl_math"
