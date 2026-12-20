(* Classification only. The D1 export remains the source of every term. *)
open Declarations

let proposition env ty =
  let sigma = Evd.from_env env in
  let sort = Retyping.get_sort_of env sigma (EConstr.of_constr ty) in
  Sorts.is_prop (EConstr.ESorts.kind sigma sort)

let rec telescope env ty =
  match Constr.kind ty with
  | Prod (binder,dom,rest) ->
      let role = if proposition env dom then "h" else
        match Constr.kind dom with
        | Sort s when Sorts.is_prop s -> "p"
        | Sort _ -> "t"
        | Prod _ -> "f"
        | _ -> "v"
      in
      let env = Environ.push_rel (Context.Rel.Declaration.LocalAssum (binder,dom)) env in
      role ^ telescope env rest
  | _ -> ""

(* Store one descriptor per opaque D1 token in the traversal order of
   extract.ml. Relative indices are interpreted under the explicit binder
   increments for each child. Never guess the order of Case arguments. *)
let hex s =
  let b = Buffer.create 64 in
  String.iter (fun c -> Printf.bprintf b "%02x" (Char.code c)) s;
  Buffer.contents b

let universes u = hex (Pp.string_of_ppcmds (UVars.Instance.pr Sorts.raw_printer u))
let ints a = String.concat "." (Array.to_list (Array.map string_of_int a))

let details ty =
  let out = ref [] in
  let emit s = out := s :: !out in
  let rec visit t = match Constr.kind t with
    | Prod (_,a,b) | Lambda (_,a,b) -> visit a; visit b
    | LetIn (_,v,a,b) -> visit a; visit v; visit b
    | App (f,args) -> visit f; Array.iter visit args
    | Rel _ -> ()
    | Sort s ->
        if not (Sorts.is_prop s) then
          emit ("sort:" ^ hex (Pp.string_of_ppcmds (Sorts.pr Sorts.raw_printer s)))
    | Const (_,u) | Ind (_,u) | Construct (_,u) ->
        if not (UVars.Instance.is_empty u) then emit ("levels:" ^ universes u)
    | _ ->
        let descriptor = match Constr.kind t with
          | Proj (p,_,_) -> Printf.sprintf "proj:%s:%b"
              (hex (Names.Projection.to_string p)) (Names.Projection.unfolded p)
          | Case (ci,u,params,_,iv,_,branches) ->
              let mi,n = ci.ci_ind in
              let inversion = match iv with NoInvert -> "-" | CaseInvert v ->
                string_of_int (Array.length v.indices) in
              Printf.sprintf "case:%s:%d:%s:%d:%d:%s:%s:%s:%d"
                (hex (Names.MutInd.to_string mi)) n (universes u) ci.ci_npar
                (Array.length params) (ints ci.ci_cstr_ndecls) (ints ci.ci_cstr_nargs)
                inversion (Array.length branches)
          | Fix ((recargs,i),_) -> Printf.sprintf "fix:%s:%d" (ints recargs) i
          | CoFix (i,_) -> "cofix:" ^ string_of_int i
          | Cast (_,_,_) -> "cast"
          | Int n -> "int:" ^ Uint63.to_string n
          | Float f -> "float:" ^ Float64.to_string f
          | String s -> "string:" ^ hex (Pstring.to_string s)
          | Array (u,items,_,_) -> Printf.sprintf "array:%s:%d" (universes u) (Array.length items)
          | _ -> failwith "unclassified source term"
        in
        let children = ref [] in
        Constr.iter_with_binders succ (fun depth child ->
            children := (depth,child) :: !children) 0 t;
        let children = List.rev !children in
        let actual = ref [] in
        Constr.iter (fun child -> actual := child :: !actual) t;
        if not (List.for_all2 (fun a (_,b) -> Constr.equal a b) (List.rev !actual) children)
        then failwith "D1 child order";
        emit (descriptor ^ "/" ^ ints (Array.of_list (List.map fst children)));
        List.iter (fun (_,child) -> visit child) children
  in
  visit ty;
  String.concat " " (List.rev !out)

let extract () =
  let env = Global.env () in
  let rows = Environ.fold_constants (fun c d acc ->
    let id = Names.Constant.to_string c in
    if String.starts_with ~prefix:"Stdlib." id || String.starts_with ~prefix:"mathcomp." id
    then (id,c,d)::acc else acc) env [] in
  let file = open_out (Sys.getenv "CPPL_ROLES") in
  List.iter (fun (id,c,d) ->
    if Sys.getenv_opt "CPPL_DETAILS" = Some "terms" then (
      let kind = match d.const_body with
        | OpaqueDef _ -> "opaque" | Def _ -> "definition" | _ -> "external" in
      let deps, body, slots = match Global.body_of_constant_body Library.indirect_accessor d with
        | None -> "-", "-", ""
        | Some (t,_,_) -> Extract.dependencies t, Extract.syntax t, details t in
      Printf.fprintf file "T1\trocq\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n"
        id kind (Extract.syntax d.const_type) (Extract.dependencies d.const_type) deps body slots
    ) else if Sys.getenv_opt "CPPL_DETAILS" = Some "1" then (
      let row = details d.const_type in
      if row <> "" then Printf.fprintf file "%s\t%s\n" id row
    ) else
    let u = UVars.AbstractContext.repr (Environ.constant_context env c) in
    let local = Environ.push_context u env in
    let roles = telescope local d.const_type in
    Printf.fprintf file "%s\t%s\t%s\n" id (if roles="" then "-" else roles)
      (if proposition local d.const_type then "prop" else "data")
  ) (List.sort (fun (a,_,_) (b,_,_) -> String.compare a b) rows);
  close_out file

let () = Mltop.declare_cache_obj_full (Mltop.interp_only_obj extract) "cppl_roles"
