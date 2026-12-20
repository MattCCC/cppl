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

let extract () =
  let env = Global.env () in
  let rows = Environ.fold_constants (fun c d acc ->
    let id = Names.Constant.to_string c in
    if String.starts_with ~prefix:"Stdlib." id || String.starts_with ~prefix:"mathcomp." id
    then (id,c,d)::acc else acc) env [] in
  let file = open_out (Sys.getenv "CPPL_ROLES") in
  List.iter (fun (id,c,d) ->
    let u = UVars.AbstractContext.repr (Environ.constant_context env c) in
    let local = Environ.push_context u env in
    let roles = telescope local d.const_type in
    Printf.fprintf file "%s\t%s\t%s\n" id (if roles="" then "-" else roles)
      (if proposition local d.const_type then "prop" else "data")
  ) (List.sort (fun (a,_,_) (b,_,_) -> String.compare a b) rows);
  close_out file

let () = Mltop.declare_cache_obj_full (Mltop.interp_only_obj extract) "cppl_roles"
