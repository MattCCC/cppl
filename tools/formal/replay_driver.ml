(* Only the private transport is decoded here. The canonical cppl-evidence
   reader is C++; all logical decisions are in the extracted Rocq module.
   No Obj.magic, Marshal, evaluation of supplied source, or native-width
   conversion of mathematical numbers. *)
open Cppl_checker

(* A process resource check only. No wire data crosses this boundary. *)
external prepare_replay_stack : unit -> bool = "cppl_prepare_replay_stack"

exception Bad_wire
let bad () = raise Bad_wire
let max_bytes = 128 * 1024 * 1024
let max_depth = 520
(* bit_bounds.cpp emits over 17 million wire atoms and forms. *)
let max_nodes = 24 * 1024 * 1024

type wire = Atom of string | Form of wire list

let parse ?(schema=false) depth_limit s =
  let size = Stdlib.String.length s in
  let pos = ref 0 and nodes = ref 0 in
  let whitespace = function ' ' | '\n' -> true | _ -> false in
  let skip () = while !pos < size && whitespace s.[!pos] do incr pos done in
  let rec item depth =
    if depth > depth_limit then bad ();
    incr nodes;
    if !nodes > (if schema then 3072 else max_nodes) then bad ();
    skip ();
    if !pos = size then bad ();
    match s.[!pos] with
    | '(' ->
        incr pos;
        let rec rest acc =
          skip ();
          if !pos = size then bad ();
          if s.[!pos] = ')' then (incr pos; Form (Stdlib.List.rev acc))
          else let value = item (depth + 1) in rest (value :: acc)
        in rest []
    | ')' -> bad ()
    | _ ->
        let start = !pos in
        while !pos < size && not (whitespace s.[!pos]) && s.[!pos] <> '(' && s.[!pos] <> ')' do
          (match s.[!pos] with 'a'..'z' | 'A'..'Z' | '0'..'9' | '-' -> ()
            | '_' when schema -> () | _ -> bad ());
          incr pos
        done;
        if !pos = start || !pos - start > 131073 then bad ();
        Atom (Stdlib.String.sub s start (!pos - start))
  in
  let result = item 0 in
  skip ();
  if !pos <> size then bad ();
  result

let list f = function
  | Form (Atom "L" :: xs) -> Stdlib.List.rev (Stdlib.List.rev_map f xs)
  | _ -> bad ()
let pair f g = function
  | Form [Atom "Pair"; a; b] -> (f a, g b)
  | _ -> bad ()
let bool = function Atom "true" -> true | Atom "false" -> false | _ -> bad ()
let integer = function
  | Atom s ->
      let len = Stdlib.String.length s in
      let start = if len > 0 && s.[0] = '-' then 1 else 0 in
      if len = start || len - start > 39 then bad ();
      if s.[start] = '0' && (len - start <> 1 || start <> 0) then bad ();
      for i = start to len - 1 do
        if s.[i] < '0' || s.[i] > '9' then bad ()
      done;
      Big_int_Z.big_int_of_string s
  | _ -> bad ()
let nat w =
  let n = integer w in
  if Big_int_Z.sign_big_int n < 0 then bad (); n
let bytes = function
  | Atom s when Stdlib.String.length s > 0 && s.[0] = 'x' && Stdlib.String.length s mod 2 = 1 ->
      let digit = function
        | '0'..'9' as c -> Stdlib.Char.code c - Stdlib.Char.code '0'
        | 'a'..'f' as c -> Stdlib.Char.code c - Stdlib.Char.code 'a' + 10
        | _ -> bad ()
      in
      Stdlib.String.init ((Stdlib.String.length s - 1) / 2) (fun i ->
        Stdlib.Char.chr (16 * digit s.[2*i+1] + digit s.[2*i+2]))
  | _ -> bad ()

let fmt = function Atom "Binary32" -> Binary32 | Atom "Binary64" -> Binary64 | _ -> bad ()
let op = function
  | Atom "AddWrap" -> AddWrap | Atom "SubWrap" -> SubWrap | Atom "MulWrap" -> MulWrap
  | Atom "OEq" -> OEq | Atom "ONe" -> ONe | Atom "OLt" -> OLt | Atom "OLe" -> OLe
  | Atom "OGt" -> OGt | Atom "OGe" -> OGe | Atom "ONot" -> ONot | Atom "OSelect" -> OSelect
  | Atom "AddFits" -> AddFits | Atom "SubFits" -> SubFits | Atom "MulFits" -> MulFits
  | Atom "OQuot" -> OQuot | Atom "ORem" -> ORem | Atom "OConvert" -> OConvert
  | _ -> bad ()
let fop = function
  | Atom "FAdd" -> FAdd | Atom "FSub" -> FSub | Atom "FMul" -> FMul | Atom "FDiv" -> FDiv
  | Atom "FNeg" -> FNeg | Atom "FEq" -> FEq | Atom "FLt" -> FLt | Atom "FLe" -> FLe
  | Atom "FUnord" -> FUnord | Atom "IsNan" -> IsNan | Atom "IsInf" -> IsInf
  | Atom "IsFinite" -> IsFinite | Atom "Signbit" -> Signbit | Atom "FOfInt" -> FOfInt
  | Atom "FTrunc" -> FTrunc | Atom "FConvert" -> FConvert | _ -> bad ()
let rec ty = function
  | Form [Atom "TInt"; w; s] -> TInt (nat w, bool s)
  | Form [Atom "TValue"; id; obs] -> TValue (bytes id, list ty obs)
  | Form [Atom "TIndexed"; e; k] -> TIndexed (ty e, nat k)
  | Form [Atom "TFloat"; f] -> TFloat (fmt f)
  | _ -> bad ()
let rec term = function
  | Form [Atom "Var"; i] -> Var (nat i)
  | Form [Atom "Lit"; w; s; z] -> Lit (nat w, bool s, integer z)
  | Form [Atom "Call"; d; args] -> Call (nat d, list term args)
  | Form [Atom "Prim"; o; w; s; args] -> Prim (op o, nat w, bool s, list term args)
  | Form [Atom "Proj"; t; i; a] -> Proj (ty t, nat i, term a)
  | Form [Atom "Elem"; t; a; b] -> Elem (ty t, term a, term b)
  | Form [Atom "FLit"; f; z] -> FLit (fmt f, integer z)
  | Form [Atom "FPrim"; o; t; args] -> FPrim (fop o, ty t, list term args)
  | _ -> bad ()
let rec prop = function
  | Form [Atom "PEq"; t; a; b] -> PEq (ty t, term a, term b)
  | Form [Atom "PAll"; t; p] -> PAll (ty t, prop p)
  | Form [Atom "PEx"; t; p] -> PEx (ty t, prop p)
  | Form [Atom "PImp"; a; b] -> PImp (prop a, prop b)
  | Form [Atom "PAnd"; a; b] -> PAnd (prop a, prop b)
  | Form [Atom "POr"; a; b] -> POr (prop a, prop b)
  | Atom "PFalse" -> PFalse
  | _ -> bad ()
let coefficients = list (pair nat integer)
let rec cert = function
  | Form [Atom "FarkasSum"; xs] -> FarkasSum (coefficients xs)
  | Form [Atom "IntegerSplit"; xs; z; a; b] -> IntegerSplit (coefficients xs, integer z, cert a, cert b)
  | Form [Atom "DisjunctionCases"; i; a; b] -> DisjunctionCases (nat i, cert a, cert b)
  | _ -> bad ()
let rec proof = function
  | Atom "ERefl" -> ERefl
  | Form [Atom "EAllI"; t; e] -> EAllI (ty t, proof e)
  | Form [Atom "EAllE"; p; e; t] -> EAllE (prop p, proof e, term t)
  | Form [Atom "EHyp"; k] -> EHyp (nat k)
  | Form [Atom "EImpI"; p; e] -> EImpI (prop p, proof e)
  | Form [Atom "EImpE"; p; a; b] -> EImpE (prop p, proof a, proof b)
  | Form [Atom "EEqE"; t; a; b; p; e; f] -> EEqE (ty t, term a, term b, prop p, proof e, proof f)
  | Form [Atom "ECond"; t; c; a; b; p; e; f] -> ECond (ty t, term c, term a, term b, prop p, proof e, proof f)
  | Form [Atom "ELin"; fs; k] -> ELin (list (pair prop proof) fs, cert k)
  | Form [Atom "EAndI"; a; b] -> EAndI (proof a, proof b)
  | Form [Atom "EAndE"; p; e; s] -> EAndE (prop p, proof e, bool s)
  | Form [Atom "EOrI"; e; s] -> EOrI (proof e, bool s)
  | Form [Atom "EOrE"; p; e; a; b] -> EOrE (prop p, proof e, proof a, proof b)
  | Form [Atom "EFalseE"; e] -> EFalseE (proof e)
  | Form [Atom "EInd"; t; a; b] -> EInd (ty t, proof a, proof b)
  | Form [Atom "EExI"; t; w; p; e] -> EExI (ty t, term w, prop p, proof e)
  | Form [Atom "EExE"; p; a; b] -> EExE (prop p, proof a, proof b)
  | Form [Atom "EFloat"; k; ts] -> EFloat (nat k, list ty ts)
  | Form [Atom "EInt"; k; ts] -> EInt (nat k, list ty ts)
  | _ -> bad ()
let definition = function
  | Form [Atom "ReplayDefinition"; id; ps; r; b] -> ReplayDefinition (nat id, list ty ps, ty r, term b)
  | _ -> bad ()
let optional f = function
  | Atom "None" -> None
  | Form [Atom "Some"; p] -> Some (f p)
  | _ -> bad ()
let payload = function
  | Form [Atom "Some"; p] -> ReplayProof (proof p)
  | Form [Atom "Assumption"; name] -> ReplayAssumption (bytes name)
  | _ -> bad ()
(* SCHEMA-004,067. No token identities or alignment verdicts come
   from the emitter. Decode the source before running the extracted
   check. Other projections still require native reconstruction. *)
exception Nonlogical
exception Misaligned
type declaration =
  | Propositions of Big_int_Z.big_int * logical list * logical
  | Congruence of rigid_entry list * equations

let claimed earlier index digest =
  match Stdlib.Hashtbl.find_opt earlier index with
  | Some (prior, decl, statement, _) when Stdlib.String.length digest = 65 && digest.[0] = 'd' &&
      prior = Stdlib.String.sub digest 1 64 -> (decl, statement)
  | _ -> raise Misaligned
let dependency earlier index digest = Stdlib.fst (claimed earlier index digest)
(* The statement of an earlier typed claim as written: its context, its
   premises and its conclusion. *)
let stated earlier index digest =
  match Stdlib.snd (claimed earlier index digest) with
  | Some s -> s
  | None -> raise Nonlogical

let reference = function
  | Form [Atom "ref"; i] -> nat i
  | Form (Atom "ref" :: _) -> bad ()
  | _ -> raise Nonlogical
let rigid_sort_id = function
  | Form [Atom "rigid"; i] -> nat i
  | Form (Atom "rigid" :: _) -> bad ()
  | _ -> raise Nonlogical
let rigid_parameter = function
  | Form [Atom "sort"; u] -> RSort (nat u)
  | Form [Atom "rigid"; i] -> RigidValue (nat i)
  | Form (Atom "fn" :: Atom "0" :: signature) ->
      (match Stdlib.List.rev_map rigid_sort_id signature with
       | result :: args -> ROperation (Stdlib.List.rev args, result)
       | [] -> bad ())
  | Form (Atom ("fn" | "rigid") :: _) -> bad ()
  | _ -> raise Nonlogical
let equation h =
  let premise = match h with Form [Atom "named"; Atom "0"; p] -> p | _ -> h in
  match premise with
  | Form [Atom "eq"; Atom "0"; x; y] -> (reference x, reference y)
  | Form (Atom "eq" :: _) -> bad ()
  | _ -> raise Nonlogical
let congruence earlier ctx given q edge goal =
  match q with
  | Form [Atom "eq"; Atom "0"; Form (Atom "call" :: f :: xs); Form (Atom "call" :: g :: ys)] ->
      (try
         let scope = Stdlib.List.map rigid_parameter ctx in
         let claim = { eq_given = Stdlib.List.map equation given;
                       eq_f = nat f; eq_xs = Stdlib.List.map reference xs;
                       eq_g = nat g; eq_ys = Stdlib.List.map reference ys } in
         let aligned = match edge with
           | Form [Atom "direct"; Atom "0"] -> eq_check scope claim goal
           | Form (Atom "forall_elim" :: Atom index :: Form [Atom digest; Atom "0"] :: actuals) ->
               (match dependency earlier index digest with
                | Some (Congruence (formals, prior)) ->
                    eq_apply formals prior (Stdlib.List.map reference actuals) scope claim goal
                | Some (Propositions (arity, hs, result)) ->
                    if not (Big_int_Z.eq_big_int arity (Big_int_Z.big_int_of_int (Stdlib.List.length actuals)))
                    then raise Misaligned;
                    (match hs, result, actuals with
                     | [LSlot i], LSlot j, [actual] when Big_int_Z.sign_big_int i = 0 &&
                         Big_int_Z.sign_big_int j = 0 ->
                         actual = q && eq_fact scope claim goal
                     | _ when Stdlib.List.for_all (function Form [Atom "ref"; _] -> true | _ -> false) actuals ->
                         raise Misaligned
                     | _ -> raise Nonlogical)
                | None -> raise Nonlogical)
           | _ -> bad () in
         if not aligned then raise Misaligned;
         Some (Congruence (scope, claim))
       with Nonlogical -> None)
  | _ -> None

let rec logical = function
  | Form [Atom "ref"; i] -> LSlot (nat i)
  | Form [Atom "top"; Atom "0"] -> LTop
  | Form [Atom "bottom"; Atom "0"] -> LBottom
  | Form [Atom "and"; Atom "0"; a; b] -> LBoth (logical a, logical b)
  | Form [Atom "or"; Atom "0"; a; b] -> LEither (logical a, logical b)
  | Form [Atom "imp"; Atom "0"; a; b] -> LArrow (logical a, logical b)
  | Form [Atom "iff"; Atom "0"; a; b] -> LIff (logical a, logical b)
  | Form (Atom ("all" | "some" | "eq" | "heq" | "le" | "lt" | "holds" | "contains") :: _) ->
      raise Nonlogical
  | _ -> bad ()
(* SCHEMA-007. A `bool` split over propositions, flags and predicates of
   flags is rebuilt by the extracted case_split_check. Any other split
   stays with the uniform replay. *)
let case_entry = function
  | Form [Atom "prop"; Atom "0"] -> CaseProp
  | Form [Atom "boolean"; Atom "0"] -> CaseFlag
  | Form (Atom "fn" :: Atom "0" :: signature) ->
      (match Stdlib.List.rev signature with
       | Form [Atom "prop"; Atom "0"] :: (_ :: _ as args)
         when Stdlib.List.for_all (fun a -> a = Form [Atom "boolean"; Atom "0"]) args ->
           CasePredicate (Big_int_Z.big_int_of_int (Stdlib.List.length args))
       | _ -> raise Nonlogical)
  | _ -> raise Nonlogical
let flag_arg = function
  | Form [Atom "ref"; i] -> FlagSlot (nat i)
  | Form [Atom "decide"; Atom "0"; Form [Atom "top"; Atom "0"]] -> FlagValue true
  | Form [Atom "decide"; Atom "0"; Form [Atom "bottom"; Atom "0"]] -> FlagValue false
  | _ -> raise Nonlogical
let rec case_form = function
  | Form [Atom "ref"; i] -> CaseAtom (nat i)
  | Form (Atom "call" :: k :: (_ :: _ as args)) -> CaseApp (nat k, Stdlib.List.map flag_arg args)
  | Form [Atom "top"; Atom "0"] -> CaseTop
  | Form [Atom "bottom"; Atom "0"] -> CaseBottom
  | Form [Atom "and"; Atom "0"; a; b] -> CaseBoth (case_form a, case_form b)
  | Form [Atom "or"; Atom "0"; a; b] -> CaseEither (case_form a, case_form b)
  | Form [Atom "imp"; Atom "0"; a; b] -> CaseArrow (case_form a, case_form b)
  | Form [Atom "iff"; Atom "0"; a; b] -> CaseIff (case_form a, case_form b)
  | _ -> raise Nonlogical
let cases ctx given conclusion goal =
  try
    let entries = Stdlib.List.map case_entry ctx in
    let case_premise = function
      | Form [Atom "named"; Atom "0"; p] -> case_form p
      | h -> case_form h in
    let hs = Stdlib.List.map case_premise given and q = case_form conclusion in
    let flags = Stdlib.List.filter (fun t -> t = CaseFlag) entries in
    if Stdlib.List.length entries > 64 || Stdlib.List.length flags > 12 ||
       not (Stdlib.List.for_all (case_typed entries) (q :: hs)) then raise Nonlogical;
    if not (case_split_check entries hs q goal) then raise Misaligned;
    None
  with Nonlogical -> None

(* SCHEMA-076. Each read whose witness is a guard is checked again by the
   extracted gcheck over the scope skeleton of its formula: the second
   operand of `imp`/`and` sees the conjuncts of the first, that of `or` the
   negation of the first, the arms of a choice its condition and the
   negation; every other node keeps the scope of its parent, as in
   Witnesses::resolve. The body of a collection term sees the guard of its
   `within` like the consequent of an implication (COLLTERM-001,
   COLLTERM-003). The guard at the witness position must be the bound
   of exactly this read: `lt(i, size(s))` or `contains(s, i)`. The model
   treats conditions as atoms. Before treating a bound as an atom we
   check the reads in both operands under their own enclosing guards.
   One projection per read depth keeps the original guard positions. *)
let rec guarded = function
  | Form [Atom "guard_witness"; _] -> true
  | Form xs -> Stdlib.List.exists guarded xs
  | Atom _ -> false
let rec needs_witness = function
  | Form (Atom "transport" :: _) -> true
  | Form xs -> Stdlib.List.exists needs_witness xs
  | Atom _ -> false
(* Two occurrences may cite different proofs of the same bound. Only
   ignore the proof position when comparing the operands, never when
   checking a witness in its original scope. *)
let rec read_operand = function
  | Form [Atom "branch"; Atom "0"; p; a; b] ->
      Form [Atom "choice"; Atom "0"; read_operand p; read_operand a; read_operand b]
  | Form [Atom "at"; Atom "0"; s; i; Form [Atom ("guard_witness" | "case_witness" | "witness"); _]] ->
      Form [Atom "at"; Atom "0"; read_operand s; read_operand i]
  | Form [Atom "transport"; Atom "0"; s; j; Form [Atom ("guard_witness" | "case_witness" | "witness"); _]] ->
      Form [Atom "transport"; Atom "0"; read_operand s; read_operand j]
  | Form xs -> Form (Stdlib.List.map read_operand xs)
  | Atom _ as atom -> atom
(* SCHEMA-011. For a direct @Sized parameter the original index is in
   the declaration. Each transport retains the element type and changes
   the next source index to its own destination. Compare exact ordered
   arithmetic trees without using a numeric reduction as evidence. *)
let rec direct_index = function
  | Form [Atom ("ref" | "nat_lit"); _] -> true
  | Form [Atom ("add" | "mul"); Atom "0"; a; b] -> direct_index a && direct_index b
  | Form [Atom "size"; Atom "0"; Form [Atom "ref"; _]] -> true
  | _ -> false
let transport_index context s j =
  (* Local binders are appended past the declaration context. Their
     types are checked by the native reader. Do not mistake such a
     slot for a parameter or an index of the sequence's own type. *)
  let declared slot =
    let n = nat slot in
    if not (Big_int_Z.lt_big_int n (Big_int_Z.big_int_of_int (Stdlib.List.length context))) then None
    else Some (Stdlib.List.nth context (Big_int_Z.int_of_big_int n)) in
  let rec natural = function
    | Form [Atom "ref"; slot] ->
        (match declared slot with
         | Some (Form [Atom "natural"; Atom "0"]) | None -> ()
         | Some _ -> raise Misaligned)
    | Form [Atom "nat_lit"; n] -> ignore (nat n)
    | Form [Atom "size"; Atom "0"; Form [Atom "ref"; slot]] ->
        (match declared slot with
         | Some (Form [Atom "seq"; Atom "0"; _])
         | Some (Form [Atom "sized"; Atom "0"; _; _]) | None -> ()
         | Some _ -> raise Misaligned)
    | Form [Atom ("add" | "mul"); Atom "0"; a; b] -> natural a; natural b
    | Form (Atom ("sub" | "int_lit" | "toInt" | "add" | "mul" | "ref" | "nat_lit") :: _) -> raise Misaligned
    | _ -> () in
  let length i =
    natural i; natural j;
    if direct_index i && direct_index j then Some i else None in
  match s with
  | Form [Atom "ref"; slot] ->
      (match declared slot with
       | None -> None
       | Some ty -> match ty with
        | Form [Atom "sized"; Atom "0"; _; i] -> length i
        | Form [Atom "seq"; Atom "0"; _] -> raise Misaligned
        | _ -> None)
  | Form [Atom "transport"; Atom "0"; _; i; _] -> length i
  | _ -> None
let guard_scope ?(context = []) formulas =
  let rec height = function
    | Form (Atom ("at" | "transport") :: xs) -> 1 + deepest xs
    | Form xs -> deepest xs
    | Atom _ -> 0
  and deepest xs = Stdlib.List.fold_left (fun n x -> Stdlib.max n (height x)) 0 xs in
  let ids = Stdlib.Hashtbl.create 8 in
  let condition ?(equality = false) s i =
    let key = read_operand s, read_operand i in
    let key = equality, key in
    match Stdlib.Hashtbl.find_opt ids key with
    | Some n -> n
    | None ->
        let n = Stdlib.Hashtbl.length ids in
        Stdlib.Hashtbl.add ids key n; n in
  let number n = Big_int_Z.big_int_of_int n in
  let project depth formula =
    let ready s i = height s < depth && height i < depth in
    let rec skeleton = function
      | Form [Atom ("imp" | "within"); Atom "0"; a; b] -> GImp (skeleton a, skeleton b)
      | Form [Atom "and"; Atom "0"; a; b] -> GAnd (skeleton a, skeleton b)
      | Form [Atom "or"; Atom "0"; a; b] -> GOr (skeleton a, skeleton b)
      | Form [Atom "choice"; Atom "0"; c; a; b] -> GChoice (skeleton c, skeleton a, skeleton b)
      | Form [Atom "top"; Atom "0"] -> GTop
      | Form [Atom "bottom"; Atom "0"] -> GBot
      | Form [Atom "eq"; Atom "0"; i; j] when direct_index i && direct_index j ->
          GCond (number (condition ~equality:true i j))
      | Form [Atom "lt"; Atom "0"; i; Form [Atom "size"; Atom "0"; s]] when ready s i ->
          GCond (number (condition s i))
      | Form [Atom "contains"; Atom "0"; s; i] when ready s i ->
          GCond (number (condition s i))
      | Form [Atom "at"; Atom "0"; s; i; Form [Atom "guard_witness"; w]] when ready s i ->
          GIff (GAtom (number 0, [((number (condition s i), nat w), number 0)]), scope [s; i])
      | Form [Atom "transport"; Atom "0"; s; j; Form [Atom "guard_witness"; w]] when ready s j ->
          (match transport_index context s j with
           | Some i ->
               let bound = number (condition ~equality:true i j) in
               GIff (GAtom (number 0, [((bound, nat w), number 0)]), scope [s; j])
           | None -> scope [s; j])
      | Form (Atom _ :: Atom _ :: children) -> scope children
      | Form _ | Atom _ -> GTop
    and scope = function
      | [] -> GTop
      | [x] -> skeleton x
      | x :: rest -> GIff (skeleton x, scope rest) in
    if not (gcheck (number 32) [] (skeleton formula)) then raise Misaligned in
  let check formula =
    if guarded formula then
      for depth = 1 to height formula do project depth formula done in
  Stdlib.List.iter check formulas

(* SCHEMA-029, SCHEMA-010. A direct structural Law over finite indices of
   natural bounds, whose premises equate indices or their values or apply a
   predicate, is decided again by the extracted index_check. *)
let index_bound = function
  | Form [Atom "fin"; Atom "0"; Form [Atom "ref"; b]] -> Some (nat b)
  | _ -> None
let index_entry = function
  | Form [Atom "fin"; Atom "0"; Form [Atom "ref"; b]] -> IndexOf (nat b)
  | Form (Atom "fn" :: Atom "0" :: signature) ->
      (match Stdlib.List.rev signature with
       | result :: (_ :: _ as args) ->
           let bounds = Stdlib.List.rev_map index_bound args in
           if Stdlib.List.mem None bounds then IndexOther
           else
             let bounds = Stdlib.List.filter_map (fun b -> b) bounds in
             if result = Form [Atom "prop"; Atom "0"] then IndexPredicate bounds else IndexFunction bounds
       | _ -> IndexOther)
  | _ -> IndexOther
let index_slot = function
  | Form [Atom "ref"; i] -> nat i
  | _ -> raise Nonlogical
let index_fact = function
  | Form [Atom "eq"; Atom "0"; Form [Atom "value"; Atom "0"; a]; Form [Atom "value"; Atom "0"; b]]
  | Form [Atom "eq"; Atom "0"; (Form [Atom "ref"; _] as a); (Form [Atom "ref"; _] as b)] ->
      IndexEq (index_slot a, index_slot b)
  | Form (Atom "call" :: p :: (_ :: _ as xs)) -> IndexHolds (nat p, Stdlib.List.map index_slot xs)
  | _ -> raise Nonlogical
let index_goal = function
  | Form [Atom "eq"; Atom "0"; Form [Atom "value"; Atom "0"; a]; Form [Atom "value"; Atom "0"; b]] ->
      GoalValues (index_slot a, index_slot b)
  | Form [Atom "eq"; Atom "0"; Form (Atom "call" :: f :: (_ :: _ as xs)); Form (Atom "call" :: g :: ys)]
    when f = g ->
      GoalCalls (nat f, Stdlib.List.map index_slot xs, Stdlib.List.map index_slot ys)
  | Form (Atom "call" :: p :: (_ :: _ as ys)) -> GoalHolds (nat p, Stdlib.List.map index_slot ys)
  | _ -> raise Nonlogical
let index_identification ctx given conclusion =
  try
    if Stdlib.List.length ctx > 64 || Stdlib.List.length given > 32 then raise Nonlogical;
    let entries = Stdlib.List.map index_entry ctx in
    let natural b =
      Big_int_Z.is_int_big_int b &&
      Stdlib.List.nth_opt ctx (Big_int_Z.int_of_big_int b) = Some (Form [Atom "natural"; Atom "0"]) in
    let bounds = Stdlib.List.filter_map index_bound ctx in
    if bounds = [] || not (Stdlib.List.for_all natural bounds) then raise Nonlogical;
    let hs = Stdlib.List.map (function
      | Form [Atom "named"; Atom "0"; p] -> index_fact p
      | h -> index_fact h) given in
    let g = index_goal conclusion in
    if not (Stdlib.List.for_all (index_fact_typed entries) hs && index_goal_typed entries g) then
      raise Nonlogical;
    if not (index_check entries hs g) then raise Misaligned
  with Nonlogical -> ()

(* SCHEMA-028, SCHEMA-031. The reflected equality may be inline or
   supplied by a definition. Check the latter in its own telescope
   before binding both actuals. Its function slot is distinct from
   every proposition slot in the same telescope. *)
let listing_decision outer count definitions key premise =
  let signature t = Form [Atom "fn"; Atom "0"; t; t; Form [Atom "boolean"; Atom "0"]] in
  let reflection t fn start body =
    let ref_at i = Form [Atom "ref"; Atom (Stdlib.string_of_int i)] in
    let x = ref_at start and y = ref_at (start + 1) in
    let test = Form [Atom "holds"; Atom "0"; Form [Atom "call"; fn; x; y]] in
    let same = Form [Atom "eq"; Atom "0"; x; y] in
    let law = Form [Atom "iff"; Atom "0"; test; same] in
    if body <> Form [Atom "all"; Atom "0"; t; Form [Atom "all"; Atom "0"; t; law]]
    then raise Misaligned in
  let fn = match premise with
    | Form [Atom "all"; _; _; Form [Atom "all"; _; _;
            Form [_; _; Form [_; _; Form (Atom "call" :: fn :: _)]; _]]] ->
        reflection key fn count premise; fn
    | Form [Atom "use"; index; Form [Atom "ref"; sort]; Form [Atom "ref"; fn]] ->
        let formal = Form [Atom "rigid"; Atom "0"] in
        (match definitions with
         | [Form [Atom "definition"; Atom "0"; _;
                  Form [Atom "context"; Atom "0"; Form [Atom "sort"; level]; op];
                  Form [Atom "prop"; Atom "0"]; body]] ->
             if index <> Atom "0" || key <> Form [Atom "rigid"; sort] ||
                outer sort <> Form [Atom "sort"; level] || op <> signature formal
             then raise Misaligned;
             reflection formal (Atom "1") 2 body
         | [] -> raise Misaligned
         | _ -> raise Nonlogical);
        fn
    | _ -> raise Nonlogical in
  if outer fn <> signature key then raise Misaligned;
  LSlot (nat fn)

(* SCHEMA-014, CXXTYPE-015. Reconstruct the direct finite-domain rule
   independently of the producer. The extractor checks all occurrences
   of the three locals, including the read and its separate bound. *)
let finite_listing ctx given conclusion definitions goal =
  let number = Big_int_Z.big_int_of_int in
  let slots = number (Stdlib.List.length ctx) in
  let outer i =
    let k = nat i in
    if not (Big_int_Z.lt_big_int k slots) then raise Misaligned;
    Stdlib.List.nth ctx (Big_int_Z.int_of_big_int k) in
  (* These premises can all hold by assigning truth to every proposition.
     They cannot supply an equation of keys or rule out a collection. *)
  let strip = function Form [Atom "named"; Atom "0"; p] -> p | p -> p in
  let rec premise = function
    | Form [Atom "top"; Atom "0"] -> true
    | Form [Atom "ref"; i] ->
        if outer i = Form [Atom "prop"; Atom "0"] then true else raise Misaligned
    | Form [Atom ("and" | "or" | "imp" | "iff"); Atom "0"; a; b] -> premise a && premise b
    | _ -> false in
  let scalar = function
    | Form [Atom ("natural" | "integer" | "boolean"); Atom "0"] -> true
    | _ -> false in
  let domain = function
    | Form [Atom "rigid"; i] ->
        (match outer i with Form [Atom "sort"; _] -> true | _ -> false)
    | t -> scalar t in
  try match conclusion with
  | Form [Atom "some"; Atom "0"; Form [Atom "seq"; Atom "0"; element];
          Form [Atom "all"; Atom "0"; key;
            Form [Atom "imp"; Atom "0"; Form [Atom "contains"; Atom "0"; Form [Atom "ref"; subject]; member];
              Form [Atom "some"; Atom "0"; Form [Atom "natural"; Atom "0"];
                Form [Atom "and"; Atom "0"; Form [Atom "lt"; Atom "0"; bound; Form [Atom "size"; Atom "0"; size]];
                  Form [Atom "eq"; Atom "0"; a; b]]]]]] ->
      let aligned, hs = match outer subject, given with
        | Form [Atom "map"; Atom "0"; (Form [Atom "rigid"; _] as t); Form [Atom "natural"; Atom "0"]], hs ->
            (* Preserve each premise in place, including repeated slots.
               A single reflected equality is the only non-propositional
               shape this projection recognizes for a rigid map. *)
            let facts = Stdlib.List.map strip hs in
            let decisions = Stdlib.List.filter (fun h -> not (premise h)) facts in
            (match decisions with
             | [] -> raise Misaligned
             | [decision] ->
                 let proof = listing_decision outer (Stdlib.List.length ctx) definitions t decision in
                 let read h = if premise h then logical h else proof in
                 t = key, Stdlib.List.map read facts
             | _ -> raise Nonlogical)
        | subject, _ when Stdlib.List.for_all (fun h -> premise (strip h)) given ->
            let aligned = match subject with
              | Form [Atom "set"; Atom "0"; t] -> t = key
              | Form [Atom "map"; Atom "0"; t; v] -> t = key && scalar t && scalar v
              | _ -> false in
            aligned, Stdlib.List.map (fun h -> logical (strip h)) given
        | _ -> raise Nonlogical in
      let check sequence index result =
        if not (aligned && element = key && domain key) then raise Misaligned;
        if not (pure_check slots (pure_statement hs LTop) goal) ||
           not (listing_check slots (nat subject) (reference member)
                  (reference bound) (reference size) (reference sequence) (reference index) (reference result))
        then raise Misaligned in
      (match a, b with
       | Form [Atom "at"; Atom "0"; s; i; Form [Atom "guard_witness"; Atom "1"]], x
       | x, Form [Atom "at"; Atom "0"; s; i; Form [Atom "guard_witness"; Atom "1"]] ->
           check s i x
       | _ -> ())
  | _ -> ()
  with Nonlogical -> ()

(* SCHEMA-060, CXXTYPE-016. A direct structural Law that concludes the
   equality of two sequences from equations of sequences and sizes and from
   universal premises is decided again by the extracted sequence_check. A
   premise states equal reads below both sizes, each read with a guard as
   its witness that guard_scope compares with the bound, or as two branches
   whose first arm is the read. The reader uses a universal inside another
   one at an instance, and @N has one. A proposition supplied by the
   premises can discharge the guard of an equation. A premise outside
   this fragment, a size outside the simple terms or a binder
   with a domain of its own leaves the verdict to the reader. *)
let whole_sequence ctx given conclusion =
  let slots = Stdlib.List.length ctx in
  let number = Big_int_Z.big_int_of_int in
  let entry types i =
    if Big_int_Z.is_int_big_int i then Stdlib.List.nth_opt types (Big_int_Z.int_of_big_int i) else None in
  let binder = entry ctx in
  let sequence = function
    | Some (Form (Atom ("seq" | "sized") :: Atom "0" :: _) as t) -> t
    | _ -> raise Nonlogical in
  let opaque = function Form [Atom "rigid"; _] -> true | _ -> false in
  let rec element scope = function
    | Form [Atom "ref"; i] -> (match entry scope (nat i) with Some t -> opaque t | None -> false)
    | Form [Atom "at"; Atom "0"; Form [Atom "ref"; s]; _; _] ->
        (match binder (nat s) with
         | Some (Form (Atom ("seq" | "sized") :: Atom "0" :: t :: _)) -> opaque t
         | _ -> false)
    | Form [Atom ("branch" | "choice"); Atom "0"; _; x; _] -> element scope x
    | _ -> false in
  let rec inert scope = function
    | Form [Atom "top"; Atom "0"] -> true
    | Form [Atom "ref"; i] -> binder (nat i) = Some (Form [Atom "prop"; Atom "0"])
    | Form [Atom ("and" | "or"); Atom "0"; p; q] -> inert scope p && inert scope q
    | Form [Atom "imp"; Atom "0"; _; p] -> inert scope p
    | Form [Atom "all"; Atom "0"; t; p] -> inert (Stdlib.List.append scope [t]) p
    | Form [Atom ("eq" | "heq"); Atom "0"; x; y] -> element scope x && element scope y
    | _ -> false in
  let useless scope p = if inert scope p then [SequenceOther] else raise Nonlogical in
  try
    let a, b = match conclusion with
      | Form [Atom ("eq" | "heq"); Atom "0"; a; b] -> (reference a, reference b)
      | _ -> raise Nonlogical in
    let domain = sequence (binder a) in
    if slots > 64 || binder b <> Some domain then raise Nonlogical;
    let codes = Stdlib.Hashtbl.create 8 in
    let code t = match Stdlib.Hashtbl.find_opt codes t with
      | Some n -> n
      | None ->
          let n = number (slots + Stdlib.Hashtbl.length codes) in
          Stdlib.Hashtbl.add codes t n; n in
    let size s =
      let i = reference s in
      if sequence (binder i) = domain then i else code (Form [Atom "size"; Atom "0"; s]) in
    let natural = function
      | Form [Atom "size"; Atom "0"; s] -> size s
      | Form [Atom "nat_lit"; _] as t -> code t
      | t when binder (reference t) = Some (Form [Atom "natural"; Atom "0"]) -> code t
      | _ -> raise Nonlogical in
    let index scope = Form [Atom "ref"; Atom (Stdlib.string_of_int (Stdlib.List.length scope - 1))] in
    let bound i s p = p = Form [Atom "lt"; Atom "0"; i; Form [Atom "size"; Atom "0"; s]] in
    let compared s = match s with Form [Atom "ref"; i] -> binder (nat i) = Some domain | _ -> false in
    let arm at = function
      | Form [Atom "branch"; Atom "0"; p; Form [Atom "at"; Atom "0"; s; i; Form [Atom "case_witness"; Atom "0"]]; _]
      | Form [Atom "choice"; Atom "0"; p; Form [Atom "at"; Atom "0"; s; i; Form [Atom "guard_witness"; _]]; _]
        when compared s && i = at && bound i s p -> Some (reference s)
      | _ -> None in
    (* Both compared and natural resolve slots in ctx, never in the
       extended scope. Thus the equation is unchanged at index zero.
       An equation involving a bound natural stays with the native reader. *)
    let equation scope = function
      | Form [Atom ("eq" | "heq"); Atom "0"; s; t] when compared s && compared t ->
          [SequenceSame (reference s, reference t)]
      | Form [Atom "eq"; Atom "0"; x; y] as p when not (inert scope p) -> [SequenceSizes (natural x, natural y)]
      | p -> useless scope p in
    let rec points scope = function
      | Form [Atom "and"; Atom "0"; p; q] -> Stdlib.List.append (points scope p) (points scope q)
      | Form [Atom "all"; Atom "0"; t; body] ->
          let found = points (Stdlib.List.append scope [t]) body in
          if t = Form [Atom "natural"; Atom "0"] || Stdlib.List.for_all (fun f -> f = SequenceOther) found
          then found else raise Nonlogical
      | Form [Atom "imp"; Atom "0"; Form [Atom "and"; Atom "0"; p; q];
              Form [Atom ("eq" | "heq"); Atom "0"; Form [Atom "at"; Atom "0"; s; i; Form [Atom "guard_witness"; _]];
                    Form [Atom "at"; Atom "0"; t; j; Form [Atom "guard_witness"; _]]]]
        when compared s && compared t && i = index scope && j = i &&
             ((bound i s p && bound i t q) || (bound i t p && bound i s q)) ->
          [SequenceBelow (reference s, reference t)]
      | Form [Atom ("eq" | "heq"); Atom "0"; x; y] as p ->
          (match arm (index scope) x, arm (index scope) y with
           | Some s, Some t -> [SequenceTotal (s, t)]
           | _ -> equation scope p)
      | p -> useless scope p in
    (* Project conjunctions and apply implications whose guards have
       already been supplied. At most slots new propositions can appear,
       including through a chain written in reverse order. A cycle with
       no initial fact supplies nothing. *)
    let proposition = function
      | Form [Atom "ref"; i] -> binder (nat i) = Some (Form [Atom "prop"; Atom "0"])
      | _ -> false in
    let known = Stdlib.Hashtbl.create 8 in
    let rec supplied = function
      | Form [Atom "top"; Atom "0"] -> true
      | Form [Atom "and"; Atom "0"; p; q] -> supplied p && supplied q
      | p -> Stdlib.Hashtbl.mem known p in
    let rec introduce = function
      | Form [Atom "named"; Atom "0"; p] -> introduce p
      | Form [Atom "and"; Atom "0"; p; q] -> introduce p; introduce q
      | Form [Atom "imp"; Atom "0"; p; q] when supplied p -> introduce q
      | p when proposition p -> Stdlib.Hashtbl.replace known p ()
      | _ -> () in
    let rec saturate () =
      let n = Stdlib.Hashtbl.length known in
      Stdlib.List.iter introduce given;
      if Stdlib.Hashtbl.length known > n then saturate () in
    saturate ();
    (* Outside positive proposition rules and sequence equations, there
       may be other ways to obtain a guard. Leave those to the reader. *)
    let rec positive = function
      | Form [Atom "named"; Atom "0"; p] -> positive p
      | Form [Atom "and"; Atom "0"; p; q] -> positive p && positive q
      | Form [Atom "imp"; Atom "0"; p; q] -> proposition p && positive q
      | Form [Atom ("eq" | "heq"); Atom "0"; s; t] -> compared s && compared t
      | Form [Atom "top"; Atom "0"] -> true
      | p -> proposition p in
    let complete = Stdlib.List.for_all positive given in
    let rec facts = function
      | Form [Atom "named"; Atom "0"; p] -> facts p
      | Form [Atom "and"; Atom "0"; p; q] -> Stdlib.List.append (facts p) (facts q)
      | Form [Atom "imp"; Atom "0"; p; q] when supplied p -> facts q
      | Form [Atom "imp"; Atom "0"; _; _] when complete -> [SequenceOther]
      | Form (Atom "all" :: _) as p -> points ctx p
      | p -> equation ctx p in
    let lengths = Stdlib.List.concat (Stdlib.List.mapi (fun i t -> match t with
      | Form [Atom "sized"; Atom "0"; _; n] ->
          let s = Form [Atom "ref"; Atom (Stdlib.string_of_int i)] in
          [SequenceSizes (size s, match n with Form [Atom "size"; Atom "0"; _] -> natural n | _ -> code n)]
      | Form (Atom ("fin" | "subtype" | "sigma") :: _) -> raise Nonlogical
      | _ -> []) ctx) in
    let hs = Stdlib.List.append lengths (Stdlib.List.concat_map facts given) in
    if Stdlib.List.length hs > 128 then raise Nonlogical;
    let zero = code (Form [Atom "nat_lit"; Atom "0"]) in
    if not (sequence_empty (number slots) hs a b zero) then
      if not (sequence_check (number slots) hs a b) then raise Misaligned
  with Nonlogical -> ()

(* CXXTYPE-016, SCHEMA-060. Both sets and map domains require mutual
   inclusion at the quantified key. Only maps also require equal reads. *)
let whole_domains ctx given conclusion =
  let number = Big_int_Z.big_int_of_int in
  (* References are absolute slots. Each premise quantifies its key at
     its own context length. A later introduction can reuse that slot,
     but cannot supply a collection to the earlier premise. *)
  let rec introduce scope hs = function
    | Form [Atom "all"; Atom "0"; t; p] -> introduce (Stdlib.List.append scope [t]) hs p
    | Form [Atom "imp"; Atom "0"; h; p] -> introduce scope ((scope, h) :: hs) p
    | p -> scope, hs, p in
  let entry ctx i =
    if not (Big_int_Z.lt_big_int i (number (Stdlib.List.length ctx))) then raise Misaligned;
    Stdlib.List.nth ctx (Big_int_Z.int_of_big_int i) in
  let domains = Stdlib.ref [] and reads = Stdlib.ref [] in
  let inspect carrier key values (scope, h) =
    let bound = Form [Atom "ref"; Atom (Stdlib.string_of_int (Stdlib.List.length scope))] in
    let entry = entry scope in
    let table term =
      let i = reference term in
      if entry i <> carrier then raise Misaligned;
      i in
    let membership = function
      | Form [Atom "contains"; Atom "0"; t; k] ->
          let i = reference t in
          if k = bound && entry i = carrier then Some i else None
      | _ -> raise Nonlogical in
    let read = function
      | Form [Atom "at"; Atom "0"; t; k; Form [Atom "guard_witness"; _]] ->
          if k <> bound then raise Misaligned;
          table t
      | Form (Atom "at" :: _) -> raise Misaligned
      | _ -> raise Nonlogical in
    (* TypedLawReplay.collection_map only uses a total expression at
       present keys. The false arm need not be shared by the maps. *)
    let total = function
      | Form [Atom "branch"; Atom "0"; guard;
              Form [Atom "at"; Atom "0"; t; k; Form [Atom "case_witness"; Atom "0"]]; _]
      | Form [Atom "choice"; Atom "0"; guard;
              Form [Atom "at"; Atom "0"; t; k; Form [Atom "guard_witness"; _]]; _] ->
          let i = table t in
          if k <> bound || membership guard <> Some i then raise Misaligned;
          i
      | Form [Atom "branch"; Atom "0"; _;
              Form [Atom "at"; Atom "0"; _; _; Form [Atom "case_witness"; _]]; _] -> raise Misaligned
      | _ -> raise Nonlogical in
    let rec point = function
      | Form [Atom "and"; Atom "0"; l; r] -> point l; point r
      | Form [Atom ("eq" | "heq"); Atom "0"; x; y] when values ->
          reads := (total x, total y) :: !reads
      | Form [Atom "imp"; Atom "0"; Form [Atom "and"; Atom "0"; l; r];
              Form [Atom ("eq" | "heq"); Atom "0"; x; y]] when values ->
          let u, v = read x, read y in
          let i, j = membership l, membership r in
          if not ((i = Some u && j = Some v) || (i = Some v && j = Some u)) then raise Misaligned;
          reads := (u, v) :: !reads
      | Form [Atom ("iff" | "imp" as op); Atom "0"; l; r] ->
          (match membership l, membership r with
           | Some i, Some j ->
               domains := (i, j) :: !domains;
               if op = "iff" then domains := (j, i) :: !domains
           | _ -> ())
      | Form [Atom "top"; Atom "0"] -> ()
      | _ -> raise Nonlogical in
    let rec facts = function
      | Form [Atom "named"; Atom "0"; h] -> facts h
      | Form [Atom "and"; Atom "0"; l; r] -> facts l; facts r
      | Form [Atom "all"; Atom "0"; k; p] when k = key -> point p
      | Form [Atom "top"; Atom "0"] -> ()
      | Form [Atom "use"; _; Form [Atom "ref"; sort]; Form [Atom "ref"; fn]]
        when values && key = Form [Atom "rigid"; sort] &&
             entry (nat fn) = Form [Atom "fn"; Atom "0"; key; key; Form [Atom "boolean"; Atom "0"]] -> ()
      | _ -> raise Nonlogical in
    facts h in
  try
    let initial = Stdlib.List.map (fun h -> ctx, h) given in
    let scope, hs, goal = introduce ctx initial conclusion in
    let a, b = match goal with
      | Form [Atom "eq"; Atom "0"; x; y] when x <> y -> reference x, reference y
      | _ -> raise Nonlogical in
    let carrier, key, values = match entry scope a with
      | Form [Atom "set"; Atom "0"; k] as t -> t, k, false
      | Form [Atom "map"; Atom "0"; k; _] as t -> t, k, true
      | _ -> raise Nonlogical in
    if entry scope b <> carrier then raise Misaligned;
    Stdlib.List.iter (inspect carrier key values) hs;
    let count = Stdlib.List.length scope in
    if values then begin
      if not (map_check (number count) !domains !reads a b) then raise Misaligned
    end else if not (set_check (number count) !domains a b) then raise Misaligned
  with Nonlogical -> ()

let schema_source raw =
  let prefix = "schema1 " in
  if not (Stdlib.String.starts_with ~prefix raw) then bad ();
  let start = Stdlib.String.length prefix in
  parse ~schema:true 33 (Stdlib.String.sub raw start (Stdlib.String.length raw - start))
let statement raw =
  match schema_source raw with
  | Form [Atom "law"; Atom ("0" | "1"); Form (Atom "context" :: Atom "0" :: ctx);
          Form (Atom "given" :: Atom "0" :: given); conclusion; _] -> Some (ctx, given, conclusion)
  | _ -> None

(* SCHEMA-089, SCHEMA-091. The terminal edges `induction` and `instance`
   and the steps before them are decided again by the extracted
   terminal_check. An operation, a relation and a constructor are read by
   their operands, closed or not: a premise at a literal states the written
   instance. Any other subtree without slots is one constant, equal subtrees
   having equal codes. A node the reader expands, such as a collection term
   (RFC 0068), resolves or reads through a witness, and a binder type that
   mentions a slot, leave the verdict to the reader alone. *)
let terminal_edge = function
  | Form (Atom ("induction" | "instance") :: _) -> true
  | Form (Atom "cut" :: Atom "0" :: Form (Atom ("induction" | "instance") :: _) :: _) -> true
  | _ -> false
let rec slotted = function
  | Form (Atom ("ref" | "call" | "member" | "invoke" | "reapply" | "result_call") :: _) -> true
  | Form xs -> Stdlib.List.exists slotted xs
  | Atom _ -> false
(* The three collection terms, which the reader computes with their
   observations (COLLTERM-004 to COLLTERM-012). *)
let collection_terms = ["sequence_of"; "set_of"; "map_of"]
let rec expanded = function
  | Form (Atom ("use" | "match" | "choice" | "branch" | "quotient_eq" | "witness" | "guard_witness" |
                "case_witness" | "at" | "transport" | "holds" | "lambda" | "pair" | "fiber") :: _) -> true
  | Form (Atom tag :: _) when Stdlib.List.mem tag collection_terms -> true
  | Form xs -> Stdlib.List.exists expanded xs
  | Atom _ -> false
let terminal earlier ctx premises conclusion edge goal =
  try
    if Stdlib.List.exists expanded (edge :: conclusion :: Stdlib.List.append ctx premises) then raise Nonlogical;
    if goal <> PImp (PFalse, PFalse) then raise Misaligned;
    let width = Stdlib.List.length ctx in
    let outer = Big_int_Z.big_int_of_int width in
    let codes = Stdlib.Hashtbl.create 64 in
    let intern w =
      match Stdlib.Hashtbl.find_opt codes w with
      | Some n -> n
      | None ->
          let n = Big_int_Z.big_int_of_int (Stdlib.Hashtbl.length codes) in
          Stdlib.Hashtbl.add codes w n; n in
    let head tag s kids = Form [Atom "#op"; Atom tag; s; Atom (Stdlib.string_of_int (Stdlib.List.length kids))] in
    let below = function
      | Atom _ as s -> Big_int_Z.lt_big_int (nat s) outer
      | Form _ -> false in
    let operations = ["add"; "sub"; "mul"; "toInt"; "size"; "value"; "fst"; "snd"; "natSub"; "natDiv";
                      "natMod"; "truncDiv"; "truncMod"; "euclidDiv"; "euclidMod"] in
    let rec term w =
      match w with
      | Form [Atom "ref"; i] -> SVar (nat i)
      | Form [Atom "ctor"; s; t; x] when not (slotted t) -> SOp (intern (Form [Atom "#ctor"; s; t]), [term x])
      | Form (Atom "call" :: s :: kids) when below s ->
          SOp (intern (head "call" s kids), Stdlib.List.map term kids)
      | Form (Atom tag :: s :: kids) when Stdlib.List.mem tag operations ->
          SOp (intern (head tag s kids), Stdlib.List.map term kids)
      | _ when not (slotted w) -> SOp (intern (Form [Atom "#leaf"; w]), [])
      | _ -> raise Nonlogical in
    let typed t = intern (Form [Atom "#type"; t]) in
    let rec form w =
      match w with
      | Form [Atom "top"; Atom "0"] -> STop
      | Form [Atom "bottom"; Atom "0"] -> SBot
      | Form [Atom "and"; Atom "0"; a; b] -> SAnd (form a, form b)
      | Form [Atom "or"; Atom "0"; a; b] -> SOr (form a, form b)
      | Form [Atom "imp"; Atom "0"; a; b] -> SImp (form a, form b)
      | Form [Atom "iff"; Atom "0"; a; b] -> SIff (form a, form b)
      | Form [Atom "all"; Atom "0"; t; b] when not (slotted t) -> SAll (typed t, form b)
      | Form [Atom "some"; Atom "0"; t; b] when not (slotted t) -> SSome (typed t, form b)
      | Form (Atom ("all" | "some") :: _) -> raise Nonlogical
      | Form (Atom ("eq" | "heq" | "lt" | "le" | "contains" as tag) :: s :: kids) ->
          SAtom (intern (head tag s kids), Stdlib.List.map term kids)
      | _ when not (slotted w) -> SAtom (intern (Form [Atom "#leaf"; w]), [])
      | Form (Atom "call" :: s :: kids) when below s -> SAtom (intern (head "call" s kids), Stdlib.List.map term kids)
      | _ -> raise Nonlogical in
    let premise = function
      | Form [Atom "named"; Atom "0"; p] -> form p
      | h -> form h in
    let scope = Stdlib.List.map (fun t -> Some (typed t)) in
    let inner, written = match edge with
      | Form (Atom "cut" :: Atom "0" :: inner :: (_ :: _ as written)) -> (inner, written)
      | Form (Atom "cut" :: _) -> raise Misaligned
      | inner -> (inner, []) in
    let step = function
      | Form [Atom "intro"; Atom "0"] -> StepIntro
      | Form [Atom "lemma"; Atom index; Form [Atom digest; Atom "0"]] ->
          let (lctx, lgiven, lconclusion) = stated earlier index digest in
          if Stdlib.List.exists expanded (lconclusion :: Stdlib.List.append lctx lgiven) then raise Nonlogical;
          StepLemma (scope lctx, Stdlib.List.map premise lgiven, form lconclusion)
      | _ -> raise Misaligned in
    let steps = Stdlib.List.map step written in
    (* The context and the goal that the steps leave, as the reader moves them. *)
    let rec walk opened g = function
      | [] -> (opened, g)
      | Form [Atom "intro"; Atom "0"] :: rest ->
          (match g with
           | Form [Atom "all"; Atom "0"; t; b] -> walk (Stdlib.List.append opened [t]) b rest
           | Form [Atom "imp"; Atom "0"; _; b] -> walk opened b rest
           | _ -> raise Misaligned)
      | _ :: rest -> walk opened g rest in
    let (opened, last) = walk ctx conclusion written in
    let sedge = match inner with
      | Form [Atom "induction"; Atom "0"] ->
          (match last with
           | Form [Atom "all"; Atom "0"; (Form [Atom "natural"; Atom "0"] as t); _] ->
               EdgeInduction (typed t, term (Form [Atom "nat_lit"; Atom "0"]),
                 term (Form [Atom "add"; Atom "0"; Form [Atom "ref"; Atom "0"]; Form [Atom "nat_lit"; Atom "1"]]))
           | Form [Atom "all"; Atom "0";
                   (Form [Atom "data"; Atom "0"; _; Form [Atom "variant"; Atom "0"; _];
                          Form [Atom "variant"; Atom "1"; _]] as t); _] ->
               EdgeInduction (typed t, term (Form [Atom "ctor"; Atom "0"; t]),
                 term (Form [Atom "ctor"; Atom "1"; t; Form [Atom "ref"; Atom "0"]]))
           | _ -> raise Misaligned)
      | Form (Atom "instance" :: Atom i :: (_ :: _ as ts)) -> EdgeInstance ([], nat (Atom i), Stdlib.List.map term ts)
      | _ -> raise Misaligned in
    let hs = Stdlib.List.map premise premises and g = form conclusion in
    (* The signature of the codes in use: calls of the function parameters,
       successors of chain types and the literals. *)
    let keys = Stdlib.Hashtbl.fold (fun w n acc -> (w, n) :: acc) codes [] in
    let natural = Form [Atom "natural"; Atom "0"] in
    let signature = Stdlib.List.filter_map (fun (w, n) ->
      match w with
      | Form [Atom "#op"; Atom "call"; s; _] ->
          (match Stdlib.List.nth_opt opened (Big_int_Z.int_of_big_int (nat s)) with
           | Some (Form (Atom "fn" :: Atom "0" :: (_ :: _ as signature))) when not (slotted (Form signature)) ->
               (match Stdlib.List.rev signature with
                | result :: args -> Some (n, (Stdlib.List.rev_map typed args, typed result))
                | [] -> None)
           | _ -> None)
      | Form [Atom "#ctor"; Atom "1"; t] -> Some (n, ([typed t], typed t))
      | Form [Atom "#leaf"; Form [Atom "nat_lit"; _]] -> Some (n, ([], typed natural))
      | Form [Atom "#leaf"; Form [Atom "int_lit"; _]] -> Some (n, ([], typed (Form [Atom "integer"; Atom "0"])))
      | Form [Atom "#leaf"; Form [Atom "ctor"; Atom "0"; t]] -> Some (n, ([], typed t))
      | _ -> None) keys in
    let sedge = match sedge with
      | EdgeInstance (_, i, ts) ->
          let final = scope opened in
          if Stdlib.List.exists (fun t -> ttype final signature t = None) ts then raise Nonlogical;
          EdgeInstance (signature, i, ts)
      | e -> e in
    if not (terminal_check (scope ctx) hs g steps sedge) then raise Misaligned
  with Nonlogical -> ()

(* SCHEMA-086 to SCHEMA-088 (RFC 0064). A Law over the quotients of its
   definitions block is decided again by the extracted quotient_check. A
   quotient, a lift and the relation of a quotient have the code of their
   declaration with every index of the block resolved, so the codes of a
   claim and of the Law agree whatever the order of their blocks. Equality
   at a quotient is the code of its relation; the earlier typed Laws are the
   claims a Law may cite, whichever reading proved them. A quotient anywhere
   but as the type of a parameter or of a bound variable, an equality that is not
   between two values of one quotient and a written `quotient_eq` refuse
   the Law; a node over a slot that the reader expands or resolves, such as
   a collection term, a dependent type and a lift argument that is not a
   parameter of its exact type leave the verdict to the reader alone. A
   node that names no slot and no definition is one constant. *)
let rec mentions tag = function
  | Form (Atom t :: _) when t = tag -> true
  | Form xs -> Stdlib.List.exists (mentions tag) xs
  | Atom _ -> false
let rec opened = function
  | Form (Atom ("ref" | "call" | "use") :: _) -> true
  | Form xs -> Stdlib.List.exists opened xs
  | Atom _ -> false
let quotient_type = function Form [Atom "quot"; _] -> true | _ -> false
let rec admitted = function
  | Form [Atom "quot"; _] -> false
  | Form [Atom ("all" | "some"); Atom "0"; Form [Atom "quot"; _]; b] -> admitted b
  | Form xs -> Stdlib.List.for_all admitted xs
  | Atom _ -> true
let quotient_operations = ["add"; "sub"; "mul"; "toInt"; "size"; "value"; "fst"; "snd"; "pair"; "natSub";
                           "natDiv"; "natMod"; "truncDiv"; "truncMod"; "euclidDiv"; "euclidMod"]
let quotient_law earlier ctx given conclusion entries =
  let codes = Stdlib.Hashtbl.create 64 in
  let intern w =
    match Stdlib.Hashtbl.find_opt codes w with
    | Some n -> n
    | None ->
        let n = Big_int_Z.big_int_of_int (Stdlib.Hashtbl.length codes) in
        Stdlib.Hashtbl.add codes w n; n in
  let head tag s n = Form [Atom "#op"; Atom tag; s; Atom (Stdlib.string_of_int n)] in
  let equality = intern (head "eq" (Atom "0") 2) in
  (* The statement reader of one definitions block, its quotients and the
     lifts a statement uses. *)
  let reading entries =
    let table = Stdlib.Array.of_list entries in
    let count = Stdlib.Array.length table in
    let canonical = Stdlib.Array.make count (Atom "0") in
    let position limit k =
      let n = nat k in
      if not (Big_int_Z.lt_big_int n (Big_int_Z.big_int_of_int limit)) then raise Nonlogical;
      Big_int_Z.int_of_big_int n in
    let rec resolve limit = function
      | Form [Atom "quot"; k] ->
          let j = position limit k in
          (match table.(j) with Form (Atom "quotient" :: _) -> Form [Atom "#quot"; canonical.(j)] | _ -> raise Misaligned)
      | Form (Atom "use" :: k :: args) ->
          let j = position limit k in
          Form (Atom "#use" :: canonical.(j) :: Stdlib.List.map (resolve limit) args)
      | Form xs -> Form (Stdlib.List.map (resolve limit) xs)
      | atom -> atom in
    Stdlib.Array.iteri (fun i d -> canonical.(i) <- resolve i d) table;
    let typ t =
      if slotted t then raise Nonlogical;
      match resolve count t with
      | Form [Atom "#quot"; _] as q -> intern q
      | r when mentions "#quot" r -> raise Misaligned
      | r -> intern (Form [Atom "#type"; r]) in
    let relation q = intern (Form [Atom "#relation"; q]) in
    let code j = intern (Form [Atom "#def"; canonical.(j)]) in
    let result j = match table.(j) with
      | Form [Atom "definition"; _; _; Form (Atom "context" :: Atom "0" :: params); r; _] -> Some (params, r)
      | _ -> None in
    let lift j = match result j with
      | Some (params, r) -> Stdlib.List.exists quotient_type (r :: params)
      | None -> false in
    let valued env = function
      | Form [Atom "ref"; i] ->
          (match Stdlib.List.nth_opt env (position (Stdlib.List.length env) i) with
           | Some (Form [Atom "quot"; _] as t) -> Some (resolve count t)
           | _ -> None)
      | Form (Atom "use" :: k :: _) ->
          (match result (position count k) with
           | Some (_, (Form [Atom "quot"; _] as r)) -> Some (resolve count r)
           | _ -> None)
      | Form (Atom "choice" :: _) -> raise Nonlogical
      | _ -> None in
    let arguments env j kids =
      match result j with
      | Some (params, _) when lift j ->
          if Stdlib.List.length params <> Stdlib.List.length kids then raise Misaligned;
          Stdlib.List.iter2 (fun p x ->
            match x with
            | _ when quotient_type p || valued env x <> None -> ()
            | Form [Atom "ref"; i] when Stdlib.List.nth_opt env (position (Stdlib.List.length env) i) = Some p -> ()
            | _ -> raise Nonlogical) params kids
      | _ -> () in
    let called j = match table.(j) with
      | Form (Atom "quotient" :: _) -> raise Misaligned
      | _ -> raise Nonlogical in
    let rec term env w =
      match w with
      | Form [Atom "ref"; i] -> SVar (nat i)
      | Form (Atom "call" :: s :: kids) ->
          SOp (intern (head "#apply" (Atom "0") (Stdlib.List.length kids)), SVar (nat s) :: Stdlib.List.map (term env) kids)
      | Form (Atom "use" :: k :: kids) ->
          let j = position count k in
          (match result j with
           | Some (_, Form [Atom "prop"; _]) -> raise Nonlogical
           | None -> called j
           | Some _ -> arguments env j kids; SOp (code j, Stdlib.List.map (term env) kids))
      | _ when not (opened w) -> SOp (intern (Form [Atom "#leaf"; w]), [])
      | Form (Atom tag :: s :: kids) when Stdlib.List.mem tag quotient_operations ->
          SOp (intern (head tag s (Stdlib.List.length kids)), Stdlib.List.map (term env) kids)
      | _ -> raise Nonlogical in
    let rec form env w =
      match w with
      | Form [Atom "top"; Atom "0"] -> STop
      | Form [Atom "bottom"; Atom "0"] -> SBot
      | Form [Atom "and"; Atom "0"; a; b] -> SAnd (form env a, form env b)
      | Form [Atom "or"; Atom "0"; a; b] -> SOr (form env a, form env b)
      | Form [Atom "imp"; Atom "0"; a; b] -> SImp (form env a, form env b)
      | Form [Atom "iff"; Atom "0"; a; b] -> SIff (form env a, form env b)
      | Form [Atom ("all" | "some" as q); Atom "0"; t; b] ->
          let body = form (Stdlib.List.append env [t]) b in
          if q = "all" then SAll (typ t, body) else SSome (typ t, body)
      | Form [Atom ("eq" | "heq" as tag); Atom "0"; a; b] ->
          let operands = [term env a; term env b] in
          (match valued env a, valued env b with
           | None, None -> SAtom (intern (head tag (Atom "0") 2), operands)
           | Some x, Some y when tag = "eq" && x = y -> SAtom (relation x, operands)
           | _ -> raise Misaligned)
      | Form (Atom ("lt" | "le" | "contains" as tag) :: s :: kids) ->
          SAtom (intern (head tag s (Stdlib.List.length kids)), Stdlib.List.map (term env) kids)
      | Form (Atom "call" :: s :: kids) ->
          SAtom (intern (head "#holds" (Atom "0") (Stdlib.List.length kids)), SVar (nat s) :: Stdlib.List.map (term env) kids)
      | Form (Atom "use" :: k :: kids) ->
          let j = position count k in
          (match result j with
           | Some (_, Form [Atom "prop"; _]) -> arguments env j kids; SAtom (code j, Stdlib.List.map (term env) kids)
           | None -> called j
           | _ -> raise Nonlogical)
      | _ when not (opened w) -> SAtom (intern (Form [Atom "#leaf"; w]), [])
      | _ -> raise Nonlogical in
    let fact env = function
      | Form [Atom "named"; Atom "0"; p] -> form env p
      | h -> form env h in
    let statement c g q = ((Stdlib.List.map typ c, Stdlib.List.map (fact c) g), form c q) in
    let quotients = Stdlib.List.filter_map (fun j ->
      match table.(j) with
      | Form [Atom "quotient"; Atom "0"; _; Form (Atom "context" :: Atom "0" :: binders); c; r] ->
          if binders <> [] || Stdlib.List.exists (fun t -> mentions t c || mentions t r) ["quot"; "quotient_eq"]
          then raise Misaligned;
          let q = Form [Atom "#quot"; canonical.(j)] in
          Some (QuotientDecl (intern q, typ c, relation q, form [c; c] r))
      | Form (Atom "quotient" :: _) -> raise Nonlogical
      | _ -> None) (Stdlib.List.init count (fun j -> j)) in
    let rec used found = function
      | Form (Atom "use" :: k :: kids) ->
          let j = position count k in
          Stdlib.List.fold_left used (if lift j && not (Stdlib.List.mem j found) then j :: found else found) kids
      | Form xs -> Stdlib.List.fold_left used found xs
      | Atom _ -> found in
    let lifts parts = Stdlib.List.filter_map (fun j ->
      match result j with
      | Some (params, r) ->
          Some (LiftDecl (code j, Stdlib.List.map typ params,
                          (match r with Form [Atom "prop"; _] -> None | _ -> Some (typ r))))
      | None -> None) (Stdlib.List.fold_left used [] parts) in
    (statement, quotients, lifts) in
  (* The claims: the earlier typed Laws, each read by its own block. The
     structural and the numeric reading state one proposition; a scalar
     certificate is no typed Law. One that this reading cannot state is no
     claim. *)
  let claims = Stdlib.Hashtbl.fold (fun _ (_, _, _, source) found ->
    match source with
    | Form (Atom ("law" | "numeric") :: Atom _ :: Form (Atom "context" :: Atom "0" :: c) ::
            Form (Atom "given" :: Atom "0" :: g) :: q :: _ :: block) ->
        let declared = match block with [Form (Atom "definitions" :: Atom "0" :: es)] -> es | _ -> [] in
        (try let (statement, _, _) = reading declared in statement c g q :: found
         with Nonlogical | Misaligned -> found)
    | _ -> found) earlier [] in
  let (statement, quotients, lifts) = reading entries in
  let ((scope, facts), goal) = statement ctx given conclusion in
  let exemptable = not (Stdlib.List.exists (function Form (Atom "named" :: _) -> true | _ -> false) given) in
  if not (quotient_check quotients (lifts (conclusion :: given)) equality exemptable claims scope facts goal)
  then raise Misaligned
(* SCHEMA-086. The places of a value of a quotient are decided for the whole
   statement, also where a node that quotient_law does not read leaves the
   rest to the reader. The value stands beside another of its quotient in an
   equality, at a parameter of that quotient in the call of a lift, or as an
   arm of a choice that is itself such a value. The body of a lambda, the
   subject and an arm of a match, a called function and any other operand
   observe it, and the type of a binder names none. *)
let quotient_places entries ctx formulas =
  let item values i =
    let n = nat i in
    if Big_int_Z.lt_big_int n (Big_int_Z.big_int_of_int (Stdlib.List.length values))
    then Some (Stdlib.List.nth values (Big_int_Z.int_of_big_int n)) else None in
  let bound env i = match item env i with Some t when quotient_type t -> Some t | _ -> None in
  let signature k = match item entries k with
    | Some (Form [Atom "definition"; _; _; Form (Atom "context" :: Atom "0" :: params); r; _]) -> (params, r)
    | _ -> ([], Form []) in
  let rec value env = function
    | Form [Atom "ref"; i] -> bound env i
    | Form (Atom "use" :: k :: _) -> let r = Stdlib.snd (signature k) in if quotient_type r then Some r else None
    | Form [Atom "choice"; Atom "0"; _; a; b] ->
        let q = value env a in
        if value env b <> q then raise Misaligned;
        q
    | _ -> None in
  let rec named env = function
    | Form (Atom ("ref" | "call") :: i :: _) when bound env i <> None -> true
    | Form xs -> Stdlib.List.exists (named env) xs
    | Atom _ -> false in
  let bind env t =
    if named env t then raise Misaligned;
    Stdlib.List.append env [t] in
  let rec place env w =
    let observed env x =
      if value env x <> None then raise Misaligned;
      place env x in
    match w with
    | Form [Atom ("all" | "some"); Atom "0"; t; b] -> place (bind env t) b
    | Form [Atom "lambda"; Atom "0"; Form (Atom "params" :: Atom "0" :: ts); b] ->
        observed (Stdlib.List.fold_left bind env ts) b
    | Form [Atom "step"; _; _; b] -> observed (Stdlib.List.append env [Form [Atom "field"]]) b
    | Form [Atom "eq"; Atom "0"; a; b] ->
        if value env a <> value env b then raise Misaligned;
        place env a; place env b
    | Form [Atom "choice"; Atom "0"; c; a; b] -> observed env c; place env a; place env b
    | Form (Atom "use" :: k :: kids) ->
        let params = Stdlib.fst (signature k) in
        Stdlib.List.iteri (fun i x ->
          let q = value env x in
          if q <> None && Stdlib.List.nth_opt params i <> q then raise Misaligned;
          place env x) kids
    | Form (Atom "call" :: s :: _) when bound env s <> None -> raise Misaligned
    | Form (Atom _ :: Atom _ :: kids) -> Stdlib.List.iter (observed env) kids
    | Form _ | Atom _ -> () in
  Stdlib.List.iter (place (Stdlib.List.fold_left bind [] ctx)) formulas
let quotients earlier = function
  | Form (Atom _ :: Atom _ :: Form (Atom "context" :: Atom "0" :: ctx) :: Form (Atom "given" :: Atom "0" :: given) ::
          conclusion :: edge :: block) ->
      if Stdlib.List.exists (mentions "quotient_eq") (conclusion :: edge :: Stdlib.List.append ctx given) then
        raise Misaligned;
      (match block with
       | [Form (Atom "definitions" :: Atom "0" :: entries)]
         when Stdlib.List.exists (function Form (Atom "quotient" :: _) -> true | _ -> false) entries ->
           (* QR3. A quotient is the type of a parameter or of a bound variable. *)
           if not (Stdlib.List.for_all (fun t -> quotient_type t || admitted t) ctx &&
                   Stdlib.List.for_all admitted (conclusion :: given) && not (mentions "quot" edge))
           then raise Misaligned;
           quotient_places entries ctx (conclusion :: given);
           (try quotient_law earlier ctx given conclusion entries with Nonlogical -> ())
       | _ -> ())
  | _ -> ()

(* SCHEMA-009,026. Check the original premises, one selected universal
   instance and the body at an arbitrary rigid variable together. Intern
   atoms across the entire sequent. In particular a fixed argument cannot
   be renamed to the new variable independently in the selected premise.
   The fragment excludes terms needing congruence or extra domain facts. *)
let selected_variable ctx given conclusion plan definitions goal =
  let number = Big_int_Z.big_int_of_int in
  let slots = Stdlib.List.length ctx in
  let nth xs i =
    let k = nat i in
    if not (Big_int_Z.lt_big_int k (number (Stdlib.List.length xs))) then raise Misaligned;
    Stdlib.List.nth xs (Big_int_Z.int_of_big_int k) in
  let scalar = function
    | Form [Atom ("natural" | "integer" | "boolean"); Atom "0"] | Form [Atom "rigid"; _] -> true
    | _ -> false in
  let plain = function
    | Form [Atom "sort"; _] | Form (Atom "fn" :: _) -> true
    | Form [Atom "map"; Atom "0"; k; v] -> scalar k && scalar v
    | t -> scalar t in
  try
    if slots >= 64 || not (Stdlib.List.for_all plain ctx) then raise Nonlogical;
    let domain, body = match conclusion with
      | Form [Atom "all"; Atom "0"; (Form [Atom "rigid"; _] as t);
              (Form (Atom ("and" | "or" | "iff") :: _) as p)] -> t, p
      | _ -> raise Nonlogical in
    let ordinal, actual = match plan with
      | Form [Atom "instance"; i; (Form [Atom "ref"; _] as x)] -> i, x
      | _ -> raise Nonlogical in
    let scope = Stdlib.List.append ctx [domain] in
    let local = Form [Atom "ref"; Atom (Stdlib.string_of_int slots)] in
    let sort = function Form [Atom "ref"; i] -> nth scope i | _ -> raise Nonlogical in
    let ids = Stdlib.Hashtbl.create 16 in
    let atom p =
      match Stdlib.Hashtbl.find_opt ids p with
      | Some i -> LSlot i
      | None ->
          let i = number (Stdlib.Hashtbl.length ids) in
          Stdlib.Hashtbl.add ids p i; LSlot i in
    let value x = if x = local then actual else x in
    let term replace = function
      | Form [Atom "ref"; _] as x when scalar (sort x) -> replace x
      | Form [Atom "at"; Atom "0"; m; k; Form [Atom "guard_witness"; _]] ->
          (match sort m with
           | Form [Atom "map"; Atom "0"; t; _] when sort k = t ->
               Form [Atom "at"; m; replace k]
           | _ -> raise Nonlogical)
      | _ -> raise Nonlogical in
    let rec read replace = function
      | Form [Atom "eq"; Atom "0"; a; b] ->
          let x = term replace a and y = term replace b in
          if x = y then LTop else
          (match x, y with
           | Form (Atom "at" :: _), Form (Atom "at" :: _) -> raise Nonlogical
           | _ -> atom (Form [Atom "eq"; min x y; max x y]))
      | Form [Atom "contains"; Atom "0"; m; k] ->
          (match sort m with
           | Form [Atom "map"; Atom "0"; t; _] when sort k = t ->
               atom (Form [Atom "contains"; m; replace k])
           | _ -> raise Nonlogical)
      | Form [Atom "top"; Atom "0"] -> LTop
      | Form [Atom "bottom"; Atom "0"] -> LBottom
      | Form [Atom "and"; Atom "0"; p; q] -> LBoth (read replace p, read replace q)
      | Form [Atom "or"; Atom "0"; p; q] -> LEither (read replace p, read replace q)
      | Form [Atom "imp"; Atom "0"; p; q] -> LArrow (read replace p, read replace q)
      | Form [Atom "iff"; Atom "0"; p; q] -> LIff (read replace p, read replace q)
      | _ -> raise Nonlogical in
    let keep x = x in
    let strip = function Form [Atom "named"; Atom "0"; p] -> p | p -> p in
    let facts = Stdlib.List.map strip given in
    (* Each universal contributes one opaque premise and one ordinal.
       Allow a single unselected definition with two leading binders.
       Its expansion cannot coincide with the one-binder implication. *)
    let universal = function
      | Form [Atom "all"; Atom "0"; _; Form [Atom "imp"; Atom "0"; _; _]] -> true
      | Form (Atom "use" :: i :: _) ->
          (match nth definitions i with
           | Form [Atom "definition"; Atom "0"; _; _; _;
                   Form [Atom "all"; Atom "0"; _; Form [Atom "all"; Atom "0"; _; _]]] -> true
           | _ -> raise Nonlogical)
      | Form [Atom "imp"; Atom "0"; Form [Atom "eq"; Atom "0"; _; _]; Form [Atom "bottom"; Atom "0"]] -> false
      | _ -> raise Nonlogical in
    let universals = Stdlib.List.filter universal facts in
    let written = function Form (Atom "all" :: _) -> true | _ -> false in
    if Stdlib.List.length universals > 2 || Stdlib.List.length (Stdlib.List.filter written universals) <> 1
    then raise Nonlogical;
    let selected = match nth universals ordinal with
      | Form [Atom "all"; Atom "0"; t; p] when t = domain -> p
      | Form [Atom "all"; Atom "0"; _; _] -> raise Nonlogical
      | _ -> raise Misaligned in
    if sort actual <> domain then raise Misaligned;
    let hs = Stdlib.List.map (fun p -> if universal p then atom p else read keep p) facts in
    let statement = pure_statement hs (LArrow (read value selected, read keep body)) in
    if not (pure_check (number (Stdlib.Hashtbl.length ids)) statement goal) then raise Misaligned
  with Nonlogical -> ()

(* SCHEMA-018. Compare first-order helper bodies in the caller's
   coordinates. Substitute all value parameters simultaneously, including
   in calls to earlier helpers. There is no binder in this fragment.
   Never start interpreting an actual again as a formal of its callee.
   Leave reductions involving witnesses, dependent types or higher-order
   arguments to the native reader. *)
let collection_helper rest =
  let definitions = match rest with
    | [_; Form (Atom "definitions" :: Atom "0" :: defs)] -> Stdlib.Array.of_list defs
    | _ -> [||] in
  let scalar = function
    | Form [Atom ("natural" | "integer" | "boolean"); Atom "0"] -> true
    | _ -> false in
  let value = function
    | Form [Atom ("set" | "seq"); Atom "0"; t] -> scalar t
    | t -> scalar t in
  let slot limit i =
    let k = nat i in
    if not (Big_int_Z.lt_big_int k (Big_int_Z.big_int_of_int limit)) then raise Misaligned;
    Big_int_Z.int_of_big_int k in
  let normalize term =
    let fuel = ref 4096 in
    let rec visit depth limit actuals t =
      if depth > 32 || !fuel = 0 then raise Nonlogical;
      decr fuel;
      let child = visit (depth + 1) limit actuals in
      match t with
      | Form [Atom "ref"; i] ->
          (match actuals with
           | None -> t
           | Some args ->
               let arg = args.(slot (Stdlib.Array.length args) i) in
               visit depth limit None arg)
      | Form (Atom "use" :: i :: xs) ->
          let earlier = slot limit i in
          (match definitions.(earlier) with
           | Form [Atom "definition"; Atom "0"; _; Form (Atom "context" :: Atom "0" :: ts); ty; body]
             when Stdlib.List.for_all value ts && (value ty || ty = Form [Atom "prop"; Atom "0"]) ->
               if Stdlib.List.length ts <> Stdlib.List.length xs then raise Misaligned;
               let args = Stdlib.Array.of_list (Stdlib.List.map child xs) in
               visit (depth + 1) earlier (Some args) body
           | _ -> raise Nonlogical)
      | Form [Atom ("nat_lit" | "int_lit" | "top" | "bottom"); _] -> t
      | Form (Atom ("lt" | "le" | "eq" | "size" | "contains" | "and" | "or" | "add" | "mul" as tag)
              :: Atom "0" :: xs) ->
          Form (Atom tag :: Atom "0" :: Stdlib.List.map child xs)
      | _ -> raise Nonlogical in
    try visit 0 (Stdlib.Array.length definitions) None term with Nonlogical -> term in
  fun t -> if mentions "use" t then normalize t else t

(* SCHEMA-010, SCHEMA-076. A case or a named premise occupies exactly
   one position. Neither is flattened into conjuncts or put on the
   guard stack. Check operands in their original scopes before the
   enclosing read. A direct condition matching this read projects to
   GCond 0, every other known condition to GTop. *)
let scoped_reads expand context known formula =
  let zero = Big_int_Z.zero_big_int in
  let number = Big_int_Z.big_int_of_int in
  let check ?(equality = false) slots w s i =
    let position = nat w in
    if not (Big_int_Z.lt_big_int position (number (Stdlib.List.length slots))) then raise Misaligned;
    let selected = Big_int_Z.int_of_big_int position in
    let premise = match Stdlib.List.nth slots selected with
      | None -> raise Misaligned
      | Some p -> expand p in
    let s = expand s and i = expand i in
    let unresolved t = mentions "use" t || needs_witness t in
    if not (unresolved premise || unresolved s || unresolved i) then begin
      let same a b = read_operand a = read_operand b in
      let matches = match equality, premise with
        | true, Form [Atom "eq"; Atom "0"; a; b] -> same s a && same i b
        | false, Form [Atom "lt"; Atom "0"; k; Form [Atom "size"; Atom "0"; c]]
        | false, Form [Atom "contains"; Atom "0"; c; k] -> same s c && same i k
        | _ -> false in
      let project j _ = if j = selected && matches then GCond zero else GTop in
      let scope = Stdlib.List.mapi project slots in
      if not (gcheck (number 32) scope (GAtom (zero, [((zero, position), zero)]))) then raise Misaligned
    end in
  let rec walk path = function
    | Form [Atom "branch"; Atom "0"; p; a; b] ->
        if Stdlib.List.length path >= 32 then raise Misaligned;
        walk path p;
        walk (path @ [Some p]) a;
        (* The second case proves the implication to bottom. This
           cannot itself be a strict bound or a membership atom. *)
        walk (path @ [None]) b
    | Form [Atom "at"; Atom "0"; s; i; Form [Atom tag; w]] ->
        walk path s; walk path i;
        (match tag with
         | "case_witness" -> check path w s i
         | "witness" -> check known w s i
         | "guard_witness" -> ()
         | _ -> raise Misaligned)
    | Form [Atom "transport"; Atom "0"; s; j; Form [Atom tag; w]] ->
        walk path s; walk path j;
        (match transport_index context s j with
         | Some i ->
             (match tag with
              | "case_witness" -> check ~equality:true path w i j
              | "witness" -> check ~equality:true known w i j
              | "guard_witness" -> ()
              | _ -> raise Misaligned)
         | None -> ())
    | Form (Atom ("at" | "branch" | "transport") :: _) -> raise Misaligned
    | Form xs -> Stdlib.List.iter (walk path) xs
    | Atom _ -> () in
  walk [] formula

(* COLLTERM-001 to COLLTERM-003. Validate constructors before any
   observation reduces them, including inside another read function.
   The native reader expands definitions and replaces witness references
   before comparing terms. Only compare raw terms where neither operation
   can change equality or introduce a dependency on the binder. *)
let check_collections ctx given conclusion rest =
  let expand = collection_helper rest in
  let scoped = scoped_reads expand ctx in
  Stdlib.List.iter (scoped []) ctx;
  if Stdlib.List.length given > 32 then raise Misaligned;
  let known = Stdlib.List.fold_left (fun earlier p ->
    scoped earlier p;
    earlier @ [match p with Form [Atom "named"; Atom "0"; h] -> Some h | _ -> None])
    [] given in
  scoped known conclusion;
  let number = Big_int_Z.big_int_of_int in
  let index slot = Atom (Stdlib.string_of_int slot) in
  let unresolved t = needs_witness t || mentions "use" t in
  (* gcheck checks lexical guards on the original trees. Only the
     identity of the reads matters for the repeated bound or domain. *)
  let compare_guard expected actual =
    if expected <> actual && not (unresolved expected || unresolved actual) &&
       read_operand expected <> read_operand actual then raise Misaligned in
  let domain slot predicate =
    let key = Form [Atom "ref"; index slot] in
    let rec depends = function
      | Form (Atom ("ref" | "call" | "member" | "invoke" | "rigid" | "fiber" | "base") :: i :: _)
        when i = index slot -> true
      | Form xs -> Stdlib.List.exists depends xs
      | Atom _ -> false in
    let rec shape = function
      | Form [Atom "bottom"; Atom "0"] -> DomainEmpty
      | Form [Atom "contains"; Atom "0"; s; k] when k = key && not (depends s) -> DomainMember
      | Form [Atom "eq"; Atom "0"; a; b]
        when (a = key && not (depends b)) || (b = key && not (depends a)) -> DomainEqual
      | Form [Atom "and"; Atom "0"; a; b] -> DomainAnd (shape a, shape b)
      | Form [Atom "or"; Atom "0"; a; b] -> DomainOr (shape a, shape b)
      | _ -> DomainOther in
    if not (unresolved predicate || domain_check (shape predicate)) then raise Misaligned in
  let unary t = function
    | Form [Atom "lambda"; Atom "0"; Form [Atom "params"; Atom "0"; u]; b] when u = t -> b
    | _ -> raise Misaligned in
  let within = function
    | Form [Atom "within"; Atom "0"; guard; body] -> guard, body
    | _ -> raise Misaligned in
  (* Repeating a length under the new natural moves all of its own
     local value binders one slot, leaving each outer name fixed. *)
  let rec below slot = function
    | Form (Atom ("ref" | "call" | "member" | "invoke" as tag) :: i :: children)
      when not (Big_int_Z.lt_big_int (nat i) (number slot)) ->
        let moved = Atom (Big_int_Z.string_of_big_int (Big_int_Z.succ_big_int (nat i))) in
        Form (Atom tag :: moved :: Stdlib.List.map (below slot) children)
    | Form xs -> Form (Stdlib.List.map (below slot) xs)
    | Atom _ as atom -> atom in
  let rec walk slot = function
    | Form (Atom "sequence_of" :: Atom "0" :: t :: segments) ->
        if Stdlib.List.length segments > 64 then raise Misaligned;
        walk slot t;
        Stdlib.List.iter (function
          | Form [Atom "segment"; Atom "0"; length; fn] ->
              let guard, body = within (unary (Form [Atom "natural"; Atom "0"]) fn) in
              let length = expand length and guard = expand guard in
              let bound = Form [Atom "lt"; Atom "0"; Form [Atom "ref"; index slot]; below slot length] in
              compare_guard bound guard;
              walk slot length; walk (slot + 1) guard; walk (slot + 1) body
          | _ -> raise Misaligned) segments
    | Form [Atom "set_of"; Atom "0"; t; fn] ->
        let predicate = expand (unary t fn) in
        domain slot predicate; walk slot t; walk (slot + 1) predicate
    | Form [Atom "map_of"; Atom "0"; k; v; d; fn] ->
        let predicate = unary k d and guard, body = within (unary k fn) in
        let predicate = expand predicate and guard = expand guard in
        domain slot predicate;
        compare_guard predicate guard;
        walk slot k; walk slot v; walk (slot + 1) predicate;
        walk (slot + 1) guard; walk (slot + 1) body
    | Form (Atom tag :: _) when Stdlib.List.mem tag collection_terms -> raise Misaligned
    | Form [Atom ("all" | "some" | "step"); _; t; b] -> walk slot t; walk (slot + 1) b
    | Form [Atom "lambda"; _; Form (Atom "params" :: _ :: ts); b] ->
        Stdlib.List.iteri (fun i -> walk (slot + i)) ts;
        walk (slot + Stdlib.List.length ts) b
    | Form xs -> Stdlib.List.iter (walk slot) xs
    | Atom _ -> () in
  let statement ts xs =
    Stdlib.List.iteri walk ts;
    Stdlib.List.iter (walk (Stdlib.List.length ts)) xs in
  statement ctx (conclusion :: given);
  Stdlib.List.iter (function
    | Form (Atom "forall_elim" :: _ :: _ :: args) ->
        guard_scope ~context:ctx args;
        Stdlib.List.iter (scoped known) args;
        Stdlib.List.iter (walk (Stdlib.List.length ctx)) args
    | Form (Atom "definitions" :: Atom "0" :: defs) ->
        Stdlib.List.iter (function
          | Form [Atom "definition"; _; _; Form (Atom "context" :: _ :: ts); t; b] ->
              let guard_scope = guard_scope ~context:ts in
              guard_scope (t :: b :: ts);
              Stdlib.List.iter (scoped_reads expand ts []) (t :: b :: ts);
              statement ts [t; b]
          | _ -> ()) defs
    | _ -> ()) rest

let check_schema earlier id raw goal =
  let source = schema_source raw in
  (match source with
   | Form (Atom ("law" | "numeric" | "scalar") :: Atom _ :: Form (Atom "context" :: Atom "0" :: ctx) ::
           Form (Atom "given" :: Atom "0" :: given) :: conclusion :: rest) ->
       guard_scope ~context:ctx (Stdlib.List.concat [ctx; given; [conclusion]]);
       check_collections ctx given conclusion rest;
       quotients earlier source;
       (match source, rest with
        | Form (Atom "law" :: Atom "0" :: _),
          (Form [Atom "focus"; Atom "0"; Form [Atom "direct"; Atom "0"]; record] :: tail) ->
            let defs = match tail with
              | [Form (Atom "definitions" :: Atom "0" :: entries)] -> entries
              | _ -> [] in
            selected_variable ctx given conclusion record defs goal
        | Form (Atom "law" :: _), (Form [Atom "direct"; Atom "0"] :: _) ->
            whole_domains ctx given conclusion
        | _ -> ());
       (match source, rest with
        | Form (Atom "law" :: _), [Form [Atom "direct"; Atom "0"]] ->
            index_identification ctx given conclusion;
            finite_listing ctx given conclusion [] goal;
            whole_sequence ctx given conclusion
        | Form (Atom "law" :: _), [Form [Atom "direct"; Atom "0"]; Form (Atom "definitions" :: Atom "0" :: defs)] ->
            finite_listing ctx given conclusion defs goal
        | _ -> ())
   | _ -> ());
  let scalar = Stdlib.String.starts_with ~prefix:"typed:scalar:" id in
  match source with
  | Form (Atom ("scalar" | "numeric") :: _) when scalar -> None
  | Form [Atom "law"; Atom ("0" | "1"); Form (Atom "context" :: Atom "0" :: ctx);
          Form (Atom "given" :: Atom "0" :: given); conclusion; edge]
      when not scalar && terminal_edge edge ->
      terminal earlier ctx given conclusion edge goal; None
  | Form [Atom "law"; Atom ("0" | "1"); Form (Atom "context" :: Atom "0" :: ctx);
          Form (Atom "given" :: Atom "0" :: given); (Form (Atom "eq" :: _) as conclusion);
          (Form (Atom ("direct" | "forall_elim") :: _) as edge)] when not scalar ->
      congruence earlier ctx given conclusion edge goal
  | Form [Atom "law"; Atom ("0" | "1"); Form (Atom "context" :: Atom "0" :: ctx);
          Form (Atom "given" :: Atom "0" :: given); conclusion;
          (Form (Atom ("direct" | "forall_elim" | "assumption" | "cut") :: _) as edge)]
      when not scalar && Stdlib.List.for_all (fun t -> t = Form [Atom "prop"; Atom "0"]) ctx ->
      let premise = function
        | Form [Atom "named"; Atom "0"; p] -> logical p
        | h -> logical h in
      if Stdlib.List.length given > 32 || Stdlib.List.length ctx > 64 then bad ();
      (try
         let slots = Big_int_Z.big_int_of_int (Stdlib.List.length ctx) in
         let hs = Stdlib.List.map premise given and q = logical conclusion in
         let valid = match edge with
           | Form [Atom "direct"; Atom "0"] -> pure_check slots (pure_statement hs q) goal
           | Form (Atom "forall_elim" :: Atom index :: Form [Atom digest; Atom "0"] :: actuals) ->
               (match dependency earlier index digest with
                | Some (Propositions (arity, facts, result)) ->
                    pure_apply arity facts result (Stdlib.List.map logical actuals) slots hs q goal
                | Some (Congruence _) -> raise Misaligned
                | None -> raise Nonlogical)
           (* SCHEMA-070 to SCHEMA-073. The steps of a written proof are checked
              again here. What remains for the kernel is one fixed goal. *)
           | Form [Atom "assumption"; Atom "0"] -> goal = PImp (PFalse, PFalse) && pure_cut hs q []
           | Form (Atom "cut" :: Atom "0" :: Form [Atom "assumption"; Atom "0"] :: (_ :: _ as written)) ->
               let step = function
                 | Form [Atom "intro"; Atom "0"] -> PureIntro
                 | Form [Atom "lemma"; Atom index; Form [Atom digest; Atom "0"]] ->
                     (match dependency earlier index digest with
                      | Some (Propositions (arity, facts, result)) when Big_int_Z.eq_big_int arity slots ->
                          PureLemma (facts, result)
                      | Some _ -> raise Misaligned
                      | None -> raise Nonlogical)
                 | _ -> bad () in
               goal = PImp (PFalse, PFalse) && pure_cut hs q (Stdlib.List.map step written)
           | Form (Atom "cut" :: Atom "0" :: _ :: _ :: _) -> raise Nonlogical
           | _ -> bad () in
         if not valid then raise Misaligned;
         Some (Propositions (slots, hs, q))
       with Nonlogical -> None)
  | Form [Atom "law"; Atom ("0" | "1"); Form (Atom "context" :: Atom "0" :: _);
          Form (Atom "given" :: Atom "0" :: _); _;
          (Form [Atom "assumption"; Atom "0"] | Form (Atom "cut" :: Atom "0" :: _ :: _ :: _))]
      when not scalar -> None
  | Form [Atom "law"; Atom ("0" | "1"); Form (Atom "context" :: Atom "0" :: ctx);
          Form (Atom "given" :: Atom "0" :: given); conclusion; Form [Atom "cases"; Atom "0"]]
      when not scalar -> cases ctx given conclusion goal
  | Form [Atom "law"; Atom ("0" | "1"); Form (Atom "context" :: Atom "0" :: _);
          Form (Atom "given" :: Atom "0" :: _); _; Form [Atom "direct"; Atom "0"]] when not scalar -> None
  | Form [Atom "law"; Atom ("0" | "1"); Form (Atom "context" :: Atom "0" :: _);
          Form (Atom "given" :: Atom "0" :: _); _; Form (Atom ("forall_elim" | "cases" |
          "factors" | "finite" | "finite_unit" | "components" | "unpack" | "branches" | "supply" | "combined" |
          "focus") :: _)]
      when not scalar -> None
  | Form [Atom "law"; Atom ("0" | "1"); Form (Atom "context" :: Atom "0" :: _);
          Form (Atom "given" :: Atom "0" :: _); _; _; Form (Atom "definitions" :: Atom "0" :: _)]
      when not scalar -> None
  | _ -> bad ()
let obligation earlier = function
  | Form (Atom "ReplayObligation" :: name :: ps :: p :: e :: suffix) ->
      let id = bytes name and goal = prop p in
      (match Stdlib.String.starts_with ~prefix:"typed:" id, suffix with
       | false, [] -> ()
       | true, [Form [Atom "Schema"; raw]] ->
           let base = if Stdlib.String.starts_with ~prefix:"typed:scalar:" id then 13 else 6 in
           if Stdlib.String.length id <> base + 64 then bad ();
           let declaration = check_schema earlier id (bytes raw) goal in
           let ordinal = Stdlib.string_of_int (Stdlib.Hashtbl.length earlier) in
           Stdlib.Hashtbl.add earlier ordinal
             (Stdlib.String.sub id base 64, declaration, statement (bytes raw), schema_source (bytes raw))
       | _ -> bad ());
      ReplayObligation (id, list (pair bytes prop) ps, goal, payload e)
  | _ -> bad ()
(* Ordinals count typed entries only. Each document, including each
   inventory, starts with a fresh prefix. No proof status is cached. *)
let decode_entries os = list (obligation (Stdlib.Hashtbl.create 32)) os
let constraint_ = function
  | Form [Atom "Constraint"; xs; z] -> replay_constraint (coefficients xs) (integer z)
  | _ -> bad ()

let status_name = function
  | ReplayProven -> "PROVEN" | ReplayRelative -> "RELATIVE"
  | ReplayTrusted -> "TRUSTED" | ReplayRejected -> "REJECTED"
(* The emitter reconstructs the full typed reduction. The extracted checker must
   accept every structural proof before any dependent status is visible.
   The reserved prefix is validated by the canonical reader and emitter. *)
let typed_proven (ReplayObligation (id, premises, goal, candidate)) result =
  if not (Stdlib.String.starts_with ~prefix:"typed:" id) then true
  else match premises, candidate, result with
  | [], ReplayProof e, ReplayProven ->
      (* Scalar goals have no abstract tokens. The emitter has rebuilt
         the entire concrete sequent from its checked prerequisites. *)
      if Stdlib.String.starts_with ~prefix:"typed:scalar:" id
      then scalar_goal goal else uniform goal e
  | _ -> false
let report output obligations = function
  | None -> Stdlib.Buffer.add_string output "REFUSED\n"; 1
  | Some results when not (Stdlib.List.for_all2 typed_proven obligations results) ->
      Stdlib.Buffer.add_string output "REFUSED\n"; 1
  | Some results ->
      let rejected = ref false in
      let i = ref 0 in
      Stdlib.List.iter2 (fun (ReplayObligation (id, premises, _, _)) result ->
        Stdlib.Printf.bprintf output "%s %d" (status_name result) !i;
        (match result with
        | ReplayRelative ->
            Stdlib.List.iter (fun (name, _) -> Stdlib.Printf.bprintf output " %S" name) premises
        | ReplayTrusted -> Stdlib.Printf.bprintf output " %S" id
        | ReplayProven | ReplayRejected -> ());
        Stdlib.Buffer.add_char output '\n';
        incr i;
        if result = ReplayRejected then rejected := true) obligations results;
      Stdlib.Printf.bprintf output "COMPLETE %d\n" (Stdlib.List.length results);
      if !rejected then 1 else 0
let run_document output = function
  | Form [Atom "ReplayDocument"; k; c; ds; os] ->
      let obligations = decode_entries os in
      (* Map the actual bounded execution judgment in order, as in
         replay_execution_run. Isolate a coefficient refusal to its claim. *)
      let context = try replay_execution_prepare (bytes k) (bytes c) (list definition ds)
                    with Replay_limits.Coefficient_out_of_range -> None in
      let results = match context with
        | None -> None
        | Some admitted -> Some (Stdlib.List.map (fun entry ->
            try replay_execution_one admitted entry
            with Replay_limits.Coefficient_out_of_range -> ReplayRejected) obligations)
      in report output obligations results
  | _ -> bad ()

let decode_document = function
  | Form [Atom "ReplayDocument"; k; c; ds; os] ->
      let suffix = function Form (_ :: _ :: _ :: _ :: _ :: rest) -> rest | _ -> bad () in
      ReplayDocument (bytes k, bytes c, list definition ds, decode_entries os), list suffix os
  | _ -> bad ()

let run_inventory output = function
  | Form [Atom "ReplayInventoryDocument"; expected; actual] ->
      let claims, declarations = decode_document expected in
      let evidence, supplied = decode_document actual in
      if declarations <> supplied then raise Misaligned;
      let ReplayDocument (_, _, _, obligations) = evidence in
      let results = try replay_bound_inventory claims evidence
        with Replay_limits.Coefficient_out_of_range -> None in
      report output obligations results
  | _ -> bad ()

(* Test inputs do not denote theorems. Never report a match as PROVEN. *)
let comparison output ok =
  Stdlib.Buffer.add_string output (if ok then "MATCH\n" else "REJECTED\n");
  if ok then 0 else 1

(* Both differential probes observe the same bounded normalizer. A successful
   Boolean false is a term, not a resource refusal. Only the two None results
   match a refusal; a failed context admission still rejects the case. *)
let normalization_matches context input expected =
  try match replay_normalization context input, expected with
      | Some got, Some wanted -> term_eqb got wanted
      | None, None -> true
      | _, _ -> false
  with Replay_limits.Coefficient_out_of_range -> expected = None

let run_case output = function
  | Form [Atom "TypeCase"; t; supported] ->
      comparison output (replay_type_supported (ty t) = bool supported)
  | Form [Atom "OrderCase"; a; b; wanted] ->
      comparison output (Big_int_Z.eq_big_int (replay_order_code (term a) (term b)) (nat wanted))
  | Form [Atom "NormalizationCase"; ds; t; normal] ->
      let expected = optional term normal in
      let input = term t in
      let context = try replay_context_observe (list definition ds)
                    with Replay_limits.Coefficient_out_of_range -> None in
      let ok = match context with
        | None -> false
        | Some context -> normalization_matches context input expected
      in comparison output ok
  | Form [Atom "SystemCase"; ds; g; fs; p; wanted] ->
      let decode_system = function
        | Form [Atom "System"; n; cs; ds] ->
            {nvars = nat n; constraints = list constraint_ cs;
             disjunctions = list (pair constraint_ constraint_) ds}
        | _ -> bad () in
      let expected = optional decode_system wanted in
      let defs = list definition ds and locals = list ty g and facts = list prop fs and goal = prop p in
      let actual = try replay_execution_system_observe defs locals facts goal
                   with Replay_limits.Coefficient_out_of_range -> None in
      comparison output (match actual, expected with
        | None, None -> true
        | Some a, Some b -> replay_system_matches a b
        | _, _ -> false)
  | Form [Atom (("CertificateCase" | "PolicyCertificateCase" | "ExactCertificateCase") as tag); n; cs; ds; k] ->
      let nvars = nat n and constraints = list constraint_ cs
      and disjunctions = list (pair constraint_ constraint_) ds and proof = cert k in
      comparison output (match tag with
        | "CertificateCase" -> replay_execution_certificate_case nvars constraints disjunctions proof
        | "PolicyCertificateCase" -> replay_certificate nvars constraints disjunctions proof
        | _ -> check_certificate {nvars; constraints; disjunctions} proof)
  | Form [Atom "TermBudgetCase"; t; wanted] ->
      comparison output (replay_term_budget (term t) = bool wanted)
  | Form [Atom "PropBudgetCase"; p; wanted] ->
      comparison output (replay_prop_budget (prop p) = bool wanted)
  | Form [Atom "ProofBudgetCase"; e; wanted] ->
      comparison output (replay_evidence_budget (proof e) = bool wanted)
  | Form [Atom "MagnitudeCase"; Atom mode; z; wanted] ->
      let value = integer z and zero = integer (Atom "0") in
      let refused = try
        (match mode with
        | "literal" -> ignore (Replay_limits.in_range zero true value)
        | "coefficient" -> ignore (Replay_limits.modulo value zero)
        | _ -> bad ()); false
        with Replay_limits.Coefficient_out_of_range -> true in
      comparison output (refused = bool wanted)
  | Form [Atom "TermCase"; ds; g; t; p; a; cutoff; typed; normal; it; ip; st; sp] ->
      let expected = optional term normal in
      let input = term t in
      let admitted = try
        replay_terms_inputs (list definition ds) (list ty g) input (prop p) (term a)
          (nat cutoff) (optional ty typed) (term it) (prop ip) (term st) (prop sp)
        with Replay_limits.Coefficient_out_of_range -> None in
      let ok = match admitted with
        | None -> false
        | Some context -> normalization_matches context input expected
      in comparison output ok
  | item -> run_document output item
let run output = function
  | Form [Atom "Batch"; Form (Atom "L" :: (_ :: _ as cases))] ->
      Stdlib.List.fold_left (fun status item -> let next = run_case output item in
          if Stdlib.Buffer.length output > max_bytes then bad (); Stdlib.max status next) 0 cases
  | item -> run_case output item
let read_bounded path =
  let ch = open_in_bin path in
  Stdlib.Fun.protect ~finally:(fun () -> close_in_noerr ch) (fun () ->
    let buffer = Stdlib.Buffer.create 65536 and chunk = Stdlib.Bytes.create 65536 in
    let rec loop () =
      let got = input ch chunk 0 (Stdlib.Bytes.length chunk) in
      if got = 0 then Stdlib.Buffer.contents buffer
      else if Stdlib.Buffer.length buffer > max_bytes - got then bad ()
      else (Stdlib.Buffer.add_subbytes buffer chunk 0 got; loop ())
    in loop ())
let () =
  let check, path, depth_limit = match Stdlib.Sys.argv with
    | [|_; path|] -> run_document, path, max_depth
    | [|_; "--test-cases"; path|] -> run, path, 2048
    | [|_; "--inventory"; path|] -> run_inventory, path, max_depth + 1
    | _ -> prerr_endline "usage: cppl-coq-checker [--test-cases | --inventory] <replay.wire>"; exit 2
  in
  (* Do not publish a prefix of verdicts if a later case is malformed or fails. *)
  if not (prepare_replay_stack ()) then begin
    prerr_endline "cppl-coq-checker: insufficient stack for extracted replay"; exit 2
  end;
  let output = Stdlib.Buffer.create 4096 in
  let result = try
    let status = check output (parse depth_limit (read_bounded path)) in
    if Stdlib.Buffer.length output > max_bytes then bad ();
    Stdlib.Buffer.output_buffer stdout output; flush stdout; status
  with
    | Misaligned -> print_string "REFUSED\n"; 1
    | Bad_wire -> prerr_endline "cppl-coq-checker: malformed wire"; 2
    | Sys_error _ | Stack_overflow | Out_of_memory | Invalid_argument _ | Failure _ ->
        prerr_endline "cppl-coq-checker: execution failed"; 2
  in exit result
