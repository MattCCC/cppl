(* Only the private transport is decoded here. The canonical cppl-evidence
   reader is C++; all logical decisions are in the extracted Rocq module.
   No Obj.magic, Marshal, evaluation of supplied source, or native-width
   conversion of mathematical numbers. *)
open Cppl_checker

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

let dependency earlier index digest =
  match Stdlib.Hashtbl.find_opt earlier index with
  | Some (prior, decl) when Stdlib.String.length digest = 65 && digest.[0] = 'd' &&
      prior = Stdlib.String.sub digest 1 64 -> decl
  | _ -> raise Misaligned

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
   Witnesses::resolve. The guard at the witness position must be the bound
   of exactly this read: `lt(i, size(s))` or `contains(s, i)`. *)
let rec guarded = function
  | Form [Atom "guard_witness"; _] -> true
  | Form xs -> Stdlib.List.exists guarded xs
  | Atom _ -> false
let rec witnessed = function
  | Form [Atom ("guard_witness" | "case_witness" | "witness"); _] -> true
  | Form xs -> Stdlib.List.exists witnessed xs
  | Atom _ -> false
let guard_scope formulas =
  let ids = Stdlib.Hashtbl.create 8 in
  let condition s i =
    match Stdlib.Hashtbl.find_opt ids (s, i) with
    | Some n -> n
    | None ->
        let n = Stdlib.Hashtbl.length ids in
        Stdlib.Hashtbl.add ids (s, i) n; n in
  let number n = Big_int_Z.big_int_of_int n in
  let rec skeleton = function
    | Form [Atom "imp"; Atom "0"; a; b] -> GImp (skeleton a, skeleton b)
    | Form [Atom "and"; Atom "0"; a; b] -> GAnd (skeleton a, skeleton b)
    | Form [Atom "or"; Atom "0"; a; b] -> GOr (skeleton a, skeleton b)
    | Form [Atom "choice"; Atom "0"; c; a; b] -> GChoice (skeleton c, skeleton a, skeleton b)
    | Form [Atom "top"; Atom "0"] -> GTop
    | Form [Atom "bottom"; Atom "0"] -> GBot
    | Form [Atom "lt"; Atom "0"; i; Form [Atom "size"; Atom "0"; s]] when not (witnessed i || witnessed s) ->
        GCond (number (condition s i))
    | Form [Atom "contains"; Atom "0"; s; i] when not (witnessed i || witnessed s) ->
        GCond (number (condition s i))
    | Form [Atom "at"; Atom "0"; s; i; Form [Atom "guard_witness"; w]] ->
        GIff (GAtom (number 0, [((number (condition s i), nat w), number 0)]), scope [s; i])
    | Form (Atom "transport" :: _) as n when guarded n -> raise Nonlogical
    | Form (Atom _ :: Atom _ :: children) -> scope children
    | Form _ | Atom _ -> GTop
  and scope = function
    | [] -> GTop
    | [x] -> skeleton x
    | x :: rest -> GIff (skeleton x, scope rest) in
  try
    if Stdlib.List.exists guarded formulas &&
       not (Stdlib.List.for_all (fun f -> gcheck (number 32) [] (skeleton f)) formulas)
    then raise Misaligned
  with Nonlogical -> ()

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

let check_schema earlier id raw goal =
  let prefix = "schema1 " in
  if not (Stdlib.String.starts_with ~prefix raw) then bad ();
  let start = Stdlib.String.length prefix in
  let source = parse ~schema:true 33 (Stdlib.String.sub raw start (Stdlib.String.length raw - start)) in
  (match source with
   | Form (Atom ("law" | "numeric" | "scalar") :: Atom _ :: Form (Atom "context" :: Atom "0" :: ctx) ::
           Form (Atom "given" :: Atom "0" :: given) :: conclusion :: rest) ->
       guard_scope (Stdlib.List.concat [ctx; given; [conclusion]]);
       (match source, rest with
        | Form (Atom "law" :: _), [Form [Atom "direct"; Atom "0"]] -> index_identification ctx given conclusion
        | _ -> ())
   | _ -> ());
  let scalar = Stdlib.String.starts_with ~prefix:"typed:scalar:" id in
  match source with
  | Form (Atom ("scalar" | "numeric") :: _) when scalar -> None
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
           Stdlib.Hashtbl.add earlier ordinal (Stdlib.String.sub id base 64, declaration)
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
