(* The resolved Clang and VIR records are separate observations. Compare
   their actual structure, not ExprId, pretty-printed names, or a digest.
   The comparison admits only transformations accounted for here. In
   particular it is not a theorem about libclang's cursor completeness. *)
From Stdlib Require Import List String Bool Arith NArith ZArith Lia.
From CppL Require Import RefinementWire RefinementWireEquality CompilationKernelDecode
  CompilationReplay CompilationCoverage.
From CppL Require Import CompilationSnapshotSchema.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b)) (at level 100, a at next level, right associativity).
Module CompilationResolvedTranslation.
Module WireField := CompilationSnapshotSchema.Field.
Definition identity (d : datum) := Some d.
Definition bounded_nat (maximum : N) d := match d with DNat n => (n <=? maximum)%N | _ => false end.
Definition valid_width d := bounded_nat 64 d.
Definition equal_count (xs ys : list datum) := Nat.eqb (List.length xs) (List.length ys).
Definition exactly n (xs : list datum) := Nat.eqb (List.length xs) n.
Definition require {A} (p : bool) (x : A) := if p then Some x else None.
Definition map_record tag (f : datum -> option (list datum)) d := x <- f d ;; Some (DRecord tag x).
Definition map_list (f : datum -> option datum) d := option_map DList (list_of f d).
Definition map_optional (f : datum -> option datum) d := x <- optional f d ;; Some (match x with Some y => DSome y | None => DNone end).
Definition name_or spelling name := match name with DBytes [] => spelling | _ => name end.
Definition normalized_index d := match d with DInt _ => Some d | _ => None end.
Definition refinement_of from d := match d with
  | DRecord tag [name;DList indices;id;DList bindings] =>
      if String.eqb tag from then
        xs <- decode_list normalized_index indices ;;
        Some (DRecord "Refinement" [name;DList xs;id;DList bindings])
      else None
  | _ => None end.
Definition enumeration_of from d := match d with
  | DRecord tag [name;DInt value] => require (String.eqb tag from) (DRecord "Enumerator" [name;DInt value])
  | _ => None end.
Definition representation_of from enum_tag spelling d := match d with
  | DRecord tag [id;name;enumerators;kind;components;rejection] =>
      if String.eqb tag from && bounded_nat 14 kind then
        es <- map_list (enumeration_of enum_tag) enumerators ;;
        Some (DRecord "Representation" [id;name_or spelling name;es;kind;components;rejection])
      else None
  | _ => None end.
Definition plain_rep name := DRecord "Representation" [DBytes [];name;DList [];DNat 0%N;DList [];DBytes []].
Definition normalized_type node refs rep := DRecord "Type" [node;refs;rep].
Definition type_int w s := DRecord "Int" [w;s].
Definition type_float w := DRecord "Float" [w].
Definition type_bool := DRecord "Bool" [].
Definition type_prop := DRecord "Prop" [].
Definition type_void := DRecord "Void" [].
Definition type_value ts := DRecord "Value" [ts].
Definition empty_list d := match d with DList [] => true | _ => false end.
Definition is_none d := match d with DNone => true | _ => false end.
Fixpoint ast_type fuel d : option datum := match fuel with
| O => None
| S k => match d with
  | DRecord "CType" [DNat kind;width;sign;spelling;refs;rep;projections;DNat bitwidth] =>
      if N.eqb kind 0 && negb (N.eqb bitwidth 0) then
        require (valid_width (DNat bitwidth)) (normalized_type (type_int (DNat bitwidth) sign) (DList []) (plain_rep spelling))
      else if N.eqb bitwidth 0 then
        rs <- map_list (refinement_of "CRefinement") refs ;;
        rp <- representation_of "CRepresentation" "CEnumerator" spelling rep ;;
        node <- (match kind with
        | 0%N => require (valid_width width && empty_list projections) (type_int width sign)
        | 1%N => require (empty_list projections) type_bool
        | 2%N => require (empty_list projections) type_prop
        | 3%N => option_map type_value (map_list (ast_type k) projections)
        | 4%N => require (empty_list projections) type_void
        | 5%N => match width with DNat 32%N | DNat 64%N => require (empty_list projections) (type_float width) | _ => None end
        | _ => None end) ;;
        Some (normalized_type node rs rp)
      else None
  | _ => None end end.
Fixpoint vir_type fuel d : option datum := match fuel with
| O => None
| S k => match d with
  | DRecord "VType" [node;refs;rep] =>
      rs <- map_list (refinement_of "VRefinement") refs ;;
      rp <- representation_of "VRepresentation" "VEnumerator" (DBytes []) rep ;;
      n <- (match node with
        | DRecord "VInt" [width;sign] => require (valid_width width) (type_int width sign)
        | DRecord "VBool" [] => Some type_bool
        | DRecord "VProp" [] => Some type_prop
        | DRecord "VVoid" [] => Some type_void
        | DRecord "VFloat" [DNat 32%N] => Some (type_float (DNat 32%N))
        | DRecord "VFloat" [DNat 64%N] => Some (type_float (DNat 64%N))
        | DRecord "VValue" [ts] => option_map type_value (map_list (vir_type k) ts)
        | _ => None end) ;;
      Some (normalized_type n rs rp)
  | _ => None end end.
Definition normalize_place_component from tag maximum d := match d with
  | DRecord t [kind;a;b] => require (String.eqb t from && bounded_nat maximum kind && bounded_nat 4294967295 a && bounded_nat 4294967295 b)
      (DRecord tag [kind;a;b])
  | _ => None end.
Definition normalize_place prefix d := match d with
  | DRecord tag [root;steps;spelling] => if String.eqb tag (prefix ++ "Place")%string then
      r <- normalize_place_component (prefix ++ "PlaceRoot")%string "PlaceRoot" 2 root ;;
      ss <- map_list (normalize_place_component (prefix ++ "PlaceStep")%string "PlaceStep" 2) steps ;;
      Some (DRecord "Place" [r;ss;spelling])
    else None
  | _ => None end.
Definition ast_binary n := match n with
  | 0 => Some 0 | 1 => Some 1 | 2 => Some 2 | 3 => Some 11 | 4 => Some 12
  | 5 => Some 3 | 6 => Some 4 | 7 => Some 5 | 8 => Some 6 | 9 => Some 7 | 10 => Some 8
  | 11 => Some 9 | 12 => Some 10 | 13 => Some 13 | 14 => Some 14
  | 15 => Some 15 | 16 => Some 16 | 17 => Some 17 | 18 => Some 18 | 19 => Some 19
  | 20 => Some 20 | 21 => Some 21 | 22 => Some 22 | 23 => Some 23 | _ => None end.
Definition ast_binary_field d := if bounded_nat 23 d then i <- natural d ;; n <- ast_binary i ;; Some (DNat (N.of_nat n)) else None.
Definition normalize_effect from (ty : datum -> option datum) d := match d with
  | DRecord tag [argument;version;declared] => if String.eqb tag from then
      t <- ty declared ;; Some (DRecord "CallEffect" [argument;version;t]) else None
  | _ => None end.
Definition normalize_operands (child : datum -> option datum) tag n operands := match operands with
  | DList es => if exactly n es then xs <- decode_list child es ;; Some (DRecord tag [DList xs]) else None
  | _ => None end.
Definition normalize_many (child : datum -> option datum) tag operands := xs <- map_list child operands ;; Some (DRecord tag [xs]).
Definition normalize_loop (child place : datum -> option datum) id heads places inv meas operands :=
  match heads,places,inv,meas,operands with
  | DList hs,DList ps,DNat i,DNat m,DList es =>
    if equal_count hs ps && Nat.eqb (List.length es) (List.length hs + N.to_nat i + N.to_nat m + 1) then
      p <- decode_list place ps ;; xs <- decode_list child es ;;
      Some (DRecord "Loop" [id;heads;DList p;inv;meas;DList xs])
    else None
  | _,_,_,_,_ => None end.
Definition normalize_version (child ty place : datum -> option datum) id loc operands declared :=
  match operands with DList [value;body] =>
    p <- place loc ;; t <- ty declared ;; x <- child value ;; y <- child body ;;
    Some (DRecord "PlaceVersion" [id;p;DList [x;y];t])
  | _ => None end.
Definition normalize_unknown (child ty place : datum -> option datum) id loc declared operands confined :=
  match operands with DList [body] =>
    p <- place loc ;; t <- ty declared ;; b <- child body ;;
    Some (DRecord "UnknownVersion" [id;p;t;DList [b];confined])
  | _ => None end.
Definition normalize_quantifier (child ty : datum -> option datum) tag binders body :=
  match binders,body with DList (_::_ as ts),DList [e] =>
    bs <- decode_list ty ts ;; x <- child e ;; Some (DRecord tag [DList bs;DList [x]])
  | _,_ => None end.
Definition normalize_bound (child : datum -> option datum) ext operands := match ext,operands with
  | DList [length],DList [index;body] => n <- child length ;; i <- child index ;; b <- child body ;;
      Some (DRecord "ElementBound" [DList [n];DList [i;b]])
  | _,_ => None end.
Definition normalize_binary (child : datum -> option datum) op operands := match operands with
  | DList [a;b] => x <- child a ;; y <- child b ;; Some (DRecord "Binary" [op;DList [x;y]])
  | _ => None end.
Definition normalize_conversion (child : datum -> option datum) operands written stored enumerated := match operands with
  | DList [a] => x <- child a ;; Some (DRecord "Conversion" [DList [x];written;stored;enumerated])
  | _ => None end.
Definition normalize_projection (child : datum -> option datum) index operands := match operands with
  | DList [a] => x <- child a ;; Some (DRecord "Projection" [index;DList [x]])
  | _ => None end.
Definition normalize_formal_eq (child ty : datum -> option datum) operand_type operands := match operands with
  | DList [a;b] => t <- ty operand_type ;; x <- child a ;; y <- child b ;;
      Some (DRecord "FormalEquality" [t;DList [x;y]])
  | _ => None end.
Definition normalize_connective (child : datum -> option datum) kind operands := match operands with
  | DList [a;b] => if bounded_nat 2 kind then x <- child a ;; y <- child b ;;
      Some (DRecord "Connective" [kind;DList [x;y]]) else None
  | _ => None end.
Definition normalize_float (child : datum -> option datum) op bits operands :=
  match (if bounded_nat 14 op then natural op else None),operands with
  | Some n,DList es => if (n <=? 14) && exactly (if n =? 0 then 0 else if (n =? 5) || (12 <=? n) then 1 else 2) es then
      xs <- decode_list child es ;; Some (DRecord "Floating" [op;bits;DList xs]) else None
  | _,_ => None end.
Definition normalize_initialized (child : datum -> option datum) site operands := match operands with
  | DList [flag;v] => if bounded_nat 7 site then x <- child flag ;; y <- child v ;;
      Some (DRecord "InitializedRead" [DList [x;y];site]) else None
  | _ => None end.
Definition normalize_call (child effect : datum -> option datum) callee name arguments effects library validation dispatch :=
  args <- map_list child arguments ;; es <- map_list effect effects ;;
  Some (DRecord "Call" [callee;name;args;es;library;validation;dispatch]).
(* An exceptional edge contains real source throwing sites. VIR no longer
   stores the list. This direct comparison is deliberately unavailable for
   such an edge until each site has a separate checked semantic binding. *)
Fixpoint ast_expression fuel d : option datum := match fuel with
| O => None
| S k => match d with
  | DRecord "CExpr" [ty;location;node] =>
    t <- ast_type k ty ;;
    let child := ast_expression k in
    let place := normalize_place "C" in
    n <- (match node with
    | DRecord "CParameterRef" [index;name] => Some (DRecord "ParameterRef" [index;name])
    | DRecord "CIntLiteral" [value] => Some (DRecord "IntLiteral" [value])
    | DRecord "CCall" [callee;name;args;effects;library;validation;DBytes [];dispatch;DNone;DBool false] =>
        normalize_call child (normalize_effect "CCallEffect" (ast_type k)) callee name args effects library validation dispatch
    | DRecord "CBinary" [op;operands] => v <- ast_binary_field op ;; normalize_binary child v operands
    | DRecord "CNegation" [operands] => normalize_operands child "Negation" 1 operands
    | DRecord "CMinus" [operands] => normalize_operands child "Minus" 1 operands
    | DRecord "CConditional" [operands] => normalize_operands child "Conditional" 3 operands
    | DRecord "CPlaceVersion" [version;loc;operands;declared] => normalize_version child (ast_type k) place version loc operands declared
    | DRecord "CPlaceRef" [version;loc] => p <- place loc ;; Some (DRecord "PlaceRef" [version;p])
    | DRecord "CLoop" [id;heads;places;inv;meas;operands] => normalize_loop child place id heads places inv meas operands
    | DRecord "CIterate" [id;operands] => xs <- map_list child operands ;; Some (DRecord "Iterate" [id;xs])
    | DRecord "CProjection" [index;operands] => normalize_projection child index operands
    | DRecord "CElement" [operands] => normalize_operands child "Element" 2 operands
    | DRecord "CAggregate" [operands] => normalize_many child "Aggregate" operands
    | DRecord "CFormalEquality" [operand_type;operands] => normalize_formal_eq child (ast_type k) operand_type operands
    | DRecord "CUniversal" [binders;body] => normalize_quantifier child (ast_type k) "Universal" binders body
    | DRecord "CExistential" [binders;body] => normalize_quantifier child (ast_type k) "Existential" binders body
    | DRecord "CImplication" [operands] => normalize_operands child "Implication" 2 operands
    | DRecord "CConnective" [kind;operands] => normalize_connective child kind operands
    | DRecord "CReturnState" [operands] => normalize_many child "ReturnState" operands
    | DRecord "CUnknownVersion" [version;loc;declared;operands;confined] => normalize_unknown child (ast_type k) place version loc declared operands confined
    | DRecord "CElementBound" [extent;operands] => normalize_bound child extent operands
    | DRecord "CConversion" [operands;written;stored;enumerated] => normalize_conversion child operands written stored enumerated
    | DRecord "CExceptionalExit" [operands] => normalize_many child "ExceptionalExit" operands
    | DRecord "CExceptionalEdge" [DList [];operands] => normalize_operands child "ExceptionalEdge" 2 operands
    | DRecord "CInitializedRead" [operands;site] => normalize_initialized child site operands
    | DRecord "CEntryValue" [operands] => normalize_operands child "EntryValue" 1 operands
    | DRecord "CFloating" [op;bits;operands] => normalize_float child op bits operands
    | _ => None end) ;;
    Some (DRecord "Expression" [t;location;n])
  | _ => None end end.
Fixpoint vir_expression fuel d : option datum := match fuel with
| O => None
| S k => match d with
  | DRecord "VExpr" [_;ty;DRecord "Range" [location;_];node] =>
    t <- vir_type k ty ;;
    let child := vir_expression k in
    let place := normalize_place "V" in
    n <- (match node with
    | DRecord "VParameterRef" [index;name] => Some (DRecord "ParameterRef" [index;name])
    | DRecord "VIntLiteral" [value] => Some (DRecord "IntLiteral" [value])
    | DRecord "VCall" [callee;name;args;effects;library;validation;dispatch;DNone;DBool false] =>
        normalize_call child (normalize_effect "VCallEffect" (vir_type k)) callee name args effects library validation dispatch
    | DRecord "VBinary" [op;operands;DBool false] => if bounded_nat 23 op then normalize_binary child op operands else None
    | DRecord "VNegation" [operands] => normalize_operands child "Negation" 1 operands
    | DRecord "VMinus" [operands] => normalize_operands child "Minus" 1 operands
    | DRecord "VConditional" [operands] => normalize_operands child "Conditional" 3 operands
    | DRecord "VPlaceVersion" [version;loc;operands;declared] => normalize_version child (vir_type k) place version loc operands declared
    | DRecord "VPlaceRef" [version;loc] => p <- place loc ;; Some (DRecord "PlaceRef" [version;p])
    | DRecord "VLoop" [id;heads;places;inv;meas;operands] => normalize_loop child place id heads places inv meas operands
    | DRecord "VIterate" [id;operands] => xs <- map_list child operands ;; Some (DRecord "Iterate" [id;xs])
    | DRecord "VProjection" [index;operands] => normalize_projection child index operands
    | DRecord "VElement" [operands] => normalize_operands child "Element" 2 operands
    | DRecord "VAggregate" [operands] => normalize_many child "Aggregate" operands
    | DRecord "VFormalEquality" [operand_type;operands] => normalize_formal_eq child (vir_type k) operand_type operands
    | DRecord "VUniversal" [binders;body] => normalize_quantifier child (vir_type k) "Universal" binders body
    | DRecord "VExistential" [binders;body] => normalize_quantifier child (vir_type k) "Existential" binders body
    | DRecord "VImplication" [operands] => normalize_operands child "Implication" 2 operands
    | DRecord "VConnective" [kind;operands] => normalize_connective child kind operands
    | DRecord "VReturnState" [operands] => normalize_many child "ReturnState" operands
    | DRecord "VUnknownVersion" [version;loc;declared;operands;confined] => normalize_unknown child (vir_type k) place version loc declared operands confined
    | DRecord "VElementBound" [extent;operands] => normalize_bound child extent operands
    | DRecord "VConversion" [operands;written;stored;enumerated] => normalize_conversion child operands written stored enumerated
    | DRecord "VExceptionalExit" [operands] => normalize_many child "ExceptionalExit" operands
    | DRecord "VExceptionalEdge" [operands] => normalize_operands child "ExceptionalEdge" 2 operands
    | DRecord "VInitializedRead" [operands;site] => normalize_initialized child site operands
    | DRecord "VEntryValue" [operands] => normalize_operands child "EntryValue" 1 operands
    | DRecord "VFloating" [op;bits;operands] => normalize_float child op bits operands
    | _ => None end) ;;
    Some (DRecord "Expression" [t;location;n])
  | _ => None end end.
Definition validate_expression fuel ast vir :=
  a <- ast_expression fuel ast ;; v <- vir_expression fuel vir ;;
  require (WireEquality.equal fuel a v) a.
Theorem validate_expression_exact : forall fuel ast vir normalized,
  validate_expression fuel ast vir = Some normalized ->
  ast_expression fuel ast = Some normalized /\ vir_expression fuel vir = Some normalized.
Proof.
  intros fuel ast vir n E. unfold validate_expression,require,RefinementWire.bind in E.
  destruct (ast_expression fuel ast) as [a|] eqn:A; [|discriminate].
  destruct (vir_expression fuel vir) as [v|] eqn:V; [|discriminate].
  destruct (WireEquality.equal fuel a v) eqn:S; [|discriminate].
  apply WireEquality.equal_sound in S. inversion E; subst. auto.
Qed.
Theorem validate_expression_refuses_unaccounted : forall fuel ast vir,
  ast_expression fuel ast = None \/ vir_expression fuel vir = None -> validate_expression fuel ast vir = None.
Proof.
  intros fuel ast vir H. unfold validate_expression,RefinementWire.bind. destruct H as [->|H]; [reflexivity|].
  destruct (ast_expression fuel ast); [now rewrite H|reflexivity].
Qed.
Definition parameter_of from ty d := match d with
  | DRecord tag [name;t;passing] => if String.eqb tag from && bounded_nat 3 passing then
      u <- ty t ;; Some (DRecord "ArgumentSlot" [name;u;passing]) else None
  | _ => None end.
Definition ast_signature fuel d :=
  ps <- field "CFunction" WireField.CFunction.parameters d ;; rt <- field "CFunction" WireField.CFunction.result d ;;
  p <- map_list (parameter_of "CParameter" (ast_type fuel)) ps ;;
  t <- ast_type fuel rt ;; Some (DRecord "Signature" [p;t]).
Definition vir_signature fuel d :=
  ps <- field "VFunction" WireField.VFunction.parameters d ;; rt <- field "VFunction" WireField.VFunction.result d ;;
  p <- map_list (parameter_of "VParameter" (vir_type fuel)) ps ;;
  t <- vir_type fuel rt ;; Some (DRecord "Signature" [p;t]).
Definition match_signature fuel ast vir :=
  a <- ast_signature fuel ast ;; v <- vir_signature fuel vir ;;
  require (WireEquality.equal fuel a v) a.
Theorem match_signature_exact : forall fuel ast vir signature,
  match_signature fuel ast vir = Some signature -> ast_signature fuel ast = Some signature /\ vir_signature fuel vir = Some signature.
Proof.
  intros fuel a v s E. unfold match_signature,require,RefinementWire.bind in E.
  destruct (ast_signature fuel a) as [x|] eqn:X; [|discriminate].
  destruct (vir_signature fuel v) as [y|] eqn:Y; [|discriminate].
  destruct (WireEquality.equal fuel x y) eqn:M; [|discriminate].
  apply WireEquality.equal_sound in M. inversion E; subst. auto.
Qed.
Definition bodies fuel a v := match field "CFunction" WireField.CFunction.returned_value a,field "VFunction" WireField.VFunction.returned_value v with
  | Some (DSome x),Some (DSome y) => validate_expression fuel x y
  | _,_ => None end.
Definition same_field fuel tag i tag' j a b := match field tag i a,field tag' j b with
  | Some x,Some y => WireEquality.equal fuel x y | _,_ => false end.
Definition ast_function_match fuel v a := same_field fuel "CFunction" WireField.CFunction.usr "VFunction" WireField.VFunction.symbol_usr a v &&
  match field "CFunction" WireField.CFunction.has_body a with Some (DBool true) => true | _ => false end.
Definition ast_has_no_refusal a := forallb (fun i => match field "CFunction" i a with Some DNone => true | _ => false end) [15;16;17;18].
(* Elaboration copies these descriptors from the selected Clang function.
   Compare the two recorded values; do not infer identity from spelling or
   claim that either observation authenticates the original source. *)
Definition function_descriptors_match fuel a v :=
  same_field fuel "CFunction" WireField.CFunction.qualified_name "VFunction" WireField.VFunction.qualified_name a v &&
  match field "CFunction" WireField.CFunction.location a,field "VFunction" WireField.VFunction.range v with
  | Some loc,Some r => match field "Range" WireField.Range.begin r with
    | Some begin_loc => WireEquality.equal fuel loc begin_loc
    | None => false end
  | _,_ => false end.
Theorem function_descriptors_exact : forall fuel a v,
  function_descriptors_match fuel a v = true -> exists name loc r,
  field "CFunction" WireField.CFunction.qualified_name a = Some name /\
  field "VFunction" WireField.VFunction.qualified_name v = Some name /\
  field "CFunction" WireField.CFunction.location a = Some loc /\
  field "VFunction" WireField.VFunction.range v = Some r /\
  field "Range" WireField.Range.begin r = Some loc.
Proof.
  intros fuel a v E. unfold function_descriptors_match in E.
  apply andb_true_iff in E as [N L]. unfold same_field in N.
  destruct (field "CFunction" WireField.CFunction.qualified_name a) as [n|] eqn:A; [|discriminate].
  destruct (field "VFunction" WireField.VFunction.qualified_name v) as [m|] eqn:V; [|discriminate].
  apply WireEquality.equal_sound in N. subst m.
  destruct (field "CFunction" WireField.CFunction.location a) as [loc|] eqn:C; [|discriminate].
  destruct (field "VFunction" WireField.VFunction.range v) as [r|] eqn:R; [|discriminate].
  destruct (field "Range" WireField.Range.begin r) as [begin_loc|] eqn:B; [|discriminate].
  apply WireEquality.equal_sound in L. subst begin_loc.
  exists n,loc,r. repeat split; auto.
Qed.
Definition validate_function fuel unit v :=
  fs <- CompilationCoverage.get_list "CTranslationUnit" WireField.CTranslationUnit.functions unit ;;
  a <- CompilationReplay.select (ast_function_match fuel v) fs ;;
  if ast_has_no_refusal a && same_field fuel "CFunction" WireField.CFunction.external_linkage "VFunction" WireField.VFunction.external_linkage a v &&
     (same_field fuel "CFunction" WireField.CFunction.linkage_name "VFunction" WireField.VFunction.linkage_name a v &&
      function_descriptors_match fuel a v) then
    s <- match_signature fuel a v ;; b <- bodies fuel a v ;; Some (a,s,b)
  else None.
Theorem validate_function_exact : forall fuel unit v a s b,
  validate_function fuel unit v = Some (a,s,b) -> exists fs,
  CompilationCoverage.get_list "CTranslationUnit" WireField.CTranslationUnit.functions unit = Some fs /\ In a fs /\ ast_function_match fuel v a = true /\
  ast_has_no_refusal a = true /\ ast_signature fuel a = Some s /\ vir_signature fuel v = Some s /\ bodies fuel a v = Some b.
Proof.
  intros fuel unit v a s b E. unfold validate_function,RefinementWire.bind in E.
  destruct (CompilationCoverage.get_list "CTranslationUnit" WireField.CTranslationUnit.functions unit) as [fs|] eqn:F; [|discriminate].
  destruct (CompilationReplay.select (ast_function_match fuel v) fs) as [x|] eqn:X; [|discriminate].
  destruct (_ && _ && _) eqn:G; [|discriminate]. apply andb_true_iff in G as [G _]. apply andb_true_iff in G as [G _].
  destruct (match_signature fuel x v) as [sig|] eqn:S; [|discriminate].
  destruct (bodies fuel x v) as [body|] eqn:B; [|discriminate]. inversion E; subst.
  apply CompilationReplay.select_sound in X as [I M]. apply match_signature_exact in S as [A V]. exists fs. auto 10.
Qed.
Theorem validate_function_descriptors : forall fuel unit v a s b,
  validate_function fuel unit v = Some (a,s,b) ->
  function_descriptors_match fuel a v = true.
Proof.
  intros fuel unit v a s b E. unfold validate_function,RefinementWire.bind in E.
  destruct (CompilationCoverage.get_list "CTranslationUnit" WireField.CTranslationUnit.functions unit) as [fs|]; [|discriminate].
  destruct (CompilationReplay.select (ast_function_match fuel v) fs) as [x|]; [|discriminate].
  destruct (_ && _ && _) eqn:G; [|discriminate].
  apply andb_true_iff in G as [_ G]. apply andb_true_iff in G as [_ D].
  destruct (match_signature fuel x v) as [sig|]; [|discriminate].
  destruct (bodies fuel x v) as [body|]; [|discriminate].
  inversion E; subst. exact D.
Qed.
Definition check_function fuel unit v := match validate_function fuel unit v with Some _ => true | None => false end.
Definition check_bodies fuel snapshot :=
  match field "Compilation" WireField.Compilation.resolved_ast snapshot,field "Compilation" WireField.Compilation.f_module snapshot with
  | Some ast,Some m => match CompilationCoverage.get_list "VModule" WireField.VModule.functions m with
    | Some fs => forallb (fun f => if CompilationCoverage.local_body f then check_function fuel ast f else true) fs
    | None => false end
  | _,_ => false end.
Theorem checked_body_bound : forall fuel snapshot ast m fs f,
  check_bodies fuel snapshot = true -> field "Compilation" WireField.Compilation.resolved_ast snapshot = Some ast ->
  field "Compilation" WireField.Compilation.f_module snapshot = Some m -> CompilationCoverage.get_list "VModule" WireField.VModule.functions m = Some fs ->
  In f fs -> CompilationCoverage.local_body f = true -> exists a s b, validate_function fuel ast f = Some (a,s,b).
Proof.
  intros fuel snap ast m fs f E A M F InF Local. unfold check_bodies in E.
  rewrite A,M,F in E.
  apply forallb_forall with (x:=f) in E; auto. rewrite Local in E. unfold check_function in E.
  destruct (validate_function fuel ast f) as [[[a s] b]|] eqn:V; [eauto|discriminate].
Qed.
End CompilationResolvedTranslation.
