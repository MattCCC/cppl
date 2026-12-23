(* SPEC: ERASE-004, ERASE-010 to ERASE-012, ERASE-016 to ERASE-018.
   M6 records the recognizer's source spans and the file selected for
   compilation. No replacement text is an input to this checker. Token
   classification, lookup and the provenance of the two texts
   remain observations of the compiler. *)
From Stdlib Require Import List String Bool Arith NArith.
From CppL Require Import RefinementWire CompilationErasure.
From CppL Require Import ErasureGrammar.
Import ListNotations RefinementWire CompilationErasure.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Notation "x <- a ;; b" := (bind a (fun x => b))
  (at level 100, a at next level, right associativity).
Module ErasureUnit.

Definition enclosed s t :=
  (start s <=? start t) && (0 <? size t) && within (finish s) t.
Definition tokens s d :=
  ts <- list_of decode_span d ;;
  if ordered_from (start s) ts && forallb (enclosed s) ts then Some ts else None.

(* Reconstruct token spelling from source bytes. Adjacent tokens stay
   adjacent. Trivia between tokens is represented by one space. *)
Fixpoint spell_from xs prev ts : list byte :=
  match ts with
  | [] => []
  | t::rest =>
    (if Nat.eqb prev (start t) then [] else [32%N]) ++
    original_chunk xs t ++ spell_from xs (finish t) rest
  end.
Definition spell xs ts := match ts with
  | [] => [] | t::_ => spell_from xs (start t) ts end.
Definition nonempty {A} (xs : list A) := match xs with [] => false | _ => true end.
Definition literal := encode_bytes.

(* A runtime test records where the refinement type it resolves to is
   declared. Two scopes may each declare the same name. *)
Inductive recipe :=
| Alias (name indices base predicate : list byte)
| Validate (name : list byte) (declared : nat)
| Carrier (name : list byte) (arity : nat)
| Split.

Definition validation_name xs s ts :=
  match ts with
  | [kw;lt;name;gt] =>
      if Nat.eqb (start kw) (start s) && Nat.eqb (finish gt) (finish s) &&
         byte_equal (original_chunk xs kw) (literal "validate") &&
         byte_equal (original_chunk xs lt) (literal "<") &&
         byte_equal (original_chunk xs gt) (literal ">")
      then Some (original_chunk xs name) else None
  | _ => None end.

(* Count top-level arguments independently. Commas and shifts inside
   parenthesized expressions never separate template arguments. *)
Fixpoint count_indices xs ts (closing : list (list byte)) angles count seen : option nat :=
  match ts with
  | [] => None
  | t::rest =>
    let b := original_chunk xs t in
    let matches s := byte_equal b (literal s) in
    let push close := count_indices xs rest (literal close :: closing) angles count true in
    if matches "(" then push ")" else if matches "[" then push "]" else if matches "{" then push "}" else
    match closing with
    | close::outer =>
      if byte_equal b close then count_indices xs rest outer angles count true
      else if matches ")" || matches "]" || matches "}" then None
      else count_indices xs rest closing angles count true
    | [] =>
      if matches ")" || matches "]" || matches "}" then None
      else if matches "<" then
        if angles <? 32 then count_indices xs rest [] (S angles) count true else None
      else if matches ">" || matches ">>" then
        match angles with
        | 0 => if seen && negb (nonempty rest) && matches ">" then Some (S count) else None
        | S n => if matches ">" then count_indices xs rest [] n count true
                 else match n with
                      | 0 => None
                      | S m => count_indices xs rest [] m count true end
        end
      else if matches "," && Nat.eqb angles 0 then
        if seen && (count <? 31) then count_indices xs rest [] 0 (S count) false else None
      else count_indices xs rest [] angles count true
    end
  end.
Fixpoint before_indices xs ts arity : option (list span) :=
  match ts with
  | [] => None
  | t::rest =>
    if byte_equal (original_chunk xs t) (literal "<") then
      n <- count_indices xs rest [] 0 0 false ;;
      if Nat.eqb n arity then Some [] else None
    else option_map (cons t) (before_indices xs rest arity)
  end.
Definition carrier_name xs ts arity :=
  prefix <- before_indices xs ts arity ;;
  match prefix with
  | [] => None
  | t::rest =>
    if byte_equal (original_chunk xs t) (literal "const")
    then if nonempty rest then Some (literal "const " ++ spell xs rest) else None
    else Some (spell xs prefix)
  end.

(* Every non-trivia byte must be accounted for. A sorted subsequence
   of predicate tokens could otherwise drop a conjunct, with a matching
   edit to the generated helper. Check the delimiters left by the fields. *)
Definition outside_tokens xs ds s ts :=
  filter (fun x => negb (ErasureGrammar.space x))
    (erase_segment ts [] (start s) (syntax_bytes xs ds s)).
Definition covers xs ds s ts := byte_equal (outside_tokens xs ds s ts) [].
Definition alias_syntax xs ds s name indices base predicate :=
  let rest := outside_tokens xs ds s (name :: indices ++ base ++ predicate) in
  byte_equal rest (literal (if nonempty indices then "type()=where();" else "type=where();")) &&
  match ErasureGrammar.parts (syntax_bytes xs ds s) with
  | Some (ErasureGrammar.Word kw::ErasureGrammar.Word n::tail) =>
    byte_equal kw (literal "type") && byte_equal n (original_chunk xs name) &&
    match rev tail with
    | ErasureGrammar.Punct 59%N :: ErasureGrammar.Parens :: ErasureGrammar.Word w :: _ =>
      byte_equal w (literal "where")
    | _ => false end
  | _ => false end.
Definition decode_recipe xs ds d : option (span * recipe) :=
  match d with
  | DRecord "Alias" [whole;name;indices;base;predicate] =>
    s <- decode_span whole ;; n <- decode_span name ;; is_ <- tokens s indices ;;
    bs <- tokens s base ;; ps <- tokens s predicate ;;
    if within (List.length xs) s && enclosed s n && nonempty bs && nonempty ps &&
       ordered_from (start s) (n :: is_ ++ bs ++ ps) && alias_syntax xs ds s n is_ bs ps
    then Some (s, Alias (original_chunk xs n) (spell xs is_) (spell xs bs) (spell xs ps))
    else None
  | DRecord "Validate" [whole;fields;declared] =>
    s <- decode_span whole ;; ts <- tokens s fields ;; at_ <- natural declared ;;
    if within (List.length xs) s && covers xs ds s ts then
      name <- validation_name xs s ts ;; Some (s, Validate name at_)
    else None
  | DRecord "Carrier" [whole;fields;arity] =>
    s <- decode_span whole ;; ts <- tokens s fields ;; n <- natural arity ;;
    if within (List.length xs) s && (0 <? n) && (n <=? 32) && covers xs ds s ts then
      name <- carrier_name xs ts n ;; Some (s, Carrier name n)
    else None
  | DRecord "Split" [whole] =>
    s <- decode_span whole ;;
    if within (List.length xs) s && ErasureGrammar.split (syntax_bytes xs ds s)
    then Some (s, Split) else None
  | _ => None end.

Definition validator name := literal "__cppl_v_" ++ name.
(* A declaration provides its validator exactly when a test records it. The
   test's name must be the one declared there, without indices. *)
Definition needs_validator (rs : list (span * recipe)) (at_ : nat) := existsb (fun pair =>
  match snd pair with Validate _ declared => Nat.eqb declared at_ | _ => false end) rs.
Definition declared_at (at_ : nat) (r : span * recipe) := Nat.eqb (start (fst r)) at_.
Definition has_validator (rs : list (span * recipe)) (name : list byte) at_ :=
  match filter (declared_at at_) rs with
  | [(_,Alias n [] _ _)] => byte_equal n name | _ => false end.
Definition alias_text rs at_ name indices base predicate :=
  (if nonempty indices then literal "template <" ++ indices ++ literal "> " else []) ++
  literal "using " ++ name ++ literal " = " ++ base ++ literal ";" ++
  if needs_validator rs at_ then
    literal " [[maybe_unused]] static inline bool " ++ validator name ++
    literal "(" ++ base ++ literal " self) { return static_cast<bool>(" ++
    predicate ++ literal "); }"
  else [].

(* Reinsert directive lines and pad the final column. A lowering that is
   too wide for the following text is refused by the common transform. *)
Fixpoint line_suffix xs ds pos written : list byte :=
  match written with
  | [] => []
  | x::rest =>
    (if N.eqb x 10%N then
       10%N :: match find (fun d => Nat.eqb (start d) (S pos)) ds with
               | Some d => original_chunk xs d | None => [] end
     else []) ++ line_suffix xs ds (S pos) rest
  end.
Definition place_text xs ds s text :=
  let written := original_chunk xs s in
  let body := text ++ line_suffix xs (directives_within ds s) (start s) written in
  body ++ repeat 32%N (column_from 0 written - column_from 0 body).

Definition lower xs ds rs (r : span * recipe) : option lowering :=
  let s := fst r in
  let placed text := Some (Lowering s (place_text xs ds s text)) in
  match snd r with
  | Alias name indices base predicate => placed (alias_text rs (start s) name indices base predicate)
  | Validate name at_ => if has_validator rs name at_ then placed (validator name) else None
  | Carrier name n =>
    placed (name ++ literal "<" ++ literal "0" ++ List.concat (repeat (literal ", 0") (Nat.pred n)) ++ literal ">")
  | Split =>
    let written := original_chunk xs s in
    let final := last written 0%N in
    if (0 <? size s) && negb (in_spans ds (Nat.pred (finish s))) &&
       negb (N.eqb final 10%N || N.eqb final 13%N) then
      Some (Lowering s (erase_segment [s] ds (start s) (removelast written) ++ [59%N]))
    else None
  end.

Fixpoint lower_all xs ds rs remaining :=
  match remaining with
  | [] => Some []
  | r::rest => l <- lower xs ds rs r ;; ls <- lower_all xs ds rs rest ;; Some (l::ls)
  end.

Definition assemble xs (ys : list byte) es ds rs :=
  ls <- lower_all xs ds rs rs ;;
  Some (xs,ys,Plan es ds ls,rs).

Definition inputs path file original actual proofs directives recipes :=
  name <- raw_bytes file ;; xs <- raw_bytes original ;; ys <- raw_bytes actual ;;
  es <- list_of decode_span proofs ;; ds <- list_of decode_span directives ;;
  if nonempty name && byte_equal name (encode_bytes path) &&
     forallb (within (List.length xs)) ds && ordered_from 0 ds then
    rs <- list_of (decode_recipe xs ds) recipes ;;
    Some (xs,ys,es,ds,rs)
  else None.

(* Version 2 records the declaration of each test. *)
Definition read_unit path d :=
  match d with
  | DRecord "ErasureUnit" [DNat 2%N;file;original;actual;proofs;directives;recipes] =>
    inputs path file original actual proofs directives recipes
  | _ => None end.

Definition decode_unit path d :=
  match read_unit path d with
  | Some (xs,ys,es,ds,rs) => assemble xs ys es ds rs
  | None => None end.

Definition check_unit path d :=
  match decode_unit path d with
  | Some (xs,ys,p,_) => checked_source p xs ys
  | None => false end.
End ErasureUnit.
