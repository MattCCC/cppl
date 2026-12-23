(* SPEC: ERASE-003, ERASE-011, ERASE-016. Read only the boundaries of
   proposed C++L constructs. Ordinary C++ expressions inside balanced
   groups remain opaque. The scanner consumes preprocessed bytes, with
   directive lines masked separately, never a producer's list of keywords. *)
From Stdlib Require Import List String Bool NArith.
From CppL Require Import RefinementWire RefinementWireEquality.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope N_scope.
Module ErasureGrammar.

Inductive part :=
| Word (spelling : list N)
| Parens | Braces | Brackets | Scope | Punct (ch : N).
Definition space x := (9 <=? x) && (x <=? 13) || (x =? 32).
Definition digit x := (48 <=? x) && (x <=? 57).
Definition letter x := (65 <=? x) && (x <=? 90) || (97 <=? x) && (x <=? 122) ||
                       (x =? 95) || (x =? 36) || (128 <=? x).
Definition word_char x := letter x || digit x.
Definition matches w s := WireEquality.equal_list N.eqb w (encode_bytes s).
Definition flush word acc := match word with [] => acc | _ => Word (rev word) :: acc end.
Definition push (stack : list N) word acc p := match stack with
  | [] => p :: flush word acc | _ => acc end.
(* A word is read back to front. One that starts with a digit is a C++
   preprocessing number, and takes `.` and a digit separator into it:
   `0xFF'FF` is one, `u8'a'` is a character. *)
Definition numeric word := digit (last word 0).
Definition continues word x rest :=
  word_char x || numeric word && ((x =? 46) || (x =? 39) && match rest with y::_ => word_char y | [] => false end).

(* Where a scan stands: in code, in a string or character literal that ends
   at [quote], just past a `\` there, or in a raw string literal: in the
   delimiter before its `(`, in its text, or in what ends it. *)
Inductive mode := Code | Quoted (quote : N) | Escaped (quote : N) | RawOpen | RawText | RawClose.
Definition raw_prefix word := existsb (matches (rev word)) ["R"; "u8R"; "uR"; "UR"; "LR"].
Definition delimiter_char x := negb (space x || (x =? 40) || (x =? 41) || (x =? 92)).
Definition raw_end delimiter xs :=
  let close := delimiter ++ [34] in WireEquality.equal_list N.eqb (firstn (List.length close) xs) close.

(* Remember the expected closer, so crossed delimiters cannot widen a span.
   What a literal holds does not change the nesting depth. A raw string ends
   only at a `)` before its own delimiter and a quote. `::` is one token, as
   in C++. Two colons apart are not. *)
Fixpoint scan (xs stack : list N) (at_ : mode) (word : list N) (acc : list part) : option (list part) :=
  match xs with
  | [] => match stack,at_ with
          | [],Code => Some (rev (flush word acc)) | _,_ => None end
  | x::rest =>
    match at_ with
    | Escaped quote => scan rest stack (Quoted quote) [] acc
    | Quoted quote =>
      if x =? quote then scan rest stack Code [] acc
      else if x =? 10 then None
      else scan rest stack (if x =? 92 then Escaped quote else Quoted quote) [] acc
    | RawOpen =>
      if x =? 40 then scan rest stack RawText (rev word) acc
      else if delimiter_char x && Nat.ltb (List.length word) 16 then scan rest stack RawOpen (x::word) acc
      else None
    | RawText => scan rest stack (if (x =? 41) && raw_end word rest then RawClose else RawText) word acc
    | RawClose => match word with
                  | [] => scan rest stack Code [] acc
                  | _::remaining => scan rest stack RawClose remaining acc end
    | Code =>
      if continues word x rest then scan rest stack Code (x::word) acc
      else if (x =? 34) || (x =? 39) then
        scan rest stack (if (x =? 34) && raw_prefix word then RawOpen else Quoted x) []
             (push stack word acc (Punct x))
      else if x =? 40 then scan rest (41::stack) Code [] (push stack word acc Parens)
      else if x =? 91 then scan rest (93::stack) Code [] (push stack word acc Brackets)
      else if x =? 123 then scan rest (125::stack) Code [] (push stack word acc Braces)
      else if (x =? 41) || (x =? 93) || (x =? 125) then
        match stack with
        | close::outer => if x =? close then scan rest outer Code [] acc else None
        | [] => None end
      else if space x then scan rest stack Code [] (match stack with [] => flush word acc | _ => acc end)
      else match rest with
        | y::after => if (x =? 58) && (y =? 58) then scan after stack Code [] (push stack word acc Scope)
                      else scan rest stack Code [] (push stack word acc (Punct x))
        | [] => scan rest stack Code [] (push stack word acc (Punct x)) end
    end
  end.
Definition parts xs := scan xs [] Code [] [].

Inductive role := EmptyRegion | Modifier | Ghost | Contradiction | Contract
                | Law | InlineLaw | InlineBody | ProofBody | Mathematical.
Definition named w := match w with x::_ => letter x | [] => false end.
(* CONTRACT-024. A Law writes any number of `expects` clauses before its
   one `proves`. *)
Fixpoint final_proves xs := match xs with
  | Word w :: Parens :: rest => if matches w "expects" then final_proves rest else xs
  | _ => xs end.
Definition law_tail trusted xs :=
  match final_proves xs with
  | [Word w; Parens; Punct 59] => if matches w "proves" then Some Law else None
  | [Word w; Parens] => if negb trusted && matches w "proves" then Some InlineLaw else None
  | _ => None end.
(* A further `expects` clause before `proves` leaves the role of a Law
   unchanged, so a Law of several `expects` clauses erases as one of a single
   clause does. *)
Lemma law_tail_expects : forall trusted rest,
  law_tail trusted (Word (encode_bytes "expects") :: Parens :: rest) = law_tail trusted rest.
Proof. reflexivity. Qed.
Lemma law_tail_repeated_expects : forall trusted rest,
  law_tail trusted (Word (encode_bytes "expects") :: Parens :: Word (encode_bytes "expects") :: Parens :: rest) =
  law_tail trusted (Word (encode_bytes "expects") :: Parens :: rest).
Proof. intros. rewrite !law_tail_expects. reflexivity. Qed.
(* The role of a Law is decided by its tail after every `expects` clause:
   `expects` written n times before it leaves the role unchanged. *)
Theorem law_tail_premises : forall trusted n rest,
  law_tail trusted (List.concat (List.repeat [Word (encode_bytes "expects"); Parens] n) ++ rest) = law_tail trusted rest.
Proof.
  intros trusted n rest. induction n as [|n IH]; [reflexivity|].
  cbn [List.repeat List.concat app]. rewrite law_tail_expects. exact IH.
Qed.
Fixpoint clauses xs :=
  match xs with
  | [] => true
  | Word w :: Parens :: rest =>
    (matches w "expects" || matches w "ensures" || matches w "invariant" || matches w "decreases") &&
    clauses rest
  | _ => false end.
Definition terminated x := match x with Punct 59 => true | _ => false end.
(* GHOST-001. A declaration requires a type and another identifier
   before its initializer. In particular an assignment to an ordinary
   C++ name cannot supply the missing declarator. *)
Fixpoint has_declarator xs :=
  match xs with
  | [] | Punct 61 :: _ | Parens :: _ | Braces :: _ => false
  | Word w :: rest => named w || has_declarator rest
  | _ :: rest => has_declarator rest
  end.
Definition ghost_head xs :=
  match xs with
  | Word w :: rest | Punct 64 :: Word w :: rest => named w && has_declarator rest
  | _ => false end.
Definition statement xs :=
  ghost_head xs &&
  match rev xs with
  | Punct 59 :: _ :: _ => Nat.eqb (List.length (filter terminated xs)) 1
  | _ => false end.
(* GRAMMAR 5 `evidence-reference`: names joined by `::`, then one argument
   list or none. A leading `::` would make the word before it the first
   component of a C++ qualified name (WORD-014). *)
Fixpoint evidence_reference xs :=
  match xs with
  | Word n :: rest => named n && match rest with
      | [] | [Parens] => true
      | Scope :: more => evidence_reference more
      | _ => false end
  | _ => false end.
Definition classify (xs : list N) : option role :=
  match parts xs with
  | Some [] => match xs with [] => Some EmptyRegion | _ => None end
  | Some [Braces] => Some InlineBody
  | Some (Word w :: rest) =>
    if matches w "verified" || matches w "unsafe" || matches w "pure" then
      if WireEquality.equal_list N.eqb xs w then Some Modifier else None
    else if matches w "ghost" then if statement rest then Some Ghost else None
    else if matches w "contradiction" then if evidence_reference rest then Some Contradiction else None
    else if matches w "law" then
      match rest with Word n::Parens::tail => if named n then law_tail false tail else None | _ => None end
    else if matches w "trusted" then
      match rest with Word l::Word n::Parens::tail =>
        if matches l "law" && named n then law_tail true tail else None | _ => None end
    else if matches w "proof" then
      match rest with [Word n;Parens;Word p;Parens;Braces] =>
        if named n && matches p "proves" then Some ProofBody else None | _ => None end
    else if clauses (Word w::rest) then Some Contract else None
  | _ => None end.

(* CONTRACT-024 by computation: repeated `expects` clauses before the one
   `proves`, in every Law form; none after it, and none without it. *)
Example repeated_premises_law :
  classify (encode_bytes "law l(int a) expects (a > 0) expects (a < 9) proves (a != 0);") = Some Law.
Proof. vm_compute. reflexivity. Qed.
Example repeated_premises_inline :
  classify (encode_bytes "law l(int a) expects (a > 0) expects (a < 9) proves (a != 0)") = Some InlineLaw.
Proof. vm_compute. reflexivity. Qed.
Example repeated_premises_trusted :
  classify (encode_bytes "trusted law l(int a) expects (a > 0) expects (a < 9) proves (a != 0);") = Some Law.
Proof. vm_compute. reflexivity. Qed.
Example premise_after_conclusion :
  classify (encode_bytes "law l(int a) expects (a > 0) proves (a != 0) expects (a < 9);") = None.
Proof. vm_compute. reflexivity. Qed.
Example premises_without_conclusion :
  classify (encode_bytes "law l(int a) expects (a > 0) expects (a < 9);") = None.
Proof. vm_compute. reflexivity. Qed.
(* A function contract was already free to repeat its clauses. *)
Example repeated_contract_clauses :
  classify (encode_bytes "expects (a >= 0) expects (b > 0) ensures (result >= a) ensures (result >= b)") = Some Contract.
Proof. vm_compute. reflexivity. Qed.
(* The canonical connectives, member access and a match arm stand inside a
   clause's parentheses, and every `let` form inside a body's braces: both
   are opaque groups, so the erased region keeps its role. *)
Example connectives_in_clauses :
  classify (encode_bytes "expects (p != nullptr ==> p->ready) ensures (result <==> (a ==> b))") = Some Contract.
Proof. vm_compute. reflexivity. Qed.
Example let_forms_in_body :
  classify (encode_bytes "{ let s : @Z = a + b; let h = prior(); let k : s == a + b = { refl; } let j : a < c = h; exact j; }") =
  Some InlineBody.
Proof. vm_compute. reflexivity. Qed.

(* GRAMMAR 3.1 `declaration`. Math mode replaces one whole mathematical
   declaration of the written unit at a time. Only the productions'
   boundaries are read: types, binders, expressions and proof bodies stay
   opaque, and the region starts at the declaration's first byte and ends
   at its final `;` or `}`. *)
Definition single_end xs :=
  match rev xs with
  | Punct 59 :: _ :: _ => Nat.eqb (List.length (filter terminated xs)) 1
  | _ => false end.
(* `type "=" expr ";"`: a type before the first `=` and one terminator. *)
Fixpoint typed_value (seen : bool) xs :=
  match xs with
  | Punct 61 :: rest => seen && single_end rest
  | x :: rest => negb (terminated x) && typed_value true rest
  | [] => false end.
Definition declaration_end x := (x =? 59) || (x =? 125).
Definition mathematical (xs : list N) : option role :=
  if negb (declaration_end (last xs 0)) then None else
  match xs, parts xs with
  | 64 :: x :: _, Some (Punct 64 :: Word k :: Word n :: rest) =>
    if negb (letter x && named n) then None
    else if matches k "def" || matches k "lift" then
      match rest with
      | Parens :: Punct 58 :: tail => if typed_value false tail then Some Mathematical else None
      | _ => None end
    else if matches k "quotient" then
      match rest with
      | Parens :: Punct 61 :: tail => if single_end tail then Some Mathematical else None
      | _ => None end
    else if matches k "structure" then
      match rest with [Parens; Braces] => Some Mathematical | _ => None end
    else if matches k "inductive" then
      match rest with [Braces] => Some Mathematical | _ => None end
    else None
  | x :: _, Some (Word w :: Word n :: Parens :: tail) =>
    if letter x && matches w "law" && named n then
      match final_proves tail with
      | [Word p; Parens; Punct 59] | [Word p; Parens; Braces] =>
        if matches p "proves" then Some Mathematical else None
      | _ => None end
    else None
  | _, _ => None end.

(* Every production, a Law with several `expects` clauses and a body of
   `let` forms among them. *)
Example mathematical_inductive :
  mathematical (encode_bytes "@inductive Count {
    Zero;
    Succ(Count);
}") = Some Mathematical.
Proof. vm_compute. reflexivity. Qed.
Example mathematical_definition :
  mathematical (encode_bytes "@def twice(@N n) : @N = n + n;") = Some Mathematical.
Proof. vm_compute. reflexivity. Qed.
Example mathematical_structure :
  mathematical (encode_bytes "@structure Pair(@Type T) { T first; T second; }") = Some Mathematical.
Proof. vm_compute. reflexivity. Qed.
Example mathematical_quotient :
  mathematical (encode_bytes "@quotient Same(@Z a, @Z b) = a == b;") = Some Mathematical.
Proof. vm_compute. reflexivity. Qed.
Example mathematical_lift :
  mathematical (encode_bytes "@lift negate(Same x) : Same = -x;") = Some Mathematical.
Proof. vm_compute. reflexivity. Qed.
Example mathematical_law :
  mathematical (encode_bytes "law named(@Type T, T a, T b) expects (h : a == b) expects (b == a)
    proves (a == b) { let s : T = a; let k : s == a = { } exact h; }") = Some Mathematical.
Proof. vm_compute. reflexivity. Qed.
(* A region that reaches into ordinary C++ beside the declaration, or
   starts inside a word, is no declaration. *)
Example mathematical_runtime_after_definition :
  mathematical (encode_bytes "@def one() : @N = 1; int x = 2;") = None.
Proof. vm_compute. reflexivity. Qed.
Example mathematical_runtime_after_inductive :
  mathematical (encode_bytes "@inductive Unit { Only; } int x;") = None.
Proof. vm_compute. reflexivity. Qed.
Example mathematical_runtime_after_law :
  mathematical (encode_bytes "law p() proves (true); int x;") = None.
Proof. vm_compute. reflexivity. Qed.
Example mathematical_runtime_before :
  mathematical (encode_bytes "int x; @def one() : @N = 1;") = None.
Proof. vm_compute. reflexivity. Qed.
Example mathematical_leading_space :
  mathematical (encode_bytes " @def one() : @N = 1;") = None.
Proof. vm_compute. reflexivity. Qed.

(* A word before `::` begins no split (WORD-014). *)
Definition split xs :=
  match parts xs with
  | Some (Word _::Scope::_) => false
  | Some (Word w::rest) =>
      (matches w "cases" || matches w "decompose") && match rev rest with
      | Braces :: _ :: _ =>
          Nat.eqb (List.length (filter (fun t => match t with Braces => true | _ => false end) rest)) 1 &&
          negb (existsb terminated rest)
      | _ => false end
  | _ => false end.
End ErasureGrammar.
