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
| Parens | Braces | Brackets | Punct (ch : N).
Definition space x := (9 <=? x) && (x <=? 13) || (x =? 32).
Definition digit x := (48 <=? x) && (x <=? 57).
Definition letter x := (65 <=? x) && (x <=? 90) || (97 <=? x) && (x <=? 122) ||
                       (x =? 95) || (x =? 36) || (128 <=? x).
Definition word_char x := letter x || digit x.
Definition matches w s := WireEquality.equal_list N.eqb w (encode_bytes s).
Definition flush word acc := match word with [] => acc | _ => Word (rev word) :: acc end.
Definition push (stack : list N) word acc p := match stack with
  | [] => p :: flush word acc | _ => acc end.
Definition separator word xs := match word,xs with
  | a::_,b::_ => digit a && word_char b | _,_ => false end.

(* Remember the expected closer, so crossed delimiters cannot widen a span.
   Quote escapes and C++ digit separators do not change the nesting depth. *)
Fixpoint scan (xs stack : list N) (quote : N) (escaped : bool) (word : list N) (acc : list part)
    : option (list part) :=
  match xs with
  | [] => match stack,quote with
          | [],0 => Some (rev (flush word acc)) | _,_ => None end
  | x::rest =>
    if negb (quote =? 0) then
      if escaped then scan rest stack quote false [] acc
      else if x =? quote then scan rest stack 0 false [] acc
      else if x =? 10 then None
      else scan rest stack quote (x =? 92) [] acc
    else if word_char x || ((x =? 39) && separator word rest) then
      scan rest stack 0 false (x::word) acc
    else if (x =? 34) || (x =? 39) then
      if (x =? 34) && match word with 82::_ => true | _ => false end then None
      else scan rest stack x false [] (push stack word acc (Punct x))
    else if x =? 40 then scan rest (41::stack) 0 false [] (push stack word acc Parens)
    else if x =? 91 then scan rest (93::stack) 0 false [] (push stack word acc Brackets)
    else if x =? 123 then scan rest (125::stack) 0 false [] (push stack word acc Braces)
    else if (x =? 41) || (x =? 93) || (x =? 125) then
      match stack with
      | close::outer => if x =? close then scan rest outer 0 false [] acc else None
      | [] => None end
    else if space x then scan rest stack 0 false [] (match stack with [] => flush word acc | _ => acc end)
    else scan rest stack 0 false [] (push stack word acc (Punct x))
  end.
Definition parts xs := scan xs [] 0 false [] [].

Inductive role := EmptyRegion | Modifier | Ghost | Contradiction | Contract
                | Law | InlineLaw | InlineBody | ProofBody.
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
Definition classify (xs : list N) : option role :=
  match parts xs with
  | Some [] => match xs with [] => Some EmptyRegion | _ => None end
  | Some [Braces] => Some InlineBody
  | Some (Word w :: rest) =>
    if matches w "verified" || matches w "unsafe" || matches w "pure" then
      if WireEquality.equal_list N.eqb xs w then Some Modifier else None
    else if matches w "ghost" then if statement rest then Some Ghost else None
    else if matches w "contradiction" then
      match rest with
      | [Word n] | [Word n;Parens] => if named n then Some Contradiction else None
      | _ => None end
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

Definition split xs :=
  match parts xs with
  | Some (Word w::rest) =>
      (matches w "cases" || matches w "decompose") && match rev rest with
      | Braces :: _ :: _ =>
          Nat.eqb (List.length (filter (fun t => match t with Braces => true | _ => false end) rest)) 1 &&
          negb (existsb terminated rest)
      | _ => false end
  | _ => false end.
End ErasureGrammar.
