(* SPEC: ERASE-016, WORD-014. Spellings the boundary check reads, by
   computation. Nothing imports this module: a changed scanner is judged by
   the audit here and by tests/formal/erasure.sh on compiled units. *)
From Stdlib Require Import List String Bool Arith NArith.
From CppL Require Import RefinementWire CompilationErasure ErasureGrammar.
Import ListNotations RefinementWire CompilationErasure.
Local Open Scope string_scope.
Local Open Scope list_scope.
Module ErasureSpellings.
Module G := ErasureGrammar.
Definition roles := map (fun text => G.classify (encode_bytes text)).

(* C++ [lex]. A separator keeps a number one word, a character stays one
   after its encoding prefix, and a raw string hides every bracket and quote
   up to its own delimiter. *)
Example literals_in_clauses :
  roles
    ["ensures (result <= 0xFF'FFu)"; "expects (x < 1'000.5'0) ensures (x > .5'0)";
     "expects (c != u8'a') ensures (c != '\'' && c != ')')"; "expects (s != ""a)\"""")";
     "ensures (sizeof(R""(a)b)"") == 4)"; "ensures (s != u8R""x""(}"")"" it's )x"""")"] =
  repeat (Some G.Contract) 6.
Proof. vm_compute. reflexivity. Qed.
Example open_literals :
  roles
    ["ensures (result <= x'FFu)"; "ensures (sizeof(R""(a)b"") == 4)"; "ensures (sizeof(R""x(a)y"") == 4)";
     "ensures (sizeof(R""a b(c)a b"") == 4)"; "ensures (sizeof(fooR""(a"")"") == 4)"; "expects (c != 'a)"] =
  repeat None 6.
Proof. vm_compute. reflexivity. Qed.

(* GRAMMAR 5. A claim cites its evidence by a name or a qualified name. *)
Example claim_forms :
  roles
    ["contradiction lemma"; "contradiction lemma(x, y)"; "contradiction first::lemma(x)";
     "contradiction first :: inner::lemma"] =
  repeat (Some G.Contradiction) 4.
Proof. vm_compute. reflexivity. Qed.
Example no_claims :
  roles
    ["contradiction first::"; "contradiction first::(x)"; "contradiction first: :lemma"; "contradiction first:lemma";
     "contradiction first lemma"; "contradiction first::lemma(x)(y)"; "contradiction first::lemma = x";
     "contradiction first::1x"] =
  repeat None 8.
Proof. vm_compute. reflexivity. Qed.

(* WORD-014. A contextual word before `::` begins a C++ qualified name, and
   no construct: not a claim, a split, a ghost, a Law or a specifier. *)
Example words_before_a_scope :
  roles ["contradiction::lemma(x)"; "contradiction ::lemma"; "ghost::T g;"; "ghost ::T g;"; "law::p(x) proves (true);";
         "proof::p() proves (true) {}"; "expects::p(x)"] =
  repeat None 7.
Proof. vm_compute. reflexivity. Qed.
Example split_forms :
  map (fun text => G.split (encode_bytes text))
    ["cases mode { Mode::idle => {} }"; "decompose ns::pair(x) { components(a, b) => {} }";
     "cases::mode{ 1 }"; "decompose ::pair { components(a, b) => {} }"] =
  [true; true; false; false].
Proof. vm_compute. reflexivity. Qed.
(* The word alone is the proposed span, of a unit without directive lines or
   of one whose second line is a directive. *)
Definition erases_word directives text :=
  classified (Plan [Span 0 4] directives []) (encode_bytes text).
Example modifiers :
  map (erases_word [])
    ["pure inner g();"; "pure int ::g();"; "pure::inner g();"; "pure ::inner g();"; "pure
  ::inner g();"] =
  [true; true; false; false; false].
Proof. vm_compute. reflexivity. Qed.
Example modifiers_past_a_directive :
  map (erases_word [Span 5 10])
    ["pure
#pragma x
inner g();"; "pure
#pragma x
::inner g();"] =
  [true; false].
Proof. vm_compute. reflexivity. Qed.
End ErasureSpellings.
