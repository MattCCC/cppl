(* Actual declaration-order source fragments; the recursive layout model
   uses these tags. Exact source equality is a syntax check, not a proof of
   std::variant's implementation or defaulted special member semantics. *)
From Stdlib Require Import List String Bool.
From CppL Require Import NativeBoxSource NativeRecursiveValue.
Import ListNotations.
Local Open Scope string_scope.
Definition type_variant_source : list string := [
  "    std::variant<IntType, ValueType, IndexedType, FloatType> node;"
].

Definition term_variant_source : list string := [
  "    std::variant<Var, Literal, Call, Prim, Projection, Element, FloatLiteral, FloatPrim> node;"
].

Definition prop_variant_source : list string := [
  "    std::variant<Eq, Forall, Implies, And, Or, Falsity, Exists> node;"
].

Definition certificate_variant_source : list string := [
  "    std::variant<FarkasSum, IntegerSplit, DisjunctionCases> node;"
].

Definition evidence_variant_source : list string := [
  "    std::variant<Reflexivity, ForallIntroduction, ForallElimination, Hypothesis, ImplicationIntroduction,";
  "                 ImplicationElimination, EqualityElimination, ConditionalElimination, LinearArithmetic,";
  "                 ConjunctionIntroduction, ConjunctionElimination, DisjunctionIntroduction, DisjunctionElimination,";
  "                 FalsityElimination, UnsignedInduction, ExistentialIntroduction, ExistentialElimination, FloatFact,";
  "                 IntFact>";
  "        node;"
].

Definition declaration_sources := [type_variant_source; term_variant_source; prop_variant_source;
  certificate_variant_source; evidence_variant_source].
Fixpoint declarations_match (actual expected : list (list string)) : bool :=
  match actual,expected with
  | [],[] => true | a::xs,b::ys => lines_eqb a b && declarations_match xs ys
  | _,_ => false end.
Theorem declarations_match_exact : forall actual expected,
  declarations_match actual expected = true -> actual = expected.
Proof.
  induction actual as [|a xs IH]; intros [|b ys] E; cbn [declarations_match] in E; try discriminate.
  - reflexivity.
  - apply andb_true_iff in E as [A B]. apply lines_eqb_exact in A. apply IH in B. now subst.
Qed.
