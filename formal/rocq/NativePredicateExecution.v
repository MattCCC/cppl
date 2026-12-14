(* Actual loop/control fragment of kernel/src/proposition.cpp::predicate.
   The fused loop test models get_if<Prim> followed by the break when op or
   arity differs. All these tests are pure on a live, structurally represented
   Term. Source admission is exact; the representation of Term's vector and
   variant must be established by the caller's source proof. *)
From Stdlib Require Import List String Bool ZArith.
From CppL Require Import Syntax NativeExecution NativeBoxSource.
Import ListNotations.
Local Open Scope string_scope.

Definition negated_child (t : term) : option term :=
  match t with Prim ONot _ _ [c] => Some c | _ => None end.
Definition predicate_state := (term * bool)%type.
Definition predicate_condition : computation predicate_state bool := fun s =>
  Returned s (match negated_child (fst s) with Some _ => true | None => false end).
Definition predicate_body : computation predicate_state unit := fun s =>
  match negated_child (fst s) with
  | Some t => Returned (t,negb (snd s)) tt
  | None => Undefined
  end.
Lemma strip_not_stop : forall t p, negated_child t = None -> strip_not t p = (t,p).
Proof.
  intros [i|w s v|d ts|o w s ts|D i u|D u x|F b|o T ts] p E;
    try reflexivity.
  destruct o; try reflexivity. destruct ts as [|a [|b rest]]; try reflexivity. discriminate.
Qed.
Lemma strip_not_step : forall t p u, negated_child t = Some u ->
  strip_not t p = strip_not u (negb p).
Proof.
  intros [i|w s n|d ts|o w s ts|D i u|D u x|F b|o T ts] p v E;
    try discriminate.
  destruct o; try discriminate. destruct ts as [|a [|b rest]]; try discriminate.
  inversion E; subst. reflexivity.
Qed.
Theorem predicate_loop_sound : forall s t,
  while_returns predicate_condition predicate_body s t ->
  t = strip_not (fst s) (snd s).
Proof.
  intros s t E. induction E as [s t C|s t u v C B E IH].
  - destruct s as [x p]. unfold predicate_condition in C. simpl in C.
    destruct (negated_child x) eqn:N; [discriminate|]. inversion C; subst t.
    simpl. symmetry. now apply strip_not_stop.
  - destruct s as [x p]. unfold predicate_condition in C. simpl in C.
    destruct (negated_child x) as [y|] eqn:N; [|discriminate]. inversion C; subst t.
    unfold predicate_body in B. simpl in B. rewrite N in B. inversion B; subst u.
    simpl in IH. simpl. rewrite (strip_not_step x p y N). exact IH.
Qed.
Theorem predicate_loop_complete : forall t p,
  while_returns predicate_condition predicate_body (t,p) (strip_not t p).
Proof.
  induction t using term_ind'; intros p; try (apply WhileStop; reflexivity).
  destruct o; try (apply WhileStop; reflexivity).
  destruct ts as [|a [|b rest]]; try (apply WhileStop; reflexivity).
  inversion H as [|x xs Ha Hrest]; subst.
  eapply WhileStep with (t := (Prim ONot w s [a],p)) (u := (a,negb p));
    [reflexivity|reflexivity|exact (Ha (negb p))].
Qed.

(* The C++ tail turns eq/ne into a proposition with the inverted polarity
   for ne, and otherwise tests the boolean value. *)
Definition predicate_tail (s : predicate_state) : prop :=
  let (t,p) := s in
  match t with
  | Prim OEq w sign [a;b] =>
      if p then PEq (TInt w sign) a b else PEq u1 (Prim OEq w sign [a;b]) (Lit 1 false 0%Z)
  | Prim ONe w sign [a;b] =>
      if negb p then PEq (TInt w sign) a b else PEq u1 (Prim OEq w sign [a;b]) (Lit 1 false 0%Z)
  | _ => PEq u1 t (Lit 1 false (if p then 1 else 0)%Z)
  end.
Lemma predicate_tail_refines : forall t p,
  predicate_tail (strip_not t p) = pred t p.
Proof. reflexivity. Qed.

Definition predicate_source : list string := [
 "Proposition predicate(const Term& condition, bool positive) {";
 "    const Term* term = &condition;";
 "    while (const auto* primitive = std::get_if<Prim>(&term->node)) {";
 "        if (primitive->op != PrimOp::Not || primitive->arguments.size() != 1)";
 "            break;";
 "        positive = !positive;";
 "        term = &primitive->arguments[0];";
 "    }";
 "    if (const auto* primitive = std::get_if<Prim>(&term->node);";
 "        primitive != nullptr && primitive->arguments.size() == 2 &&";
 "        (primitive->op == PrimOp::Equal || primitive->op == PrimOp::NotEqual)) {";
 "        if (primitive->op == PrimOp::NotEqual)";
 "            positive = !positive;";
 "        if (positive) {";
 "            return Proposition::equality(Type{primitive->type}, primitive->arguments[0], primitive->arguments[1]);";
 "        }";
 "        return Proposition::equality(Type{kBoolean},";
 "                                     Term::primitive(PrimOp::Equal, primitive->type, primitive->arguments),";
 "                                     Term::literal(kBoolean, 0));";
 "    }";
 "    return Proposition::equality(Type{kBoolean}, *term, Term::literal(kBoolean, positive ? 1 : 0));";
 "}"].
Inductive predicate_runs (source : list string) (t : term) (p : bool) : prop -> Prop :=
| PredicateReturn : forall state, lines_eqb source predicate_source = true ->
    while_returns predicate_condition predicate_body (t,p) state ->
    predicate_runs source t p (predicate_tail state).
Theorem predicate_source_refines : forall source t p Q,
  predicate_runs source t p Q -> source = predicate_source /\ Q = pred t p.
Proof.
  intros source t p Q E. inversion E as [state S R]; subst.
  split; [now apply lines_eqb_exact|]. apply predicate_loop_sound in R. simpl in R. subst state.
  apply predicate_tail_refines.
Qed.
Theorem predicate_source_total : forall source t p,
  lines_eqb source predicate_source = true -> predicate_runs source t p (pred t p).
Proof.
  intros source t p E. rewrite <- predicate_tail_refines.
  apply PredicateReturn; [exact E|apply predicate_loop_complete].
Qed.
