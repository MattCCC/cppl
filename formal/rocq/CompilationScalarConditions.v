(* Symbolic definedness for the admitted scalar fragment. The output is the
   existing kernel term/proposition language; the operational meaning remains
   the checked machine arithmetic model. Every short-circuit branch has its
   own guard. Refuse operations without a corresponding core expression. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Semantics MachineDefined CoreMachineOperations NativeArithmeticExecution NativeClangExpressions
  NativeExpressionObligations CompilationVirScalar.
Import ListNotations ArithmeticExecution ClangExpressionLowering.
Local Open Scope Z_scope.
Module CompilationScalarConditions.
Definition core_type t := TInt (bits t) (signed t).
Definition lit t z := Lit (bits t) (signed t) z.
Definition prim t op args := Prim op (bits t) (signed t) args.
Definition yes x := PEq (TInt 1 false) x (Lit 1 false 1).
Definition no x := PEq (TInt 1 false) x (Lit 1 false 0).
Definition tautology := PEq (TInt 1 false) (Lit 1 false 1) (Lit 1 false 1).
Definition negate P := PImp P PFalse.
Definition range_condition t a :=
  PAnd (yes (Prim OLe 0 true [Lit 0 true (min_int (bits t) (signed t)); Prim OConvert 0 true [a]]))
       (yes (Prim OLe 0 true [Prim OConvert 0 true [a]; Lit 0 true (max_int (bits t) (signed t))])).
Record symbolic := Symbolic { symbol_type : integer_type; symbol_value : term; conditions : prop }.
Definition comparison_op c := match c with Equal => OEq | NotEqual => ONe | Less => OLt | LessEqual => OLe
  | Greater => OGt | GreaterEqual => OGe end.
Definition signed_guard t op lhs rhs := if signed t then yes (prim t op [lhs;rhs]) else tautology.
Definition division_guard t a b := PAnd (yes (prim t ONe [b;lit t 0]))
  (if signed t then negate (PAnd (PEq (core_type t) a (lit t (min_int (bits t) true)))
                                  (PEq (core_type t) b (lit t (-1)))) else tautology).
Definition arithmetic_value t op a b : option (term * prop) :=
  match op with
  | Add => Some (prim t AddWrap [a;b],signed_guard t AddFits a b)
  | Subtract => Some (prim t SubWrap [a;b],signed_guard t SubFits a b)
  | Multiply => Some (prim t MulWrap [a;b],signed_guard t MulFits a b)
  | Divide => Some (prim t OQuot [a;b], PAnd (division_guard t a b)
        (range_condition t (Prim OQuot 0 true [Prim OConvert 0 true [a];Prim OConvert 0 true [b]])))
  | Remainder => Some (prim t ORem [a;b], PAnd (division_guard t a b)
        (range_condition t (Prim ORem 0 true [Prim OConvert 0 true [a];Prim OConvert 0 true [b]])))
  | _ => None end.
Definition binary_symbol t op x y :=
  if same_type t (symbol_type x) && same_type t (symbol_type y) then
    match arithmetic_value t op (symbol_value x) (symbol_value y) with
    | Some (result,guard) => Some (Symbolic t result (PAnd (conditions x) (PAnd (conditions y) guard)))
    | None => None end else None.
Definition compare_symbol t c x y :=
  if same_type t (symbol_type x) && same_type t (symbol_type y) then
    Some (Symbolic boolean_type (prim t (comparison_op c) [symbol_value x;symbol_value y])
      (PAnd (conditions x) (conditions y))) else None.
Definition convert_symbol t x := Some (Symbolic t (prim t OConvert [symbol_value x])
  (PAnd (conditions x) (range_condition t (symbol_value x)))).
Definition bool_symbol x := same_type boolean_type (symbol_type x).
Definition select_symbol t x a b :=
  if bool_symbol x && same_type t (symbol_type a) && same_type t (symbol_type b) then
    Some (Symbolic t (prim t OSelect [symbol_value x;symbol_value a;symbol_value b])
      (PAnd (conditions x) (PAnd (PImp (yes (symbol_value x)) (conditions a))
                                  (PImp (no (symbol_value x)) (conditions b))))) else None.
Definition and_symbol a b := select_symbol boolean_type a b (Symbolic boolean_type (lit boolean_type 0) tautology).
Definition or_symbol a b := select_symbol boolean_type a (Symbolic boolean_type (lit boolean_type 1) tautology) b.
Definition not_symbol a := if bool_symbol a then
  Some (Symbolic boolean_type (prim boolean_type ONot [symbol_value a]) (conditions a)) else None.
Fixpoint symbolize (types : list integer_type) e : option symbolic :=
  match e with
  | Literal t z => if fits t z then Some (Symbolic t (lit t z) tautology) else None
  | Local t n => if CompilationVirScalar.local_type types t n then Some (Symbolic t (Var n) tautology) else None
  | ConvertExact t a => match symbolize types a with Some x => convert_symbol t x | None => None end
  | Binary t op a b => match symbolize types a,symbolize types b with Some x,Some y => binary_symbol t op x y | _,_ => None end
  | Compare t c a b => match symbolize types a,symbolize types b with Some x,Some y => compare_symbol t c x y | _,_ => None end
  | Not a => match symbolize types a with Some x => not_symbol x | None => None end
  | And a b => match symbolize types a,symbolize types b with Some x,Some y => and_symbol x y | _,_ => None end
  | Or a b => match symbolize types a,symbolize types b with Some x,Some y => or_symbol x y | _,_ => None end
  | Select t c a b => match symbolize types c,symbolize types a,symbolize types b with
      | Some x,Some y,Some z => select_symbol t x y z | _,_,_ => None end
  end.
Definition close (types : list integer_type) P := fold_left (fun Q t => PAll (core_type t) Q) types P.
Definition function_condition (body : CompilationVirScalar.scalar_body) : option prop :=
  match symbolize (CompilationVirScalar.argument_types body) (CompilationVirScalar.body_expr body) with
  | Some s => Some (close (CompilationVirScalar.argument_types body) (conditions s)) | None => None end.
Definition function_postcondition body (post : term -> prop) : option prop :=
  match symbolize (CompilationVirScalar.argument_types body) (CompilationVirScalar.body_expr body) with
  | Some s => Some (close (CompilationVirScalar.argument_types body) (PAnd (conditions s) (post (symbol_value s))))
  | None => None end.
(* Conditions repeat: every use of a local or an argument states again what its
   initializer needs. A condition equal to one already given adds nothing. *)
Definition trivial P := prop_eqb P tautology.
Definition both P Q := if trivial P then Q else if trivial Q then P else PAnd P Q.
Definition given P Q := if trivial P then Q else if trivial Q then tautology else PImp P Q.
Fixpoint facts P := P :: match P with PAnd A B => facts A ++ facts B | _ => [] end.
Fixpoint simplify known P := if existsb (prop_eqb P) known then tautology else
  match P with
  | PEq _ a b => if term_eqb a b then tautology else P
  | PAnd A B => both (simplify known A) (simplify (facts A ++ known) B)
  | PImp A B => given (simplify known A) (simplify (facts A ++ known) B)
  | _ => P end.
Section Meaning.
Context (Abs : Type) (I : interp Abs).
Definition rho_of (xs : list value) : list (val Abs) := map (fun v => @VZ Abs (integer v)) xs.
Definition evaluation_matches xs s v := value_type v = symbol_type s /\
  fits (value_type v) (integer v) = true /\ eval Abs I (rho_of xs) (symbol_value s) = @VZ Abs (integer v).
Definition obligation_holds xs s := holds Abs I (rho_of xs) (conditions s).
Lemma holds_tautology : forall rho, holds Abs I rho tautology.
Proof. reflexivity. Qed.
Lemma holds_yes : forall rho x, holds Abs I rho (yes x) <-> eval Abs I rho x = @VZ Abs 1.
Proof. reflexivity. Qed.
Lemma holds_no : forall rho x, holds Abs I rho (no x) <-> eval Abs I rho x = @VZ Abs 0.
Proof. reflexivity. Qed.
Lemma holds_trivial : forall rho P, trivial P = true -> holds Abs I rho P.
Proof. intros rho P E. apply prop_eqb_eq in E. subst P. reflexivity. Qed.
Lemma holds_both : forall rho P Q, holds Abs I rho (both P Q) <-> holds Abs I rho P /\ holds Abs I rho Q.
Proof.
  intros rho P Q. unfold both. destruct (trivial P) eqn:A; [pose proof (holds_trivial rho P A); tauto|].
  destruct (trivial Q) eqn:B; [pose proof (holds_trivial rho Q B); tauto|reflexivity].
Qed.
Lemma holds_given : forall rho P Q, holds Abs I rho (given P Q) <-> (holds Abs I rho P -> holds Abs I rho Q).
Proof.
  intros rho P Q. unfold given. destruct (trivial P) eqn:A; [pose proof (holds_trivial rho P A); tauto|].
  destruct (trivial Q) eqn:B; [|reflexivity]. pose proof (holds_trivial rho Q B). pose proof (holds_tautology rho). tauto.
Qed.
Lemma holds_facts : forall rho P Q, holds Abs I rho P -> In Q (facts P) -> holds Abs I rho Q.
Proof.
  intros rho P. induction P; intros Q H F; cbn [facts] in F; destruct F as [<-|F]; try exact H; try contradiction.
  apply in_app_or in F. destruct H. destruct F; eauto.
Qed.
Theorem simplify_exact : forall rho P known, (forall Q, In Q known -> holds Abs I rho Q) ->
  (holds Abs I rho (simplify known P) <-> holds Abs I rho P).
Proof.
  assert (Extend : forall rho A known, (forall Q, In Q known -> holds Abs I rho Q) -> holds Abs I rho A ->
    forall Q, In Q (facts A ++ known) -> holds Abs I rho Q).
  { intros rho A known K H Q M. apply in_app_or in M as [M|M]; [eapply holds_facts; eauto|auto]. }
  intros rho P. induction P; intros known K; cbn [simplify];
    match goal with |- context[existsb ?f known] => destruct (existsb f known) eqn:E end;
    try (apply existsb_exists in E as [Q [M E]]; apply prop_eqb_eq in E; subst Q; pose proof (K _ M);
      pose proof (holds_tautology rho); tauto); clear E; try reflexivity.
  - match goal with |- context[term_eqb ?a ?b] => destruct (term_eqb a b) eqn:E end; [|reflexivity].
    apply term_eqb_eq in E. subst. split; reflexivity.
  - rewrite holds_given. cbn [holds]. specialize (IHP1 known K). split.
    + intros H A. apply (IHP2 _ (Extend rho P1 known K A)). tauto.
    + intros H A. apply (IHP2 _ (Extend rho P1 known K (proj1 IHP1 A))). tauto.
  - rewrite holds_both. cbn [holds]. specialize (IHP1 known K). split; intros [A B].
    + apply IHP1 in A. split; [exact A|]. now apply (IHP2 _ (Extend rho P1 known K A)).
    + split; [now apply IHP1|]. now apply (IHP2 _ (Extend rho P1 known K A)).
Qed.
Corollary simplify_holds : forall rho P, holds Abs I rho (simplify [] P) <-> holds Abs I rho P.
Proof. intros. apply simplify_exact. contradiction. Qed.
Lemma holds_negate : forall rho P, holds Abs I rho (negate P) <-> ~ holds Abs I rho P.
Proof. reflexivity. Qed.
Lemma fits_range : forall t z, fits t z = true <-> (1 <= bits t)%nat /\ in_range (bits t) (signed t) z.
Proof.
  intros [w sign] z. unfold fits, MachineDefined.signed_fits, MachineDefined.unsigned_fits, MachineDefined.width_valid,
    in_range, min_int, max_int, MachineDefined.signed_min, MachineDefined.signed_max, MachineDefined.unsigned_max.
  cbn [bits signed]. destruct sign; rewrite !andb_true_iff, Nat.leb_le, !Z.leb_le.
  - destruct w as [|w]; [lia|]. replace (Z.of_nat (S w)-1) with (Z.of_nat w) by lia. cbn [Nat.pred]. tauto.
  - tauto.
Qed.
Lemma value_range : forall t z, fits t z = true -> tin_range (bits t) (signed t) z.
Proof. intros. apply fits_range in H as [W R]. apply tin_range_machine; auto. Qed.
Lemma wrap_fitted : forall t z, fits t z = true -> twrap (bits t) (signed t) z = z.
Proof. intros. apply twrap_small. now apply value_range. Qed.
Lemma bool_fits : forall b, fits boolean_type (integer (bool_value b)) = true.
Proof. destruct b; reflexivity. Qed.
Lemma typed_boolean_integer : forall v, value_type v = boolean_type -> fits (value_type v) (integer v) = true ->
  integer v = 0 \/ integer v = 1.
Proof. intros [t z] E F. simpl in *. subst t. apply fits_range in F as [_ R]. cbv [in_range min_int max_int bits signed boolean_type] in R. lia. Qed.
Lemma bool_truth_one : forall v, value_type v = boolean_type -> fits (value_type v) (integer v) = true ->
  truth v = true <-> integer v = 1.
Proof.
  intros v T F. destruct (typed_boolean_integer v T F) as [E|E]; unfold truth; rewrite E; simpl; intuition discriminate.
Qed.
Lemma bool_truth_zero : forall v, value_type v = boolean_type -> fits (value_type v) (integer v) = true ->
  truth v = false <-> integer v = 0.
Proof.
  intros v T F. destruct (typed_boolean_integer v T F) as [E|E]; unfold truth; rewrite E; simpl; intuition discriminate.
Qed.
Lemma eval_range_condition : forall rho t a z,
  (1 <= bits t)%nat -> eval Abs I rho a = @VZ Abs z -> holds Abs I rho (range_condition t a) -> fits t z = true.
Proof.
  intros rho t a z W E H. unfold range_condition in H. simpl in H. rewrite E in H. simpl in H.
  destruct H as [A B]. destruct (min_int (bits t) (signed t) <=? z) eqn:L; [|discriminate].
  destruct (z <=? max_int (bits t) (signed t)) eqn:U; [|discriminate].
  apply Z.leb_le in L,U. apply fits_range. split; [exact W|split; [exact L|exact U]].
Qed.
Lemma eval_signed_guard : forall rho t op a b x y,
  (1 <= bits t)%nat -> signed t = true ->
  eval Abs I rho a = @VZ Abs x -> eval Abs I rho b = @VZ Abs y ->
  holds Abs I rho (signed_guard t op a b) ->
  match op with AddFits => fits t (x+y) = true | SubFits => fits t (x-y) = true
  | MulFits => fits t (x*y) = true | _ => True end.
Proof.
  intros rho t op a b x y W S A B H. unfold signed_guard in H. rewrite S in H.
  destruct op; try exact Logic.I; simpl in H; rewrite A,B in H; simpl in H;
    match type of H with context[tin_rangeb ?w ?s ?z] =>
      destruct (tin_rangeb w s z) eqn:R; [|discriminate];
      apply tin_rangeb_iff in R; apply fits_range; split; [exact W|now apply tin_range_machine in R]
    end.
Qed.
Lemma eval_division_guard : forall rho t a b x y,
  eval Abs I rho a = @VZ Abs x -> eval Abs I rho b = @VZ Abs y ->
  holds Abs I rho (division_guard t a b) -> y <> 0 /\ (signed t = true -> ~(x = min_int (bits t) true /\ y = -1)).
Proof.
  intros rho t a b x y A B H. unfold division_guard in H. simpl in H. rewrite B in H. simpl in H.
  destruct H as [N O]. split.
  - intro Z. subst y. discriminate.
  - intro S. rewrite S in O. simpl in O. rewrite A,B in O. intros [X Y]. subst. apply O. auto.
Qed.
Lemma symbol_local_value : forall ts xs t n,
  CompilationVirScalar.args_valid ts xs = true -> CompilationVirScalar.local_type ts t n = true ->
  exists v, read_local (CompilationVirScalar.env_of xs) t n = Some v /\
  evaluation_matches xs (Symbolic t (Var n) tautology) v.
Proof.
  intros ts xs t n A L. apply CompilationVirScalar.args_valid_exact in A.
  apply CompilationVirScalar.local_type_exact in L. revert n L.
  induction A as [|ty v ts xs V Valid IH]; intros [|n] L; simpl in L; try discriminate.
  - inversion L; subst ty. unfold CompilationVirScalar.argument_valid in V. destruct (as_type t v) as [z|] eqn:E; [|discriminate].
    exists v. split; [cbn [read_local CompilationVirScalar.env_of nth_error]; now rewrite E|].
    apply typed_operand_exact in E as [T [Z F]]. unfold evaluation_matches,rho_of. simpl. rewrite T,Z. auto.
  - destruct (IH n L) as [x [R M]]. exists x. split; [exact R|exact M].
Qed.
(* A local certificate is checked against the exact symbolic obligation.
   The primitive correspondence lemmas below connect its mathematical value
   with the partial checked-operation evaluator. *)
Definition local_agreement t op a b expected :=
  exists v, apply_operation t op a b = Some v /\ integer v = expected.
Lemma signed_binary_result : forall t op a b result,
  signed t = true -> value_type a = t -> value_type b = t ->
  fits t (integer a) = true -> fits t (integer b) = true -> fits t result = true ->
  (op = Add \/ op = Subtract \/ op = Multiply) -> result = binary_value op (integer a) (integer b) ->
  local_agreement t op a b result.
Proof.
  intros t op a b result S A B X Y R K E.
  unfold local_agreement,apply_operation,as_type. rewrite A,B,(proj2 (same_type_exact t t) eq_refl),X,Y. cbn [andb].
  assert (Op : checked_operation t op (integer a) (integer b) = Some result).
  { unfold checked_operation. rewrite S. unfold fits in X,Y,R. rewrite S in X,Y,R.
    destruct K as [->|[->| ->]]; cbn [binary_value] in E; subst result; cbn [checked_signed_op];
      unfold checked_signed_add,checked_signed_sub,checked_signed_mul,checked_signed_binary;
      rewrite X,Y,R; reflexivity. }
  rewrite Op. unfold make_value. rewrite R. eexists; split; reflexivity.
Qed.
Lemma unsigned_binary_result : forall t op a b,
  signed t = false -> value_type a = t -> value_type b = t -> fits t (integer a) = true -> fits t (integer b) = true ->
  (op = Add \/ op = Subtract \/ op = Multiply) ->
  fits t (MachineDefined.wrapping_unsigned (bits t) (binary_value op (integer a) (integer b))) = true ->
  local_agreement t op a b (MachineDefined.wrapping_unsigned (bits t) (binary_value op (integer a) (integer b))).
Proof.
  intros t op a b S A B X Y K R. unfold local_agreement,apply_operation,as_type.
  rewrite A,B,(proj2 (same_type_exact t t) eq_refl),X,Y. cbn [andb].
  assert (Op : checked_operation t op (integer a) (integer b) =
    Some (MachineDefined.wrapping_unsigned (bits t) (binary_value op (integer a) (integer b)))).
  { unfold checked_operation. rewrite S. unfold fits in X,Y. rewrite S in X,Y.
    destruct K as [->|[->| ->]]; cbn [checked_unsigned_op]; rewrite X,Y; reflexivity. }
  rewrite Op. unfold make_value. rewrite R. eexists; split; reflexivity.
Qed.
Definition symbol_agrees ts xs e s :=
  CompilationVirScalar.args_valid ts xs = true -> obligation_holds xs s ->
  exists v, evaluate (CompilationVirScalar.env_of xs) e = Some v /\ evaluation_matches xs s v.
(* Compositional certificate for the exact expression tree. Leaves can be
   justified by the preceding arithmetic lemmas or a separate verified model;
   a node's condition cannot be replaced by a weaker unverified predicate. *)
Inductive semantic_derivation ts xs : expression -> symbolic -> Prop :=
| SDLiteral : forall t z s, symbolize ts (Literal t z) = Some s -> symbol_agrees ts xs (Literal t z) s ->
    semantic_derivation ts xs (Literal t z) s
| SDLocal : forall t n s, symbolize ts (Local t n) = Some s -> symbol_agrees ts xs (Local t n) s ->
    semantic_derivation ts xs (Local t n) s
| SDConvert : forall t a x s, semantic_derivation ts xs a x -> convert_symbol t x = Some s ->
    (symbol_agrees ts xs a x -> symbol_agrees ts xs (ConvertExact t a) s) -> semantic_derivation ts xs (ConvertExact t a) s
| SDBinary : forall t op a b x y s, semantic_derivation ts xs a x -> semantic_derivation ts xs b y ->
    binary_symbol t op x y = Some s -> (symbol_agrees ts xs a x -> symbol_agrees ts xs b y -> symbol_agrees ts xs (Binary t op a b) s) ->
    semantic_derivation ts xs (Binary t op a b) s
| SDCompare : forall t c a b x y s, semantic_derivation ts xs a x -> semantic_derivation ts xs b y ->
    compare_symbol t c x y = Some s -> (symbol_agrees ts xs a x -> symbol_agrees ts xs b y -> symbol_agrees ts xs (Compare t c a b) s) ->
    semantic_derivation ts xs (Compare t c a b) s
| SDNot : forall a x s, semantic_derivation ts xs a x -> not_symbol x = Some s ->
    (symbol_agrees ts xs a x -> symbol_agrees ts xs (Not a) s) -> semantic_derivation ts xs (Not a) s
| SDAnd : forall a b x y s, semantic_derivation ts xs a x -> semantic_derivation ts xs b y -> and_symbol x y = Some s ->
    (symbol_agrees ts xs a x -> symbol_agrees ts xs b y -> symbol_agrees ts xs (And a b) s) -> semantic_derivation ts xs (And a b) s
| SDOr : forall a b x y s, semantic_derivation ts xs a x -> semantic_derivation ts xs b y -> or_symbol x y = Some s ->
    (symbol_agrees ts xs a x -> symbol_agrees ts xs b y -> symbol_agrees ts xs (Or a b) s) -> semantic_derivation ts xs (Or a b) s
| SDSelect : forall t c a b x y z s, semantic_derivation ts xs c x -> semantic_derivation ts xs a y -> semantic_derivation ts xs b z ->
    select_symbol t x y z = Some s -> (symbol_agrees ts xs c x -> symbol_agrees ts xs a y -> symbol_agrees ts xs b z ->
      symbol_agrees ts xs (Select t c a b) s) -> semantic_derivation ts xs (Select t c a b) s.
Theorem semantic_derivation_sound : forall ts xs e s,
  semantic_derivation ts xs e s -> symbol_agrees ts xs e s.
Proof. intros ts xs e s D. induction D; auto. Qed.
Theorem semantic_derivation_binds_condition : forall ts xs e s,
  semantic_derivation ts xs e s -> symbolize ts e = Some s.
Proof.
  intros ts xs e s D. induction D; simpl; try assumption;
    repeat match goal with H : symbolize _ _ = Some _ |- context[symbolize _ _] => rewrite H end; assumption.
Qed.
Theorem literal_semantics : forall ts xs t z s,
  symbolize ts (Literal t z) = Some s -> semantic_derivation ts xs (Literal t z) s.
Proof.
  intros ts xs t z s E. constructor; [exact E|]. unfold symbol_agrees. intros _ _.
  cbn [symbolize] in E. destruct (fits t z) eqn:F; [|discriminate]. inversion E; subst s.
  exists (IntValue t z). split; [cbn [evaluate]; unfold make_value; now rewrite F|].
  unfold evaluation_matches,rho_of,lit. simpl. auto.
Qed.
Theorem local_semantics : forall ts xs t n s,
  symbolize ts (Local t n) = Some s -> semantic_derivation ts xs (Local t n) s.
Proof.
  intros ts xs t n s E. constructor; [exact E|]. unfold symbol_agrees. intros A _.
  cbn [symbolize] in E. destruct (CompilationVirScalar.local_type ts t n) eqn:L; [|discriminate]. inversion E; subst s.
  exact (symbol_local_value ts xs t n A L).
Qed.
(* Concrete semantic rules: no caller supplies a postulated correctness
   theorem for these operations. The guards are exactly those generated by
   the symbolic constructors above. *)
Lemma agreement_value_type : forall xs s v,
  evaluation_matches xs s v -> value_type v = symbol_type s.
Proof. intros xs s v [T _]. exact T. Qed.
Lemma as_type_self : forall t v,
  value_type v = t -> fits t (integer v) = true -> as_type t v = Some (integer v).
Proof. intros. unfold as_type. rewrite H,H0,(proj2 (same_type_exact t t) eq_refl). reflexivity. Qed.
Lemma boolean_matches : forall xs s b,
  symbol_type s = boolean_type -> eval Abs I (rho_of xs) (symbol_value s) = @VZ Abs (integer (bool_value b)) ->
  evaluation_matches xs s (bool_value b).
Proof. intros. unfold evaluation_matches. cbn [bool_value]. split; [symmetry; exact H|]. split; [apply bool_fits|exact H0]. Qed.
Lemma compare_semantics : forall t c x y sx sy xs v,
  evaluation_matches xs sx x -> evaluation_matches xs sy y ->
  compare_symbol t c sx sy = Some v ->
  exists result, apply_comparison t c x y = Some result /\ evaluation_matches xs v result.
Proof.
  intros t c x y sx sy xs v [XT [XF XE]] [YT [YF YE]] E.
  unfold compare_symbol in E. destruct (same_type t (symbol_type sx) && same_type t (symbol_type sy)) eqn:B; [|discriminate].
  apply andb_true_iff in B as [L R]. apply same_type_exact in L,R. inversion E; subst v.
  rewrite <- L in XT. rewrite <- R in YT.
  exists (bool_value (compare c (integer x) (integer y))). split.
  - unfold apply_comparison. rewrite (as_type_self t x XT), (as_type_self t y YT); congruence.
  - apply boolean_matches; [reflexivity|]. cbn [symbol_type symbol_value]. unfold prim. cbn [eval map]. rewrite XE,YE. destruct c; reflexivity.
Qed.
Theorem comparison_agrees : forall ts xs t c a b x y s,
  compare_symbol t c x y = Some s -> symbol_agrees ts xs a x -> symbol_agrees ts xs b y ->
  symbol_agrees ts xs (Compare t c a b) s.
Proof.
  intros ts xs t c a b x y s E A B Valid H.
  assert (C : obligation_holds xs x /\ obligation_holds xs y).
  { unfold compare_symbol in E. destruct (same_type t (symbol_type x) && same_type t (symbol_type y)); [|discriminate]. inversion E; subst. exact H. }
  destruct C as [CX CY]. destruct (A Valid CX) as [u [U MU]]. destruct (B Valid CY) as [v [V MV]].
  destruct (compare_semantics t c u v x y xs s MU MV E) as [r [R MR]]. exists r. split; [simpl; now rewrite U,V|exact MR].
Qed.
Lemma convert_semantics : forall ts xs t a x s,
  (1 <= bits t)%nat -> convert_symbol t x = Some s -> symbol_agrees ts xs a x ->
  symbol_agrees ts xs (ConvertExact t a) s.
Proof.
  intros ts xs t a x s Width E A Valid H. inversion E; subst s. unfold obligation_holds in H. simpl in H.
  destruct H as [X R]. destruct (A Valid X) as [u [U [T [Fit Value]]]].
  assert (F : fits t (integer u) = true) by (eapply eval_range_condition; eauto).
  exists (IntValue t (integer u)). split.
  - cbn [evaluate]. rewrite U. unfold convert,make_value. now rewrite F.
  - unfold evaluation_matches. cbn [symbol_type symbol_value]. unfold prim. cbn [eval map]. rewrite Value. simpl. rewrite (wrap_fitted t _ F). auto.
Qed.
Lemma symbol_boolean_value : forall xs s v,
  bool_symbol s = true -> evaluation_matches xs s v -> integer v = 0 \/ integer v = 1.
Proof.
  intros xs s v B [T [F _]]. unfold bool_symbol in B. apply same_type_exact in B.
  apply typed_boolean_integer; congruence.
Qed.
Lemma condition_selected : forall xs s v,
  bool_symbol s = true -> evaluation_matches xs s v ->
  (truth v = true -> holds Abs I (rho_of xs) (yes (symbol_value s))) /\
  (truth v = false -> holds Abs I (rho_of xs) (no (symbol_value s))).
Proof.
  intros xs s v B M. pose proof (symbol_boolean_value xs s v B M) as V.
  destruct M as [_ [_ E]]. rewrite holds_yes,holds_no,E.
  unfold truth. destruct V as [->| ->]; simpl; split; intro K; first [discriminate K|reflexivity].
Qed.
Lemma select_value : forall t x y,
  value_type x = t -> fits t (integer x) = true -> y = x -> select_type t x = Some y.
Proof. intros. subst y. unfold select_type. now rewrite (as_type_self t x H H0). Qed.
Theorem selection_agrees : forall ts xs t c a b x y z s,
  select_symbol t x y z = Some s ->
  symbol_agrees ts xs c x -> symbol_agrees ts xs a y -> symbol_agrees ts xs b z ->
  symbol_agrees ts xs (Select t c a b) s.
Proof.
  intros ts xs t c a b x y z s E C A B Valid H. unfold select_symbol in E.
  destruct (bool_symbol x && same_type t (symbol_type y) && same_type t (symbol_type z)) eqn:T; [|discriminate].
  apply andb_true_iff in T as [P Tz]. apply andb_true_iff in P as [Tx Ty].
  apply same_type_exact in Ty,Tz. inversion E; subst s. unfold obligation_holds in H. simpl in H.
  destruct H as [CX [YA ZB]]. destruct (C Valid CX) as [v [V MV]].
  destruct (condition_selected xs x v Tx MV) as [Y Z].
  destruct (truth v) eqn:Truth.
  - specialize (YA (Y eq_refl)). destruct (A Valid YA) as [r [R [RT [RF RE]]]]. exists r.
    assert (TR : value_type r = t) by congruence.
    split; [simpl; rewrite V,Truth,R; apply select_value; congruence|].
    unfold evaluation_matches. cbn [symbol_type symbol_value]. unfold prim. cbn [eval map]. split; [exact TR|]. split; [exact RF|].
    pose proof (symbol_boolean_value xs x v Tx MV) as Bool.
    destruct MV as [_ [_ CE]]. rewrite CE. simpl.
    assert (One : integer v = 1). { destruct Bool as [K|K]; [|exact K]. unfold truth in Truth. rewrite K in Truth. discriminate. }
    rewrite One. simpl. exact RE.
  - specialize (ZB (Z eq_refl)). destruct (B Valid ZB) as [r [R [RT [RF RE]]]]. exists r.
    assert (TR : value_type r = t) by congruence.
    split; [simpl; rewrite V,Truth,R; apply select_value; congruence|].
    unfold evaluation_matches. cbn [symbol_type symbol_value]. unfold prim. cbn [eval map]. split; [exact TR|]. split; [exact RF|].
    destruct MV as [_ [_ CE]]. rewrite CE. simpl.
    unfold truth in Truth. apply negb_false_iff in Truth. apply Z.eqb_eq in Truth. rewrite Truth. simpl. exact RE.
Qed.
Theorem negation_agrees : forall ts xs a x s,
  not_symbol x = Some s -> symbol_agrees ts xs a x -> symbol_agrees ts xs (Not a) s.
Proof.
  intros ts xs a x s E A Valid H. unfold not_symbol in E. destruct (bool_symbol x) eqn:X; [|discriminate].
  inversion E; subst. destruct (A Valid H) as [v [V M]]. exists (bool_value (negb (truth v))).
  split; [simpl; now rewrite V|]. apply boolean_matches; [reflexivity|]. cbn [symbol_type symbol_value]. unfold prim. cbn [eval map].
  pose proof (symbol_boolean_value xs x v X M) as [Z|Z]; destruct M as [_ [_ W]]; unfold truth; rewrite W,Z; reflexivity.
Qed.
Definition false_expr := Literal boolean_type 0.
Definition true_expr := Literal boolean_type 1.
Definition false_symbol := Symbolic boolean_type (lit boolean_type 0) tautology.
Definition true_symbol := Symbolic boolean_type (lit boolean_type 1) tautology.
Lemma false_symbol_agrees : forall ts xs, symbol_agrees ts xs false_expr false_symbol.
Proof. intros. unfold symbol_agrees,false_expr,false_symbol. intros. exists (bool_value false). split; [reflexivity|]. apply boolean_matches; reflexivity. Qed.
Lemma true_symbol_agrees : forall ts xs, symbol_agrees ts xs true_expr true_symbol.
Proof. intros. unfold symbol_agrees,true_expr,true_symbol. intros. exists (bool_value true). split; [reflexivity|]. apply boolean_matches; reflexivity. Qed.
(* Equality of operational outcomes for the selected branch. A Boolean
   expression's definedness and result have already been established by its
   own agreement lemma, so no untyped value can enter this rule. *)
Lemma bool_value_identity : forall v,
  value_type v = boolean_type -> fits (value_type v) (integer v) = true -> bool_value (truth v) = v.
Proof.
  intros [t z] T F. simpl in T. subst t. assert (B : z = 0 \/ z = 1).
  { apply (typed_boolean_integer (IntValue boolean_type z)); auto. }
  destruct B as [->| ->]; reflexivity.
Qed.
Theorem and_agrees : forall ts xs a b x y s,
  and_symbol x y = Some s -> symbol_agrees ts xs a x -> symbol_agrees ts xs b y ->
  symbol_agrees ts xs (And a b) s.
Proof.
  intros ts xs a b x y s E A B Valid H. unfold and_symbol in E.
  pose proof (selection_agrees ts xs boolean_type a b false_expr x y false_symbol s E A B (false_symbol_agrees ts xs)) as S.
  destruct (S Valid H) as [r [R M]]. exists r. split; [|exact M]. simpl in R |- *.
  destruct (evaluate (CompilationVirScalar.env_of xs) a) as [u|] eqn:U; [|discriminate]. destruct (truth u).
  - destruct (evaluate (CompilationVirScalar.env_of xs) b) as [v|] eqn:V; [|discriminate].
    unfold select_type in R. destruct (as_type boolean_type v) as [z|] eqn:T; [|discriminate]. inversion R; subst r.
    apply typed_operand_exact in T as [T [Z F]]. subst z. rewrite <- T in F. exact (f_equal Some (bool_value_identity v T F)).
  - inversion R; reflexivity.
Qed.
Theorem or_agrees : forall ts xs a b x y s,
  or_symbol x y = Some s -> symbol_agrees ts xs a x -> symbol_agrees ts xs b y ->
  symbol_agrees ts xs (Or a b) s.
Proof.
  intros ts xs a b x y s E A B Valid H. unfold or_symbol in E.
  pose proof (selection_agrees ts xs boolean_type a true_expr b x true_symbol y s E A (true_symbol_agrees ts xs) B) as S.
  destruct (S Valid H) as [r [R M]]. exists r. split; [|exact M]. simpl in R |- *.
  destruct (evaluate (CompilationVirScalar.env_of xs) a) as [u|] eqn:U; [|discriminate]. destruct (truth u).
  - inversion R; reflexivity.
  - destruct (evaluate (CompilationVirScalar.env_of xs) b) as [v|] eqn:V; [|discriminate].
    unfold select_type in R. destruct (as_type boolean_type v) as [z|] eqn:T; [|discriminate]. inversion R; subst r.
    apply typed_operand_exact in T as [T [Z F]]. subst z. rewrite <- T in F. exact (f_equal Some (bool_value_identity v T F)).
Qed.
Theorem derived_comparison : forall ts xs t c a b x y s,
  semantic_derivation ts xs a x -> semantic_derivation ts xs b y -> compare_symbol t c x y = Some s ->
  semantic_derivation ts xs (Compare t c a b) s.
Proof. intros. econstructor; eauto. intros. eapply comparison_agrees; eauto. Qed.
Theorem derived_selection : forall ts xs t c a b x y z s,
  semantic_derivation ts xs c x -> semantic_derivation ts xs a y -> semantic_derivation ts xs b z ->
  select_symbol t x y z = Some s -> semantic_derivation ts xs (Select t c a b) s.
Proof. intros. econstructor; eauto. intros. eapply selection_agrees; eauto. Qed.
Theorem derived_and : forall ts xs a b x y s,
  semantic_derivation ts xs a x -> semantic_derivation ts xs b y -> and_symbol x y = Some s ->
  semantic_derivation ts xs (And a b) s.
Proof. intros. econstructor; eauto. intros. eapply and_agrees; eauto. Qed.
Theorem derived_or : forall ts xs a b x y s,
  semantic_derivation ts xs a x -> semantic_derivation ts xs b y -> or_symbol x y = Some s ->
  semantic_derivation ts xs (Or a b) s.
Proof. intros. econstructor; eauto. intros. eapply or_agrees; eauto. Qed.
Theorem derived_not : forall ts xs a x s,
  semantic_derivation ts xs a x -> not_symbol x = Some s -> semantic_derivation ts xs (Not a) s.
Proof. intros. econstructor; eauto. intros. eapply negation_agrees; eauto. Qed.
End Meaning.
End CompilationScalarConditions.
