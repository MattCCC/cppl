(* Typed VIR scalar refinement. This consumes the real VIR constructor
   observations rather than the experimental Clang cursor annotations.
   The executable subset is deliberately explicit: nominal refinements,
   side effects, unknown value versions, and unspecified conversions do not
   acquire an interpretation by default. A version of a scalar object is the
   value it was given, and a call is of a function already lowered. *)
From Stdlib Require Import List String Bool Arith NArith ZArith Lia.
From CppL Require Import RefinementWire RefinementWireEquality CompilationKernelDecode NativeArithmeticExecution
  NativeClangExpressions NativeExpressionObligations NativeExecution CoreMachineOperations CompilationScalarCalls.
From CppL Require Import CompilationSnapshotSchema.
Import ListNotations RefinementWire ArithmeticExecution ClangExpressionLowering.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b)) (at level 100, a at next level, right associativity).
Module CompilationVirScalar.
Module WireField := CompilationSnapshotSchema.Field.
Definition plain_representation d := match d with
  | DRecord "VRepresentation" [DBytes [];_;DList [];DNat 0%N;DList [];DBytes []] => true
  | _ => false end.
Definition scalar_type d : option integer_type :=
  match d with
  | DRecord "VType" [node;DList [];rep] =>
      if plain_representation rep then match node with
      | DRecord "VInt" [w;DBool s] =>
          width <- CompilationKernelDecode.nat16 w ;;
          let t := IntType width s in if supported_type t then Some t else None
      | DRecord "VBool" [] => Some boolean_type
      | _ => None end else None
  | _ => None end.
Definition type_of_wire d := t <- field "VExpr" WireField.VExpr.f_type d ;; scalar_type t.
Definition exact_result t e := if same_result t e then Some e else None.
Definition local_type (types : list integer_type) t index :=
  match nth_error types index with Some declared => same_type t declared | None => false end.
Definition arithmetic_op n : option CoreMachineOperations.operation :=
  match n with 0 => Some Add | 1 => Some Subtract | 2 => Some Multiply
  | 11 => Some Divide | 12 => Some Remainder | 13 => Some ShiftLeft | 14 => Some ShiftRight | _ => None end.
Definition compare_op n : option comparison :=
  match n with 3 => Some Equal | 4 => Some NotEqual | 5 => Some Less | 6 => Some LessEqual
  | 7 => Some Greater | 8 => Some GreaterEqual | _ => None end.
Definition logical_candidate t n a b :=
  if same_type t boolean_type && same_result boolean_type a && same_result boolean_type b then
    match n with 9 => Some (And a b) | 10 => Some (Or a b) | _ => None end
  else None.
Definition binary_lower t n (eager : bool) a b :=
  match arithmetic_op n with
  | Some op => binary_candidate t op a b
  | None => match compare_op n with
    | Some c => e <- compare_candidate c a b ;; exact_result t e
    | None => if eager then None else logical_candidate t n a b end end.
Definition convert_lower t a :=
  if widen_type (expression_type a) t then Some (ConvertExact t a) else None.
Definition not_lower t a := if same_type t boolean_type && same_result boolean_type a then Some (Not a) else None.
Definition minus_lower t a :=
  if same_result t a then binary_candidate t Subtract (Literal t 0%Z) a else None.
Record scalar_body := ScalarBody { argument_types : list integer_type; result_type : integer_type; body_expr : expression }.
(* A verified function a body may call: the Boolean its precondition is, and
   its own lowered body. The table holds only functions lowered before their
   caller, so no body runs its own callee's table and no call is recursive. *)
Record callee := Callee { callee_symbol : datum; callee_precondition : expression; callee_body : scalar_body }.
(* What an object of one version holds. Its place and version are the ones
   the same record names; neither observation is read through the other. *)
Record version := Version { version_id : datum; version_place : datum; version_value : expression }.
Definition find_callee fuel symbol cs := List.find (fun c => WireEquality.equal fuel symbol (callee_symbol c)) cs.
Definition find_version fuel id place vs := List.find (fun v =>
  WireEquality.equal fuel id (version_id v) && WireEquality.equal fuel place (version_place v)) vs.
Fixpoint arguments_match ts xs := match ts,xs with
  | [],[] => true | t::ts,x::xs => same_result t x && arguments_match ts xs | _,_ => false end.
Definition call_lower t c xs :=
  if same_type t (result_type (callee_body c)) && arguments_match (argument_types (callee_body c)) xs &&
     same_result boolean_type (callee_precondition c)
  then CompilationScalarCalls.instantiate_call t xs (callee_precondition c) (body_expr (callee_body c)) else None.
Fixpoint lower_in (cs : list callee) fuel (vs : list version) types d : option expression :=
  match fuel with
  | O => None
  | S k => t <- type_of_wire d ;; node <- field "VExpr" WireField.VExpr.node d ;;
      let child := lower_in cs k vs types in
      match node with
      | DRecord "VParameterRef" [n;_] =>
          i <- CompilationKernelDecode.nat32 n ;;
          if local_type types t i then Some (Local t i) else None
      | DRecord "VIntLiteral" [DInt z] =>
          if fits t z then Some (Literal t z) else None
      | DRecord "VBinary" [op;DList [a;b];DBool eager] =>
          n <- natural op ;; x <- child a ;; y <- child b ;; binary_lower t n eager x y
      | DRecord "VNegation" [DList [a]] => x <- child a ;; not_lower t x
      | DRecord "VMinus" [DList [a]] => x <- child a ;; minus_lower t x
      | DRecord "VConditional" [DList [c;a;b]] =>
          x <- child c ;; y <- child a ;; z <- child b ;;
          if same_result boolean_type x then select_candidate t x y z else None
      | DRecord "VConversion" [DList [a];_;DBool false;DBool false] =>
          x <- child a ;; convert_lower t x
      | DRecord "VEntryValue" [DList [a]] => x <- child a ;; exact_result t x
      | DRecord "VInitializedRead" [DList [guard;a];_] =>
          (* A value cannot be read unless the actual initialization guard is
             true. This fragment only eliminates a syntactically true guard. *)
          c <- child guard ;; x <- child a ;;
          match c with Literal ty z =>
            if same_type ty boolean_type && Z.eqb z 1 then exact_result t x else None
          | _ => None end
      | DRecord "VPlaceVersion" [id;place;DList [value;body];declared] =>
          x <- child value ;; u <- scalar_type declared ;; bound <- exact_result u x ;;
          y <- lower_in cs k (Version id place bound::vs) types body ;;
          r <- exact_result t y ;; Some (CompilationScalarCalls.sequence t bound r)
      | DRecord "VPlaceRef" [id;place] =>
          v <- find_version k id place vs ;; exact_result t (version_value v)
      | DRecord "VCall" [symbol;_;arguments;DList [];DNone;DNone;DList [];DNone;DBool false] =>
          c <- find_callee k symbol cs ;; xs <- list_of child arguments ;; call_lower t c xs
      | _ => None end
  end.
(* A clause reads parameters and the result alone. *)
Definition lower fuel types d := lower_in [] fuel [] types d.
Lemma scalar_type_supported : forall d t, scalar_type d = Some t -> supported_type t = true.
Proof.
  intros d t E. unfold scalar_type, RefinementWire.bind in E.
  repeat match type of E with context[match ?x with _ => _ end] => destruct x eqn:?; try discriminate end.
  all: repeat match type of E with context[if ?x then _ else _] => destruct x eqn:?; try discriminate end.
  all: inversion E; subst; auto; reflexivity.
Qed.
Lemma exact_result_typed : forall t e r, exact_result t e = Some r -> r = e /\ expression_type r = t.
Proof.
  intros t e r E. unfold exact_result in E. destruct (same_result t e) eqn:T; [|discriminate].
  inversion E; subst. unfold same_result in T. apply same_type_exact in T. auto.
Qed.
Lemma local_type_exact : forall ts t i, local_type ts t i = true -> nth_error ts i = Some t.
Proof.
  intros ts t i E. unfold local_type in E. destruct (nth_error ts i) eqn:N; [|discriminate].
  apply same_type_exact in E. now subst.
Qed.
Lemma binary_lower_type : forall t n eager a b e, binary_lower t n eager a b = Some e -> expression_type e = t.
Proof.
  intros t n eager a b e E. unfold binary_lower in E.
  destruct (arithmetic_op n) eqn:A.
  - apply binary_candidate_typed in E as [-> _]. reflexivity.
  - destruct (compare_op n) eqn:C.
    + unfold RefinementWire.bind in E. destruct (compare_candidate c a b); [|discriminate]. now apply exact_result_typed in E as [_ E].
    + destruct eager; [discriminate|]. unfold logical_candidate in E.
      destruct (same_type t boolean_type && same_result boolean_type a && same_result boolean_type b) eqn:B; [|discriminate].
      apply andb_true_iff in B as [B _]. apply andb_true_iff in B as [B _]. apply same_type_exact in B. subst t.
      repeat (destruct n as [|n]; try discriminate E; try (inversion E; reflexivity)); discriminate.
Qed.
Theorem lower_parameter_exact : forall cs vs fuel ts id ty where_ slot name e,
  lower_in cs (S fuel) vs ts (DRecord "VExpr" [id;ty;where_;DRecord "VParameterRef" [slot;name]]) = Some e ->
  exists t i, scalar_type ty = Some t /\ CompilationKernelDecode.nat32 slot = Some i /\
  nth_error ts i = Some t /\ e = Local t i.
Proof.
  intros cs vs fuel ts id ty where_ slot name e E. cbn in E. unfold RefinementWire.bind in E.
  destruct (scalar_type ty) as [t|] eqn:T; [|discriminate]. destruct (CompilationKernelDecode.nat32 slot) as [i|] eqn:I; [|discriminate].
  destruct (local_type ts t i) eqn:L; [|discriminate]. apply local_type_exact in L. inversion E; subst. eauto 8.
Qed.
Theorem lower_binary_exact : forall cs vs fuel ts id ty where_ op a b eager e,
  lower_in cs (S fuel) vs ts (DRecord "VExpr" [id;ty;where_;DRecord "VBinary" [op;DList [a;b];DBool eager]]) = Some e ->
  exists t n x y, scalar_type ty = Some t /\ natural op = Some n /\ lower_in cs fuel vs ts a = Some x /\
  lower_in cs fuel vs ts b = Some y /\ binary_lower t n eager x y = Some e /\ expression_type e = t.
Proof.
  intros cs vs fuel ts id ty where_ op a b eager e E. cbn in E. unfold RefinementWire.bind in E.
  destruct (scalar_type ty) as [t|] eqn:T; [|discriminate]. destruct (natural op) as [n|] eqn:N; [|discriminate].
  destruct (lower_in cs fuel vs ts a) as [x|] eqn:X; [|discriminate]. destruct (lower_in cs fuel vs ts b) as [y|] eqn:Y; [|discriminate].
  exists t,n,x,y. repeat split; auto. eapply binary_lower_type; eauto.
Qed.
Theorem lower_version_exact : forall cs vs fuel ts id ty where_ version place value body declared e,
  lower_in cs (S fuel) vs ts (DRecord "VExpr" [id;ty;where_;DRecord "VPlaceVersion" [version;place;DList [value;body];declared]]) = Some e ->
  exists t x y, scalar_type ty = Some t /\ lower_in cs fuel vs ts value = Some x /\
  scalar_type declared = Some (expression_type x) /\
  lower_in cs fuel (Version version place x::vs) ts body = Some y /\ expression_type y = t /\
  e = CompilationScalarCalls.sequence t x y.
Proof.
  intros cs vs fuel ts id ty where_ version place value body declared e E. cbn in E. unfold RefinementWire.bind in E.
  destruct (scalar_type ty) as [t|] eqn:T; [|discriminate].
  destruct (lower_in cs fuel vs ts value) as [x|] eqn:X; [|discriminate].
  destruct (scalar_type declared) as [u|] eqn:U; [|discriminate].
  destruct (exact_result u x) as [b|] eqn:B; [|discriminate]. apply exact_result_typed in B as [-> B].
  destruct (lower_in cs fuel (Version version place x::vs) ts body) as [y|] eqn:Y; [|discriminate].
  destruct (exact_result t y) as [r|] eqn:R; [|discriminate]. apply exact_result_typed in R as [-> R].
  inversion E; subst e. exists t,x,y. rewrite B. auto 8.
Qed.
Theorem lower_call_exact : forall cs vs fuel ts id ty where_ symbol name arguments e,
  lower_in cs (S fuel) vs ts (DRecord "VExpr" [id;ty;where_;DRecord "VCall"
    [symbol;name;arguments;DList [];DNone;DNone;DList [];DNone;DBool false]]) = Some e ->
  exists t c xs, scalar_type ty = Some t /\ In c cs /\ symbol = callee_symbol c /\
  list_of (lower_in cs fuel vs ts) arguments = Some xs /\ call_lower t c xs = Some e.
Proof.
  intros cs vs fuel ts id ty where_ symbol name arguments e E. cbn in E. unfold RefinementWire.bind in E.
  destruct (scalar_type ty) as [t|] eqn:T; [|discriminate].
  destruct (find_callee fuel symbol cs) as [c|] eqn:C; [|discriminate].
  destruct (list_of (lower_in cs fuel vs ts) arguments) as [xs|] eqn:X; [|discriminate].
  unfold find_callee in C. apply find_some in C as [I M]. apply WireEquality.equal_sound in M.
  exists t,c,xs. auto.
Qed.
Definition parameter_type d := match d with
  | DRecord "VParameter" [_;t;DNat 0%N] => scalar_type t | _ => None end.
Definition lower_body cs fuel f : option scalar_body :=
  ps <- field "VFunction" WireField.VFunction.parameters f ;; ts <- list_of parameter_type ps ;;
  ty <- field "VFunction" WireField.VFunction.result f ;; t <- scalar_type ty ;;
  returned <- field "VFunction" WireField.VFunction.returned_value f ;;
  match returned with DSome body =>
    e <- lower_in cs fuel [] ts body ;; r <- exact_result t e ;; Some (ScalarBody ts t r)
  | _ => None end.
Definition env_of (values : list value) : environment := nth_error values.
Definition argument_valid t v := match as_type t v with Some _ => true | None => false end.
Fixpoint args_valid ts vs := match ts,vs with
  | [],[] => true | t::ts,v::vs => argument_valid t v && args_valid ts vs | _,_ => false end.
Definition invoke body args :=
  if args_valid (argument_types body) args then
    v <- evaluate (env_of args) (body_expr body) ;; select_type (result_type body) v
  else None.
Lemma args_valid_exact : forall ts vs, args_valid ts vs = true -> Forall2 (fun t v => argument_valid t v = true) ts vs.
Proof.
  induction ts as [|t ts IH]; intros [|v vs] E; simpl in E; try discriminate; constructor.
  - now apply andb_true_iff in E as [E _].
  - apply andb_true_iff in E as [_ E]. now apply IH.
Qed.
Theorem invoke_exact : forall body args v,
  invoke body args = Some v -> args_valid (argument_types body) args = true /\
  exists actual, evaluates (env_of args) (body_expr body) actual /\ select_type (result_type body) actual = Some v.
Proof.
  intros body args v E. unfold invoke, RefinementWire.bind in E.
  destruct (args_valid (argument_types body) args) eqn:A; [|discriminate]. split; [reflexivity|].
  destruct (evaluate (env_of args) (body_expr body)) as [x|] eqn:X; [|discriminate].
  exists x. split; [now apply evaluation_sound|exact E].
Qed.
Definition body_precondition body args Q := args_valid (argument_types body) args = true /\
  ExpressionObligations.wp (env_of args) (body_expr body)
    (fun v => ExpressionObligations.accepts (select_type (result_type body) v) Q).
Theorem body_precondition_exact : forall body args Q,
  body_precondition body args Q <-> exists v, invoke body args = Some v /\ Q v.
Proof.
  intros body args Q. unfold body_precondition,invoke. rewrite ExpressionObligations.wp_exact.
  destruct (args_valid (argument_types body) args); cbn [RefinementWire.bind ExpressionObligations.accepts].
  - destruct (evaluate (env_of args) (body_expr body)) as [x|]; simpl.
    + rewrite ExpressionObligations.accepts_exact. tauto.
    + split; [intros [_ []]|intros [v [E _]]; discriminate].
  - split; [intros [E _]; discriminate|intros [v [E _]]; discriminate].
Qed.
(* A lowered call is the callee invoked at the argument values, where its
   precondition holds of them, and undefined anywhere else. *)
Lemma matched_arguments_valid : forall env ts xs values,
  arguments_match ts xs = true -> Forall2 (fun a v => evaluate env a = Some v) xs values -> args_valid ts values = true.
Proof.
  intros env ts xs values M A. revert ts M. induction A as [|a v xs values E A IH]; intros [|t ts] M;
    cbn [arguments_match] in M; try discriminate; [reflexivity|].
  apply andb_true_iff in M as [T M]. unfold same_result in T. apply same_type_exact in T.
  apply CompilationScalarCalls.evaluation_typed in E as [Ty F]. rewrite <- T in Ty,F.
  cbn [args_valid]. unfold argument_valid. rewrite (CompilationScalarCalls.as_type_typed _ _ Ty F). now apply IH.
Qed.
Theorem call_lower_exact : forall env t c xs e v, call_lower t c xs = Some e ->
  (evaluate env e = Some v <-> exists values,
    Forall2 (fun a w => evaluate env a = Some w) xs values /\
    (exists p, evaluate (env_of values) (callee_precondition c) = Some p /\ truth p = true) /\
    invoke (callee_body c) values = Some v).
Proof.
  intros env t c xs e v E. unfold call_lower in E.
  destruct (same_type t (result_type (callee_body c)) && arguments_match (argument_types (callee_body c)) xs &&
    same_result boolean_type (callee_precondition c)) eqn:G; [|discriminate].
  apply andb_true_iff in G as [G _]. apply andb_true_iff in G as [T M]. apply same_type_exact in T. subst t.
  rewrite (CompilationScalarCalls.call_exact env _ _ _ _ _ v E). split.
  - intros [values [A [P [r [R S]]]]]. exists values. split; [exact A|]. split; [exact P|].
    unfold invoke. rewrite (matched_arguments_valid _ _ _ _ M A).
    change (evaluate (env_of values) (body_expr (callee_body c)) = Some r) in R. rewrite R. exact S.
  - intros [values [A [P I]]]. exists values. split; [exact A|]. split; [exact P|].
    unfold invoke in I. rewrite (matched_arguments_valid _ _ _ _ M A) in I.
    destruct (evaluate (env_of values) (body_expr (callee_body c))) as [r|] eqn:R; [|discriminate].
    exists r. split; [exact R|exact I].
Qed.
Theorem call_without_precondition_undefined : forall env t c xs e values p, call_lower t c xs = Some e ->
  Forall2 (fun a w => evaluate env a = Some w) xs values ->
  evaluate (env_of values) (callee_precondition c) = Some p -> truth p = false -> evaluate env e = None.
Proof.
  intros env t c xs e values p E A P T. unfold call_lower in E.
  destruct (_ && _ && _); [|discriminate]. eapply CompilationScalarCalls.unmet_precondition_undefined; eauto.
Qed.
Theorem lower_body_result_type : forall cs fuel f body, lower_body cs fuel f = Some body -> expression_type (body_expr body) = result_type body.
Proof.
  intros cs fuel f body E. unfold lower_body, RefinementWire.bind in E.
  repeat match type of E with context[match ?x with _ => _ end] => destruct x eqn:?; try discriminate end.
  inversion E; subst. simpl. eapply exact_result_typed; eauto.
Qed.
End CompilationVirScalar.
