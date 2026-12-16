(* Translation validation between the resolved production Clang AST and VIR.
   The two inputs are serialized independently. They have different enum
   orders and different node inventories. The validated executable subset
   is obtained by separately decoding each to the existing arithmetic core,
   then checking equality of the complete typed bodies and parameter order. *)
From Stdlib Require Import List String Bool Arith NArith ZArith Lia.
From CppL Require Import RefinementWire RefinementWireEquality CompilationKernelDecode CompilationVirScalar CompilationScalarCalls
  CompilationReplay NativeArithmeticExecution NativeClangExpressions NativeExpressionObligations CoreMachineOperations.
From CppL Require Import CompilationSnapshotSchema.
Import ListNotations RefinementWire ArithmeticExecution ClangExpressionLowering CompilationVirScalar.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b)) (at level 100, a at next level, right associativity).
Module CompilationAstVir.
Module WireField := CompilationSnapshotSchema.Field.
Definition ast_type d : option integer_type :=
  match d with
  | DRecord "CType" [kind;w;DBool sign;_;DList [];rep;DList [];DNat 0%N] =>
      match rep with
      | DRecord "CRepresentation" [DBytes [];_;DList [];DNat 0%N;DList [];DBytes []] =>
          match kind with
          | DNat 0%N => n <- CompilationKernelDecode.nat16 w ;;
              let t := IntType n sign in if supported_type t then Some t else None
          | DNat 1%N => Some boolean_type
          | _ => None end
      | _ => None end
  | _ => None end.
Definition ast_binary_code n : option nat := match n with
  | 0 => Some 0 | 1 => Some 1 | 2 => Some 2 | 3 => Some 11 | 4 => Some 12
  | 5 => Some 3 | 6 => Some 4 | 7 => Some 5 | 8 => Some 6 | 9 => Some 7 | 10 => Some 8
  | 11 => Some 9 | 12 => Some 10 | 13 => Some 13 | 14 => Some 14
  | _ => None end.
Fixpoint lower_ast (cs : list callee) fuel (vs : list version) types d : option expression :=
  match fuel with
  | O => None
  | S k => match d with
    | DRecord "CExpr" [ty;_;node] =>
        t <- ast_type ty ;;
        let child := lower_ast cs k vs types in
        match node with
        | DRecord "CParameterRef" [slot;_] =>
            i <- CompilationKernelDecode.nat32 slot ;; if local_type types t i then Some (Local t i) else None
        | DRecord "CIntLiteral" [DInt z] => if fits t z then Some (Literal t z) else None
        | DRecord "CBinary" [op;DList [a;b]] =>
            n <- natural op ;; code <- ast_binary_code n ;; x <- child a ;; y <- child b ;; binary_lower t code false x y
        | DRecord "CNegation" [DList [a]] => x <- child a ;; not_lower t x
        | DRecord "CMinus" [DList [a]] => x <- child a ;; minus_lower t x
        | DRecord "CConditional" [DList [c;a;b]] =>
            x <- child c ;; y <- child a ;; z <- child b ;;
            if same_result boolean_type x then select_candidate t x y z else None
        | DRecord "CConversion" [DList [a];_;DBool false;DBool false] => x <- child a ;; convert_lower t x
        | DRecord "CEntryValue" [DList [a]] => x <- child a ;; exact_result t x
        | DRecord "CInitializedRead" [DList [guard;a];_] =>
            c <- child guard ;; x <- child a ;;
            match c with Literal ty z =>
              if same_type ty boolean_type && Z.eqb z 1 then exact_result t x else None
            | _ => None end
        | DRecord "CPlaceVersion" [id;place;DList [value;body];declared] =>
            x <- child value ;; u <- ast_type declared ;; bound <- exact_result u x ;;
            y <- lower_ast cs k (Version id place bound::vs) types body ;;
            r <- exact_result t y ;; Some (CompilationScalarCalls.sequence t bound r)
        | DRecord "CPlaceRef" [id;place] =>
            v <- find_version k id place vs ;; exact_result t (version_value v)
        | DRecord "CCall" [symbol;_;arguments;DList [];DNone;DNone;DBytes [];DList [];DNone;DBool false] =>
            c <- find_callee k symbol cs ;; xs <- list_of child arguments ;; call_lower t c xs
        | _ => None end
    | _ => None end
  end.
Definition ast_parameter_type d := match d with DRecord "CParameter" [_;t;DNat 0%N] => ast_type t | _ => None end.
Definition absent tag i f := match field tag i f with Some DNone => true | _ => false end.
Definition empty tag i f := match field tag i f with Some (DList []) => true | _ => false end.
Definition boolean_field tag i expected d := match field tag i d with Some (DBool b) => Bool.eqb b expected | _ => false end.
(* A site is a call of a function already lowered. Its body is an expression of
   this fragment and its own sites are calls of the same kind, so none ends by
   an exception. Any other site, or one another object's lifetime depends on,
   is refused. *)
Definition silent_site (cs : list callee) fuel d := match d with
  | DRecord "CExposedCall" [symbol;_;DBytes [];_;DBytes [];DNat 0%N;DBytes []] =>
      match find_callee fuel symbol cs with Some _ => true | None => false end
  | _ => false end.
Definition silent_sites cs fuel f := match field "CFunction" WireField.CFunction.throwing_sites f with
  | Some (DList sites) => forallb (silent_site cs fuel) sites | _ => false end.
Definition ast_body_ready cs fuel f := boolean_field "CFunction" WireField.CFunction.has_body true f &&
  absent "CFunction" WireField.CFunction.body_rejection f && absent "CFunction" WireField.CFunction.written_effect f && absent "CFunction" WireField.CFunction.hidden_state f && absent "CFunction" WireField.CFunction.member_rejection f &&
  absent "CFunction" WireField.CFunction.dispatch f && absent "CFunction" WireField.CFunction.constructed f && empty "CFunction" WireField.CFunction.object_premises f && absent "CFunction" WireField.CFunction.destructed f &&
  empty "CFunction" WireField.CFunction.unsafe_throwing f && silent_sites cs fuel f && empty "CFunction" WireField.CFunction.exposed_calls f && empty "CFunction" WireField.CFunction.unsafe_regions f && empty "CFunction" WireField.CFunction.ghost_errors f &&
  empty "CFunction" WireField.CFunction.ghost_calls f && boolean_field "CFunction" WireField.CFunction.resource_program false f && boolean_field "CFunction" WireField.CFunction.resource_refusal false f.
Definition ast_body cs fuel f : option scalar_body :=
  if ast_body_ready cs fuel f then
    ps <- field "CFunction" WireField.CFunction.parameters f ;; ts <- list_of ast_parameter_type ps ;;
    ty <- field "CFunction" WireField.CFunction.result f ;; t <- ast_type ty ;;
    returned <- field "CFunction" WireField.CFunction.returned_value f ;;
    match returned with DSome body => e <- lower_ast cs fuel [] ts body ;; r <- exact_result t e ;; Some (ScalarBody ts t r)
    | _ => None end
  else None.
Theorem ast_body_sites_called : forall cs fuel f b, ast_body cs fuel f = Some b -> exists sites,
  field "CFunction" WireField.CFunction.throwing_sites f = Some (DList sites) /\
  forall d, In d sites -> exists c rest, In c cs /\ d = DRecord "CExposedCall" (callee_symbol c::rest).
Proof.
  intros cs fuel f b E. unfold ast_body in E. destruct (ast_body_ready cs fuel f) eqn:R; [|discriminate]. clear E.
  unfold ast_body_ready in R. repeat rewrite andb_true_iff in R.
  assert (S : silent_sites cs fuel f = true) by tauto. clear R. unfold silent_sites in S.
  destruct (field "CFunction" WireField.CFunction.throwing_sites f) as [d|]; [|discriminate].
  destruct d as [|sites| | | | | |]; try discriminate. exists sites. split; [reflexivity|].
  intros d I. rewrite forallb_forall in S. specialize (S d I). unfold silent_site in S.
  repeat match type of S with
  | (match ?x with _ => _ end) = true => destruct x eqn:?; try discriminate S
  end.
  match goal with H : find_callee _ _ _ = Some ?c |- _ =>
    unfold find_callee in H; apply find_some in H as [In_ M]; apply WireEquality.equal_sound in M; subst; eauto end.
Qed.
Definition int_type_dec : forall a b : integer_type, {a=b}+{a<>b}.
Proof. decide equality; [apply Bool.bool_dec|apply Nat.eq_dec]. Defined.
Definition operation_dec : forall a b : CoreMachineOperations.operation, {a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition comparison_dec : forall a b : comparison, {a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition expression_dec : forall a b : expression, {a=b}+{a<>b}.
Proof. decide equality; try apply int_type_dec; try apply Z.eq_dec; try apply Nat.eq_dec; try apply operation_dec; apply comparison_dec. Defined.
Definition body_dec : forall a b : scalar_body, {a=b}+{a<>b}.
Proof. decide equality; try apply expression_dec; try apply int_type_dec; apply list_eq_dec, int_type_dec. Defined.
Definition validate_bodies cs fuel ast vir : option scalar_body :=
  x <- ast_body cs fuel ast ;; y <- lower_body cs fuel vir ;;
  if body_dec x y then Some x else None.
Theorem validate_bodies_exact : forall cs fuel ast vir body,
  validate_bodies cs fuel ast vir = Some body -> ast_body cs fuel ast = Some body /\ lower_body cs fuel vir = Some body.
Proof.
  intros cs fuel ast vir body E. unfold validate_bodies, RefinementWire.bind in E.
  destruct (ast_body cs fuel ast) as [x|] eqn:X; [|discriminate]. destruct (lower_body cs fuel vir) as [y|] eqn:Y; [|discriminate].
  destruct (body_dec x y) as [B|B]; [|discriminate]. inversion E; subst. auto.
Qed.
Definition symbol_matches fuel v a := match field "VFunction" WireField.VFunction.symbol_usr v,field "CFunction" WireField.CFunction.usr a with
  | Some x,Some y => WireEquality.equal fuel x y | _,_ => false end.
Definition find_ast fuel unit v := match field "CTranslationUnit" WireField.CTranslationUnit.functions unit with
  | Some (DList fs) => CompilationReplay.select (symbol_matches fuel v) fs | _ => None end.
Record validated_function := ValidatedFunction { symbol : datum; validated_body : scalar_body }.
Definition validate_function cs fuel unit v : option validated_function :=
  id <- field "VFunction" WireField.VFunction.symbol_usr v ;; a <- find_ast fuel unit v ;; b <- validate_bodies cs fuel a v ;; Some (ValidatedFunction id b).
Theorem validated_function_origin : forall cs fuel unit v f,
  validate_function cs fuel unit v = Some f -> exists a,
  find_ast fuel unit v = Some a /\ ast_body cs fuel a = Some (validated_body f) /\ lower_body cs fuel v = Some (validated_body f).
Proof.
  intros cs fuel unit v f E. unfold validate_function, RefinementWire.bind in E.
  destruct (field "VFunction" WireField.VFunction.symbol_usr v) as [id|]; [|discriminate]. destruct (find_ast fuel unit v) as [a|] eqn:A; [|discriminate].
  destruct (validate_bodies cs fuel a v) as [b|] eqn:B; [|discriminate]. inversion E; subst. exists a. simpl.
  apply validate_bodies_exact in B. auto.
Qed.
Definition eval_ast_function cs fuel a args := b <- ast_body cs fuel a ;; invoke b args.
Definition eval_vir_function cs fuel v args := b <- lower_body cs fuel v ;; invoke b args.
Theorem validated_execution_equivalent : forall cs fuel a v b args,
  validate_bodies cs fuel a v = Some b -> eval_ast_function cs fuel a args = eval_vir_function cs fuel v args.
Proof.
  intros. apply validate_bodies_exact in H as [A V]. unfold eval_ast_function,eval_vir_function. now rewrite A,V.
Qed.
Theorem validated_execution_correct : forall cs fuel a v b args Q,
  validate_bodies cs fuel a v = Some b -> body_precondition b args Q ->
  exists result, eval_ast_function cs fuel a args = Some result /\ eval_vir_function cs fuel v args = Some result /\ Q result.
Proof.
  intros cs fuel a v b args Q E W. apply validate_bodies_exact in E as [A V].
  apply body_precondition_exact in W as [r [R Qr]]. exists r. unfold eval_ast_function,eval_vir_function. rewrite A,V. simpl. auto.
Qed.
(* The functions a body may call, in the order the unit defines them. A
   function enters once its own body has been validated against the entries
   before it, with its precondition read as one Boolean; one that does not
   leaves the table as it was, and a call of it is refused. *)
Definition callee_precondition_of cs fuel ts f : option expression :=
  match field "VFunction" WireField.VFunction.contract f with
  | Some DNone => Some (Literal boolean_type 1)
  | Some (DSome (DRecord "VContract" [DList pre;DList [];_;_;_;_])) =>
    es <- decode_list (fun d => e <- lower_in cs fuel [] ts d ;; exact_result boolean_type e) pre ;;
    Some (fold_right And (Literal boolean_type 1) es)
  | _ => None end.
Definition callee_entry cs fuel unit f : option callee :=
  v <- validate_function cs fuel unit f ;;
  p <- callee_precondition_of cs fuel (argument_types (validated_body v)) f ;;
  Some (Callee (symbol v) p (validated_body v)).
Fixpoint callee_table fuel unit cs fs := match fs with
  | [] => cs
  | f::rest => callee_table fuel unit (match callee_entry cs fuel unit f with Some c => c::cs | None => cs end) rest end.
Definition callees fuel unit m := match field "VModule" WireField.VModule.functions m with
  | Some (DList fs) => callee_table fuel unit [] fs | _ => [] end.
(* Every entry is a function of the unit, validated against a table that did
   not hold it: a body has no meaning of its own assumed while it is lowered. *)
Theorem callee_table_origin : forall fuel unit fs cs c,
  In c (callee_table fuel unit cs fs) -> In c cs \/ exists before f,
    In f fs /\ callee_entry before fuel unit f = Some c /\
    (forall x, In x before -> In x (callee_table fuel unit cs fs)).
Proof.
  intros fuel unit fs. induction fs as [|f fs IH]; intros cs c I; cbn [callee_table] in I |- *; [left; exact I|].
  assert (Kept : forall gs table x, In x table -> In x (callee_table fuel unit table gs)).
  { intros gs. induction gs as [|g gs IHg]; intros table x X; cbn [callee_table]; [exact X|].
    apply IHg. destruct (callee_entry table fuel unit g); [right|]; exact X. }
  apply IH in I. destruct I as [I|[before [g [G [E B]]]]].
  - destruct (callee_entry cs fuel unit f) as [entry|] eqn:E; [|left; exact I].
    destruct I as [I|I]; [|left; exact I]. subst entry. right. exists cs,f.
    split; [left; reflexivity|]. split; [exact E|]. intros x X. apply Kept. right. exact X.
  - right. exists before,g. split; [right; exact G|]. split; [exact E|exact B].
Qed.
Theorem callee_entry_exact : forall cs fuel unit f c,
  callee_entry cs fuel unit f = Some c -> exists v,
  validate_function cs fuel unit f = Some v /\ callee_symbol c = symbol v /\ callee_body c = validated_body v /\
  callee_precondition_of cs fuel (argument_types (validated_body v)) f = Some (callee_precondition c).
Proof.
  intros cs fuel unit f c E. unfold callee_entry,RefinementWire.bind in E.
  destruct (validate_function cs fuel unit f) as [v|]; [|discriminate].
  destruct (callee_precondition_of cs fuel (argument_types (validated_body v)) f) as [p|] eqn:P; [|discriminate].
  inversion E; subst c. exists v. auto.
Qed.
End CompilationAstVir.
