(* Translation validation between the resolved production Clang AST and VIR.
   The two inputs are serialized independently. They have different enum
   orders and different node inventories. The validated executable subset
   is obtained by separately decoding each to the existing arithmetic core,
   then checking equality of the complete typed bodies and parameter order. *)
From Stdlib Require Import List String Bool Arith NArith ZArith Lia.
From CppL Require Import RefinementWire RefinementWireEquality CompilationKernelDecode CompilationVirScalar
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
Fixpoint lower_ast fuel types d : option expression :=
  match fuel with
  | O => None
  | S k => match d with
    | DRecord "CExpr" [ty;_;node] =>
        t <- ast_type ty ;;
        let child := lower_ast k types in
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
        | _ => None end
    | _ => None end
  end.
Definition ast_parameter_type d := match d with DRecord "CParameter" [_;t;DNat 0%N] => ast_type t | _ => None end.
Definition absent tag i f := match field tag i f with Some DNone => true | _ => false end.
Definition empty tag i f := match field tag i f with Some (DList []) => true | _ => false end.
Definition boolean_field tag i expected d := match field tag i d with Some (DBool b) => Bool.eqb b expected | _ => false end.
Definition ast_body_ready f := boolean_field "CFunction" WireField.CFunction.has_body true f &&
  absent "CFunction" WireField.CFunction.body_rejection f && absent "CFunction" WireField.CFunction.written_effect f && absent "CFunction" WireField.CFunction.hidden_state f && absent "CFunction" WireField.CFunction.member_rejection f &&
  absent "CFunction" WireField.CFunction.dispatch f && absent "CFunction" WireField.CFunction.constructed f && empty "CFunction" WireField.CFunction.object_premises f && absent "CFunction" WireField.CFunction.destructed f &&
  empty "CFunction" WireField.CFunction.unsafe_throwing f && empty "CFunction" WireField.CFunction.throwing_sites f && empty "CFunction" WireField.CFunction.unsafe_regions f && empty "CFunction" WireField.CFunction.ghost_errors f &&
  empty "CFunction" WireField.CFunction.ghost_calls f && boolean_field "CFunction" WireField.CFunction.resource_program false f && boolean_field "CFunction" WireField.CFunction.resource_refusal false f.
Definition ast_body fuel f : option scalar_body :=
  if ast_body_ready f then
    ps <- field "CFunction" WireField.CFunction.parameters f ;; ts <- list_of ast_parameter_type ps ;;
    ty <- field "CFunction" WireField.CFunction.result f ;; t <- ast_type ty ;;
    returned <- field "CFunction" WireField.CFunction.returned_value f ;;
    match returned with DSome body => e <- lower_ast fuel ts body ;; r <- exact_result t e ;; Some (ScalarBody ts t r)
    | _ => None end
  else None.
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
Definition validate_bodies fuel ast vir : option scalar_body :=
  x <- ast_body fuel ast ;; y <- lower_body fuel vir ;;
  if body_dec x y then Some x else None.
Theorem validate_bodies_exact : forall fuel ast vir body,
  validate_bodies fuel ast vir = Some body -> ast_body fuel ast = Some body /\ lower_body fuel vir = Some body.
Proof.
  intros fuel ast vir body E. unfold validate_bodies, RefinementWire.bind in E.
  destruct (ast_body fuel ast) as [x|] eqn:X; [|discriminate]. destruct (lower_body fuel vir) as [y|] eqn:Y; [|discriminate].
  destruct (body_dec x y) as [B|B]; [|discriminate]. inversion E; subst. auto.
Qed.
Definition symbol_matches fuel v a := match field "VFunction" WireField.VFunction.symbol_usr v,field "CFunction" WireField.CFunction.usr a with
  | Some x,Some y => WireEquality.equal fuel x y | _,_ => false end.
Definition find_ast fuel unit v := match field "CTranslationUnit" WireField.CTranslationUnit.functions unit with
  | Some (DList fs) => CompilationReplay.select (symbol_matches fuel v) fs | _ => None end.
Record validated_function := ValidatedFunction { symbol : datum; validated_body : scalar_body }.
Definition validate_function fuel unit v : option validated_function :=
  id <- field "VFunction" WireField.VFunction.symbol_usr v ;; a <- find_ast fuel unit v ;; b <- validate_bodies fuel a v ;; Some (ValidatedFunction id b).
Theorem validated_function_origin : forall fuel unit v f,
  validate_function fuel unit v = Some f -> exists a,
  find_ast fuel unit v = Some a /\ ast_body fuel a = Some (validated_body f) /\ lower_body fuel v = Some (validated_body f).
Proof.
  intros fuel unit v f E. unfold validate_function, RefinementWire.bind in E.
  destruct (field "VFunction" WireField.VFunction.symbol_usr v) as [id|]; [|discriminate]. destruct (find_ast fuel unit v) as [a|] eqn:A; [|discriminate].
  destruct (validate_bodies fuel a v) as [b|] eqn:B; [|discriminate]. inversion E; subst. exists a. simpl.
  apply validate_bodies_exact in B. auto.
Qed.
Definition eval_ast_function fuel a args := b <- ast_body fuel a ;; invoke b args.
Definition eval_vir_function fuel v args := b <- lower_body fuel v ;; invoke b args.
Theorem validated_execution_equivalent : forall fuel a v b args,
  validate_bodies fuel a v = Some b -> eval_ast_function fuel a args = eval_vir_function fuel v args.
Proof.
  intros. apply validate_bodies_exact in H as [A V]. unfold eval_ast_function,eval_vir_function. now rewrite A,V.
Qed.
Theorem validated_execution_correct : forall fuel a v b args Q,
  validate_bodies fuel a v = Some b -> body_precondition b args Q ->
  exists result, eval_ast_function fuel a args = Some result /\ eval_vir_function fuel v args = Some result /\ Q result.
Proof.
  intros fuel a v b args Q E W. apply validate_bodies_exact in E as [A V].
  apply body_precondition_exact in W as [r [R Qr]]. exists r. unfold eval_ast_function,eval_vir_function. rewrite A,V. simpl. auto.
Qed.
End CompilationAstVir.
