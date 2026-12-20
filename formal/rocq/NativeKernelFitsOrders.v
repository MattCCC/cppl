(* The primitive receives its vector by move. Both calls below
   run the chosen representability body, including parameter setup. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelFactSteps NativeKernelReader NativeKernelWork NativeKernelReading NativeKernelRendering
  NativeKernelTreeCopies NativeKernelPrimitiveResults NativeKernelContext NativeKernelPrimitiveStart NativeKernelPolynomial
  NativeKernelPrimitiveMoves NativeKernelPrimitiveArithmetic NativeKernelComparison NativeKernelPredicates
  NativeCxxOperandSelection NativeKernelHelperSelection NativeKernelDivisionOrder NativeKernelComparisonMoves
  NativeKernelPrimitiveDivision NativeKernelNormalizerTargets NativeKernelNormalizerStep NativeKernelIntegerOrders
  NativeKernelDivisionOrders NativeKernelListOrder NativeKernelRepresentOrder.
Import ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Lemma selected_prepared : forall (left right : exec rv) Q E s t,
  (forall d, left d s = right d t) ->
  wp right Q E t -> wp left Q E s.
Proof.
  intros left right Q E s t Same [o [[k R] H]].
  exists o. split; [|exact H]. exists k. intros d L. rewrite Same. apply R, L.
Qed.

Lemma selected_move_repr : forall pick refuse a o t w s p x y M M' n Q E,
  fetch M a = Some (VEnum E_PrimOp (Z.of_nat (op_number o))) ->
  fetch M t = Some (V_int w s) ->
  fetch M p = Some (V_terms [x; y]) -> assign false M p (V_terms []) = Some M' ->
  fetch M' a = Some (VEnum E_PrimOp (Z.of_nat (op_number o))) ->
  fetch M' t = Some (V_int w s) -> root t < n -> root p < n ->
  wp (helper_call represent_body pick refuse [RLoc a; RLoc t; RVal (V_terms [x; y])]) Q E (State M' n) ->
  wp (helper_call represent_body pick refuse [RLoc a; RLoc t; RMove p]) Q E (State M n).
Proof.
  intros pick refuse a o t w s p x y M M' n Q E O T F A O' T' Rt Rp H. eapply selected_prepared with
    (right:=helper_call represent_body pick refuse [RLoc a;RLoc t;RVal (V_terms [x;y])])
    (t:=State M' n); [|exact H]. intros d.
  lazymatch goal with
  | |- ?u d ?r = ?v d ?s =>
      let l := eval lazy beta iota zeta delta [helper_call grouped_body represent_body] in u in
      let g := eval lazy beta iota zeta delta [helper_call grouped_body represent_body] in v in
      change (l d r = g d s)
  end.
  eapply chain_pair; [apply (bound_op _ _ _ _ _ _ O) | apply (bound_op _ _ _ _ _ _ O') |].
  apply under_cell. erewrite bound_int by (rewrite fetch_there by lia; exact T).
  erewrite bound_int by (rewrite fetch_there by lia; exact T').
  eapply chain_pair with (v:=V_terms [x; y]) (r':=State ((n, Cell 0 (VEnum E_PrimOp (Z.of_nat (op_number o)))) :: M') (S n));
    [|reflexivity| reflexivity].
  cbv beta iota delta [into obtain load chain memory store].
  rewrite fetch_there by lia. rewrite F. cbn [is_scalar moved_from memory].
  erewrite assign_there; [reflexivity |lia |exact A].
Qed.

Definition fits_code (E : platform) :
    normalizer -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c d e =>
          kernel_body E (kernel E) int_normal_id [a;b;c;d;e]) in
        let body := eval residual in src in
        let test := constr:(kernel E (arith_id "representability")) in
        let lifted := eval pattern test in body in
        lazymatch lifted with ?f _ => exact f end).

Lemma original_fits : forall E a b c d e,
  fits_code E (kernel E (arith_id "representability")) a b c d e =
  kernel_body E (kernel E) int_normal_id [a;b;c;d;e].
Proof. reflexivity. Qed.

Definition fits_dispatch (pick : selection) : dispatch :=
  fun E i args =>
    if Pos.eqb i int_normal_id then
      match args with
      | [a;b;c;d;e] => fits_code E (helper_call represent_body pick E) a b c d e
      | _ => undefined
      end
    else kernel E i args.

Ltac enter_fits :=
  lazymatch goal with
  | |- wp (fits_dispatch ?pick ?E _ [?a;?b;?c;?d;?e]) ?Q ?X ?s =>
      let code := eval lazy beta iota zeta delta [fits_code] in
        (fits_code E (helper_call represent_body pick E) a b c d e) in
      lazymatch code with context [helper_call represent_body pick E _] =>
        change (wp code Q X s)
      end
  end.

Ltac start_fits :=
  intros refuse a b d L z g p q N n B A1 A2 [Lf D] W Len F Ne P Q Z after; subst after;
  pose proof (B _ _ P) as Pn; pose proof (B _ _ Q) as Qn;
  destruct d as [vl|r|r]; cbn [gives] in D; [subst vl | pose proof (fetch_root _ _ _ _ D B) as Rn;
    pose proof (separate_limits _ _ _ _ _ _ P (ltac:(apply no_limits_vector; apply Forall_forall; intros; apply no_limits_term)) D) as Rp;
    pose proof (separate_limits _ _ _ _ _ _ Q (ltac:(intros [|[] path] limits; discriminate)) D) as Rq | contradiction];
  cbn [every List.length map] in F, Len, P |- *;
  numerals; enter_fits; inline_terms.

Ltac selected_fits_case pick operation w s lhs rhs :=
  start_fits;
  match goal with F : term_fits lhs /\ term_fits rhs /\ True |- _ => destruct F as [X [Y _]] end;
  primitive_run; try solve [primitive_raise];
  (eapply (selected_move_repr pick) with (w:=w) (s:=s) (o:=operation) (x:=lhs) (y:=rhs);
    [own_fetch | own_fetch | own_fetch | assign_tac | own_fetch | own_fetch | cbn [root at_cell]; lia | cbn [root at_cell]; lia |]);
  primitive_continue ltac:(eapply (selected_representability pick);
    [below_tac | cbn [gives memory]; own_fetch | cbn [gives memory]; own_fetch | assumption | assumption | assumption | assumption | cbn; tauto]);
  primitive_done (Normalize.fits w s operation lhs rhs); apply representability_fits; assumption.


Lemma routed_fits : forall pick o w s x y, int_ty_ok w s = true ->
  In o [AddFits; SubFits; MulFits] -> primitive_contract o w s [x; y] (fits_dispatch pick).
Proof.
  intros pick o w s x y Ok H. destruct H as [<-|[<-|[<-|[]]]].
  - selected_fits_case pick AddFits w s x y.
  - selected_fits_case pick SubFits w s x y.
  - selected_fits_case pick MulFits w s x y.
Qed.

Definition fits_op o := match o with AddFits | SubFits | MulFits => true | _ => false end.

Definition numeric_orders cmp div fit :=
  binary_dispatch fits_op (fits_dispatch fit) (arithmetic_orders cmp div).

Theorem numeric_orders_ok : forall cmp div fit,
  integer_dispatch_ok (numeric_orders cmp div fit).
Proof.
  intros cmp div fit. apply select_binary; [apply arithmetic_orders_ok|].
  intros o w s x y Ok Test. apply routed_fits; [exact Ok|].
  destruct o; try discriminate; cbn [In]; auto.
Qed.
