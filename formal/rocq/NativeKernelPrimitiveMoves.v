(* By-value calls in normalize_primitive with arguments moved from operands. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelFactSteps NativeKernelReader NativeKernelWork NativeKernelReading NativeKernelRendering
  NativeKernelTreeCopies NativeKernelPrimitiveResults NativeKernelContext NativeKernelPredicates NativeKernelFloatValues NativeKernelPrimitiveStart.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name := ltac:(function_number "kernel/src/arithmetic.cpp" name 0) (only parsing).

(* Move arguments from the caller before invoking a specification for the
   corresponding prvalues. The two executions agree at every depth. *)
Lemma wp_prepared : forall refuse i args args' Q E s t,
  (forall call d, kernel_body refuse call i args d s = kernel_body refuse call i args' d t) ->
  wp (kernel refuse i args') Q E t -> wp (kernel refuse i args) Q E s.
Proof.
  intros refuse i args args' Q E s t A [o [[k R] H]]. exists o. split; [|exact H]. exists k.
  intros d L. rewrite <- (R d L). destruct d; [reflexivity|]. apply A.
Qed.

Lemma moved_term : forall refuse p x M M' n d,
  fetch M p = Some (enc_of_term x) -> assign false M p (moved_from (enc_of_term x)) = Some M' ->
  into refuse kernel_layout (RClass C_Term) (RMove p) d (State M n) =
    Some (Returned (State M' n) (enc_of_term x)).
Proof.
  intros refuse p x M M' n d F A.
  cbv beta iota delta [into obtain load chain memory]. rewrite F.
  cbn [enc_of_term enc_term is_scalar]. unfold store. cbn [memory].
  rewrite A. reflexivity.
Qed.

Lemma prepared_term : forall refuse p x M M' n d (k : value -> exec rv),
  fetch M p = Some (enc_of_term x) -> assign false M p (moved_from (enc_of_term x)) = Some M' ->
  (chain (into refuse kernel_layout (RClass C_Term) (RMove p)) k) d (State M n) =
    (chain (into refuse kernel_layout (RClass C_Term) (RVal (enc_of_term x))) k) d (State M' n).
Proof.
  intros refuse p x M M' n d k F A. unfold chain. rewrite (moved_term _ _ _ _ _ _ _ F A). reflexivity.
Qed.

Ltac prepare_call :=
  eapply wp_prepared; [|eassumption]; intros call d;
  lazymatch goal with |- kernel_body ?r _ ?i ?xs _ ?a = kernel_body _ _ _ ?ys _ ?b =>
    let u := residual_body r call i xs in let v := residual_body r call i ys in change (u d a = v d b)
  end.

Lemma move_negate : forall refuse p x M M' n Q E,
  fetch M p = Some (enc_of_term x) -> assign false M p (moved_from (enc_of_term x)) = Some M' ->
  wp (kernel refuse (here "negate") [RVal (enc_of_term x)]) Q E (State M' n) ->
  wp (kernel refuse (here "negate") [RMove p]) Q E (State M n).
Proof.
  intros refuse p x M M' n Q E F A H. prepare_call.
  apply prepared_term; assumption.
Qed.

Lemma bound_int : forall refuse t w s M n d (k : place -> exec rv),
  fetch M t = Some (V_int w s) ->
  bind_reference refuse kernel_layout (RClass C_IntType) (RLoc t) k d (State M n) = k t d (State M n).
Proof.
  intros. cbv beta iota delta [bind_reference chain peek memory]. rewrite H. reflexivity.
Qed.

Lemma bound_op : forall refuse a o M n d,
  fetch M a = Some (VEnum E_PrimOp (Z.of_nat (op_number o))) ->
  into refuse kernel_layout (REnum E_PrimOp) (RLoc a) d (State M n) =
    Some (Returned (State M n) (VEnum E_PrimOp (Z.of_nat (op_number o)))).
Proof.
  intros. cbv beta iota delta [into obtain load chain memory]. rewrite H. reflexivity.
Qed.

Lemma under_cell : forall v n M M' d (k f : place -> exec rv),
  k (at_cell n) d (State ((n, Cell 0 v) :: M) (S n)) = f (at_cell n) d (State ((n, Cell 0 v) :: M') (S n)) ->
  with_cell v k d (State M n) = with_cell v f d (State M' n).
Proof. intros. unfold with_cell. cbn [next memory]. rewrite H. reflexivity. Qed.

Lemma chain_pair : forall (a b : exec value) (k f : value -> exec rv) v d r s r' s',
  a d r = Some (Returned r' v) -> b d s = Some (Returned s' v) ->
  k v d r' = f v d s' -> chain a k d r = chain b f d s.
Proof. intros. unfold chain. rewrite H, H0. exact H1. Qed.

Lemma move_conversion : forall refuse t w s p x M M' n Q E,
  fetch M t = Some (V_int w s) ->
  fetch M p = Some (enc_of_term x) -> assign false M p (moved_from (enc_of_term x)) = Some M' ->
  fetch M' t = Some (V_int w s) ->
  wp (kernel refuse (here "conversion") [RLoc t; RVal (enc_of_term x)]) Q E (State M' n) ->
  wp (kernel refuse (here "conversion") [RLoc t; RMove p]) Q E (State M n).
Proof.
  intros refuse t w s p x M M' n Q E T F A T' H. prepare_call.
  rewrite (bound_int _ _ _ _ _ _ _ _ T), (bound_int _ _ _ _ _ _ _ _ T'). apply prepared_term; assumption.
Qed.

Lemma move_less : forall refuse t w s p x q y M N M' n Q E,
  fetch M t = Some (V_int w s) ->
  fetch M p = Some (enc_of_term x) -> assign false M p (moved_from (enc_of_term x)) = Some N ->
  fetch N q = Some (enc_of_term y) -> assign false N q (moved_from (enc_of_term y)) = Some M' ->
  fetch M' t = Some (V_int w s) -> root q < n ->
  wp (kernel refuse (here "less") [RLoc t; RVal (enc_of_term x); RVal (enc_of_term y)]) Q E (State M' n) ->
  wp (kernel refuse (here "less") [RLoc t; RMove p; RMove q]) Q E (State M n).
Proof.
  intros refuse t w s p x q y M N M' n Q E T F A G B T' R H. prepare_call.
  rewrite (bound_int _ _ _ _ _ _ _ _ T), (bound_int _ _ _ _ _ _ _ _ T').
  eapply chain_pair; [apply (moved_term _ _ _ _ _ _ _ F A) | reflexivity |].
  apply under_cell. apply prepared_term.
  - rewrite fetch_there by lia. exact G.
  - apply assign_there; [lia | exact B].
Qed.

Lemma move_repr : forall refuse a o t w s p x y M M' n Q E,
  fetch M a = Some (VEnum E_PrimOp (Z.of_nat (op_number o))) ->
  fetch M t = Some (V_int w s) ->
  fetch M p = Some (V_terms [x; y]) -> assign false M p (V_terms []) = Some M' ->
  fetch M' a = Some (VEnum E_PrimOp (Z.of_nat (op_number o))) ->
  fetch M' t = Some (V_int w s) -> root t < n -> root p < n ->
  wp (kernel refuse (here "representability") [RLoc a; RLoc t; RVal (V_terms [x; y])]) Q E (State M' n) ->
  wp (kernel refuse (here "representability") [RLoc a; RLoc t; RMove p]) Q E (State M n).
Proof.
  intros refuse a o t w s p x y M M' n Q E O T F A O' T' Rt Rp H. prepare_call.
  eapply chain_pair; [apply (bound_op _ _ _ _ _ _ O) | apply (bound_op _ _ _ _ _ _ O') |].
  apply under_cell. erewrite bound_int by (rewrite fetch_there by lia; exact T).
  erewrite bound_int by (rewrite fetch_there by lia; exact T').
  eapply chain_pair with (v:=V_terms [x; y]) (r':=State ((n, Cell 0 (VEnum E_PrimOp (Z.of_nat (op_number o)))) :: M') (S n));
    [|reflexivity| reflexivity].
  cbv beta iota delta [into obtain load chain memory store].
  rewrite fetch_there by lia. rewrite F. cbn [is_scalar moved_from memory].
  erewrite assign_there; [reflexivity |lia |exact A].
Qed.

Ltac primitive_continue spec :=
  let m := fresh "m" in let a := fresh "result" in let Lm := fresh "Lm" in let Y := fresh "Y" in
  let e := fresh "e" in let E := fresh "E" in
  eapply wp_pure;
    [ spec | intros m a Lm Y; unfold yields in Y; subst a; cbv beta iota; primitive_run; try solve [primitive_raise]
      | intros m e Lm E; cbv beta iota; primitive_run; try solve [primitive_raise] ].
Ltac primitive_done t :=
  primitive_after; left; exists t; split; [reflexivity|]; split;
    [|unfold nprim; match goal with H : int_ty_ok _ _ = true |- _ => rewrite H; reflexivity end].

Lemma primitive_not : forall w s x, int_ty_ok w s = true -> primitive_case ONot w s [x].
Proof.
  intros w s x Ok. primitive_start.
  all: destruct F as [X _]; primitive_run; try solve [primitive_raise].
  all: eapply move_negate with (x:=x); [own_fetch | assign_tac |].
  all: primitive_continue ltac:(eapply negate_spec; [below_tac | exact X]).
  all: primitive_done (Normalize.negate x); apply negate_fits, X.
Qed.

Lemma primitive_convert : forall w s x, int_ty_ok w s = true -> primitive_case OConvert w s [x].
Proof.
  intros w s x Ok. primitive_start.
  all: destruct F as [X _]; primitive_run; try solve [primitive_raise].
  all: eapply move_conversion with (w:=w) (s:=s) (x:=x); [own_fetch | own_fetch | assign_tac | own_fetch |].
  all: primitive_continue ltac:(eapply conversion_spec; [below_tac | cbn [gives memory]; own_fetch | exact Ok | exact W | exact X]).
  all: primitive_done (Normalize.convert w s x); apply convert_fits; assumption.
Qed.

Ltac primitive_fits_case operation w s lhs rhs :=
  primitive_start;
  match goal with F : term_fits lhs /\ term_fits rhs /\ True |- _ => destruct F as [X [Y _]] end;
  primitive_run; try solve [primitive_raise];
  (eapply move_repr with (w:=w) (s:=s) (o:=operation) (x:=lhs) (y:=rhs);
    [own_fetch | own_fetch | own_fetch | assign_tac | own_fetch | own_fetch | cbn [root at_cell]; lia | cbn [root at_cell]; lia |]);
  primitive_continue ltac:(eapply (representability_spec NativeKernelDescriptions.describe_type_spec);
    [below_tac | cbn [gives memory]; own_fetch | cbn [gives memory]; own_fetch | assumption | assumption | assumption | assumption | cbn; tauto]);
  primitive_done (Normalize.fits w s operation lhs rhs); apply representability_fits; assumption.

Lemma primitive_fits : forall o w s x y, int_ty_ok w s = true ->
  In o [AddFits; SubFits; MulFits] -> primitive_case o w s [x; y].
Proof.
  intros o w s x y Ok H. destruct H as [<-|[<-|[<-|[]]]].
  - primitive_fits_case AddFits w s x y.
  - primitive_fits_case SubFits w s x y.
  - primitive_fits_case MulFits w s x y.
Qed.

Ltac primitive_comparison w s lhs rhs :=
  primitive_start;
  match goal with F : term_fits _ /\ term_fits _ /\ True |- _ => destruct F as [X [Y _]] end;
  primitive_run; try solve [primitive_raise];
  (eapply move_less with (w:=w) (s:=s) (x:=lhs) (y:=rhs);
    [own_fetch | own_fetch | assign_tac | own_fetch | assign_tac | own_fetch | cbn [root]; lia |]);
  primitive_continue ltac:(eapply less_spec; [below_tac | cbn [gives memory]; own_fetch | assumption | assumption | assumption | assumption]);
  first [solve [primitive_done (Normalize.less w s lhs rhs); apply less_fits; assumption]
        | primitive_continue ltac:(eapply negate_spec; [below_tac | apply less_fits; assumption]);
          primitive_done (Normalize.negate (Normalize.less w s lhs rhs)); apply negate_fits, less_fits; assumption].

Lemma primitive_comparisons : forall o w s x y, int_ty_ok w s = true ->
  In o [OLt; OGt; OLe; OGe] -> primitive_case o w s [x; y].
Proof.
  intros o w s x y Ok H. destruct H as [<-|[<-|[<-|[<-|[]]]]].
  - primitive_comparison w s x y.
  - primitive_comparison w s y x.
  - primitive_comparison w s y x.
  - primitive_comparison w s x y.
Qed.
