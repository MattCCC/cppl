(* Selection can fold a Boolean literal, drop identical arms, or exchange
   the arms when the condition is a single negation. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelFactSteps NativeKernelReader NativeKernelWork NativeKernelReading NativeKernelRendering
  NativeKernelTreeCopies NativeKernelPrimitiveResults NativeKernelContext NativeKernelPrimitiveStart NativeKernelPredicates.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* As in render, Term::primitive reads its IntType on either side of
   the vector construction. Run that construction just once. *)
Ltac select_run :=
  primitive_run; repeat (render_step; primitive_run); try solve [primitive_raise].

Ltac select_begin :=
  primitive_start;
  match goal with F : term_fits ?c /\ term_fits ?x /\ term_fits ?y /\ True |- _ =>
    destruct F as [C [X [Y _]]]; pose proof (tree_compares x y X Y) as TC
  end;
  first [rewrite enc_term_lit in * | rewrite enc_term_prim in * | match goal with H : enc_of_term _ = VObj _ _ |- _ => rewrite H in * end];
  select_run.

Lemma boolean_decided : forall w s b,
  (b = true <-> w = 1 /\ sign_number s = 1) -> same_int 1 false w s = b.
Proof.
  intros w s b H. unfold same_int.
  destruct (Nat.eqb_spec w 1); destruct s, b; cbn in *; intuition congruence.
Qed.

Ltac selected_equality :=
  match goal with E : ?b = true <-> ?x = ?y, D : ?b = _ |- _ =>
    rewrite (term_eqb_decided b x y E), D
  end.
Ltac select_result :=
  primitive_after; left;
  lazymatch goal with |- exists u, _ /\ _ /\ u = ?t => exists t end;
  unfold nprim; match goal with H : int_ty_ok _ _ = true |- _ => rewrite H end;
  cbn [negb arity List.length Nat.eqb orb].
Ltac select_finish :=
  split; [try rewrite enc_term_prim; cbn [map]; try rewrite enc_term_prim; try rewrite enc_term_lit;
    repeat match goal with H : enc_of_term _ = VObj _ _ |- _ => rewrite H end; reflexivity|];
  split; [first [assumption | split; [assumption|split; [unfold fits_size; cbn; lia|cbn [every]; tauto]]] | reflexivity].

Lemma select_lit : forall w s w' s' v x y, int_ty_ok w s = true ->
  primitive_case OSelect w s [Lit w' s' v; x; y].
Proof.
  intros w s w' s' v x y Ok. select_begin.

  all: try solve [cbn [term_fits] in C; unfold fits_wide in C; lia].
  all: select_result; unfold Normalize.select;
    match goal with E : ?b = true <-> (?u = 1 /\ sign_number ?s = 1), D : ?b = _ |- _ => rewrite (boolean_decided u s b E), D end;
    cbn [andb]; repeat decide_eqb; cbn [orb andb]; try selected_equality; select_finish.

Qed.

Lemma select_general : forall w s c i v x y, enc_of_term c = VObj C_Term [(F_node,VAlt i v)] ->
  has_type (RClass C_Literal) v = false -> has_type (RClass C_Prim) v = false ->
  Normalize.select w s c x y = if term_eqb x y then x else Prim OSelect w s [c; x; y].
Proof.
  intros w s c i v x y E H1 H2. destruct c; try reflexivity; injection E as _ <-; discriminate.
Qed.

Lemma select_other : forall w s c i v x y, int_ty_ok w s = true ->
  enc_of_term c = VObj C_Term [(F_node,VAlt i v)] ->
  has_type (RClass C_Literal) v = false -> has_type (RClass C_Prim) v = false ->
  primitive_case OSelect w s [c; x; y].
Proof.
  intros w s c i v x y Ok Ec Nl Np. select_begin.

  all: try solve [cbn [term_fits] in C; unfold fits_size in C; lia].

  all: select_result; rewrite (select_general w s _ _ _ x y Ec Nl Np); selected_equality; select_finish.
Qed.

Lemma inverted_op : forall o, Z.of_nat (op_number o) = 7%Z -> o = ONot.
Proof. intros []; cbn; congruence. Qed.

Lemma select_unchanged : forall w s o a b ts x y,
  term_eqb x y = false -> (Z.of_nat (op_number o) <> 7%Z \/ Z.of_nat (List.length ts) <> 1%Z) ->
  Normalize.select w s (Prim o a b ts) x y = Prim OSelect w s [Prim o a b ts; x; y].
Proof.
  intros w s o a b ts x y Eq R. cbn [Normalize.select]. rewrite Eq.
  destruct o; try reflexivity. destruct ts as [|c [|d ts]]; try reflexivity. destruct R; exfalso; apply H; reflexivity.
Qed.

Lemma select_prim : forall w s op' w' s' ts x y, int_ty_ok w s = true ->
  primitive_case OSelect w s [Prim op' w' s' ts; x; y].
Proof.
  intros w s op' w' s' ts x y Ok. select_begin.

  all: try solve [cbn [term_fits] in C; unfold fits_size, fits_wide in C; lia].

  all: try (match goal with H : Z.of_nat (op_number _) = 7%Z, Ls : Z.of_nat (List.length _) = 1%Z |- wp _ _ _ _ =>
    apply inverted_op in H; subst op'; destruct ts as [|t [|t' ts]]; cbn [List.length] in Ls; try lia;
    destruct C as [Wc [Sc [T _]]];
    cbn [root member path version List.app map]; select_run end).
  all: select_result; first [rewrite select_unchanged; [select_finish | selected_equality; reflexivity | tauto]
    | cbn [Normalize.select]; selected_equality; select_finish].

Qed.

Lemma primitive_select : forall w s c x y, int_ty_ok w s = true -> primitive_case OSelect w s [c; x; y].
Proof.
  intros w s c x y Ok. destruct c;
    first [apply select_lit, Ok | apply select_prim, Ok |
      eapply select_other; [exact Ok | unfold enc_of_term, enc_term; cbn [native_of_term enc_term_node]; reflexivity | reflexivity | reflexivity]].
Qed.
