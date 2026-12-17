(* kernel/src/float_terms.cpp: normalize_float_primitive, whose operands are
   moved in, on operands of the wrong number; and the steps of its proofs. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps NativeKernelFloatFold.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/float_terms.cpp" name nth) (only parsing).

(* normalize_float_primitive: the operands are moved in. *)
Definition normalizes (o : fop) (T : ty) (ts : list term) : Prop := forall refuse a b g p N n,
  below n N -> gives N a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives N b (enc_ty T) ->
  ty_fits T -> fits_size (List.length ts) -> every term_fits ts ->
  lookup p N = Some (Cell g (VVec (RClass C_Term) (map enc_of_term ts))) ->
  let after t := exists g', (n <= next t)%nat /\ memory t = update p (Cell g' (VVec (RClass C_Term) [])) N in
  wp (kernel refuse (here "normalize_float_primitive" 0) [a; b; RMove (at_cell p)])
    (fun t r => after t /\ expects (RClass C_Term) enc_of_term (fun u => term_fits u /\ u = nfprim o T ts) r)
    (fun t e => (if annotation_refused refuse n b T then t = State N (S (S n)) else after t) /\
                only_allocation e) (State N n).

Ltac normalized :=
  cbv beta; split; [eexists; split; [cbn [next]; lia | cbn [memory]; reflexivity] |].
Ltac normalized_error := normalized; right; eexists; split; [reflexivity|]; do 2 eexists; split; [|reflexivity]; lia.
(* An exception: allocation failure only, with the operands moved. *)
Ltac normalized_raised :=
  match goal with D : annotation_refused _ _ _ _ = false |- _ => rewrite D end;
  normalized; first [reflexivity | assumption].
(* A unary operation on an operand that is not a float literal does not fold. *)
Lemma fold1_open : forall o T a d, flit_bits a = None -> o <> FOfInt -> fold1 o T a d = d.
Proof. intros o T a d N O. destruct a; try discriminate N; destruct o, T; try reflexivity; contradiction. Qed.
Lemma nfprim_open : forall o T a, flit_bits a = None -> o <> FOfInt -> nfprim o T [a] = FPrim o T [a].
Proof. intros o T a N O. exact (fold1_open o T a _ N O). Qed.
(* What the model's normal form is, by the decisions taken. *)
Ltac known_forms :=
  repeat match goal with
  | H : flit_bits ?a = None |- context [nfprim ?o ?T [?a]] => rewrite (nfprim_open o T a H) by discriminate
  end;
  cbn [nfprim flit_bits fold1 fold2 order2 map]; rewrite ?tlt_reverse;
  repeat match goal with
  | H : ?e = _ |- context [?e] => lazymatch e with flit_bits _ => rewrite H | tcmp _ _ => rewrite H end
  end;
  cbn [fold1 fold2 order2 fcmp fclass ubit];
  repeat match goal with
  | H : flit_bits ?a = None |- context [fold1 ?o ?T ?a ?d] => rewrite (fold1_open o T a d H) by discriminate
  end.
(* An operand that is not a literal, by its constructor. *)
Ltac open_operands :=
  repeat match goal with
  | Nt : flit_bits ?t = None |- _ => is_var t; destruct t; cbn [flit_bits] in Nt; try discriminate Nt; clear Nt
  end.
Lemma bit_wide : forall b, fits_wide (Z.b2z b).
Proof. intros []; unfold fits_wide; cbn; lia. Qed.
Ltac result_fits :=
  repeat match goal with
  | H : term_fits (_ _) |- _ => progress cbn [term_fits every] in H
  | H : ty_fits (_ _) |- _ => progress cbn [ty_fits every] in H
  end;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  cbn [term_fits every List.length ty_fits]; repeat split;
  first [ assumption | exact Logic.I | apply bit_wide | apply kof_int_word
        | apply kadd_word; assumption | apply ksub_word; assumption | apply kmul_word; assumption
        | apply kdiv_word; assumption | apply kneg_word; assumption | apply kconvert_word; assumption
        | apply twrap_wide; assumption | unfold fits_width, fits_size, fits_wide in *; cbn [List.length] in *; numerals; lia ].
Ltac normalized_good :=
  repeat match goal with N : decided ?u _ |- _ => is_var u; unfold decided in N; subst u end;
  uncomputed; undecided; normalized; left;
  lazymatch goal with |- exists u, _ /\ _ /\ u = ?e => exists e end; split; [| split; [| reflexivity]];
  [ try reflexivity; known_forms; first [reflexivity | try open_operands; rewrite ?representable_twrap by assumption; reflexivity]
  | known_forms; first [result_fits | try open_operands; result_fits] ].
(* The tree an operand's node is read from. *)
Ltac unstick :=
  lazymatch goal with
  | |- wp (load _) _ _ (State ?M _) => match M with context [enc_of_term ?t] => is_var t; destruct t end
  | |- wp (peek _) _ _ (State ?M _) => match M with context [enc_of_term ?t] => is_var t; destruct t end
  end.
(* Follow the actual allocator decision during parameter initialization.
   On failure the vector has not yet been touched. *)
Lemma wp_annotation : forall M refuse b T (Q : state -> value -> Prop)
    (E : state -> exception_kind -> Prop) N n,
  gives M b (enc_ty T) -> extends M N -> ty_fits T ->
  (forall m, S n <= m -> annotation_refused refuse n b T = false -> Q (State N m) (enc_ty T)) ->
  (forall e, annotation_refused refuse n b T = true -> only_allocation e -> E (State N (S (S n))) e) ->
  wp (obtain refuse b) Q E (State N (S n)).
Proof.
  intros M refuse [v|q|q] T Q E N n G X F H R; cbn [gives] in G; [subst v | | contradiction].
  - apply wp_ret. apply H; [lia | reflexivity].
  - apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | reflexivity |].
    unfold copy. unfold annotation_refused in H, R. rewrite (ty_copies T F).
    destruct (owns_storage (enc_ty T)); [|apply wp_ret; apply H; [lia|reflexivity]].
    destruct (serve refuse (S n) 0 (copy_needs (enc_ty T))) as [e|] eqn:D.
    + apply (wp_now_raises _ _ (State N (S (S n))) e).
      * intros d. unfold chain, acquire. cbn [next memory]. rewrite D. reflexivity.
      * apply R; [reflexivity | exact (serve_kind _ _ _ _ _ D)].
    + apply (wp_now _ _ (State N (S (S n))) (enc_ty T)).
      * intros d. unfold chain, acquire. cbn [next memory]. rewrite D. reflexivity.
      * apply H; [lia|reflexivity].
Qed.

Ltac take_annotation :=
  lazymatch goal with
  | G : gives ?M ?b (enc_ty ?T) |- wp (obtain ?refuse ?b) _ _ _ =>
      let m := fresh "m" in let L := fresh "L" in let D := fresh "D" in
      eapply (wp_annotation M refuse b T); [exact G|extends_tac|assumption|
        intros m L D; cbv beta iota | let e := fresh "e" in let Ae := fresh "Ae" in intros e D Ae; rewrite D; repeat split; first [reflexivity | exact Ae]]
  end.

Ltac normalize_start :=
  let refuse := fresh "refuse" in let a := fresh "a" in let b := fresh "b" in
  let g := fresh "g" in let p := fresh "p" in let N := fresh "N" in let n := fresh "n" in
  let B := fresh "B" in let A1 := fresh "A1" in let A2 := fresh "A2" in let Ty := fresh "Ty" in
  let Ls := fresh "Ls" in let Ws := fresh "Ws" in let Lp := fresh "Lp" in let after := fresh "after" in
  intros refuse a b g p N n B A1 A2 Ty Ls Ws Lp after; subst after; pose proof (B _ _ Lp);
  cbn [every List.length map] in Ws, Ls, Lp |- *.
Ltac start_parameters :=
  enter; inline (here "fail" 0);
  repeat first [take_annotation | term_step].

Ltac normalize_run :=
  start_parameters; inline_terms; term_run;
  try solve [normalized_error | normalized_raised];
  repeat (unstick; term_run; try solve [normalized_error | normalized_raised]);
  normalized_good.

(* An operation given as many operands as it does not take. *)
Lemma normalize_arity : forall o T ts, List.length ts <> float_arity (fop_number o) -> normalizes o T ts.
Proof.
  intros o T ts L. assert (Fo : fits_byte (fop_number o)) by (destruct o; unfold fits_byte; cbn; lia). normalize_start.
  all: destruct (admit_native_type (encode_native_type T)) as [T'|] eqn:Ad.
  all: start_parameters; term_run; solve [normalized_error | normalized_raised].
Qed.

(* One lemma per operation, for every type annotation and way the type is passed. *)
Ltac normalize_each T := normalize_start;
  destruct (admit_native_type (encode_native_type T)) as [T'|] eqn:Ad; destruct T as [w s|i us|U k|G];
  abstract normalize_run.
