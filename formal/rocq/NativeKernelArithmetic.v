(* The canonical forms of integer primitives in kernel/src/arithmetic.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxOrder NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials.
From CppL Require Import NativeCxxDepth NativeCxxProgramDepth NativeKernelSizes.
From CppL Require NativeComparatorLaws NativeTermIdentity NativeTermOrder.
From CppL Require NativeKernelFactSteps.
From CppL Require Export NativeKernelPredicates.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
(* Copy the operand object without expanding the representation of every field. *)
#[local] Ltac whole v ::= lazymatch v with enc_ty _ => idtac | enc_of_term _ => idtac | enc_of_prop _ => idtac | VVec _ _ => idtac | VObj _ _ => idtac end.
Local Open Scope nat_scope.

#[local] Hint Resolve inlined_term_literal inlined_term_primitive inlined_is_arithmetic inlined_arity : inlined_functions.

(* Two literals of a machine type: the exact result of the operation, which
   overflows 128 bits only far outside the type. *)
Lemma fits_exact : forall w s z, (1 <= w <= 64)%nat ->
  ~ (-170141183460469231731687303715884105728 <= z <= 170141183460469231731687303715884105727)%Z -> tin_rangeb w s z = false.
Proof.
  intros w s z Wr K. destruct (tin_rangeb w s z) eqn:T; [|reflexivity].
  exfalso. apply K. apply tin_rangeb_iff in T. destruct w as [|w]; [lia|]. cbn [tin_range] in T.
  unfold Semantics.in_range, min_int, max_int in T.
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat (S w)) 64 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_le_mono_r 2 (Z.of_nat (S w) - 1) 64 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (S w) - 1) ltac:(lia) ltac:(lia)). numerals. destruct s; lia.
Qed.

(* The primitive call can read a field and move a vector. Constants commute
   with the other argument. For two dependent units, join identical return
   values and stores only after checking every turn. *)
Ltac arithmetic_run :=
  run';
  repeat lazymatch goal with
  | |- wp (fun d s => NativeCxxOperands.in_any_order _ _ _ d _) _ _ _ =>
    first [ single_units; run'
          | eapply NativeKernelFactSteps.wp_argument_result;
              [ solve [evaluate_units; run';
                       first [cbn [memory next]; split; [reflexivity | split; [reflexivity | lia]]
                             | leave; first [assumption | reflexivity]]]
              | let j := fresh "j" in let L := fresh "L" in intros j L; cbv beta iota; run' ]
          | evaluate_units; run' ]
  end.

Section Terms.
Hypothesis describe_ok : describe_type_refines.
(* The overflow flag is part of the store observed during operand
   evaluation. Recompute the same flag from the bounds already proved. *)
Ltac same_flag :=
  cbn [memory]; match goal with |- context [in_kind (KI 128) ?z] =>
    destruct (in_kind (KI 128) z) eqn:Dflag;
    first [reflexivity | apply in_kind_range in Dflag; cbn [lowest highest] in Dflag; numerals; exfalso; lia
          | apply in_kind_outside in Dflag; cbn [lowest highest] in Dflag; numerals; exfalso; lia] end.
Ltac stable_flag := apply wp_steady_here; [same_flag | cbv beta iota].
#[local] Ltac store_same ::= same_flag.
Lemma representability_spec : forall refuse a b o w s x y M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat (op_number o))) -> gives M b (V_int w s) ->
  int_ty_ok w s = true -> fits_width w -> term_fits x -> term_fits y -> In o [AddFits; SubFits; MulFits] ->
  pure (kernel refuse (here "representability" 0) [a; b; RVal (VVec (RClass C_Term) [enc_of_term x; enc_of_term y])]) M n
    (yields (enc_of_term (Normalize.fits w s o x y))) only_allocation.
Proof using describe_ok.
  intros refuse a b o w s x y M n B A1 A2 S W X Y O.
  (* Only two literals ask the machine about the result's width. *)
  destruct (lit_value w s x) as [vx|] eqn:Lx; destruct (lit_value w s y) as [vy|] eqn:Ly.
  1: destruct (supported_cases w s S) as [[-> ->] | Wr];
    [| assert (Nat.eqb w 0 = false) by (apply Nat.eqb_neq; lia); assert (int_ok w = true) by (apply machine_ok; lia)].
  all: numerals; enter; repeat bind.
  all: go'.
  all: cbn [In] in O; destruct O as [<- | [<- | [<- | []]]]; cbn [op_number] in *.
  all: abstract (arithmetic_run;
    repeat lazymatch goal with |- wp (NativeCxxOperands.steady [] _) _ _ _ => stable_flag; arithmetic_run end;
    leave; unfold yields; unfold Normalize.fits;
    repeat match goal with L : lit_value _ _ _ = _ |- _ => rewrite L; clear L end;
    cbn [op_eqb negb andb]; unfold tlt; rewrite ?representable_machine in * by lia;
    repeat match goal with D : ?c = true |- context [?c] => rewrite D | D : ?c = false |- context [?c] => rewrite D end;
    try (erewrite fits_exact by (first [eassumption | lia]));
    cbn [Nat.eqb negb andb b2z tin_rangeb]; repeat (rewrite enc_term_prim; cbn [map]); reflexivity).
Qed.
End Terms.
#[local] Hint Resolve representability_spec : kernel_specs.

Lemma conversion_spec : forall refuse a w s x M n,
  below n M -> gives M a (V_int w s) -> int_ty_ok w s = true -> fits_width w -> term_fits x ->
  pure (kernel refuse (here "conversion" 0) [a; RVal (enc_of_term x)]) M n
    (yields (enc_of_term (Normalize.convert w s x))) only_allocation.
Proof.
  intros refuse a w s x M n B A S W X.
  destruct (supported_cases w s S) as [[-> ->] | Wr];
    [| assert (Nat.eqb w 0 = false) by (apply Nat.eqb_neq; lia); assert (int_ok w = true) by (apply machine_ok; lia)];
    term_view x X;
    repeat match goal with E : enc_of_term ?t = VObj _ _ |- context [enc_of_term ?t] => rewrite E in * end;
    known_bounds; shapes; numerals; enter; repeat bind; arithmetic_run.
  all: leave; unfold yields;
    repeat match goal with E : enc_of_term _ = VObj _ _ |- _ => try rewrite <- E in *; clear E end;
    repeat match goal with L : literal_term ?x = false |- _ => destruct x; try discriminate L; clear L end;
    cbn [Normalize.convert]; subst; rewrite ?wrapped_twrap in * by assumption;
    repeat match goal with D : int_ty_ok ?a ?b = _ |- context [int_ty_ok ?a ?b] => rewrite D end;
    first [ reflexivity | repeat (rewrite enc_term_prim; cbn [map]); reflexivity ].
Qed.
#[local] Hint Resolve conversion_spec : kernel_specs.


Lemma rmul_snoc : forall w s acc l t, rmul w s acc (l ++ [t])%list = Prim MulWrap w s [rmul w s acc l; t].
Proof. intros w s acc l. revert acc. induction l as [|u l IH]; intros acc t; [reflexivity|]. cbn [app rmul]. apply IH. Qed.
Lemma firstn_snoc : forall (l : list term) j t, nth_error l j = Some t -> firstn (S j) l = (firstn j l ++ [t])%list.
Proof.
  induction l as [|u l IH]; intros j t H; [destruct j; discriminate|].
  destruct j as [|j]; cbn in H |- *; [congruence|]. f_equal. apply IH, H.
Qed.
Lemma every_prefix : forall A (P : A -> Prop) j l, every P l -> every P (firstn j l).
Proof. intros A P j. induction j as [|j IH]; intros [|x l] H; cbn [firstn every] in *; try exact Logic.I. destruct H as [H1 H2]. split; [exact H1 | apply IH, H2]. Qed.
Lemma rmul_fits : forall w s fs a, fits_width w -> term_fits a -> every term_fits fs -> term_fits (rmul w s a fs).
Proof.
  intros w s fs. induction fs as [|f fs IH]; intros a W A F; [exact A|]. cbn [rmul every] in *. destruct F as [F1 F2].
  apply IH; [exact W | | exact F2]. cbn [term_fits every List.length]. split; [exact W|]. split; [unfold fits_size; cbn; lia|]. tauto.
Qed.


(* Both parameters bind by reference. At each allocation failure the prefix
   of the two pushes determines exactly which caller objects have moved. *)
Lemma vector_move_value : forall E p x y M M' n (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  root p < n ->
  fetch M p = Some (enc_of_term x) ->
  assign false M p (moved_from (enc_of_term x)) = Some M' ->
  (forall j, n <= j -> Q (State M' j) (RVal (VVec (RClass C_Term) [enc_of_term x;enc_of_term y]))) ->
  (forall j ex, n <= j -> only_allocation ex -> X (State M' j) ex) ->
  (forall j ex, n <= j -> only_allocation ex -> X (State M j) ex) ->
  wp (kernel E (here "operands_of" 0) [RMove p; RVal (enc_of_term y)]) Q X (State M n).
Proof.
  intros E p x y M M' n Q X Low Read Write Out Fail Early.
  numerals. enter. run'.
  all: try solve [apply Early; [lia|assumption]].
  eapply wp_load; [cbn [memory]; rewrite !fetch_there by lia;exact Read|reflexivity|]. run'.
  all: try (eapply wp_store; [repeat (apply assign_there;[lia|]);exact Write|]; run').
  all: try solve [apply Out;lia|apply Fail;[lia|assumption]].
Qed.

Lemma vector_value_move : forall E p x y M M' n (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  root p < n ->
  fetch M p = Some (enc_of_term y) ->
  assign false M p (moved_from (enc_of_term y)) = Some M' ->
  (forall j, n <= j -> Q (State M' j) (RVal (VVec (RClass C_Term) [enc_of_term x;enc_of_term y]))) ->
  (forall j ex, n <= j -> only_allocation ex -> X (State M' j) ex) ->
  (forall j ex, n <= j -> only_allocation ex -> X (State M j) ex) ->
  wp (kernel E (here "operands_of" 0) [RVal (enc_of_term x); RMove p]) Q X (State M n).
Proof.
  intros E p x y M M' n Q X Low Read Write Out Fail Early.
  numerals. enter. run'.
  eapply wp_peek; [cbn [memory]; rewrite !fetch_there by lia;exact Read|]. run'.
  all: try solve [apply Early; [lia|assumption]].
  eapply wp_load; [cbn [memory]; rewrite !fetch_there by lia;exact Read|reflexivity|]. run'.
  all: try (eapply wp_store; [repeat (apply assign_there;[lia|]);exact Write|]; run').
  all: try solve [apply Out;lia|apply Fail;[lia|assumption]].
Qed.

Lemma vector_move_move : forall E p q x y M L M' n (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  root p < n ->
  fetch M p = Some (enc_of_term x) ->
  assign false M p (moved_from (enc_of_term x)) = Some L ->
  root q < n ->
  fetch M q = Some (enc_of_term y) ->
  fetch L q = Some (enc_of_term y) ->
  assign false L q (moved_from (enc_of_term y)) = Some M' ->
  (forall j ex, n <= j -> only_allocation ex -> X (State L j) ex) ->
  (forall j, n <= j -> Q (State M' j) (RVal (VVec (RClass C_Term) [enc_of_term x;enc_of_term y]))) ->
  (forall j ex, n <= j -> only_allocation ex -> X (State M' j) ex) ->
  (forall j ex, n <= j -> only_allocation ex -> X (State M j) ex) ->
  wp (kernel E (here "operands_of" 0) [RMove p; RMove q]) Q X (State M n).
Proof.
  intros E p q x y M L M' n Q X Low Read Write Other Peek Get Written Mid Out Fail Early.
  numerals. enter. run'.
  all: try solve [apply Early; [lia|assumption]].
  eapply wp_load; [cbn [memory]; rewrite !fetch_there by lia;exact Read|reflexivity|]. run'.
  all: try (eapply wp_store; [repeat (apply assign_there;[lia|]);exact Write|]; run').
  all: try solve [apply Mid; [lia|assumption]].
  eapply wp_load; [cbn [memory]; rewrite !fetch_there by lia;exact Get|reflexivity|]. run'.
  all: try (eapply wp_store; [repeat (apply assign_there;[lia|]);exact Written|]; run').
  all: try solve [apply Out;lia|apply Fail;[lia|assumption]].
Qed.

Ltac vector_finished :=
  let clock := fresh "clock" in let later := fresh "later" in
  intros clock later; cbv beta iota.
Ltac vector_failed :=
  let tick := fresh "tick" in let ex := fresh "ex" in let later := fresh "later" in
  let alloc := fresh "alloc" in intros tick ex later alloc; cbv beta iota;
    cbn [popping memory next]; try solve [repeat split; first [assumption | reflexivity | lia]].
Ltac vector_store :=
  repeat (eapply assign_there;[cbn [root at_cell];lia|]); assign_tac.
Ltac vector_product :=
  eapply vector_move_value;
    [ cbn [root at_cell]; lia | fetch_tac | vector_store
    | vector_finished | vector_failed | vector_failed ].

Lemma render_factors_spec : forall refuse a b w s k M n,
  below n M -> fits_width w -> gives M a (V_int w s) -> gives M b (enc_factors k) -> k <> [] -> every term_fits k -> fits_size (List.length k) ->
  pure (kernel refuse (here "render_factors" 0) [a; b]) M n (yields (enc_of_term (rfactors w s k))) only_allocation.
Proof.
  intros refuse a b w s k M n B W A1 A2 K Hk Lk. destruct k as [|f k']; [contradiction|]. unfold enc_factors in *.
  assert (Hr : forall j, term_fits (rmul w s f (firstn j k')))
    by (intros j; cbn [every] in Hk; apply rmul_fits; [exact W | apply Hk | apply every_prefix, Hk]).
  pose proof (every_nth _ _ _ _ _ Hk (eq_refl : nth_error (f :: k') 0 = Some f)) as Hf.
  cbn [map] in *. known_bounds. cbn [List.length] in *. numerals. enter. repeat bind. run'.
  all: lazymatch goal with |- wp (repeat _ _ _) _ _ {| memory := (?x, Cell 0 (VInt (KU 64) 1)) :: (?p, Cell 0 _) :: ?R; next := ?m |} =>
      eapply (wp_repeat (fun v st => exists j g m', v = (List.length k' - j)%nat /\ (j <= List.length k')%nat /\ (m <= m')%nat /\
        st = {| memory := (x, Cell 0 (VInt (KU 64) (Z.of_nat (S j)))) :: (p, Cell g (enc_of_term (rmul w s f (firstn j k')))) :: R;
                next := m' |}) _ _ _ _ _ (List.length k'));
      [ exists 0%nat, 0%nat, m; split; [lia|]; split; [lia|]; split; reflexivity
      | intros ? st (j & g & m' & -> & Hj & Hm & ->) ]
    end.
  all: destruct (Nat.lt_ge_cases j (List.length k')) as [Lt|Ge].
  all: [> destruct (nth_error k' j) as [t|] eqn:Et; [|apply nth_error_None in Et; lia];
          assert (Nt : nth_error (enc_of_term f :: map enc_of_term k') (S j) = Some (enc_of_term t))
            by (cbn [nth_error]; rewrite nth_error_map, Et; reflexivity);
          pose proof (every_nth _ _ _ _ _ Hk (Et : nth_error (f :: k') (S j) = Some t)) as Ht;
          pose proof (Hr j) as Hacc; remember (rmul w s f (firstn j k')) as acc eqn:Eacc; arithmetic_run
       | pose proof (Hr j) as Hacc; remember (rmul w s f (firstn j k')) as acc eqn:Eacc; arithmetic_run
       | destruct (nth_error k' j) as [t|] eqn:Et; [|apply nth_error_None in Et; lia];
          assert (Nt : nth_error (enc_of_term f :: map enc_of_term k') (S j) = Some (enc_of_term t))
            by (cbn [nth_error]; rewrite nth_error_map, Et; reflexivity);
          pose proof (every_nth _ _ _ _ _ Hk (Et : nth_error (f :: k') (S j) = Some t)) as Ht;
          pose proof (Hr j) as Hacc; remember (rmul w s f (firstn j k')) as acc eqn:Eacc; arithmetic_run
       | pose proof (Hr j) as Hacc; remember (rmul w s f (firstn j k')) as acc eqn:Eacc; arithmetic_run ].
  all: tryif lazymatch goal with |- wp (kernel _ 512 _) _ _ _ => idtac end
       then (vector_product; arithmetic_run) else idtac.

  all: subst acc; first
    [ exists (List.length k' - S j)%nat; split; [lia|]; exists (S j); do 2 eexists; split; [reflexivity|]; split; [lia|]; split;
      [| rewrite (firstn_snoc k' j t Et), rmul_snoc, enc_term_prim; cbn [map];
         rewrite ?(Z.mod_small (Z.of_nat (S j) + 1)) by lia; replace (Z.of_nat (S j) + 1)%Z with (Z.of_nat (S (S j))) by lia;
         reflexivity ]; lia
    | leave; unfold yields; replace j with (List.length k') by lia; rewrite firstn_all; reflexivity ].
Qed.
#[local] Hint Resolve render_factors_spec : kernel_specs.

#[export] Hint Resolve representability_spec conversion_spec render_factors_spec : kernel_specs.
