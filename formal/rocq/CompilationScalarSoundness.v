(* Discharge the local semantic rules of CompilationScalarConditions. The
   source evaluator, symbolic terms, and proof checker remain distinct.
   No successful proof of a guard may bypass the partial machine operation. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Semantics MachineDefined CoreMachineOperations
  NativeArithmeticExecution NativeClangExpressions CompilationVirScalar CompilationScalarConditions.
Import ListNotations ArithmeticExecution ClangExpressionLowering CompilationVirScalar CompilationScalarConditions.
Local Open Scope Z_scope.
Module CompilationScalarSoundness.
Fixpoint widths_valid e := match e with
| Literal t _ | Local t _ => supported_type t
| ConvertExact t a => supported_type t && widths_valid a
| Binary t _ a b | Compare t _ a b => supported_type t && widths_valid a && widths_valid b
| Not a => widths_valid a
| And a b | Or a b => widths_valid a && widths_valid b
| Select t c a b => supported_type t && widths_valid c && widths_valid a && widths_valid b
end.
Lemma supported_positive : forall t, supported_type t = true -> (1 <= bits t)%nat.
Proof. intros t H. unfold supported_type in H. apply andb_true_iff in H as [P _]. apply Nat.ltb_lt in P. lia. Qed.
Lemma signed_min_agrees : forall w, (1 <= w)%nat -> signed_min w = min_int w true.
Proof. intros [|w] H; [lia|]. unfold signed_min,min_int. cbn [Nat.pred]. do 2 f_equal. lia. Qed.
Lemma unsigned_wrapping_agrees : forall w z, (1 <= w)%nat ->
  wrapping_unsigned w z = twrap w false z.
Proof. intros [|w] z H; [lia|reflexivity]. Qed.
Lemma unsigned_wrapping_fits : forall t z, signed t = false -> (1 <= bits t)%nat ->
  fits t (wrapping_unsigned (bits t) z) = true.
Proof.
  intros t z S W. rewrite unsigned_wrapping_agrees by exact W.
  apply fits_range. split; [exact W|]. apply (proj1 (tin_range_machine _ _ _ W)).
  rewrite <- S. apply twrap_in_range.
Qed.
Lemma good_value : forall t v, value_type v = t -> fits t (integer v) = true ->
  select_type t v = Some v.
Proof. intros. unfold select_type. now rewrite (as_type_self _ _ H H0). Qed.
Lemma signed_division_guards : forall t x y,
  signed t = true -> fits t x = true -> fits t y = true -> y <> 0 ->
  ~ (x = min_int (bits t) true /\ y = -1) ->
  signed_division_defined (bits t) x y = true.
Proof.
  intros t x y S X Y N M. unfold fits in X,Y. rewrite S in X,Y.
  unfold signed_division_defined. rewrite X,Y. cbn [andb].
  assert (W : (1 <= bits t)%nat) by (eapply signed_fits_width; eauto).
  rewrite signed_min_agrees by exact W.
  rewrite (proj2 (Z.eqb_neq y 0) N). cbn [negb andb].
  destruct (Z.eqb x (min_int (bits t) true)) eqn:L; [|reflexivity].
  destruct (Z.eqb y (-1)) eqn:R; [|reflexivity].
  apply Z.eqb_eq in L,R. exfalso. apply M. auto.
Qed.
Lemma unsigned_division_guards : forall t x y,
  signed t = false -> fits t x = true -> fits t y = true -> y <> 0 ->
  unsigned_division_defined (bits t) x y = true.
Proof.
  intros t x y S X Y N. unfold fits in X,Y. rewrite S in X,Y.
  unfold unsigned_division_defined. rewrite X,Y,(proj2 (Z.eqb_neq y 0) N). reflexivity.
Qed.
Lemma checked_division_complete : forall t x y op,
  (op = Divide \/ op = Remainder) -> fits t x = true -> fits t y = true ->
  fits t (binary_value op x y) = true -> y <> 0 ->
  (signed t = true -> ~ (x = min_int (bits t) true /\ y = -1)) ->
  checked_operation t op x y = Some (binary_value op x y).
Proof.
  intros t x y op O X Y R N M. unfold checked_operation.
  destruct (signed t) eqn:S.
  - pose proof (signed_division_guards _ _ _ S X Y N (M eq_refl)) as G.
    unfold fits in R. rewrite S in R. destruct O as [->| ->];
      cbn [binary_value checked_signed_op] in *; unfold checked_signed_quot,checked_signed_rem;
      now rewrite G,R.
  - pose proof (unsigned_division_guards _ _ _ S X Y N) as G.
    unfold fits in R. rewrite S in R. destruct O as [->| ->];
      cbn [binary_value checked_unsigned_op] in *; unfold checked_unsigned_quot,checked_unsigned_rem;
      now rewrite G,R.
Qed.
Lemma operation_result : forall t op a b z,
  value_type a = t -> value_type b = t -> fits t (integer a) = true ->
  fits t (integer b) = true -> fits t z = true ->
  checked_operation t op (integer a) (integer b) = Some z ->
  apply_operation t op a b = Some (IntValue t z).
Proof.
  intros. unfold apply_operation. rewrite (as_type_self _ _ H H1),(as_type_self _ _ H0 H2),H4.
  unfold make_value. now rewrite H3.
Qed.
Lemma checked_ring_complete : forall t op x y,
  (op = Add \/ op = Subtract \/ op = Multiply) ->
  fits t x = true -> fits t y = true ->
  (signed t = true -> fits t (binary_value op x y) = true) ->
  checked_operation t op x y = Some (twrap (bits t) (signed t) (binary_value op x y)).
Proof.
  intros t op x y O X Y R. unfold checked_operation.
  destruct (signed t) eqn:S.
  - specialize (R eq_refl). pose proof (wrap_fitted t _ R) as W. rewrite S in W. rewrite W.
    unfold fits in X,Y,R. rewrite S in X,Y,R.
    destruct O as [->|[->| ->]];
      cbn [binary_value checked_signed_op] in *;
      unfold checked_signed_add,checked_signed_sub,checked_signed_mul,checked_signed_binary;
      now rewrite X,Y,R.
  - assert (W : (1 <= bits t)%nat) by (apply fits_range in X; tauto).
    rewrite <- unsigned_wrapping_agrees by exact W.
    unfold fits in X,Y. rewrite S in X,Y.
    destruct O as [->|[->| ->]]; cbn [binary_value checked_unsigned_op]; now rewrite X,Y.
Qed.
Section Meaning.
Context (Abs : Type) (I : interp Abs).
Local Abbreviation rho xs := (rho_of Abs xs).
Local Abbreviation meaning xs P := (holds Abs I (rho xs) P).
Local Abbreviation read xs t := (eval Abs I (rho xs) t).
Lemma division_guard_exact : forall xs t a b x y,
  read xs a = @VZ Abs x -> read xs b = @VZ Abs y ->
  meaning xs (division_guard t a b) ->
  y <> 0 /\ (signed t = true -> ~ (x = min_int (bits t) true /\ y = -1)).
Proof.
  intros xs t a b x y A B E. unfold division_guard in E.
  change (holds Abs I (rho xs) (yes (prim t ONe [b;lit t 0])) /\
    holds Abs I (rho xs) (if signed t then negate
       (PAnd (PEq (core_type t) a (lit t (min_int (bits t) true)))
             (PEq (core_type t) b (lit t (-1)))) else tautology)) in E.
  destruct E as [N M]. apply (proj1 (holds_yes Abs I _ _)) in N. unfold prim,lit in N. cbn [eval map] in N. rewrite B in N. simpl in N.
  split.
  - intro E. subst y. discriminate.
  - intro S. rewrite S in M. apply (proj1 (holds_negate Abs I _ _)) in M. intros [X Y]. apply M.
    simpl. split; [rewrite A,X|rewrite B,Y]; reflexivity.
Qed.
Lemma eval_math_quotient : forall xs a b x y,
  read xs a = @VZ Abs x -> read xs b = @VZ Abs y -> y <> 0 ->
  read xs (Prim OQuot 0 true [Prim OConvert 0 true [a];Prim OConvert 0 true [b]]) = @VZ Abs (Z.quot x y).
Proof. intros. simpl. rewrite H,H0. simpl. rewrite (proj2 (Z.eqb_neq y 0) H1). reflexivity. Qed.
Lemma eval_math_remainder : forall xs a b x y,
  read xs a = @VZ Abs x -> read xs b = @VZ Abs y -> y <> 0 ->
  read xs (Prim ORem 0 true [Prim OConvert 0 true [a];Prim OConvert 0 true [b]]) = @VZ Abs (Z.rem x y).
Proof. intros. simpl. rewrite H,H0. simpl. rewrite (proj2 (Z.eqb_neq y 0) H1). reflexivity. Qed.
Lemma fits_wrapped : forall t z, (1 <= bits t)%nat -> fits t (twrap (bits t) (signed t) z) = true.
Proof. intros. apply fits_range. split; [assumption|]. apply (proj1 (tin_range_machine _ _ _ H)). apply twrap_in_range. Qed.
Lemma ring_result : forall xs t op a b x y result guard,
  (op = Add \/ op = Subtract \/ op = Multiply) ->
  arithmetic_value t op a b = Some (result,guard) ->
  read xs a = @VZ Abs x -> read xs b = @VZ Abs y ->
  fits t x = true -> fits t y = true -> meaning xs guard ->
  exists z, checked_operation t op x y = Some z /\ fits t z = true /\ read xs result = @VZ Abs z.
Proof.
  intros xs t op a b x y result guard O E A B X Y G.
  assert (W : (1 <= bits t)%nat) by (apply fits_range in X; tauto).
  assert (R : signed t = true -> fits t (binary_value op x y) = true).
  { intro S. destruct O as [->|[->| ->]]; inversion E; subst result guard;
    cbn [binary_value];
    [exact (eval_signed_guard Abs I (rho xs) t AddFits a b x y W S A B G)|
     exact (eval_signed_guard Abs I (rho xs) t SubFits a b x y W S A B G)|
     exact (eval_signed_guard Abs I (rho xs) t MulFits a b x y W S A B G)]. }
  exists (twrap (bits t) (signed t) (binary_value op x y)).
  split; [now apply checked_ring_complete|]. split; [now apply fits_wrapped|].
  destruct O as [->|[->| ->]]; inversion E; subst; unfold prim; cbn [binary_value eval map]; now rewrite A,B.
Qed.
Lemma quotient_result : forall xs t a b x y,
  read xs a = @VZ Abs x -> read xs b = @VZ Abs y -> fits t x = true -> fits t y = true ->
  meaning xs (PAnd (division_guard t a b)
    (range_condition t (Prim OQuot 0 true [Prim OConvert 0 true [a];Prim OConvert 0 true [b]]))) ->
  checked_operation t Divide x y = Some (Z.quot x y) /\ fits t (Z.quot x y) = true /\
  read xs (prim t OQuot [a;b]) = @VZ Abs (Z.quot x y).
Proof.
  intros xs t a b x y A B X Y [G R].
  destruct (division_guard_exact xs t a b x y A B G) as [N M].
  assert (W : (1 <= bits t)%nat) by (apply fits_range in X; tauto).
  pose proof (eval_math_quotient xs a b x y A B N) as Q.
  assert (F : fits t (Z.quot x y) = true) by (eapply eval_range_condition; eauto).
  split. { apply checked_division_complete; auto. }
  split; [exact F|]. unfold prim. cbn [eval map]. rewrite A,B. simpl. rewrite (proj2 (Z.eqb_neq y 0) N).
  now rewrite (wrap_fitted _ _ F).
Qed.
Lemma remainder_result : forall xs t a b x y,
  read xs a = @VZ Abs x -> read xs b = @VZ Abs y -> fits t x = true -> fits t y = true ->
  meaning xs (PAnd (division_guard t a b)
    (range_condition t (Prim ORem 0 true [Prim OConvert 0 true [a];Prim OConvert 0 true [b]]))) ->
  checked_operation t Remainder x y = Some (Z.rem x y) /\ fits t (Z.rem x y) = true /\
  read xs (prim t ORem [a;b]) = @VZ Abs (Z.rem x y).
Proof.
  intros xs t a b x y A B X Y [G R].
  destruct (division_guard_exact xs t a b x y A B G) as [N M].
  assert (W : (1 <= bits t)%nat) by (apply fits_range in X; tauto).
  pose proof (eval_math_remainder xs a b x y A B N) as Q.
  assert (F : fits t (Z.rem x y) = true) by (eapply eval_range_condition; eauto).
  split. { apply checked_division_complete; auto. }
  split; [exact F|]. unfold prim. cbn [eval map]. rewrite A,B. simpl. now rewrite (proj2 (Z.eqb_neq y 0) N).
Qed.
Lemma arithmetic_result : forall xs t op a b x y result guard,
  arithmetic_value t op a b = Some (result,guard) ->
  read xs a = @VZ Abs x -> read xs b = @VZ Abs y ->
  fits t x = true -> fits t y = true -> meaning xs guard ->
  exists z, checked_operation t op x y = Some z /\ fits t z = true /\ read xs result = @VZ Abs z.
Proof.
  intros xs t op a b x y result guard E A B X Y G.
  destruct op; try discriminate E.
  - eapply ring_result; eauto.
  - eapply ring_result; eauto.
  - eapply ring_result; eauto.
  - inversion E; subst. exists (Z.quot x y). eapply quotient_result; eauto.
  - inversion E; subst. exists (Z.rem x y). eapply remainder_result; eauto.
Qed.
Theorem binary_agrees : forall ts xs t op a b sx sy s,
  binary_symbol t op sx sy = Some s -> symbol_agrees Abs I ts xs a sx ->
  symbol_agrees Abs I ts xs b sy -> symbol_agrees Abs I ts xs (Binary t op a b) s.
Proof.
  intros ts xs t op a b sx sy s E A B Valid H.
  unfold binary_symbol in E.
  destruct (same_type t (symbol_type sx) && same_type t (symbol_type sy)) eqn:T; [|discriminate].
  apply andb_true_iff in T as [TX TY]. apply same_type_exact in TX,TY.
  destruct (arithmetic_value t op (symbol_value sx) (symbol_value sy)) as [[result guard]|] eqn:Op; [|discriminate].
  inversion E; subst s. destruct H as [HX [HY HG]].
  destruct (A Valid HX) as [x [EX [XT [XF XV]]]].
  destruct (B Valid HY) as [y [EY [YT [YF YV]]]].
  rewrite <- TX in XT. rewrite <- TY in YT. rewrite XT in XF. rewrite YT in YF.
  destruct (arithmetic_result xs t op _ _ _ _ _ _ Op XV YV XF YF HG) as [z [O [F R]]].
  exists (IntValue t z). split.
  - simpl. rewrite EX,EY. eapply operation_result; eauto.
  - unfold evaluation_matches. simpl. auto.
Qed.
Theorem symbolize_agrees : forall ts xs e s,
  widths_valid e = true -> symbolize ts e = Some s -> symbol_agrees Abs I ts xs e s.
Proof.
  intros ts xs e. induction e as [t z|t n|t a IH|t op a IHa b IHb|t c a IHa b IHb|
    a IH|a IHa b IHb|a IHa b IHb|t c IHc a IHa b IHb]; intros s W E.
  - apply semantic_derivation_sound. now apply literal_semantics.
  - apply semantic_derivation_sound. now apply local_semantics.
  - simpl in W,E. apply andb_true_iff in W as [T W].
    destruct (symbolize ts a) as [x|] eqn:A; [|discriminate].
    eapply convert_semantics; [now apply supported_positive|exact E|eapply IH; eauto].
  - simpl in W,E. repeat rewrite andb_true_iff in W. destruct W as [[_ WA] WB].
    destruct (symbolize ts a) as [x|] eqn:A; [|discriminate].
    destruct (symbolize ts b) as [y|] eqn:B; [|discriminate].
    eapply binary_agrees; [exact E|eapply IHa; eauto|eapply IHb; eauto].
  - simpl in W,E. repeat rewrite andb_true_iff in W. destruct W as [[_ WA] WB].
    destruct (symbolize ts a) as [x|] eqn:A; [|discriminate].
    destruct (symbolize ts b) as [y|] eqn:B; [|discriminate].
    eapply comparison_agrees; [exact E|eapply IHa; eauto|eapply IHb; eauto].
  - simpl in W,E. destruct (symbolize ts a) as [x|] eqn:A; [|discriminate].
    eapply negation_agrees; [exact E|eapply IH; eauto].
  - simpl in W,E. apply andb_true_iff in W as [WA WB].
    destruct (symbolize ts a) as [x|] eqn:A; [|discriminate].
    destruct (symbolize ts b) as [y|] eqn:B; [|discriminate].
    eapply and_agrees; [exact E|eapply IHa; eauto|eapply IHb; eauto].
  - simpl in W,E. apply andb_true_iff in W as [WA WB].
    destruct (symbolize ts a) as [x|] eqn:A; [|discriminate].
    destruct (symbolize ts b) as [y|] eqn:B; [|discriminate].
    eapply or_agrees; [exact E|eapply IHa; eauto|eapply IHb; eauto].
  - simpl in W,E. repeat rewrite andb_true_iff in W. destruct W as [[[_ WC] WA] WB].
    destruct (symbolize ts c) as [x|] eqn:C; [|discriminate].
    destruct (symbolize ts a) as [y|] eqn:A; [|discriminate].
    destruct (symbolize ts b) as [z|] eqn:B; [|discriminate].
    eapply selection_agrees; [exact E|eapply IHc; eauto|eapply IHa; eauto|eapply IHb; eauto].
Qed.
Theorem symbolize_sound : forall ts xs e s,
  widths_valid e = true -> symbolize ts e = Some s ->
  args_valid ts xs = true -> obligation_holds Abs I xs s ->
  exists v, evaluate (env_of xs) e = Some v /\ evaluation_matches Abs I xs s v.
Proof. intros. eapply symbolize_agrees; eauto. Qed.
End Meaning.
End CompilationScalarSoundness.
