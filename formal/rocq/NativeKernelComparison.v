(* The order of terms and factors in kernel/src/arithmetic.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials.
From CppL Require Import NativeCxxDepth NativeCxxProgramDepth NativeKernelSizes.
From CppL Require NativeComparatorLaws NativeTermIdentity NativeTermOrder.
From CppL Require Export NativeKernelRing.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
Local Open Scope nat_scope.

#[local] Hint Resolve inlined_term_literal inlined_term_primitive inlined_is_arithmetic inlined_arity : inlined_functions.

(* ------------------------------------------------------------------------ *)
(* The order of terms.                                                        *)

Lemma op_rank_number : forall o, op_rank o = op_number o.
Proof. intros []; reflexivity. Qed.
Lemma fop_rank_number : forall o, fop_rank o = fop_number o.
Proof. intros []; reflexivity. Qed.
Lemma fmt_rank_number : forall F, fmt_rank F = fmt_number F.
Proof. intros []; reflexivity. Qed.
Lemma sign_compare : forall s s', Z.compare (Z.of_nat (sign_number s)) (Z.of_nat (sign_number s')) = bcmp s s'.
Proof. intros [] []; reflexivity. Qed.
Lemma sign_compare_nat : forall s s', Nat.compare (sign_number s) (sign_number s') = bcmp s s'. Proof. intros [] []; reflexivity. Qed.
Lemma lex_eq_r : forall c, lex c Eq = c.
Proof. intros []; reflexivity. Qed.
Lemma tcmp_call : forall d ts d' us, tcmp (Call d ts) (Call d' us) = lex (Nat.compare d d') (lcmp ts us).
Proof. reflexivity. Qed.
Lemma tcmp_prim : forall o w s ts o' w' s' us, tcmp (Prim o w s ts) (Prim o' w' s' us) =
  lex (Nat.compare (op_number o) (op_number o')) (lex (lex (Nat.compare w w') (bcmp s s')) (lcmp ts us)).
Proof. intros. rewrite <- !op_rank_number. cbn [tcmp]. rewrite NativeTermOrder.order_lex_assoc. reflexivity. Qed.
Lemma tcmp_lit : forall w s v w' s' v', tcmp (Lit w s v) (Lit w' s' v') =
  lex (lex (Nat.compare w w') (bcmp s s')) (Z.compare v v').
Proof. intros. cbn [tcmp]. rewrite NativeTermOrder.order_lex_assoc. reflexivity. Qed.
Lemma tcmp_proj : forall D i u D' i' u', tcmp (Proj D i u) (Proj D' i' u') =
  lex (type_order_cmp D D') (lex (Nat.compare i i') (lcmp [u] [u'])).
Proof. intros. cbn [tcmp lcmp]. rewrite lex_eq_r. reflexivity. Qed.
Lemma tcmp_elem : forall D u x D' u' x', tcmp (Elem D u x) (Elem D' u' x') =
  lex (type_order_cmp D D') (lcmp [u; x] [u'; x']).
Proof. intros. cbn [tcmp lcmp]. rewrite lex_eq_r. reflexivity. Qed.
Lemma tcmp_fprim : forall o T ts o' T' us, tcmp (FPrim o T ts) (FPrim o' T' us) =
  lex (Nat.compare (fop_number o) (fop_number o')) (lex (type_order_cmp T T') (lcmp ts us)).
Proof. intros. rewrite <- !fop_rank_number. reflexivity. Qed.
Lemma tcmp_flit : forall F b F' b', tcmp (FLit F b) (FLit F' b') =
  lex (Nat.compare (fmt_number F) (fmt_number F')) (Z.compare b b').
Proof. intros. rewrite <- !fmt_rank_number. reflexivity. Qed.

(* The comparisons the C++ makes, as those of the model. *)
Ltac orders :=
  rewrite ?Nat2Z.inj_compare, ?sign_compare, ?sign_compare_nat in *;
  unfold type_order_cmp in *.
(* Each test std::is_neq(order) decided, then the order the model computes. *)
Ltac orders_decided :=
  repeat match goal with
  | D : ?x = ?b |- _ =>
      lazymatch b with true => idtac | false => idtac end;
      match x with context [?c] =>
        lazymatch type of c with comparison => idtac end;
        lazymatch c with Eq => fail | Lt => fail | Gt => fail | _ => idtac end;
        let E := fresh "E" in destruct c eqn:E; cbn in D; try discriminate D; clear D
      end
  end.
Ltac close_order :=
  leave; unfold yields; orders; orders_decided;
  rewrite ?tcmp_call, ?tcmp_prim, ?tcmp_lit, ?tcmp_proj, ?tcmp_elem, ?tcmp_fprim, ?tcmp_flit;
  unfold type_order_cmp;
  repeat match goal with H : ?c = _ |- context [?c] =>
    lazymatch type of c with comparison => idtac end; lazymatch c with Eq => fail | Lt => fail | Gt => fail | _ => rewrite H end end;
  cbn [lex tcmp rank Nat.compare]; try reflexivity.

(* compare_lists: the first difference of the common prefix, then the sizes. *)
Lemma lcmp_skip : forall ts us i, (i <= List.length ts)%nat -> (i <= List.length us)%nat ->
  (forall j t u, (j < i)%nat -> nth_error ts j = Some t -> nth_error us j = Some u -> tcmp t u = Eq) ->
  lcmp ts us = lcmp (skipn i ts) (skipn i us).
Proof.
  intros ts us i. revert ts us. induction i as [|i IH]; intros [|t ts] [|u us] Lt Lu H; cbn [List.length] in *; try lia; [reflexivity ..|].
  cbn [lcmp skipn]. rewrite (H 0%nat t u ltac:(lia) eq_refl eq_refl). cbn [lex].
  apply IH; [lia | lia |]. intros j x y J X Y. apply (H (S j) x y); [lia | exact X | exact Y].
Qed.
Lemma lcmp_end : forall ts us, (Nat.min (List.length ts) (List.length us) = 0)%nat ->
  lcmp ts us = Nat.compare (List.length ts) (List.length us).
Proof. intros [|t ts] [|u us] H; cbn in *; try lia; reflexivity. Qed.
Lemma skipn_nth : forall A (l : list A) i x, nth_error l i = Some x -> skipn i l = x :: skipn (S i) l.
Proof. intros A l i. revert l. induction i as [|i IH]; intros [|y l] x H; try discriminate; cbn in *; [congruence | auto]. Qed.
(* The order of the lists: the first order of their common prefix that is not
   Eq, or the order of their sizes. *)
Lemma lcmp_found : forall ts us i t u, nth_error ts i = Some t -> nth_error us i = Some u ->
  (forall j t u, (j < i)%nat -> nth_error ts j = Some t -> nth_error us j = Some u -> tcmp t u = Eq) ->
  tcmp t u <> Eq -> lcmp ts us = tcmp t u.
Proof.
  intros ts us i t u Et Eu H N.
  assert ((i < List.length ts)%nat) by (apply nth_error_Some; congruence).
  assert ((i < List.length us)%nat) by (apply nth_error_Some; congruence).
  rewrite (lcmp_skip ts us i) by (try lia; exact H). rewrite (skipn_nth _ ts i t Et), (skipn_nth _ us i u Eu).
  cbn [lcmp]. destruct (tcmp t u); cbn [lex]; congruence.
Qed.
Lemma lcmp_sizes : forall ts us,
  (forall j t u, (j < Nat.min (List.length ts) (List.length us))%nat -> nth_error ts j = Some t -> nth_error us j = Some u ->
     tcmp t u = Eq) ->
  lcmp ts us = Nat.compare (List.length ts) (List.length us).
Proof.
  intros ts us H. rewrite (lcmp_skip ts us (Nat.min (List.length ts) (List.length us))) by (try lia; exact H).
  rewrite lcmp_end by (rewrite !length_skipn; lia). rewrite !length_skipn.
  destruct (Nat.compare_spec (List.length ts) (List.length us));
    [apply Nat.compare_eq_iff | apply Nat.compare_lt_iff | apply Nat.compare_gt_iff]; lia.
Qed.
Lemma prefix_next : forall ts us i t u,
  (forall j t u, (j < i)%nat -> nth_error ts j = Some t -> nth_error us j = Some u -> tcmp t u = Eq) ->
  nth_error ts i = Some t -> nth_error us i = Some u -> tcmp t u = Eq ->
  (forall j t' u', (j < S i)%nat -> nth_error ts j = Some t' -> nth_error us j = Some u' -> tcmp t' u' = Eq).
Proof.
  intros ts us i t u H Et Eu E j t' u' J Et' Eu'. destruct (Nat.eq_dec j i) as [->|N]; [congruence | apply (H j); [lia | assumption ..]].
Qed.

Section Order.
Hypothesis describe_ok : describe_type_refines.
Lemma describe_spec : forall refuse a T M n,
  below n M -> gives M a (enc_ty T) -> ty_fits T ->
  pure (kernel refuse (type_function "describe" 3) [a]) M n (yields (VStr (type_order_key T))) only_allocation.
Proof. exact describe_ok. Qed.
#[local] Hint Resolve describe_spec : kernel_specs.

Lemma compare_types_spec : forall refuse a b w s w' s' M n,
  below n M -> gives M a (V_int w s) -> gives M b (V_int w' s') -> fits_width w -> fits_width w' ->
  pure (kernel refuse (here "compare_types" 0) [a; b]) M n (yields (VOrder (lex (Nat.compare w w') (bcmp s s')))) only_allocation.
Proof.
  intros refuse a b w s w' s' M n B A1 A2 W W'. pose proof (byte_sign s). pose proof (byte_sign s').
  numerals. enter. repeat bind. shapes. run'. all: close_order.
Qed.
#[local] Hint Resolve compare_types_spec : kernel_specs.

(* The premises of the specifications the induction assumes, with numerals. *)
#[local] Hint Extern 2 (every _ _) => fits_tac : kernel_specs.
#[local] Hint Extern 3 (Z.lt _ _) => cbn [List.length map]; lia : kernel_specs.
(* The arguments of a projection or an element, a list of one or two terms. *)
#[local] Hint Extern 1 (gives _ _ (VVec _ (map enc_of_term ?ts))) =>
  is_evar ts;
  first [ let x := open_constr:(_ : term) in unify ts [x]; cbn [map]; gives_tac
        | let x := open_constr:(_ : term) in let y := open_constr:(_ : term) in unify ts [x; y]; cbn [map]; gives_tac ]
  : kernel_specs.
Lemma comparisons_spec : forall refuse k,
  (forall a b t u M n, below n M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> term_fits t -> term_fits u ->
     term_size t < k ->
     pure (kernel refuse (here "compare" 0) [a; b]) M n (yields (VOrder (tcmp t u))) only_allocation) /\
  (forall a b ts us M n, below n M -> gives M a (V_terms ts) -> gives M b (V_terms us) -> every term_fits ts -> every term_fits us ->
     fits_size (List.length ts) -> fits_size (List.length us) -> total term_size ts < k ->
     pure (kernel refuse (here "compare_lists" 0) [a; b]) M n (yields (VOrder (lcmp ts us))) only_allocation).
Proof using describe_ok.
  intros refuse. induction k as [|k [IHc IHl]]; [split; intros; lia|].
  assert (IHt : forall a b t u M n, below n M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> term_fits t -> term_fits u ->
     term_size t < S k ->
     pure (kernel refuse (here "compare" 0) [a; b]) M n (yields (VOrder (tcmp t u))) only_allocation).
  { intros a b t u M n B A1 A2 Ht Hu Z. enter. repeat bind. known_bounds.
    destruct t as [i | w s v | d ts | o w s ts | D i x | D x y | Fm bits | o Ty ts];
      destruct u as [i' | w' s' v' | d' us | o' w' s' us | D' i' x' | D' x' y' | Fm' bits' | o' Ty' us].
    all: known_bounds; repeat match goal with
         | o : op |- _ => lazymatch goal with _ : fits_byte (op_number o) |- _ => fail | _ => pose proof (byte_op o) end
         | o : fop |- _ => lazymatch goal with _ : fits_byte (fop_number o) |- _ => fail | _ => pose proof (byte_fop o) end
         | Fm : fmt |- _ => lazymatch goal with _ : fits_byte (fmt_number Fm) |- _ => fail | _ => pose proof (byte_fmt Fm) end
         | s : bool |- _ => lazymatch goal with _ : fits_byte (sign_number s) |- _ => fail | _ => pose proof (byte_sign s) end
         end.
    all: shapes; numerals; run'.
    all: close_order. }
  split; [exact IHt|].
  - intros a b ts us M n B A1 A2 Hts Hus Lts Lus Z. enter. repeat bind. known_bounds. numerals. go'.
    rewrite !length_map, <- Nat2Z.inj_min, (Z.mod_small (Z.of_nat (Nat.min _ _))) by lia.
    lazymatch goal with |- wp (repeat _ _ _) _ _ {| memory := (?x, Cell ?g (VInt (KU 64) _)) :: ?R; next := ?k |} =>
      eapply (wp_repeat (fun v s => exists i k', v = (Nat.min (List.length ts) (List.length us) - i)%nat /\ (i <= Nat.min (List.length ts) (List.length us))%nat /\
        (forall j t u, (j < i)%nat -> nth_error ts j = Some t -> nth_error us j = Some u -> tcmp t u = Eq) /\ (k <= k')%nat /\
        s = {| memory := (x, Cell g (VInt (KU 64) (Z.of_nat i))) :: R; next := k' |}) _ _ _ _ _ (Nat.min (List.length ts) (List.length us)))
    end.
    + exists 0%nat; eexists. split; [lia|]. split; [lia|]. split; [intros; lia|]. split; [|reflexivity]. lia.
    + intros ? s (i & k' & -> & Hi & Hp & Hk & ->).
      destruct (Nat.lt_ge_cases i (Nat.min (List.length ts) (List.length us))) as [Lt|Ge].
      * destruct (nth_error ts i) as [t|] eqn:Et; [|apply nth_error_None in Et; lia].
        destruct (nth_error us i) as [u|] eqn:Eu; [|apply nth_error_None in Eu; lia].
        assert (Nt : nth_error (map enc_of_term ts) i = Some (enc_of_term t)) by (rewrite nth_error_map, Et; reflexivity).
        assert (Nu : nth_error (map enc_of_term us) i = Some (enc_of_term u)) by (rewrite nth_error_map, Eu; reflexivity).
        pose proof (every_nth _ _ _ _ _ Hts Et). pose proof (every_nth _ _ _ _ _ Hus Eu).
        run'. all: orders_decided.
        all: first [ leave; cbv beta; erewrite lcmp_found by (eassumption || congruence); congruence
                   | eexists (Nat.min (List.length ts) (List.length us) - S i)%nat; split; [lia|];
                     exists (S i); eexists; split; [reflexivity|]; split; [lia|]; split;
                       [eapply prefix_next; eassumption|];
                     split; [|rewrite Nat2Z.inj_succ; reflexivity]; lia ].
      * run'. leave. unfold yields. rewrite Nat2Z.inj_compare, (lcmp_sizes ts us); [reflexivity|].
        intros j t u J. apply Hp. lia.
Qed.
End Order.

Section Terms.
Hypothesis describe_ok : describe_type_refines.
#[local] Hint Resolve describe_spec compare_types_spec : kernel_specs.

Lemma compare_spec : forall refuse a b t u M n,
  below n M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> term_fits t -> term_fits u ->
  pure (kernel refuse (here "compare" 0) [a; b]) M n (yields (VOrder (tcmp t u))) only_allocation.
Proof. intros refuse. intros; eapply (proj1 (comparisons_spec describe_ok refuse _)); eauto. Qed.
Lemma compare_lists_spec : forall refuse a b ts us M n,
  below n M -> gives M a (V_terms ts) -> gives M b (V_terms us) -> every term_fits ts -> every term_fits us ->
  fits_size (List.length ts) -> fits_size (List.length us) ->
  pure (kernel refuse (here "compare_lists" 0) [a; b]) M n (yields (VOrder (lcmp ts us))) only_allocation.
Proof. intros refuse. intros; eapply (proj2 (comparisons_spec describe_ok refuse _)); eauto. Qed.
#[local] Hint Resolve compare_spec compare_lists_spec : kernel_specs.

Theorem compare_refines_proof : compare_refines.
Proof. intros refuse a b t u M n B A1 A2 T U. exact (compare_spec refuse a b t u M n B A1 A2 T U). Qed.

(* FactorOrder: by degree, then by the factors. *)
Lemma factor_order_spec : forall refuse k k' M n,
  below n M -> every term_fits k -> every term_fits k' -> fits_size (List.length k) -> fits_size (List.length k') ->
  pure (kernel refuse (here "FactorOrder::operator()" 0)
          [RVal (VObj C_FactorOrder []); RVal (enc_factors k); RVal (enc_factors k')]) M n
    (yields (VBool (flt k k'))) only_allocation.
Proof.
  intros refuse k k' M n B K K' L L'. unfold enc_factors in *. numerals. enter. run'.
  all: leave; unfold yields, flt; rewrite ?length_map in *; booleans.
Qed.
(* The same on the two keys where they are: the key of a row of the map and
   the key a member of the map was given. *)
Lemma factor_order_at : forall refuse a b k k' M n,
  below n M -> gives M a (enc_factors k) -> gives M b (enc_factors k') ->
  every term_fits k -> every term_fits k' -> fits_size (List.length k) -> fits_size (List.length k') ->
  pure (kernel refuse (here "FactorOrder::operator()" 0) [RVal (VObj C_FactorOrder []); a; b]) M n
    (yields (VBool (flt k k'))) only_allocation.
Proof.
  intros refuse a b k k' M n B A1 A2 K K' L L'. unfold enc_factors in *. enter.
  cbn [located]. apply pure_cell; [below_tac|]. intros M1 p1 n1 B1 Ln X1 F1.
  repeat bind. known_bounds. numerals. run'.
  all: leave; unfold yields, flt; rewrite ?length_map in *; booleans.
Qed.

End Terms.
#[export] Hint Resolve describe_spec compare_types_spec compare_spec compare_lists_spec factor_order_spec : kernel_specs.
