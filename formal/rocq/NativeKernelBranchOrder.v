(* Preserve the routed recursive calls, table choices and traversals.
   For pairs of actions, also with a leading name, one proof treats both
   the source interpreter (including trials) and a selected order. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelRecursiveFrame NativeKernelChildCases NativeKernelFrameCalls NativeKernelWalkEntry NativeKernelPremiseWalks NativeKernelFrameWalks
  NativeKernelOrderedMotive NativeKernelMotiveInput NativeKernelHelperSelection
  NativeKernelCondition NativeKernelRangePredicate NativeKernelOrderedTyping NativeKernelTypeOf NativeKernelFloatTypes
  NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.


Definition branch_evaluation (order : option selection) E us (k : list rv -> exec rv) :=
  match order with
  | None => among E false us k
  | Some pick => selected pick us k
  end.

Definition branch_group order E (fixed : bool) (us : list operand) (k : list rv -> exec rv) :=
  match fixed, us with
  | false, [Operand Action _ []; Operand Action _ []]
  | false, [Operand Name _ []; Operand Action _ []; Operand Action _ []] =>
      branch_evaluation order E us k
  | _, _ => among E fixed us k
  end.

Lemma branch_product : forall M n X order E us k Q F,
  Forall (fun u => argument_contract M n X u (fun _ => True)) us ->
  all_spent us = [] ->
  feed M n X us (fun rs => forall j, n <= j -> wp (k rs) Q F (State M j)) ->
  (forall j e, n <= j -> X e -> F (State M j) e) ->
  wp (branch_evaluation order E us k) Q F (State M n).
Proof.
  intros M n X [pick|] E us k Q F Safe Spent Next Fail.
  - exact (choose_arguments M n X pick us k Q F Safe Spent Next Fail).
  - unfold branch_evaluation.
    destruct (machine_arranged rv E us k (State M n) (proj2 (free_unspent us) Spent))
      as (order & run & Plan & Same).
    cbn [memory next] in Same.
    destruct (ordered_arguments rv _ _ _ Plan M n X _ (attainable_list _ _ _ _ Safe) (S n) k Q F
      (Nat.le_succ_diag_r n)
      (fun j rs Le R => feed_values _ _ _ _ _ Next rs R j (Nat.le_trans _ _ _ (Nat.le_succ_diag_r n) Le))
      (fun j e Le => Fail j e (Nat.le_trans _ _ _ (Nat.le_succ_diag_r n) Le)))
      as [o [[d End] Ok]].
    exists o. split; [|exact Ok]. exists d. intros j Le. rewrite Same. exact (End j Le).
Qed.

(* All three direct type_of calls in check_under take four arguments.
   Select inside type_of_impl at every depth, including when a term
   is rejected. No other callee acquires this dispatch. *)
Definition type_target E (order : option selection) :=
  match order with
  | None => kernel E (context_function "type_of" 0)
  | Some pick => fun args =>
      match args with
      | [a;b;c;d] => ordered_typing E pick a b c d
      | _ => undefined
      end
  end.

Lemma target_type : forall refuse order a b c d ds G t L M n,
  below n M -> context_at M a ds -> locals_at M b G -> gives M c (enc_term t) -> fits_term t -> limits_at M d L ->
  pure (type_target refuse order [a; b; c; d]) M n
    (expects (RClass C_Type) enc_ty (fun T => ty_fits T /\
       exists u, term_of_native t = Some u /\ type_of (signature_of ds) G u = Some T)) only_allocation.
Proof.
  intros refuse [pick|].
  - exact (selected_type_of pick refuse).
  - exact (type_of_holds float_literal_type_refines_proof float_primitive_type_refines_proof refuse).
Qed.

Example missing_type_limits : forall E pick a b c,
  type_target E (Some pick) [a;b;c] = undefined.
Proof. reflexivity. Qed.

Definition branch_body (E : platform) (pick : selection) (child fp ip : list rv -> exec rv) (traversal : option selection) :
    (platform -> bool -> list operand -> (list rv -> exec rv) -> exec rv) ->
    (list rv -> exec rv) -> (list rv -> exec rv) -> (list rv -> exec rv) -> list rv -> exec rv :=
  ltac:(let src := eval lazy beta iota zeta delta [routed_frame routed_calls]
          in (routed_frame E pick child fp ip traversal) in
        let motive := constr:(kernel E motive_id) in
        let predicate := constr:(kernel E (proposition_function "predicate" 0)) in
        let typing := constr:(kernel E (context_function "type_of" 0)) in
        let lifted := eval pattern (@among rv), motive, predicate, typing in src in
        lazymatch lifted with ?body _ _ _ _ => exact body end).

Definition branch_frame E pick child fp ip traversal orders :=
  branch_body E pick child fp ip traversal (branch_group orders)
    (motive_target E orders) (predicate_target E orders) (type_target E orders).

Lemma original_branch : forall E pick child fp ip traversal,
  branch_frame E pick child fp ip traversal None =
  routed_frame E pick child fp ip traversal.
Proof.
  intros. unfold branch_frame, branch_body, routed_frame, routed_calls.
  cbv beta. reflexivity.
Qed.

Ltac enter_branch :=
  lazymatch goal with
  | |- wp (branch_frame ?E ?pick ?child ?fp ?ip ?order ?choices ?args) ?Q ?X ?s =>
    let term := eval lazy beta iota zeta delta [branch_frame branch_body branch_group]
      in (branch_frame E pick child fp ip order choices args) in
    lazymatch term with context [type_target E choices _] => idtac end;
    lazymatch term with context [predicate_target E choices _] => idtac end;
    lazymatch term with context [motive_target E choices _] => idtac end;
    lazymatch term with context [branch_evaluation choices _ _ _] => change (wp term Q X s) end
  end.

(* Storage lookups repeatedly ask for the same ordering of frame
   cells. Follow the existing counter inequalities before asking lia to
   normalize the entire frame. Each step removes a successor or a fact. *)
Ltac frame_le :=
  lazymatch goal with
  | |- ?x <= ?x => exact (Nat.le_refl x)
  | H : ?x <= ?y |- ?x <= ?y => exact H
  | H : ?x < ?y |- S ?x <= ?y => exact H
  | |- S ?x <= S ?y => apply (proj1 (Nat.succ_le_mono x y)); frame_le
  | |- ?x <= S ?y => refine (Nat.le_trans x y _ _ (Nat.le_succ_diag_r y)); frame_le
  | H : ?z <= ?y |- ?x <= ?y =>
      is_var y; refine (Nat.le_trans x z y _ H); clear H; frame_le
  | H : ?z < ?y |- ?x <= ?y =>
      is_var y; refine (Nat.le_trans x (S z) y _ H); clear H; frame_le
  end.

Ltac frame_order :=
  lazymatch goal with
  | |- _ <= _ => frame_le
  | |- _ < _ => unfold lt; frame_le
  | |- @eq nat _ _ -> False => apply Nat.lt_neq; unfold lt; frame_le
  | |- @not (@eq nat _ _) => apply Nat.lt_neq; unfold lt; frame_le
  end.

Ltac branch_step :=
  lazymatch goal with
  | |- wp (branch_evaluation _ _ _ _) _ _ _ =>
      eapply (branch_product _ _ substitution_fails);
      [repeat lazymatch goal with |- Forall _ _ => constructor end; unfold argument_contract; new_start; cbn [act]
      |reflexivity
      |idtac
      |let m := fresh "m" in let ex := fresh "ex" in let Le := fresh "Le" in
       let H := fresh "Hfail" in intros m ex Le H; cbv beta iota]
  | |- memory _ = _ /\ _ /\ _ =>
      split; [reflexivity | split; [cbn [next]; lia | cbv beta]]
  | |- substitution_fails _ =>
      first [assumption | left; reflexivity | left; assumption | right; assumption
            | match goal with H : overflows _ ?x |- substitution_fails ?x =>
                destruct H as [H | [H _]]; [left | right]; exact H end]
  | |- True => exact Logic.I
  | |- wp (type_target _ _ _) _ _ _ =>
      eapply wp_pure;
      [solve [eauto using target_type with kernel_specs]
      |result_tac; shapes |cbv beta; intros]
  | |- wp (predicate_target _ _ _) _ _ _ =>
      eapply wp_pure;
      [solve [eapply target_predicate; eauto with kernel_specs]
      |result_tac; shapes |cbv beta; intros]
  | |- wp (motive_target _ _ _) _ _ _ =>
      eapply wp_pure;
      [solve [eauto using input_motive with kernel_specs]
      |result_tac; shapes |cbv beta; intros]
  | _ => routed_step
  end.

Ltac branch_go :=
  repeat (repeat (first [branch_step | fstep
    | lazymatch goal with |- wp (_ (spent _)) _ _ _ => progress cbn [spent] end]);
    try (split_if; try (exfalso; congruence))).
