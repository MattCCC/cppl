(* check_under on induction, from check.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.
(* lia without what it would only walk through: the continuations of the code,
   and the disequalities, on each of which it splits. Only a disequality can
   follow from another one. *)
#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
#[local] Unset Lia Cache.

Abbreviation type_function name nth := ltac:(function_number "kernel/include/cppl/kernel/types.hpp" name nth) (only parsing).
#[local] Set Default Proof Using "All".
From CppL Require Import NativeKernelCheckTargets NativeKernelChildCases NativeKernelChildDrive.

#[local] Ltac enter_seven ::= enter_checked.
#[local] Ltac under_ih IH ds L pl pa ::= child_ih IH ds L pl pa.
#[local] Ltac advance_under IH VIH ds L H pl pa next_case ::=
  advance_frame IH VIH ds L H pl pa next_case.

Section Cases.
Hypothesis type_of_ok : type_of_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Hypothesis describe_in_context_ok : describe_in_context_refines.
Let type_of_rule := rule type_of_ok.
Let describe_kind_rule := rule describe_kind_ok.
Let describe_in_context_rule := rule describe_in_context_ok.
Let validate_ok := validate_spec type_of_ok describe_kind_ok.
#[local] Hint Resolve type_of_rule describe_kind_rule describe_in_context_rule is_supported_type_spec : kernel_specs.
#[local] Hint Resolve box_get_rooted box_star_rooted | 0 : kernel_specs.
#[local] Hint Extern 1 (locals_at _ _ _) => eapply locals_here; [lookup_tac | assumption | assumption] : kernel_specs.
#[local] Hint Extern 1 (context_at _ _ _) => split; [eassumption | eexists; gives_tac] : kernel_specs.
#[local] Hint Extern 1 (limits_at _ _ _) => split; [eassumption | gives_tac] : kernel_specs.

(* The binder's own integer type. *)
Lemma integer_type_rooted : forall refuse p w s M0 M n,
  fetch M0 p = Some (enc_ty (TInt w s)) -> extends M0 M -> below n M ->
  pure (kernel refuse (type_function "Type::integer_type" 0) [RLoc p]) M n (rooted M0 (enc_int w (sign_number s)) p) only_allocation.
Proof.
  intros refuse p w s M0 M n F X B. enter. go.
  match goal with R : root ?q = _ |- returns _ _ _ _ (RLoc ?q) => leave; exists q; split; [reflexivity|]; split; [assumption | rewrite R; reflexivity] end.
Qed.
#[local] Hint Resolve integer_type_rooted | 0 : kernel_specs.

(* The kinds of binder induction_body admits. *)
Lemma induction_kinds : forall w s Q B, induction_body w s Q = Some B -> int_ok w = true /\ s = false \/ w = 0 /\ s = true.
Proof.
  intros w s Q B R. unfold induction_body in R. destruct (int_ok w), s; cbn [andb negb] in R; auto;
    destruct (Nat.eqb_spec w 0); cbn [andb] in R; try discriminate R; auto.
Qed.
#[local] Hint Extern 1 (int_ok _ = true /\ _ \/ _) => eapply induction_kinds; eassumption : kernel_specs.
Lemma induction_checks : forall ds L l w s Q B G H k1 k2, induction_body w s Q = Some B ->
  chk (signature_of ds) (normal_of ds L) certificate (linear_at ds L l) G H (pinst (Lit w s 0) 0 B) k1 = true ->
  chk (signature_of ds) (normal_of ds L) certificate (linear_at ds L l) G H (if s then nat_ind_step B else ind_step w B) k2 = true ->
  chk (signature_of ds) (normal_of ds L) certificate (linear_at ds L l) G H (PAll (TInt w s) Q) (EInd (TInt w s) k1 k2) = true.
Proof.
  intros ds L l w s Q B G H k1 k2 R K1 K2. unfold induction_body in R. cbn [chk]. rewrite ty_eqb_refl. cbn [andb].
  destruct (int_ok w) eqn:Ew, s; cbn [andb negb] in R.
  - destruct (Nat.eqb_spec w 0) as [->|]; cbn [andb] in R; [|discriminate R]. rewrite R. unfold nat_ind_base. rewrite K1, K2. reflexivity.
  - injection R as <-. unfold ind_base. rewrite K1, K2. destruct w; reflexivity.
  - destruct (Nat.eqb_spec w 0) as [->|]; cbn [andb] in R; [|discriminate R]. rewrite R. unfold nat_ind_base. rewrite K1, K2. reflexivity.
  - destruct (Nat.eqb_spec w 0); cbn [andb] in R; discriminate R.
Qed.
(* Both runs accepted: the rule of the model, at the motive found. *)
Ltac close_induction :=
  use_decisions; close_framed; left; split; [eexists; reflexivity|]; eexists; split;
  [ cbn [evid_of_native]; rewrite ?type_of_encoded;
    repeat match goal with E : evid_of_native ?X = Some _ |- context [evid_of_native ?X] => rewrite E end; reflexivity
  | open_checks; let s := bound_of_checks in exists s; let l' := fresh "l" in let Hl := fresh "Hl" in intros l' Hl;
    match goal with R : induction_body _ _ _ = Some _ |- _ => eapply (induction_checks _ _ _ _ _ _ _ _ _ _ _ R) end;
    match goal with K : forall l, _ -> chk _ _ _ _ _ _ _ ?e = true |- chk _ _ _ _ _ _ _ ?e = true => apply K; lia end ].
Lemma checked_induction : forall refuse child external j, child_cases child j ->
  forall T0 e1 e2, native_evid_size (NEInd T0 e1 e2) <= j -> frame_case (checking_body refuse child external) (NEInd T0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros refuse child external j IH T0 e1 e2 Z. under_prefix.
  destruct P as [T x y | T Q | T Q | Q1 Q2 | Q1 Q2 | Q1 Q2 |]; known_members.
  2: destruct T.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  Optimize Heap.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: close_induction.
Qed.

Lemma under_induction : forall refuse j, under_below refuse j ->
  forall T0 e1 e2, native_evid_size (NEInd T0 e1 e2) <= j -> under_case refuse (NEInd T0 e1 e2).
Proof.
  intros refuse j IH T0 e1 e2 Z.
  exact (direct_case refuse _ (checked_induction refuse _ _ j (direct_children _ _ IH) T0 e1 e2 Z)).
Qed.
End Cases.
