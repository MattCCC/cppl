(* Instruction interpreter for the restricted check_under grammar. The program
   is decoded from C++ source, and its actions run in the same primitive algebra
   as the existing logical/physical frame interpreters. Compound instructions
   (e.g. normalization and arithmetic) retain their explicit leaf contracts.
   This is not a proof of the compiler, the allocator, or arbitrary C++ syntax. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize
  NativeRuleControl NativeControlExecution CheckedSubstitution FloatFacts IntFacts EvidenceArguments
  NativeFrameProgram NativeCheckerGrammar.
Import ListNotations.
Local Open Scope nat_scope.

(* The C++ dispatch first tests eliminations and facts, then the goal shape.
   Introduction evidence of the wrong shape must not select its own region. *)
Definition introduction_region P := match P with
  | PEq _ _ _ => RRefl | PAll _ _ => RAllI | PImp _ _ => RImpI
  | PAnd _ _ => RAndI | POr _ _ => ROrI | PFalse => RNoFalse | PEx _ _ => RNoExists end.
Definition rule_region P (e : evid certificate) := match e with
  | EFloat _ _ => RFloat | EInt _ _ => RInt | ECond _ _ _ _ _ _ _ => RCond
  | ELin _ _ => RLinear | EAllE _ _ _ => RAllE | EImpE _ _ _ => RImpE
  | EAndE _ _ _ => RAndE | EOrE _ _ _ _ => ROrE | EFalseE _ => RFalseE
  | EEqE _ _ _ _ _ _ => REqE | EHyp _ => RHyp | EInd _ _ _ => RInd
  | EExI _ _ _ _ => RExI | EExE _ _ _ => RExE
  | _ => introduction_region P end.
Fixpoint find_region (r : checker_region) (code : checker_code) : option (list nat) :=
  match code with [] => None | (s,ins)::rest =>
    if checker_region_eq_dec r s then Some ins else find_region r rest end.

Section Execute.
Variable action : Type.
Variable ops : frame_operations action.
Variable normal : term -> option term.
Variable arith_accept : list ty -> list prop -> prop -> certificate -> bool.
Variables m max_facts : nat.
Local Abbreviation refuse := (guard_constant ops false).
Local Infix ";;!" := (sequence_action ops) (at level 50, left associativity).

(* The native region and its ordered primitive actions are separate from the
   recognized syntax. For a wrong shape, the first compound instruction has a
   terminal refusal; subsequent instructions have no live arguments and are
   not executed. The instruction interpreter never fabricates a default action. *)
Definition source_rule_plan (validate : prop -> action)
    (rec : prop -> evid certificate -> action) P (e : evid certificate) : list action :=
  match e with
  | ERefl => match P with PEq _ a b =>
      [guard_option ops (normal a) (fun x => guard_option ops (normal b) (fun y => guard_constant ops (term_eqb x y)))]
      | _ => [refuse] end
  | EAllI T e1 => match P with PAll T' Q => [guard_constant ops (ty_eqb T T'); scope_local ops T' (rec Q e1)]
      | _ => [refuse] end
  | EAllE Q e1 t => match Q with PAll T B =>
      [validate Q; rec Q e1; guard_type ops t T;
       guard_substitution ops (checked_pinst m t 0 B) (fun R => guard_constant ops (prop_eqb R P))]
      | _ => [validate Q ;;! refuse] end
  | EHyp i => [guard_hypothesis ops i P]
  | EImpI A e1 => match P with PImp A' B => [guard_constant ops (prop_eqb A A'); scope_assumption ops A' (rec B e1)]
      | _ => [refuse] end
  | EImpE Q e1 e2 => match Q with PImp A B => [validate Q; rec Q e1; rec A e2; guard_constant ops (prop_eqb B P)]
      | _ => [validate Q ;;! refuse] end
  | EEqE T a b M e1 e2 =>
      [validate (PEq T a b); rec (PEq T a b) e1; scope_motive ops validate T M;
       guard_substitution ops (checked_pinst m b 0 M) (fun R => rec R e2);
       guard_substitution ops (checked_pinst m a 0 M) (fun R => guard_constant ops (prop_eqb R P))]
  | ECond T c t f M e1 e2 => match T with TInt w s =>
      let selected := Prim OSelect w s [c;t;f] in
      [guard_type ops selected T; scope_motive ops validate T M;
       guard_substitution ops (checked_pinst m selected 0 M) (fun R => guard_constant ops (prop_eqb R P));
       guard_substitution ops (checked_pinst m t 0 M) (fun R => rec (PImp (pred c true) R) e1);
       guard_substitution ops (checked_pinst m f 0 M) (fun R => rec (PImp (pred c false) R) e2)]
      | _ => [refuse] end
  | ELin fs cert => [guard_constant ops (is_eq_or_false P); guard_constant ops (length fs <=? max_facts);
      scope_facts ops validate rec fs (fun stored => guard_predicate ops (fun L _ => arith_accept (rev L) stored P cert))]
  | EAndI e1 e2 => match P with PAnd A B => [rec A e1; rec B e2] | _ => [refuse] end
  | EAndE Q e1 side => match Q with PAnd A B => [validate Q; rec Q e1; guard_constant ops (prop_eqb (if side then B else A) P)]
      | _ => [validate Q ;;! refuse] end
  | EOrI e1 side => match P with POr A B => [rec (if side then B else A) e1] | _ => [refuse] end
  | EOrE Q e0 e1 e2 => match Q with POr A B => [validate Q; rec Q e0; rec (PImp A P) e1; rec (PImp B P) e2]
      | _ => [validate Q ;;! refuse] end
  | EFalseE e1 => [rec PFalse e1]
  | EInd T e1 e2 => match P with PAll T' Q =>
      match checked_motive m T' Q with
      | Some B => [guard_constant ops (ty_eqb T T');
          guard_substitution ops (checked_motive_base m T' B) (fun R => rec R e1);
          guard_substitution ops (checked_motive_step m T' B) (fun R => rec R e2)]
      | None => [guard_constant ops (ty_eqb T T') ;;! refuse] end
      | _ => [refuse] end
  | EExI T t B e1 => [validate (PEx T B); guard_constant ops (prop_eqb (PEx T B) P); guard_type ops t T;
      guard_substitution ops (checked_pinst m t 0 B) (fun R => rec R e1)]
  | EExE Q e1 e2 => match Q with PEx T B => [validate Q; rec Q e1;
      guard_substitution ops (checked_pshift m 1 0 P) (fun R => rec (PAll T (PImp B R)) e2)]
      | _ => [validate Q ;;! refuse] end
  | EFloat row ts => [guard_option ops (float_row row ts) (fun R => guard_constant ops (prop_eqb R P))]
  | EInt row ts => [guard_option ops (int_row row ts) (fun R => guard_constant ops (prop_eqb R P))]
  end.

(* A program counter consumes each reached instruction. The sequence_action
   operation handles native normal/exception/undefined/exhaustion control;
   building a continuation does not execute it. Out-of-order or absent
   instructions are refused rather than silently replaced. *)
Fixpoint run_instruction_tail (code : list nat) pc (acc : action) (rest : list action) {struct rest} : action :=
  match rest with
  | [] => acc
  | a::xs => match code with
    | i::cs => if i =? pc then run_instruction_tail cs (S pc) (acc ;;! a) xs else refuse
    | [] => refuse end end.
Definition run_instructions code plan := match code,plan with
  | 0::cs,a::xs => run_instruction_tail cs 1 a xs
  | _,_ => refuse end.
Definition dispatch_from_code code validate rec P e :=
  match find_region (rule_region P e) code with
  | Some ins => run_instructions ins (source_rule_plan validate rec P e)
  | None => refuse end.

Lemma canonical_code_value : canonical_code = [
 (RHeader,[0]); (RDepth,[0]); (RFloat,[0]); (RInt,[0]); (RCond,[0;1;2;3;4]);
 (RLinear,[0;1;2]); (RAllE,[0;1;2;3]); (RImpE,[0;1;2;3]); (RAndE,[0;1;2]);
 (ROrE,[0;1;2;3]); (RFalseE,[0]); (REqE,[0;1;2;3;4]); (RHyp,[0]); (RInd,[0;1;2]);
 (RExI,[0;1;2;3]); (RExE,[0;1;2]); (RAllI,[0;1]); (RImpI,[0;1]); (RAndI,[0;1]);
 (ROrI,[0]); (RNoFalse,[0]); (RNoExists,[0]); (RRefl,[0])].
Proof. reflexivity. Qed.

(* Universal equality of the source-derived rule interpreter and the original
   rule algebra, for every evidence constructor, goal, primitive operation,
   validator, recursive call and resource parameter. This is stronger than
   successful-return equality: the frame algebra's entire action is preserved.
   It is a theorem about the restricted instruction semantics, not ISO C++. *)
Theorem canonical_dispatch_refines : forall validate rec P e,
  dispatch_from_code canonical_code validate rec P e =
  @dispatch_rules action ops normal arith_accept m max_facts validate rec P e.
Proof.
  intros validate rec P e. rewrite canonical_code_value.
  destruct e as [|T e1|Q e1 t|i|A e1|Q e1 e2|T a b M e1 e2|T c t f M e1 e2|fs cert|
                 e1 e2|Q e1 side|e1 side|Q e0 e1 e2|e1|T e1 e2|T t B e1|Q e1 e2|row ts|row ts];
    try reflexivity.
  - destruct P; reflexivity.
  - destruct P; reflexivity.
  - destruct Q; reflexivity.
  - destruct P; reflexivity.
  - destruct Q; reflexivity.
  - destruct T; reflexivity.
  - destruct P; reflexivity.
  - destruct Q; reflexivity.
  - destruct P; reflexivity.
  - destruct Q; reflexivity.
  - destruct P as [U a b|U Q|U Q|A B|A B|A B|]; try reflexivity.
    cbn [dispatch_from_code source_rule_plan rule_region dispatch_rules].
    unfold dispatch_from_code. cbn [rule_region source_rule_plan].
    destruct (checked_motive m U Q); reflexivity.
  - destruct Q; reflexivity.
Qed.
Theorem compiled_dispatch_refines : forall src code validate rec P e,
  compile_checker_program src = Some code ->
  dispatch_from_code code validate rec P e =
  @dispatch_rules action ops normal arith_accept m max_facts validate rec P e.
Proof. intros. apply compiled_checker_exact in H as [-> _]. apply canonical_dispatch_refines. Qed.
(* The reached plan is a prefix of the decoded region. A short plan is
   used only for a terminal shape refusal; it is never filled with guessed
   actions. The following lemma is independent of the action semantics. *)
Lemma run_instruction_tail_prefix : forall xs pc suffix acc,
  run_instruction_tail (seq pc (List.length xs) ++ suffix) pc acc xs =
  fold_left (sequence_action ops) xs acc.
Proof.
  induction xs as [|a xs IH]; intros pc suffix acc; simpl; [reflexivity|].
  rewrite Nat.eqb_refl. apply IH.
Qed.
Lemma run_instructions_prefix : forall a xs suffix,
  run_instructions (seq 0 (S (List.length xs)) ++ suffix) (a::xs) =
  fold_left (sequence_action ops) xs a.
Proof. intros. cbn [seq app run_instructions]. apply run_instruction_tail_prefix. Qed.
Local Ltac find_prefix := do 3 eexists; split; reflexivity.
Theorem canonical_rule_plan_prefix : forall validate rec P e,
  exists a xs suffix, source_rule_plan validate rec P e = a::xs /\
    find_region (rule_region P e) canonical_code = Some (seq 0 (S (List.length xs)) ++ suffix).
Proof.
  intros validate rec P e. rewrite canonical_code_value.
  destruct e as [|T e1|Q e1 t|i|A e1|Q e1 e2|T a b M e1 e2|T c t f M e1 e2|fs cert|
                 e1 e2|Q e1 side|e1 side|Q e0 e1 e2|e1|T e1 e2|T t B e1|Q e1 e2|row ts|row ts];
    try solve [find_prefix].
  - destruct P; find_prefix.
  - destruct P; find_prefix.
  - destruct Q; find_prefix.
  - destruct P; find_prefix.
  - destruct Q; find_prefix.
  - destruct T; find_prefix.
  - destruct P; find_prefix.
  - destruct Q; find_prefix.
  - destruct P; find_prefix.
  - destruct Q; find_prefix.
  - destruct P as [U a b|U Q|U Q|A B|A B|A B|]; try solve [find_prefix].
    cbn [source_rule_plan]. destruct (checked_motive m U Q); find_prefix.
  - destruct Q; find_prefix.
Qed.
End Execute.
