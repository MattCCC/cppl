(* One dispatcher, independent of the representation of frame actions.
   Logical and physically allocated frames supply the same primitive algebra.
   No proof rule is duplicated in the resource-sensitive interpreter. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize
  NativeRuleControl NativeControlExecution CheckedSubstitution FloatFacts IntFacts EvidenceArguments.
Import ListNotations.
Local Open Scope nat_scope.

Record frame_operations (action : Type) := mkFrameOperations {
  guard_constant : bool -> action;
  guard_predicate : (list ty -> list (prop * nat) -> bool) -> action;
  guard_type : term -> ty -> action;
  guard_option : forall X : Type, option X -> (X -> action) -> action;
  (* Checked substitution failure is a thrown SubstitutionOverflow, unlike
     normalization/row refusal. This distinction controls unwinding. *)
  guard_substitution : forall X : Type, option X -> (X -> action) -> action;
  guard_hypothesis : nat -> prop -> action;
  scope_local : ty -> action -> action;
  scope_assumption : prop -> action -> action;
  scope_motive : (prop -> action) -> ty -> prop -> action;
  scope_facts : (prop -> action) -> (prop -> evid certificate -> action) -> list (prop * evid certificate) -> (list prop -> action) -> action;
  sequence_action : action -> action -> action
}.
Arguments guard_constant {action} _ _.
Arguments guard_predicate {action} _ _.
Arguments guard_type {action} _ _ _.
Arguments guard_option {action} _ {X} _ _.
Arguments guard_substitution {action} _ {X} _ _.
Arguments guard_hypothesis {action} _ _ _.
Arguments scope_local {action} _ _ _.
Arguments scope_assumption {action} _ _ _.
Arguments scope_motive {action} _ _ _ _.
Arguments scope_facts {action} _ _ _ _ _.
Arguments sequence_action {action} _ _ _.

Section Dispatch.
Variable action : Type.
Variable ops : frame_operations action.
Variable normal : term -> option term.
Variable arith_accept : list ty -> list prop -> prop -> certificate -> bool.
Variables m max_facts : nat.
Local Infix ";;!" := (sequence_action ops) (at level 50, left associativity).
Definition dispatch_rules (validate : prop -> action)
    (rec : prop -> evid certificate -> action) (P : prop) (e : evid certificate) : action :=
    match e with
    | ERefl => match P with PEq _ a b =>
        (guard_option ops) (normal a) (fun x => (guard_option ops) (normal b) (fun y => (guard_constant ops) (term_eqb x y)))
        | _ => (guard_constant ops) false end
    | EAllI T e1 => match P with PAll T' Q => (guard_constant ops) (ty_eqb T T') ;;! (scope_local ops) T' (rec Q e1)
        | _ => (guard_constant ops) false end
    | EAllE Q e1 t => match Q with PAll T B =>
        validate Q ;;! rec Q e1 ;;! (guard_type ops) t T ;;!
        (guard_substitution ops) (checked_pinst m t 0 B) (fun R => (guard_constant ops) (prop_eqb R P))
        | _ => validate Q ;;! (guard_constant ops) false end
    | EHyp i => (guard_hypothesis ops) i P
    | EImpI A e1 => match P with PImp A' B => (guard_constant ops) (prop_eqb A A') ;;!
        (scope_assumption ops) A' (rec B e1) | _ => (guard_constant ops) false end
    | EImpE Q e1 e2 => match Q with PImp A B =>
        validate Q ;;! rec Q e1 ;;! rec A e2 ;;! (guard_constant ops) (prop_eqb B P) | _ => validate Q ;;! (guard_constant ops) false end
    | EEqE T a b M e1 e2 => validate (PEq T a b) ;;! rec (PEq T a b) e1 ;;! (scope_motive ops) validate T M ;;!
        (guard_substitution ops) (checked_pinst m b 0 M) (fun R => rec R e2) ;;!
        (guard_substitution ops) (checked_pinst m a 0 M) (fun R => (guard_constant ops) (prop_eqb R P))
    | ECond T c t f M e1 e2 => match T with TInt w s =>
        let selected := Prim OSelect w s [c;t;f] in
        (guard_type ops) selected T ;;! (scope_motive ops) validate T M ;;!
        (guard_substitution ops) (checked_pinst m selected 0 M) (fun R => (guard_constant ops) (prop_eqb R P)) ;;!
        (guard_substitution ops) (checked_pinst m t 0 M) (fun R => rec (PImp (pred c true) R) e1) ;;!
        (guard_substitution ops) (checked_pinst m f 0 M) (fun R => rec (PImp (pred c false) R) e2)
        | _ => (guard_constant ops) false end
    | ELin fs cert => (guard_constant ops) (is_eq_or_false P) ;;! (guard_constant ops) (length fs <=? max_facts) ;;!
        (scope_facts ops) validate rec fs (fun stored => (guard_predicate ops) (fun L _ => arith_accept (rev L) stored P cert))
    | EAndI e1 e2 => match P with PAnd A B => rec A e1 ;;! rec B e2 | _ => (guard_constant ops) false end
    | EAndE Q e1 side => match Q with PAnd A B => validate Q ;;! rec Q e1 ;;!
        (guard_constant ops) (prop_eqb (if side then B else A) P) | _ => validate Q ;;! (guard_constant ops) false end
    | EOrI e1 side => match P with POr A B => rec (if side then B else A) e1 | _ => (guard_constant ops) false end
    | EOrE Q e0 e1 e2 => match Q with POr A B =>
        validate Q ;;! rec Q e0 ;;! rec (PImp A P) e1 ;;! rec (PImp B P) e2 | _ => validate Q ;;! (guard_constant ops) false end
    | EFalseE e1 => rec PFalse e1
    (* A missing motive, its index bound included, is a refusal after the
       binder comparison. Only building the two cases can throw. *)
    | EInd T e1 e2 => match P with PAll T' Q =>
        match checked_motive m T' Q with
        | Some B => (guard_constant ops) (ty_eqb T T') ;;!
            (guard_substitution ops) (checked_motive_base m T' B) (fun R => rec R e1) ;;!
            (guard_substitution ops) (checked_motive_step m T' B) (fun R => rec R e2)
        | None => (guard_constant ops) (ty_eqb T T') ;;! (guard_constant ops) false end
        | _ => (guard_constant ops) false end
    | EExI T t B e1 => validate (PEx T B) ;;! (guard_constant ops) (prop_eqb (PEx T B) P) ;;! (guard_type ops) t T ;;!
        (guard_substitution ops) (checked_pinst m t 0 B) (fun R => rec R e1)
    | EExE Q e1 e2 => match Q with PEx T B => validate Q ;;! rec Q e1 ;;!
        (guard_substitution ops) (checked_pshift m 1 0 P) (fun R => rec (PAll T (PImp B R)) e2)
        | _ => validate Q ;;! (guard_constant ops) false end
    | EFloat row ts => (guard_option ops) (float_row row ts) (fun R => (guard_constant ops) (prop_eqb R P))
    | EInt row ts => (guard_option ops) (int_row row ts) (fun R => (guard_constant ops) (prop_eqb R P))
    end.
End Dispatch.

From CppL Require Import NativeTypingExecution.
Section Validation.
Variable action : Type.
Variable ops : frame_operations action.
Local Infix ";;!" := (sequence_action ops) (at level 50, left associativity).
Fixpoint validate_rules fuel (P : prop) : action :=
  match fuel with
  | O => guard_constant ops false
  | S k => match P with
    | PEq T a b => guard_type ops a T ;;! guard_type ops b T
    | PAll T Q | PEx T Q => guard_constant ops (native_type_supported T) ;;!
        scope_local ops T (validate_rules k Q)
    | PImp A B | PAnd A B | POr A B => validate_rules k A ;;! validate_rules k B
    | PFalse => guard_constant ops true end end.
End Validation.
