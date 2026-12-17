(* The obligations of NativeObligations.v that do not wait for the refinement:
   that its premises can be met, that every outcome and every rule is reached,
   and that the specification says something. Rows are those of CheckRows.v,
   the kernel's rule table as data. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel Consistency EvidenceReplay
  NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram
  NativeKernelEncoding NativeCxxRepresentation NativeKernelRepresentation NativeCxxLogic NativeKernelInterface NativeRecursiveLifetime KernelEntry NativeObligations CheckRows FactRows.
From CppL Require NativeBudget NativePolynomialBuilder NativeRecursiveBuilder.
Import ListNotations.

Definition rule_number (r : rule) : nat :=
  match r with
  | Refl => 0 | AllI => 1 | AllE => 2 | Hyp => 3 | ImpI => 4 | ImpE => 5 | EqE => 6 | Cond => 7 | Lin => 8 | AndI => 9
  | AndE => 10 | OrI => 11 | OrE => 12 | FalseE => 13 | Ind => 14 | ExI => 15 | ExE => 16 | FloatRow => 17 | IntRow => 18
  end.
Lemma rule_number_injective : forall a b, rule_number a = rule_number b -> a = b.
Proof. destruct a, b; intro H; try reflexivity; discriminate. Qed.
Definition applies (r : rule) (e : evid certificate) : bool :=
  existsb (fun x => Nat.eqb (rule_number r) (rule_number x)) (applied e).
Lemma applies_sound : forall r e, applies r e = true -> In r (applied e).
Proof.
  intros r e H. apply existsb_exists in H. destruct H as [x [Hx E]].
  apply Nat.eqb_eq in E. apply rule_number_injective in E. now subst.
Qed.

Theorem every_rule_is_listed : every_rule_listed.
Proof. intro r. destruct r; cbn; tauto. Qed.

Definition evidence_rows := check_rows ++ fact_rows.

(* existsb that stops at the first row: the ones after it cost a run each. *)
Fixpoint some {A} (f : A -> bool) (l : list A) : bool :=
  match l with [] => false | a :: l => if f a then true else some f l end.
Lemma some_existsb : forall A (f : A -> bool) l, some f l = existsb f l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. now destruct (f a). Qed.

Section Rows.
  Variable good : prop * evid certificate * bool -> bool.
  Definition has_row (r : rule) : bool :=
    some (fun row => if applies r (snd (fst row)) then good row else false) evidence_rows.
  Lemma row_for_some : forall rules, forallb has_row rules = true -> forall r, In r rules -> exists P e b,
    In r (applied e) /\ good (P, e, b) = true.
  Proof.
    intros rules H r Listed. rewrite forallb_forall in H. specialize (H r Listed).
    unfold has_row in H. rewrite some_existsb in H. apply existsb_exists in H. destruct H as [[[P e] b] [_ H]]. cbn [fst snd] in H.
    destruct (applies r e) eqn:E; [|discriminate]. exists P, e, b. split; [now apply applies_sound|exact H].
  Qed.
  Lemma row_for : forallb has_row all_rules = true -> forall r, exists P e b,
    In r (applied e) /\ good (P, e, b) = true.
  Proof. intros H r. exact (row_for_some all_rules H r (every_rule_is_listed r)). Qed.
End Rows.

Theorem rules_accept : every_rule_accepts.
Proof.
  intro r. destruct (row_for (fun row => if snd row then kernel_check empty_context (fst (fst row)) (snd (fst row)) else false)
    ltac:(vm_cast_no_check (eq_refl true)) r) as [P [e [b [Hr H]]]].
  cbn [fst snd] in H. destruct b; [|discriminate]. exists P, e. now split.
Qed.
Theorem rules_refuse : every_rule_refuses.
Proof.
  intro r. destruct (row_for (fun row => if snd row then false else negb (kernel_check empty_context (fst (fst row)) (snd (fst row))))
    ltac:(vm_cast_no_check (eq_refl true)) r) as [P [e [b [Hr H]]]].
  cbn [fst snd] in H. destruct b; [discriminate|]. exists P, e. split; [exact Hr|now apply negb_true_iff in H].
Qed.
Theorem rules_publish : every_rule_publishes.
Proof.
  intro r. destruct (row_for (fun row => if snd row then
      match source_says (plain_call (fst (fst row)) (snd (fst row))) with Publishes _ => true | _ => false end else false)
    ltac:(vm_cast_no_check (eq_refl true)) r) as [P [e [b [Hr H]]]].
  cbn [fst snd] in H. destruct b; [|discriminate].
  destruct (source_says (plain_call P e)) as [v| |] eqn:E; try discriminate. now exists P, e, v.
Qed.
