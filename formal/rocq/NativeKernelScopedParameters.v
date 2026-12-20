From Stdlib Require Import List String Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxDepth NativeCxxProgramDepth NativeCxxOperandSelection NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxEquations NativeKernelProgram NativeKernelDepth
  NativeKernelEntryOrder NativeKernelCallSites NativeKernelVariableOrder NativeKernelFloatFactoryResults.
From CppL Require Import NativeKernelDirectDepths NativeKernelDirectReplay NativeKernelMotivePrediction.
From CppL Require Import NativeKernelFiniteReplay NativeKernelDirectCutoff.
From CppL Require Import NativeKernelCallbackDepths.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Continuations need agree only on environments satisfying the depth
   invariant. The equations below are pointwise, even on failed binds,
   and require no extensionality axiom. *)
Definition coincide {A} (m m' : exec A) := forall d s, m d s = m' d s.
Definition agree_valid {A} E (k k' : environment -> exec A) :=
  forall e, valid_environment E e -> coincide (k e) (k' e).

Lemma chain_continuation : forall A B (m : exec A) (k k' : A -> exec B),
  (forall a, coincide (k a) (k' a)) -> coincide (chain m k) (chain m k').
Proof.
  intros * Same d s. unfold chain. destruct (m d s) as [[t a| | |]|];try reflexivity.
  apply Same.
Qed.

Lemma scoped_cell : forall A v (k k' : place -> exec A),
  (forall p, coincide (k p) (k' p)) -> coincide (with_cell v k) (with_cell v k').
Proof. intros * Same d s. unfold coincide in Same. unfold with_cell. now rewrite Same. Qed.

Lemma scoped_span : forall A r (k k' : rv -> exec A),
  (forall a, coincide (k a) (k' a)) -> coincide (spanned r k) (spanned r k').
Proof.
  intros * Same. destruct r as [v|p|p];try apply Same. destruct v;try apply Same.
  apply scoped_cell. intros. apply Same.
Qed.

Lemma scoped_reference : forall A E t a (k k' : place -> exec A),
  (forall p, coincide (k p) (k' p)) ->
  coincide (bind_reference E kernel_layout t a k) (bind_reference E kernel_layout t a k').
Proof.
  intros * Same. destruct a as [v|p|p];unfold bind_reference.
  - apply chain_continuation. intros w. now apply scoped_cell.
  - destruct t;try apply Same;apply chain_continuation;intros w;
      match goal with |- coincide (if ?b then _ else _) _ =>
        destruct b;[apply Same|intros d s;reflexivity] end.
  - destruct t;try apply Same;apply chain_continuation;intros w;
      match goal with |- coincide (if ?b then _ else _) _ =>
        destruct b;[apply Same|intros d s;reflexivity] end.
Qed.

Theorem scoped_declare : forall A E sc t x a env (k k' : environment -> exec A),
  valid_environment E env -> agree_valid E k k' ->
  coincide (declare kernel_names kernel_layout E sc t x a env k)
    (declare kernel_names kernel_layout E sc t x a env k').
Proof.
  intros * Good Same. unfold declare. destruct (resolved kernel_names sc t) as [u|];
    [|intros d s;reflexivity].
  destruct (is_reference t).
  - apply scoped_reference. intros p. apply Same. now apply valid_reference.
  - cbv zeta.
    assert (Bind : forall r, coincide
      (chain (into E kernel_layout u r) (fun v => with_cell v (fun p => k ((x,BObj u p)::env))))
      (chain (into E kernel_layout u r) (fun v => with_cell v (fun p => k' ((x,BObj u p)::env))))).
    { intros r. apply chain_continuation. intros v. apply scoped_cell. intros p.
      apply Same. now apply valid_object. }
    destruct u;try apply Bind. now apply scoped_span.
Qed.

Theorem scoped_parameters : forall A E sc ps args env (k k' : environment -> exec A),
  valid_environment E env -> agree_valid E k k' ->
  coincide (bind_params kernel_names kernel_layout E sc ps args env k)
    (bind_params kernel_names kernel_layout E sc ps args env k').
Proof.
  intros A E sc ps. induction ps as [|p ps IH];intros [|a args] env k k' Good Same;
    cbn [bind_params];try (intros d s;reflexivity).
  - exact (Same env Good).
  - apply scoped_declare;[exact Good|]. intros e OK. now apply IH.
Qed.

Lemma scoped_names : forall A E xs ps env (k k' : environment -> exec A),
  valid_environment E env -> agree_valid E k k' ->
  coincide (bind_names xs ps env k) (bind_names xs ps env k').
Proof.
  intros A E xs. induction xs as [|x xs IH];intros [|p ps] env k k' Good Same;
    cbn [bind_names];try (intros d s;reflexivity).
  - exact (Same env Good).
  - apply IH;[now apply valid_reference|exact Same].
Qed.

Theorem scoped_destructure : forall A E sc t xs r env (k k' : environment -> exec A),
  valid_environment E env -> agree_valid E k k' ->
  coincide (declare_names kernel_layout E sc t xs r env k)
    (declare_names kernel_layout E sc t xs r env k').
Proof.
  intros * Good Same. unfold declare_names. destruct (is_reference t).
  - apply scoped_reference. intros p. apply chain_continuation. intros ps.
    exact (scoped_names A E _ _ _ _ _ Good Same).
  - apply chain_continuation. intros v. apply scoped_cell. intros p.
    apply chain_continuation. intros ps. exact (scoped_names A E _ _ _ _ _ Good Same).
Qed.

Lemma scoped_destruction : forall A last (m m' : exec A), coincide m m' ->
  coincide (destroying last m) (destroying last m').
Proof. intros * C d s. unfold destroying,coincide in *. now rewrite C. Qed.

Lemma scoped_object : forall A t v (k k' : place -> exec A),
  (forall p, coincide (k p) (k' p)) ->
  forall call, coincide (with_object kernel_tables call t v k) (with_object kernel_tables call t v k').
Proof.
  intros * C call. unfold with_object. apply scoped_cell. intros p.
  destruct (destructor kernel_tables t);[apply scoped_destruction|];apply C.
Qed.

Definition local_declaration E :=
  plain_declaration kernel_names kernel_global kernel_layout E kernel_tables (kernel E).

Lemma scoped_plain : forall E sc env k k' t x i, valid_environment E env -> agree_valid E k k' ->
  coincide (local_declaration E sc env k t x i) (local_declaration E sc env k' t x i).
Proof.
  intros * Good Same. unfold local_declaration,plain_declaration.
  destruct (is_reference t).
  - destruct i;try (intros d s;reflexivity). apply chain_continuation.
    intros r. now apply scoped_declare.
  - destruct (local_type kernel_names sc env t);[|intros d s;reflexivity].
    apply chain_continuation. intros v. apply scoped_object. intros p. apply Same.
    now apply valid_object.
Qed.

Definition local_stmt E :=
  exec_stmt kernel_names kernel_global kernel_layout E kernel_tables (kernel E).

Theorem scoped_declaration : forall E sc kind current env k k' t x i,
  clean_init i = true -> valid_environment E env -> agree_valid E k k' ->
  coincide (local_stmt E sc kind current env (SDecl t x i) k)
    (local_stmt E sc kind current env (SDecl t x i) k').
Proof.
  intros * Clean Good Same. unfold local_stmt. rewrite !exec_declaration.
  destruct i;try (apply scoped_plain;assumption).
  match goal with e : expr |- _ => destruct e end;try (apply scoped_plain;assumption).
  exact (declaration_continuation E sc env k k' x _ _ _ Clean Good Same).
Qed.

Definition preserves E sc kind current (b : stmt) :=
  forall env k k', valid_environment E env -> agree_valid E k k' ->
  coincide (local_stmt E sc kind current env b k) (local_stmt E sc kind current env b k').

Theorem sequence_preserves : forall E sc kind current a b, preserves E sc kind current a ->
  preserves E sc kind current b -> preserves E sc kind current (SSeq a b).
Proof.
  intros * L R env k k' Good Same. unfold local_stmt. cbn [exec_stmt].
  apply L;[exact Good|]. intros e OK. now apply R.
Qed.

Inductive local_block : stmt -> Prop :=
| LocalSkip : local_block SSkip
| LocalAssert : local_block SStaticAssert
| LocalExpression : forall e, local_block (SExpr e)
| LocalDeclaration : forall t x i, clean_init i = true -> local_block (SDecl t x i)
| LocalSequence : forall a b, local_block a -> local_block b -> local_block (SSeq a b).

Theorem block_preserves : forall E sc kind current b, local_block b -> preserves E sc kind current b.
Proof.
  intros * Block. induction Block.
  - intros env k k' Good Same. exact (Same env Good).
  - intros env k k' Good Same. exact (Same env Good).
  - intros env k k' Good Same. unfold local_stmt. cbn [exec_stmt].
    apply chain_continuation. intros. exact (Same env Good).
  - intros env k k' Good Same. now apply scoped_declaration.
  - now apply sequence_preserves.
Qed.
