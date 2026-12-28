(* The by-value operands binding survives the statements before the
   conditional std::swap. Declarations can extend the block environment.
   Branches and range loops restore it on the way out. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax
  NativeCxxSemantics NativeCxxTyping NativeCxxParser NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrMarks NativeUnrHost
  NativeUnrBufferJoin NativeUnrBufferReview NativeUnrBufferStack NativeUnrBufferDecl
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferOperands NativeUnrBufferExpressions
  NativeUnrBufferControl
  NativeUnrBufferStatements.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource NativeUnrBufferSwap.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Swap := NativeUnrBufferSwap.
Local Abbreviation statement :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).

(* Only the prefix can introduce names that are still in scope at
   the swap. The guard and the return expression use the usual checker. *)
Definition local_statement s :=
  unmarked_locals s &&
  match s with
  | SDecl t x _ => negb (is_reference t || String.eqb "operands" x || String.eqb "std::swap" x)
  | SIf _ _ _ _ _ | SForRange _ _ _ _ => true
  | _ => false
  end.

Fixpoint dissect (s : stmt) : option (list stmt * bool * expr * option expr) :=
  match s with
  | SBlock b => dissect b
  | SSeq (SIf flag _ (CExpr e) _ _) (SReturn r) => Some ([],flag,e,r)
  | SSeq a b => option_map (fun '(xs,flag,e,r) => (a::xs,flag,e,r)) (dissect b)
  | _ => None
  end.

Definition swap_guard flag e :=
  SIf flag SSkip (CExpr e) (SBlock (SExpr Swap.exchange)) SSkip.

Definition captured_shape s :=
  match dissect s with
  | Some (xs,flag,e,r) =>
      s = SBlock (fold_right SSeq (SSeq (swap_guard flag e) (SReturn r)) xs) /\
      forallb local_statement xs = true
  | None => False
  end.

Definition entry_shape j :=
  match kernel_function j with
  | Some f => match fn_body f with Some s => captured_shape s | None => False end
  | None => False
  end.

Lemma both_entries : entry_shape 305 /\ entry_shape 367.
Proof. vm_compute. repeat split. Qed.

Section Inspection.
Context {review : traversal} {watch : monitor}.
Hypothesis Client : client_only = false.
Local Lemma all_scopes : forall sc, valid_scope sc.
Proof. intros sc In. rewrite Client in In. discriminate. Qed.

Definition checked s :=
  match dissect s with
  | Some (xs,_,e,r) => forallb instructions xs && numbers e && instructions (SReturn r)
  | None => false
  end.

Lemma plain_scope : forall sc kind s env k,
  unmarked_locals s = true -> instructions s = true -> linked env ->
  (forall ls, linked ls -> respects (k ls)) ->
  respects (statement sc kind None env s k).
Proof.
  intros * Plain Code Env Ret.
  refine (@statements_scope review watch sc (all_scopes sc) (stmt_binders s) _
    s (incl_refl _) Code kind None env k Env Ret).
  intros x t n ls Binder Mark.
  pose proof (proj1 (forallb_forall _ _) Plain (x,t) Binder) as No.
  cbn [snd] in No. rewrite Mark in No. discriminate.
Qed.

(* For a declaration only its newly bound link needs to be retained
   from the abstract environment supplied by statements_scope. *)
Lemma local_scope : forall sc kind s env k,
  local_statement s = true -> instructions s = true -> linked env ->
  (forall ls, linked ls ->
    assoc "operands" ls = assoc "operands" env ->
    assoc "std::swap" ls = assoc "std::swap" env -> respects (k ls)) ->
  respects (statement sc kind None env s k).
Proof.
  intros * Ordinary Code Env Ret. apply andb_prop in Ordinary as [Plain Form].
  pose proof (plain_scope sc kind s env) as General.
  destruct s; try discriminate Form.
  2-3: exact (General (fun _ => k env) Plain Code Env (fun _ _ => Ret env Env eq_refl eq_refl)).
  apply negb_true_iff,orb_false_iff in Form as [Form SwapName].
  apply orb_false_iff in Form as [Ref Name].
  set (after := fun ls : links =>
    match ls with [] => k env | (_,l)::_ => k ((s,l)::env) end).
  assert (Keep : forall ls, linked ls -> respects (after ls)).
  { intros [|[y l] ys] Ls; [exact (Ret env Env eq_refl eq_refl)|].
    unfold after. apply Ret.
    - apply linked_cons; [exact Env|]. destruct l as [| |f|u|]; try exact I.
      + apply (proj1 Ls y f). cbn [assoc]. now rewrite String.eqb_refl.
      + apply (proj2 Ls y u). cbn [assoc]. now rewrite String.eqb_refl.
    - cbn [assoc]. now rewrite Name.
    - cbn [assoc]. now rewrite SwapName. }
  pose proof (General after Plain Code Env Keep) as Good.
  destruct i as [|e|es|es]; try destruct e; cbn [Text.exec_stmt] in Good |- *;
    try rewrite Ref in Good |- *; exact Good.
Qed.

Lemma exchange_sequence : forall xs flag e r sc kind env a,
  forallb local_statement xs = true -> forallb instructions xs = true ->
  numbers e = true -> instructions (SReturn r) = true -> linked env ->
  assoc "operands" env = Some (LObj Swap.term_vector (at_cell a)) ->
  (forall ls, linked ls ->
    assoc "operands" ls = Some (LObj Swap.term_vector (at_cell a)) ->
    assoc "std::swap" ls = assoc "std::swap" env ->
    respects (evaluated sc ls Swap.exchange)) ->
  respects (statement sc kind None env
    (fold_right SSeq (SSeq (swap_guard flag e) (SReturn r)) xs) (fun _ => L.done CNext)).
Proof.
  induction xs as [|first xs IH]; intros flag e r sc kind env a Plain Code Test Finish Env Bound Call.
  - cbn [fold_right swap_guard Text.exec_stmt Text.test].
    apply then_scope; [|exact (return_scope sc kind None env r (fun _ => L.done CNext) (all_scopes sc) Finish Env)].
    apply bind_scope; [exact (eval_scope e Test sc env (all_scopes sc) Env)|].
    intro. apply bind_scope; [apply truth_scope|]. intros [|]; [|apply done_scope].
    apply then_scope; [|apply done_scope]. apply bind_scope.
    + exact (Call env Env Bound eq_refl).
    + intro. apply done_scope.
  - apply andb_prop in Plain as [Head Plain]. apply andb_prop in Code as [One Code].
    cbn [fold_right Text.exec_stmt]. apply local_scope; [exact Head|exact One|exact Env|].
    intros ls Links Same Std. rewrite Bound in Same.
    refine (IH _ _ _ _ _ _ _ Plain Code Test Finish Links Same _).
    intros next L Name Here. exact (Call next L Name (eq_trans Here Std)).
Qed.

Theorem exchange_body_scope : forall j f body kind env a,
  (j = 305%positive \/ j = 367%positive) ->
  kernel_function j = Some f -> fn_body f = Some body ->
  checked body = true -> linked env ->
  assoc "operands" env = Some (LObj Swap.term_vector (at_cell a)) ->
  (forall ls, linked ls ->
    assoc "operands" ls = Some (LObj Swap.term_vector (at_cell a)) ->
    assoc "std::swap" ls = assoc "std::swap" env ->
    respects (evaluated (scope_of f) ls Swap.exchange)) ->
  respects (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks
    (scope_of f) kind body env).
Proof.
  intros * Site Found Body Pass Env Bound Call.
  assert (Shape : entry_shape j).
  { destruct Site as [->| ->]; [exact (proj1 both_entries)|exact (proj2 both_entries)]. }
  unfold entry_shape in Shape. rewrite Found,Body in Shape.
  unfold captured_shape in Shape. unfold checked in Pass.
  destruct (dissect body) as [[[[xs flag] e] r]|]; [|contradiction].
  destruct Shape as [-> Plain]. apply andb_prop in Pass as [Pass Finish].
  apply andb_prop in Pass as [Code Test].
  unfold Text.body_in. apply bind_scope; [|apply result_scope].
  cbn [Text.exec_stmt]. apply then_scope; [|apply done_scope].
  exact (exchange_sequence xs flag e r _ _ _ _ Plain Code Test Finish Env Bound Call).
Qed.
End Inspection.
