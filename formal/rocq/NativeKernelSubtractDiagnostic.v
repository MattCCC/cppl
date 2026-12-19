(* Construct the two diagnostics before unwinding the local table.
   Read the target and literal arguments back from the resolved body. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState
  NativeCxxOperands NativeKernelLinear NativeKernelOrderedTableRotate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Inductive overflow_site := Coefficient | Constant.

Definition detail (site : overflow_site) : string :=
  match site with
  | Coefficient => "an arithmetic coefficient overflows the core's integers"
  | Constant => "an arithmetic constant overflows the core's integers"
  end.

Definition fail_id := linear_function "fail" 0.
Definition fail_call site := ECall (EFunction fail_id) [EStr (detail site)].

Fixpoint error_returns (body : stmt) : list (positive * string) :=
  match body with
  | SSeq a b => error_returns a ++ error_returns b
  | SBlock a | SForRange _ _ _ a => error_returns a
  | SIf _ head _ a b => error_returns head ++ error_returns a ++ error_returns b
  | SReturn (Some (ECall (EFunction i) [EStr msg])) => [(i,msg)]
  | _ => []
  end.

Definition subtract_function := Eval vm_compute in kernel_function (linear_function "Builder::subtract" 0).

Lemma captured_errors :
  match subtract_function with
  | Some f => match fn_body f with Some s => error_returns s | None => [] end
  | None => []
  end = [(fail_id,detail Coefficient);(fail_id,detail Constant)].
Proof. vm_compute. reflexivity. Qed.

Definition malformed msg :=
  VObj C_CoreError [(F_kind, VEnum E_CoreErrorKind 6); (F_detail, VStr msg)].

Lemma fail_exact : forall E msg M n,
  below n M ->
  pure (kernel E fail_id [RVal (VStr msg)]) M n
    (yields (VUnexpected (malformed msg))) nothing.
Proof.
  intros E msg M n B. unfold fail_id. enter. unfold pure. go. leave. reflexivity.
Qed.

Definition error_kind := ByValue (RExp (RClass C_Expression) (RClass C_CoreError)).
Definition diagnostic E sc env site :=
  r <- eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env (fail_call site) ;
  c <- finish kernel_layout E error_kind r ;
  returned error_kind c.

Definition rejection site :=
  RVal (VExp (RClass C_Expression) (RClass C_CoreError) false (malformed (detail site))).

Definition text_request E n site := serve E n 0 [Text (String.length (detail site))].

Lemma diagnostic_step : forall E sc env site M n d,
  diagnostic E sc env site d (State M n) =
    match text_request E n site with
    | Some e => Some (Raised (State M (S n)) e)
    | None =>
        (r <- kernel E fail_id [RVal (VStr (detail site))] ;
         c <- finish kernel_layout E error_kind r ;
         returned error_kind c) d (State M (S n))
    end.
Proof.
  intros. unfold diagnostic.
  change (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env (fail_call site)) with
    (a <- (acquire E [Text (String.length (detail site))] ;; ret (RVal (VStr (detail site)))) ;
      kernel E fail_id [a]).
  unfold text_request, chain, acquire. cbn [memory next].
  destruct (serve E n 0 _); reflexivity.
Qed.

Definition diagnostic_result M m site decision :=
  match decision with
  | Some e => Raised (State M m) e
  | None => Returned (State M m) (rejection site)
  end.

Theorem diagnostic_exact : forall E sc env site M n,
  below n M ->
  exists m, n < m /\
    ends (diagnostic E sc env site) (State M n)
      (diagnostic_result M m site (text_request E n site)) /\
    match text_request E n site with
    | Some e => m = S n /\ only_allocation e
    | None => core_error (malformed (detail site))
    end.
Proof.
  intros E sc env site M n B.
  destruct (text_request E n site) as [e|] eqn:Decision.
  - exists (S n). split; [lia|]. split.
    + exists 0. intros. now rewrite diagnostic_step, Decision.
    + split; [reflexivity|exact (serve_kind _ _ _ _ _ Decision)].
  - destruct (fail_exact E (detail site) M (S n) (below_le _ _ _ B (Nat.le_succ_diag_r _)))
      as [[ [W m] r| | |] [[k Run] Post]]; try contradiction.
    2: exact (False_rect _ (proj2 (proj2 Post))).
    destruct Post as [Store [Time ->]]. cbn [memory next] in Store, Time. subst W.
    exists m. split; [lia|]. split.
    + exists k. intros d H. rewrite diagnostic_step, Decision. unfold chain.
      rewrite Run by exact H. reflexivity.
    + exists 6%Z,(detail site). split; [lia|reflexivity].
Qed.
