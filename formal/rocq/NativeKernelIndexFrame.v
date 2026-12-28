From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The absence of a map in an unallocated slot need not survive a push.
   Retain the root cell for a failed fetch, or a positive vector read. *)
Definition framed_base M p :=
  forall s, extends M (memory s) -> no_map s p.

Theorem resident_base : forall M n p c,
  lookup (root p) M = Some c -> no_map (State M n) p -> framed_base M p.
Proof.
  intros * Found NoMap s Ext o k t rows F.
  apply (NoMap o k t rows). cbn [memory]. unfold fetch in F |- *.
  rewrite Found. rewrite (Ext _ _ Found) in F. exact F.
Qed.

Lemma framed_vector : forall M p ty vs,
  fetch M p = Some (VVec ty vs) -> framed_base M p.
Proof.
  intros * F s Ext.
  exact (vector_no_map _ _ _ _ (fetch_extends _ _ _ _ F Ext)).
Qed.

Lemma framed_vector_type : forall M p ty v,
  fetch M p = Some v -> has_type (RVec ty) v = true -> framed_base M p.
Proof. intros * F T. destruct v; try discriminate. eapply framed_vector; exact F. Qed.

Theorem frame_grows : forall M M' p,
  framed_base M p -> extends M M' -> framed_base M' p.
Proof. intros * Old More s Ext. exact (Old _ (extends_trans _ _ _ More Ext)). Qed.

Definition framed_bindings M env id :=
  forall s, extends M (memory s) -> index_bindings env s id.

Lemma frame_integer : forall M env ty p,
  assoc "operands" env = Some (BObj ty p) -> framed_base M p ->
  assoc "std::move" env = None ->
  framed_bindings M env (arithmetic_function "normalize_primitive" 0).
Proof. intros * B F Move s Ext. exact (IntegerOperands env s ty p B (F s Ext) Move). Qed.

Lemma frame_float : forall M env ty p,
  assoc "operands" env = Some (BObj ty p) -> framed_base M p ->
  framed_bindings M env (float_term_function "normalize_float_primitive" 0).
Proof. intros * B F s Ext. exact (FloatArguments env s ty p B (F s Ext)). Qed.

Lemma frame_type : forall M env ty p,
  assoc "node" env = Some (BRef ty p) -> framed_base M (member p F_arguments) ->
  framed_bindings M env (context_function "type_of_impl" 0).
Proof. intros * B F s Ext. exact (TypeArguments env s ty p B (F s Ext)). Qed.

Lemma frame_compare : forall M env lty lp rty rp,
  assoc "lhs" env = Some (BRef lty lp) -> framed_base M lp ->
  assoc "rhs" env = Some (BRef rty rp) -> framed_base M rp ->
  framed_bindings M env (arithmetic_function "compare_lists" 0).
Proof.
  intros * A L B R s Ext.
  exact (CompareArguments env s lty lp rty rp A (L s Ext) B (R s Ext)).
Qed.

Lemma frame_fold : forall M env ty p atype addr,
  assoc "bits" env = Some (BRef ty p) -> framed_base M p ->
  assoc "annotation" env = Some (BRef atype addr) ->
  assoc "std::get" env = None -> assoc "FloatType" env = None ->
  framed_bindings M env (float_term_function "fold" 0).
Proof.
  intros * B F A G T s Ext.
  exact (FoldArguments env s ty p atype addr B (F s Ext) A G T).
Qed.

Lemma bindings_push : forall M M' id env a c n,
  framed_bindings M env id -> extends M M' -> below n M -> n <= a ->
  framed_bindings ((a,c)::M') env id.
Proof.
  intros * Bind X B N s Ext.
  exact (Bind _ (extends_trans _ _ _ (extends_cons _ _ _ _ _ X B N) Ext)).
Qed.

(* The permutation equality is for the raw operands. A completed call
   with value parameters also records the chosen preparation order. *)
Theorem framed_return : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (covered_body id f) ->
  forall E env M M' n t v, extends M M' -> below n M' ->
  (In (i,es) (proved_calls f) \/ framed_bindings M env id) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M' n) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M' n) else State M' n) (Returned t v).
Proof.
  intros * Member Site E env M M' n t v Ext B Ready End.
  refine (conditional_return _ _ _ _ Member Site E env M' n t v B _ End).
  destruct Ready as [Earlier|Live]; [now left|right; exact (Live (State M' n) Ext)].
Qed.
