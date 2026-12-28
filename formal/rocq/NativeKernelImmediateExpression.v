From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation FMapPositive.
From CppL Require NativeCxxUnits.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Invocation.
Variable E : platform.
Variable sc : scope.
Variable env : environment.

Definition actual_operands := call_roles kernel_names kernel_global kernel_layout E
  kernel_tables (kernel E) sc env.
Definition ordinary_expression i es :=
  eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env
    (ECall (EFunction i) es).

(* The old independent-operand equation still applies at the raw interface.
   A source expression can also request prepared by-value arguments. *)
Lemma expression_operands : forall i es, interfere (actual_operands es) = false ->
  call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env None i es = in_turn false (actual_operands es) (kernel E i).
Proof.
  intros * Independent.
  change (operands E false (actual_operands es) (kernel E i) = in_turn false (actual_operands es) (kernel E i)).
  unfold operands. now rewrite Independent.
Qed.

Lemma parameter_lookup : forall N fs i, PositiveMap.find i (plans_of N fs) =
  option_map (parameter_kinds N) (table_lookup i fs).
Proof.
  intros N fs i. induction fs as [|[j f] fs IH]; [destruct i; reflexivity|].
  change (PositiveMap.find i (PositiveMap.add j (parameter_kinds N f) (plans_of N fs)) =
    option_map (parameter_kinds N) (if Pos.eqb i j then Some f else table_lookup i fs)).
  destruct (Pos.eqb_spec i j) as [->|Ne].
  - rewrite PositiveMap.gss. reflexivity.
  - rewrite PositiveMap.gso; [exact IH|]. congruence.
Qed.

Lemma active_parameters : forall i f, kernel_function i = Some f ->
  PositiveMap.find i (param_kinds kernel_tables) = Some (parameter_kinds kernel_names f).
Proof.
  intros i f Def.
  assert (Table : param_kinds kernel_tables = plans_of kernel_names kernel_functions)
    by (vm_compute; reflexivity).
  rewrite Table, parameter_lookup. unfold kernel_function in Def.
  assert (Active : forall opt,
      (match opt with Some g => if at_heap_level g then None else Some g | None => None end) = Some f ->
      option_map (parameter_kinds kernel_names) opt = Some (parameter_kinds kernel_names f)).
  { intros [g|] H; [|discriminate H]. destruct (at_heap_level g); [discriminate H|].
    now injection H as <-. }
  exact (Active _ Def).
Qed.

Local Abbreviation actual_one := (argument_role kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env) (only parsing).
Lemma retained_roles : forall es, actual_operands es =
  map actual_one (filter (fun e => negb (drops_self env e)) es).
Proof.
  unfold actual_operands, call_roles. induction es as [|e es IH]; [reflexivity|].
  cbn [roles_in filter]. destruct (drops_self env e); cbn [negb map]; now rewrite IH.
Qed.

(* An EList never yields a place. A direct reference inspection of it must
   therefore have failed before any temporary could be constructed. *)
Lemma inspected_reference : forall t e d s, direct_at d s (actual_one e) ->
  let u := actual_one e in
  let v := value_unit E kernel_layout u (argument_mode (true,t,e)) in
  kind v = kind u /\ spent v = spent u /\ act v d s = act u d s.
Proof.
  intros t e d s [Seen Place] u v.
  assert (Mode : forall r, act u d s = Some (Returned s r) ->
    argument_mode (true,t,e) = NativeCxxUnits.ByReference).
  { intros r Run. specialize (Place r Run). destruct t as [t|]; [|reflexivity].
    destruct e; try reflexivity.
    unfold u, argument_role in Run. cbn [operand_of act] in Run.
    rewrite eval_list in Run. unfold chain, NativeCxxMachine.ret in Run.
    match type of Run with context [match ?o with _ => _ end] =>
      destruct o as [[a w|a x| |]|]; try discriminate Run end.
    injection Run as _ <-. discriminate Place. }
  unfold v. rewrite unit_shape. cbn [kind spent act].
  split.
  - unfold u. destruct t as [t|]; [|reflexivity].
    destruct e; try reflexivity. destruct t; reflexivity.
  - split; [reflexivity|]. unfold chain at 1.
    change (inspection d s u) in Seen. destruct Seen as [[r Run]|Bad].
    + rewrite Run, (Mode r Run). reflexivity.
    + rewrite Bad. reflexivity.
Qed.

Lemma prepared_references : forall d s scope ps es,
  let modes := map argument_mode
    (combine (map (fun p => (is_reference (par_type p), resolved kernel_names scope (par_type p))) ps) es) in
  let us := map actual_one es in
  let vs := prepared (value_unit E kernel_layout) modes us in
  Forall (ref_operand d s) (combine ps us) ->
  concerned vs = concerned us /\ changing vs = changing us /\
  forall k : list rv -> exec rv, in_turn false vs k d s = in_turn false us k d s.
Proof.
  intros d s scope ps. induction ps as [|p ps IH]; intros [|e es] modes us vs Reads;
    try solve [split; [reflexivity|split; [reflexivity|intros; reflexivity]]].
  unfold vs, modes, us in *. cbn [combine map prepared] in *.
  inversion Reads as [|x xs One Rest]; subst. destruct One as [Ref Direct].
  cbn [fst snd] in Ref, Direct. rewrite Ref.
  destruct (inspected_reference (resolved kernel_names scope (par_type p)) e d s Direct) as [Kind [Spent Act]].
  destruct (IH es Rest) as [Count [Changed Same]].
  split; [cbn [concerned]; now rewrite Kind,Count|]. split.
  - cbn [changing]. now rewrite Kind,Spent,Changed.
  - intros k. cbn [in_turn]. unfold chain at 1 2. rewrite Act.
    destruct Direct as [[[r Run]|Bad] _]; [rewrite Run; apply Same|now rewrite Bad].
Qed.

Lemma reference_expression : forall i f es d s, kernel_function i = Some f ->
  interfere (actual_operands es) = false ->
  Forall (ref_operand d s) (combine (fn_params f) (actual_operands es)) ->
  ordinary_expression i es d s = in_turn false (actual_operands es) (kernel E i) d s.
Proof.
  intros i f es d s Def Independent Reads. unfold ordinary_expression.
  rewrite direct_with_modes. unfold call_with_modes. fold (actual_operands es).
  rewrite retained_roles in Independent, Reads |- *.
  generalize dependent (filter (fun e => negb (drops_self env e)) es).
  intros xs Independent Reads.
  destruct (modes_for (param_kinds kernel_tables) i xs) as [ms|] eqn:Modes.
  - unfold modes_for in Modes. destruct xs as [|a [|b xs]]; try discriminate.
    rewrite (active_parameters _ _ Def) in Modes.
    destruct (existsb _ _) eqn:Selected; [|discriminate]. injection Modes as <-.
    destruct (prepared_references d s (scope_of f) (fn_params f) (a :: b :: xs) Reads) as [C [D Same]].
    rewrite argument_units_order. cbv zeta. unfold parameter_kinds, interfere.
    rewrite C, D. unfold interfere in Independent. rewrite Independent. apply Same.
  - cbn [argument_units]. unfold operands. now rewrite Independent.
Qed.

Definition immediate_expression pick i f stmt ty es : exec rv :=
  fun d => match d with
  | O => ordinary_expression i es 0
  | S j => immediate_call kernel_names kernel_global kernel_layout E kernel_tables
    (kernel_at E j) pick f stmt ty (combine (fn_params f) (actual_operands es)) (S j)
  end.

Record applicable i f stmt ty es d s : Prop := {
  active_definition : kernel_function i = Some f;
  active_body : fn_body f = Some stmt;
  active_kind : kind_of kernel_names (scope_of f) (fn_return f) = Some ty;
  freely_called : (String.eqb (fn_class f) "" || fn_static f)%bool = true;
  full_arguments : length (fn_params f) = length (actual_operands es);
  full_defaults : length (fn_defaults f) = length (fn_params f);
  independent : interfere (actual_operands es) = false;
  direct_reads : Forall (ref_operand d s) (combine (fn_params f) (actual_operands es))
}.

Lemma paired_exact : forall A B (xs : list A) (ys : list B), length xs = length ys ->
  map fst (combine xs ys) = xs /\ map snd (combine xs ys) = ys /\
  length (combine xs ys) = length xs.
Proof.
  intros A B xs. induction xs as [|x xs IH]; intros [|y ys] Len;
    try discriminate; [auto|].
  destruct (IH ys (Nat.succ_inj _ _ Len)) as [L [R Count]].
  cbn [map combine fst snd length]. now rewrite L,R,Count.
Qed.

Theorem immediate_expression_exact : forall pick i f stmt ty es d s,
  applicable i f stmt ty es d s ->
  immediate_expression pick i f stmt ty es d s = ordinary_expression i es d s.
Proof.
  intros pick i f stmt ty es [|j] s Ready; [reflexivity|].
  destruct Ready as [Def Body Ty Free Len Count NoChange Reads].
  destruct (paired_exact _ _ _ _ Len) as [Ps [Us L]].
  unfold immediate_expression.
  rewrite (immediate_free _ _ _ _ _ _ _ _ _ Body Ty Free _ Ps
    (eq_trans Count (eq_sym L)) _ _ _ Reads).
  rewrite (reference_expression _ _ _ _ _ Def NoChange Reads), Us.
  apply inspect_continue; [rewrite <- Us; now apply direct_operands|].
  intros rs. unfold kernel. cbn [kernel_at]. unfold kernel_body. now rewrite Def.
Qed.

Theorem immediate_expression_ends : forall pick i f stmt ty es s,
  (forall d, applicable i f stmt ty es d s) ->
  forall o, ends (immediate_expression pick i f stmt ty es) s o <-> ends (ordinary_expression i es) s o.
Proof.
  intros * Ready o. split; intros [n Run]; exists n; intros d Le; specialize (Run d Le).
  - now rewrite (immediate_expression_exact _ _ _ _ _ _ _ _ (Ready d)) in Run.
  - now rewrite (immediate_expression_exact _ _ _ _ _ _ _ _ (Ready d)).
Qed.
End Invocation.
