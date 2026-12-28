(* What the replay of a call site of the kernel's bodies asks for. The text of a
   replay is the kernel's own: the operand expressions of the site, in the order
   that a policy takes them, and then the call, at the entry that the site
   enters. *)
From Stdlib Require Import List String ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxLogic
  NativeCxxSemantics NativeKernelProgram.
From CppL Require Import NativeUnrMachine NativeUnrRealize NativeUnrProgram NativeUnrRun NativeKernelRunRequests NativeKernelPolicyRequests.
From CppL Require Import NativeKernelEntryOrder NativeKernelCallSites NativeKernelFloatFactoryResults NativeKernelOperandChoice
  NativeKernelAdaptiveDepths.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* ls is what the machine has for the names of env: the same places and types,
   and for a function of the evaluator the text of a lambda that it runs. *)
Definition text_names (E : platform) (env : environment) (ls : links) : Prop :=
  forall near, linked E kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks near env ls.
(* The texts of the operands of a call to i in f, what it does with their
   values, and the text of the whole call. *)
Definition site_texts (f : func) (ls : links) (es : list expr) : list (L.prog rv) :=
  map (Text.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks (scope_of f) ls)
    (filter (fun e => negb (Text.drops_self ls e)) es).
Definition site_call (f : func) (ls : links) (i : positive) (es : list expr) : list rv -> L.prog rv :=
  Text.call (Marks.variant (Marks.mk_limit kernel_marks) i (Text.handed kernel_marks (scope_of f) ls i es)).
Definition call_text (f : func) (ls : links) (i : positive) (es : list expr) : L.prog rv :=
  Text.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks (scope_of f) ls (ECall (EFunction i) es).
(* The whole call runs these operands and does this with their values. *)
Theorem site_parts : forall f ls i es, exists us,
  call_text f ls i es = Text.parameter_units kernel_layout kernel_marks
    (Text.conversion_code kernel_marks (scope_of f) ls i es)
    (modes_for (param_kinds kernel_tables) i (filter (fun e => negb (Text.drops_self ls e)) es))
    us (site_call f ls i es) /\ map L.act us = site_texts f ls es.
Proof.
  intros f ls i es. exists (Text.roles_in (Text.drops_self ls) (Text.rests kernel_names kernel_global kernel_layout kernel_tables (scope_of f) ls)
    (Text.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks (scope_of f) ls) es).
  split; [reflexivity|]. unfold site_texts. generalize (Text.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks (scope_of f) ls).
  intros one. induction es as [|e es IH]; [reflexivity|]. cbn [Text.roles_in filter].
  destruct (Text.drops_self ls e); cbn [negb map]; [exact IH|]. rewrite <- IH. reflexivity.
Qed.

(* E grants what the replay of a site asks for when pick chooses the order. *)
Definition grants_replay (E : platform) (f : func) (env : environment) (ls : links) (i : positive) (es : list expr)
    (pick : next_pick) (s : state) : Prop :=
  let us := entry_roles E (kernel E) f env es in
  grants_policy E pick us (kernel E i) (site_texts f ls es) (site_call f ls i es) (NativeCxxOrderBridge.started us s).

(* Every site of a body is a text the machine and the evaluator agree on. *)
Lemma sites_plain : forallb (fun f => forallb (fun p => plain_expr widest (ECall (EFunction (fst p)) (snd p))) (body_sites (snd f)))
  kernel_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem site_plain : forall id f i es, In (id, f) kernel_functions -> In (i, es) (body_sites f) ->
  plain_expr widest (ECall (EFunction i) es) = true.
Proof.
  intros id f i es Owner Site. pose proof (proj1 (forallb_forall _ _) sites_plain _ Owner) as All.
  exact (proj1 (forallb_forall _ _) All _ Site).
Qed.
Lemma arguments_plain : forall i es, plain_expr widest (ECall (EFunction i) es) = true -> forallb (plain_expr widest) es = true.
Proof. intros i es H. cbn [plain_expr] in H. apply andb_prop in H as [H _]. exact H. Qed.

Theorem expression_performed : forall E, names_no_trial E -> forall sc env ls e, text_names E env ls -> plain_expr widest e = true ->
  performs E (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env e)
    (Text.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks sc ls e).
Proof.
  intros E Trials sc env ls e Names Plain near.
  exact (evaluation_realized E E (fun _ _ _ => eq_refl) widest ltac:(unfold widest; lia) Trials (fun _ _ _ _ _ => eq_refl)
    kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks near (kernel E)
    (fun i code args => kernel_performed E Trials i code args near) kernel_marked kernel_tabled e sc env ls Plain (Names near)).
Qed.
Theorem site_written : forall E, names_no_trial E -> forall f env ls es, text_names E env ls -> forallb (plain_expr widest) es = true ->
  written E (entry_roles E (kernel E) f env es) (site_texts f ls es).
Proof.
  intros E Trials f env ls es Names. unfold entry_roles, NativeCxxSimpleCalls.call_roles, site_texts, written.
  induction es as [|e es IH]; intros Plain; [constructor|]. cbn [forallb] in Plain. apply andb_prop in Plain as [He Hes].
  cbn [NativeCxxEquations.roles_in filter]. rewrite (linked_drops _ _ _ _ _ _ _ _ env ls e (Names 0)).
  destruct (drops_self env e); cbn [negb map]; [exact (IH Hes)|]. constructor; [|exact (IH Hes)].
  exact (expression_performed E Trials (scope_of f) env ls e Names He).
Qed.

(* A replay that E grants raises no storage exception, nor does the call in the
   order of the platform. *)
Theorem replay_outcome : forall E, names_no_trial E -> forall id f i es env ls, In (id, f) kernel_functions -> In (i, es) (body_sites f) ->
  text_names E env ls -> forall pick s, grants_replay E f env ls i es pick s ->
  forall d t e, adaptive_call E f env i es pick d s = Some (Raised t e) -> storage_failure e = false.
Proof.
  intros E Trials id f i es env ls Owner Site Names pick s Grant.
  exact (policy_outcome E pick _ (kernel E i) _ (site_call f ls i es) _
    (site_written E Trials f env ls es Names (arguments_plain i es (site_plain id f i es Owner Site)))
    (kernel_performed E Trials i (Text.handed kernel_marks (scope_of f) ls i es)) Grant).
Qed.
Theorem source_outcome : forall E, names_no_trial E -> forall id f i es env ls, In (id, f) kernel_functions -> In (i, es) (body_sites f) ->
  text_names E env ls -> forall s, grants E (call_text f ls i es) s ->
  forall d t e, row_source E f env i es d s = Some (Raised t e) -> storage_failure e = false.
Proof.
  intros E Trials id f i es env ls Owner Site Names s Grant.
  exact (granted_outcome E _ _ s (expression_performed E Trials (scope_of f) env ls _ Names (site_plain id f i es Owner Site)) Grant).
Qed.
