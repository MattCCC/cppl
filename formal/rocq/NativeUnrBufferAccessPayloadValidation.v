(* Use a single validation path for original input projections and
   stamped projections of generated propositions. The selected pointer
   carries the certificate for its actual non-null pointee. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxLogic
  NativeCxxOperands NativeCxxParser NativeCxxTyping NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferReview NativeUnrBufferStack
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferVisible NativeUnrBufferLinks
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDirect
  NativeUnrBufferAccessSteps NativeUnrBufferAccessControl NativeUnrBufferAccessPrograms
  NativeUnrBufferAccessPlans NativeUnrBufferAccessPayloadBranch
  NativeUnrBufferAccessPayloadParent NativeUnrBufferAccessScopes NativeUnrBufferAccessSyntax
  NativeUnrBufferAccessPayloadScope NativeUnrBufferAccessPayloadAssembly NativeUnrBufferAccessPayloadPush
  NativeUnrBufferAccessPayloadSites NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayload
  NativeUnrBufferAccessDispatch NativeUnrBufferAccessGrant NativeUnrBufferAccessMembers
  NativeUnrBufferBindings NativeUnrBufferAccessBinding
  NativeUnrBufferRepairShape NativeUnrBufferFactPath
  NativeUnrBufferLexical NativeUnrBufferOperandOrigin NativeUnrBufferCountOrigin.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses NativeUnrBufferAccessRoles.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

#[local] Instance policy : reference_policy := SeparateMembers.


Definition validation_reference i a path env x :=
  exists p t, validation_slot i a path p /\ assoc x env = Some (LRef t p).
Definition validation_pointer i a path := selected_pointer path (validation_slot i a path).
Definition validation_location i a path p := read_place i a p /\ validation_slot i a path p.
Definition validation_passed i a path r :=
  exists p, r = RLoc p /\ validation_slot i a path p.

Lemma input_validation : forall i a path env x, input_reference i env x ->
  validation_reference i a path env x.
Proof. intros * (p & t & Arg & At). exists p,t. exact (conj (or_introl Arg) At). Qed.

Lemma projected_validation : forall i a path p env x, validation_slot i a path p ->
  pointer_local (on_path path) p env x -> validation_pointer i a path p env x.
Proof.
  intros * Parent (b & picked & Bound & Node). exists b,picked. split; [exact Bound|].
  split; [exact Node|]. intros q ->.
  refine (validation_projection _ _ _ _ _ Parent (node_projection _ _ _ _ Node) _).
  destruct Node as (name & t & j & w & K & k & s & h & _ & _ & _ & Chosen & _).
  unfold chosen_pointer in Chosen. destruct (has_type _ _); [|discriminate].
  destruct Chosen as (c & _ & Place). injection Place as ->.
  cbn [extend NativeCxxValue.member version is_dynamic]. intros ->. reflexivity.
Qed.

Lemma input_pointer : forall i a path p env x, argument_slot i p ->
  pointer_local (on_path path) p env x -> validation_pointer i a path p env x.
Proof. intros * Arg. exact (projected_validation _ _ _ _ _ _ (or_introl Arg)). Qed.

Lemma validation_field : forall i a path p f, validation_slot i a path p ->
  validation_location i a path (NativeCxxValue.member p f).
Proof.
  intros * Parent. split.
  - exact (part_read _ _ _ 0 (PField f) (validation_visible _ _ _ _ Parent)).
  - refine (validation_projection _ _ _ _ (NativeCxxValue.member p f) Parent _ (fun h => h)).
    split; [reflexivity|now exists [PField f]].
Qed.

Lemma validation_step : forall i a path p g st, validation_location i a path p ->
  validation_location i a path (extend g p st).
Proof.
  intros * [[Vis _] Parent]. split; [exact (part_read _ _ _ _ _ Vis)|].
  refine (validation_projection _ _ _ _ _ Parent _ _).
  - split; [reflexivity|now exists [st]].
  - unfold extend. cbn [version]. intros ->. destruct (is_dynamic st); reflexivity.
Qed.

Lemma validation_parent : forall i a path code slots args f env,
  W.plan 320 = Some (code,slots) -> kernel_function 320 = Some f ->
  ordinary_bindings i a slots (fn_params f) args env ->
  (exists r, nth_error args 2 = Some r /\ validation_passed i a path r) ->
  validation_reference i a path env "proposition".
Proof.
  intros * Plan Found Bind Arg. injection Plan as <- <-.
  refine (bound_position i a (validation_slot i a path) _ _ _ _ _ _ (goal_formal _ Found) _ Bind Arg).
  reflexivity.
Qed.

Section Validation.
Variable z : O.ghost * drawing.
Variable path : path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation known := (scoped_names z path i a check_scope).
Local Abbreviation safe := (protects i a n).
Local Abbreviation catch := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation location := (validation_location i a path).
Local Abbreviation gives := (permitted_result i a).

Theorem validation_condition : forall K ns env name source x t
    (k : links -> bool -> L.prog control) (ret : control -> command), known ns env -> catch K ->
  assoc "std::get_if" ns = None -> assoc name ns = None -> validation_reference i a path env source ->
  selector_source source -> resolved kernel_names check_scope (TyName name []) = Some t ->
  W.named check_scope x = false ->
  (forall p b, let ls := selector_binding env x b in
    known (tested_names (selected_test name source x) ns) ls ->
    validation_pointer i a path p ls x -> forall bit,
    safe (Automatic b::K) (k ls bit (fun u => Leave (ret u)))) ->
  safe K (Text.test kernel_names kernel_global kernel_layout kernel_tables marks check_scope env
    (selected_test name source x) k ret).
Proof.
  intros * Scope Catch Fun Tag Parent Source Resolved Ordinary Next.
  refine (reference_condition z path i a n (validation_slot i a path) _ _ _ _ _ _ _ _ _
    Scope Catch Fun Tag Parent (validation_visible i a path) Source Resolved Ordinary _).
  intros p b ls Part Names Local. exact (Next p b Names (projected_validation _ _ _ _ _ _ Part Local)).
Qed.

Lemma validation_arrow : forall env p x f g, linear i z path -> locals z i a check_scope env ->
  validation_pointer i a path p env x -> W.named check_scope x = false -> arrow_site x f g ->
  runs (evaluated check_scope env (EArrow (EId x []) f)) (borrowed location).
Proof.
  intros * Whole Known Pointer Name Field.
  eapply widen_result; [exact (selected_arrow z path i a n _ _ _ _ _ _ Whole Known Pointer Name Field)|].
  intros r (q & -> & Part). exact (validation_field _ _ _ _ _ Part).
Qed.

Lemma validation_indirect : linear i z path -> forall m p,
  location p -> delivers i a m (L.pointee (RLoc p)) location.
Proof.
  intros Whole m p [Read Origin]. unfold L.pointee.
  assert (Safe : delivers i a m (L.load p) (fun v => subject v = true)).
  { apply checked_load; [exact Read|].
    intros * Try Get. refine (proj2 (andb_prop _ _ (validation_data _ _ _ _ _ _ _ _ _ _ _ _
      Whole Try Origin _ Get [] v eq_refl))).
    intros q [Eq _]. congruence. }
  eapply bind_result; [exact Safe|]. intros v Good.
  destruct v; try discriminate Good; try apply fault_result.
  all: first [destruct o|destruct good]; [|apply fault_result].
  all: intros K k Catch Next; apply protect_part; intro g; apply Next, validation_step; now split.
Qed.

Theorem validation_star : linear i z path -> forall p, location p ->
  runs (Text.dereference (stars kernel_tables) (RLoc p)) (borrowed location).
Proof.
  intros Whole. exact (tracked_star i a location (fun _ H => proj1 H)
    (fun p H => validation_field i a path p F_own (proj2 H)) (validation_indirect Whole) n).
Qed.

Theorem validation_push : forall env obj e, linear i z path -> locals z i a check_scope env ->
  W.direct check_scope obj = true -> W.member_use "push_back" [e] = true ->
  runs (evaluated check_scope env e) (borrowed location) ->
  runs (evaluated check_scope env (ECall (EMember obj "push_back") [e])) gives.
Proof.
  intros * Whole Known Direct Use Eval.
  refine (push_selected z path i a n _ _ _ _ Known Direct Use Eval _).
  intros p q Handle [Read Part] K k Catch Next s G sigma Try.
  change (NativeUnrBufferDistance.pending i a n G sigma (Running (Invoke 96 [RLoc p; RLoc q] k) K s)) in Try.
  refine (member_push (track:=Via path) z i a n 96 p (RLoc q) K k s (or_introl eq_refl)
    Handle Read _ Catch Next G sigma Try).
  intros v Get. exact (local_payload v (validation_data _ _ _ _ _ _ _ _ _ _ _ _
    Whole Try Part (fun _ H => match H with end) Get)).
Qed.
End Validation.
