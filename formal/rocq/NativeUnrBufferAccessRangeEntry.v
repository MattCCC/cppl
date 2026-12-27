(* Both mutable range uses are ordinary projections of fields proved
   unborrowed in every permitted heap. This applies at the original
   copy and at each subsequent load, across all argument orders. *)
From Stdlib Require Import List String Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxInteger NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxSemantics NativeCxxTyping
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferWorld NativeUnrBufferOrigins NativeUnrBufferDirect NativeUnrBufferControl
  NativeUnrBufferPrograms NativeUnrBufferDecl NativeUnrBufferBindings NativeUnrBufferStatements
  NativeUnrBufferEndpoint NativeUnrBufferVisible NativeUnrBufferLinks NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferReview NativeUnrMarks NativeUnrBufferAccessSteps
  NativeUnrBufferAccessControl NativeUnrBufferAccessPrograms NativeUnrBufferAccessOperands
  NativeUnrBufferAccessArithmetic NativeUnrBufferAccessRoute NativeUnrBufferAccessIndirect
  NativeUnrBufferAccessDispatch NativeUnrBufferAccessFlow NativeUnrBufferAccessMaps
  NativeUnrBufferAccessBinding NativeUnrBufferAccessRange NativeUnrBufferAccessSpecial
  NativeUnrBufferAccessRangeWrite NativeUnrBufferAccessRangeSpan NativeUnrBufferAccessRangeCopy
  NativeUnrBufferAccessPlans
  NativeUnrBufferAccessApplications NativeUnrBufferAccessSyntax NativeUnrBufferRangeShape
  NativeUnrBufferUnwind.
From CppL Require NativeUnrBufferOperandOrigin
  NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Module Trace := NativeUnrBufferOperandOrigin.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation regular := (@respects stack_only unobserved _).

Section Loads.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation writes := (write_place i a).
Local Abbreviation checked := (bound_result i a n).

(* At either copy the raw operand itself cannot be the malformed
   object, including through the braced singleton conversion. *)
Lemma copy_operand : forall site src, NativeUnrBufferPermissions.read_place i a src ->
  runs (L.load src) (fun v => forall q f count, ~ original_field site v q f count).
Proof.
  intros site src Read. eapply widen_result; [apply load_result; exact Read|].
  intros v Good q f count (fs & Form & Get).
  assert (Inside : In (VObj (site_class site) fs) (O.nodes v)).
  { destruct Form as [->| ->]; [apply O.nodes_self|right; now left]. }
  assert (Field : range_field (site_field site) = true) by (destruct site; reflexivity).
  pose proof (range_get (site_class site) fs _ _ (Good _ Inside) Get Field) as Impossible.
  discriminate.
Qed.

Lemma range_load : forall p f, visible i p -> range_field f = true ->
  runs (L.load (NativeCxxValue.member p f)) (fun v => no_span v = true).
Proof.
  intros p f Seen Field K k Catch Return. unfold L.load. apply protect_command.
  - intros q [-> Whole]. exact (False_rect _ (O.inner_place _ _ _ _ Whole)).
  - intro. exact I.
  - intros * Heap Step. cbn [perform] in Step.
    destruct (fetch (memory s) (NativeCxxValue.member p f)) as [v|] eqn:Read;
      [|injection Step as _ <-; apply no_stop].
    destruct (parent_read _ _ _ _ Read) as (obj & Parent & Get).
    pose proof (permitted_fetch i _ (permit_plain i a) _ _ _ _ _ Heap Seen Parent) as Shape.
    assert (Plain : no_span v = true).
    { destruct obj; try discriminate Get.
      exact (range_get c fields f v (Shape _ (O.nodes_self (VObj c fields))) Get Field). }
    destruct v; injection Step as _ <-; first [apply no_stop|exact (Return _ Plain s)].
Qed.

Lemma no_monomial_table : forall sc, table_here marks sc result_monomials = false.
Proof. intro sc. vm_compute. reflexivity. Qed.

Theorem monomials_loop : forall sc kind cur env t x s k P,
  writable_name i a env "result" -> W.plain t = true ->
  (forall ls, binds_names [x] env ls -> regular (inner sc kind cur ls s)) ->
  (forall p ls, writes p -> range_binding i a t [x] p env ls ->
    checked (inner sc kind cur ls s) (accepts P)) ->
  regular (k env) -> checked (k env) (accepts P) ->
  checked (execute sc kind cur env (SForRange t [x] result_monomials s) k) (accepts P).
Proof.
  intros * (p & Bind & Right) Plain Scope Body EndScope End.
  cbn [Text.exec_stmt on_reversed]. rewrite (result_range sc env p Bind).
  apply then_flow; [|exact EndScope|exact End].
  eapply open_bind with (P := eq (RLoc (coefficients p))); [apply done_result; reflexivity|intros r <-].
  unfold Text.range_from. rewrite no_monomial_table. unfold Text.range_over.
  eapply open_bind; [|exact (each_writable i a n sc kind cur env t x s P Plain Scope Body)].
  apply selected_elements; [|intros; assumption|].
  - eapply write_projection; [exact Right|split; [reflexivity|now exists [PField 101%positive]]].
  - eapply widen_result; [exact (range_load p 101%positive (proj1 Right) eq_refl)|].
    intros [] Good; first [exact I|discriminate Good].
Qed.
End Loads.

Lemma result_terms : forall sc env p, binding_at env "result" p ->
  evaluate sc env term_receiver = L.done (RLoc (NativeCxxValue.member p F_terms)).
Proof.
  intros * Bind.
  assert (Sym : intern kernel_names "terms" = Some F_terms) by (vm_compute; reflexivity).
  assert (Field : member_of "terms" (reference_fields kernel_tables) = false)
    by (vm_compute; reflexivity).
  cbn [term_receiver Text.eval]. rewrite Sym,Field.
  pose proof (eval_bound sc env "result" _ eq_refl Bind) as Local.
  cbn [Text.eval] in Local. now rewrite Local.
Qed.

Section Index.
#[local] Instance policy : reference_policy := SeparateMembers.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation gives := (permitted_result i a).

Theorem indexed_term : forall sc env key, writable_name i a env "result" ->
  comparisons i a n -> runs (evaluated sc env key) gives ->
  runs (evaluated sc env (EIndex term_receiver key)) (method_object i a true).
Proof.
  intros * (p & Bind & Right) Calls Key.
  change (runs (L.sequel (evaluate sc env term_receiver) (fun r =>
    L.sequel (evaluate sc env key) (fun j =>
      Text.table_call marks (table_here marks sc term_receiver) Subscripts r [j]
        (Text.index_any kernel_layout (functors kernel_tables) r j)))) (method_object i a true)).
  rewrite (result_terms sc env p Bind).
  change (runs (L.sequel (evaluate sc env key) (fun j =>
      Text.table_call marks (table_here marks sc term_receiver) Subscripts
        (RLoc (NativeCxxValue.member p F_terms)) [j]
        (Text.index_any kernel_layout (functors kernel_tables)
          (RLoc (NativeCxxValue.member p F_terms)) j))) (method_object i a true)).
  eapply bind_result; [exact Key|]. intros j Good.
  apply table_choice; [|intros; reflexivity].
  eapply widen_result; [eapply unborrowed_indexed|].
  - eapply write_projection; [exact Right|split; [reflexivity|now exists [PField F_terms]]].
  - exact Good.
  - exact Calls.
  - exact (range_load i a n p F_terms (proj1 Right) eq_refl).
  - intros r [Value Write]. exact (conj Value (fun _ => Write)).
Qed.
End Index.
