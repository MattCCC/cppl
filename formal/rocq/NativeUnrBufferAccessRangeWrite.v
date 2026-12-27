(* A mutable reference needs separation at the actual iteration element.
   A span may redirect enumeration to a different root. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferReview NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDecl
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferControl NativeUnrBufferDispatch
  NativeUnrBufferStatements NativeUnrBufferAccessPrograms NativeUnrBufferAccessBinding
  NativeUnrBufferAccessFlow NativeUnrBufferAccessDispatch NativeUnrBufferAccessOperands
  NativeUnrBufferAccessLibrary NativeUnrBufferAccessRange
  NativeUnrBufferAccessIndirect NativeUnrBufferAccessSteps.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses
  NativeUnrBufferOperandOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Trace := NativeUnrBufferOperandOrigin.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation regular := (@respects stack_only unobserved _).

Section Enumerate.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation writes := (write_place i a).
Local Abbreviation checked := (bound_result i a n).

Definition window (D : place -> Prop) p f count :=
  forall g j, In j (seq f count) ->
    D (Place (root p) (Some g) (NativeCxxValue.path p ++ [PIdx j])).

Lemma window_elements : forall D p f count, window D p f count ->
  runs (L.span_places p f count) (Forall D).
Proof.
  intros * All. unfold L.span_places.
  assert (Go : runs (L.sequel (L.part p (PIdx 0)) (fun q =>
      L.done (map (fun j => Place (root p) (version q)
        (NativeCxxValue.path p ++ [PIdx j])) (seq f count)))) (Forall D)).
  { intros K k Catch Next. apply protect_part. intro g. apply Next, Forall_forall.
    intros x Here. apply in_map_iff in Here as [j [<- InJ]].
    unfold extend. cbn [version is_dynamic].
    destruct (version p); apply All; exact InJ. }
  destruct (NativeCxxValue.path p) as [|st tail] eqn:Route in Go |- *; [|destruct st]; try exact Go.
  destruct p as [[|b] [g|] path]; try apply fault_result.
  cbn in Route. subst path. destruct tail as [|st tail]; [|apply fault_result].
  destruct f, count; try apply fault_result. apply done_result. constructor.
Qed.

Definition span_window D v :=
  match v with VSpan p f count => window D p f count | _ => True end.

(* Obtain the continuation directly from the source operation. *)
Definition enumerate (p : place) : value -> L.prog (list place) :=
  ltac:(let program := eval cbn [L.elements] in (L.elements (RLoc p)) in
    lazymatch program with L.sequel _ ?continuation => exact continuation end).

Lemma selected_values : forall D p v, writes p -> (forall x, writes x -> D x) ->
  span_window D v -> runs (enumerate p v) (Forall D).
Proof.
  intros D p v Right Own Good.
  assert (Over : forall g (index : nat -> NativeCxxValue.step) js,
    Forall D (map (fun j => Place (root p) g (NativeCxxValue.path p ++ [index j])) js)).
  { intros *; apply Forall_forall. intros x Here. apply in_map_iff in Here as [j [<- InJ]].
    apply Own. eapply write_projection; [exact Right|split; [reflexivity|now exists [index j]]]. }
  unfold enumerate. eapply bind_result; [now apply writable_part|].
  intros q _. destruct v; try apply fault_result.
  - apply done_result, Over.
  - apply done_result, Over.
  - apply window_elements. exact Good.
Qed.

Lemma selected_elements : forall D p, writes p -> (forall x, writes x -> D x) ->
  runs (L.load p) (span_window D) -> runs (L.elements (RLoc p)) (Forall D).
Proof.
  intros D p Right Own Load. cbn [L.elements]. eapply bind_result; [exact Load|].
  intros v Good. exact (selected_values D p v Right Own Good).
Qed.

Lemma own_elements : forall p, writes p ->
  runs (L.load p) (fun v => self_contained v = true) ->
  runs (L.elements (RLoc p)) (Forall writes).
Proof.
  intros * Place Load. apply selected_elements; [exact Place|intros; assumption|].
  eapply widen_result; [exact Load|]. intros [] Tag; first [exact I|discriminate Tag].
Qed.
End Enumerate.

Definition reverse_premises := ECall (EId "std::views::reverse" []) [EId "premises" []].
Definition result_monomials := EMember (EId "result" []) "monomials".
Local Abbreviation iteration sc kind cur env t x s :=
  (fun p => Text.declare kernel_names kernel_layout marks sc t x (RLoc p) env
    (fun ls => execute sc kind cur ls s (fun _ => L.done CNext))).
Section Body.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation writes := (write_place i a).
Local Abbreviation checked := (bound_result i a n).
Lemma each_writable : forall sc kind cur env t x s P,
  W.plain t = true ->
  (forall ls, binds_names [x] env ls -> regular (inner sc kind cur ls s)) ->
  (forall p ls, writes p -> range_binding i a t [x] p env ls ->
    checked (inner sc kind cur ls s) (accepts P)) ->
  forall ps, Forall writes ps ->
    checked (L.for_each ps (iteration sc kind cur env t x s)) (accepts P).
Proof.
  intros * Plain Scope Body.
  apply each_at.
  - intro p. apply declared_links. exact Scope.
  - intros p Right. apply ordinary_parameter; [exact Plain|now apply writable_read| |].
    + intros l Obj. apply Scope. econstructor; [exact Obj|constructor].
    + intros l Good. apply (Body p _ Right). now exists l.
Qed.
End Body.

Section Reverse.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation writes := (write_place i a).
Local Abbreviation checked := (bound_result i a n).

Theorem premises_loop : forall b sc kind cur env t x s k P,
  Trace.linear i z path -> self_birth z path b -> writes (at_cell b) ->
  binding_at env "premises" (at_cell b) -> W.plain t = true ->
  (forall ls, binds_names [x] env ls -> regular (inner sc kind cur ls s)) ->
  (forall p ls, writes p -> range_binding i a t [x] p env ls ->
    checked (inner sc kind cur ls s) (accepts P)) ->
  regular (k env) -> checked (k env) (accepts P) ->
  checked (execute sc kind cur env (SForRange t [x] reverse_premises s) k) (accepts P).
Proof.
  intros * Linear Birth Right Bind Plain Scope Body EndScope End.
  cbn [Text.exec_stmt reverse_premises on_reversed]. rewrite String.eqb_refl.
  rewrite (eval_bound sc env "premises" _ eq_refl Bind).
  apply then_flow; [|exact EndScope|exact End].
  eapply open_bind with (P := eq (RLoc (at_cell b))); [apply done_result; reflexivity|intros r <-].
  eapply open_bind; [apply own_elements; [exact Right|exact (self_load z path i a n b Linear Birth Right)]|].
  intros ps All. refine (each_writable i a n sc kind cur env t x s P Plain Scope Body _ _).
  now apply Forall_rev.
Qed.
End Reverse.
