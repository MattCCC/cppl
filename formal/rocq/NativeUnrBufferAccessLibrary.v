(* Permissions for the library members dispatched without a user
   comparison. Mutation affects the receiver. The supplied values
   keep their own read, copy or move permissions. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxInteger NativeCxxValue NativeCxxMachine
  NativeCxxParser NativeCxxSemantics NativeKernelProgram NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferVisible
  NativeUnrBufferDirect NativeUnrBufferLinks NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessOperands NativeUnrBufferAccessArithmetic.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrBufferAccessMembers
  NativeUnrBufferAccessHandles.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.

Section Methods.
Context {refs : reference_policy}.
Context {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation reads := (read_place i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation yields := (delivers i a n).

Lemma anchor_result : forall p, reads p -> yields (L.anchor p) reads.
Proof.
  intros * Place K k Catch Ret. apply protect_anchor. intro g. apply Ret.
  eapply projected_read; [exact Place|]. split; [reflexivity|exists []; now rewrite app_nil_r].
Qed.
Lemma iterator_result : forall p j, reads p -> yields (L.iterator p j) results.
Proof.
  intros * Place. unfold L.iterator. eapply bind_result; [apply anchor_result; exact Place|].
  intros q Read. apply done_result, O.every_leaf; [reflexivity|exact Read].
Qed.

Lemma observe_result : forall m v, yields (L.observe m v) results.
Proof.
  intros m v. destruct m; cbn [L.observe]; try apply fault_result.
  all: try solve [destruct v; first [apply fault_result|apply done_result, O.every_leaf; [reflexivity|exact I]]].
  all: eapply bind_result with (P := fun _ => True); [apply given_result; intros; exact I|];
    intros j _; apply done_result, O.every_leaf; [reflexivity|exact I].
Qed.

Lemma acquire_result : forall ds, yields (L.acquire ds) (fun _ => True).
Proof.
  intros ds K k Catch Ret. apply protect_acquire; [exact Catch|exact (Ret tt I)].
Qed.
Lemma store_unit_result : forall b p v, writes p -> results v ->
  yields (L.sequel (L.store b p v) (fun _ => L.done (RVal VUnit))) gives.
Proof.
  intros * Place Value K k Catch Ret. apply protect_write; [exact Place|exact Value|].
  apply Ret, O.every_leaf; [reflexivity|exact I].
Qed.

Theorem append_result : forall p row, writes p -> (forall t, yields (row t) results) ->
  yields (L.append p row) gives.
Proof.
  intros p row Place Row. unfold L.append.
  eapply bind_result; [apply load_result, writable_read; exact Place|].
  intros v V. destruct v; try apply fault_result.
  - eapply bind_result; [apply Row|]. intros x X. destruct x; try apply fault_result.
    destruct k; try apply fault_result.
    eapply bind_result; [apply acquire_result|]. intros _ _.
    apply store_unit_result; [exact Place|apply O.every_leaf; [reflexivity|exact I]].
  - eapply bind_result; [apply acquire_result|]. intros _ _.
    eapply bind_result; [apply Row|]. intros x X.
    apply store_unit_result; [exact Place|now apply NativeUnrBufferAccessMembers.pushed_value].
Qed.

Lemma emplace_values : forall x y t, gives x -> gives y ->
  yields (L.sequel (L.obtain x) (fun v => L.sequel (L.obtain y) (fun w =>
    L.initialize kernel_layout t (VInit [v;w])))) results.
Proof.
  intros * X Y. eapply bind_result; [apply obtain_result; exact X|]. intros v V.
  eapply bind_result; [apply obtain_result; exact Y|]. intros w W.
  apply initialize_result. intros l [<-|Inside]; [exact I|].
  apply in_flat_map in Inside as [u [[<-|[<-|[]]] Here]]; [exact (V _ Here)|exact (W _ Here)].
Qed.

Definition modifying m :=
  match m with
  | MPushBack | MEmplaceBack | MClear | MReserve | MPopBack | MReset => true
  | _ => false
  end.
Definition receiver (change : bool) r :=
  match r with
  | RVal v => results v
  | RLoc p | RMove p => if change then writes p else reads p
  end.

Lemma receiver_right : forall change r, gives r ->
  (change = true -> write_target i a r) -> receiver change r.
Proof.
  intros change [v|p|p] Good Place; [exact Good| |].
  - destruct change; [exact (Place eq_refl p eq_refl)|exact Good].
  - destruct change; [exact Good|exact (writable_read i a _ Good)].
Qed.

(* A call on a moved receiver locates, reads or projects the same
   object. It never obtains the receiver as a value. *)
Lemma moved_receiver : forall m p args,
  L.call_method kernel_layout m (RMove p) args =
  L.call_method kernel_layout m (RLoc p) args.
Proof. intros m p [|x [|y [|z args]]]; destruct m; reflexivity. Qed.

Theorem observing_result : forall m r args, modifying m = false -> gives r ->
  yields (L.call_method kernel_layout m r args) gives.
Proof.
  intros m r [|u args] Plain Good; destruct m; try discriminate Plain;
    cbn [L.call_method]; try apply fault_result.
  all: try solve [apply subscript_result; exact Good].
  all: try match goal with
    | |- yields (L.sequel _ (fun v => L.sequel (L.observe _ v) _)) _ =>
      eapply bind_result; [apply read_result; exact Good|]; intros v _;
      eapply bind_result; [apply observe_result|]; intros w W; apply done_result; exact W
    end.
  all: try match goal with
    | |- yields (match ?obj with _ => _ end) _ =>
      destruct obj as [v|p|p]; try apply fault_result;
      (eapply bind_result; [apply load_result; first [exact Good|apply writable_read; exact Good]|]);
      intros v _; destruct v; try apply fault_result;
      try (eapply bind_result with (P := fun _ => True); [apply given_result; intros; exact I|]; intros j _);
      (eapply bind_result; [apply iterator_result; first [exact Good|apply writable_read; exact Good]|]);
      intros w W; apply done_result; exact W
    end.
  - eapply bind_result; [apply read_result; exact Good|]. intros v V.
    destruct v; try apply fault_result. destruct good; [apply fault_result|].
    destruct r; [apply done_result|apply location_result; exact (proj1 Good)
      |apply location_result; exact (proj1 Good)].
    intros x Here. exact (V _ (or_intror Here)).
  - eapply bind_result; [apply read_result; exact Good|]. intros v V.
    destruct v; try apply fault_result. destruct o; [|apply done_result; apply null_result].
    destruct r; try apply fault_result;
      (eapply bind_result; [apply part_result; exact (proj1 Good)|]);
      intros q Read; (apply done_result, O.every_leaf; [reflexivity|exact Read]).
Qed.

Theorem mutation_at : forall m p args, modifying m = true -> writes p ->
  Forall gives args -> yields (L.call_method kernel_layout m (RLoc p) args) gives.
Proof.
  intros m p [|x [|y [|z args]]] Change Place Args; destruct m; try discriminate Change;
    cbn [L.call_method L.located]; try apply fault_result.
  - eapply bind_result; [apply load_result, writable_read; exact Place|]. intros v _.
    destruct v; try apply fault_result;
      (apply store_unit_result; [exact Place|apply O.every_leaf; [reflexivity|exact I]]).
  - eapply bind_result; [apply load_result, writable_read; exact Place|]. intros v V.
    destruct v; try apply fault_result. destruct xs; [apply fault_result|].
    apply store_unit_result; [exact Place|now apply NativeUnrBufferAccessMembers.popped_value].
  - eapply bind_result; [apply peek_result, writable_read; exact Place|]. intros v _.
    destruct v; try apply fault_result. apply store_unit_result; [exact Place|].
    apply O.every_leaf; [reflexivity|exact I].
  - apply append_result; [exact Place|]. intro t. apply into_result. exact (Forall_inv Args).
  - apply append_result; [exact Place|]. intro t. apply into_result. exact (Forall_inv Args).
  - eapply bind_result; [apply read_result; exact (Forall_inv Args)|]. intros k _.
    eapply bind_result; [apply load_result, writable_read; exact Place|]. intros v V.
    destruct k; try apply fault_result. destruct v; try apply fault_result.
    eapply bind_result; [apply acquire_result|]. intros _ _. now apply store_unit_result.
  - apply append_result; [exact Place|]. intro t. apply emplace_values.
    + exact (Forall_inv Args).
    + exact (Forall_inv (Forall_inv_tail Args)).
Qed.

Theorem method_at : forall m p args,
  (if modifying m then writes p else reads p) ->
  Forall gives args -> yields (L.call_method kernel_layout m (RLoc p) args) gives.
Proof.
  intros m p args. destruct (modifying m) eqn:Change; intros Place Args.
  - now apply mutation_at.
  - apply observing_result; [exact Change|exact Place].
Qed.
End Methods.

Lemma modifies_name : forall name m, assoc name library_methods = Some m ->
  modifying m = mutable_method name.
Proof.
  assert (All : forallb (fun row => Bool.eqb (modifying (snd row)) (mutable_method (fst row)))
    library_methods = true) by (vm_compute; reflexivity).
  intros name m. generalize library_methods All. clear All.
  intros table. induction table as [|[s k] table IH]; intros Test Found; [discriminate|].
  apply andb_true_iff in Test as [Head Tail]. cbn [assoc] in Found.
  destruct (String.eqb name s) eqn:Match; [|exact (IH Tail Found)].
  injection Found as <-. apply String.eqb_eq in Match. subst name.
  apply Bool.eqb_true_iff. exact Head.
Qed.

(* Use the existing temporary rule only on a value receiver. Each
   mutation starts by loading or peeking at the new receiver. Reserve
   reads the requested capacity before creating the temporary. *)
Section Actual.
Context {refs : reference_policy}.
Variable z : O.ghost * NativeUnrPlatforms.drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation yields := (delivers i a n).

Local Ltac temporary m args value supplied :=
  apply NativeUnrBufferAccessHandles.materialize;
  [exact value|intros b k (cl & j & h & _ & Eq & _); discriminate|];
  intros b Place; exact (mutation_at i a n m (at_cell b) args eq_refl Place supplied).

Lemma mutation_temporary : forall m v args, modifying m = true ->
  results v -> Forall gives args ->
  yields (L.call_method kernel_layout m (RVal v) args) gives.
Proof.
  intros m v [|x [|y [|t args]]] Change Value Args; destruct m; try discriminate Change;
    cbn [L.call_method L.located]; try apply fault_result.
  - temporary MClear (@nil rv) Value Args.
  - temporary MPopBack (@nil rv) Value Args.
  - temporary MReset (@nil rv) Value Args.
  - temporary MPushBack [x] Value Args.
  - temporary MEmplaceBack [x] Value Args.
  - eapply bind_result; [apply read_result; exact (Forall_inv Args)|]. intros request K.
    assert (Read : Forall gives [RVal request]) by (constructor; [exact K|constructor]).
    temporary MReserve [RVal request] Value Read.
  - temporary MEmplaceBack [x;y] Value Args.
Qed.

Theorem call_method_result : forall m r args, receiver i a (modifying m) r ->
  Forall gives args -> yields (L.call_method kernel_layout m r args) gives.
Proof.
  intros m [v|p|p] args Right Args.
  - destruct (modifying m) eqn:Change.
    + now apply mutation_temporary.
    + apply observing_result; [exact Change|exact Right].
  - apply method_at; assumption.
  - rewrite moved_receiver. apply method_at; assumption.
Qed.

Theorem library_method_result : forall us name r args,
  member_of name ["find";"erase";"emplace";"try_emplace"] = false ->
  receiver i a (mutable_method name) r -> Forall gives args ->
  yields (Text.library_method kernel_layout us name r args) gives.
Proof.
  intros * Plain Right Args. unfold Text.library_method. rewrite Plain.
  destruct (assoc name library_methods) as [m|] eqn:Found; [|apply fault_result].
  apply call_method_result; [now rewrite (modifies_name _ _ Found)|exact Args].
Qed.
End Actual.
