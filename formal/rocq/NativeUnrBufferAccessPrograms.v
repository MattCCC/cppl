(* Permissions for the actual continuation programs. Normal results
   reach the supplied continuation and exceptions use its saved stack. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferRangeShape NativeUnrBufferDistance
  NativeUnrBufferAccessSteps NativeUnrBufferAccessControl.
From CppL Require NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.

Section Programs.
Context {refs : reference_policy}.
Context {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation caught := (catches i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation reads := (read_place i a).
Local Abbreviation writes := (write_place i a).

Definition delivers {A} (p : L.prog A) (Q : A -> Prop) :=
  forall K k, caught K -> (forall v, Q v -> safe K (k v)) -> safe K (p k).

Lemma bind_result : forall A B (p : L.prog A) (q : A -> L.prog B) P Q,
  delivers p P -> (forall x, P x -> delivers (q x) Q) -> delivers (L.sequel p q) Q.
Proof.
  intros * First Next K k Catch ReturnTo. apply First; [exact Catch|].
  intros x X. exact (Next x X K k Catch ReturnTo).
Qed.
Lemma widen_result : forall A (p : L.prog A) P (Q : A -> Prop),
  delivers p P -> (forall x, P x -> Q x) -> delivers p Q.
Proof. intros * Get Im K k Catch Ret. apply Get; [exact Catch|intros x H; exact (Ret x (Im x H))]. Qed.
Lemma done_result : forall A (x : A) (Q : A -> Prop), Q x -> delivers (L.done x) Q.
Proof. intros * H K k Catch Ret. exact (Ret x H). Qed.
Lemma fault_result : forall A op (Q : A -> Prop), delivers (L.fault op) Q.
Proof. intros * K k Catch Ret. apply protect_fault. Qed.
Lemma given_result : forall A op (x : option A) (Q : A -> Prop),
  (forall v, x = Some v -> Q v) -> delivers (L.given op x) Q.
Proof. intros A op [x|] Q Get; [apply done_result; exact (Get _ eq_refl)|apply fault_result]. Qed.
Lemma load_result : forall p, reads p -> delivers (L.load p) results.
Proof. intros p Read K k Catch Ret. exact (protect_load _ _ _ _ _ _ Read Ret). Qed.
Lemma peek_result : forall p, reads p -> delivers (L.peek p) results.
Proof. intros p Read K k Catch Ret. exact (protect_peek _ _ _ _ _ _ Read Ret). Qed.
Lemma read_result : forall r, gives r -> delivers (L.read r) results.
Proof.
  intros [v|p|p] Good.
  - apply done_result. exact Good.
  - apply load_result. exact Good.
  - apply load_result, writable_read. exact Good.
Qed.

Lemma copy_result : forall v, results v -> delivers (L.copy v) results.
Proof.
  intros v Good K k Catch Ret. unfold L.copy, L.sequel.
  destruct (copying v).
  - destruct (owns_storage v); [apply protect_acquire; [exact Catch|]|]; exact (Ret _ Good).
  - apply protect_acquire; [exact Catch|apply protect_raise; exact Catch].
  - apply protect_fault.
Qed.

Theorem obtain_result : forall r, gives r -> delivers (L.obtain r) results.
Proof.
  intros [v|p|p] Good.
  - apply done_result. exact Good.
  - eapply bind_result; [apply load_result; exact Good|intros; now apply copy_result].
  - eapply bind_result; [apply load_result, writable_read; exact Good|].
    intros w W K k Catch Ret. destruct (is_scalar w); [exact (Ret w W)|].
    apply protect_write; [exact Good|now apply permitted_move|exact (Ret w W)].
Qed.

Lemma adapted_result : forall p old v, writes p -> results v ->
  delivers (L.sequel (L.given Construct (adapt kernel_layout old v))
    (fun w => L.store (negb (is_scalar w)) p w)) (fun _ => True).
Proof.
  intros * Place Good. eapply bind_result with (P := results).
  - apply given_result. intros w Eq. exact (permitted_assignment _ _ _ _ _ Eq Good).
  - intros w W K k Catch Ret. apply protect_write; [exact Place|exact W|exact (Ret tt I)].
Qed.

Theorem assign_result : forall p r, writes p -> gives r ->
  delivers (L.assign_from kernel_layout p r) (fun u => u = RLoc p).
Proof.
  intros * Place Good. unfold L.assign_from.
  eapply bind_result; [apply obtain_result; exact Good|]. intros v V.
  eapply bind_result with (P := fun _ => True); [|intros; apply done_result; reflexivity].
  destruct (owner_temporary r); [|unfold L.store_converted];
    eapply bind_result; [apply peek_result, writable_read; exact Place| |apply peek_result, writable_read; exact Place|].
  - intros old _. destruct (has_type (RUniq RAny) old); [|now apply adapted_result].
    intros K k Catch Ret. apply protect_write; [exact Place|exact V|exact (Ret tt I)].
  - intros old _. now apply adapted_result.
Qed.

Lemma catching_result : forall A (p : L.prog A) h Q, delivers p Q ->
  (forall e q, h e = Some q -> delivers q Q) -> delivers (L.catching p h) Q.
Proof.
  intros * Body HandlerOK K k Catch Ret. apply protect_enter, Body.
  - apply catch_handler; [exact Catch|]. intros e c H.
    destruct (h e) as [q|] eqn:Found; [|discriminate H]. injection H as <-.
    exact (HandlerOK e q Found K k Catch Ret).
  - intros x X. apply protect_leave. exact (Ret x X).
Qed.
Lemma quiet_result : forall A (p : L.prog A) Q, delivers p Q -> delivers (L.quiet p) Q.
Proof.
  intros * Body K k Catch Ret. apply protect_enter, Body; [apply catch_noexcept|].
  intros x X. apply protect_leave. exact (Ret x X).
Qed.
Lemma destroying_result : forall A last (p : L.prog A) Q,
  delivers last (fun _ : unit => True) -> delivers p Q -> delivers (L.destroying last p) Q.
Proof.
  intros * Last Body K k Catch Ret. apply protect_enter, Body.
  - apply catch_destructor. intro e. apply Last; [apply catch_unwinding|].
    intros _ _. now apply protect_cleaned.
  - intros x X. apply protect_leave. apply quiet_result with (Q := fun _ => True);
      [exact Last|exact Catch|intros; exact (Ret x X)].
Qed.

Lemma vector_result : forall t u xs, results (VVec t xs) -> results (VVec u xs).
Proof. intros t u xs All z [<-|Inside]; [exact I|exact (All z (or_intror Inside))]. Qed.
Lemma row_result : forall order t u rows elem,
  results (VMap order t u rows) ->
  results (VVec elem (map (fun r => VPair (fst r) (snd r)) rows)).
Proof.
  intros * All. apply O.every_vec; [exact I|]. apply Forall_forall.
  intros pair Inside. apply in_map_iff in Inside as [[key item] [<- Row]].
  intros z [<-|Part]; [apply pair_range|]. apply All. right. apply in_flat_map.
  exists (key,item). split; [exact Row|]. cbn [flat_map snd fst] in Part.
  now rewrite app_nil_r in Part.
Qed.

Lemma range_base : forall p q j, results (VInit [VIter p 0;VIter q j]) -> reads p.
Proof.
  intros * Good. apply (Good (VIter p 0)). right. apply in_flat_map.
  exists (VIter p 0). split; [now left|apply O.nodes_self].
Qed.
Lemma range_text : forall p q j, results (VInit [VIter p 0;VIter q j]) ->
  delivers (L.initialize kernel_layout RStr (VInit [VIter p 0;VIter q j])) results.
Proof.
  intros * Good K k Catch Ret. apply protect_load; [exact (range_base _ _ _ Good)|].
  intros v V. destruct v; try apply protect_fault.
  apply protect_acquire; [exact Catch|apply Ret]. apply O.every_leaf; [reflexivity|exact I].
Qed.
Lemma range_vector : forall t p q j, results (VInit [VIter p 0;VIter q j]) ->
  delivers (L.initialize kernel_layout (RVec t) (VInit [VIter p 0;VIter q j])) results.
Proof.
  intros * Good K k Catch Ret. apply protect_load; [exact (range_base _ _ _ Good)|].
  intros v V. destruct v; try apply protect_fault.
  - exact (copy_result _ (vector_result _ _ _ V) K k Catch Ret).
  - exact (copy_result _ (row_result _ _ _ _ _ V) K k Catch Ret).
Qed.

Lemma conversion_result : forall t v, results v ->
  delivers (L.given Construct (coerce kernel_layout conversion_depth t v)) results.
Proof.
  intros * Value. apply given_result. intros w Eq.
  exact (permitted_conversion _ _ _ _ _ _ Eq Value).
Qed.
Lemma copied_conversion : forall t v, results v ->
  delivers (L.sequel (L.given Construct (coerce kernel_layout conversion_depth t v)) L.copy) results.
Proof.
  intros * Value. eapply bind_result; [apply conversion_result; exact Value|exact copy_result].
Qed.

Local Ltac initialize_cases :=
  lazymatch goal with
  | |- delivers (L.given _ _) _ => apply conversion_result; assumption
  | |- delivers (L.sequel (L.given _ _) _) _ => apply copied_conversion; assumption
  | |- delivers (L.sequel (L.load _) _) _ =>
    match goal with H : results (VInit [VIter ?p 0;VIter ?q ?j]) |- _ =>
      first [exact (range_text p q j H)|apply (range_vector _ p q j H)] end
  | |- delivers (match ?x with _ => _ end) _ => destruct x; initialize_cases
  end.
Theorem initialize_result : forall t v, results v ->
  delivers (L.initialize kernel_layout t v) results.
Proof. intros t v Good. unfold L.initialize. initialize_cases. Qed.

Lemma span_result : forall p, reads p -> delivers (L.into kernel_layout RSpan (RLoc p)) results.
Proof.
  intros p Read K k Catch Ret. apply protect_load; [exact Read|].
  intros v V. destruct v; try apply protect_fault.
  - apply protect_part. intro g. apply Ret. apply O.every_leaf; [reflexivity|].
    change (visible i (Place (root p) (Some g) (NativeCxxValue.path p))).
    eapply NativeUnrBufferLinks.visible_part; [|exact (proj1 Read)].
    split; [reflexivity|exists []; now rewrite app_nil_r].
  - exact (Ret _ V).
Qed.
Theorem into_result : forall t r, gives r -> delivers (L.into kernel_layout t r) results.
Proof.
  intros t r Good. unfold L.into. destruct t, r;
    first [eapply bind_result; [apply obtain_result; exact Good|intros; now apply initialize_result]
          | apply span_result; first [exact Good|apply writable_read; exact Good]].
Qed.
End Programs.
