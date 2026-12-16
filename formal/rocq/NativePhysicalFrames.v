(* Execute the existing frame-rule algebra on allocated vectors, rather than
   just constraining their abstract capacities. A physical state contains
   both live buffers, each with its own owner namespace. Numeric address
   intervals must be disjoint across the two namespaces. The placement
   policy is untrusted: an unsuitable placement refuses allocation.
   This is a refinement of represented executions, not a verification of
   the compiler or the linked C++ allocator implementation. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize NativeRuleControl
  NativeExecution NativeOwnedStorage NativeMemoryAccess NativeAllocatorBridge
  NativeContainers NativeVectorAllocation NativeAllocatedVectorLifetime
  NativeFactStorage NativeFramePayloads NativeAcceptance NativeLayoutInjectivity NativeRecursiveValue NativeRecursiveLifetime NativeCheckerFrames NativeFrameProgram NativeCheckerGrammar NativeCheckerProgram NativeCheckerTrace NativeFrameSafety NativeFrameAllocation
  NativeDepthChecker NativeValidatorSource NativeControlExecution NativeTypingExecution
  NativeStackExecution CheckedSubstitution NativeConfiguredCheck NativeBudget NativePublicLifecycle NativePublicSource KernelFuel.
From CppL Require Import NativeFrameSpanExecution.
Import ListNotations.
Local Open Scope nat_scope.

Record physical_frames := {
  physical_locals : allocated_vector ty;
  physical_assumptions : allocated_vector (prop * nat);
  physical_payloads : frame_payloads
}.
Definition project_frames s := mkStacks (av_values (physical_locals s)) (av_values (physical_assumptions s)).
Definition physical_disjoint s := forall p q a b,
  laid_layout (av_heap (physical_locals s)) p = Some a ->
  laid_layout (av_heap (physical_assumptions s)) q = Some b -> layout_disjoint a b.
(* Each private arena owns at most one live buffer. Comparing only the
   current layouts is extensionally the complete disjointness check on all
   reachable states, with no quadratic traversal of allocation history. *)
Definition physical_disjointb s :=
  match vector_live_layout (physical_locals s), vector_live_layout (physical_assumptions s) with
  | Some a, Some b => layout_disjointb a b
  | _, _ => true end.
Theorem physical_disjoint_exact : forall l h s,
  vector_allocation_wf l 0 (physical_locals s) -> vector_allocation_wf h 1 (physical_assumptions s) ->
  physical_disjointb s = true <-> physical_disjoint s.
Proof.
  intros l h s L H. unfold physical_disjointb,physical_disjoint. split.
  - intros D p q a b P Q.
    rewrite (vector_live_layout_complete _ _ _ _ _ _ L P),
            (vector_live_layout_complete _ _ _ _ _ _ H Q) in D.
    now apply layout_disjointb_exact.
  - intros D. destruct (vector_live_layout (physical_locals s)) as [a|] eqn:A;
      destruct (vector_live_layout (physical_assumptions s)) as [b|] eqn:B; try reflexivity.
    destruct (vector_live_layout_witness _ _ _ A) as [p P].
    destruct (vector_live_layout_witness _ _ _ B) as [q Q].
    apply layout_disjointb_exact. exact (D p q a b P Q).
Qed.
Definition physical_payload_matches s := payload_matches (physical_payloads s)
  (local_values (project_frames s)) (assumption_values (project_frames s)).
Definition physical_wf l h s := vector_allocation_wf l 0 (physical_locals s) /\
  vector_allocation_wf h 1 (physical_assumptions s) /\ physical_disjoint s /\
  payload_wf (physical_payloads s) /\ physical_payload_matches s.
Lemma physical_project_wf : forall l h s, physical_wf l h s -> frames_wf (project_frames s).
Proof. intros l h s [L [H _]]. split; [exact (proj1 L)|exact (proj1 H)]. Qed.
Definition physical_empty l h := {| physical_locals := allocated_empty l 0; physical_assumptions := allocated_empty h 1;
  physical_payloads := empty_payloads |}.
Lemma physical_empty_wf : forall l h, physical_wf l h (physical_empty l h).
Proof.
  intros l h. split; [apply allocated_empty_wf|]. split; [apply allocated_empty_wf|]. split.
  - intros p q a b P Q; discriminate P.
  - split; [apply empty_payloads_wf|apply empty_payloads_matches].
Qed.
Lemma physical_empty_projection : forall l h, project_frames (physical_empty l h) = empty_frames.
Proof. reflexivity. Qed.
Definition replace_locals s v p := {| physical_locals := v; physical_assumptions := physical_assumptions s;
  physical_payloads := p |}.
Definition replace_assumptions s v p := {| physical_locals := physical_locals s; physical_assumptions := v;
  physical_payloads := p |}.

(* Select only placements whose proposed address extent is disjoint from
   the OTHER live buffer. The existing allocation operation also checks
   against its own old buffer. Both checks precede publication. *)
Definition needs_growth {A} (v : allocated_vector A) :=
  vector_capacity (av_values v) <=? vector_size (av_values v).
Record placement_policy := {
  local_place : allocated_vector ty -> nat * nat;
  assumption_place : allocated_vector (prop * nat) -> nat * nat;
  local_copy_budget : ty -> nat;
  assumption_copy_budget : prop -> nat;
  fact_reserve_failure : nat -> option exception_kind;
  fact_copy_budget : prop -> nat
}.
Definition physical_push_local l place T s : outcome physical_frames unit :=
  let v := physical_locals s in let (base,slot) := local_place place v in
  if needs_growth v && negb (avoids_vector (physical_assumptions s)
      (allocation_layout l (capacity_for (av_values v)) base 0)) then Raised s AllocationFailure else
  match push_storage l 0 T base slot v with
  | Returned next _ =>
      match payload_push true (type_layout T) (local_copy_budget place T) (physical_payloads s) with
      | Returned p _ => let t := replace_locals s next p in
          if physical_disjointb t then Returned t tt else Raised s AllocationFailure
      | Raised _ ex => Raised s ex | Undefined => Undefined | Terminated => Terminated end
  | Raised _ ex => Raised s ex | Undefined => Undefined | Terminated => Terminated end.
Definition physical_push_assumption h place A s : outcome physical_frames unit :=
  let v := physical_assumptions s in let (base,slot) := assumption_place place v in
  if needs_growth v && negb (avoids_vector (physical_locals s)
      (allocation_layout h (capacity_for (av_values v)) base 1)) then Raised s AllocationFailure else
  match push_storage h 1 (A,vector_size (av_values (physical_locals s))) base slot v with
  | Returned next _ =>
      match payload_push false (assumption_layout (A,vector_size (av_values (physical_locals s))))
          (assumption_copy_budget place A) (physical_payloads s) with
      | Returned p _ => let t := replace_assumptions s next p in
          if physical_disjointb t then Returned t tt else Raised s AllocationFailure
      | Raised _ ex => Raised s ex | Undefined => Undefined | Terminated => Terminated end
  | Raised _ ex => Raised s ex | Undefined => Undefined | Terminated => Terminated end.

(* All completed pushes preserve the storage invariant. A successful push
   projects to the EXACT existing vector operation, not just equal values.
   Physical allocation failure is allowed to be more restrictive. *)
Lemma physical_push_local_contract : forall l h place T s,
  physical_wf l h s ->
  match physical_push_local l place T s with
  | Returned t _ => physical_wf l h t /\
      vector_push T (capacity_for (frame_locals (project_frames s)))
        (capacity_failure l (frame_locals (project_frames s))) (frame_locals (project_frames s)) =
        Returned (frame_locals (project_frames t)) tt /\
      physical_assumptions t = physical_assumptions s
  | Raised t _ => t = s | Undefined => False | Terminated => True end.
Proof.
  intros l h place T s [L [H [D [W Match]]]]. unfold physical_push_local.
  destruct (local_place place (physical_locals s)) as [base slot]. destruct (_ && _); [reflexivity|].
  pose proof (push_storage_defined _ _ _ _ T base slot L) as Defined.
  destruct (push_storage l 0 T base slot (physical_locals s)) as [v []|v ex| |] eqn:P;
    try contradiction; try exact I; try reflexivity.
  destruct (payload_push_defined true (type_layout T) (local_copy_budget place T) (physical_payloads s)) as [p [C|C]];
    rewrite C; [|reflexivity].
  destruct (physical_disjointb (replace_locals s v p)) eqn:B; [|reflexivity].
  destruct (push_storage_refines _ _ _ _ _ _ _ _ L P) as [V [_ Projection]].
  destruct (payload_push_local_matches T _ _ _ _ _ W Match C) as [WP MP].
  split.
  - split; [exact V|]. split; [exact H|]. split.
    + apply (proj1 (physical_disjoint_exact l h (replace_locals s v p) V H)); exact B.
    + split; [exact WP|]. unfold physical_payload_matches, local_values, assumption_values, project_frames, replace_locals. cbn [physical_locals physical_assumptions physical_payloads frame_locals frame_assumptions].
      rewrite (vector_push_values _ _ _ _ _ _ Projection). exact MP.
  - split; [exact Projection|reflexivity].
Qed.
Lemma physical_push_assumption_contract : forall l h place A s,
  physical_wf l h s ->
  match physical_push_assumption h place A s with
  | Returned t _ => physical_wf l h t /\
      vector_push (A,vector_size (frame_locals (project_frames s)))
        (capacity_for (frame_assumptions (project_frames s)))
        (capacity_failure h (frame_assumptions (project_frames s))) (frame_assumptions (project_frames s)) =
        Returned (frame_assumptions (project_frames t)) tt /\
      physical_locals t = physical_locals s
  | Raised t _ => t = s | Undefined => False | Terminated => True end.
Proof.
  intros l h place A s [L [H [D [W Match]]]]. unfold physical_push_assumption.
  destruct (assumption_place place (physical_assumptions s)) as [base slot]. destruct (_ && _); [reflexivity|].
  pose proof (push_storage_defined _ _ _ _ (A,vector_size (av_values (physical_locals s))) base slot H) as Defined.
  destruct (push_storage h 1 (A,vector_size (av_values (physical_locals s))) base slot (physical_assumptions s))
    as [v []|v ex| |] eqn:P; try contradiction; try exact I; try reflexivity.
  destruct (payload_push_defined false (assumption_layout (A,vector_size (av_values (physical_locals s))))
    (assumption_copy_budget place A) (physical_payloads s)) as [p [C|C]]; rewrite C; [|reflexivity].
  destruct (physical_disjointb (replace_assumptions s v p)) eqn:B; [|reflexivity].
  destruct (push_storage_refines _ _ _ _ _ _ _ _ H P) as [V [_ Projection]].
  destruct (payload_push_assumption_matches _ _ _ _ _ _ W Match C) as [WP MP].
  split.
  - split; [exact L|]. split; [exact V|]. split.
    + apply (proj1 (physical_disjoint_exact l h (replace_assumptions s v p) L V)); exact B.
    + split; [exact WP|]. unfold physical_payload_matches, local_values, assumption_values, project_frames, replace_assumptions. cbn [physical_locals physical_assumptions physical_payloads frame_locals frame_assumptions].
      rewrite (vector_push_values _ _ _ _ _ _ Projection). exact MP.
  - split; [exact Projection|reflexivity].
Qed.

Definition physical_pop_local l s : outcome physical_frames unit :=
  match allocated_pop l 0 (physical_locals s) with
  | Returned v _ => match payload_pop true (physical_payloads s) with
      | Some p => Returned (replace_locals s v p) tt | None => Undefined end
  | Raised _ ex => Raised s ex | Undefined => Undefined | Terminated => Terminated end.
Definition physical_pop_assumption h s : outcome physical_frames unit :=
  match allocated_pop h 1 (physical_assumptions s) with
  | Returned v _ => match payload_pop false (physical_payloads s) with
      | Some p => Returned (replace_assumptions s v p) tt | None => Undefined end
  | Raised _ ex => Raised s ex | Undefined => Undefined | Terminated => Terminated end.
Lemma physical_pop_local_total : forall l h s,
  physical_wf l h s -> local_values (project_frames s) <> [] ->
  exists t, physical_pop_local l s = Returned t tt /\ physical_wf l h t /\
    vector_pop (frame_locals (project_frames s)) = Returned (frame_locals (project_frames t)) tt /\
    physical_assumptions t = physical_assumptions s.
Proof.
  intros l h s [L [H [D [W Match]]]] N. unfold physical_pop_local.
  destruct (allocated_pop_total _ _ _ _ L N) as [v P]. rewrite P.
  destruct (allocated_pop_refines _ _ _ _ _ L P) as [V [R [_ Layout]]].
  destruct (payload_pop_local_matches _ _ _ W Match N) as [p [Pop [WP MP]]]. rewrite Pop.
  exists (replace_locals s v p). split; [reflexivity|]. split.
  - split; [exact V|]. split; [exact H|]. split.
    + unfold physical_disjoint in *. cbn [replace_locals physical_locals physical_assumptions].
      intros a b x y A B. rewrite Layout in A. eapply D; eauto.
    + split; [exact WP|]. unfold physical_payload_matches, local_values, assumption_values, project_frames, replace_locals. cbn [physical_locals physical_assumptions physical_payloads frame_locals frame_assumptions].
      rewrite (vector_pop_values _ _ _ R). exact MP.
  - split; [exact R|reflexivity].
Qed.
Lemma physical_pop_assumption_total : forall l h s,
  physical_wf l h s -> assumption_values (project_frames s) <> [] ->
  exists t, physical_pop_assumption h s = Returned t tt /\ physical_wf l h t /\
    vector_pop (frame_assumptions (project_frames s)) = Returned (frame_assumptions (project_frames t)) tt /\
    physical_locals t = physical_locals s.
Proof.
  intros l h s [L [H [D [W Match]]]] N. unfold physical_pop_assumption.
  destruct (allocated_pop_total _ _ _ _ H N) as [v P]. rewrite P.
  destruct (allocated_pop_refines _ _ _ _ _ H P) as [V [R [_ Layout]]].
  destruct (payload_pop_assumption_matches _ _ _ W Match N) as [p [Pop [WP MP]]]. rewrite Pop.
  exists (replace_assumptions s v p). split; [reflexivity|]. split.
  - split; [exact L|]. split; [exact V|]. split.
    + unfold physical_disjoint in *. cbn [replace_assumptions physical_locals physical_assumptions].
      intros a b x y A B. rewrite Layout in B. eapply D; eauto.
    + split; [exact WP|]. unfold physical_payload_matches, local_values, assumption_values, project_frames, replace_assumptions. cbn [physical_locals physical_assumptions physical_payloads frame_locals frame_assumptions].
      rewrite (vector_pop_values _ _ _ R). exact MP.
  - split; [exact R|reflexivity].
Qed.

(* The clear at the public source boundary is an actual storage mutation.
   It retains the allocated buffer and its capacity; it does not retire it.
   A successful validator leaves no local values, but may have grown the
   backing vector. Do not equate its allocated heap with the initial heap. *)
Definition physical_clear_locals l s : outcome physical_frames unit :=
  match allocated_clear l 0 (physical_locals s) with
  | Returned v _ => Returned (replace_locals s v (payload_clear_locals (physical_payloads s))) tt
  | Raised _ ex => Raised s ex | Undefined => Undefined | Terminated => Terminated end.
Theorem physical_clear_locals_total : forall l h s,
  physical_wf l h s ->
  exists t, physical_clear_locals l s = Returned t tt /\ physical_wf l h t /\
    vector_clear (frame_locals (project_frames s)) = Returned (frame_locals (project_frames t)) tt /\
    physical_assumptions t = physical_assumptions s /\
    av_owner (physical_locals t) = av_owner (physical_locals s) /\
    laid_layout (av_heap (physical_locals t)) = laid_layout (av_heap (physical_locals s)).
Proof.
  intros l h s [L [H [D [W Match]]]]. unfold physical_clear_locals.
  destruct (allocated_clear_total _ _ _ _ L) as [v Clear]. rewrite Clear.
  destruct (allocated_clear_refines _ _ _ _ _ L Clear) as [V [R [O Layout]]].
  destruct (payload_clear_matches _ _ _ W Match) as [WP MP].
  exists (replace_locals s v (payload_clear_locals (physical_payloads s))). split; [reflexivity|]. split.
  - split; [exact V|]. split; [exact H|]. split.
    + unfold physical_disjoint in *.
      intros p q a b A B. cbn [replace_locals physical_locals physical_assumptions] in A,B.
      rewrite Layout in A. eapply D; eauto.
    + split; [exact WP|]. unfold physical_payload_matches, local_values, assumption_values, project_frames, replace_locals. cbn [physical_locals physical_assumptions physical_payloads frame_locals frame_assumptions].
      rewrite (proj2 (vector_clear_wf _ _ _ R)). exact MP.
  - exact (conj R (conj eq_refl (conj O Layout))).
Qed.
Theorem physical_clear_empty_projection : forall l h s,
  physical_wf l h s -> local_values (project_frames s) = [] ->
  exists t, physical_clear_locals l s = Returned t tt /\ physical_wf l h t /\
    project_frames t = project_frames s.
Proof.
  intros l h s W Empty.
  destruct (physical_clear_locals_total l h s W) as [t [R [Wt [Clear [Other _]]]]].
  rewrite (empty_vector_clear_exact _ _ Empty) in Clear. injection Clear as Local.
  exists t. split; [exact R|]. split; [exact Wt|].
  unfold project_frames in *. cbn [frame_locals] in Local.
  rewrite Other, Local. reflexivity.
Qed.
Definition physical_action := physical_frames -> option (outcome physical_frames bool).
Definition physical_result l h f (g : frame_action) s :=
  match f with
  | Some (Returned t b) => physical_wf l h t /\
      g (project_frames s) = Some (Returned (project_frames t) b) /\ same_frames (project_frames s) (project_frames t)
  | Some (Raised t _) => physical_wf l h t
  | Some Undefined => False | Some Terminated | None => True end.
Definition physical_refines l h (f : physical_action) (g : frame_action) :=
  forall s, physical_wf l h s -> physical_result l h (f s) g s.
Theorem physical_local_payload_live : forall l h s i T,
  physical_wf l h s -> nth_error (rev (local_values (project_frames s))) i = Some T ->
  exists root, nth_error (local_roots (physical_payloads s)) i = Some root /\
    read_live_tree (payload_heap (physical_payloads s)) root = Some (type_layout T).
Proof. intros l h s i T [_ [_ [_ [W Match]]]] N. eapply payload_local_read; eauto. Qed.
Definition physical_const b : physical_action := fun s => Some (Returned s b).
Definition physical_guard (p : frame_predicate) : physical_action := fun s =>
  physical_const (p (local_values (project_frames s)) (assumption_values (project_frames s))) s.
Definition physical_then (f g : physical_action) : physical_action := fun s =>
  match f s with Some (Returned t true) => g t | r => r end.
Definition physical_option {A} (x : option A) f : physical_action :=
  match x with Some a => f a | None => physical_const false end.
Definition physical_substitution {A} (x : option A) f : physical_action :=
  match x with Some a => f a | None => fun s => Some (Raised s SubstitutionFailure) end.
Definition physical_exhausted : physical_action := fun _ => None.
(* Evaluate the proof rule with the payload read from the live allocation.
   The logical vector is used only for the size/depth; the proposition and
   introduction depth are supplied by the actual stored element. *)
Definition physical_hypothesis m i P : physical_action := fun s =>
  let v := physical_assumptions s in
  if i <? vector_size (av_values v) then
    match read_live_element (vector_size (av_values v) - 1 - i) v with
    | Returned _ (A,n) =>
        match nth_error (assumption_roots (physical_payloads s)) i with
        | Some root => if live_matches (payload_heap (physical_payloads s)) root (assumption_layout (A,n)) then
            Some (hypothesis_outcome m (vector_size (av_values (physical_locals s))) n A P s)
          else Some Undefined
        | None => Some Undefined end
    | Raised _ ex => Some (Raised s ex) | Undefined => Some Undefined | Terminated => Some Terminated end
  else Some (Returned s false).
Lemma physical_guard_refines : forall l h p, physical_refines l h (physical_guard p) (frame_guard p).
Proof. intros l h p s W. split; [exact W|split; [reflexivity|split; reflexivity]]. Qed.
Lemma physical_const_refines : forall l h b, physical_refines l h (physical_const b) (frame_const b).
Proof. intros. exact (physical_guard_refines l h (fun _ _ => b)). Qed.
Lemma physical_option_refines : forall l h A (x : option A) f g,
  (forall a, physical_refines l h (f a) (g a)) -> physical_refines l h (physical_option x f) (frame_option x g).
Proof. intros l h A [a|] f g R; [apply R|apply physical_const_refines]. Qed.
Lemma physical_substitution_refines : forall l h A (x : option A) f g,
  (forall a, physical_refines l h (f a) (g a)) ->
  physical_refines l h (physical_substitution x f) (frame_substitution x g).
Proof. intros l h A [a|] f g R; [apply R|]. intros s W. exact W. Qed.
Lemma physical_then_refines : forall l h f g p q,
  physical_refines l h f p -> physical_refines l h g q -> physical_refines l h (physical_then f g) (frame_then p q).
Proof.
  intros l h f g p q F G s W. specialize (F s W). unfold physical_then.
  destruct (f s) as [[t [|]|t ex| |]|] eqn:E; cbn [physical_result] in F |- *; try exact F.
  - destruct F as [Wt [P Same]]. specialize (G t Wt). destruct (g t) as [[u b|u ex| |]|] eqn:R;
      cbn [physical_result] in G |- *; try exact G.
    destruct G as [Wu [Q Same']]. split; [exact Wu|]. split; [unfold frame_then; now rewrite P|eapply same_frames_trans; eauto].
  - destruct F as [Wt [P Same]]. split; [exact Wt|]. split; [unfold frame_then; now rewrite P|exact Same].
Qed.
Theorem physical_hypothesis_backed : forall l h s i,
  physical_wf l h s -> i < vector_size (frame_assumptions (project_frames s)) ->
  exists A n, read_live_element (vector_size (av_values (physical_assumptions s)) - 1 - i)
      (physical_assumptions s) = Returned (physical_assumptions s) (A,n).
Proof.
  intros l h s i [L [H _]] I. cbn [project_frames frame_assumptions] in I.
  destruct (live_element_in_bounds _ _ _ _ (vector_size (av_values (physical_assumptions s)) - 1 - i) H ltac:(lia)) as [[A n] E]. eauto.
Qed.
Lemma physical_hypothesis_refines : forall l h m i P,
  physical_refines l h (physical_hypothesis m i P) (frame_hypothesis m i P).
Proof.
  intros l h m i P s W. unfold physical_hypothesis, frame_hypothesis.
  cbn [project_frames frame_assumptions frame_locals].
  destruct (i <? vector_size (av_values (physical_assumptions s))) eqn:B.
  - apply Nat.ltb_lt in B as Bound. destruct (physical_hypothesis_backed l h s i W Bound) as [A [n E]].
    rewrite E. pose proof W as W0. destruct W as [L [H [D [WP MP]]]].
    pose proof (live_element_stack_lookup _ _ _ _ _ _ H Bound E) as Lookup.
    pose proof Lookup as Indexed. apply stack_lookup_refines in Indexed as [_ Indexed].
    destruct (payload_assumption_read _ _ _ _ _ WP MP Indexed) as [root [Slot Read]].
    rewrite Slot. apply live_matches_exact in Read. rewrite Read. unfold hypothesis_outcome.
    destruct (checked_hypothesis m (vector_size (av_values (physical_locals s))) n A P) eqn:Checked; [|exact W0].
    split; [exact W0|]. split; [|split; reflexivity].
    cbn [project_frames frame_locals frame_assumptions]. now rewrite B, Lookup, Checked.
  - split; [exact W|]. split; [|split; reflexivity].
    cbn [project_frames frame_assumptions]. now rewrite B.
Qed.

(* Manual pop is reached only on normal return, including rejection. An
   exception propagates the actual physical state for later scope cleanup. *)
Definition physical_scoped (enter leave : physical_frames -> outcome physical_frames unit) body : physical_action := fun s =>
  match enter s with
  | Returned next _ => match body next with
      | Some (Returned after b) => match leave after with
          | Returned last _ => Some (Returned last b) | Raised last ex => Some (Raised last ex)
          | Undefined => Some Undefined | Terminated => Some Terminated end
      | r => r end
  | Raised next ex => Some (Raised next ex) | Undefined => Some Undefined | Terminated => Some Terminated end.
Definition physical_local l place T body := physical_scoped (physical_push_local l place T) (physical_pop_local l) body.
Definition physical_assumption h place A body := physical_scoped (physical_push_assumption h place A) (physical_pop_assumption h) body.

Lemma physical_local_refines : forall l h place T body spec,
  physical_refines l h body spec ->
  physical_refines l h (physical_local l place T body) (frame_with_local (abi_frame_policy l h) T spec).
Proof.
  intros l h place T body spec R s W. unfold physical_local, physical_scoped.
  pose proof (physical_push_local_contract l h place T s W) as Push.
  destruct (physical_push_local l place T s) as [next []|next ex| |] eqn:E; cbn [physical_result] in *;
    try contradiction; try exact I; try (subst next; exact W).
  destruct Push as [N [P Other]]. specialize (R next N).
  destruct (body next) as [[after b|after ex| |]|] eqn:B; cbn [physical_result] in R |- *; try exact R.
  destruct R as [A [Spec [LV HV]]].
  pose proof (vector_push_values _ _ _ _ _ _ P) as Values.
  assert (V : local_values (project_frames after) = local_values (project_frames s) ++ [T]) by
    (unfold local_values in *; congruence).
  assert (Nonempty : local_values (project_frames after) <> []) by (rewrite V; intros K; apply app_eq_nil in K as [_ K]; discriminate).
  destruct (physical_pop_local_total l h after A Nonempty) as [last [Pop [Last [PopSpec Keep]]]]. rewrite Pop.
  cbn [physical_result]. split; [exact Last|]. split.
  - unfold frame_with_local. cbn [abi_frame_policy local_capacity local_failure]. rewrite P.
    assert (Next : project_frames next = mkStacks (frame_locals (project_frames next)) (frame_assumptions (project_frames s))).
    { destruct next,s; cbn [physical_assumptions project_frames frame_locals frame_assumptions] in *; subst; reflexivity. }
    rewrite <- Next, Spec, PopSpec.
    assert (LastProjection : project_frames last = mkStacks (frame_locals (project_frames last)) (frame_assumptions (project_frames after))).
    { destruct last,after; cbn [physical_assumptions project_frames frame_locals frame_assumptions] in *; subst; reflexivity. }
    now rewrite <- LastProjection.
  - unfold same_frames. split.
    + unfold local_values in *. rewrite (vector_pop_values _ _ _ PopSpec), V, stack_removelast_snoc. reflexivity.
    + unfold assumption_values in *. cbn [project_frames frame_assumptions] in *. rewrite Keep, <- HV, Other. reflexivity.
Qed.
Lemma physical_assumption_refines : forall l h place A body spec,
  physical_refines l h body spec ->
  physical_refines l h (physical_assumption h place A body) (frame_with_assumption (abi_frame_policy l h) A spec).
Proof.
  intros l h place A body spec R s W. unfold physical_assumption, physical_scoped.
  pose proof (physical_push_assumption_contract l h place A s W) as Push.
  destruct (physical_push_assumption h place A s) as [next []|next ex| |] eqn:E; cbn [physical_result] in *;
    try contradiction; try exact I; try (subst next; exact W).
  destruct Push as [N [P Other]]. specialize (R next N).
  destruct (body next) as [[after b|after ex| |]|] eqn:B; cbn [physical_result] in R |- *; try exact R.
  destruct R as [Wafter [Spec [LV HV]]].
  pose proof (vector_push_values _ _ _ _ _ _ P) as Values.
  assert (V : assumption_values (project_frames after) = assumption_values (project_frames s) ++ [(A,vector_size (frame_locals (project_frames s)))]) by
    (unfold assumption_values in *; congruence).
  assert (Nonempty : assumption_values (project_frames after) <> []) by (rewrite V; intros K; apply app_eq_nil in K as [_ K]; discriminate).
  destruct (physical_pop_assumption_total l h after Wafter Nonempty) as [last [Pop [Last [PopSpec Keep]]]]. rewrite Pop.
  cbn [physical_result]. split; [exact Last|]. split.
  - unfold frame_with_assumption. cbn [abi_frame_policy assumption_capacity assumption_failure]. rewrite P.
    assert (Next : project_frames next = mkStacks (frame_locals (project_frames s)) (frame_assumptions (project_frames next))).
    { destruct next,s; cbn [physical_locals project_frames frame_locals frame_assumptions] in *; subst; reflexivity. }
    rewrite <- Next, Spec, PopSpec.
    assert (LastProjection : project_frames last = mkStacks (frame_locals (project_frames after)) (frame_assumptions (project_frames last))).
    { destruct last,after; cbn [physical_locals project_frames frame_locals frame_assumptions] in *; subst; reflexivity. }
    now rewrite <- LastProjection.
  - unfold same_frames. split.
    + unfold local_values in *. cbn [project_frames frame_locals] in *. rewrite Keep, <- LV, Other. reflexivity.
    + unfold assumption_values in *. rewrite (vector_pop_values _ _ _ PopSpec), V, stack_removelast_snoc. reflexivity.
Qed.

Section PhysicalDispatch.
Variables l h : allocation_abi.
Variable place : placement_policy.
Variable sig : nat -> option (list ty * ty).
Variable limit : nat.
Variable normal : term -> option term.
Variable arith_accept : list ty -> list prop -> prop -> certificate -> bool.
Variables m facts : nat.
Local Abbreviation policy := (abi_frame_policy l h).
Definition physical_type t T : physical_action := fun s =>
  match read_frame_span (physical_locals s) with
  | Some L => if payload_locals_readable (physical_payloads s) L then
      physical_const (teq (infer_native_public sig L limit t) T) s
    else Some Undefined
  | None => Some Undefined end.
Definition physical_motive (validate : prop -> physical_action) T P := physical_local l place T (validate P).
Local Infix ";;" := physical_then (at level 50, left associativity).
(* A single ELin scope owns the reserved buffer and the copied facts until
   its consumer has returned or thrown. Nested rule checks have distinct
   local arenas. A failed reserve or copy never invokes the next operation. *)
Definition physical_fact_head (validate : prop -> physical_action) (rec : prop -> evid certificate -> physical_action) P e :=
  validate P ;; physical_const (is_eq P) ;; rec P e.
Fixpoint physical_facts_loop validate rec (fs : list (prop * evid certificate))
    (after : list prop -> physical_action) b s {struct fs}
    : option (outcome physical_frames bool) * option recursive_heap :=
  match fs with
  | [] => match fact_read_values b with
      | Some values => fact_finish (after values s) b
      | None => (Some Undefined,None) end
  | (P,e)::rest =>
      match physical_fact_head validate rec P e s with
      | Some (Returned t true) =>
          match fact_push P (fact_copy_budget place P) b with
          | Returned next _ => physical_facts_loop validate rec rest after next t
          | Raised next ex => fact_finish (Some (Raised t ex)) next
          | Undefined => fact_finish (Some Undefined) b
          | Terminated => fact_finish (Some Terminated) b end
      | r => fact_finish r b end
  end.
Definition physical_facts_run validate rec fs after s :=
  match fact_reserve_source (length fs) (fact_reserve_failure place (length fs)) with
  | Returned b _ => physical_facts_loop validate rec fs after b s
  | Raised b ex => fact_finish (Some (Raised s ex)) b
  | Undefined => (Some Undefined,None) | Terminated => (Some Terminated,None) end.
Definition physical_facts validate rec fs after : physical_action :=
  fun s => fst (physical_facts_run validate rec fs after s).
Theorem physical_facts_loop_cleanup : forall v r fs after b s heap,
  fact_store_wf b -> snd (physical_facts_loop v r fs after b s) = Some heap ->
  recursive_heap_wf heap /\ recursive_live heap = [].
Proof.
  intros v r fs; induction fs as [|[P e] fs IH]; intros after b s heap W E;
    cbn [physical_facts_loop] in E.
  - rewrite (fact_read_values_complete b W) in E. eapply fact_finish_cleanup; eauto.
  - destruct (physical_fact_head v r P e s) as [[t [|]|t ex| |]|];
      try (solve [eapply fact_finish_cleanup; eauto]).
    destruct (fact_push P (fact_copy_budget place P) b) as [next []|next ex| |] eqn:Push;
      try (solve [eapply fact_finish_cleanup; eauto]).
    + eapply IH; [exact (proj1 (fact_push_success _ _ _ _ W Push))|exact E].
    + eapply fact_finish_cleanup; [exact (proj1 (fact_push_failure _ _ _ _ _ W Push))|exact E].
Qed.
Theorem physical_facts_run_cleanup : forall v r fs after s heap,
  snd (physical_facts_run v r fs after s) = Some heap ->
  recursive_heap_wf heap /\ recursive_live heap = [].
Proof.
  intros v r fs after s heap E. unfold physical_facts_run in E. rewrite fact_reserve_source_exact in E.
  destruct (fact_reserve (length fs) (fact_reserve_failure place (length fs))) as [b u|b ex| |] eqn:Reserve; try discriminate.
  - eapply physical_facts_loop_cleanup; [|exact E].
    unfold fact_reserve in Reserve. destruct (fact_reserve_failure place (length fs)), (length fs); inversion Reserve; apply fact_reserved_wf.
  - eapply fact_finish_cleanup; [|exact E].
    unfold fact_reserve in Reserve. destruct (fact_reserve_failure place (length fs)), (length fs); inversion Reserve; apply fact_reserved_wf.
Qed.
Definition physical_ops : frame_operations physical_action :=
  @mkFrameOperations physical_action physical_const physical_guard physical_type
    (@physical_option) (@physical_substitution) (physical_hypothesis m) (physical_local l place) (physical_assumption h place)
    physical_motive physical_facts physical_then.
Lemma physical_type_refines : forall t T, physical_refines l h (physical_type t T) (frame_type sig limit t T).
Proof.
  intros t T s W. unfold physical_type, frame_type.
  destruct W as [L [H [D [P M]]]].
  assert (Span : read_frame_span (physical_locals s) = Some (local_values (project_frames s))).
  { eapply frame_span_exact; exact L. }
  pose proof (payload_locals_readable_complete _ _ _ P M) as Read.
  rewrite Span, Read.
  apply physical_guard_refines. exact (conj L (conj H (conj D (conj P M)))).
Qed.
Lemma physical_motive_refines : forall v w T P,
  (forall Q, physical_refines l h (v Q) (w Q)) ->
  physical_refines l h (physical_motive v T P) (frame_motive_with policy w T P).
Proof. intros; apply physical_local_refines, H. Qed.
Lemma frame_then_reassociate_pointwise : forall f g k s,
  frame_then (frame_then f g) k s = frame_then f (frame_then g k) s.
Proof. intros. unfold frame_then. destruct (f s) as [[t [|]|t ex| |]|]; reflexivity. Qed.
Lemma physical_facts_loop_refines : forall v w rec spec after after_spec,
  (forall P, physical_refines l h (v P) (w P)) ->
  (forall P e, physical_refines l h (rec P e) (spec P e)) ->
  (forall ps, physical_refines l h (after ps) (after_spec ps)) ->
  forall fs b, fact_store_wf b -> length fs + length (fact_entries b) <= fact_capacity b ->
  physical_refines l h (fun s => fst (physical_facts_loop v rec fs after b s))
    (frame_then (frame_facts_with w spec fs) (after_spec (fact_values b ++ map fst fs))).
Proof.
  intros v w rec spec after after_spec V R A fs.
  induction fs as [|[P e] fs IH]; intros b B Cap s W.
  - cbn [physical_facts_loop]. rewrite (fact_read_values_complete b B).
    cbn [fact_finish fst map frame_facts_with]. rewrite app_nil_r.
    change (physical_result l h (after (fact_values b) s) (after_spec (fact_values b)) s).
    apply A; exact W.
  - assert (Head : physical_refines l h (physical_fact_head v rec P e)
        (frame_then (frame_then (w P) (frame_const (is_eq P))) (spec P e))).
    { unfold physical_fact_head. repeat first [apply physical_then_refines|apply V|apply R|apply physical_const_refines]. }
    specialize (Head s W). cbn [physical_facts_loop frame_facts_with map fst].
    destruct (physical_fact_head v rec P e s) as [[t [|]|t ex| |]|] eqn:E;
      cbn [physical_result fact_finish fst] in Head |- *; try exact Head.
    + destruct Head as [Wt [Q Same]].
      assert (Room : length (fact_entries b) < fact_capacity b) by (simpl in Cap; lia).
      pose proof (fact_push_defined P (fact_copy_budget place P) b Room) as Defined.
      destruct (fact_push P (fact_copy_budget place P) b) as [next []|next ex| |] eqn:Push;
        cbn [physical_result fact_finish fst] in Defined |- *; try contradiction; try exact Wt; try exact I.
      destruct (fact_push_success P (fact_copy_budget place P) b next B Push) as [Next [Capacity Values]].
      assert (Size : length (fact_entries next) = S (length (fact_entries b))).
      { unfold fact_values in Values. apply (f_equal (@length prop)) in Values.
        rewrite length_app, !length_map in Values. simpl in Values. lia. }
      assert (Cap' : length fs + length (fact_entries next) <= fact_capacity next) by
        (rewrite Size, Capacity; simpl in Cap; lia).
      specialize (IH next Next Cap' t Wt). rewrite Values, <- app_assoc in IH. simpl in IH.
      destruct (physical_facts_loop v rec fs after next t) as [res released] eqn:Loop.
      cbn [fst physical_result] in IH |- *.
      destruct res as [[u answer|u ex| |]|]; cbn [physical_result] in IH |- *; try exact IH.
      destruct IH as [Wu [S' Same']]. split; [exact Wu|]. split.
      * rewrite frame_then_reassociate_pointwise. unfold frame_then at 1. rewrite Q. exact S'.
      * eapply same_frames_trans; eauto.
    + destruct Head as [Wt [Q Same]]. split; [exact Wt|]. split; [|exact Same].
      rewrite frame_then_reassociate_pointwise. unfold frame_then at 1. now rewrite Q.
Qed.
Lemma physical_facts_refines : forall v w rec spec fs after after_spec,
  (forall P, physical_refines l h (v P) (w P)) ->
  (forall P e, physical_refines l h (rec P e) (spec P e)) ->
  (forall ps, physical_refines l h (after ps) (after_spec ps)) ->
  physical_refines l h (physical_facts v rec fs after)
    (frame_then (frame_facts_with w spec fs) (after_spec (map fst fs))).
Proof.
  intros v w rec spec fs after after_spec V R A s W.
  unfold physical_facts, physical_facts_run. rewrite fact_reserve_source_exact.
  destruct (fact_reserve (length fs) (fact_reserve_failure place (length fs))) as [b []|b ex| |] eqn:Reserve;
    cbn [physical_result fact_finish fst]; try exact W.
  - assert (B : b = fact_reserved (length fs)).
    { unfold fact_reserve in Reserve. destruct (fact_reserve_failure place (length fs)), (length fs); inversion Reserve; reflexivity. }
    subst b. pose proof (physical_facts_loop_refines v w rec spec after after_spec V R A fs
      (fact_reserved (length fs)) (fact_reserved_wf (length fs))) as Loop.
    assert (Cap : length fs + length (fact_entries (fact_reserved (length fs))) <= fact_capacity (fact_reserved (length fs)))
      by (change (length fs + 0 <= length fs); lia).
    specialize (Loop Cap s W). exact Loop.
  - unfold fact_reserve in Reserve. destruct (fact_reserve_failure place (length fs)), (length fs); discriminate.
  - unfold fact_reserve in Reserve. destruct (fact_reserve_failure place (length fs)), (length fs); discriminate.
Qed.
Definition physical_dispatch_program code validate rec P e :=
  @dispatch_from_code physical_action physical_ops normal arith_accept m facts code validate rec P e.
Definition physical_dispatch := physical_dispatch_program canonical_code.
Local Ltac solve_physical R V := repeat first
  [apply physical_then_refines | apply physical_option_refines; intro | apply physical_substitution_refines; intro
  | apply physical_motive_refines; [exact V] | apply physical_local_refines | apply physical_assumption_refines
  | apply physical_hypothesis_refines
  | apply physical_const_refines | apply physical_type_refines | apply physical_guard_refines | apply V | apply R].
Theorem physical_dispatch_refines : forall v w rec spec,
  (forall P, physical_refines l h (v P) (w P)) ->
  (forall P e, physical_refines l h (rec P e) (spec P e)) ->
  forall P e, physical_refines l h (physical_dispatch v rec P e)
    (frame_dispatch sig limit normal arith_accept m facts policy w spec P e).
Proof.
  intros v w rec spec V R P e.
  unfold physical_dispatch, physical_dispatch_program. rewrite canonical_dispatch_refines.
  destruct e as [|T e1|Q e1 t|i|A e1|Q e1 e2|T a b M e1 e2|T c t f M e1 e2|fs cert|
                 e1 e2|Q e1 side|e1 side|Q e0 e1 e2|e1|T e1 e2|T t B e1|Q e1 e2|row ts|row ts];
    cbn [frame_dispatch dispatch_rules physical_ops logical_frame_ops guard_constant guard_predicate
      guard_type guard_option guard_substitution guard_hypothesis scope_local scope_assumption scope_motive scope_facts sequence_action].
  - destruct P; solve_physical R V.
  - destruct P; solve_physical R V.
  - destruct Q; solve_physical R V.
  - solve_physical R V.
  - destruct P; solve_physical R V.
  - destruct Q; solve_physical R V.
  - solve_physical R V.
  - destruct T; solve_physical R V.
  - solve_physical R V.
    apply physical_facts_refines with
      (after_spec := fun stored => frame_guard (fun L _ => arith_accept (rev L) stored P cert)).
    + exact V.
    + exact R.
    + intro. apply physical_guard_refines.
  - destruct P; solve_physical R V.
  - destruct Q; solve_physical R V.
  - destruct P; solve_physical R V.
  - destruct Q; solve_physical R V.
  - solve_physical R V.
  - destruct P as [U a b|U Q|U Q|A B|A B|A B|]; try (solve [solve_physical R V]).
    destruct (checked_motive m U Q); solve_physical R V.
  - solve_physical R V.
  - destruct Q; solve_physical R V.
  - solve_physical R V.
  - solve_physical R V.
Qed.
(* The independent PC trace executes precisely the decoded action prefix.
   Equality is for every represented physical frame state and every outcome;
   there is no success-only filter in the trace relation. *)
Theorem physical_compiled_instruction_trace : forall src code validate rec P e s,
  compile_checker_program src = Some code ->
  let plan := @source_rule_plan physical_action physical_ops normal arith_accept m facts validate rec P e in
  snd (trace_instructions physical_frames 0 plan s) = physical_dispatch_program code validate rec P e s /\
  exists n suffix, n <= List.length plan /\
    map fst (fst (trace_instructions physical_frames 0 plan s)) = seq 0 n /\
    find_region (rule_region P e) code = Some (seq 0 (List.length plan) ++ suffix).
Proof.
  intros src code validate rec P e s E. apply compiled_checker_exact in E as [-> _]. cbv zeta.
  destruct (@canonical_rule_plan_prefix physical_action physical_ops normal arith_accept m facts validate rec P e)
    as [a [xs [suffix [Plan Code]]]].
  rewrite Plan. split.
  - unfold physical_dispatch_program, dispatch_from_code. rewrite Code, Plan, run_instructions_prefix.
    apply instruction_trace_refines_fold.
  - destruct (instruction_trace_prefix physical_frames (a::xs) 0 s) as [n [Bound Prefix]].
    exists n,suffix. split; [exact Bound|]. split; [exact Prefix|exact Code].
Qed.
Definition physical_validator fuel P := @validate_rules physical_action physical_ops fuel P.
Lemma physical_validator_refines : forall fuel P,
  physical_refines l h (physical_validator fuel P) (validator_run sig limit policy fuel P).
Proof.
  unfold physical_validator, validator_run. induction fuel as [|k IH]; intros P; [apply physical_const_refines|].
  destruct P; cbn [validate_rules physical_ops logical_frame_ops guard_constant guard_type scope_local sequence_action];
    repeat first [apply physical_then_refines | apply physical_local_refines | apply physical_type_refines | apply physical_const_refines | apply IH].
Qed.
Definition physical_validator_at depth P := physical_validator (validator_remaining limit depth) P.
Definition program_depth_guard code depth :=
  match find_region RDepth code with Some [0] => depth <=? limit | _ => false end.
Lemma canonical_depth_guard : forall depth, program_depth_guard canonical_code depth = (depth <=? limit).
Proof. reflexivity. Qed.
Fixpoint physical_under_program code fuel depth P (e : evid certificate) {struct fuel} : physical_action :=
  if program_depth_guard code depth then match fuel with
    | O => physical_exhausted
    | S k => physical_dispatch_program code (physical_validator_at (S depth))
        (physical_under_program code k (S depth)) P e end
  else physical_const false.
Definition physical_under := physical_under_program canonical_code.
Theorem physical_under_refines : forall fuel depth P e,
  physical_refines l h (physical_under fuel depth P e)
    (depth_under sig limit normal arith_accept m facts policy fuel depth P e).
Proof.
  induction fuel as [|k IH]; intros depth P e; cbn [physical_under physical_under_program depth_under]; rewrite canonical_depth_guard; destruct (depth <=? limit); try apply physical_const_refines.
  - intros s W; exact I.
  - apply physical_dispatch_refines; [intros; apply physical_validator_refines|intros; apply IH].
Qed.
(* Interpret the parsed public statements, including the otherwise easily
   missed clear and declaration boundaries. The depth guard is evaluated by
   the enclosing public entry before any local vector is constructed. *)
Definition physical_clear_action : physical_action := fun s =>
  match physical_clear_locals l s with
  | Returned t _ => Some (Returned t true)
  | Raised t ex => Some (Raised t ex)
  | Undefined => Some Undefined | Terminated => Some Terminated end.
Definition physical_declare_local : physical_action := fun s =>
  match local_values (project_frames s) with [] => Some (Returned s true) | _ => Some Undefined end.
Definition physical_declare_assumption : physical_action := fun s =>
  match assumption_values (project_frames s) with [] => Some (Returned s true) | _ => Some Undefined end.
Definition physical_entry_instruction_code code fuel P e (stmt : public_stmt) : physical_action :=
  match stmt with
  | PublicDepthGuard => physical_const false (* evaluated at the outer entry *)
  | PublicLocals => physical_declare_local
  | PublicValidate => physical_validator_at 0 P
  | PublicClear => physical_clear_action
  | PublicAssumptions => physical_declare_assumption
  | PublicCheck => physical_under_program code fuel 0 P e
  | PublicReturn => physical_const true
  end.
Fixpoint physical_entry_program_code code fuel P e (ss : list public_stmt) : physical_action :=
  match ss with
  | [] => physical_const true
  | stmt::rest => physical_then (physical_entry_instruction_code code fuel P e stmt)
      (physical_entry_program_code code fuel P e rest)
  end.
Definition physical_entry_program := physical_entry_program_code canonical_code.
Definition physical_public fuel P e :=
  physical_entry_program fuel P e (tl public_statements) (physical_empty l h).
Lemma physical_then_success : forall (f g : physical_action) s t,
  f s = Some (Returned t true) -> physical_then f g s = g t.
Proof. intros. unfold physical_then. now rewrite H. Qed.
Lemma physical_entry_then_true : forall (f : physical_action) s,
  physical_then f (physical_const true) s = f s.
Proof. intros f s. unfold physical_then. destruct (f s) as [[t [|]|t ex| |]|]; reflexivity. Qed.
Theorem physical_public_contract : forall fuel P e,
  physical_result l h (physical_public fuel P e)
    (frame_then (validator_at sig limit policy 0 P) (depth_under sig limit normal arith_accept m facts policy fuel 0 P e))
    (physical_empty l h).
Proof.
  intros fuel P e.
  pose proof (physical_validator_refines (validator_remaining limit 0) P
    (physical_empty l h) (physical_empty_wf l h)) as V.
  change (physical_result l h (physical_validator_at 0 P (physical_empty l h))
    (validator_at sig limit policy 0 P) (physical_empty l h)) in V.
  assert (Program : physical_public fuel P e =
    physical_then (physical_validator_at 0 P)
      (physical_then physical_clear_action
        (physical_then physical_declare_assumption
          (physical_then (physical_under fuel 0 P e) (physical_const true)))) (physical_empty l h)).
  { unfold physical_public. reflexivity. }
  rewrite Program. unfold physical_then at 1.
  destruct (physical_validator_at 0 P (physical_empty l h)) as [[t [|]|t ex| |]|] eqn:Run;
    cbn [physical_result] in V |- *; try exact V.
  - destruct V as [W [Logic Same]].
    assert (Empty : local_values (project_frames t) = []) by (destruct Same as [A B]; symmetry; exact A).
    assert (Assumptions : assumption_values (project_frames t) = []) by (destruct Same as [A B]; symmetry; exact B).
    destruct (physical_clear_empty_projection l h t W Empty) as [u [Clear [Wu Project]]].
    assert (Cleared : physical_clear_action t = Some (Returned u true))
      by (unfold physical_clear_action; now rewrite Clear).
    rewrite (physical_then_success _ _ _ _ Cleared).
    assert (Declared : physical_declare_assumption u = Some (Returned u true))
      by (unfold physical_declare_assumption; now rewrite Project, Assumptions).
    rewrite (physical_then_success _ _ _ _ Declared), physical_entry_then_true.
    pose proof (physical_under_refines fuel 0 P e u Wu) as U.
    destruct (physical_under fuel 0 P e u) as [[v b|v ex| |]|] eqn:Check;
      cbn [physical_result] in U |- *; try exact U.
    destruct U as [Wv [ProofRun Restored]]. split; [exact Wv|]. split.
    + unfold frame_then. rewrite Logic. now rewrite Project in ProofRun.
    + rewrite Project in Restored. eapply same_frames_trans; eauto.
  - destruct V as [W [Logic Same]]. split; [exact W|]. split; [unfold frame_then; now rewrite Logic|exact Same].
Qed.
Theorem physical_public_refines : forall fuel P e t b,
  physical_public fuel P e = Some (Returned t b) ->
  physical_wf l h t /\ depth_public sig limit normal arith_accept m facts policy fuel P e = Some (Returned (project_frames t) b).
Proof.
  intros. pose proof (physical_public_contract fuel P e) as R. rewrite H in R.
  cbn [physical_result] in R. destruct R as [W [P0 _]]. split; [exact W|exact P0].
Qed.
Theorem physical_public_no_undefined : forall fuel P e, physical_public fuel P e <> Some Undefined.
Proof. intros fuel P e Bad. pose proof (physical_public_contract fuel P e) as R. now rewrite Bad in R. Qed.

(* The outer public entry has its own PC trace, in addition to the per-rule
   traces above. Every executed statement appears, including the two
   declarations and the clear between validation and proof checking. No
   abstract checker result is used to manufacture the instruction events. *)
Definition physical_entry_trace code fuel P e ss s :=
  trace_instructions physical_frames 0
    (map (physical_entry_instruction_code code fuel P e) ss) s.

Lemma physical_entry_trace_at_exact : forall code fuel P e ss pc s,
  snd (trace_instructions physical_frames pc
    (map (physical_entry_instruction_code code fuel P e) ss) s) =
  physical_entry_program_code code fuel P e ss s.
Proof.
  intros code fuel P e ss. induction ss as [|stmt rest IH]; intros pc s.
  - reflexivity.
  - cbn [map trace_instructions physical_entry_program_code]. unfold physical_then.
    destruct (physical_entry_instruction_code code fuel P e stmt s) as [[t [|]|t ex| |]|]; try reflexivity.
    specialize (IH (S pc) t).
    destruct (trace_instructions physical_frames (S pc)
      (map (physical_entry_instruction_code code fuel P e) rest) t);
      cbn [snd] in IH |- *; exact IH.
Qed.
Theorem physical_entry_trace_exact : forall code fuel P e ss s,
  snd (physical_entry_trace code fuel P e ss s) =
  physical_entry_program_code code fuel P e ss s.
Proof. intros; apply physical_entry_trace_at_exact. Qed.
Theorem physical_entry_trace_prefix : forall code fuel P e ss s,
  exists n, n <= List.length ss /\
    map fst (fst (physical_entry_trace code fuel P e ss s)) = seq 0 n.
Proof.
  intros. unfold physical_entry_trace.
  destruct (instruction_trace_prefix physical_frames
    (map (physical_entry_instruction_code code fuel P e) ss) 0 s) as [n [N E]].
  exists n. rewrite length_map in N. auto.
Qed.
Theorem physical_entry_trace_complete : forall code fuel P e ss s t,
  snd (physical_entry_trace code fuel P e ss s) = Some (Returned t true) ->
  map fst (fst (physical_entry_trace code fuel P e ss s)) = seq 0 (List.length ss).
Proof.
  intros. unfold physical_entry_trace in *.
  replace (List.length ss) with (List.length (map (physical_entry_instruction_code code fuel P e) ss)) by now rewrite length_map.
  eapply instruction_trace_success_complete; exact H.
Qed.

(* Invariants of all completed instruction states, not just of the final
   successful result. Termination and fuel exhaustion are not normal states;
   UB is explicitly disallowed. *)
Definition physical_event_ok (r : option (outcome physical_frames bool)) : Prop :=
  match r with
  | Some (Returned t _) | Some (Raised t _) => physical_wf l h t
  | Some Undefined => False | Some Terminated | None => True end.
Lemma physical_result_event_ok : forall r g s,
  physical_result l h r g s -> physical_event_ok r.
Proof. intros [[t b|t ex| |]|] g s R; cbn [physical_result physical_event_ok] in *; tauto. Qed.
Lemma entry_trace_continue : forall pc (a : physical_action) rest s t,
  a s = Some (Returned t true) ->
  fst (trace_instructions physical_frames pc (a::rest) s) =
  (pc,Some (Returned t true)) :: fst (trace_instructions physical_frames (S pc) rest t).
Proof.
  intros pc a rest s t E. cbn [trace_instructions]. rewrite E.
  destruct (trace_instructions physical_frames (S pc) rest t); reflexivity.
Qed.
Lemma entry_trace_stopped_safe : forall pc (a : physical_action) rest s r,
  a s = r -> physical_event_ok r -> (forall t, r <> Some (Returned t true)) ->
  Forall (fun ev => physical_event_ok (snd ev))
    (fst (trace_instructions physical_frames pc (a::rest) s)).
Proof.
  intros pc a rest s r E W N. cbn [trace_instructions]. rewrite E.
  destruct r as [[t [|]|t ex| |]|]; try (exfalso; now apply (N t));
    constructor; [exact W|constructor|exact W|constructor|exact W|constructor|exact W|constructor|exact W|constructor].
Qed.

Theorem physical_public_trace_exact : forall fuel P e,
  snd (physical_entry_trace canonical_code fuel P e (tl public_statements) (physical_empty l h)) =
  physical_public fuel P e.
Proof. intros; apply physical_entry_trace_exact. Qed.

Theorem physical_public_trace_all_states : forall fuel P e,
  Forall (fun ev => physical_event_ok (snd ev))
    (fst (physical_entry_trace canonical_code fuel P e (tl public_statements) (physical_empty l h))).
Proof.
  intros fuel P e.
  change (Forall (fun ev => physical_event_ok (snd ev))
    (fst (trace_instructions physical_frames 0
      [physical_declare_local; physical_validator_at 0 P; physical_clear_action;
       physical_declare_assumption; physical_under fuel 0 P e; physical_const true]
      (physical_empty l h)))).
  assert (D : physical_declare_local (physical_empty l h) = Some (Returned (physical_empty l h) true)) by reflexivity.
  rewrite (entry_trace_continue _ _ _ _ _ D). constructor; [apply physical_empty_wf|].
  pose proof (physical_validator_refines (validator_remaining limit 0) P
    (physical_empty l h) (physical_empty_wf l h)) as V.
  change (physical_result l h (physical_validator_at 0 P (physical_empty l h))
    (validator_at sig limit policy 0 P) (physical_empty l h)) in V.
  destruct (physical_validator_at 0 P (physical_empty l h)) as [[t [|]|t ex| |]|] eqn:Run.
  - cbn [physical_result] in V. destruct V as [W [_ Same]].
    rewrite (entry_trace_continue _ _ _ _ _ Run). constructor; [exact W|].
    assert (Empty : local_values (project_frames t) = []) by (destruct Same as [A B]; symmetry; exact A).
    assert (Assumptions : assumption_values (project_frames t) = []) by (destruct Same as [A B]; symmetry; exact B).
    destruct (physical_clear_empty_projection l h t W Empty) as [u [Clear [Wu Project]]].
    assert (Cleared : physical_clear_action t = Some (Returned u true))
      by (unfold physical_clear_action; now rewrite Clear).
    rewrite (entry_trace_continue _ _ _ _ _ Cleared). constructor; [exact Wu|].
    assert (Declared : physical_declare_assumption u = Some (Returned u true))
      by (unfold physical_declare_assumption; now rewrite Project, Assumptions).
    rewrite (entry_trace_continue _ _ _ _ _ Declared). constructor; [exact Wu|].
    pose proof (physical_under_refines fuel 0 P e u Wu) as U.
    destruct (physical_under fuel 0 P e u) as [[v [|]|v ex| |]|] eqn:Checked.
    + cbn [physical_result] in U. destruct U as [Wv _].
      rewrite (entry_trace_continue _ _ _ _ _ Checked). constructor; [exact Wv|].
      cbn [trace_instructions physical_const]. constructor; [exact Wv|constructor].
    + eapply entry_trace_stopped_safe; [exact Checked|eapply physical_result_event_ok; exact U|discriminate].
    + eapply entry_trace_stopped_safe; [exact Checked|eapply physical_result_event_ok; exact U|discriminate].
    + cbn [physical_result] in U. contradiction.
    + eapply entry_trace_stopped_safe; [exact Checked|exact I|discriminate].
    + eapply entry_trace_stopped_safe; [exact Checked|exact I|discriminate].
  - eapply entry_trace_stopped_safe; [exact Run|eapply physical_result_event_ok; exact V|discriminate].
  - eapply entry_trace_stopped_safe; [exact Run|eapply physical_result_event_ok; exact V|discriminate].
  - cbn [physical_result] in V. contradiction.
  - eapply entry_trace_stopped_safe; [exact Run|exact I|discriminate].
  - eapply entry_trace_stopped_safe; [exact Run|exact I|discriminate].
Qed.

Theorem physical_public_trace_complete : forall fuel P e t,
  physical_public fuel P e = Some (Returned t true) ->
  map fst (fst (physical_entry_trace canonical_code fuel P e (tl public_statements) (physical_empty l h))) = seq 0 6.
Proof.
  intros. change 6 with (List.length (tl public_statements)).
  apply physical_entry_trace_complete with (t := t). now rewrite physical_public_trace_exact.
Qed.

Theorem physical_public_trace_no_undefined : forall fuel P e pc r,
  In (pc,r) (fst (physical_entry_trace canonical_code fuel P e (tl public_statements) (physical_empty l h))) ->
  r <> Some Undefined.
Proof.
  intros fuel P e pc r E Bad. pose proof (physical_public_trace_all_states fuel P e) as W.
  rewrite Forall_forall in W. specialize (W (pc,r) E). subst r. exact W.
Qed.
End PhysicalDispatch.

(* The public operation retires both local containers on ordinary return or
   unwinding. The state returned by the checker is not a live C++ frame
   after this point. In particular every reference to either buffer dies. *)
Definition physical_retire s := {| physical_locals := allocated_retire (physical_locals s);
    physical_assumptions := allocated_retire (physical_assumptions s);
    physical_payloads := payload_retire (physical_payloads s) |}.
Theorem physical_retire_wf : forall l h s, physical_wf l h s -> physical_wf l h (physical_retire s).
Proof.
  intros l h s [L [H [D [W Match]]]]. split; [now apply allocated_retire_wf|]. split; [now apply allocated_retire_wf|]. split.
  - unfold physical_disjoint in *. intros p q a b P Q. cbn [physical_retire physical_locals physical_assumptions allocated_retire av_heap] in P,Q.
    destruct (av_owner (physical_locals s)); try apply laid_drop_layout_old in P;
    destruct (av_owner (physical_assumptions s)); try apply laid_drop_layout_old in Q;
      eapply D; eauto.
  - split; [exact (proj1 (payload_retire_clean _ W))|split; reflexivity].
Qed.
Theorem physical_retire_projection : forall s, project_frames (physical_retire s) = release_public_frames (project_frames s).
Proof. reflexivity. Qed.
Theorem physical_retire_no_live_buffer : forall s,
  current_allocation (physical_locals (physical_retire s)) = None /\
  current_allocation (physical_assumptions (physical_retire s)) = None.
Proof. intros; split; reflexivity. Qed.
Theorem physical_retire_invalidates : forall s r,
  read_allocated r (physical_locals (physical_retire s)) = Undefined /\
  read_allocated r (physical_assumptions (physical_retire s)) = Undefined.
Proof. intros; split; apply read_retired_undefined. Qed.
Definition configured_physical_check C L allowed l h place P e : option (outcome physical_frames bool) :=
  if configured_depth_admitted L then
    physical_public l h place (c_sig C) (configured_depth L) (configured_normal C L)
      (configured_arithmetic C L allowed) (configured_index L) (configured_facts L) (configured_proof_fuel L) P e
  else Some (Returned (physical_empty l h) false).
Theorem configured_physical_check_refines : forall C L allowed l h place P e t b,
  configured_physical_check C L allowed l h place P e = Some (Returned t b) ->
  physical_wf l h t /\ configured_depth_check C L allowed (abi_frame_policy l h) P e = Some (Returned (project_frames t) b).
Proof.
  intros C L allowed l h place P e t b E. unfold configured_physical_check in E. unfold configured_depth_check.
  destruct (configured_depth_admitted L); [eapply physical_public_refines; exact E|].
  inversion E; subst. split; [apply physical_empty_wf|reflexivity].
Qed.
Theorem configured_physical_no_undefined : forall C L allowed l h place P e,
  configured_physical_check C L allowed l h place P e <> Some Undefined.
Proof.
  intros C L allowed l h place P e. unfold configured_physical_check.
  destruct (configured_depth_admitted L); [apply physical_public_no_undefined|discriminate].
Qed.
Theorem configured_physical_sound : forall (C : context) (M : model C) L allowed l h place P e t,
  (0 <= configured_steps L <= uint64_max)%Z ->
  configured_physical_check C L allowed l h place P e = Some (Returned t true) ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof. intros. apply configured_physical_check_refines in H0 as [_ E]. eapply configured_depth_check_sound; eauto. Qed.

(* Bridge the allocated local-frame execution to the existing public
   acceptance copy, with scope cleanup on both success and failure. *)
From CppL Require Import NativeAcceptance NativeRecursiveLifetime NativeRecursiveValue
  NativeLayoutInjectivity NativePublicSource NativePublicLifecycle NativeDepthPublication.
Definition project_physical_outcome (r : option (outcome physical_frames bool)) : option (outcome checker_stacks bool) :=
  match r with
  | Some (Returned t b) => Some (Returned (project_frames t) b)
  | Some (Raised t ex) => Some (Raised (project_frames t) ex)
  | Some Undefined => Some Undefined | Some Terminated => Some Terminated | None => None end.
Definition physical_scope_finish budget goal heap raw : acceptance_result * option physical_frames :=
  let result := publish_acceptance budget goal heap (project_physical_outcome raw) in
  (result,match raw,result with
    | Some (Returned t _), Some (Returned _ _) | Some (Returned t _), Some (Raised _ _)
    | Some (Raised t _), Some (Returned _ _) | Some (Raised t _), Some (Raised _ _) => Some (physical_retire t)
    | _,_ => None end).
Definition physical_owned_scope C L allowed l h place budget heap goal evidence P e : acceptance_result * option physical_frames :=
  if configured_depth_admitted L then
    if live_matches heap goal (prop_layout P) && live_matches heap evidence (evid_layout e) then
      physical_scope_finish budget goal heap (configured_physical_check C L allowed l h place P e)
    else (Some Undefined,None)
  else (Some (Returned heap None),None).
Theorem physical_owned_scope_refines : forall C L allowed l h place budget heap goal evidence P e after copy retired,
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf heap ->
  physical_owned_scope C L allowed l h place budget heap goal evidence P e = (Some (Returned after (Some copy)),Some retired) ->
  depth_owned_scope C L allowed (abi_frame_policy l h) budget heap goal evidence P e =
    (Some (Returned after (Some copy)),Some (project_frames retired)) /\ physical_wf l h retired.
Proof.
  intros C L allowed l h place budget heap goal evidence P e after copy retired Bound W E.
  unfold physical_owned_scope in E. unfold depth_owned_scope. destruct (configured_depth_admitted L); [|discriminate].
  destruct (live_matches heap goal (prop_layout P) && live_matches heap evidence (evid_layout e)); [|discriminate].
  unfold physical_scope_finish in E. pose proof (f_equal fst E) as Pub. cbn [fst] in Pub.
  apply publication_requires_success in Pub as [frames [Run Copy]].
  destruct (configured_physical_check C L allowed l h place P e) as [[t b|t ex| |]|] eqn:F;
    cbn [project_physical_outcome] in Run; try discriminate.
  inversion Run; subst b frames. pose proof (configured_physical_check_refines _ _ _ _ _ _ _ _ _ _ F) as [Live Check].
  unfold publish_acceptance, project_physical_outcome, publish_copy in E. rewrite Copy in E.
  inversion E; subst retired. split; [|now apply physical_retire_wf].
  unfold public_scope_finish. rewrite Check. unfold publish_acceptance, publish_copy. rewrite Copy.
  cbn [public_release_witness]. now rewrite physical_retire_projection.
Qed.
Theorem physical_owned_scope_sound : forall (C : context) (M : model C) L allowed l h place budget heap goal evidence P e after copy retired accepted,
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf heap ->
  physical_owned_scope C L allowed l h place budget heap goal evidence P e = (Some (Returned after (Some copy)),Some retired) ->
  read_live_tree after copy = Some (prop_layout accepted) ->
  accepted = P /\ holds (m_carrier C M) (m_interp C M) [] accepted.
Proof.
  intros. apply physical_owned_scope_refines in H1 as [E _]; try assumption.
  eapply depth_owned_scope_sound; eauto.
Qed.
Theorem physical_owned_scope_no_undefined : forall C L allowed l h place budget heap goal evidence P e,
  read_live_tree heap goal = Some (prop_layout P) -> read_live_tree heap evidence = Some (evid_layout e) ->
  fst (physical_owned_scope C L allowed l h place budget heap goal evidence P e) <> Some Undefined.
Proof.
  intros C L allowed l h place budget heap goal evidence P e G V.
  unfold physical_owned_scope. destruct (configured_depth_admitted L); [|discriminate].
  apply live_matches_exact in G,V. rewrite G,V. cbn [physical_scope_finish fst].
  apply live_matches_exact in G. eapply publish_acceptance_defined; [exact G|].
  intro Bad. pose proof (configured_physical_no_undefined C L allowed l h place P e) as N.
  destruct (configured_physical_check C L allowed l h place P e) as [[t b|t ex| |]|]; discriminate || contradiction.
Qed.

(* Admission of the reviewed source fragments remains separate from the
   physical execution result. These theorems do not assert compiler fidelity. *)
Inductive physical_source_result :=
| PhysicalSyntaxRefused
| PhysicalExecuted : acceptance_result * option physical_frames -> physical_source_result.
Definition execute_physical_source ps vs cs C L allowed l h place budget heap goal evidence P e :=
  match compile_public_source ps with
  | None => PhysicalSyntaxRefused
  | Some ss => match compile_checker_program cs with
    | None => PhysicalSyntaxRefused
    | Some code => if compile_validator vs then
      PhysicalExecuted
        (if configured_depth_admitted L then
           if live_matches heap goal (prop_layout P) && live_matches heap evidence (evid_layout e) then
             physical_scope_finish budget goal heap
               (physical_entry_program_code l h place (c_sig C) (configured_depth L)
                 (configured_normal C L) (configured_arithmetic C L allowed)
                 (configured_index L) (configured_facts L) code (configured_proof_fuel L)
                 P e (tl ss) (physical_empty l h))
           else (Some Undefined,None)
         else (Some (Returned heap None),None))
    else PhysicalSyntaxRefused end end.
Theorem physical_source_execution_exact : forall ps vs cs C L allowed l h place budget heap goal evidence P e result,
  execute_physical_source ps vs cs C L allowed l h place budget heap goal evidence P e = PhysicalExecuted result ->
  result = physical_owned_scope C L allowed l h place budget heap goal evidence P e.
Proof.
  intros ps vs cs C L allowed l h place budget heap goal evidence P e result E.
  unfold execute_physical_source in E. destruct (compile_public_source ps) as [ss|] eqn:S; [|discriminate].
  destruct (compile_checker_program cs) as [code|] eqn:Compiled; [|discriminate].
  destruct (compile_validator vs); [|discriminate].
  apply compiled_checker_exact in Compiled as [-> _].
  apply compile_public_source_exact in S as [-> _]. inversion E; subst result.
  unfold physical_owned_scope, configured_physical_check.
  destruct (configured_depth_admitted L); [|reflexivity].
  destruct (live_matches heap goal (prop_layout P) && live_matches heap evidence (evid_layout e)); reflexivity.
Qed.
Theorem physical_source_sound : forall ps vs cs (C : context) (M : model C) L allowed l h place budget heap goal evidence P e after copy retired accepted,
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf heap ->
  execute_physical_source ps vs cs C L allowed l h place budget heap goal evidence P e =
    PhysicalExecuted (Some (Returned after (Some copy)),Some retired) ->
  read_live_tree after copy = Some (prop_layout accepted) ->
  accepted = P /\ holds (m_carrier C M) (m_interp C M) [] accepted.
Proof.
  intros ps vs cs C M L allowed l h place budget heap goal evidence P e after copy retired accepted B W E R.
  apply physical_source_execution_exact in E. symmetry in E.
  eapply physical_owned_scope_sound; eauto.
Qed.
Theorem physical_source_no_undefined : forall ps vs cs C L allowed l h place budget heap goal evidence P e retired,
  read_live_tree heap goal = Some (prop_layout P) -> read_live_tree heap evidence = Some (evid_layout e) ->
  execute_physical_source ps vs cs C L allowed l h place budget heap goal evidence P e <>
    PhysicalExecuted (Some Undefined,retired).
Proof.
  intros ps vs cs C L allowed l h place budget heap goal evidence P e retired G V E.
  apply physical_source_execution_exact in E. eapply physical_owned_scope_no_undefined; [exact G|exact V|].
  now rewrite <- E.
Qed.

(* The outcome invariant is available on rejection and exceptions, not just
   successful evidence. All completed executions destroy both private arenas. *)
Theorem configured_physical_completed_wf : forall C L allowed l h place P e,
  match configured_physical_check C L allowed l h place P e with
  | Some (Returned s _) | Some (Raised s _) => physical_wf l h s
  | Some Undefined => False | Some Terminated | None => True end.
Proof.
  intros C L allowed l h place P e. unfold configured_physical_check.
  destruct (configured_depth_admitted L); [|apply physical_empty_wf].
  pose proof (physical_public_contract l h place (c_sig C) (configured_depth L)
    (configured_normal C L) (configured_arithmetic C L allowed) (configured_index L)
    (configured_facts L) (configured_proof_fuel L) P e) as R.
  destruct (physical_public l h place (c_sig C) (configured_depth L)
    (configured_normal C L) (configured_arithmetic C L allowed) (configured_index L)
    (configured_facts L) (configured_proof_fuel L) P e) as [[s b|s ex| |]|];
    cbn [physical_result] in R |- *; try exact R; exact (proj1 R).
Qed.
Definition physical_fully_retired (s : physical_frames) : Prop :=
  (forall i, slots (laid_heap (av_heap (physical_locals s))) i = None) /\
  (forall i, cells (laid_heap (av_heap (physical_locals s))) i = None) /\
  (forall i, laid_layout (av_heap (physical_locals s)) i = None) /\
  (forall i, slots (laid_heap (av_heap (physical_assumptions s))) i = None) /\
  (forall i, cells (laid_heap (av_heap (physical_assumptions s))) i = None) /\
  (forall i, laid_layout (av_heap (physical_assumptions s)) i = None) /\
  recursive_live (payload_heap (physical_payloads s)) = [].
Theorem physical_retire_releases_all : forall l h s,
  physical_wf l h s -> physical_fully_retired (physical_retire s).
Proof.
  intros l h s [L [H [_ [W _]]]].
  destruct (allocated_retire_releases_all _ _ _ _ L) as [LS [LC LL]].
  destruct (allocated_retire_releases_all _ _ _ _ H) as [HS [HC HL]].
  destruct (payload_retire_clean _ W) as [_ [Payload _]].
  exact (conj LS (conj LC (conj LL (conj HS (conj HC (conj HL Payload)))))).
Qed.
Theorem physical_scope_retirement_origin : forall budget goal heap raw retired,
  snd (physical_scope_finish budget goal heap raw) = Some retired ->
  exists s, retired = physical_retire s /\
    ((exists b, raw = Some (Returned s b)) \/ (exists ex, raw = Some (Raised s ex))).
Proof.
  intros budget goal heap raw retired E. unfold physical_scope_finish in E.
  destruct raw as [[s b|s ex| |]|]; cbn [snd project_physical_outcome] in E; try discriminate.
  - destruct b; cbn [publish_acceptance] in E.
    + destruct (publish_copy budget goal heap); try discriminate.
      all: inversion E; subst retired; exists s; split; [reflexivity|left; eexists; reflexivity].
    + inversion E; subst retired; exists s; split; [reflexivity|left; eexists; reflexivity].
  - destruct ex; cbn [publish_acceptance] in E; inversion E; subst retired.
    all: exists s; split; [reflexivity|right; eexists; reflexivity].
Qed.
Theorem physical_owned_scope_releases_all : forall C L allowed l h place budget heap goal evidence P e retired,
  snd (physical_owned_scope C L allowed l h place budget heap goal evidence P e) = Some retired ->
  physical_fully_retired retired /\ physical_wf l h retired.
Proof.
  intros C L allowed l h place budget heap goal evidence P e retired E.
  unfold physical_owned_scope in E. destruct (configured_depth_admitted L); [|discriminate].
  destruct (live_matches heap goal (prop_layout P) && live_matches heap evidence (evid_layout e)); [|discriminate].
  apply physical_scope_retirement_origin in E as [s [-> [ [b Run] | [ex Run] ]]].
  all: pose proof (configured_physical_completed_wf C L allowed l h place P e) as W;
    rewrite Run in W; split; [eapply physical_retire_releases_all; exact W|eapply physical_retire_wf; exact W].
Qed.

(* The returned representation is a conclusion, not a readback hypothesis.
   Every accepted execution of the restricted source interpreter publishes
   a fresh copy of the exact checked proposition and retires its local arenas. *)
Theorem physical_source_acceptance_refinement : forall ps vs cs (C : context) (M : model C)
    L allowed l h place budget heap goal evidence P e after copy retired,
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf heap ->
  execute_physical_source ps vs cs C L allowed l h place budget heap goal evidence P e =
    PhysicalExecuted (Some (Returned after (Some copy)),Some retired) ->
  kernel_check_at_normal C (S (configured_depth L)) (configured_linear_fuel L)
    check_certificate P e = true /\
  recursive_heap_wf after /\ read_live_tree after copy = Some (prop_layout P) /\
  read_live_tree after goal = Some (prop_layout P) /\ read_live_tree after evidence = Some (evid_layout e) /\
  trees_disjoint goal copy /\ trees_disjoint evidence copy /\
  holds (m_carrier C M) (m_interp C M) [] P /\
  physical_fully_retired retired /\ physical_wf l h retired.
Proof.
  intros ps vs cs C M L allowed l h place budget heap goal evidence P e after copy retired B W E.
  apply physical_source_execution_exact in E. symmetry in E.
  pose proof (physical_owned_scope_refines C L allowed l h place budget heap goal evidence P e after copy retired B W E) as [D _].
  pose proof (depth_owned_scope_refines C L allowed (abi_frame_policy l h) budget heap goal evidence P e after copy (project_frames retired) B W D)
    as [K [Heap [Copy [Goal [Evidence [DG DE]]]]]].
  assert (Ret : snd (physical_owned_scope C L allowed l h place budget heap goal evidence P e) = Some retired)
    by (rewrite E; reflexivity).
  apply physical_owned_scope_releases_all in Ret as [Clean WF].
  assert (Sound : holds (m_carrier C M) (m_interp C M) [] P).
  { eapply kernel_check_at_normal_sound; [exact check_certificate_sound|exact K]. }
  exact (conj K (conj Heap (conj Copy (conj Goal (conj Evidence (conj DG (conj DE (conj Sound (conj Clean WF))))))))).
Qed.
Theorem physical_source_retirement_refinement : forall ps vs cs C L allowed l h place budget heap goal evidence P e result retired,
  execute_physical_source ps vs cs C L allowed l h place budget heap goal evidence P e = PhysicalExecuted (result,Some retired) ->
  physical_fully_retired retired /\ physical_wf l h retired.
Proof.
  intros ps vs cs C L allowed l h place budget heap goal evidence P e result retired E.
  apply physical_source_execution_exact in E.
  apply (physical_owned_scope_releases_all C L allowed l h place budget heap goal evidence P e retired).
  rewrite <- E. reflexivity.
Qed.

(* Only a decoded source entry that actually starts its local frames has a
   trace. Syntax refusal, the public depth guard and invalid input roots
   cannot be confused with an empty successful trace. *)
Definition physical_source_entry_trace ps vs cs C L allowed l h place heap goal evidence P e :=
  match compile_public_source ps, compile_checker_program cs with
  | Some ss, Some code =>
      if compile_validator vs then
        if configured_depth_admitted L then
          if live_matches heap goal (prop_layout P) && live_matches heap evidence (evid_layout e) then
            Some (physical_entry_trace l h place (c_sig C) (configured_depth L)
              (configured_normal C L) (configured_arithmetic C L allowed)
              (configured_index L) (configured_facts L) code (configured_proof_fuel L)
              P e (tl ss) (physical_empty l h))
          else None
        else None
      else None
  | _,_ => None
  end.

Theorem physical_source_trace_publication_exact : forall ps vs cs C L allowed l h place budget heap goal evidence P e events raw,
  physical_source_entry_trace ps vs cs C L allowed l h place heap goal evidence P e = Some (events,raw) ->
  execute_physical_source ps vs cs C L allowed l h place budget heap goal evidence P e =
    PhysicalExecuted (physical_scope_finish budget goal heap raw).
Proof.
  intros ps vs cs C L allowed l h place budget heap goal evidence P e events raw T.
  unfold physical_source_entry_trace in T. unfold execute_physical_source.
  destruct (compile_public_source ps) as [ss|]; [|discriminate].
  destruct (compile_checker_program cs) as [code|]; [|discriminate].
  destruct (compile_validator vs); [|discriminate].
  destruct (configured_depth_admitted L); [|discriminate].
  destruct (live_matches heap goal (prop_layout P) && live_matches heap evidence (evid_layout e)); [|discriminate].
  pose proof (f_equal (option_map snd) T) as R. cbn [option_map snd] in R.
  injection R as R. rewrite physical_entry_trace_exact in R. now rewrite R.
Qed.

Theorem physical_source_trace_all_states : forall ps vs cs C L allowed l h place heap goal evidence P e events raw,
  physical_source_entry_trace ps vs cs C L allowed l h place heap goal evidence P e = Some (events,raw) ->
  Forall (fun ev => physical_event_ok l h (snd ev)) events /\
  (exists n, n <= 6 /\ map fst events = seq 0 n) /\ raw <> Some Undefined.
Proof.
  intros ps vs cs C L allowed l h place heap goal evidence P e events raw T.
  unfold physical_source_entry_trace in T.
  destruct (compile_public_source ps) as [ss|] eqn:S; [|discriminate].
  destruct (compile_checker_program cs) as [code|] eqn:Code; [|discriminate].
  destruct (compile_validator vs); [|discriminate].
  destruct (configured_depth_admitted L); [|discriminate].
  destruct (live_matches heap goal (prop_layout P) && live_matches heap evidence (evid_layout e)); [|discriminate].
  apply compile_public_source_exact in S as [-> _]. apply compiled_checker_exact in Code as [-> _].
  pose proof (f_equal (option_map fst) T) as Events.
  pose proof (f_equal (option_map snd) T) as Raw.
  cbn [option_map fst snd] in Events,Raw.
  injection Events as Events. injection Raw as Raw. subst events raw.
  split.
  - apply physical_public_trace_all_states.
  - split.
    + change 6 with (List.length (tl public_statements)). apply physical_entry_trace_prefix.
    + rewrite physical_public_trace_exact. apply physical_public_no_undefined.
Qed.

Theorem physical_source_acceptance_has_trace : forall ps vs cs C L allowed l h place budget heap goal evidence P e after copy retired,
  execute_physical_source ps vs cs C L allowed l h place budget heap goal evidence P e =
    PhysicalExecuted (Some (Returned after (Some copy)),Some retired) ->
  exists events frames,
    physical_source_entry_trace ps vs cs C L allowed l h place heap goal evidence P e = Some (events,Some (Returned frames true)) /\
    map fst events = seq 0 6 /\ Forall (fun ev => physical_event_ok l h (snd ev)) events /\
    retired = physical_retire frames /\ checked_recursive_copy budget goal heap = Returned after copy.
Proof.
  intros ps vs cs C L allowed l h place budget heap goal evidence P e after copy retired E.
  unfold execute_physical_source in E. unfold physical_source_entry_trace.
  destruct (compile_public_source ps) as [ss|] eqn:S; [|discriminate].
  destruct (compile_checker_program cs) as [code|] eqn:Code; [|discriminate].
  destruct (compile_validator vs); [|discriminate].
  destruct (configured_depth_admitted L); [|discriminate].
  destruct (live_matches heap goal (prop_layout P) && live_matches heap evidence (evid_layout e)); [|discriminate].
  apply compile_public_source_exact in S as [-> _]. apply compiled_checker_exact in Code as [-> _].
  change (PhysicalExecuted (physical_scope_finish budget goal heap
    (physical_public l h place (c_sig C) (configured_depth L)
      (configured_normal C L) (configured_arithmetic C L allowed)
      (configured_index L) (configured_facts L) (configured_proof_fuel L) P e)) =
    PhysicalExecuted (Some (Returned after (Some copy)),Some retired)) in E.
  remember (physical_public l h place (c_sig C) (configured_depth L)
      (configured_normal C L) (configured_arithmetic C L allowed)
      (configured_index L) (configured_facts L) (configured_proof_fuel L) P e) as raw eqn:Run in E.
  assert (PubRet : physical_scope_finish budget goal heap raw =
    (Some (Returned after (Some copy)),Some retired)) by congruence.
  pose proof (f_equal fst PubRet) as Pub. unfold physical_scope_finish in Pub. cbn [fst] in Pub.
  apply publication_requires_success in Pub as [f [R Copy]].
  destruct raw as [[frames b|frames ex| |]|]; cbn [project_physical_outcome] in R; try discriminate.
  inversion R; subst b f.
  unfold physical_scope_finish, project_physical_outcome, publish_acceptance, publish_copy in PubRet. rewrite Copy in PubRet.
  inversion PubRet; subst retired. symmetry in Run.
  set (trace := physical_entry_trace l h place (c_sig C) (configured_depth L)
    (configured_normal C L) (configured_arithmetic C L allowed) (configured_index L) (configured_facts L)
    canonical_code (configured_proof_fuel L) P e (tl public_statements) (physical_empty l h)).
  assert (T : snd trace = Some (Returned frames true)).
  { unfold trace. rewrite physical_public_trace_exact. exact Run. }
  exists (fst trace), frames. split.
  - destruct trace as [events result]. cbn in T. now subst result.
  - split.
    + unfold trace. eapply physical_public_trace_complete; exact Run.
    + split; [unfold trace; apply physical_public_trace_all_states|auto].
Qed.
