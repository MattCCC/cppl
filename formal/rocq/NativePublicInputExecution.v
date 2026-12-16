(* Construct the owned inputs to the existing physical public-source
   interpreter. Resource invariants follow from construction and unwind;
   callers do not assert recursive_heap_wf or live_matches as premises.
   Allocation IDs are the existing abstract tokens, not machine addresses.
   This closes a represented execution path; arbitrary linked C++ input
   objects and their physical allocator realization are still separate. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Semantics Linear Checker Certificate KernelFuel
  NativeExecution NativeRecursiveValue NativeRecursiveLifetime NativeLayoutInjectivity
  NativeBudget NativeBuilderFuel NativeConfiguredCheck NativeCertificateExecution
  NativePhysicalFrames NativeAcceptance.
Import ListNotations.
Local Open Scope nat_scope.
Module PublicInputExecution.

Definition empty_heap := mkRecursiveHeap 0 [].
Lemma empty_heap_wf : recursive_heap_wf empty_heap.
Proof. split; constructor. Qed.

(* The same preorder allocation and exact failure prefix as the existing
   recursive copy implementation, but with a value under construction rather
   than a live source root. No additional allocator semantics is introduced. *)
Definition construct_root budget v : computation recursive_heap owned_tree := fun h =>
  let base := recursive_next h in
  match bounded_allocate base budget v with
  | Some t => Returned (mkRecursiveHeap (base + allocation_count v)
      (recursive_live h ++ tree_addresses t)) t
  | None => Raised (mkRecursiveHeap (base + budget)
      (release_since base (recursive_live h ++ seq base budget))) AllocationFailure
  end.
Theorem construct_root_success : forall h v budget t u,
  construct_root budget v h = Returned t u ->
  allocation_count v <= budget /\
  u = allocate_tree (recursive_next h) v /\
  recursive_next t = recursive_next h + allocation_count v /\
  recursive_live t = recursive_live h ++ tree_addresses u.
Proof.
  intros h v budget t u E. unfold construct_root in E.
  destruct (bounded_allocate (recursive_next h) budget v) as [r|] eqn:A; [|discriminate].
  apply bounded_allocate_success in A as [B R]. inversion E; subst.
  repeat split; try reflexivity; assumption.
Qed.
Theorem construct_root_live : forall h v budget t u,
  recursive_heap_wf h -> construct_root budget v h = Returned t u ->
  recursive_heap_wf t /\ read_live_tree t u = Some v.
Proof.
  intros h v budget t u W E. unfold construct_root in E.
  destruct (bounded_allocate (recursive_next h) budget v) as [r|] eqn:A; [|discriminate].
  apply bounded_allocate_success in A as [_ ->]. inversion E; subst t u.
  split.
  - rewrite allocated_tree_addresses. now apply append_fresh_heap_wf.
  - apply live_read_exact. split.
    + split; [apply allocated_tree_wf|]. intros a I. simpl. apply in_app_iff. now right.
    + apply allocated_tree_read.
Qed.
Theorem construct_root_preserves_existing : forall h v budget t u old x,
  read_live_tree h old = Some x -> construct_root budget v h = Returned t u ->
  read_live_tree t old = Some x.
Proof.
  intros h v budget t u old x R E.
  apply live_read_exact in R as [[W L] X].
  apply construct_root_success in E as [_ [_ [_ Live]]].
  apply live_read_exact. split; [|exact X]. split; [exact W|].
  intros a I. rewrite Live. apply in_app_iff. left. now apply L.
Qed.
Theorem construct_root_disjoint : forall h v budget t u old,
  recursive_heap_wf h -> recursive_root h old ->
  construct_root budget v h = Returned t u -> trees_disjoint old u.
Proof.
  intros h v budget t u old [_ B] [_ R] E.
  apply construct_root_success in E as [_ [-> _]]. apply allocated_tree_disjoint.
  unfold tree_below. apply Forall_forall. intros a A. apply R in A.
  rewrite Forall_forall in B. now apply B.
Qed.
Theorem construct_root_failure : forall h v budget t ex,
  recursive_heap_wf h -> construct_root budget v h = Raised t ex ->
  ex = AllocationFailure /\ budget < allocation_count v /\
  recursive_heap_wf t /\ recursive_live t = recursive_live h /\
  recursive_next t = recursive_next h + budget.
Proof.
  intros h v budget t ex [N B] E. unfold construct_root in E.
  destruct (bounded_allocate (recursive_next h) budget v) as [r|] eqn:A; [discriminate|].
  apply bounded_allocate_failure in A. inversion E; subst t ex.
  cbn [recursive_next recursive_live]. rewrite release_partial_copy by exact B.
  split; [reflexivity|]. split; [exact A|]. split; [|split; reflexivity].
  split; [exact N|]. apply Forall_forall. rewrite Forall_forall in B.
  intros a I. apply (Nat.lt_le_trans _ _ _ (B a I)). apply Nat.le_add_r.
Qed.
Theorem construct_root_total : forall h v budget,
  (exists t u, construct_root budget v h = Returned t u) \/
  (exists t, construct_root budget v h = Raised t AllocationFailure).
Proof. intros. unfold construct_root. destruct (bounded_allocate _ _ _); eauto. Qed.

(* Explicit preparation of two inputs. The first object remains live during
   construction of the second; on failure its destructor runs before the
   exceptional exit. This is the represented input lifetime, not a claim that
   check() constructs its reference parameters in native C++. *)
Definition construct_inputs (P : prop) (e : evid certificate) goal_budget evidence_budget :
  outcome recursive_heap (owned_tree * owned_tree) :=
  match construct_root goal_budget (prop_layout P) empty_heap with
  | Returned h g =>
      match construct_root evidence_budget (evid_layout e) h with
      | Returned t v => Returned t (g,v)
      | Raised t ex => Raised (destroy_root t g) ex
      | Undefined => Undefined | Terminated => Terminated end
  | Raised h ex => Raised h ex
  | Undefined => Undefined | Terminated => Terminated end.
Theorem constructed_inputs_live : forall P e gb eb h g v,
  construct_inputs P e gb eb = Returned h (g,v) ->
  recursive_heap_wf h /\ read_live_tree h g = Some (prop_layout P) /\
  read_live_tree h v = Some (evid_layout e) /\ trees_disjoint g v.
Proof.
  intros P e gb eb h g v E. unfold construct_inputs in E.
  destruct (construct_root gb (prop_layout P) empty_heap) as [t a|t ex| |] eqn:G; try discriminate.
  destruct (construct_root eb (evid_layout e) t) as [u b|u ex| |] eqn:V; try discriminate.
  inversion E; subst h g v.
  pose proof (construct_root_live _ _ _ _ _ empty_heap_wf G) as [W R].
  pose proof (construct_root_live _ _ _ _ _ W V) as [U S].
  split; [exact U|]. split;
    [exact (construct_root_preserves_existing _ _ _ _ _ _ _ R V)|].
  split; [exact S|]. apply live_read_exact in R as [Root _].
  exact (construct_root_disjoint _ _ _ _ _ _ W Root V).
Qed.
Lemma filter_all_removed : forall (xs : list nat) f,
  (forall a, In a xs -> f a = false) -> filter f xs = [].
Proof.
  induction xs as [|a xs IH]; intros f H; simpl; [reflexivity|].
  rewrite (H a (or_introl eq_refl)). apply IH. intros b B. apply H. now right.
Qed.
Theorem constructed_inputs_failure_clean : forall P e gb eb h ex,
  construct_inputs P e gb eb = Raised h ex ->
  ex = AllocationFailure /\ recursive_heap_wf h /\ recursive_live h = [].
Proof.
  intros P e gb eb h ex E. unfold construct_inputs in E.
  destruct (construct_root gb (prop_layout P) empty_heap) as [t a|t x| |] eqn:G; try discriminate.
  - destruct (construct_root eb (evid_layout e) t) as [u b|u y| |] eqn:V; try discriminate.
    inversion E; subst h ex.
    pose proof (construct_root_live _ _ _ _ _ empty_heap_wf G) as [W R].
    pose proof (construct_root_failure _ _ _ _ _ W V) as [Y [_ [U [Live _]]]].
    split; [exact Y|]. split; [now apply destroy_root_wf|].
    apply construct_root_success in G as [_ [_ [_ G]]].
    unfold destroy_root. cbn [recursive_live] in *. rewrite Live,G. simpl.
    apply filter_all_removed. intros k I. apply negb_false_iff. now apply tree_contains_spec.
  - inversion E; subst h ex. pose proof (construct_root_failure _ _ _ _ _ empty_heap_wf G) as [Y [_ [W [R _]]]].
    split; [exact Y|]. split; [exact W|exact R].
Qed.
Theorem constructed_inputs_no_undefined : forall P e gb eb,
  construct_inputs P e gb eb <> Undefined /\ construct_inputs P e gb eb <> Terminated.
Proof.
  intros. unfold construct_inputs.
  destruct (construct_root_total empty_heap (prop_layout P) gb) as [[h [g G]]|[h G]]; rewrite G.
  - destruct (construct_root_total h (evid_layout e) eb) as [[t [v V]]|[t V]]; rewrite V; split; discriminate.
  - split; discriminate.
Qed.

(* Native word admission. The public CoreLimits has six fields; the
   structural proof and certificate evaluator fuels are separate model
   parameters, not additional fields in that C++ struct. The Builder's
   fixed recursive fuel is taken from its existing source-checked contract. *)
Record core_words := CoreWords {
  word_steps : Z;
  word_depth : nat;
  word_terms : nat;
  word_degree : nat;
  word_facts : nat;
  word_certificates : nat
}.
Definition word32 n := (Z.of_nat n <=? uint32_max)%Z.
Definition word64 z := ((0 <=? z) && (z <=? uint64_max))%Z.
Definition words_valid w :=
  word64 (word_steps w) && word32 (word_depth w) && word32 (word_terms w) &&
  word32 (word_degree w) && word32 (word_facts w) && word32 (word_certificates w).
Definition words_limits w index size_limit cert_fuel proof_fuel : configured_limits :=
  {| configured_depth := word_depth w;
     configured_degree := word_degree w;
     configured_terms := word_terms w;
     configured_steps := word_steps w;
     configured_linear_fuel := builder_native_fuel;
     configured_index := index;
     configured_facts := word_facts w;
     configured_certificates := {| certificate_max_nodes := word_certificates w;
       certificate_max_depth := word_depth w; certificate_size_max := size_limit |};
     configured_certificate_fuel := cert_fuel;
     configured_proof_fuel := proof_fuel |}.
Definition decode_limits w index size_limit cert_fuel proof_fuel :=
  if words_valid w then Some (words_limits w index size_limit cert_fuel proof_fuel) else None.
Theorem words_valid_exact : forall w,
  words_valid w = true <->
  (0 <= word_steps w <= uint64_max)%Z /\
  (Z.of_nat (word_depth w) <= uint32_max)%Z /\
  (Z.of_nat (word_terms w) <= uint32_max)%Z /\
  (Z.of_nat (word_degree w) <= uint32_max)%Z /\
  (Z.of_nat (word_facts w) <= uint32_max)%Z /\
  (Z.of_nat (word_certificates w) <= uint32_max)%Z.
Proof.
  intros. unfold words_valid,word64,word32. repeat rewrite andb_true_iff.
  repeat rewrite Z.leb_le. tauto.
Qed.
Theorem decoded_limits_bounds : forall w index size_limit cf pf L,
  decode_limits w index size_limit cf pf = Some L ->
  (0 <= configured_steps L <= uint64_max)%Z /\
  (Z.of_nat (configured_depth L) <= uint32_max)%Z /\
  configured_linear_fuel L = max_linear_depth /\
  configured_certificate_fuel L = cf /\ configured_proof_fuel L = pf /\
  certificate_max_depth (configured_certificates L) = configured_depth L.
Proof.
  intros w index size_limit cf pf L E. unfold decode_limits in E.
  destruct (words_valid w) eqn:B; [|discriminate]. inversion E; subst L.
  apply words_valid_exact in B as [S [D _]]. cbn [words_limits configured_steps configured_depth
    configured_linear_fuel configured_certificate_fuel configured_proof_fuel configured_certificates certificate_max_depth].
  split; [exact S|]. split; [exact D|]. split; [apply builder_native_fuel_exact|].
  repeat split; reflexivity.
Qed.
Theorem decoded_depth_successor : forall w index size_limit cf pf L d,
  decode_limits w index size_limit cf pf = Some L -> configured_depth_admitted L = true ->
  d <= configured_depth L -> (0 <= Z.of_nat (S d) <= uint32_max)%Z.
Proof.
  intros w index size_limit cf pf L d E A D.
  unfold configured_depth_admitted in A. apply Z.ltb_lt in A. lia.
Qed.
Theorem invalid_native_words_refused : forall w i n cf pf,
  words_valid w = false -> decode_limits w i n cf pf = None.
Proof. intros. unfold decode_limits. now rewrite H. Qed.
Theorem depth_is_not_translation_fuel : forall w i n cf pf L,
  decode_limits w i n cf pf = Some L ->
  configured_linear_fuel L = builder_native_fuel /\ configured_depth L = word_depth w.
Proof.
  intros. unfold decode_limits in H. destruct (words_valid w); inversion H; split; reflexivity.
Qed.

(* The existing physical source interpreter is the sole execution authority
   here. No new checker, proposition reconstruction or simulation premise
   is introduced. Input construction and word validation precede entry. *)
Inductive prepared_result := InvalidWords | InputConstructionFailed : recursive_heap -> exception_kind -> prepared_result
  | PreparedExecution : configured_limits -> recursive_heap -> owned_tree -> owned_tree -> physical_source_result -> prepared_result
  | InputUndefined | InputTerminated.
Definition run_prepared ps vs cs C w index size_limit cf pf allowed l h place gb eb budget P e :=
  match decode_limits w index size_limit cf pf with
  | None => InvalidWords
  | Some L => match construct_inputs P e gb eb with
      | Returned heap (goal,ev) => PreparedExecution L heap goal ev
          (execute_physical_source ps vs cs C L allowed l h place budget heap goal ev P e)
      | Raised heap ex => InputConstructionFailed heap ex
      | Undefined => InputUndefined | Terminated => InputTerminated end
  end.
Theorem prepared_execution_origin : forall ps vs cs C w index size_limit cf pf allowed l h place gb eb budget P e L heap goal ev result,
  run_prepared ps vs cs C w index size_limit cf pf allowed l h place gb eb budget P e =
    PreparedExecution L heap goal ev result ->
  decode_limits w index size_limit cf pf = Some L /\
  construct_inputs P e gb eb = Returned heap (goal,ev) /\
  execute_physical_source ps vs cs C L allowed l h place budget heap goal ev P e = result.
Proof.
  intros. unfold run_prepared in H. destruct (decode_limits w index size_limit cf pf) as [L'|] eqn:D; [|discriminate].
  destruct (construct_inputs P e gb eb) as [t [g v]|t ex| |] eqn:I; try discriminate.
  inversion H; subst. auto.
Qed.
Theorem prepared_no_undefined : forall ps vs cs C w index size_limit cf pf allowed l h place gb eb budget P e L heap goal ev retired,
  run_prepared ps vs cs C w index size_limit cf pf allowed l h place gb eb budget P e <>
    PreparedExecution L heap goal ev (PhysicalExecuted (Some Undefined,retired)).
Proof.
  intros ps vs cs C w index size_limit cf pf allowed l h place gb eb budget P e L heap goal ev retired E.
  apply prepared_execution_origin in E as [_ [I R]].
  apply constructed_inputs_live in I as [_ [G [V _]]].
  eapply physical_source_no_undefined; eauto.
Qed.
Theorem prepared_input_failure_clean : forall ps vs cs C w index size_limit cf pf allowed l h place gb eb budget P e heap ex,
  run_prepared ps vs cs C w index size_limit cf pf allowed l h place gb eb budget P e = InputConstructionFailed heap ex ->
  ex = AllocationFailure /\ recursive_heap_wf heap /\ recursive_live heap = [].
Proof.
  intros. unfold run_prepared in H. destruct (decode_limits w index size_limit cf pf); [|discriminate].
  destruct (construct_inputs P e gb eb) as [t [g v]|t x| |] eqn:I; try discriminate.
  inversion H; subst. eapply constructed_inputs_failure_clean; eauto.
Qed.

(* Non-conditional endpoint for this constructed REPRESENTED execution.
   Both resource hypotheses in physical_source_acceptance_refinement are
   derived above. The theorem is quantified over all admitted words, source
   captures, input values, allocation budgets, and placement policies. It
   is not a simulation of arbitrary host C++ executions. *)
Theorem prepared_acceptance_refines : forall ps vs cs (C : context) (M : model C)
    w index size_limit cf pf allowed l h place gb eb budget P e L heap goal ev after copy retired,
  run_prepared ps vs cs C w index size_limit cf pf allowed l h place gb eb budget P e =
    PreparedExecution L heap goal ev (PhysicalExecuted (Some (Returned after (Some copy)),Some retired)) ->
  kernel_check_at_normal C (S (configured_depth L)) max_linear_depth check_certificate P e = true /\
  recursive_heap_wf after /\ read_live_tree after copy = Some (prop_layout P) /\
  read_live_tree after goal = Some (prop_layout P) /\ read_live_tree after ev = Some (evid_layout e) /\
  trees_disjoint goal copy /\ trees_disjoint ev copy /\
  holds (m_carrier C M) (m_interp C M) [] P /\
  physical_fully_retired retired /\ physical_wf l h retired.
Proof.
  intros ps vs cs C M w index size_limit cf pf allowed l h place gb eb budget P e L heap goal ev after copy retired E.
  apply prepared_execution_origin in E as [D [I R]].
  pose proof (decoded_limits_bounds _ _ _ _ _ _ D) as [B [_ [F _]]].
  apply constructed_inputs_live in I as [W _]. rewrite <- F.
  eapply physical_source_acceptance_refinement; [exact B|exact W|exact R].
Qed.
Theorem prepared_published_claim_exact : forall ps vs cs (C : context) (M : model C)
    w index size_limit cf pf allowed l h place gb eb budget P e L heap goal ev after copy retired accepted,
  run_prepared ps vs cs C w index size_limit cf pf allowed l h place gb eb budget P e =
    PreparedExecution L heap goal ev (PhysicalExecuted (Some (Returned after (Some copy)),Some retired)) ->
  read_live_tree after copy = Some (prop_layout accepted) ->
  accepted = P /\ holds (m_carrier C M) (m_interp C M) [] accepted.
Proof.
  intros ps vs cs C M w index size_limit cf pf allowed l h place gb eb budget P e L heap goal ev after copy retired accepted E R.
  pose proof (prepared_acceptance_refines ps vs cs C M w index size_limit cf pf allowed l h place gb eb budget P e
    L heap goal ev after copy retired E) as [_ [_ [Q [_ [_ [_ [_ [Sound _]]]]]]]].
  assert (A : accepted = P) by (eapply live_read_payload_unique; [apply prop_layout_injective|exact R|exact Q]).
  split; [exact A|now rewrite A].
Qed.
End PublicInputExecution.
