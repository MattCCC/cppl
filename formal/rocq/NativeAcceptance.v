(* The public return boundary of check.cpp: acceptance contains a copy of
   the very proposition that was checked. The evaluator's None is not a
   native outcome, and exceptional publication never returns an acceptance.
   This is a composition of the existing represented-value models, NOT
   a theorem quantifying over actual executions of C++ source. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import Syntax Semantics Checker Certificate Normalize Linear
  KernelFuel NativeBudget NativeExecution NativeRecursiveValue NativeRecursiveLifetime
  NativeLayoutInjectivity NativeCheckerFrames NativeBoxSource.
Import ListNotations.
Local Open Scope nat_scope.

Definition atom_equal_dec : forall x y : atom, {x=y}+{x<>y}.
Proof. decide equality; try apply Nat.eq_dec; try apply Z.eq_dec;
  try apply Bool.bool_dec; try apply string_dec. Defined.
Definition tree_equal_dec : forall x y : value_tree, {x=y}+{x<>y}.
Proof. decide equality; try apply atom_equal_dec; try apply Nat.eq_dec. Defined.

(* P and e are explicit logical readback witnesses. A witness is checked by
   decidable field equality against the live tree; it is not trusted and it
   is not a decoder for arbitrary native memory. *)
Definition live_matches (h : recursive_heap) t v : bool :=
  match read_live_tree h t with
  | Some u => if tree_equal_dec u v then true else false
  | None => false
  end.
Theorem live_matches_exact : forall h t v,
  live_matches h t v = true <-> read_live_tree h t = Some v.
Proof.
  intros h t v. unfold live_matches. destruct (read_live_tree h t) as [u|] eqn:R.
  - destruct (tree_equal_dec u v) as [E|N]; subst; split; try reflexivity;
      try discriminate; intro H; congruence.
  - split; discriminate.
Qed.

Definition acceptance_result := option (outcome recursive_heap (option owned_tree)).
Definition publish_copy budget goal h : outcome recursive_heap (option owned_tree) :=
  match checked_recursive_copy budget goal h with
  | Returned after copy => Returned after (Some copy)
  | Raised after ex => Raised after ex
  | Undefined => Undefined
  | Terminated => Terminated
  end.
(* The vectors of the modeled checker are local. Their stack/capacity state
   is not the heap of the caller's payloads. We do not identify their allocation
   histories or claim real destructor/allocator correspondence here. *)
Definition publish_acceptance budget goal h
  (checked : option (outcome checker_stacks bool)) : acceptance_result :=
  match checked with
  | None => None
  | Some (Returned _ true) => Some (publish_copy budget goal h)
  | Some (Returned _ false) => Some (Returned h None)
  | Some (Raised _ SubstitutionFailure) => Some (Returned h None)
  | Some (Raised _ InvalidBoxFailure) => Some (Returned h None)
  | Some (Raised _ ex) => Some (Raised h ex)
  | Some Undefined => Some Undefined
  | Some Terminated => Some Terminated
  end.
Theorem publication_requires_success : forall budget goal h checked after copy,
  publish_acceptance budget goal h checked = Some (Returned after (Some copy)) ->
  exists frames, checked = Some (Returned frames true) /\
    checked_recursive_copy budget goal h = Returned after copy.
Proof.
  intros budget goal h [[frames b|frames ex| |]|] after copy E;
    cbn [publish_acceptance] in E; try discriminate.
  - destruct b; [|discriminate]. unfold publish_copy in E.
    destruct (checked_recursive_copy budget goal h) as [s u|s ex| |] eqn:C; try discriminate.
    inversion E; subst. exists frames. split; [reflexivity|first [exact C|reflexivity]].
  - destruct ex; discriminate.
Qed.
Theorem publication_copy_failure : forall budget goal h frames after ex,
  checked_recursive_copy budget goal h = Raised after ex ->
  publish_acceptance budget goal h (Some (Returned frames true)) = Some (Raised after ex).
Proof. intros. cbn [publish_acceptance]. unfold publish_copy. now rewrite H. Qed.
Theorem publication_reject_no_copy : forall budget goal h frames,
  publish_acceptance budget goal h (Some (Returned frames false)) = Some (Returned h None).
Proof. reflexivity. Qed.
Theorem publication_substitution_caught : forall budget goal h frames,
  publish_acceptance budget goal h (Some (Raised frames SubstitutionFailure)) = Some (Returned h None).
Proof. reflexivity. Qed.
Theorem publication_empty_box_caught : forall budget goal h frames,
  publish_acceptance budget goal h (Some (Raised frames InvalidBoxFailure)) = Some (Returned h None).
Proof. reflexivity. Qed.
Theorem publication_exhaustion_not_rejection : forall budget goal h,
  publish_acceptance budget goal h None = None.
Proof. reflexivity. Qed.
Theorem publication_undefined_not_rejection : forall budget goal h,
  publish_acceptance budget goal h (Some Undefined) = Some Undefined.
Proof. reflexivity. Qed.

Definition owned_kernel_check (C : context) depth degree limit l m facts pol fuel budget
  (h : recursive_heap) (goal evidence : owned_tree) (P : prop) (e : evid certificate)
  : acceptance_result :=
  if live_matches h goal (prop_layout P) && live_matches h evidence (evid_layout e) then
    publish_acceptance budget goal h (framed_kernel C depth degree limit l m facts pol fuel P e)
  else Some Undefined.
Theorem owned_kernel_acceptance_inv : forall C depth degree limit l m facts pol fuel budget h goal evidence P e after copy,
  owned_kernel_check C depth degree limit l m facts pol fuel budget h goal evidence P e = Some (Returned after (Some copy)) ->
  read_live_tree h goal = Some (prop_layout P) /\
  read_live_tree h evidence = Some (evid_layout e) /\
  (exists frames, framed_kernel C depth degree limit l m facts pol fuel P e = Some (Returned frames true)) /\
  checked_recursive_copy budget goal h = Returned after copy.
Proof.
  intros C depth degree limit l m facts pol fuel budget h goal evidence P e after copy E.
  unfold owned_kernel_check in E.
  destruct (live_matches h goal (prop_layout P) && live_matches h evidence (evid_layout e)) eqn:B;
    [|discriminate]. apply andb_true_iff in B as [P0 E0].
  apply live_matches_exact in P0, E0.
  apply publication_requires_success in E as [frames [F R]].
  split; [exact P0|]. split; [exact E0|]. split; [exists frames; exact F|exact R].
Qed.

(* Publication preserves the source and all caller-owned roots. Freshness of
   the result is against every previously live token, not just the goal. *)
Theorem published_copy_preserves_root : forall h goal budget after copy other,
  recursive_heap_wf h -> recursive_root h other ->
  checked_recursive_copy budget goal h = Returned after copy ->
  recursive_root after other /\ trees_disjoint other copy.
Proof.
  intros h goal budget after copy other W [OW OL] E.
  unfold checked_recursive_copy in E. destruct (root_present h goal); [|discriminate].
  unfold recursive_copy in E. destruct (read_tree goal) as [v|] eqn:R; [|discriminate].
  destruct (bounded_allocate (recursive_next h) budget v) as [z|] eqn:A; [|discriminate].
  apply bounded_allocate_success in A as [_ ->]. inversion E; subst after copy.
  split.
  - split; [exact OW|]. intros a I. cbn [recursive_live]. apply in_app_iff. left. now apply OL.
  - apply allocated_tree_disjoint. unfold tree_below. apply Forall_forall. intros a I.
    apply OL in I. destruct W as [_ B]. rewrite Forall_forall in B. now apply B.
Qed.
Theorem owned_kernel_refines : forall C depth degree limit l m facts pol fuel budget h goal evidence P e after copy,
  (0 <= limit <= uint64_max)%Z -> recursive_heap_wf h ->
  owned_kernel_check C depth degree limit l m facts pol fuel budget h goal evidence P e = Some (Returned after (Some copy)) ->
  kernel_check_at_normal C (S depth) l check_certificate P e = true /\
  recursive_heap_wf after /\ read_live_tree after copy = Some (prop_layout P) /\
  read_live_tree after goal = Some (prop_layout P) /\
  read_live_tree after evidence = Some (evid_layout e) /\
  trees_disjoint goal copy /\ trees_disjoint evidence copy.
Proof.
  intros C depth degree limit l m facts pol fuel budget h goal evidence P e after copy L W E.
  apply owned_kernel_acceptance_inv in E as [G [V [[frames F] R]]].
  apply live_read_exact in G as [GR GS]. apply live_read_exact in V as [VR VS].
  pose proof (framed_kernel_refines C depth degree limit l m facts pol fuel P e frames L F) as [K _].
  pose proof (published_copy_preserves_root h goal budget after copy evidence W VR R) as [VR' DV].
  rewrite checked_copy_live_equivalence in R by exact GR.
  destruct (recursive_copy_success h goal budget after copy W GR R) as [W' [GR' [CR [DG CS]]]].
  split; [exact K|]. split; [exact W'|].
  split; [apply live_read_exact; split; [exact CR|now rewrite CS, GS]|].
  split; [apply live_read_exact; auto|].
  split; [apply live_read_exact; auto|auto].
Qed.
Theorem owned_kernel_sound : forall (C : context) (M : model C) depth degree limit l m facts pol fuel budget h goal evidence P e after copy,
  (0 <= limit <= uint64_max)%Z -> recursive_heap_wf h ->
  owned_kernel_check C depth degree limit l m facts pol fuel budget h goal evidence P e = Some (Returned after (Some copy)) ->
  forall accepted, read_live_tree after copy = Some (prop_layout accepted) ->
  accepted = P /\ holds (m_carrier C M) (m_interp C M) [] accepted.
Proof.
  intros C M depth degree limit l m facts pol fuel budget h goal evidence P e after copy L W E accepted A.
  pose proof (owned_kernel_refines C depth degree limit l m facts pol fuel budget h goal evidence P e after copy L W E)
    as [_ [_ [R _]]].
  assert (EqP : accepted = P) by (eapply live_read_payload_unique; [apply prop_layout_injective|exact A|exact R]).
  split; [exact EqP|]. subst accepted.
  apply owned_kernel_acceptance_inv in E as [_ [_ [[frames F] _]]].
  eapply framed_kernel_sound; eauto.
Qed.

(* Exact public tail: source recognition is not a compiler theorem. *)
Local Open Scope string_scope.
Definition acceptance_tail_source : list string := [
  "    return Acceptance{context, proposition};";
  "} catch (const SubstitutionOverflow&) {";
  "    return reject(RejectionKind::MalformedProofTerm, ""substitution index or binder depth overflows"");";
  "} catch (const InvalidBoxAccess&) {";
  "    return reject(RejectionKind::MalformedProofTerm, ""empty recursive kernel value"");";
  "}"
].
Definition acceptance_constructor_source : list string := [
  "    explicit Acceptance(const Context& context, Proposition proposition) : proposition_(std::move(proposition)), revision_(context.revision_) {}"
].
Definition recognize_acceptance_tail src constructor :=
  lines_eqb src acceptance_tail_source && lines_eqb constructor acceptance_constructor_source.
Theorem acceptance_source_exact : forall src constructor,
  recognize_acceptance_tail src constructor = true ->
  src = acceptance_tail_source /\ constructor = acceptance_constructor_source.
Proof.
  intros src constructor E. unfold recognize_acceptance_tail in E.
  apply andb_true_iff in E as [A B]. split; now apply lines_eqb_exact.
Qed.
