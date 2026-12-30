(* The same checked entry on an object with an empty Box or a
   valueless variant. Preserve the priority of a duplicate identifier,
   the caller's generation and any move that initialized the parameter. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic
  NativeKernelObjects NativeKernelProgram NativeKernelEncoding NativeKernelInterface
  NativeKernelDefine NativeKernelDefinitionRefinement NativeKernelDepth NativeObligations
  NativeKernelOpenObjects NativeKernelOpenDefinition NativeKernelOpenDefinitionRefusal
  NativeKernelLent NativeKernelLentPlaces NativeKernelLentDefine NativeKernelReachedTokens
  NativeUnrContexts NativeUnrInPlace NativeUnrRevisionHistory.
From CppL Require NativeCxxHeapLogic NativeKernelSoundness.
Import ListNotations.
Local Open Scope nat_scope.

Lemma argument_only : forall s p f ds r arg d N,
  fetch (memory s) p = Some (under f (enc_context ds r)) ->
  argument_is s (enc_any_definition d) arg -> (forall q, arg = RMove q -> apart q p) ->
  assign false (memory s) p (enc_context ds r) = Some N ->
  forall T, passed N (local_argument (memory s) p f arg) T ->
  fetch T (local_place p) = Some (enc_context ds r) /\
  exists L, passed (memory s) arg L /\ fetch L p = Some (under f (enc_context ds r)) /\
    expose_field (memory s) p f T = Some L.
Proof.
  intros s p f ds r arg d N F Arg Ap A T Pass.
  assert (Swap : exists L, passed (memory s) arg L /\ assign false L p (enc_context ds r) = Some T).
  { destruct arg as [w|q|q]; cbn [local_argument passed] in Pass.
    1,2: subst T; exists (memory s); exact (conj eq_refl A).
    exact (separate_move _ _ _ _ _ _ _ _ F (argument_reads _ _ _ (or_intror Arg)) (Ap q eq_refl) A Pass). }
  destruct Swap as (L & Move & At).
  assert (Stay : fetch L p = Some (under f (enc_context ds r)) /\
      stamp (memory s) (root p) = stamp L (root p)).
  { destruct arg as [w|q|q]; cbn [passed] in Move; try (subst L; exact (conj F eq_refl)).
    split; [|exact (eq_sym (same_stamp _ _ _ _ Move _))].
    rewrite (apart_reads_as_before _ _ _ _ _ Move); [exact F|].
    intro E. destruct (Ap q eq_refl (eq_sym E)) as [X Y]. exact (conj Y X). }
  destruct Stay as [Read S].
  pose proof (proj1 (checked _ _ _ (written_place _ _ _ _ _ Read ltac:(intros; discriminate) At))) as LocalRead.
  split; [exact LocalRead|]. exists L. split; [exact Move|]. split; [exact Read|].
  unfold expose_field. rewrite LocalRead, (exposed _ _ _ _ _ S At). exact (same_write _ _ _ Read).
Qed.

Definition refused_at E s p f ds r arg d (o : outcome state rv) :=
  match o with
  | Returned t _ | Raised t _ =>
      passed (memory s) arg (memory t) /\
      fetch (memory t) p = Some (under f (enc_context ds r)) /\
      next s <= next t /\ (reached s -> reached t) /\
      match o with
      | Returned _ a => gap_answer ds d a
      | Raised _ e => storage_failure e = true /\ failure_of E e
      | _ => False
      end
  | _ => False
  end.

Theorem define_gap_refines : forall beyond E s p f ds r arg d,
  below (next s) (memory s) -> fetch (memory s) p = Some (under f (enc_context ds r)) ->
  f <> F_revision -> argument_is s (enc_any_definition d) arg ->
  (forall q, arg = RMove q -> apart q p) -> fits_index (any_id d) -> walk_definition d = false ->
  let call := define_at beyond (kernel E) p arg in
  exists o, ends call s o /\ (forall depth result, call depth s = Some result -> result = o) /\
    refused_at E s p f ds r arg d o.
Proof.
  intros beyond E s p f ds r arg d B F Name Arg Ap Fits Gap call.
  set (v := enc_context ds r).
  pose proof (kept_renamed v F_definitions f eq_refl Name) as K.
  destruct (NativeKernelDefine.assign_some false _ _ _ v F (context_no_pair _ _ K)) as [c A].
  set (N := update (root p) c (memory s)) in *.
  pose proof (argument_only _ _ _ _ _ _ _ _ F Arg Ap A) as After.
  pose proof (projected_argument _ _ _ _ _ _ _ F K A Arg (any_given_even d) Ap) as LocalRead.
  set (a := local_argument (memory s) p f arg) in *.
  set (entry := kernel E define_point [RLoc (local_place p); a]).
  set (start := State N (next s)).
  destruct (definition_gap_refused E (local_place p) a d ds r N (next s)
    (NativeCxxHeapLogic.below_assign _ _ _ _ _ B A) (argument_passes _ _ _ LocalRead) Fits
    (fun T Pass => proj1 (After T Pass)) Gap) as (inner & [D Run] & Post).
  assert (Eval : forall depth, call depth s =
    option_map (resume beyond (memory s) p f) (entry depth start)).
  { intro depth. unfold call, define_at. rewrite F. fold v. rewrite K.
    change (under F_definitions (under f v)) with v. now rewrite A. }
  exists (resume beyond (memory s) p f inner). split.
  - exists D. intros depth Le. rewrite Eval. unfold entry, start. now rewrite (Run depth Le).
  - split.
    + intros depth result Done. rewrite Eval in Done.
      destruct (entry depth start) as [o|] eqn:Exit; [|discriminate].
      pose proof (kernel_deeper _ _ _ _ depth (Nat.max depth D) _ (Nat.le_max_l _ _) Exit) as Deep.
      rewrite (Run _ (Nat.le_max_r _ _)) in Deep. injection Deep as <-. now injection Done as <-.
    + assert (Keep : forall L n, passed (memory s) arg L -> next s <= n -> reached s -> reached (State L n)).
      { intros L n Move Le R. destruct arg as [w|q|q]; cbn [passed] in Move;
          try exact (proj1 (resume_unchanged s (State L n) R Move Le)).
        exact (proj1 (resume_unchanged _ (State L n)
          (reached_assign s false q VMoved L R ltac:(discriminate) Move) eq_refl Le)). }
      destruct inner as [t res|t e| |]; try contradiction Post;
        destruct Post as (Answer & Le & Pass);
        destruct (proj2 (After _ Pass)) as (L & Moved & Read & Put).
      * destruct (answer_is_error _ _ _ Answer) as [err ->].
        unfold resume, finish_at, NativeKernelGuardDefineEntry.core_refusal. cbn zeta. rewrite Put.
        exact (conj Moved (conj Read (conj Le (conj (Keep _ _ Moved Le) Answer)))).
      * unfold resume, finish_at. rewrite Put.
        exact (conj Moved (conj Read (conj Le (conj (Keep _ _ Moved Le)
          (conj Answer (NativeKernelSoundness.failure_caused _ _ _ _ _ _ _ (Run D (le_n _)) Answer)))))).
Qed.
