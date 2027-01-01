(* The answer seen by the caller, at the caller's own depth. A caller
   that finishes on a store cannot have got past a callee that halted.
   This recovers the inner return or unwind from the OUTER run. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxTokens NativeCxxCallPoints
  NativeKernelObjects NativeKernelEncoding NativeKernelProgram KernelEntry NativeObligations
  NativeKernelReachedTokens NativeKernelCallPoints NativeKernelLent NativeKernelLentCalls
  NativeKernelLentDefine NativeKernelLentCallers NativeUnrLentMachine NativeUnrRevisionHistory
  NativeUnrContextPlace NativeUnrLocation NativeKernelCapabilityMembers NativeUnrStaleAcceptance
  NativeUnrRepeatedPublication.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Caller.
Variable E : platform.
Variable N : names.
Variable global : String.string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variable functions : positive -> option func.
Variable outside : nat -> positive -> list rv -> exec rv.
Local Abbreviation run := (caller_at E N global layout T functions outside).
Local Abbreviation higher := (caller_above E N global layout T functions outside).

Section ImportedTokens.
Context {basis : token_basis}.
Hypothesis Free : tables_covered N global layout.
Hypothesis Keeps : forall m, keep_tokens (outside m).

Lemma reserved_prefix : forall k above i args d s j bs e t,
  initial_tokens basis <= next s -> reached s -> Forall (passes_below (next s)) args ->
  makes_call (fun call => higher k call above i args d s) (run k) j bs e t ->
  reached t /\ next s <= next t /\
  (forall o u, run (above + k) i args d s = Some o -> ends_on o u ->
    (reached u /\ @later no_imports s u) /\
    forall v, o = Returned u v -> @rv_under no_imports (next u) v) /\
  ((exists h, run k j bs e t = halted h /\ run (above + k) i args d s = halted h) \/
   exists reply after, run k j bs e t = Some reply /\ ends_on reply after /\
     reached after /\ @later no_imports t after).
Proof.
  intros k above i args d s j bs e t Bound R A Call.
  pose proof (proj2 (arguments_at_clock _ _ Bound) (proj1 (passed_under _ _) A)) as Given.
  destruct (reserved_call E N global layout T functions outside Free Keeps
    _ _ _ _ _ _ _ _ _ _ Bound R A Call) as [[[Rt Time] Args] Halt].
  pose proof (caller_keeps E N global layout T functions outside Free Keeps k) as Safe.
  split; [exact Rt|]. split; [exact Time|]. split.
  { intros o u Done End.
    exact (resumes_from _ _ _ _ _ _ _ Bound (caller_keeps E N global layout T functions outside Free Keeps _)
      R Given Done End). }
  assert (Stopped : forall h, run k j bs e t = halted h -> run (above + k) i args d s = halted h).
  { intros h Stop.
    pose proof (runs_alike _ rv (next s) _
      (caller_only_calls E N global layout T functions outside Free Keeps _ k
        (stores_at_clock _ Bound) above i args _ Given)
      (run k) Safe (answering (run k) j bs e t (halted h)) d s) as Same.
    assert (Agree : forall b rs m z, answering (run k) j bs e t (halted h) b rs m z = run k b rs m z).
    { intros b rs m z. unfold answering. destruct (is_call _ _ _ _ _ _ _ _) eqn:Test; [|reflexivity].
      apply is_call_iff in Test as (-> & -> & -> & ->). exact (eq_sym Stop). }
    specialize (Same (fun b rs m z _ _ => Agree b rs m z) (le_n _) (conj R (le_n _))).
    cbv beta in Same. now rewrite (Halt h), caller_above_level in Same. }
  destruct (run k j bs e t) as [[a r|a x| |]|] eqn:Reply.
  - right. exists (Returned a r), a. split; [reflexivity|]. split; [reflexivity|].
    exact (proj1 (resumes_from _ _ _ _ _ _ _ (Nat.le_trans _ _ _ Bound Time) Safe Rt Args Reply eq_refl)).
  - right. exists (Raised a x), a. split; [reflexivity|]. split; [reflexivity|].
    exact (proj1 (resumes_from _ _ _ _ _ _ _ (Nat.le_trans _ _ _ Bound Time) Safe Rt Args Reply eq_refl)).
  - left. exists HaltUndefined. split; [reflexivity|exact (Stopped HaltUndefined eq_refl)].
  - left. exists HaltTerminated. split; [reflexivity|exact (Stopped HaltTerminated eq_refl)].
  - left. exists HaltDeep. split; [reflexivity|exact (Stopped HaltDeep eq_refl)].
Qed.

Lemma reserved_answer : forall k above i args d s j bs e t o u,
  initial_tokens basis <= next s -> reached s -> Forall (passes_below (next s)) args ->
  makes_call (fun call => higher k call above i args d s) (run k) j bs e t ->
  run (above + k) i args d s = Some o -> ends_on o u ->
  reached u /\ @later no_imports s u /\ reached t /\ next s <= next t /\
  exists reply after, run k j bs e t = Some reply /\ ends_on reply after /\
    reached after /\ @later no_imports t after.
Proof.
  intros k above i args d s j bs e t o u Bound R A Call Done End.
  destruct (reserved_prefix _ _ _ _ _ _ _ _ _ _ Bound R A Call)
    as (Rt & Time & Outer & [(h & _ & Stop)|Answer]).
  - rewrite Done in Stop. destruct h, o; try discriminate; contradiction.
  - destruct (Outer o u Done End) as [[Ru Later] _].
    exact (conj Ru (conj Later (conj Rt (conj Time Answer)))).
Qed.
End ImportedTokens.

Hypothesis Free : token_free N global layout.
Hypothesis Keeps : forall m, keep_tokens (outside m).

Theorem nested_answer : forall k above i args d s j bs e t o u,
  reached s -> Forall (passes_below (next s)) args ->
  makes_call (fun call => higher k call above i args d s) (run k) j bs e t ->
  run (above + k) i args d s = Some o -> ends_on o u ->
  reached u /\ later s u /\ reached t /\ next s <= next t /\
  exists reply after, run k j bs e t = Some reply /\ ends_on reply after /\
    reached after /\ later t after.
Proof.
  intros k above i args d s j bs e t o u.
  exact (@reserved_answer no_imports Free Keeps k above i args d s j bs e t o u (Nat.le_0_l _)).
Qed.
End Caller.

(* The outer program and the inner call need not run at the same
   depth. No run at a second depth, or choice of a second outcome,
   is required of the caller. *)
Lemma reply_outcome : forall beyond x g f k e reply,
  reached (store_before x) -> lendable x g f -> f <> F_revision ->
  lent_kernel beyond (host x) k define_point [RLoc (reached_by x g); definition_argument x] e
    (store_before x) = Some reply ->
  define_result beyond x g f reply /\ exists t, ends_on reply t /\ revision_exit x g t.
Proof.
  intros beyond [E low depth s b path cs rev id name Ps Result body arg] g f k e reply R H Name Answer.
  set (y := Extension E low e s b path cs rev id name Ps Result body arg).
  change (lent_define beyond y g k = Some reply) in Answer.
  assert (Good : define_result beyond y g f reply).
  { unfold define_result.
    destruct (lent_or_plain beyond y g f Name) as [L|(P & -> & Plain)].
    - unfold is_loan in L. rewrite L.
      pose proof (lent_define_refines beyond y g f k H L) as W. now rewrite Answer in W.
    - destruct (Plain H) as [Ready Eq]. rewrite Eq in Answer.
      assert (g = None) by (unfold reached_by, context_place in P; congruence). subst g.
      exact (plain_ends y k reply Ready Answer). }
  split; [exact Good|].
  assert (Ends : exists t, ends_on reply t).
  { unfold define_result in Good. destruct (is_lent _ _), reply; try contradiction Good;
      eexists; reflexivity. }
  destruct Ends as [t End]. exists t. split; [exact End|].
  exact (defined_history beyond y g f k reply t R H Name Answer End).
Qed.

Lemma reply_at_depth : forall beyond x g f k e reply t,
  reached (store_before x) -> lendable x g f -> f <> F_revision ->
  lent_kernel beyond (host x) k define_point [RLoc (reached_by x g); definition_argument x] e
    (store_before x) = Some reply -> ends_on reply t ->
  define_result beyond x g f reply /\ revision_exit x g t.
Proof.
  intros beyond x g f k e reply t R H Name Answer End.
  destruct (reply_outcome _ _ _ _ _ _ _ R H Name Answer) as [W (u & Done & History)].
  destruct reply; try contradiction End; cbn [ends_on] in End, Done; subst u t; now split.
Qed.

Definition issued beyond x g f t :=
  (is_loan x g f -> committed beyond x g f t) /\
  exists d h token,
    fetch (memory t) (reached_by x g) =
      Some (under h (enc_context (context_definitions x ++ [d]) (Some token))) /\
    denoted x d /\ fresh_for_history (store_before x) t token /\
    forall old p v r valid, reached old -> next old <= next (store_before x) ->
      fetch (memory old) p = Some (acceptance_object v r valid) -> refuses_match token r.

Lemma installed_issued : forall beyond x g f t, state_under t ->
  (is_loan x g f -> committed beyond x g f t) -> installed x g f t -> issued beyond x g f t.
Proof.
  intros beyond x g f t Bound Kept (d & token & h & M & D & _ & _ & _ & F & Lo).
  split; [exact Kept|].
  pose proof (under_interval (store_before x) _ _ _ _ _ Bound F Lo) as Fresh.
  exists d, h, token. split; [exact F|]. split; [exact D|]. split; [exact Fresh|].
  intros old p v r valid. exact (prior_acceptance_refused _ _ _ old p v r valid Fresh).
Qed.

Lemma commit_issued : forall beyond x g f t, past_names kernel_names beyond ->
  lendable x g f -> f <> F_revision -> revision_exit x g t ->
  define_result beyond x g f (Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit))) ->
  issued beyond x g f t.
Proof.
  intros beyond x g f t Past H Name History W.
  assert (Kept : is_loan x g f -> committed beyond x g f t).
  { intro L. apply commit_in_place; try assumption.
    unfold is_loan in L. unfold define_result in W. now rewrite L in W. }
  exact (installed_issued _ _ _ _ _ (proj1 (NativeKernelTokens.tokens_below_under _)
    (reached_below _ (proj1 History))) Kept (installed_reply _ _ _ _ _ H Name W)).
Qed.

(* The dispatch is either the ordinary kernel for a direct object,
   or the caller adapter for any location. The function number
   resolves to the external entry when the local lookup misses. *)
Theorem nested_definition : forall beyond x g f N global layout T functions outside
    above i args d s k e o u,
  past_names kernel_names beyond ->
  (outside = lent_kernel beyond (host x) \/
    (g = None /\ f = F_definitions /\ outside = kernel_at (host x))) ->
  functions define_point = None -> tables_at (next s) N global layout ->
  reached s -> Forall (passes_below (next s)) args ->
  let run := caller_at (host x) N global layout T functions outside in
  let bs := [RLoc (reached_by x g); definition_argument x] in
  makes_call (fun call => caller_above (host x) N global layout T functions outside
    (S k) call above i args d s) (run (S k)) define_point bs e (store_before x) ->
  run (above + S k) i args d s = Some o -> ends_on o u ->
  lendable x g f -> f <> F_revision ->
  reached u /\ later s u /\ reached (store_before x) /\ next s <= next (store_before x) /\
  exists reply t, outside k define_point bs e (store_before x) = Some reply /\
    ends_on reply t /\ later (store_before x) t /\ define_result beyond x g f reply /\ revision_exit x g t /\
    (reply = Returned t (RVal (VExp RUnit (RClass C_CoreError) true VUnit)) ->
      issued beyond x g f t /\ publication_history x g t).
Proof.
  intros beyond x g f N global layout T functions outside above i args d s k e o u
    Past Route External Free R A run bs Call Done End H Name.
  assert (Safe : forall m, @keep_tokens (Reserved (next s)) (outside m)).
  { destruct Route as [->|(_ & _ & ->)]; [apply lent_kernel_keeps|apply kernel_keeps]. }
  destruct (@reserved_answer _ _ _ _ _ _ _ (Reserved (next s)) Free Safe
    _ _ _ _ _ _ _ _ _ _ _ _ (le_n _) R A Call Done End)
    as (Ru & Outer & Rx & Time & reply & t & Answer & Ended & _ & Inner).
  split; [exact Ru|]. split; [exact Outer|]. split; [exact Rx|]. split; [exact Time|].
  change (match functions define_point with
    | Some fn => run_function N global layout (host x) T (run k) fn bs
    | None => outside k define_point bs end e (store_before x) = Some reply) in Answer.
  rewrite External in Answer.
  exists reply, t. split; [exact Answer|]. split; [exact Ended|]. split; [exact Inner|].
  assert (Actual : lent_kernel beyond (host x) k define_point bs e (store_before x) = Some reply).
  { unfold bs in *. destruct Route as [->|(-> & -> & ->)]; [exact Answer|].
    unfold lent_kernel. rewrite (plain_define_is x _ beyond e H). exact Answer. }
  destruct (reply_at_depth beyond x g f k e reply t Rx H Name Actual Ended) as [W History].
  split; [exact W|]. split; [exact History|]. intros ->.
  split; [exact (commit_issued _ _ _ _ _ Past H Name History W)|].
  exact (installed_history _ _ _ _ Rx H (installed_reply _ _ _ _ _ H Name W) History).
Qed.
