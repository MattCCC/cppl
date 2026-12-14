(* Join the explicit native-depth dispatcher (also used by replay) with the
   caller's live objects, the public return copy and local-scope retirement.
   All the component operations are reused; the source entry does not run
   the legacy fuel-only public checker. The resulting theorem still concerns
   the represented execution, not arbitrary native machine traces. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Semantics Checker Certificate Linear KernelFuel
  NativeBudget NativeExecution NativeCheckerFrames NativeConfiguredCheck
  NativeDepthChecker NativeFrameSafety NativeFrameAllocation NativeAllocatorBridge
  NativeAcceptance NativeRecursiveLifetime NativeRecursiveValue NativeLayoutInjectivity
  NativePublicSource NativePublicLifecycle NativeValidatorSource NativeContainers.
Import ListNotations.
Local Open Scope nat_scope.

Definition depth_owned_scope C L allowed policy budget h goal evidence P e :
  acceptance_result * option checker_stacks :=
  if configured_depth_admitted L then
    if live_matches h goal (prop_layout P) && live_matches h evidence (evid_layout e) then
      public_scope_finish budget goal h (configured_depth_check C L allowed policy P e)
    else (Some Undefined,None)
  else (Some (Returned h None),None).

Theorem depth_owned_scope_acceptance : forall C L allowed policy budget h goal evidence P e after copy retired,
  depth_owned_scope C L allowed policy budget h goal evidence P e = (Some (Returned after (Some copy)),Some retired) ->
  read_live_tree h goal = Some (prop_layout P) /\ read_live_tree h evidence = Some (evid_layout e) /\
  (exists frames, configured_depth_check C L allowed policy P e = Some (Returned frames true)) /\
  checked_recursive_copy budget goal h = Returned after copy /\
  frames_wf retired /\ local_values retired = [] /\ assumption_values retired = [] /\
  vector_capacity (frame_locals retired) = 0 /\ vector_capacity (frame_assumptions retired) = 0.
Proof.
  intros C L allowed policy budget h goal evidence P e after copy retired E.
  unfold depth_owned_scope in E. destruct (configured_depth_admitted L); [|discriminate].
  destruct (live_matches h goal (prop_layout P) && live_matches h evidence (evid_layout e)) eqn:B; [|discriminate].
  apply andb_true_iff in B as [G V]. apply live_matches_exact in G,V.
  pose proof (f_equal fst E) as Pub. change (publish_acceptance budget goal h (configured_depth_check C L allowed policy P e) = Some (Returned after (Some copy))) in Pub.
  apply publication_requires_success in Pub as [frames [Run Copy]].
  pose proof (f_equal snd E) as Release. apply public_scope_finish_release in Release.
  split; [exact G|]. split; [exact V|]. split; [exists frames; exact Run|]. split; [exact Copy|exact Release].
Qed.
Theorem depth_owned_scope_refines : forall C L allowed policy budget h goal evidence P e after copy retired,
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf h ->
  depth_owned_scope C L allowed policy budget h goal evidence P e = (Some (Returned after (Some copy)),Some retired) ->
  kernel_check_at_normal C (S (configured_depth L)) (configured_linear_fuel L) check_certificate P e = true /\
  recursive_heap_wf after /\ read_live_tree after copy = Some (prop_layout P) /\
  read_live_tree after goal = Some (prop_layout P) /\ read_live_tree after evidence = Some (evid_layout e) /\
  trees_disjoint goal copy /\ trees_disjoint evidence copy.
Proof.
  intros C L allowed policy budget h goal evidence P e after copy retired B W E.
  apply depth_owned_scope_acceptance in E as [G [V [[frames F] [R _]]]].
  apply live_read_exact in G as [GR GS]. apply live_read_exact in V as [VR VS].
  pose proof (configured_depth_check_refines C L allowed policy P e frames B F) as [K _].
  pose proof (published_copy_preserves_root h goal budget after copy evidence W VR R) as [VR' DV].
  rewrite checked_copy_live_equivalence in R by exact GR.
  destruct (recursive_copy_success h goal budget after copy W GR R) as [W' [GR' [CR [DG CS]]]].
  split; [exact K|]. split; [exact W'|].
  split; [apply live_read_exact; split; [exact CR|now rewrite CS, GS]|].
  split; [apply live_read_exact; auto|].
  split; [apply live_read_exact; auto|auto].
Qed.
Theorem depth_owned_scope_no_undefined : forall C L allowed policy budget h goal evidence P e,
  frame_policy_valid policy -> read_live_tree h goal = Some (prop_layout P) ->
  read_live_tree h evidence = Some (evid_layout e) ->
  fst (depth_owned_scope C L allowed policy budget h goal evidence P e) <> Some Undefined.
Proof.
  intros C L allowed policy budget h goal evidence P e Policy G V.
  unfold depth_owned_scope. destruct (configured_depth_admitted L); [|discriminate].
  apply live_matches_exact in G,V. rewrite G,V. simpl.
  apply live_matches_exact in G. eapply publish_acceptance_defined; [exact G|].
  apply configured_depth_check_no_undefined; exact Policy.
Qed.
Theorem depth_owned_scope_sound : forall (C : context) (M : model C) L allowed policy budget h goal evidence P e after copy retired accepted,
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf h ->
  depth_owned_scope C L allowed policy budget h goal evidence P e = (Some (Returned after (Some copy)),Some retired) ->
  read_live_tree after copy = Some (prop_layout accepted) ->
  accepted = P /\ holds (m_carrier C M) (m_interp C M) [] accepted.
Proof.
  intros C M L allowed policy budget h goal evidence P e after copy retired accepted B W E A.
  pose proof (depth_owned_scope_refines C L allowed policy budget h goal evidence P e after copy retired B W E) as [K [_ [R _]]].
  assert (Equal : accepted = P) by (apply prop_layout_injective; congruence).
  split; [exact Equal|]. subst accepted. eapply kernel_check_at_normal_sound; [exact check_certificate_sound|exact K].
Qed.

Inductive scoped_depth_source_result :=
| ScopeSyntaxRefused
| ScopeExecuted : acceptance_result * option checker_stacks -> scoped_depth_source_result.
Definition execute_scoped_depth_source public_src validator_src checker_src C L allowed policy budget h goal evidence P e :=
  match compile_public_source public_src with
  | None => ScopeSyntaxRefused
  | Some _ => if compile_validator validator_src && compile_checker_dispatch checker_src then
      ScopeExecuted (depth_owned_scope C L allowed policy budget h goal evidence P e)
    else ScopeSyntaxRefused end.
Theorem scoped_depth_source_exact : forall ps vs cs C L allowed policy budget h goal evidence P e result,
  execute_scoped_depth_source ps vs cs C L allowed policy budget h goal evidence P e = ScopeExecuted result ->
  result = depth_owned_scope C L allowed policy budget h goal evidence P e.
Proof.
  intros. unfold execute_scoped_depth_source in H. destruct (compile_public_source ps); [|discriminate].
  destruct (compile_validator vs && compile_checker_dispatch cs); congruence.
Qed.
Theorem scoped_depth_source_sound : forall ps vs cs (C : context) (M : model C) L allowed local_abi assumption_abi budget h goal evidence P e after copy retired accepted,
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf h ->
  execute_scoped_depth_source ps vs cs C L allowed (abi_frame_policy local_abi assumption_abi) budget h goal evidence P e =
    ScopeExecuted (Some (Returned after (Some copy)),Some retired) ->
  read_live_tree after copy = Some (prop_layout accepted) ->
  accepted = P /\ holds (m_carrier C M) (m_interp C M) [] accepted.
Proof.
  intros. apply scoped_depth_source_exact in H1. symmetry in H1. eapply depth_owned_scope_sound; eauto.
Qed.
Theorem scoped_depth_source_no_undefined : forall ps vs cs C L allowed local_abi assumption_abi budget h goal evidence P e retired,
  read_live_tree h goal = Some (prop_layout P) -> read_live_tree h evidence = Some (evid_layout e) ->
  execute_scoped_depth_source ps vs cs C L allowed (abi_frame_policy local_abi assumption_abi) budget h goal evidence P e <>
    ScopeExecuted (Some Undefined,retired).
Proof.
  intros ps vs cs C L allowed l a budget h goal evidence P e retired G V E.
  apply scoped_depth_source_exact in E. pose proof (f_equal fst E) as Bad.
  eapply depth_owned_scope_no_undefined; [apply abi_frame_policy_valid|exact G|exact V|symmetry; exact Bad].
Qed.
