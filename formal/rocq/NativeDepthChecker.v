(* Native check_under and validate_proposition use an inclusive uint32 depth
   guard. Model that guard independently of evaluator fuel, while sharing
   the same rule dispatcher and checked primitives with NativeCheckerFrames.
   Refusal preserves normal frame cleanup; exhausting evaluator fuel does
   not stand for a C++ result. This is a represented source-control model,
   not a proof of arbitrary C++ source execution or of the compiler. *)
From Stdlib Require Import List Bool Arith ZArith Lia String.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize
  KernelFuel NativeBudget NativeExecution NativeContainers NativeCheckerFrames
  NativeControlExecution NativeConfiguredCheck NativeFrameSafety NativeValidatorSource
  NativePublicSource NativeBoxSource.
Import ListNotations.
Local Open Scope nat_scope.

Section DepthExecution.
Variable sig : nat -> option (list ty * ty).
Variable limit : nat.
Variable normal : term -> option term.
Variable arith_accept : list ty -> list prop -> prop -> certificate -> bool.
Variable m facts : nat.
Variable pol : frame_policy.

Fixpoint depth_under (fuel depth : nat) (P : prop) (e : evid certificate) {struct fuel} : frame_action :=
  if depth <=? limit then
    match fuel with
    | O => frame_exhausted
    | S k => frame_dispatch sig limit normal arith_accept m facts pol
        (validator_at sig limit pol (S depth)) (depth_under k (S depth)) P e
    end
  else frame_const false.

Lemma depth_under_refused : forall fuel depth P e s,
  limit < depth -> depth_under fuel depth P e s = Some (Returned s false).
Proof.
  intros fuel depth P e s H. apply Nat.leb_gt in H.
  destruct fuel; cbn [depth_under]; now rewrite H.
Qed.
Lemma depth_under_exhausted : forall depth P e s,
  depth <= limit -> depth_under 0 depth P e s = None.
Proof. intros. cbn [depth_under]. apply Nat.leb_le in H. now rewrite H. Qed.
Lemma depth_under_contract : forall fuel depth P e,
  frame_contract (depth_under fuel depth P e)
    (fun L H => execute_under sig normal arith_accept m facts fuel L H P e).
Proof.
  induction fuel as [|k IH]; intros depth P e; cbn [depth_under].
  - destruct (depth <=? limit); [apply frame_exhausted_contract|].
    eapply frame_contract_ext; [apply frame_const_contract|intros L H E; discriminate].
  - destruct (depth <=? limit).
    + apply frame_dispatch_contract.
      * intros Q. unfold validator_at. apply validator_run_contract.
      * intros Q proof. apply IH.
    + eapply frame_contract_ext; [apply frame_const_contract|intros L H E; discriminate].
Qed.
Theorem depth_under_safe : frame_policy_valid pol -> forall fuel depth P e,
  frame_safe (depth_under fuel depth P e).
Proof.
  intros Policy fuel. induction fuel as [|k IH]; intros depth P e; cbn [depth_under];
    destruct (depth <=? limit); try apply safe_frame_const.
  - apply safe_frame_exhausted.
  - apply safe_frame_dispatch; [exact Policy| |].
    + intros Q. unfold validator_at. apply validator_run_safe; exact Policy.
    + intros Q proof. apply IH.
Qed.
Definition depth_public fuel P e : option (outcome checker_stacks bool) :=
  frame_then (validator_at sig limit pol 0 P) (depth_under fuel 0 P e) empty_frames.
Theorem depth_public_refines : forall fuel P e after,
  depth_public fuel P e = Some (Returned after true) ->
  execute_public sig normal arith_accept m facts fuel P e = true /\
  frames_wf after /\ local_values after = [] /\ assumption_values after = [].
Proof.
  intros fuel P e after E.
  assert (C : frame_contract
    (frame_then (validator_at sig limit pol 0 P) (depth_under fuel 0 P e))
    (fun L H => valid sig (rev L) P && execute_under sig normal arith_accept m facts fuel L H P e)).
  { apply frame_then_contract; [unfold validator_at; apply validator_run_contract|apply depth_under_contract]. }
  destruct (C _ _ _ empty_frames_wf E) as [W [[L H] OK]].
  split; [exact (OK eq_refl)|]. split; [exact W|]. split; symmetry; assumption.
Qed.
Theorem depth_public_safe : frame_policy_valid pol -> forall fuel P e,
  safe_frame_result empty_frames (depth_public fuel P e).
Proof.
  intros Policy fuel P e. unfold depth_public.
  apply safe_frame_then; [unfold validator_at; apply validator_run_safe|apply depth_under_safe|apply empty_frames_wf]; exact Policy.
Qed.
Theorem depth_public_no_undefined : forall fuel P e,
  frame_policy_valid pol -> depth_public fuel P e <> Some Undefined.
Proof.
  intros fuel P e Policy E. pose proof (depth_public_safe Policy fuel P e) as S. now rewrite E in S.
Qed.
End DepthExecution.

Definition configured_depth_check C L system_allowed pol P e : option (outcome checker_stacks bool) :=
  if configured_depth_admitted L then
    depth_public (c_sig C) (configured_depth L) (configured_normal C L)
      (configured_arithmetic C L system_allowed) (configured_index L) (configured_facts L)
      pol (configured_proof_fuel L) P e
  else Some (Returned empty_frames false).
Theorem configured_depth_check_refines : forall C L system_allowed pol P e after,
  (0 <= configured_steps L <= uint64_max)%Z ->
  configured_depth_check C L system_allowed pol P e = Some (Returned after true) ->
  kernel_check_at_normal C (S (configured_depth L)) (configured_linear_fuel L) check_certificate P e = true /\
  frames_wf after /\ local_values after = [] /\ assumption_values after = [].
Proof.
  intros C L system_allowed pol P e after B E. unfold configured_depth_check in E.
  destruct (configured_depth_admitted L); [|discriminate].
  apply depth_public_refines in E as [R Rest]. split; [|exact Rest].
  unfold kernel_check_at_normal, kernel_check_with_fuels.
  eapply execute_public_refines_with_normal; [| |exact R].
  - intros t r H. symmetry. eapply configured_normal_exact; [exact B|exact H].
  - intros G Fs Q k H. eapply configured_arithmetic_exact; [exact B|exact H].
Qed.
Theorem configured_depth_check_sound : forall (C : context) (M : model C) L system_allowed pol P e after,
  (0 <= configured_steps L <= uint64_max)%Z ->
  configured_depth_check C L system_allowed pol P e = Some (Returned after true) ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M L system_allowed pol P e after B E.
  destruct (configured_depth_check_refines C L system_allowed pol P e after B E) as [K _].
  eapply kernel_check_at_normal_sound; [exact check_certificate_sound|exact K].
Qed.
Theorem configured_depth_check_safe : forall C L system_allowed pol P e,
  frame_policy_valid pol -> safe_frame_result empty_frames (configured_depth_check C L system_allowed pol P e).
Proof.
  intros C L system_allowed pol P e Policy. unfold configured_depth_check.
  destruct (configured_depth_admitted L); [apply depth_public_safe; exact Policy|].
  simpl. split; [apply empty_frames_wf|split; reflexivity].
Qed.
Theorem configured_depth_check_no_undefined : forall C L system_allowed pol P e,
  frame_policy_valid pol -> configured_depth_check C L system_allowed pol P e <> Some Undefined.
Proof.
  intros C L system_allowed pol P e Policy E.
  pose proof (configured_depth_check_safe C L system_allowed pol P e Policy) as S. now rewrite E in S.
Qed.
Theorem configured_depth_check_invalid_limit : forall C L system_allowed pol P e,
  (uint32_max <= Z.of_nat (configured_depth L))%Z ->
  configured_depth_check C L system_allowed pol P e = Some (Returned empty_frames false).
Proof.
  intros C L system_allowed pol P e B. unfold configured_depth_check,configured_depth_admitted.
  apply Z.ltb_ge in B. now rewrite B.
Qed.

(* Full body admission. No selector-only path remains. *)
From CppL Require Import NativeCheckerGrammar.
Definition compile_checker_dispatch src :=
  match compile_checker_program src with Some _ => true | None => false end.
Theorem compile_checker_dispatch_exact : forall src,
  compile_checker_dispatch src = true <->
  normalize_checker_source src = render_checker_grammar checker_grammar.
Proof.
  intros src; split.
  - unfold compile_checker_dispatch. destruct (compile_checker_program src) as [code|] eqn:C; [|discriminate].
    intros _. apply compiled_checker_exact in C as [_ E]. exact E.
  - intros E. unfold compile_checker_dispatch. now rewrite (checker_grammar_complete src E).
Qed.

Inductive source_depth_result :=
| DepthSyntaxRefused
| DepthExecuted : option (outcome checker_stacks bool) -> source_depth_result.
Definition execute_depth_source public_src validator_src checker_src C L system_allowed pol P e :=
  match compile_public_source public_src with
  | None => DepthSyntaxRefused
  | Some _ => if compile_validator validator_src && compile_checker_dispatch checker_src then
      DepthExecuted (configured_depth_check C L system_allowed pol P e)
    else DepthSyntaxRefused
  end.
Theorem execute_depth_source_exact : forall public_src validator_src checker_src C L system_allowed pol P e result,
  execute_depth_source public_src validator_src checker_src C L system_allowed pol P e = DepthExecuted result ->
  validator_src = validator_source /\ normalize_checker_source checker_src = render_checker_grammar checker_grammar /\
  result = configured_depth_check C L system_allowed pol P e.
Proof.
  intros. unfold execute_depth_source in H.
  destruct (compile_public_source public_src); [|discriminate].
  destruct (compile_validator validator_src && compile_checker_dispatch checker_src) eqn:B; [|discriminate].
  inversion H; subst. apply andb_true_iff in B as [V D].
  apply compile_validator_exact in V. apply compile_checker_dispatch_exact in D. auto.
Qed.
Theorem execute_depth_source_no_undefined : forall public_src validator_src checker_src C L system_allowed pol P e,
  frame_policy_valid pol ->
  execute_depth_source public_src validator_src checker_src C L system_allowed pol P e <> DepthExecuted (Some Undefined).
Proof.
  intros public_src validator_src checker_src C L system_allowed pol P e Policy E.
  apply execute_depth_source_exact in E as [_ [_ E]].
  eapply configured_depth_check_no_undefined; [exact Policy|symmetry; exact E].
Qed.
Theorem execute_depth_source_sound : forall public_src validator_src checker_src (C : context) (M : model C)
  L system_allowed pol P e after,
  (0 <= configured_steps L <= uint64_max)%Z ->
  execute_depth_source public_src validator_src checker_src C L system_allowed pol P e = DepthExecuted (Some (Returned after true)) ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros public_src validator_src checker_src C M L system_allowed pol P e after B E.
  apply execute_depth_source_exact in E as [_ [_ E]].
  eapply configured_depth_check_sound; [exact B|symmetry; exact E].
Qed.

(* One proof step may itself validate a restated proposition. At native
   depth zero the restatement is refused normally, not as evaluator fuel
   exhaustion. Conversely zero model fuel at an allowed depth is None. *)
Definition depth_fixture_sig : nat -> option (list ty * ty) := fun _ => None.
Definition depth_fixture_normal : term -> option term := fun t => Some t.
Definition depth_fixture_arithmetic : list ty -> list prop -> prop -> certificate -> bool := fun _ _ _ _ => false.
Example native_depth_guard_is_normal_refusal :
  depth_under depth_fixture_sig 0 depth_fixture_normal depth_fixture_arithmetic 16 4 exact_growth
    0 1 PFalse ERefl empty_frames = Some (Returned empty_frames false).
Proof. reflexivity. Qed.
Example model_depth_fuel_exhaustion_is_not_refusal :
  depth_under depth_fixture_sig 0 depth_fixture_normal depth_fixture_arithmetic 16 4 exact_growth
    0 0 PFalse ERefl empty_frames = None.
Proof. reflexivity. Qed.
Example malformed_elimination_validates_before_rejecting :
  depth_under depth_fixture_sig 0 depth_fixture_normal depth_fixture_arithmetic 16 4 exact_growth
    1 0 PFalse (EAllE PFalse ERefl (Var 0)) empty_frames = Some (Returned empty_frames false).
Proof. reflexivity. Qed.

(* The refinement theorems constrain accepted runs only, so a dispatcher that
   refused every natural induction would still satisfy them. These runs fix
   the verdicts: acceptance with the exact guard, also after another premise
   and under a later binder, and refusal of everything else. *)
Definition depth_fixture_accepts index P e :=
  match depth_under depth_fixture_sig 8 depth_fixture_normal depth_fixture_arithmetic index 4 exact_growth
    16 0 P e empty_frames with Some (Returned _ ok) => Some ok | _ => None end.
Definition natural_fixture_body i := PEq z_ty (Var i) (Var i).
Definition natural_fixture_step premise : evid certificate := EAllI z_ty (EImpI nat_guard (EImpI premise ERefl)).
Example native_guarded_natural_accepted : depth_fixture_accepts 16
  (PAll z_ty (PImp nat_guard (natural_fixture_body 0)))
  (EInd z_ty ERefl (natural_fixture_step (natural_fixture_body 0))) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example native_guard_after_premise_accepted : depth_fixture_accepts 16
  (PAll z_ty (PImp PFalse (PImp nat_guard PFalse)))
  (EInd z_ty (EImpI PFalse (EHyp 0)) (EAllI z_ty (EImpI nat_guard (EImpI (PImp PFalse PFalse)
    (EImpI PFalse (EHyp 0)))))) = Some true.
Proof. vm_compute. reflexivity. Qed.
Definition later_guard_goal := PAll z_ty (PAll z_ty (PImp (nat_guard_at 1) (natural_fixture_body 0))).
Definition later_guard_evidence : evid certificate := EInd z_ty (EAllI z_ty ERefl)
  (EAllI z_ty (EImpI nat_guard (EImpI (PAll z_ty (natural_fixture_body 0)) (EAllI z_ty ERefl)))).
Example native_guard_under_binder_accepted : depth_fixture_accepts 16 later_guard_goal later_guard_evidence = Some true.
Proof. vm_compute. reflexivity. Qed.
(* The exhausted index is std::nullopt in the source: a refusal that returns
   normally, not a SubstitutionOverflow. *)
Example native_guard_index_exhaustion_refused : depth_fixture_accepts 1 later_guard_goal later_guard_evidence = Some false.
Proof. vm_compute. reflexivity. Qed.
Example native_unguarded_integer_refused : depth_fixture_accepts 16
  (PAll z_ty (natural_fixture_body 0)) (EInd z_ty ERefl (natural_fixture_step (natural_fixture_body 0))) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example native_foreign_guard_refused : depth_fixture_accepts 16
  (PAll z_ty (PAll z_ty (PImp nat_guard (natural_fixture_body 0)))) later_guard_evidence = Some false.
Proof. vm_compute. reflexivity. Qed.
Example native_signed_induction_refused : depth_fixture_accepts 16
  (PAll (TInt 8 true) (PImp nat_guard (natural_fixture_body 0)))
  (EInd (TInt 8 true) ERefl (natural_fixture_step (natural_fixture_body 0))) = Some false.
Proof. vm_compute. reflexivity. Qed.
