From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker Linear LinearCanonical CheckedSubstitution
  NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory
  NativeKernelFactRange NativeKernelFactReplay NativeKernelEvidence NativeKernelChecker NativeKernelCheckLin
  NativeKernelFactEvidence NativeKernelFactSystem NativeKernelLinearSystemMain
  NativeKernelFactLifetime NativeKernelFactConsumption NativeKernelFrameBufferCheck
  NativeKernelFactProjection NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend NativeKernelFactLayout
  NativeKernelFactTeardown NativeKernelFactScope NativeKernelPropositions NativeKernelLogic.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


From CppL Require Import NativeKernelFactFrames NativeKernelFactChecks.

From CppL Require Import NativeKernelCallerStorage NativeKernelFactLoop.

From CppL Require Import NativeKernelCallerSteps.

From CppL Require Import NativeKernelCallerLoop NativeKernelFactBranch.

From CppL Require Import NativeKernelCallerFinish.

Definition scoped_rows E pc pl pa goal pd depth facts cert cap :=
  with_cell (frame None 0 0) (fun local =>
    let a := root local in
    destroying (free_rows E a)
      (source_reserve E propositions a cap ;;
       r <- rows_at E pc pl pa pd depth a facts ;
       finish_at E pc goal pd pl cert a r)).

Theorem run_scoped_rows : forall E, validate_at E -> check_under_at E ->
  arithmetic_with_empty -> refutes_refines ->
  forall ds L G H pc pd pl pa P fs k M a goal facts cert depth,
  proof_state ds L G H pc pd pl pa M a -> fits_evid (NELin fs k) ->
  (Z.of_nat depth < 4294967296)%Z -> prop_fits P -> is_eq_or_false P = true ->
  fetch M goal = Some (enc_of_prop P) -> away (RLoc goal) pl pa ->
  fetch M facts = Some (VVec (RClass C_ArithmeticFact) (fact_rows fs)) -> away (RLoc facts) pl pa ->
  fetch M cert = Some (enc_certificate k) -> away (RLoc cert) pl pa ->
  wp (scoped_rows E pc pl pa goal pd depth facts cert (length fs))
    (framed_post M a pl pa (locals_value G) (premises_value H) (confirmed ds L G H P fs k))
    (disturbed_post M a pl pa linear_exception) (State M a).
Proof.
  intros E Validate Under System Refute ds L G H pc pd pl pa P fs k M a goal facts cert depth
    Start Fit Depth FP Shape ReadG AG ReadF AF ReadK AK.
  pose proof Start as (B & _ & _ & _ & _ & [l Loc] & [h Pre] & _).
  assert (W : word (length fs)).
  { pose proof Fit as [Size _]. unfold word, fits_size in *. lia. }
  unfold scoped_rows. apply wp_cell. cbn [root at_cell]. apply wp_destroying. apply wp_chain.
  eapply wp_mono; [exact (enter_rows E M a _ B W)| |].
  2: { intros [V m] e [Eq [Time Bad]]. cbn [memory next] in Eq, Time. subst V.
       assert (R : row_layout E a None [] 0 M m).
       { constructor; [exact B|exact Time|reflexivity|apply Nat.le_0_l|apply max_frame_nonneg, element_width|constructor]. }
       eapply cleanup_result; [exact R|]. split; [cbn [next]; lia|].
       split; [|now left]. destruct (framed_self _ _ _ _ _ _ _ Loc Pre m) as [u [v Same]].
       eexists _,_,_,_. exact Same. }
  intros [V j] y (d & Eq & Init). cbn [memory next] in Eq, Init. subst V.
  apply wp_chain. eapply wp_mono;
    [exact (caller_rows E Validate Under ds L G H fs k pc pd pl pa M a facts depth d j
      Start Fit Depth AF ReadF Init)| |].
  - intros s r Post. exact (finish_rows System Refute E ds L G H pc pd pl pa P fs k M a goal
      cert s r Start Fit FP Shape ReadG AG ReadK AK Post).
  - intros s e Bad. exact (cleanup_failure _ _ _ _ _ _ _ _ _ _ _ _ Bad).
Qed.

(* Decision projection of check_under's LinearArithmetic arm. The
   alternative, goal, limits, rows and certificate are places in the
   actual parameters. Only the buffer header and its array are fresh.
   As in linear_body, a refusal discards the diagnostic payload. *)
Definition run_linear_at E pc pl pa goal proof limits depth :=
  size <- load (member limits F_max_term_depth) ;
  match size with
  | VInt (KU 32) max_depth =>
    if (Z.of_nat depth <=? max_depth)%Z then
      node <- load (member proof F_node) ;
      match node with
      | VAlt 8 _ =>
        lin <- part (member proof F_node) (PAlt 8) ;
        g <- load (member goal F_node) ;
        if linear_goal_node g then
          let facts := member lin F_facts in
          rows <- load facts ;
          bound <- load (member limits F_max_arithmetic_facts) ;
          match rows, bound with
          | VVec _ xs, VInt (KU 32) max_rows =>
            if (Z.of_nat (length xs) <=? max_rows)%Z then
              scoped_rows E pc pl pa goal (RLoc limits) (S depth) facts
                (member lin F_certificate) (length xs)
            else ret false
          | _, _ => undefined
          end
        else ret false
      | _ => undefined
      end
    else ret false
  | _ => undefined
  end.

Theorem linear_at_caller : forall E, validate_at E -> check_under_at E ->
  arithmetic_with_empty -> refutes_refines ->
  forall ds L G H pc pl pa P fs k M a goal proof limits depth,
  proof_state ds L G H pc (RLoc limits) pl pa M a ->
  fits_evid (NELin fs k) -> prop_fits P ->
  fetch M goal = Some (enc_of_prop P) -> away (RLoc goal) pl pa ->
  fetch M proof = Some (enc_evid (NELin fs k)) -> away (RLoc proof) pl pa ->
  wp (run_linear_at E pc pl pa goal proof limits depth)
    (framed_post M a pl pa (locals_value G) (premises_value H) (confirmed ds L G H P fs k))
    (disturbed_post M a pl pa linear_exception) (State M a).
Proof.
  intros E Validate Under System Refute ds L G H pc pl pa P fs k M a goal proof limits depth
    Start Fit FP ReadG AG ReadP AP.
  pose proof Start as (_ & _ & [_ Lim] & Bound & _ & [l Loc] & [h Pre] & _).
  change (fetch M limits = Some (enc_limits L)) in Lim.
  assert (Rejected : framed_post M a pl pa (locals_value G) (premises_value H)
    (confirmed ds L G H P fs k) (State M a) false).
  { split; [reflexivity|]. split; [exact (framed_self _ _ _ _ _ _ _ Loc Pre a)|intros Bad; discriminate]. }
  unfold run_linear_at. apply wp_chain. eapply wp_load;
    [exact (fetch_member _ _ F_max_term_depth _ (V_index (max_term_depth L)) Lim eq_refl)|reflexivity|].
  cbv beta iota. destruct (Z.leb_spec (Z.of_nat depth) (Z.of_nat (max_term_depth L))) as [Depth|Past];
    [|apply wp_ret; exact Rejected].
  pose proof (fetch_member _ _ F_node _ (enc_evid_node (NELin fs k)) ReadP eq_refl) as Node.
  apply wp_chain. eapply wp_load; [exact Node|reflexivity|]. apply wp_chain.
  eapply (wp_part M _ _ _ (VObj C_LinearArithmetic
    [(F_facts, VVec (RClass C_ArithmeticFact) (fact_rows fs)); (F_certificate, enc_certificate k)]));
    [exact Node|apply extends_refl|reflexivity|].
  intros lin Here Root. change (root lin = root proof) in Root.
  assert (Away : away (RLoc lin) pl pa) by (cbn [away]; rewrite Root; exact AP).
  apply wp_chain. eapply wp_load;
    [exact (fetch_member _ _ F_node _ (enc_prop_node (native_of_prop P)) ReadG eq_refl)
    |destruct P; reflexivity|].
  rewrite linear_goal_test. destruct (is_eq_or_false P) eqn:Shape; [|apply wp_ret; exact Rejected].
  pose proof (fetch_member _ _ F_facts _ (VVec (RClass C_ArithmeticFact) (fact_rows fs)) Here eq_refl) as Rows.
  pose proof (fetch_member _ _ F_certificate _ (enc_certificate k) Here eq_refl) as Cert.
  apply wp_chain. eapply wp_load; [exact Rows|reflexivity|]. apply wp_chain.
  eapply wp_load; [exact (fetch_member _ _ F_max_arithmetic_facts _ (V_index (max_arithmetic_facts L))
    Lim eq_refl)|reflexivity|].
  cbv beta iota. unfold fact_rows. rewrite length_map.
  destruct (Z.leb_spec (Z.of_nat (length fs)) (Z.of_nat (max_arithmetic_facts L)));
    [|apply wp_ret; exact Rejected].
  exact (run_scoped_rows E Validate Under System Refute ds L G H pc (RLoc limits) pl pa
    P fs k M a goal (member lin F_facts) (member lin F_certificate) (S depth)
    Start Fit ltac:(lia) FP Shape ReadG AG Rows Away Cert Away).
Qed.
