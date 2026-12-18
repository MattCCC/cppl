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

Definition push_row_at E pc pl pa pd depth a row :=
  ok <- verify_row_at E pc pl pa pd depth row ;
  if ok then external_source E propositions a (member row F_proposition) ;; ret CNext
  else ret (CReturn (RVal (VBool false))).

Definition rows_at E pc pl pa pd depth a facts :=
  ps <- NativeCxxMachine.elements (RLoc facts) ;
  for_each ps (push_row_at E pc pl pa pd depth a).

Definition row_prefix E ds L G H fs M a pl pa i s :=
  Forall (fact_ok ds L G H) (firstn i fs) /\
  exists N d, memory s = row_heap a d (statements (firstn i fs)) (length fs) N /\
    row_layout E a d (statements (firstn i fs)) (length fs) N (next s) /\
    framed M pl pa (locals_value G) (premises_value H) (State N (next s)).

Definition rows_return E ds L G H fs M a pl pa s r :=
  match r with
  | CNext => row_prefix E ds L G H fs M a pl pa (length fs) s
  | CReturn (RVal (VInt KBool 0%Z)) =>
      exists i, i < length fs /\ row_prefix E ds L G H fs M a pl pa i s
  | _ => False
  end.

Definition rows_raise E ds L G H fs M a pl pa s e :=
  linear_exception e /\ exists i N d, i < length fs /\
    Forall (fact_ok ds L G H) (firstn i fs) /\
    memory s = row_heap a d (statements (firstn i fs)) (length fs) N /\
    row_layout E a d (statements (firstn i fs)) (length fs) N (next s) /\
    disturbed M pl pa (State N (next s)).

(* All element locations are derived from the caller's vector.
   Its root stays live when recursive calls change stack generations.
   The next slot becomes part of the prefix only after both checks
   and the copy constructor have returned normally. *)
Theorem caller_rows : forall E, validate_at E -> check_under_at E ->
  forall ds L G H fs k pc pd pl pa M a facts depth d j,
  proof_state ds L G H pc pd pl pa M a -> fits_evid (NELin fs k) ->
  (Z.of_nat depth < 4294967296)%Z -> away (RLoc facts) pl pa ->
  fetch M facts = Some (VVec (RClass C_ArithmeticFact) (fact_rows fs)) ->
  row_layout E a d [] (length fs) M j ->
  wp (rows_at E pc pl pa pd depth a facts) (rows_return E ds L G H fs M a pl pa)
    (rows_raise E ds L G H fs M a pl pa) (State (row_heap a d [] (length fs) M) j).
Proof.
  intros E Validate Under ds L G H fs k pc pd pl pa M a facts depth d j Start Fit Depth
    Away Read Init.
  pose proof Start as (B & _ & _ & _ & _ & [l Loc] & [h Pre] & _).
  unfold rows_at. eapply (wp_vec_each (row_prefix E ds L G H fs M a pl pa));
    [exact Read|exact (caller_extends _ _ _ _ _ B)| | |].
  - split; [constructor|]. exists M,d. split; [reflexivity|]. split; [exact Init|].
    exact (framed_self _ _ _ _ _ _ _ Loc Pre _).
  - intros i x q [V n] Index F Root [Done (N & data & Eq & R & Fr)].
    cbn [memory next] in Eq, R, Fr. subst V. unfold fact_rows in Index. rewrite nth_error_map in Index.
    destruct (nth_error fs i) as [[p e]|] eqn:At; [|discriminate]. injection Index as <-.
    assert (Lt : i < length fs) by (apply nth_error_Some; congruence).
    assert (Apart : away (RLoc q) pl pa) by (cbn [away]; rewrite Root; exact Away).
    destruct (next_statement _ _ _ _ At) as [Len [Nth Next]].
    pose proof Fit as [_ [Fitted _]].
    pose proof (every_nth _ _ _ _ _ Fitted At) as [Fp Fe].
    pose proof (fresh_read _ _ _ _ _ _ _ _ Fr Apart F) as Here.
    pose proof (fetch_extends _ _ _ _ Here
      (caller_extends a data (statements (firstn i fs)) (length fs) N (old_cells _ _ _ _ _ _ _ R))) as Row.
    pose proof (fetch_member _ q F_proposition _ (enc_prop p) Row eq_refl) as PropAt.
    pose proof (fetch_member _ q F_evidence _ (box (enc_evid e)) Row eq_refl) as EvidAt.
    unfold push_row_at. apply wp_chain. eapply wp_mono;
      [exact (check_row_at E Validate Under ds L G H pc pd pl pa _ n depth q p e
        (nested_checker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start Fr R) Depth Apart Fp Fe PropAt EvidAt)| |].
    2: { intros s err [Le [(gl & vl & ga & va & Out) Bad]].
         assert (Changed : framed (row_heap a data (statements (firstn i fs)) (length fs) N)
             pl pa vl va s) by now exists gl,ga.
         destruct (nested_changes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start Fr R Le Changed)
           as (W & Same & Live & [u [v New]]).
         split; [exact Bad|]. exists i,W,data. split; [exact Lt|]. split; [exact Done|].
         split; [exact Same|]. split; [exact Live|]. now exists u,vl,v,va. }
    intros [T m] ok [Le [Changed Good]].
    destruct (nested_changes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start Fr R Le Changed)
      as (W & Same & Live & New).
    cbn [memory next] in Same, Live, New. subst T. destruct ok.
    2: { apply wp_ret. exists i. split; [exact Lt|]. split; [exact Done|]. now exists W,data. }
    pose proof (fresh_read _ _ _ _ _ _ _ _ New Apart F) as There.
    pose proof (fetch_member _ q F_proposition _ (enc_prop p) There eq_refl) as ReadP.
    apply wp_chain. eapply wp_mono;
      [exact (caller_copy E a data (statements (firstn i fs)) fs k W m _ _ i Live
        ltac:(lia) Fit Nth ReadP)| |].
    + intros s r [Out Live']. apply wp_ret. split.
      * rewrite (lin_firstn _ _ _ _ At). apply Forall_app. split; [exact Done|].
        constructor; [now apply Good|constructor].
      * exists W,data. rewrite Next. split; [exact Out|]. split; [exact Live'|exact New].
    + intros s err [Out [Live' Bad]]. split; [now left|]. exists i,W,data.
      split; [exact Lt|]. split; [exact Done|]. split; [exact Out|]. split; [exact Live'|].
      destruct New as [u [v D]]. eexists _,_,_,_. exact D.
  - unfold fact_rows. rewrite length_map. exact (fun _ Post => Post).
Qed.
