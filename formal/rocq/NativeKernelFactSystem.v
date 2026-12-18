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
  NativeKernelFactEvidence NativeKernelLogic NativeKernelLinearSystemMain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Invoke both captured functions with the span obtained from the
   checker and the certificate still in the original evidence object. *)
Definition with_fact_arguments E pc goal pd locals cert span :=
  translated <- kernel E (linear_function "arithmetic_system" 0)
    [pc; RVal span; goal; pd; locals] ;
  match translated with
  | RVal (VExp _ _ true v) =>
      result <- kernel E (certificate_function "refutes" 0)
        [RVal v; cert; pd] ;
      match result with
      | RVal (VExp _ _ true _) => ret true
      | RVal (VExp _ _ false _) => ret false
      | _ => undefined
      end
  | RVal (VExp _ _ false _) => ret false
  | _ => undefined
  end.

Definition with_native_facts E ds rev L G goal :=
  with_fact_arguments E (RVal (enc_context ds rev)) (RVal (enc_prop goal))
    (RVal (enc_limits L)) (RVal (locals_value G)) (RLoc certificate_at).

Definition with_facts E ds rev L G P := with_native_facts E ds rev L G (native_of_prop P).

Definition linear_inputs ds L G H P fs k :=
  context_fits ds /\ limits_fit L /\ fits_size (length G) /\ every ty_fits G /\
  prop_fits P /\ is_eq_or_false P = true /\ fits_evid (NELin fs k) /\
  Forall (fact_ok ds L G H) fs.
Definition confirmed ds L G H P fs k (ok : bool) :=
  ok = true -> exists a, evid_of_native (NELin fs k) = Some a /\ checks ds L G H P a.
Definition linear_exception e := only_allocation e \/ e = SubstitutionFailure.

Theorem run_system_at : arithmetic_with_empty -> refutes_refines ->
  forall E ds L G H P fs k V m pc goal pd locals cert span,
  below m V -> context_at V pc ds -> gives V goal (enc_of_prop P) ->
  limits_at V pd L -> locals_at V locals G -> gives V cert (enc_certificate k) ->
  prop_fits P -> is_eq_or_false P = true -> fits_evid (NELin fs k) ->
  Forall (fact_ok ds L G H) fs -> fact_argument True V (RVal span) (statements fs) ->
  pure (with_fact_arguments E pc goal pd locals cert span) V m
    (confirmed ds L G H P fs k) linear_exception.
Proof.
  intros System Refute E ds L G H P fs k V m pc goal pd locals cert span
    B C Read D Loc Cert FitP Shape Fit Good View.
  destruct (decoded_rows _ _ _ _ _ _ Fit Good) as (Fs & Eq & Values & Num & Fits).
  rewrite Values in View.
  unfold with_fact_arguments, pure. apply wp_chain. eapply wp_pure;
    [exact (System E _ _ goal _ _ ds Fs P L G V m B C View Read
      D Loc Num Fits FitP)| |].
  - intros n r Later [(s & v & -> & Object & Bounds & l & Translation)|(v & -> & Error)].
    + apply wp_chain. eapply wp_pure;
        [exact (Refute E (RVal v) cert _ (canonical_system s) v k L V n
          (below_later _ _ _ B Later) eq_refl Object Bounds Cert
          (proj2 (proj2 Fit)) D)| |].
      * intros j y More [(w & -> & Refuted)|(text & ->)].
        -- apply wp_ret. split; [reflexivity|]. split; [exact (Nat.le_trans _ _ _ Later More)|]. intros _.
           eapply lin_checks; [exact Good|exact Eq|exact Shape|].
           exists l. intros i Le. unfold linear_at, lin_ok_at_normal.
           rewrite (Translation i Le). now apply check_certificate_canonical.
        -- apply wp_ret. split; [reflexivity|]. split; [exact (Nat.le_trans _ _ _ Later More)|]. intros Bad. discriminate.
      * intros j e More Bad. split; [reflexivity|]. split; [exact (Nat.le_trans _ _ _ Later More)|now left].
    + apply wp_ret. split; [reflexivity|]. split; [exact Later|]. intros Bad. discriminate.
  - intros n e Later Bad. exact (conj eq_refl (conj Later Bad)).
Qed.

Theorem run_fact_system : arithmetic_with_empty -> refutes_refines ->
  forall E ds rev L G H P fs k V m span, linear_inputs ds L G H P fs k ->
  below m V -> input_proof V fs k -> fact_argument True V (RVal span) (statements fs) ->
  pure (with_facts E ds rev L G P span) V m
    (confirmed ds L G H P fs k) linear_exception.
Proof.
  intros System Refute E ds rev L G H P fs k V m span
    [Ctx [Lim [Len [Types [FitP [Shape [Fit Good]]]]]]] B Inp View.
  assert (C : context_at V (RVal (enc_context ds rev)) ds) by (split; [exact Ctx|now exists rev]).
  assert (D : limits_at V (RVal (enc_limits L)) L) by (now split).
  assert (Loc : locals_at V (RVal (locals_value G)) G).
  { split; [exact Len|]. split; [exact Types|]. left. exists (RClass C_Type). reflexivity. }
  exact (run_system_at System Refute E ds L G H P fs k V m _ (RVal (enc_of_prop P)) _ _
    (RLoc certificate_at) span B C eq_refl D Loc (read_certificate _ _ _ Inp)
    FitP Shape Fit Good View).
Qed.
