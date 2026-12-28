(* Only check and check_under declare a FrameBuffer. The same proof
   of command and frame preservation also checks the call graph from
   Context::define, including implicit calls, variants and closures.
   An arbitrary spare cell of a definition caller needs no invariant. *)
From Stdlib Require Import List String Bool ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine
  NativeCxxSemantics NativeKernelProgram NativeKernelPublicStack NativeKernelOpenCaller NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAdaptive NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferInput
  NativeUnrBufferPrograms NativeUnrBufferTableScope NativeUnrBufferBindings NativeUnrBufferExpressions
  NativeUnrBufferStatements NativeUnrBufferClosures NativeUnrBufferProtection NativeUnrBufferEvidence.
From CppL Require NativeUnrRun.
Import ListNotations.
Local Open Scope list_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition definition_call i :=
  match i with Define _ | DefineGap _ => True | _ => False end.

Lemma definition_entry : forall i, definition_call i -> @included WithoutCheck (symbol i) = true.
Proof. intros [| | |] D; [contradiction|reflexivity|contradiction|reflexivity]. Qed.

Lemma restricted_invoke : forall j args k K s,
  in_frames WithoutCheck (Running (Invoke j args k) K s) ->
  mark_begins marks j = false /\ outside_check (entry_number j) = true.
Proof. intros * (G & _ & fresh & (_ & _ & [Guard _]) & _). exact Guard. Qed.

Lemma definition_body : forall x, in_frames WithoutCheck x -> @scoped_body WithoutCheck unobserved x.
Proof.
  intros x Frames. apply (@body_checked WithoutCheck unobserved), (@libraries_checked WithoutCheck unobserved).
  destruct x as [c K s| |]; try exact I. destruct c; try exact I.
  - intros f _ _ Look.
    destruct (restricted_invoke _ _ _ _ _ Frames) as [_ Scope].
    apply (@function_scope WithoutCheck unobserved); [discriminate 1| |intros; exact I].
    apply (@pieces_from_body WithoutCheck unobserved _ _ Look); [discriminate 1|].
    intros code. apply (@body_in_scope WithoutCheck unobserved _ _ _ Look).
    cbn [body_selected all_entries]. rewrite orb_false_r. exact Scope.
  - destruct f as [self sc kind ps body env].
    destruct Frames as (G & _ & fresh & [A _] & _).
    inversion A as [self' sc' kind' ps' body' env' Test Links]; subst.
    change (unmarked_locals body && @instructions WithoutCheck unobserved body = true) in Test.
    apply andb_prop in Test as [Plain Pass].
    apply (@lambda_scope WithoutCheck unobserved).
    + exact (closure_program WithoutCheck sc body ltac:(discriminate 1) Plain Pass).
    + intros _. exact A.
    + intro. exact I.
Qed.

Theorem definition_frames : forall i G d, owed i -> definition_call i -> led i G d ->
  in_frames WithoutCheck (snd d).
Proof.
  intros i G d Ow D. exact (frames_from WithoutCheck i Ow (definition_entry i D) definition_body G d).
Qed.

(* This holds of every prefix, without restricting the successive
   platform replies, argument orders, or how the call ends. *)
Theorem definition_objects : forall i G d, owed i -> definition_call i ->
  led i G d -> O.objects G = [].
Proof.
  intros i G d Ow D Run. induction Run as [sigma|G d a e y Run IH Step]; [reflexivity|].
  destruct (O.after_held (mark_begins marks) (mark_member marks)
    (fun _ => O.Shared) (fun _ => O.Shared) G (snd d)) as [Same|(j & p & k & K & s & Eq & New & _)].
  - exact (eq_trans Same IH).
  - pose proof (definition_frames i G d Ow D Run) as F. rewrite Eq in F.
    rewrite (proj1 (restricted_invoke _ _ _ _ _ F)) in New. discriminate.
Qed.

Theorem definition_safe : forall i G d, owed i -> definition_call i ->
  led i G d -> ~ wayward (environment i) G (snd d).
Proof.
  intros i G d Ow D Run.
  pose proof (definition_objects i G d Ow D Run) as Empty.
  pose proof (definition_frames i G d Ow D Run) as F.
  revert F. generalize (snd d). intros current F Bad.
  destruct Bad as [x Astray|j p k K s B N|j mk p q k K s Mk Role Obj|
    j mk p q k K s Mk Role Obj Arg|j mk p n k K s t xs z Mk Role Obj Vec Ask No].
  - destruct Astray as [p k K s [_ [H _]]|p k K s [_ [H _]]|b p v k K s H N|j args k K s B N].
    all: try solve [rewrite Empty in H; contradiction].
    rewrite (proj1 (restricted_invoke _ _ _ _ _ F)) in B. discriminate.
  - rewrite (proj1 (restricted_invoke _ _ _ _ _ F)) in B. discriminate.
  - destruct Obj as [_ H]. rewrite Empty in H. contradiction.
  - destruct Obj as [_ H]. rewrite Empty in H. contradiction.
  - destruct Obj as [_ H]. rewrite Empty in H. contradiction.
Qed.

Definition checking i :=
  match i with Check _ _ | CheckGap _ _ => True | _ => False end.

Lemma split_call : forall i, definition_call i \/ checking i.
Proof. intros [| | |]; [right|left|right|left]; exact I. Qed.

Lemma checking_ready : forall i, checking i -> owed i -> ready i.
Proof.
  intros [c im|x|c im|x] Check Ow; try contradiction.
  - exact (caller_supplied c im (proj1 Ow)).
  - exact (conj (open_caller_supplied c im (proj1 Ow)) (proj1 (proj2 Ow))).
Qed.

(* led is allowed to supply a new reply on every step, even at the
   same clock. A later reply there can only replace unused answers.
   No choice principle or assumption on a caller's policy is needed. *)
Theorem led_reaches : forall i G d, ready i -> led i G d ->
  exists sigma pi, reaches drawing reply event count (stepping i) pi (begun i sigma) d.
Proof.
  intros i G d Ready Run. induction Run as [sigma|G d a e y Run [sigma [pi Prior]] Step].
  - exists sigma, (reply_at (environment i)). constructor.
  - set (next_answer := fun n => if Nat.eqb n (count d) then a else pi n).
    exists sigma, next_answer. apply (Further _ _ _ _ _ _ _ d e).
    + refine (reaches_alike drawing reply event count (stepping i) lost (pace_local _ _ _)
        (begun i sigma) (fun policy => proj2 (call_paces i sigma Ready policy))
        pi next_answer d Prior _).
      intros m Lt. unfold next_answer. rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Lt)).
      reflexivity.
    + unfold on, next_answer. rewrite Nat.eqb_refl. exact Step.
Qed.

Theorem checking_safe : forall i G d, checking i -> owed i -> led i G d -> ~ lost d.
Proof.
  intros i G d Check Ow Run. pose proof (checking_ready _ Check Ow) as Ready.
  destruct (led_reaches _ _ _ Ready Run) as (sigma & pi & R).
  exact (proj2 (call_paces i sigma Ready pi) d R).
Qed.

(* strays can name a different invocation from the one witnessing
   reaches. The backwards direction uses that very witness's own
   ghost, while the forwards direction reconstructs a policy for it. *)
Theorem stays_checks : stays <-> forall i G d, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G d ->
  ~ wayward (environment i) G (snd d).
Proof.
  split.
  - intros Stay i G d Check Ow Fit Run Bad.
    pose proof (checking_ready _ Check Ow) as Ready.
    destruct (led_reaches _ _ _ Ready Run) as (sigma & pi & R).
    apply (Stay i sigma pi d Ready R). exists i, G. exact (conj Ow (conj Fit (conj Run Bad))).
  - intros Checks i sigma pi d _ _ (j & G & Ow & Fit & Run & Bad).
    destruct (split_call j) as [Def|Check].
    + exact (definition_safe j G d Ow Def Run Bad).
    + exact (Checks j G d Check Ow Fit Run Bad).
Qed.

Definition check_access := forall i G d, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G d -> granted_access G (snd d).

Theorem protection_checks : protected <-> check_access.
Proof.
  split; [intros H i G d _; exact (H i G d)|].
  intros H i G [sigma x] Ow Fit Run. destruct (split_call i) as [Def|Check].
  - pose proof (definition_objects _ _ _ Ow Def Run) as NoneHeld.
    destruct x as [c K s| |]; try exact I. destruct c; try exact I.
    + intros [_ Held]. rewrite NoneHeld in Held. contradiction.
    + intros [_ Held]. rewrite NoneHeld in Held. contradiction.
    + intro Held. rewrite NoneHeld in Held. contradiction.
  - exact (H i G _ Check Ow Fit Run).
Qed.

Definition check_selections := forall i sigma G p n k K s,
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke 95 [RLoc p;n] k) K s) -> object_place G p ->
  selection_prefix i (sigma,Running (Invoke 95 [RLoc p;n] k) K s).

Theorem selection_checks : selection_sites <-> check_selections.
Proof.
  split; [intros H i sigma G p n k K s _; exact (H i sigma G p n k K s)|].
  intros H i sigma G p n k K s Ow Fit Run Obj. destruct (split_call i) as [Def|Check].
  - destruct Obj as [_ Held]. rewrite (definition_objects _ _ _ Ow Def Run) in Held. contradiction.
  - exact (H i sigma G p n k K s Check Ow Fit Run Obj).
Qed.

Theorem after_definitions : check_access -> check_selections -> m7 host.
Proof.
  intros A S. exact (after_selection (proj2 protection_checks A) (proj2 selection_checks S)).
Qed.
