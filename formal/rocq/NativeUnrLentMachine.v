(* Lower the caller's Context loans to ordinary machine instructions.
   The automatic object has the lifetime of the call. A destructor runs
   the same restoration on the exceptional path as on a normal return. *)
From Stdlib Require Import List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxLogic NativeKernelProgram NativeKernelEncoding
  Syntax Semantics NativeKernelObjects KernelEntry NativeObligations NativeKernelLent NativeKernelLentCalls
  NativeKernelLentDefine
  NativeKernelLentCheck NativeUnrTarget NativeUnrMachine NativeUnrRealize NativeUnrRun NativeUnrCompose.
From CppL Require NativeUnrLibrary Linear.
From CppL Require NativeKernelDefinitionRefinement.
Import ListNotations.
Module L := NativeUnrLibrary.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition restore (beyond : sym) (p : place) (f : sym) (v : value) (c : place) : L.prog sym :=
  fun k => Remember (fun M =>
    match lookup (root c) M with
    | None => Stuck Access
    | Some obj =>
        if Nat.eqb (generation obj) 0 && value_same (contents obj) (under F_definitions v)
        then k f
        else Write false p (under (renewed beyond f) (contents obj)) (k (renewed beyond f))
    end).

Definition lending (beyond : sym) (p : place) (v : value) (m : sym -> place -> L.prog rv) : L.prog rv :=
  match kept_under v with
  | None => L.fault Access
  | Some f =>
    L.with_cell (under F_definitions v) (fun c k =>
      let back := restore beyond p f v c in
      Enter (Destructor (back (fun _ => Cleaned)))
        (m f c (fun r => Leave (back (fun g =>
          Remember (fun M => k (through (carried M c F_definitions p g) r)))))))
  end.

Fixpoint lending_all (beyond : sym) (ls : list (place * value)) (args : list rv)
    (k : list rv -> L.prog rv) : L.prog rv :=
  match ls with
  | [] => k args
  | (p,v) :: more => lending beyond p v (fun f c finish =>
      Remember (fun M => lending_all beyond more
        (map (through (carried M p f c F_definitions)) args) k finish))
  end.
Definition at_caller (beyond : sym) (i : positive) (args : list rv) : L.prog rv :=
  fun k => Remember (fun M => lending_all beyond (loans M args) (map first_named args) (Invoke i) k).

Section Correspondence.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Variable near : nat.
Local Abbreviation runs_as := (realizes E enter open near).

Lemma restored : forall beyond p f v c, runs_as (give_back beyond p f v c) (restore beyond p f v c).
Proof.
  intros beyond p f v c s. unfold give_back, restore.
  destruct (lookup (root c) (memory s)) as [obj|] eqn:Get; [|exact I].
  destruct (Nat.eqb (generation obj) 0 && value_same (contents obj) (under F_definitions v)) eqn:Same.
  - intros k K. eapply comes_one. intros pick. cbn [step perform Remember]. rewrite Get, Same. reflexivity.
  - unfold chain, store. destruct (assign false (memory s) p _) as [M|] eqn:SetAt; [|exact I].
    intros k K. eapply comes_step.
    + intros pick. cbn [step perform Remember]. rewrite Get, Same. reflexivity.
    + eapply comes_one. intros pick. cbn [step perform]. rewrite SetAt. reflexivity.
Qed.

Lemma lending_runs : forall beyond p v m q, (forall f c, runs_as (m f c) (q f c)) ->
  runs_as (lend beyond p v m) (lending beyond p v q).
Proof.
  intros beyond p v m q W. unfold lend, lending.
  destruct (kept_under v) as [f|]; [|apply realizes_undefined].
  apply realizes_cell. intros c s. pose proof (W f c s) as Run.
  destruct (m f c near s) as [[t r|t e| |]|]; try exact I;
    pose proof (restored beyond p f v c t) as Back;
    destruct (gives_back beyond p f v c near t) as [(u & g & Done)|Done];
    unfold chain; rewrite Done in Back |- *; try exact I.
  - intros k K. eapply comes_step; [intros pick; reflexivity|].
    eapply comes_trans; [exact (Run (fun r => Leave (restore beyond p f v c
      (fun g => Remember (fun M => k (through (carried M c F_definitions p g) r)))))
      (Destructor (restore beyond p f v c (fun _ => Cleaned)) :: K))|].
    eapply comes_step; [intros pick; reflexivity|].
    eapply comes_trans; [exact (Back (fun g => Remember
      (fun M => k (through (carried M c F_definitions p g) r))) K)|].
    eapply comes_one; intros pick; reflexivity.
  - intros k K. eapply leads_step; [apply paid_lasting|intros pick; reflexivity|].
    eapply leads_behind; [apply paid_lasting|exact (Run (fun r => Leave (restore beyond p f v c
      (fun g => Remember (fun M => k (through (carried M c F_definitions p g) r)))))
      (Destructor (restore beyond p f v c (fun _ => Cleaned)) :: K))|].
    eapply comes_step; [intros pick; reflexivity|].
    eapply comes_trans; [exact (Back (fun _ => Cleaned) (Unwinding e :: K))|].
    eapply comes_one; intros pick; reflexivity.
Qed.

Lemma remembered : forall A (m : exec A) (q : heap -> L.prog A),
  (forall s, reaches E enter open (m near s) (q (memory s)) s) ->
  runs_as m (fun k => Remember (fun M => q M k)).
Proof.
  intros A m q W s. specialize (W s). destruct (m near s) as [[t v|t e| |]|]; try exact I.
  - intros k K. eapply comes_step; [intros pick; reflexivity|]. exact (W k K).
  - intros k K. eapply leads_step; [apply paid_lasting|intros pick; reflexivity|]. exact (W k K).
Qed.
Lemma all_lent : forall beyond ls args call body, (forall rs, runs_as (call rs) (body rs)) ->
  runs_as (lend_all beyond ls args call) (lending_all beyond ls args body).
Proof.
  intros beyond ls. induction ls as [|[p v] ls IH]; intros args call body W; [apply W|].
  cbn [lend_all lending_all]. apply lending_runs. intros f c.
  apply remembered. intros s. exact (IH _ _ _ W s).
Qed.
End Correspondence.

Theorem lent_realized : forall E near beyond i args,
  realizes E kernel_enter kernel_open near
    (lent beyond (kernel (choosing_as E)) i args) (at_caller beyond i args).
Proof.
  intros E near beyond i args. apply remembered. intros s.
  exact (all_lent E kernel_enter kernel_open near beyond _ _ (kernel (choosing_as E) i) (Invoke i)
    (fun rs t => kernel_realized E near near i rs t) s).
Qed.

Lemma lent_ends : forall E d beyond i args s o,
  lent beyond (kernel (choosing_as E)) i args d s = Some o ->
  match o with
  | Returned _ _ => True
  | Raised _ e => storage_failure e = true
  | _ => False
  end ->
  leads E kernel_enter kernel_open (fun es => match o with Raised _ e => caused E es e | _ => True end)
    (Running (at_caller beyond i args Return) [] s) (Stopped o).
Proof.
  intros E d beyond i args s o Eval Good.
  pose proof (lent_realized E d beyond i args s) as Run. rewrite Eval in Run.
  destruct o as [t r|t e| |]; try contradiction Good.
  - eapply comes_trans; [exact (Run Return [])|].
    eapply comes_one; intros pick; reflexivity.
  - eapply leads_weaken.
    + eapply leads_behind; [apply paid_lasting|exact (Run Return [])|].
      eapply comes_one; intros pick; reflexivity.
    + intros es Paid. exact (Paid Good).
Qed.

(* Keep the evaluator witness for histories of the caller. The depth
   belongs to the proof, and the place still has its original version. *)
Definition define_result beyond x g f o :=
  if is_lent (reached_by x g) (under f (context_before x))
  then extends_in_place beyond x g f (Some o)
  else extends_well x (Some o).

Theorem define_evaluated : forall beyond x g f, lendable x g f -> f <> F_revision ->
  exists d o,
    lent beyond (kernel (choosing_as (host x))) define_point
      [RLoc (reached_by x g); definition_argument x] d (store_before x) = Some o /\
    define_result beyond x g f o.
Proof.
  intros beyond x g f H Name. pose (turns := turn (choosing_as (host x))).
  unfold define_result.
  destruct (lent_or_plain beyond x g f Name) as [L|(Place & -> & Plain)].
  - unfold is_loan in L. rewrite L.
    destruct (lent_define_terminates beyond (with_choice x turns 0) g f H L) as [d Ends].
    specialize (Ends 0). rewrite Nat.add_0_r in Ends.
    pose proof (lent_define_refines beyond (with_choice x turns d) g f d H L) as W.
    unfold lent_define in W.
    rewrite (lent_define_is beyond (with_choice x turns d) g f _ _ H L) in W.
    exists d. destruct (lent beyond (kernel (choosing_as (host x))) define_point
      [RLoc (reached_by x g); definition_argument x] d (store_before x)) as [o|] eqn:Eval;
      [|exact (False_rect _ (Ends Eval))].
    exists o. split; [reflexivity|]. rewrite <- Eval, (lent_define_is beyond x g f _ _ H L). exact W.
  - destruct (Plain H) as [Ready _]. rewrite Place.
    destruct (NativeKernelDefinitionRefinement.source_definition_terminates
      (with_choice x turns 0) (choice_extendable _ _ _ Ready)) as [d Ends].
    specialize (Ends 0). rewrite Nat.add_0_r in Ends.
    pose proof (NativeKernelDefinitionRefinement.source_definition_refinement
      (with_choice x turns d) (choice_extendable _ _ _ Ready)) as W.
    exists d. rewrite (plain_define_is x _ _ _ Ready).
    change (run_define (with_choice x turns d) <> None) in Ends.
    change (exists o, run_define (with_choice x turns d) = Some o /\ extends_well x (Some o)).
    destruct (run_define (with_choice x turns d)) as [o|]; [|contradiction].
    exists o. exact (conj eq_refl (choice_well x turns d _ W)).
Qed.

Theorem define_at_caller : forall beyond x g f, lendable x g f -> is_loan x g f ->
  exists o, extends_in_place beyond x g f (Some o) /\
    leads (host x) kernel_enter kernel_open
      (fun es => match o with Raised _ e => caused (host x) es e | _ => True end)
      (Running (at_caller beyond define_point [RLoc (reached_by x g); definition_argument x] Return) []
        (store_before x)) (Stopped o).
Proof.
  intros beyond x g f H L.
  destruct (define_evaluated beyond x g f H (lent_named _ _ _ L)) as (d & o & Eval & W).
  unfold define_result in W. unfold is_loan in L. rewrite L in W.
  exists o. split; [exact W|]. eapply lent_ends with (d := d); [exact Eval|].
  destruct o as [t r|t e| |]; [exact I|exact (proj1 W)|exact W|exact W].
Qed.

Theorem check_at_caller : forall beyond c p f, lent_callable c p f ->
  exists o, leads (machine c) kernel_enter kernel_open
    (fun es => match o with Raised _ e => caused (machine c) es e | _ => True end)
    (Running (at_caller beyond entry_point
      [context_argument c; goal_argument c; evidence_argument c; limits_argument c] Return) [] (before c))
    (Stopped o) /\
    match o with
    | Returned after r =>
        ((exists P, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true
            (VObj C_Acceptance [(F_proposition_, enc_of_prop P);
              (F_revision, VShared (revision c)); (F_valid, VBool true)])) /\
             model_accepts c P) \/
         exists v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v)) /\
        memory after = memory (before c) /\
        forall v, verdict_of r = Publishes v -> exists P, v = enc_of_prop P /\
          forall M : Linear.model (model_context c), Semantics.holds (Linear.m_carrier _ M) (Linear.m_interp _ M) [] P
    | Raised after e => memory after = memory (before c) /\ storage_failure e = true /\ failure_of (machine c) e
    | _ => False
    end.
Proof.
  intros beyond c p f H.
  pose (on := fun n => Call (choosing_as (machine c)) (low_byte_first c) n (before c)
    (definitions c) (revision c) (model_context c) (goal c) (evidence c) (limits c)
    (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c)).
  destruct (lent_check_terminates beyond (on 0) p f H) as [d Ends].
  specialize (Ends 0). rewrite Nat.add_0_r in Ends.
  pose proof (lent_check_exact beyond (on d) p f d H) as Exact.
  destruct (lent beyond (kernel (choosing_as (machine c))) entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c] d (before c))
    as [o|] eqn:Eval; [|exact (False_rect _ (Ends Eval))].
  assert (Run : lent_run beyond (on d) d = Some o).
  { unfold lent_run. rewrite (lent_check_is beyond (on d) p f _ _ H).
    rewrite (lent_check_is beyond c p f _ _ H) in Eval. exact Eval. }
  rewrite Run in Exact. exists o. split.
  - eapply lent_ends; [exact Eval|].
    destruct o as [t r|t e| |]; [exact I|exact (proj1 (proj2 Exact))|exact Exact|exact Exact].
  - destruct o as [t r|t e| |]; try exact Exact.
    split; [exact (proj1 Exact)|]. split; [exact (proj2 Exact)|].
    intros v Pub. exact (lent_check_sound beyond (on d) p f d t r v H Run Pub).
Qed.
