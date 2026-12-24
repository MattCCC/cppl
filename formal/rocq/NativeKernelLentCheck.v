(* check under a Context that the caller reaches by any place, called through
   `lent` (NativeKernelLent).

   `lent_callable` has the premises of NativeObligations.callable; the Context
   is read at the caller's place, as in NativeKernelLentDefine. The run inside
   is then a run of the registered statements, `check_loan`.

   - `lent_check`: the call ends with the result or the exception of that run
     and leaves the caller's memory as it was. `lent_check_at` says it for the
     kernel at any level, as a caller has it.
   - `lent_check_exact`, `lent_check_sound`: so the call ends as the exact
     ending of check says, and what it publishes holds in every model of the
     definitions.
   - `lent_check_terminates`: every such call ends.
   - `lent_as_plain`: for a Context at a place with a version whose definitions
     have their first name the machine has the plain run too. Both leave the
     memory as it was, and if both publish they publish the same Acceptance. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear EvidenceReplay ContextAdmission NativeExecution
  NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxLogic KernelEntry
  NativeKernelObjects NativeKernelProgram NativeKernelEncoding NativeObligations NativeKernelCallPoints NativeKernelLent
  NativeKernelLentPlaces NativeKernelLentCalls NativeKernelLentDefine.
From CppL Require NativeKernelVerdict NativeKernelCheckRefinement NativeKernelTrees.
Import ListNotations.

Definition context_held (c : call) : value := enc_context (definitions c) (revision c).
(* The run of check that is made: the Context is the object lent. *)
Definition check_loan (c : call) (p : place) (f : sym) : call :=
  let given := for_loan (before c) p f (under f (context_held c)) in
  Call (machine c) (low_byte_first c) (depth c) (with_loan (before c) (under f (context_held c)))
    (definitions c) (revision c) (model_context c) (goal c) (evidence c) (limits c)
    (RLoc (at_cell (next (before c)))) (given (goal_argument c)) (given (evidence_argument c)) (given (limits_argument c)).
Definition lent_callable (c : call) (p : place) (f : sym) : Prop :=
  below (next (before c)) (memory (before c)) /\
  context_of (definitions c) (model_context c) /\
  context_argument c = RLoc p /\
  fetch (memory (before c)) p = Some (under f (context_held c)) /\
  is_lent p (under f (context_held c)) = true /\
  argument_is (before c) (enc_prop (goal c)) (goal_argument c) /\
  argument_is (before c) (enc_evid (evidence c)) (evidence_argument c) /\
  argument_is (before c) (enc_limits (limits c)) (limits_argument c) /\
  lies c (context_held c) /\ lies c (enc_prop (goal c)) /\ lies c (enc_evid (evidence c)) /\ lies c (enc_limits (limits c)).
(* The call as the caller makes it, the kernel at the level k. *)
Definition lent_run (beyond : sym) (c : call) (k : nat) : option (outcome state rv) :=
  lent beyond (kernel_at (machine c) k) entry_point [context_argument c; goal_argument c; evidence_argument c; limits_argument c]
    (depth c) (before c).
Definition ends_as (s : state) (o o' : option (outcome state rv)) : Prop :=
  match o, o' with
  | Some (Returned after r), Some (Returned inner r') => r = r' /\ memory after = memory s /\ next after = next inner
  | Some (Raised after e), Some (Raised inner e') => e = e' /\ memory after = memory s /\ next after = next inner
  | None, None => True
  | _, _ => False
  end.

(* ------------------------------------------------------------------------ *)
(* The arguments.                                                            *)

Lemma held_named : forall c p f, lent_callable c p f -> kept_under (under f (context_held c)) = Some f.
Proof.
  intros c p f (_ & _ & _ & _ & L & _). apply (kept_renamed (context_held c) F_definitions f eq_refl). intros ->.
  unfold is_lent, context_held, enc_context, under, kept_under in L. rewrite !Pos.eqb_refl in L. discriminate L.
Qed.
Lemma no_context : forall c, kept_under (enc_prop (goal c)) = None /\ kept_under (enc_evid (evidence c)) = None /\
  kept_under (enc_limits (limits c)) = None.
Proof. intros c. split; [destruct (goal c); reflexivity|]. split; [destruct (evidence c); reflexivity | reflexivity]. Qed.
Lemma none_lent : forall s w r args, argument_is s w r -> kept_under w = None -> loans (memory s) (r :: args) = loans (memory s) args.
Proof.
  intros s w r args A N. destruct r as [u|q|q]; [reflexivity| |];
    [pose proof (argument_reads _ _ _ (or_introl A)) as R | pose proof (argument_reads _ _ _ (or_intror A)) as R];
    cbn [loans]; rewrite R; unfold is_lent; rewrite N; reflexivity.
Qed.
Lemma one_loan : forall c p f, lent_callable c p f ->
  loans (memory (before c)) [context_argument c; goal_argument c; evidence_argument c; limits_argument c] = [(p, under f (context_held c))].
Proof.
  intros c p f (_ & _ & -> & F & L & A2 & A3 & A4 & _). destruct (no_context c) as (N2 & N3 & N4).
  change (loans (memory (before c)) [RLoc p; goal_argument c; evidence_argument c; limits_argument c]) with
    (let ls := loans (memory (before c)) [goal_argument c; evidence_argument c; limits_argument c] in
     match fetch (memory (before c)) p with
     | Some v => if is_lent p v && negb (existsb (fun l => place_same p (fst l)) ls) then (p, v) :: ls else ls
     | None => ls end).
  rewrite (none_lent _ _ _ _ A2 N2), (none_lent _ _ _ _ A3 N3), (none_lent _ _ _ _ A4 N4), F, L. reflexivity.
Qed.

Theorem check_loan_callable : forall c p f, lent_callable c p f -> callable (check_loan c p f).
Proof.
  intros c p f H. pose proof (held_named c p f H) as K. destruct (no_context c) as (N2 & N3 & N4).
  destruct H as (B & Ctx & _ & F & _ & A2 & A3 & A4 & R). unfold callable.
  split; [|split; [exact Ctx|split; [|split; [|split; [|split; [|exact R]]]]]].
  - intros a x Lk. cbn [check_loan before with_loan memory next lookup] in *. destruct (Nat.eqb_spec a (next (before c))) as [->|N]; [lia|].
    specialize (B a x Lk). cbn beta in B. lia.
  - intros d. cbn [check_loan before context_argument read]. unfold load, fetch. cbn [at_cell root]. rewrite loan_there. reflexivity.
  - refine (for_loan_is _ _ _ _ _ _ B F K N2 _ A2). intros q E. discriminate E.
  - refine (for_loan_is _ _ _ _ _ _ B F K N3 _ A3). intros q E. discriminate E.
  - refine (for_loan_is _ _ _ _ _ _ B F K N4 _ A4). intros q E. discriminate E.
Qed.
(* The call through `lent` is that run, and what follows it. *)
Lemma lent_check_is : forall beyond c p f call d, lent_callable c p f ->
  lent beyond call entry_point [context_argument c; goal_argument c; evidence_argument c; limits_argument c] d (before c) =
  settled beyond (before c) p f (under f (context_held c)) d
    (call entry_point [context_argument (check_loan c p f); goal_argument (check_loan c p f);
       evidence_argument (check_loan c p f); limits_argument (check_loan c p f)] d (before (check_loan c p f))).
Proof.
  intros beyond c p f call d H. rewrite (lent_one beyond _ _ _ _ _ _ _ _ (one_loan c p f H) (held_named c p f H)).
  destruct H as (B & _ & -> & F & _). cbn [map]. rewrite (proj1 (loan_itself (before c) p f _ B F)). reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* How it ends.                                                              *)

(* The run inside at any level, as a run of the registered statement. *)
Lemma loan_run : forall c p f k o, lent_callable c p f ->
  kernel_at (machine c) k entry_point [context_argument (check_loan c p f); goal_argument (check_loan c p f);
    evidence_argument (check_loan c p f); limits_argument (check_loan c p f)] (depth c) (before (check_loan c p f)) = Some o ->
  ends_exactly (check_loan c p f) (Some o).
Proof.
  intros c p f k o H Run.
  pose proof (kernel_at_level _ _ _ _ _ _ _ (Nat.max k (depth c)) Run (Nat.le_max_l _ _) (Nat.le_max_r _ _)) as Run'.
  destruct c as [E low deep s ds rev C G e L a1 a2 a3 a4].
  pose proof (NativeKernelVerdict.kernel_ends_exactly _
    (check_loan_callable (Call E low (Nat.max k deep) s ds rev C G e L a1 a2 a3 a4) p f H)) as W.
  rewrite <- Run'. exact W.
Qed.
Theorem lent_check_at : forall beyond c p f k, lent_callable c p f ->
  ends_as (before c) (lent_run beyond c k)
    (kernel_at (machine c) k entry_point [context_argument (check_loan c p f); goal_argument (check_loan c p f);
       evidence_argument (check_loan c p f); limits_argument (check_loan c p f)] (depth c) (before (check_loan c p f))).
Proof.
  intros beyond c p f k H. unfold lent_run. rewrite (lent_check_is beyond c p f _ _ H).
  destruct (kernel_at _ _ _ _ _ _) as [o|] eqn:Run; [|exact I]. pose proof (loan_run c p f k o H Run) as Ends. clear Run.
  destruct o as [t r|t e| |]; cbn [ends_exactly] in Ends; try contradiction.
  - destruct Ends as [V [Same _]]. cbn [check_loan before with_loan memory] in Same.
    rewrite (proj1 (settled_unchanged beyond (before c) p f (under f (context_held c)) (depth c) t (memory (before c)) Same) r).
    split; [|split; reflexivity]. destruct V as [(P & -> & _)|(v & ->)]; reflexivity.
  - destruct Ends as [[Same _] _]. cbn [check_loan before with_loan memory] in Same.
    rewrite (proj2 (settled_unchanged beyond (before c) p f (under f (context_held c)) (depth c) t (memory (before c)) Same) e).
    split; [reflexivity|]. split; reflexivity.
Qed.
(* The caller's memory is as it was, and the result is that of check for the
   object lent. *)
Theorem lent_check : forall beyond c p f, lent_callable c p f ->
  callable (check_loan c p f) /\
  match lent beyond (kernel (machine c)) entry_point [RLoc p; goal_argument c; evidence_argument c; limits_argument c]
          (depth c) (before c), run (check_loan c p f) with
  | Some (Returned after r), Some (Returned inner r') => r = r' /\ memory after = memory (before c) /\ next after = next inner
  | Some (Raised after e), Some (Raised inner e') => e = e' /\ memory after = memory (before c) /\ next after = next inner
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros beyond c p f H. split; [exact (check_loan_callable c p f H)|].
  pose proof (lent_check_at beyond c p f (depth c) H) as W. unfold lent_run in W.
  rewrite (lent_check_is beyond c p f _ _ H) in W. pose proof (lent_check_is beyond c p f (kernel (machine c)) (depth c) H) as Is.
  replace (context_argument c) with (RLoc p) in Is by (destruct H as (_ & _ & A & _); exact (eq_sym A)). rewrite Is. exact W.
Qed.
(* The exact ending of check, for the caller's call. *)
Theorem lent_check_exact : forall beyond c p f k, lent_callable c p f ->
  match lent_run beyond c k with
  | None => True
  | Some (Returned after r) =>
      ((exists P, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true
            (VObj C_Acceptance [(F_proposition_, enc_of_prop P); (F_revision, VShared (revision c)); (F_valid, VBool true)])) /\
          model_accepts c P) \/
       (exists v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v))) /\
      memory after = memory (before c)
  | Some (Raised after e) => memory after = memory (before c) /\ storage_failure e = true /\ failure_of (machine c) e
  | Some Undefined => False
  | Some Terminated => False
  end.
Proof.
  intros beyond c p f k H. pose proof (lent_check_at beyond c p f k H) as W.
  destruct (kernel_at _ _ _ _ _ _) as [o'|] eqn:Run; [pose proof (loan_run c p f k o' H Run) as Ends; clear Run|];
    destruct (lent_run beyond c k) as [[t r|t e| |]|]; try exact I; try (destruct o'; contradiction); try contradiction.
  - destruct o' as [t' r'|t' e'| |]; try contradiction. destruct W as (-> & Same & _). split; [exact (proj1 Ends) | exact Same].
  - destruct o' as [t' r'|t' e'| |]; try contradiction. destruct W as (-> & Same & _). destruct Ends as (_ & Sf & _ & Fo).
    split; [exact Same|]. split; [exact Sf | exact Fo].
Qed.
Theorem lent_check_sound : forall beyond c p f k after r published, lent_callable c p f ->
  lent_run beyond c k = Some (Returned after r) -> verdict_of r = Publishes published ->
  exists P, published = enc_of_prop P /\
    forall M : model (model_context c), Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros beyond c p f k after r published H Run V. pose proof (lent_check_at beyond c p f k H) as W. rewrite Run in W.
  destruct (kernel_at _ _ _ _ _ _) as [[t r'| | |]|] eqn:Inner; try contradiction. destruct W as (-> & _).
  pose proof (kernel_at_level _ _ _ _ _ _ _ (Nat.max k (depth c)) Inner (Nat.le_max_l _ _) (Nat.le_max_r _ _)) as Inner'.
  destruct c as [E low deep s ds rev C G e L a1 a2 a3 a4].
  exact (NativeKernelCheckRefinement.source_soundness _ t r' published
    (check_loan_callable (Call E low (Nat.max k deep) s ds rev C G e L a1 a2 a3 a4) p f H) Inner' V).
Qed.
Theorem lent_check_terminates : forall beyond c p f, lent_callable c p f ->
  exists d, forall more,
    lent beyond (kernel (machine c)) entry_point [context_argument c; goal_argument c; evidence_argument c; limits_argument c]
      (d + more)%nat (before c) <> None.
Proof.
  intros beyond c p f H. destruct (NativeKernelCheckRefinement.source_termination _ (check_loan_callable c p f H)) as [d E].
  exists d. intros more. rewrite (lent_check_is beyond c p f _ _ H). apply settled_ends. exact (E more).
Qed.

(* ------------------------------------------------------------------------ *)
(* Lent or not.                                                              *)

(* The plain run, which the machine has if the definitions have their first
   name. *)
Lemma plain_callable : forall c p, lent_callable c p F_definitions -> callable c.
Proof.
  intros c p (B & Ctx & Is & F & _ & R). split; [exact B|]. split; [exact Ctx|]. split; [|exact R]. rewrite Is.
  intros d. cbn [read]. unfold load. rewrite F. reflexivity.
Qed.
Theorem lent_as_plain : forall beyond c p, lent_callable c p F_definitions ->
  match lent_run beyond c (depth c), run c with
  | Some (Returned t r), Some (Returned t' r') =>
      memory t = memory t' /\
      (forall v v', verdict_of r = Publishes v -> verdict_of r' = Publishes v' -> r = r')
  | Some (Raised t e), Some (Raised t' e') => memory t = memory t' /\ storage_failure e = true /\ storage_failure e' = true
  | Some Undefined, _ | Some Terminated, _ | _, Some Undefined | _, Some Terminated => False
  | _, _ => True
  end.
Proof.
  intros beyond c p H. pose proof (lent_check_exact beyond c p F_definitions (depth c) H) as L.
  pose proof (NativeKernelVerdict.kernel_ends_exactly c (plain_callable c p H)) as P.
  destruct (lent_run beyond c (depth c)) as [[t r|t e| |]|]; try contradiction;
    destruct (run c) as [[t' r'|t' e'| |]|]; cbn [ends_exactly] in P; try contradiction; try exact I.
  - destruct L as [V M], P as [V' [M' _]]. split; [congruence|]. intros v v' Pv Pv'.
    destruct V as [(Q & -> & Gq & _)|(x & ->)]; [|discriminate Pv]. destruct V' as [(Q' & -> & Gq' & _)|(x & ->)]; [|discriminate Pv'].
    rewrite Gq in Gq'. rewrite (NativeKernelTrees.native_prop_injective _ _ Gq'). reflexivity.
  - destruct L as (M & S & _), P as ([M' _] & S' & _). split; [congruence|]. split; assumption.
Qed.
(* The two runs on one platform need not end alike. A platform names an
   operation by the counter of the store, and in the lent run the counter is
   higher by one from the start: so another request may be refused, and other
   operands taken first. *)
