From Stdlib Require Import List ZArith Arith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelLinearState NativeKernelObjects NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrBufferJoin NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableCompared NativeUnrTableStorage
  NativeUnrTableRouting NativeUnrTableChecking NativeUnrTableAllocation NativeUnrTableDonors NativeUnrTableReceivers
  NativeUnrTableSubtractCopy NativeUnrTableSubtractText.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeUnrTableMembers NativeUnrBufferSource NativeUnrTableCopyRun
  NativeKernelOrderedTableCopy NativeKernelOrderedTableRemovePure.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module CP := NativeUnrTableCopyRun.
Local Abbreviation here b site a rs u n E tau c K own h :=
  ((A.Point (b,AtClient site (E,(tau,H.PRunning c K own h))) a rs u,n) : P.point).

Lemma taken_terms : forall R p t rs clear,
  outgoing R = Some t ->
  holds_terms (memory (space R)) t rs ->
  NativeCxxLogic.below (next (space R)) (memory (space R)) ->
  let q := next (space R) in let D := take_tree R p clear in
  addresses D p = Some q /\ outgoing D = None /\
  table_in (memory (space D)) q 0 t /\ holds_terms (memory (space D)) t rs.
Proof.
  intros * Took Held Small q D.
  pose (st := HStore (State [] 0) (State [] 0) (space R) (calls R) (claims R)).
  pose proof (local_header st t rs Held (unique_terms _ _ _ Held) Small) as Table.
  unfold D,take_tree. rewrite Took.
  split;[apply placed_at|]. split;[reflexivity|]. split.
  - exact (proj1 (proj2 (proj2 Table))).
  - destruct Held as (_ & _ & _ & Rows & Fit & _).
    exact (held_table _ _ _ _ _ _ Table Rows Fit).
Qed.

Definition received_terms (R : heap) tree rs :=
  outgoing R = Some tree /\
  forall a val p clear, expression (at_cell a) val = Some (NativeCxxValue.member p F_terms,clear) ->
    let after := begin_cell R a val in let q := next (space R) in
    addresses after (NativeCxxValue.member p F_terms) = Some q /\ outgoing after = None /\
    table_in (memory (space after)) q 0 tree /\ holds_terms (memory (space after)) tree rs.

Lemma placed_copy : forall E r h l t rs x after,
  spot_fetch h l = Some (expression_at t x) -> holds_terms (memory (blocks h)) t rs ->
  NativeCxxLogic.below (next (blocks h)) (memory (blocks h)) ->
  CP.copied E r h l = Some after ->
  match copy_refusal E (next (client h)) rs x with
  | Some _ => memory (space after) = memory (blocks h) /\ outgoing after = None
  | None => exists fresh, NativeKernelOrderedTableCopy.copy_of t fresh /\ received_terms after fresh rs
  end.
Proof.
  intros * Get Held Low Done.
  destruct (CP.carried_copy E r h l t rs x Get Held Low) as (y & R & Copied & Ok & Outcome).
  rewrite Done in Ok. injection Ok as <-.
  destruct Copied as (_ & _ & _ & _ & _ & End).
  destruct (copy_refusal _ _ _ _) as [err|].
  - destruct Outcome as (_ & _ & Same & Clear). exact (conj Same Clear).
  - destruct Outcome as (full & q & fresh & -> & Out & Copy & Rows & Space & Moved).
    destruct End as (other & z & u & Eq & _ & _ & Table & _).
    injection Eq as <- <-.
    exists fresh. split;[exact Copy|]. split;[exact Out|].
    intros a val p clear Read. cbv zeta. unfold begin_cell. rewrite Read.
    apply (taken_terms _ _ _ _ _ Out);rewrite Space.
    + exact (proj1 (proj2 (proj2 (proj2 Moved)))).
    + apply NativeKernelOrderedTableRemovePure.below_dropped.
      exact (proj2 (proj2 (proj2 (proj2 Table)))).
Qed.

Lemma acquire_prepared : forall u v e t w E src p x ds,
  copying u v = Some (E,src,p,x,ds) -> stepP (u,v) = Some (e,(t,w)) ->
  e = RequestAt (next src) 0 ds /\ prepare u v = Some (fst t) /\ snd t = (None,None).
Proof.
  intros [R [[[l y]|] prior]] [[[b [s q|E' m ctx st|s [platform [tau raw]]]] a rs u] n]
    e t w E src p x ds Active Step;try discriminate.
  destruct raw as [c K own h| | |];try discriminate.
  destruct c;try discriminate. injection Active as <- <- <- <- <-.
  match goal with Step : stepP (?r,?v) = _ |- _ =>
    assert (Pick : select (fst r) v = Some v) by (destruct n;reflexivity)
  end.
  unfold stepP in Step. rewrite Pick in Step.
  unfold P.stepP,P.A.stepP,loan_step in Step. cbn [P.A.active at_table calls_table snd] in Step.
  destruct b;destruct (prepare _ _) eqn:Do;try discriminate Step;
    injection Step as <- <- <-;repeat split;reflexivity.
Qed.

Lemma begin_committed : forall R pending b site a rs u n E tau val k K own h e t w,
  let v := here b site a rs u n E tau (Begin val k) K own h in
  stepP ((R,pending),v) = Some (e,(t,w)) ->
  e = BeginCell val /\ fst t = begin_cell R (next (client h)) val.
Proof.
  intros * Step. assert (Pick : select R v = Some v) by (destruct n;reflexivity).
  assert (Skip : prepare (R,pending) v = Some R) by (destruct pending as [[[l y]|] mark];reflexivity).
  unfold stepP in Step. change (fst (R,pending)) with R in Step. rewrite Pick,Skip in Step.
  unfold v,P.stepP,P.A.stepP,loan_step in Step. cbn [P.A.active at_table calls_table snd] in Step.
  destruct b;injection Step as <- <- <-;split;reflexivity.
Qed.

Lemma copied_argument : forall E r h l after,
  CP.copied E r h l = Some after ->
  exists tree rs x, spot_fetch h l = Some (expression_at tree x) /\
    holds_terms (memory (blocks h)) tree rs /\
    NativeCxxLogic.below (next (blocks h)) (memory (blocks h)).
Proof.
  intros * Run. unfold CP.copied,CP.evaluate in Run.
  revert Run. generalize (@eq_refl _ (CP.argument h l)) at 1.
  generalize (CP.argument h l) at 2 3. intros result Eq Run.
  destruct result as [[[tree rs] x]|];[|discriminate].
  exists tree,rs,x. exact (CP.argument_valid _ _ _ _ _ Eq).
Qed.

(* This inversion uses only the step that actually ran. In particular
   it does not depend on the receiver invariant being proved. *)
Theorem carried_header : forall u v e t w E src p x ds fresh,
  copying u v = Some (E,src,p,x,ds) -> stepP (u,v) = Some (e,(t,w)) ->
  outgoing (fst t) = Some fresh ->
  exists h l tree rs z, source_spot (fst u) src p x = Some (h,l) /\
    spot_fetch h l = Some (expression_at tree z) /\
    holds_terms (memory (space (fst u))) tree rs /\
    NativeKernelOrderedTableCopy.copy_of tree fresh /\
    received_terms (fst t) fresh rs.
Proof.
  intros * Active Step Owner.
  destruct (acquire_prepared _ _ _ _ _ _ _ _ _ _ Active Step) as (_ & Prepared & _).
  unfold prepare in Prepared. rewrite Active in Prepared.
  destruct (source_spot _ _ _ _) as [[h l]|] eqn:Spot;[|discriminate].
  destruct (copied_argument _ _ _ _ _ Prepared) as (tree & rs & z & Read & Held & Low).
  exists h,l,tree,rs,z. split;[reflexivity|]. split;[exact Read|].
  split;[now rewrite <- (numbered_donor _ _ _ _ _ _ Spot)|].
  pose proof (placed_copy _ _ _ _ _ _ _ _ Read Held Low Prepared) as Transfer.
  destruct (copy_refusal _ _ _ _).
  - rewrite (proj2 Transfer) in Owner. discriminate.
  - destruct Transfer as (other & Copied & Ready).
    rewrite (proj1 Ready) in Owner. injection Owner as <-. exact (conj Copied Ready).
Qed.

Theorem installed_owner : forall R fresh rows b site a rs u n E tau val k K own h e t w p clear,
  received_terms R fresh rows ->
  expression (at_cell (next (client h))) val = Some (NativeCxxValue.member p F_terms,clear) ->
  stepP ((R,(None,None)),here b site a rs u n E tau (Begin val k) K own h) = Some (e,(t,w)) ->
  e = BeginCell val /\ outgoing (fst t) = None /\
  addresses (fst t) (NativeCxxValue.member p F_terms) = Some (next (space R)) /\
  table_in (memory (space (fst t))) (next (space R)) 0 fresh /\
  holds_terms (memory (space (fst t))) fresh rows /\
  forall state, owner (fst t) state p rows.
Proof.
  intros * [_ Placed] Expr Step.
  destruct (begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step) as [Event Eq].
  destruct (Placed _ _ _ _ Expr) as (Addr & Cleared & Table & Held).
  rewrite Eq. split;[exact Event|]. split;[exact Cleared|]. split;[exact Addr|].
  split;[exact Table|]. split;[exact Held|]. intro state. left.
  exists (next (space R)),0,fresh. exact (conj Addr (conj Table Held)).
Qed.

(* The same receiver obligation as in from_receivers now also accounts
   for the actual constructor result at every reached allocation. *)
Theorem copy_on_run : receivers -> forall i sigma es u v e t w E src p x ds,
  ready i -> owed i -> fit (environment i) ->
  walk point event stepP (initial i sigma) es (u,v) ->
  copying u v = Some (E,src,p,x,ds) -> stepP (u,v) = Some (e,(t,w)) ->
  e = RequestAt (next src) 0 ds /\ snd t = (None,None) /\
  exists h l tree rs, source_spot (fst u) src p x = Some (h,l) /\
    spot_fetch h l = Some (expression_at tree x) /\
    holds_terms (memory (space (fst u))) tree rs /\
    ds = copy_needs (enc_expression rs x) /\
    match serve E (next src) 0 ds with
    | Some _ => memory (space (fst t)) = memory (space (fst u)) /\ outgoing (fst t) = None
    | None => exists fresh, NativeKernelOrderedTableCopy.copy_of tree fresh /\
                            received_terms (fst t) fresh rs
    end.
Proof.
  intros Sites i sigma es u v e t w E src p x ds Ready Ow Fit Run Copy Step.
  destruct (observed_prefix (receiver_members Sites) i sigma es u v Ready Ow Fit Run)
    as (pi & d & Past & View).
  destruct (dispatch_copies (acquired_owner (receiver_loads Sites)) i sigma Ready pi es u v d
    Run Past View E src p x ds Copy)
    as (h & l & tree & rs & Spot & Blocks & Clock & Read & Held & Low & Own & Need).
  destruct (acquire_prepared _ _ _ _ _ _ _ _ _ _ Copy Step) as (Ask & Prepared & Clear).
  split;[exact Ask|]. split;[exact Clear|].
  exists h,l,tree,rs. split;[exact Spot|]. split;[exact Read|]. split;[exact Held|]. split;[exact Need|].
  unfold prepare in Prepared. rewrite Copy,Spot in Prepared. rewrite <- Blocks in Held,Low |- *.
  pose proof (placed_copy _ _ _ _ _ _ _ _ Read Held Low Prepared) as Built.
  unfold copy_refusal in Built. rewrite Own,Clock,<- Need in Built. exact Built.
Qed.
