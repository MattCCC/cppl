From Stdlib Require Import List ZArith Arith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableProjection NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableLoan
  NativeUnrTableNames NativeUnrTableTree NativeUnrTableStorage NativeUnrTableRouting.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeKernelOrderedTableRemovePure
  NativeUnrTableCopyRun NativeUnrTableSubtractCopy NativeUnrTableSubtractRelease
  NativeUnrBufferSource NativeUnrTableMembers NativeUnrTableCallbacks.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module C := NativeUnrTableCopyRun.
Local Abbreviation apart B :=
  (NoDup (map fst (memory B)) /\ NativeCxxLogic.below (next B) (memory B)).
Local Abbreviation safe M n := (apart (State M n)).

Lemma cell_gone : forall a M n, safe M n -> safe (NativeCxxHeapLogic.drop a M) n.
Proof.
  intros a M n [ND Bound]. split.
  - exact (apart_dropped a _ ND).
  - exact (NativeKernelOrderedTableRemovePure.below_dropped n a M Bound).
Qed.

Lemma tree_gone : forall t M n, safe M n -> safe (NativeKernelOrderedTable.dropped t M) n.
Proof.
  induction t;intros M n Good;[exact Good|]. apply cell_gone,IHt1,IHt2,Good.
Qed.

Lemma values_gone : forall t M n, safe M n -> safe (clear_values t M) n.
Proof.
  induction t as [|l Left a key val height r Right];intros M n Good;[exact Good|].
  specialize (Left _ _ (Right _ _ Good)). cbn [clear_values]. apply cell_gone.
  repeat match goal with
    | |- context [match ?x with _ => _ end] => destruct x;try exact Left
  end. now apply tree_gone.
Qed.

Lemma reclaimed : forall entries a M n, safe M n -> safe (fold_left (reclaim a) entries M) n.
Proof.
  induction entries as [|[p q] entries IH];intros a M n Good;[exact Good|].
  cbn [fold_left]. apply IH. unfold reclaim.
  destruct (Nat.eqb _ _);[|exact Good]. destruct (read_table M q);[|exact Good].
  apply cell_gone. destruct (same_place _ _);[apply values_gone|apply tree_gone];exact Good.
Qed.

Lemma installed : forall r l t, apart (space r) -> apart (space (place_tree r l t)).
Proof.
  intros * Good. exact (numbered_placed (table_object t)
    (HStore (State [] 0) (State [] 0) (space r) (calls r) (claims r)) Good).
Qed.

Lemma fresh_cells : forall r a v, apart (space r) -> apart (space (begin_cell r a v)).
Proof.
  intros r a v Good. unfold begin_cell.
  destruct (expression (at_cell a) v) as [[p clear]|].
  - unfold take_tree. destruct (outgoing r);[|destruct clear];try apply installed;exact Good.
  - destruct v;try exact Good.
    + destruct (Pos.eqb _ _);[|exact Good]. unfold builder.
      set (h := HStore _ _ _ _ _).
      assert (Base : numbered h) by exact Good.
      change (numbered (Nat.iter 4 (placed (table_object Leaf)) h)).
      generalize 4. intro k. induction k;[exact Base|now apply numbered_placed].
    + destruct rows;[apply installed|];exact Good.
Qed.

Lemma moved_cells : forall v r l, apart (space r) -> apart (space (moved r l v)).
Proof.
  fix IH 1. intros v r l Good. destruct v;try exact Good.
  - destruct o as [body|];[exact (IH body _ _ Good)|exact Good].
  - destruct good;[exact (IH v _ _ Good)|exact Good].
  - cbn [moved]. unfold vacate. destruct (addresses r _) as [q|];[|exact Good].
    destruct (read_table _ _);[apply cell_gone|];exact Good.
Qed.

Lemma numbered_event : forall r p e, apart (space r) -> apart (space (client_event r p e)).
Proof.
  intros r [E [tau raw]] e Good. unfold client_event. cbn [snd].
  assert (End : forall a, apart (space (end_cell r a))).
  { intros a. exact (reclaimed (headers r) a _ _ Good). }
  destruct raw;try exact Good;destruct e;try exact Good;try apply End;
    try apply fresh_cells;try exact Good;destruct b;try exact Good;now apply moved_cells.
Qed.

Lemma evaluated : forall E h l y, numbered h -> C.evaluate E h l = Some y -> numbered_in y.
Proof.
  intros E h l y Good. unfold C.evaluate.
  generalize (@eq_refl _ (C.argument h l)) at 1.
  generalize (C.argument h l) at 2 3.
  intros result Eq. destruct result as [[[t rs] x]|];[|discriminate].
  cbn [C.evaluate_as]. intro End. injection End as <-. unfold C.last_state.
  match goal with |- context [Nat.iter ?n _ _] => generalize n end. intro n. induction n;[exact Good|].
  change (numbered_in (C.advance E (Nat.iter n (C.advance E) (NativeUnrTableSubtractCopy.copy_start h l)))).
  unfold C.advance at 1. match goal with |- context [tstep ?A ?B ?X] =>
    destruct (tstep A B X) as [[e z]|] eqn:Step end;[|exact IHn].
  exact (numbered_step _ _ _ _ _ Step IHn).
Qed.

Lemma copy_cells : forall E r h l t, numbered h -> C.copied E r h l = Some t -> apart (space t).
Proof.
  intros E r h l t Good Copy. unfold C.copied in Copy.
  destruct (C.evaluate E h l) as [y|] eqn:Run;[|discriminate].
  pose proof (evaluated _ _ _ _ Good Run) as Safe.
  unfold C.taken in Copy.
  repeat match type of Copy with
  | context [match ?a with _ => _ end] => destruct a;try discriminate
  end;injection Copy as <-;[apply cell_gone|];exact Safe.
Qed.

Lemma numbered_donor : forall r src p x h l, source_spot r src p x = Some (h,l) -> blocks h = space r.
Proof.
  intros * Spot. unfold source_spot in Spot.
  repeat match type of Spot with
  | context [match ?a with _ => _ end] => destruct a;try discriminate
  end;injection Spot as <- _;reflexivity.
Qed.

Lemma prepared_cells : forall u v t, prepare u v = Some t -> apart (space (fst u)) -> apart (space t).
Proof.
  intros u v t Prepared Prev. unfold prepare in Prepared.
  destruct (copying u v) as [[[[[E src] p] x] ds]|];[|now injection Prepared as <-].
  destruct (source_spot _ _ _ _) as [[h l]|] eqn:Found;[|discriminate].
  eapply copy_cells;[|exact Prepared].
  unfold numbered. now rewrite (numbered_donor _ _ _ _ _ _ Found).
Qed.

Local Ltac source_cases Step :=
  repeat lazymatch type of Step with
  | (match ?w with _ => _ end = _) => destruct w
  | (None = Some _) => discriminate Step
  end.

Lemma assigned_site : forall s p w x, dispatch_site s p = Some (w,x) ->
  apart (node_store s) -> numbered_in x.
Proof.
  intros s p w x Launch Good.
  unfold dispatch_site in Launch.
  source_cases Launch.
  all: try unfold iterator_site in Launch;try unfold insert_site in Launch;
    try unfold query_site in Launch;try unfold term_site in Launch;
    cbn [snd] in Launch;source_cases Launch.
  all: injection Launch as _ <-;exact Good.
Qed.

Definition numbered_cursor st :=
  match st with
  | InTable _ _ x => numbered_in x
  | InComparator h _ _ _ => numbered h
  end.

Lemma numbered_callback : forall n h k K d, numbered h ->
  numbered_cursor (after_callback n h k K d).
Proof.
  intros * Good. unfold after_callback.
  repeat lazymatch goal with
    | |- numbered_cursor (match ?w with _ => _ end) => destruct w
  end;exact Good.
Qed.

Lemma numbered_relay : forall E n h k K d e z,
  relay E n h k K d = Some (e,z) -> numbered h -> numbered_cursor z.
Proof.
  intros * Step Good. unfold relay in Step.
  destruct (step _ _ _ _ _) as [[a y]|];[|discriminate].
  injection Step as _ <-. now apply numbered_callback.
Qed.

Lemma cursor_step : forall E ctx st e z, table_step E ctx st = Some (e,z) ->
  numbered_cursor st -> numbered_cursor z.
Proof.
  intros E ctx [c sigma x|h k K d] e z Step Good.
  - cbn [table_step] in Step.
    destruct (tstep _ _ _) as [[a y]|] eqn:One.
    + injection Step as _ <-. exact (numbered_step _ _ _ _ _ One Good).
    + unfold ask_at in Step. source_cases Step. eapply numbered_relay;[exact Step|exact Good].
  - exact (numbered_relay _ _ _ _ _ _ _ _ Step Good).
Qed.

Definition numbered_segment x :=
  match x with
  | AtSite s _ | AtClient s _ => apart (node_store s)
  | AtText _ _ _ st => numbered_cursor st
  end.

Lemma numbered_receive : forall E w st s p,
  receive E w st = Some (s,p) -> numbered_cursor st -> apart (node_store s).
Proof.
  intros E w [c tau x|] s p Step Good;[|discriminate].
  change (receive_site E tau w x = Some (s,p)) in Step.
  unfold receive_site in Step. source_cases Step.
  all: unfold resume_site in Step;source_cases Step;
    destruct (suspended_locals w);injection Step as <- _;exact Good.
Qed.

Lemma segment_cells : forall x e y, segment_step x = Some (e,y) ->
  numbered_segment x -> numbered_segment y.
Proof.
  intros [s p|E w ctx st|s p] e y Step Good;[| |discriminate].
  - cbn [segment_step] in Step. unfold launch_site in Step.
    destruct (dispatch_site s p) as [[m init]|] eqn:Dispatch;[|discriminate].
    destruct (tstep _ _ _) as [[a z]|] eqn:Run;[|discriminate].
    source_cases Step. injection Step as _ <-.
    exact (numbered_step _ _ _ _ _ Run (assigned_site _ _ _ _ Dispatch Good)).
  - cbn [segment_step] in Step. destruct (table_step E ctx st) as [[a z]|] eqn:Run;[|discriminate].
    injection Step as _ <-. pose proof (cursor_step _ _ _ _ _ Run Good) as At.
    unfold deliver. destruct (receive E w z) as [[t q]|] eqn:Reply;[|exact At].
    exact (numbered_receive _ _ _ _ _ Reply At).
Qed.

Lemma write_cells : forall s d v t, write_through s d v = Some t ->
  apart (node_store s) -> apart (node_store t).
Proof.
  intros * Step Good. unfold write_through in Step.
  repeat lazymatch type of Step with
  | (match spot_assign ?b ?h ?l ?x with _ => _ end = _) => fail 0
  | (match ?w with _ => _ end = _) => destruct w
  | (None = Some _) => discriminate Step
  end.
  destruct (spot_assign _ _ _ _) as [h|] eqn:Assign;[|discriminate].
  injection Step as <-. exact (numbered_assign _ _ _ _ _ Assign Good).
Qed.

Lemma forward_cells : forall b x e z, forward b (segment_step x) = Some (e,z) ->
  numbered_segment x -> numbered_segment (snd z).
Proof.
  intros * Step Good. unfold forward in Step.
  destruct (segment_step x) as [[a y]|] eqn:Run;[|discriminate].
  injection Step as _ <-. exact (segment_cells _ _ _ Run Good).
Qed.

Lemma loan_cells : forall x e z, loan_step x = Some (e,z) ->
  numbered_segment (snd x) -> numbered_segment (snd z).
Proof.
  intros [b [s p|E w ctx st|s p]] e z Step Good.
  - exact (forward_cells b (AtSite s p) _ _ Step Good).
  - exact (forward_cells b (AtText E w ctx st) _ _ Step Good).
  - unfold loan_step in Step. destruct (at_table p);
      [exact (forward_cells _ (AtSite s p) _ _ Step Good)|].
    destruct (B.stepP p) as [[a q]|];[|discriminate].
    destruct b,a;try (injection Step as _ <-;exact Good).
    destruct b;[injection Step as _ <-;exact Good|].
    destruct (write_through _ _ _) as [t|] eqn:Write;[|discriminate].
    injection Step as _ <-. exact (write_cells _ _ _ _ Write Good).
Qed.

Definition active_ok v := numbered_segment (snd (A.active (fst (v : P.point)))).
Definition named (y : point) := apart (space (fst (fst y))) /\ active_ok (snd y).

Lemma table_cells : forall v e w, P.stepP v = Some (e,w) -> active_ok v -> active_ok w.
Proof.
  intros [y n] e w Step Good. unfold P.stepP,P.A.stepP in Step.
  destruct (loan_step (A.active y)) as [[j a]|] eqn:Loan;[|discriminate].
  injection Step as _ <-. pose proof (loan_cells _ _ _ Loan Good) as Safe.
  destruct a as [b [s p|E m ctx st|s p]];exact Safe.
Qed.

Lemma selected_cells : forall r v a, select r v = Some a ->
  apart (space r) -> active_ok v -> active_ok a.
Proof.
  intros * Step Good Prev. unfold select in Step. destruct (calling v) as [p|];[|now injection Step as <-].
  destruct (locate r p) as [s|] eqn:Here;[|discriminate]. injection Step as <-.
  unfold locate in Here. source_cases Here. injection Here as <-. exact Good.
Qed.

Lemma committed_cells : forall r v e w, apart (space r) -> active_ok w -> apart (space (commit r v e w)).
Proof.
  intros r v e w Good After. unfold commit. unfold active_ok in After.
  destruct (A.active (fst v)) as [b [s p|E ctx j st|s p]],(snd (A.active (fst w)));
    try exact Good;try exact After.
  destruct b;[|exact (numbered_event r p e Good)].
  destruct e;try exact (numbered_event _ _ _ Good).
  destruct b;[exact (numbered_event _ _ _ Good)|exact After].
Qed.

Theorem named_step : forall y e z, stepP y = Some (e,z) -> named y -> named z.
Proof.
  intros [r v] e z Step [Good Prev]. unfold stepP in Step.
  destruct (select _ _) as [x|] eqn:Choice;[|discriminate].
  destruct (P.stepP x) as [[j w]|] eqn:Inside;[|discriminate].
  destruct (prepare r v) as [t|] eqn:Build;[|discriminate].
  injection Step as _ <-.
  pose proof (table_cells _ _ _ Inside (selected_cells _ _ _ Choice Good Prev)) as After.
  split;[|exact After]. cbn [fst]. unfold finish_event.
  destruct (returning_local _ _ _) as [l|].
  - exact (reclaimed (headers (moved t l VMoved)) (root l) _ _
      (moved_cells _ _ _ (prepared_cells _ _ _ Build Good))).
  - exact (committed_cells t x j w (prepared_cells _ _ _ Build Good) After).
Qed.

Theorem numbered_run : forall i sigma es r v,
  walk point event stepP (initial i sigma) es (r,v) ->
  NoDup (map fst (memory (space (fst r)))) /\
  NativeCxxLogic.below (next (space (fst r))) (memory (space (fst r))).
Proof.
  assert (Keep : forall start es z, walk point event stepP start es z -> named start -> named z).
  { intros * Run. induction Run as [y|x e y fs z Step Tail IH];intro Prev.
    - exact Prev.
    - exact (IH (named_step _ _ _ Step Prev)). }
  intros * Run. refine (proj1 (Keep _ _ _ Run _)).
  split;split;[constructor|apply NativeCxxLogic.below_nil|constructor|apply NativeCxxLogic.below_nil].
Qed.
