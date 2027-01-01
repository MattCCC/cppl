(* The member bodies preserve the joint origin of both classes. A
   constructor can hand its result to a later call. A failed copy
   does not advance either object to a new value. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxTokens NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelContext NativeKernelDefinitions
  KernelEntry NativeObligations NativeKernelReachedTokens NativeUnrTarget
  NativeUnrMachine NativeUnrRealize NativeUnrRun NativeUnrRevisionHistory NativeKernelCapabilityMembers.
From CppL Require Import NativeKernelStackOwners.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Fit is needed only for a copy from a different object. Self
   assignment and construction need no second object. *)
Inductive operation (M : heap) : positive -> list rv -> Prop :=
| ContextCopyAssign a b ga gb ds r ds' r' :
  lookup a M = Some (Cell ga (enc_context ds r)) -> lookup b M = Some (Cell gb (enc_context ds' r')) ->
  a <> b -> context_fits ds' ->
  operation M (header "Context::operator=" 0) [RLoc (at_cell a); RLoc (at_cell b)]
| ContextMoveAssign a b ga gb ds r ds' r' :
  lookup a M = Some (Cell ga (enc_context ds r)) -> lookup b M = Some (Cell gb (enc_context ds' r')) -> a <> b ->
  operation M (header "Context::operator=" 1) [RLoc (at_cell a); RMove (at_cell b)]
| ContextCopySelf a ga ds r :
  lookup a M = Some (Cell ga (enc_context ds r)) ->
  operation M (header "Context::operator=" 0) [RLoc (at_cell a); RLoc (at_cell a)]
| ContextMoveSelf a ga ds r :
  lookup a M = Some (Cell ga (enc_context ds r)) ->
  operation M (header "Context::operator=" 1) [RLoc (at_cell a); RMove (at_cell a)]
| ContextCopy b gb ds' r' :
  lookup b M = Some (Cell gb (enc_context ds' r')) -> context_fits ds' ->
  operation M (header "Context::defaulted constructor" 0) [RLoc (at_cell b)]
| ContextMove b gb ds' r' :
  lookup b M = Some (Cell gb (enc_context ds' r')) ->
  operation M (header "Context::constructor" 0) [RMove (at_cell b)]
| AcceptanceCopyAssign a b ga gb p r v p' r' v' :
  lookup a M = Some (Cell ga (acceptance_object p r v)) -> lookup b M = Some (Cell gb (acceptance_object p' r' v')) ->
  a <> b -> proposition_object p -> proposition_object p' -> copying p' = CopyOk ->
  operation M (acceptance_member "Acceptance::operator=" 0) [RLoc (at_cell a); RLoc (at_cell b)]
| AcceptanceMoveAssign a b ga gb p r v p' r' v' :
  lookup a M = Some (Cell ga (acceptance_object p r v)) -> lookup b M = Some (Cell gb (acceptance_object p' r' v')) ->
  a <> b -> proposition_object p -> proposition_object p' ->
  operation M (acceptance_member "Acceptance::operator=" 1) [RLoc (at_cell a); RMove (at_cell b)]
| AcceptanceCopySelf a ga p r v :
  lookup a M = Some (Cell ga (acceptance_object p r v)) ->
  operation M (acceptance_member "Acceptance::operator=" 0) [RLoc (at_cell a); RLoc (at_cell a)]
| AcceptanceMoveSelf a ga p r v :
  lookup a M = Some (Cell ga (acceptance_object p r v)) ->
  operation M (acceptance_member "Acceptance::operator=" 1) [RLoc (at_cell a); RMove (at_cell a)]
| AcceptanceCopy b gb p' r' v' :
  lookup b M = Some (Cell gb (acceptance_object p' r' v')) -> proposition_object p' -> copying p' = CopyOk ->
  operation M (acceptance_member "Acceptance::defaulted constructor" 0) [RLoc (at_cell b)]
| AcceptanceMove b gb p' r' v' :
  lookup b M = Some (Cell gb (acceptance_object p' r' v')) -> proposition_object p' ->
  operation M (acceptance_member "Acceptance::constructor" 0) [RMove (at_cell b)].

Definition origin M v :=
  v = enc_context [] None \/ v = emptied \/ exists a g, lookup a M = Some (Cell g v).

Definition inherited M t r :=
  kept_by (origin M) M (memory t) /\ forall x, r = RVal x -> origin M x.

Local Ltac old_object :=
  unfold origin; first [left; reflexivity | right; left; reflexivity |
    right; right; eexists; eexists; eassumption].

Local Ltac inherit_from spec :=
  eapply wp_mono; [apply spec; assumption | unfold inherited; kept_tac old_object |
    intros t e R; first [contradiction R | exact (conj (proj1 R) (proj1 (proj2 R))) ]].

Lemma member_source : forall E M n i args,
  below n M -> operation M i args ->
  wp (kernel E i args) (inherited M) (fun t e => only_allocation e /\ memory t = M) (State M n).
Proof.
  intros E M n i args B Op. destruct Op.
  - inherit_from (copy_assign_other E a b ga gb ds r ds' r' M n).
  - inherit_from (move_assign_other E a b ga gb ds r ds' r' M n).
  - inherit_from (copy_assign_self E a ga ds r M n).
  - inherit_from (move_assign_self E a ga ds r M n).
  - inherit_from (copy_construct E b gb ds' r' M n).
  - inherit_from (move_construct E b gb ds' r' M n).
  - inherit_from (acceptance_copy_assign_other E a b ga gb p r v p' r' v' M n).
  - inherit_from (acceptance_move_assign_other E a b ga gb p r v p' r' v' M n).
  - inherit_from (acceptance_copy_assign_self E a ga p r v M n).
  - inherit_from (acceptance_move_assign_self E a ga p r v M n).
  - inherit_from (acceptance_copy_construct E b gb p' r' v' M n).
  - inherit_from (acceptance_move_construct E b gb p' r' v' M n).
Qed.

Definition member_start s i args := Running (Invoke i args Return) [] s.
Definition member_exit E s es o :=
  match o with
  | Returned t r => inherited (memory s) t r
  | Raised t e => caused E es e /\ memory t = memory s
  | _ => False
  end /\ forall t, ends_on o t -> state_under s -> later s t.

Theorem run_member : forall E s i args,
  below (next s) (memory s) -> operation (memory s) i args ->
  exists o, leads E kernel_enter kernel_open (fun es => member_exit E s es o)
    (member_start s i args) (Stopped o).
Proof.
  intros E [M n] i args B Op.
  destruct (member_source (choosing_as E) M n i args B Op) as (o & [d Ends] & Good).
  specialize (Ends d (le_n d)).
  pose proof (call_runs E _ _ _ _ _ Ends) as Steps.
  assert (Args : rvs_under n args) by (destruct Op; repeat constructor).
  assert (After : forall t, ends_on o t -> state_under (State M n) -> later (State M n) t).
  { intros t End Bnd.
    pose proof (kernel_keeps (choosing_as E) d _ _ _ Args d (State M n) _ (le_n n) Bnd Ends) as Keep.
    destruct o; try contradiction End; cbn [ends_on] in End; subst t; [exact (proj1 Keep)|exact Keep]. }
  exists o. destruct o as [t r|t e| |]; try contradiction Good.
  - eapply leads_weaken; [exact Steps|]. intros es _. exact (conj Good After).
  - eapply leads_weaken; [exact Steps|]. intros es Paid.
    exact (conj (conj (Paid (proj1 Good)) (proj2 Good)) After).
Qed.

(* Each object after the operation is an object from before, or one
   of the two empty states. This also accounts for a constructor result. *)
Definition from_store M N := forall a c, lookup a N = Some c -> origin M (contents c).

Lemma origin_trans : forall M N x, from_store M N -> origin N x -> origin M x.
Proof.
  intros M N x All [->|[->|(a & g & L)]]; [now left|now right; left|exact (All _ _ L)].
Qed.

Lemma origin_passes : forall s x, reached s -> origin (memory s) x ->
  forall token, carries token x = true -> token < next s.
Proof.
  intros s x R [->|[->|(a & g & L)]] token C; try discriminate C.
  exact (reached_below _ R _ _ L token C).
Qed.

Inductive resume : outcome state rv -> state -> Prop :=
| Ignore t r : resume (Returned t r) t
| Save t v : resume (Returned t (RVal v)) (born v t)
| Catch t e : resume (Raised t e) t.

(* A hidden cell can be exposed by the very next release. Carry the
   property over all stored values, using the frame for hidden cells. *)
Lemma all_cells : forall (P : value -> Prop) M N seen,
  NativeCxxTokens.shadows seen N = NativeCxxTokens.shadows seen M ->
  (forall a c, ~ In a seen -> lookup a N = Some c -> P (contents c)) ->
  Forall P (cell_values M) ->
  Forall P (cell_values N).
Proof.
  intros P M. induction M as [|[a c] M IH]; intros [|[b d] N] seen Eq Read All;
    cbn [NativeCxxTokens.shadows] in Eq; try discriminate; [constructor|].
  injection Eq as E H Tail. subst b.
  constructor.
  - destruct (existsb (Nat.eqb a) seen) eqn:Seen.
    + injection H as ->. exact (Forall_inv All).
    + apply (Read a d); [intro Here; apply NativeCxxTokens.seen_iff in Here; congruence|].
      cbn [lookup]. now rewrite Nat.eqb_refl.
  - refine (IH N (a :: seen) Tail _ (Forall_inv_tail All)).
    intros b cell Not Found. apply (Read b); [intro Here; apply Not; now right|].
    cbn [lookup]. destruct (Nat.eqb_spec b a) as [->|_]; [exfalso; apply Not; now left|exact Found].
Qed.

Definition stored_values (P : value -> Prop) s :=
  below (next s) (memory s) /\
  Forall (fun v => value_under (next s) v /\ P v) (cell_values (memory s)).

Definition preserves_store (P : value -> Prop) s t :=
  stored_values P t /\ next s <= next t /\ (reached s -> reached t).

Lemma stored_read : forall P s, stored_values P s ->
  forall a c, lookup a (memory s) = Some c -> value_under (next s) (contents c) /\ P (contents c).
Proof.
  intros P s [_ All] a c L. exact (proj1 (Forall_forall _ _) All _ (present_owner _ _ _ L)).
Qed.

Lemma stored_under : forall P s, stored_values P s -> state_under s.
Proof. intros P s H a c L. exact (proj1 (stored_read _ _ H _ _ L)). Qed.

Lemma stored_reached : forall (P : value -> Prop) s, reached s ->
  (forall a c, lookup a (memory s) = Some c -> P (contents c)) -> stored_values P s.
Proof.
  intros P s R Holds. split; [exact (reached_cells_below _ R)|].
  apply Forall_forall. intros x InX. apply in_map_iff in InX as ([a c] & <- & InC).
  pose proof (NativeKernelCallPoints.lookup_object _ _ _ (reached_distinct _ R) InC) as L.
  exact (conj (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ R) _ _ L) (Holds _ _ L)).
Qed.

Lemma stored_later : forall P (Q : value -> Prop) s t, stored_values P s -> later s t ->
  (forall v, P v -> Q v) ->
  (forall a c, lookup a (memory t) = Some c -> Q (contents c)) -> preserves_store Q s t.
Proof.
  intros P Q s t [Low All] (Bound & Time & Cells) Old New. split.
  - split; [exact (below_objects _ _ _ _ Low (NativeKernelTokens.frame_objects _ _ Cells) Time)|].
    refine (all_cells (fun v => value_under (next t) v /\ Q v) _ _ [] Cells _ _).
    + intros a c _ L. exact (conj (Bound _ _ L) (New _ _ L)).
    + eapply Forall_impl; [|exact All]. intros v [B H]. exact (conj (under_mono _ _ _ Time B) (Old _ H)).
  - split; [exact Time|]. intro R.
    exact (proj1 (NativeCxxCallPoints.kept_on _ (NativeKernelCallPoints.reached_stores (next s)) s t
      (conj R (le_n _)) (conj Bound (conj Time Cells)))).
Qed.

Lemma stored_unchanged : forall P (Q : value -> Prop) s t,
  stored_values P s -> memory t = memory s -> next s <= next t ->
  (forall v, P v -> Q v) -> preserves_store Q s t.
Proof.
  intros P Q s t All Mem Time Grow. apply (stored_later P _ _ _ All); [|exact Grow|].
  - split; [unfold state_under; rewrite Mem; exact (heap_mono _ _ _ Time (stored_under _ _ All))|].
    split; [exact Time|now rewrite Mem].
  - intros a c L. rewrite Mem in L. exact (Grow _ (proj2 (stored_read _ _ All _ _ L))).
Qed.

Lemma stored_born : forall P s t v, preserves_store P s t -> value_under (next t) v -> P v ->
  preserves_store P s (born v t).
Proof.
  intros P s t v ([Low All] & Le & Reach) B V. split.
  - split; cbn [born memory next].
    + apply below_cons; [exact (below_later _ _ _ Low (Nat.le_succ_diag_r _))|apply Nat.lt_succ_diag_r].
    + constructor; [|eapply Forall_impl; [|exact All]].
      * exact (conj (under_mono _ _ _ (Nat.le_succ_diag_r _) B) V).
      * intros x [U X]. exact (conj (under_mono _ _ _ (Nat.le_succ_diag_r _) U) X).
  - split; [exact (Nat.le_trans _ _ _ Le (Nat.le_succ_diag_r _))|].
    intro R. apply reached_keep; [exact (Reach R)|].
    intros k. rewrite NativeKernelTokens.carries_same. apply B.
Qed.

Lemma stored_then : forall P Q s t u, preserves_store P s t -> preserves_store Q t u -> preserves_store Q s u.
Proof.
  intros P Q s t u (_ & L & R) (Hold & N & S).
  exact (conj Hold (conj (Nat.le_trans _ _ _ L N) (fun H => S (R H)))).
Qed.

Lemma member_store : forall P E s i args es o u, stored_values P s ->
  P (enc_context [] None) -> P emptied -> operation (memory s) i args ->
  runs E kernel_enter kernel_open (member_start s i args) es (Stopped o) -> resume o u ->
  preserves_store P s u.
Proof.
  intros P E s i args es o u All Empty Moved Op Run Use.
  destruct (run_member E s i args (proj1 All) Op) as (out & Steps).
  destruct (leads_ends _ _ _ _ _ _ Steps _ _ Run) as [<- [Good Next]].
  assert (From : forall v, origin (memory s) v -> value_under (next s) v /\ P v).
  { intros v [->|[->|(b & j & L)]].
    - split; [apply under_free; reflexivity|exact Empty].
    - split; [apply under_free; reflexivity|exact Moved].
    - exact (stored_read _ _ All _ _ L). }
  assert (Keep : forall t, later s t -> kept_by (origin (memory s)) (memory s) (memory t) ->
    preserves_store P s t).
  { intros t Lt K. refine (stored_later _ _ _ _ All Lt (fun _ H => H) _).
    intros a c L. destruct (K _ _ L) as [Old|New];
      [exact (proj2 (stored_read _ _ All _ _ Old))|exact (proj2 (From _ New))]. }
  destruct Use as [t r|t v|t e]; specialize (Next t eq_refl (stored_under _ _ All)).
  - exact (Keep t Next (proj1 Good)).
  - destruct Good as [Old Val]. destruct (From _ (Val _ eq_refl)) as [B V].
    exact (stored_born _ _ _ _ (Keep t Next Old) (under_mono _ _ _ (proj1 (proj2 Next)) B) V).
  - apply Keep; [exact Next|]. rewrite (proj2 Good). apply kept_same.
Qed.

(* A named return may copy the object instead of moving it. Its
   constructor can raise before the caller acquires a second object. *)
Definition copied_to t (x : value) n (failure : option exception_kind) : outcome state value :=
  let u := State (memory t) n in
  match failure with None => Returned u x | Some ex => Raised u ex end.

Definition after_copy t x n (keep : bool) :=
  let u := State (memory t) n in if keep then born x u else u.

Inductive member_history (s : state) : state -> Prop :=
| Initial : member_history s s
| Perform E t i args es o u : member_history s t -> operation (memory t) i args ->
    runs E kernel_enter kernel_open (member_start t i args) es (Stopped o) -> resume o u ->
    member_history s u
| Duplicate E t a g x n failure keep :
    member_history s t -> lookup a (memory t) = Some (Cell g x) ->
    (forall d, NativeCxxMachine.copy E x d t = Some (copied_to t x n failure)) ->
    (keep = true -> failure = None) ->
    member_history s (after_copy t x n keep)
| Retire t a u : member_history s t -> release a t = Some u -> member_history s u.

Theorem stored_members : forall P s t, stored_values P s ->
  P (enc_context [] None) -> P emptied -> member_history s t -> preserves_store P s t.
Proof.
  intros P s t Initial Empty Moved H.
  induction H as [|E t i args es o u _ Step Op Run Use|
    E t a g x n failure keep _ Step Get Run Save|t a u _ Step Rel].
  - exact (conj Initial (conj (le_n _) (fun H => H))).
  - exact (stored_then _ _ _ _ _ Step (member_store _ _ _ _ _ _ _ _ (proj1 Step) Empty Moved Op Run Use)).
  - destruct (stored_read _ _ (proj1 Step) _ _ Get) as [B X].
    pose proof (keeps_copy E (next t) x B 0 t _ (le_n _) (stored_under _ _ (proj1 Step)) (Run 0)) as Copy.
    assert (Lt : next t <= n).
    { destruct failure; [exact (proj1 (proj2 Copy))|exact (proj1 (proj2 (proj1 Copy)))]. }
    pose proof (stored_unchanged P P t (State (memory t) n) (proj1 Step) eq_refl Lt (fun _ H => H)) as At.
    refine (stored_then _ _ _ _ _ Step _). destruct keep; [|exact At].
    exact (stored_born P _ _ x At (under_mono _ _ _ Lt B) X).
  - refine (stored_then _ _ _ _ _ Step _). split.
    + destruct (proj1 Step) as [Low All].
      unfold release in Rel. destruct (memory t) as [|[b c] M] eqn:Mem; [discriminate|].
      destruct (Nat.eqb a b); [|discriminate]. injection Rel as <-. split; [|exact (Forall_inv_tail All)].
      intros d obj L. destruct (root_lookup d ((b,c) :: M) (or_intror (lookup_root _ _ _ L))) as [w W].
      exact (Low _ _ W).
    + split.
      * unfold release in Rel. destruct (memory t) as [|[b c] M]; [discriminate|].
        destruct (Nat.eqb a b); [|discriminate]. now injection Rel as <-.
      * intro R. exact (reached_end _ _ _ R Rel).
Qed.

Theorem members_preserve : forall s t, reached s -> member_history s t ->
  reached t /\ next s <= next t /\ from_store (memory s) (memory t).
Proof.
  intros s t R H.
  assert (Hold : stored_values (origin (memory s)) s).
  { apply stored_reached; [exact R|]. intros a [g v] L. right; right. now exists a, g. }
  destruct (stored_members _ _ _ Hold (or_introl eq_refl) (or_intror (or_introl eq_refl)) H)
    as (All & Time & After).
  split; [exact (After R)|]. split; [exact Time|].
  intros a c L. exact (proj2 (stored_read _ _ All _ _ L)).
Qed.

Lemma next_member : forall E s i args es o u, reached s -> operation (memory s) i args ->
  runs E kernel_enter kernel_open (member_start s i args) es (Stopped o) -> resume o u ->
  reached u /\ next s <= next u /\ from_store (memory s) (memory u).
Proof.
  intros E s i args es o u R Op Run Use.
  exact (members_preserve _ _ R (Perform _ _ _ _ _ _ _ _ (Initial _) Op Run Use)).
Qed.

Corollary members_preserve_claims : forall s t a c v r,
  reached s -> member_history s t -> lookup a (memory t) = Some c ->
  claim (contents c) = Some (v,r) ->
  exists b old, lookup b (memory s) = Some old /\ contents old = contents c.
Proof.
  intros s t a c v r R H L Claim.
  destruct (proj2 (proj2 (members_preserve _ _ R H)) a c L) as [E|[E|(b & g & Old)]].
  - rewrite E in Claim. discriminate.
  - rewrite E in Claim. discriminate.
  - exists b, (Cell g (contents c)). auto.
Qed.
