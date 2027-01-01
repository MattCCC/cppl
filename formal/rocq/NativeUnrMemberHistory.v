(* The member bodies preserve the joint origin of both classes. A
   constructor can hand its result to a later call. A failed copy
   does not advance either object to a new value. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxTokens NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelContext NativeKernelDefinitions
  KernelEntry NativeObligations NativeKernelReachedTokens NativeUnrTarget
  NativeUnrMachine NativeUnrRealize NativeUnrRun NativeUnrRevisionHistory NativeKernelCapabilityMembers.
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
  end /\ forall t, ends_on o t -> reached s -> reached t /\ next s <= next t.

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
  assert (After : forall t, ends_on o t -> reached (State M n) -> reached t /\ n <= next t).
  { intros t End R. exact (resumes _ _ _ _ _ _ _ (kernel_keeps (choosing_as E) d) R Args Ends End). }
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

Lemma next_member : forall E s i args es o u, reached s -> operation (memory s) i args ->
  runs E kernel_enter kernel_open (member_start s i args) es (Stopped o) -> resume o u ->
  reached u /\ next s <= next u /\ from_store (memory s) (memory u).
Proof.
  intros E s i args es o u R Op Run Use.
  destruct (run_member E s i args (reached_cells_below _ R) Op) as (out & Steps).
  destruct (leads_ends _ _ _ _ _ _ Steps _ _ Run) as [<- [Good Next]].
  assert (Keep : forall t, kept_by (origin (memory s)) (memory s) (memory t) -> from_store (memory s) (memory t)).
  { intros t K a [g v] L. destruct (K _ _ L) as [Old|New]; [right; right; now exists a, g|exact New]. }
  destruct Use as [t r|t v|t e]; destruct (Next t eq_refl R) as [Rt Le].
  - exact (conj Rt (conj Le (Keep t (proj1 Good)))).
  - destruct Good as [Old Val]. specialize (Val v eq_refl). split.
    + apply reached_keep; [exact Rt|]. intros k C. exact (Nat.lt_le_trans _ _ _ (origin_passes s v R Val k C) Le).
    + split; [exact (Nat.le_trans _ _ _ Le (Nat.le_succ_diag_r _))|].
      intros a c L. cbn [born memory lookup] in L.
      destruct (Nat.eqb a (next t)); [injection L as <-; exact Val|exact (Keep _ Old _ _ L)].
  - split; [exact Rt|]. split; [exact Le|]. rewrite (proj2 Good). apply Keep. apply kept_same.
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

Theorem members_preserve : forall s t, reached s -> member_history s t ->
  reached t /\ next s <= next t /\ from_store (memory s) (memory t).
Proof.
  intros s t R H. induction H as [|E t i args es o u H [Rt [Le Old]] Op Run Use|
    E t a g x n failure keep _ [Rt [Le Old]] Get Run Save|t a u H [Rt [Le Old]] Rel].
  - split; [exact R|]. split; [reflexivity|]. intros a [g v] L. right; right. now exists a, g.
  - destruct (next_member _ _ _ _ _ _ _ Rt Op Run Use) as (Ru & Later & New).
    split; [exact Ru|]. split; [exact (Nat.le_trans _ _ _ Le Later)|].
    intros a c L. exact (origin_trans _ _ _ Old (New a c L)).
  - pose proof (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ Rt)) as Bound.
    pose proof (keeps_copy E (next t) x (Bound a _ Get) 0 t _ (le_n _) Bound (Run 0)) as Step.
    assert (Lt : next t <= n).
    { destruct failure; [exact (proj1 (proj2 Step))|exact (proj1 (proj2 (proj1 Step)))]. }
    pose proof (proj1 (resume_unchanged t (State (memory t) n) Rt eq_refl Lt)) as Ru.
    destruct keep; [|exact (conj Ru (conj (Nat.le_trans _ _ _ Le Lt) Old))].
    specialize (Save eq_refl). subst failure. split.
    + apply reached_keep; [exact Ru|]. intros k C.
      exact (Nat.lt_le_trans _ _ _ (reached_below _ Rt _ _ Get k C) Lt).
    + split; [exact (Nat.le_trans _ _ _ (Nat.le_trans _ _ _ Le Lt) (Nat.le_succ_diag_r n))|].
      intros b c L. cbn [after_copy born memory lookup next] in L.
      destruct (Nat.eqb b n); [injection L as <-; exact (Old _ _ Get)|exact (Old _ _ L)].
  - split; [exact (reached_end _ _ _ Rt Rel)|].
    unfold release in Rel. destruct (memory t) as [|[b c] M] eqn:Mem; [discriminate|].
    destruct (Nat.eqb a b); [|discriminate]. injection Rel as <-. split; [exact Le|].
    intros d k L. destruct (Nat.eqb_spec d b) as [->|Ne].
    + pose proof (reached_distinct _ Rt) as D. rewrite Mem in D. inversion D as [|? ? Not _].
      exfalso. exact (Not (lookup_root b M k L)).
    + apply (Old d k). cbn [lookup]. rewrite (proj2 (Nat.eqb_neq _ _) Ne). exact L.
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
