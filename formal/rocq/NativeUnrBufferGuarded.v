(* The concrete simulation uses tags and accounts for its client steps.
   Carry both on the source prefixes as well. A member can temporarily
   hold one grant, and it has a Caller immediately underneath. *)
From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelEncoding NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrBufferJoin NativeUnrBufferCalls NativeUnrBufferHost NativeUnrBufferEndpoint
  NativeUnrBufferAgreement NativeUnrBufferTags NativeUnrBufferSteps
  NativeUnrBufferStack NativeUnrBufferClosures NativeUnrBufferProtection NativeUnrBufferGrants
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferMemberAccess NativeUnrScope.
From CppL Require NativeUnrRun.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Definition listed (G : O.ghost) (a : nat) := existsb (Nat.eqb a) (O.objects G).
Lemma listed_in : forall G a, listed G a = true <-> In a (O.objects G).
Proof.
  intros G a. unfold listed. rewrite existsb_exists. split.
  - intros (b & H & E). now apply Nat.eqb_eq in E as ->.
  - intro H. exists a. exact (conj H (Nat.eqb_refl a)).
Qed.

Definition released_grant G :=
  O.Ghost (O.given G) (O.objects G) (tl (O.grants G)).

(* The remaining client obligation uses the actual heap and all the
   actual grants. It is vacuous for a member holding its receiver. *)
Definition client_access := forall i G sigma c K s p, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G (sigma,Running c K s) ->
  accounts (listed G) G -> tagged (listed G) (memory s) ->
  reads_writes c p -> active i G K s p -> succeeds (memory s) c p -> False.

Lemma outside_access : client_access -> forall i G sigma c K s, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G (sigma,Running c K s) ->
  accounts (listed G) G -> tagged (listed G) (memory s) ->
  forall p, reads_writes c p -> listed G (root p) = true -> False.
Proof.
  intros Access i G sigma c K s Check Ow Fit Run A T p RW Held.
  pose proof (actual_access _ _ _ _ _ _ _ Check Ow Run RW) as Done.
  destruct (successful_fetch _ _ _ Done) as [v Read].
  apply listed_in in Held.
  exact (Access _ _ _ _ _ _ _ Check Ow Fit Run A T RW
    (conj Held (held_automatic _ _ _ _ _ _ _ _ Check Ow Run Held Read)) Done).
Qed.

Lemma no_interference : client_access -> forall i G sigma x, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G (sigma,x) ->
  accounts (listed G) G -> tags (listed G) x ->
  (forall j args k K s, x <> Running (Invoke j args k) K s) ->
  strayb join (listed G) x = false.
Proof.
  intros Access i G sigma [c K s| |] Check Ow Fit Run A T Non; try reflexivity.
  pose proof (outside_access Access i G sigma c K s Check Ow Fit Run A T) as No.
  destruct c; try reflexivity.
  - cbn [strayb]. destruct (whole _ _) eqn:B; [|reflexivity].
    destruct (object_held _ _ _ (fun a H => proj1 (A a H)) B) as [W I].
    exact (False_rect _ (No p (conj eq_refl W) (proj2 (listed_in _ _) I))).
  - cbn [strayb]. destruct (whole _ _) eqn:B; [|reflexivity].
    destruct (object_held _ _ _ (fun a H => proj1 (A a H)) B) as [W I].
    exact (False_rect _ (No p (conj eq_refl W) (proj2 (listed_in _ _) I))).
  - cbn [strayb]. destruct (listed _ _) eqn:H; [exact (False_rect _ (No p eq_refl H))|reflexivity].
  - exact (False_rect _ (Non _ _ _ _ _ eq_refl)).
Qed.

Lemma call_or_other : forall x,
  (exists j args k K s, x = Running (Invoke j args k) K s) \/
  (forall j args k K s, x <> Running (Invoke j args k) K s).
Proof.
  intros [c K s| |]; try solve [right; discriminate].
  destruct c; try solve [right; discriminate].
  left. do 5 eexists. reflexivity.
Qed.

Section Classes.
Variable accepts : nat -> positive -> Prop.
Definition label a (cell : cell) :=
  exists cl xs, contents cell = VVec (RClass cl) xs /\ accepts a cl.

Lemma forget_labels : forall own x, tags_with label own x -> tags own x.
Proof.
  intros own [c K s|ex K s|o] T; [| |exact I]; intros a u H L;
    destruct (T a u H L) as (cl & xs & Eq & _); now exists cl,xs.
Qed.

Definition on_top a x :=
  match x with
  | Running c (Caller _ :: _) _ => confined (accepts a) a c
  | Unwound _ (Caller _ :: _) _ | Stopped _ => True
  | _ => False
  end.

Definition guarded G x :=
  tags_with label (listed G) x /\
  (accounts (listed G) G \/
   exists a, listed G a = true /\ O.grant G = Some a /\
     accounts (listed G) (released_grant G) /\ on_top a x).

Lemma whole_vector : forall G M p v, tagged_with label (listed G) M ->
  O.whole p -> listed G (root p) = true -> fetch M p = Some v ->
  exists cl xs, v = VVec (RClass cl) xs /\ accepts (root p) cl.
Proof.
  intros G M p v Tag W H Read. unfold fetch in Read.
  destruct (lookup _ M) as [cell|] eqn:Look; [|discriminate].
  destruct (current p cell); [|discriminate]. unfold O.whole in W.
  rewrite W in Read. injection Read as <-.
  exact (Tag _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look) H).
Qed.

Lemma writes_vector : forall own M p cl xs N, tagged_with label own M -> O.whole p ->
  accepts (root p) cl -> assign true M p (VVec (RClass cl) xs) = Some N -> tagged_with label own N.
Proof.
  intros own M p cl xs N T W Good A. unfold assign in A.
  destruct (lookup _ _) as [old|]; [|discriminate]. destruct (current p old); [|discriminate].
  unfold O.whole in W. rewrite W in A. injection A as <-.
  generalize (S (generation old)). clear W. revert Good. generalize (root p).
  induction M as [|[b u] M IH]; intros a Good g; [exact T|]. cbn [update].
  destruct (Nat.eqb_spec a b) as [->|Ne].
  - intros x c [Eq|I] H; [injection Eq as <- <-; exists cl,xs; split; [reflexivity|exact Good]|exact (T _ _ (or_intror I) H)].
  - intros x c [Eq|I] H; [exact (T _ _ (or_introl Eq) H)|].
    exact (IH (fun d y J => T d y (or_intror J)) a Good g x c I H).
Qed.

Lemma starts_vector : forall G p s, startable G p s -> tagged_with label (listed G) (memory s) ->
  (forall g cl, lookup (root p) (memory s) = Some (Cell g (VVec (RClass cl) [])) -> accepts (root p) cl) ->
  forall H, O.objects H = root p :: O.objects G -> tagged_with label (listed H) (memory s).
Proof.
  intros G p s [(g & cl & L) [One _]] T Good H E a c I Name.
  apply listed_in in Name. rewrite E in Name. destruct Name as [<-|Old].
  - specialize (Good _ _ L). rewrite (in_lookup _ _ _ One I) in L. injection L as ->. exists cl,[]. exact (conj eq_refl Good).
  - exact (T a c I (proj2 (listed_in _ _) Old)).
Qed.

Lemma confined_next : forall G s p k a v,
  tagged_with label (listed G) (memory s) -> listed G a = true -> confined (accepts a) a (Load p k) ->
  fetch (memory s) p = Some v -> confined (accepts a) a (k v).
Proof.
  intros G s p k a v T H [[Eq [W N]]|[_ N]] Read; [|exact (N v)].
  rewrite <- Eq in H. destruct (whole_vector _ _ _ _ T W H Read) as (cl & xs & -> & Good).
  apply N. now rewrite <- Eq.
Qed.

Lemma granted_step : forall G E pick x e y a,
  tags_with label (listed G) x -> listed G a = true -> O.grant G = Some a ->
  accounts (listed G) (released_grant G) -> on_top a x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  guarded (ghosted G x) y.
Proof.
  intros G E pick [c K s|ex K s|o] ev y a T H A Out Top Step; [| |discriminate].
  2: { destruct K as [|[] K]; try contradiction. injection Step as _ <-.
       split; [exact T|left; exact Out]. }
  destruct K as [|[] K]; try contradiction.
  cbn [on_top] in Top. cbn [NativeUnrMachine.step] in Step.
  destruct c; try contradiction.
  - cbn [perform] in Step. destruct (fetch _ _) as [v|] eqn:Read.
    + pose proof (confined_next G s _ _ a _ T H Top Read) as Next.
      destruct v; injection Step as _ <-; split; try exact T; try exact I;
        right; exists a; first [exact (conj H (conj A (conj Out Next)))|exact (conj H (conj A (conj Out I)))].
    + injection Step as _ <-. split; [exact I|]. right. exists a. exact (conj H (conj A (conj Out I))).
  - destruct structural; try contradiction. destruct v; try contradiction.
    match goal with t : rty |- _ => destruct t; try contradiction end.
    destruct Top as [Eqa [W [Good Next]]]. rewrite <- Eqa in Good. cbn [perform] in Step.
    destruct (assign _ _ _ _) as [M|] eqn:As; injection Step as _ <-.
    + split; [exact (writes_vector _ _ _ _ _ _ T W Good As)|]. right.
      exists a. exact (conj H (conj A (conj Out Next))).
    + split; [exact I|]. right. exists a. exact (conj H (conj A (conj Out I))).
  - cbn [perform] in Step. destruct (lookup _ _) as [d|]; [destruct (current p d)|];
      injection Step as _ <-; split; try exact T; try exact I;
      right; exists a; split; try exact H.
    all: split; [exact A|]; split; [exact Out|]; first [apply Top|exact I].
  - cbn [perform] in Step. destruct (serve _ _ _ _); injection Step as _ <-; split; try exact T.
    + right. exists a. exact (conj H (conj A (conj Out I))).
    + right. exists a. exact (conj H (conj A (conj Out Top))).
  - injection Step as _ <-. split; [exact T|left; exact Out].
  - injection Step as _ <-. split; [exact T|right; exists a; exact (conj H (conj A (conj Out I)))].
  - injection Step as _ <-. split; [exact I|right; exists a; exact (conj H (conj A (conj Out I)))].
Qed.

Lemma starts_body : forall j p, mark_begins marks j = true ->
  enter j [RLoc p] = Return (RVal VUnit).
Proof.
  intros j p B. unfold mark_begins in B.
  destruct (mark_at marks j) as [mk|] eqn:Mk; [|discriminate].
  apply role_eqb_eq in B. rewrite (entered_member j mk _ Mk).
  unfold Text.member_program. now rewrite B.
Qed.

Lemma invoke_guarded : forall i G sigma j args k K s, owed i ->
  led i G (sigma,Running (Invoke j args k) K s) ->
  tagged_with label (listed G) (memory s) -> accounts (listed G) G ->
  (mark_begins marks j = true -> forall p g cl, args = [RLoc p] ->
    lookup (root p) (memory s) = Some (Cell g (VVec (RClass cl) [])) -> accepts (root p) cl) ->
  guarded (ghosted G (Running (Invoke j args k) K s))
    (Running (enter j args) (Caller k :: K) s).
Proof.
  intros i G sigma j args k K s Ow Run T A Good.
  unfold ghosted, O.after. destruct (mark_begins marks j) eqn:B.
  - destruct (constructor_granted _ _ _ _ _ _ _ _ Ow Run B) as (p & -> & Start & _).
    set (H := O.Ghost (O.given G) (root p :: O.objects G)
      ((Some (root p),O.Shared) :: O.grants G)).
    split; [exact (starts_vector _ _ _ Start T (fun g cl => Good eq_refl p g cl eq_refl) H eq_refl)|].
    right. exists (root p). split; [apply listed_in; left; reflexivity|].
    split; [reflexivity|]. split; [|rewrite (starts_body _ _ B); exact I].
    intros a Name. apply listed_in in Name. split; [exact Name|].
    destruct Name as [<-|Old]; [exact (proj2 (proj2 Start))|].
    exact (proj2 (A _ (proj2 (listed_in _ _) Old))).
  - split; [exact T|].
    remember (if mark_member marks j then O.receiver args else None) as head eqn:Hd.
    destruct head as [a|].
    + destruct (listed G a) eqn:H.
      * right. exists a. split; [exact H|]. split; [reflexivity|]. split; [exact A|].
        destruct (mark_member marks j) eqn:Mem; [|discriminate].
        destruct args as [|[v|p|p] rest]; try discriminate.
        unfold O.receiver, O.cell_of in Hd. destruct (O.wholeb p) eqn:W; [|discriminate].
        injection Hd as ->. exact (confined_entry (accepts (root p)) _ _ _ _ _ _ _ _ _ Ow Run Mem (proj1 (O.wholeb_whole p) W)).
      * left. intros b Name. destruct (A b Name) as [InG No]. split; [exact InG|].
        intros [Eq|I]; [|exact (No I)]. injection Eq as <-. change (listed G a = true) in Name. congruence.
    + left. intros b Name. destruct (A b Name) as [InG No]. split; [exact InG|].
      intros [Eq|I]; [discriminate|exact (No I)].
Qed.

(* One client step without an interfering access preserves any tag.
   No fact about accesses elsewhere in the program is needed here. *)
Lemma outside_tags : forall i G sigma x E pick ev y, checking i -> owed i ->
  led i G (sigma,x) -> accounts (listed G) G ->
  (forall j args k K s, x <> Running (Invoke j args k) K s) ->
  strayb join (listed G) x = false ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) ->
  accounts (listed (ghosted G x)) (ghosted G x) /\
  forall tag, tags_with tag (listed G) x -> tags_with tag (listed (ghosted G x)) y.
Proof.
  intros * Check Ow Run A Non Safe Step.
  assert (Out : outside_calls (listed G) x).
  { destruct x as [c K s| |]; try exact I. destruct c; try exact I.
    exact (False_rect _ (Non _ _ _ _ _ eq_refl)). }
  assert (Same : O.objects (ghosted G x) = O.objects G).
  { destruct (O.after_held (mark_begins marks) (mark_member marks)
        (fun _ => O.Shared) (fun _ => O.Shared) G x) as [Eq|(j & p & k & K & s & Eq & _)].
    - exact Eq.
    - exact (False_rect _ (Non _ _ _ _ _ Eq)). }
  assert (Bound : forall a, listed G a = true -> a < clock_of x).
  { destruct (checking_history _ _ _ Check Ow Run) as [_ [_ [Bad|[_ H]]]].
    - exact (False_rect _ (checking_safe _ _ _ Check Ow Run Bad)).
    - intros a Name. exact (proj2 (H a (proj1 (listed_in G a) Name))). }
  unfold listed. rewrite Same. split.
  - exact (accounts_step _ _ _ A Out).
  - intros tag T. exact (preserve_tags tag E enter open pick (listed G) x ev y T Bound Safe Step).
Qed.

Lemma outside_guarded : client_access -> forall i G sigma x E pick ev y, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G (sigma,x) ->
  tags_with label (listed G) x -> accounts (listed G) G ->
  (forall j args k K s, x <> Running (Invoke j args k) K s) ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) ->
  guarded (ghosted G x) y.
Proof.
  intros Access i G sigma x E pick ev y Check Ow Fit Run T A Non Step.
  pose proof (no_interference Access _ _ _ _ Check Ow Fit Run A (forget_labels _ _ T) Non) as Safe.
  destruct (outside_tags _ _ _ _ _ _ _ _ Check Ow Run A Non Safe Step) as [Next Keep].
  split; [exact (Keep _ T)|now left].
Qed.

Definition allows_entry x :=
  match x with
  | Running (Invoke j args _) _ s =>
      mark_begins marks j = true -> forall p g cl, args = [RLoc p] ->
      lookup (root p) (memory s) = Some (Cell g (VVec (RClass cl) [])) -> accepts (root p) cl
  | _ => True
  end.

Lemma guarded_transition : client_access -> forall i G sigma x E pick ev y,
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,x) -> guarded G x -> allows_entry x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) ->
  guarded (ghosted G x) y.
Proof.
  intros Access i G sigma x E pick ev y Check Ow Fit Run [T [A|(b & H & Grant & Lower & Top)]] Allowed One.
  - destruct (call_or_other x) as [(j & args & k & K & s & ->)|Non].
    + injection One as _ <-. exact (invoke_guarded _ _ _ _ _ _ _ _ Ow Run T A Allowed).
    + exact (outside_guarded Access _ _ _ _ _ _ _ _ Check Ow Fit Run T A Non One).
  - exact (granted_step _ _ _ _ _ _ _ T H Grant Lower Top One).
Qed.

End Classes.

Local Abbreviation any_class := (fun (_ : nat) (_ : positive) => True).

Theorem guarded_prefix : client_access -> forall i G d, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) -> led i G d -> guarded any_class G (snd d).
Proof.
  intros Access i G d Check Ow Fit Run.
  induction Run as [sigma|G [sigma x] a e d Run IH Step].
  - split; [intros addr cl Member Bad; discriminate|left; intros addr Bad; discriminate].
  - unfold stepping, pace in Step. cbn [snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as <- <-.
    refine (guarded_transition any_class Access _ _ _ _ _ _ _ _ Check Ow Fit Run IH _ One).
    destruct x as [c K s| |]; try exact I. destruct c; try exact I. intros _ _ _ _ _ _. exact I.
Qed.

Lemma index_not_vector : forall i G sigma p k K s cl xs, checking i -> owed i ->
  led i G (sigma,Running (Load p k) K s) ->
  fetch (memory s) p = Some (VVec (RClass cl) xs) ->
  k (VVec (RClass cl) xs) <> Stuck Library.
Proof.
  intros i G sigma p k K s cl xs Check Ow Run Read Bad.
  assert (Step : stepping i (reply_at (environment i) 0) (sigma,Running (Load p k) K s) =
      Some (Action Access,(sigma,Running (Stuck Library) K s))).
  { unfold stepping, pace. cbn [fst snd NativeUnrMachine.step perform]. rewrite Read, Bad. reflexivity. }
  exact (checking_fault _ _ _ _ _ _ Library Check Ow (LedNext i _ _ _ _ _ Run Step) eq_refl).
Qed.

Theorem access_from_client : client_access -> active_access.
Proof.
  intros Access i G sigma c K s p Check Ow Fit Run RW Live Done.
  destruct (guarded_prefix Access _ _ _ Check Ow Fit Run) as [T [A|(a & H & Grant & _ & Top)]].
  { exact (False_rect _ (Access _ _ _ _ _ _ _ Check Ow Fit Run A (forget_labels any_class (listed G) (Running c K s) T) RW Live Done)). }
  destruct K as [|[] K]; try contradiction. cbn [on_top] in Top.
  destruct c; try contradiction.
  - destruct RW as [-> W]. destruct Top as [[Eq _]|[Trap _]]; [now rewrite Eq|].
    destruct Done as (v & Read & _).
    destruct (whole_vector any_class G _ _ _ T W (proj2 (listed_in _ _) (proj1 Live)) Read) as (cl & xs & -> & _).
    exfalso. exact (index_not_vector _ _ _ _ _ _ _ _ _ Check Ow Run Read (Trap W cl xs)).
  - cbn [reads_writes] in RW. subst p. destruct structural; try contradiction.
    destruct v; try contradiction. match goal with t : rty |- _ => destruct t; try contradiction end.
    now rewrite (proj1 Top).
Qed.

Definition client_space := forall i G sigma p k K s q v m cl xs, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  accounts (listed G) G -> tagged (listed G) (memory s) ->
  O.whole p -> active i G K s p ->
  fetch (memory s) p = Some (VVec (RClass cl) xs) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v ->
  size_of v = Some m ->
  NativeUnrKernelMembers.roomy (environment i) (RClass cl)
    (NativeCxxInteger.convert (KU 64) (Z.of_nat m)) = true.

Theorem space_from_client : client_access -> client_space -> field_space.
Proof.
  intros Access Space i G sigma p k K s q v m t xs Check Ow Fit Run W Live Vec Field Count.
  destruct (guarded_prefix Access _ _ _ Check Ow Fit Run) as [T [A|(a & _ & _ & _ & Top)]].
  - destruct (whole_vector any_class G _ _ _ T W (proj2 (listed_in _ _) (proj1 Live)) Vec) as (cl & ys & Eq & _).
    injection Eq as -> ->. exact (Space _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Fit Run A (forget_labels any_class (listed G) (Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) T) W Live Vec Field Count).
  - destruct K as [|[] K]; contradiction.
Qed.

Theorem stays_clients : stays <-> client_access /\ client_space.
Proof.
  split.
  - intro Stay. split.
    + intros i G sigma c K s p Check Ow Fit Run A _ RW Live Done.
      exact (no_grant _ _ _ A (proj2 (listed_in _ _) (proj1 Live))
        (stays_grants Stay _ _ _ _ _ _ _ Check Ow Fit Run RW Live Done)).
    + intros i G sigma p k K s q v m cl xs Check Ow Fit Run _ _.
      exact (proj1 capacity_at_field (stays_space Stay) i G sigma p k K s q v m (RClass cl) xs Check Ow Fit Run).
  - intros [A S]. apply (proj2 stays_active). split; [exact (access_from_client A)|].
    exact (proj2 capacity_at_field (space_from_client A S)).
Qed.

Theorem after_guarded : client_access -> client_space -> m7 host.
Proof. intros A S. exact (after_fields (access_from_client A) (space_from_client A S)). Qed.
