(* The stack at a call of a constructor or destructor. Check the command
   and its stored continuations independently of the values in memory.
   Only Begin puts an Automatic on the stack. The right to construct
   expires on the very next step. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelArgumentOwners NativeKernelPublicStack NativeKernelOpenCaller NativeKernelSourceDispatch
  NativeKernelProgram NativeUnrTarget NativeUnrMachine NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform
  NativeUnrScope NativeUnrBufferAgreement NativeUnrBufferJoin NativeUnrKernelMembers
  NativeUnrBufferEndpoint NativeUnrBufferEnd NativeUnrBufferPush.
From CppL Require NativeCxxLogic NativeKernelReachedTokens NativeUnrRun NativeUnrSource NativeUnrLibrary.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation begins := (Marks.mark_begins marks).
Local Abbreviation member_of := (Marks.mark_member marks).

Definition closed : place -> Prop := fun _ => False.
Definition new_cell (a : nat) (v : value) (p : place) :=
  p = at_cell a /\ exists c, v = VVec (RClass c) [].

Fixpoint scoped (K : list frame) (fresh : place -> Prop) (c : command) {struct c} : Prop :=
  match c with
  | Load _ k | Peek _ k => forall v, scoped K closed (k v)
  | Write _ _ _ k | Acquire _ k | Unchanged _ k => scoped K closed k
  | Part _ _ k | Anchor _ k => forall p, scoped K closed (k p)
  | Issue k | Choose k | Arrange k => forall n, scoped K closed (k n)
  | Remember k => forall M, scoped K closed (k M)
  | Begin v k => forall a, scoped (Automatic a :: K) (new_cell a v) (k (at_cell a))
  | Enter f k => (match f with Automatic _ => False | _ => True end) /\
      saved K f /\ scoped (f :: K) closed k
  | Leave k => scoped (tl K) closed k
  | Loop turn k => scoped (Turns turn k :: K) closed turn /\ (forall u, scoped K closed (k u))
  | Invoke i args k =>
      (begins i = true -> exists p, args = [RLoc p] /\ fresh p) /\
      (i = 88%positive -> forall p, args = [RLoc p] -> In (Automatic (root p)) K) /\
      (forall r, scoped K closed (k r))
  | Apply _ _ k => forall r, scoped K closed (k r)
  | _ => True
  end
with saved (K : list frame) (f : frame) {struct f} : Prop :=
  match f with
  | Handler h => forall e, match h e with Some c => scoped K closed c | None => True end
  | Destructor last => forall e, scoped (Unwinding e :: K) closed last
  | Turns turn k => scoped (Turns turn k :: K) closed turn /\ (forall u, scoped K closed (k u))
  | Caller k => forall r, scoped K closed (k r)
  | _ => True
  end.

Fixpoint stacked (K : list frame) : Prop :=
  match K with [] => True | f :: K => saved K f /\ stacked K end.
Fixpoint automatics (K : list frame) : list nat :=
  match K with [] => [] | Automatic a :: K => a :: automatics K | _ :: K => automatics K end.
Definition aligned (K : list frame) (s : state) :=
  exists rest, map fst (memory s) = automatics K ++ rest.
Definition bounded (s : state) :=
  forall a, In a (map fst (memory s)) -> a < next s.
Definition prior (G : O.ghost) (s : state) :=
  forall a, In (Some a) (map fst (O.grants G)) -> a < next s.

Definition arranged (G : O.ghost) (K : list frame) (s : state) :=
  stacked K /\ aligned K s /\ bounded s /\ prior G s.
Definition ordered (G : O.ghost) (x : config) :=
  match x with
  | Running c K s => arranged G K s /\
      exists fresh, scoped K fresh c /\ (forall p, fresh p -> startable G p s)
  | Unwound _ K s => arranged G K s
  | Stopped _ => True
  end.

Lemma running_closed : forall G K s c,
  arranged G K s -> scoped K closed c -> ordered G (Running c K s).
Proof.
  intros G K s c A C. split; [exact A|]. exists closed. split; [exact C|intros p []].
Qed.

Lemma fresh_start : forall G s v p, bounded s -> prior G s ->
  new_cell (next s) v p -> startable G p (born v s).
Proof.
  intros G s v p B P [-> [c ->]]. cbn [startable born memory root at_cell].
  split.
  - exists 0,c. cbn [root at_cell born memory lookup]. rewrite Nat.eqb_refl. reflexivity.
  - split.
    + unfold once. cbn [born memory map fst root at_cell filter]. rewrite Nat.eqb_refl.
      assert (E : filter (Nat.eqb (next s)) (map fst (memory s)) = []).
      { destruct (filter _ _) as [|a l] eqn:Eq; [reflexivity|].
        assert (I : In a (filter (Nat.eqb (next s)) (map fst (memory s)))) by (rewrite Eq; left; reflexivity).
        apply filter_In in I as [I H]. apply Nat.eqb_eq in H. specialize (B a I). lia. }
      rewrite E. constructor; [intros []|constructor].
    + cbn [root at_cell]. intros H. exact (Nat.lt_irrefl _ (P _ H)).
Qed.

Lemma live_slot : forall K s a, aligned K s -> In (Automatic a) K ->
  exists cl, lookup a (memory s) = Some cl.
Proof.
  intros K s a [rest Eq] InK. apply NativeKernelReachedTokens.root_lookup.
  rewrite Eq. apply in_or_app. left. clear Eq.
  induction K as [|f K IH]; [contradiction|]. destruct InK as [->|H]; [left; reflexivity|].
  destruct f; cbn [automatics]; try exact (IH H). right. exact (IH H).
Qed.

Lemma written : forall G K s b p v M, arranged G K s ->
  assign b (memory s) p v = Some M -> arranged G K (State M (next s)).
Proof.
  intros G K s b p v M (S & [rest Eq] & B & P) A.
  unfold assign in A. destruct (lookup _ _) as [cl|]; [|discriminate].
  destruct (current _ _); [|discriminate]. destruct (path_set _ _ _) as [w|]; [|discriminate].
  injection A as <-. split; [exact S|]. split.
  - exists rest. cbn [memory]. rewrite keys_update. exact Eq.
  - split; [unfold bounded; cbn [memory next]; rewrite keys_update; exact B|exact P].
Qed.

Lemma released : forall G K a s t, arranged G (Automatic a :: K) s ->
  X.release a s = Some t -> arranged G K t.
Proof.
  intros G K a [M n] t ([_ S] & [rest Eq] & B & P) R.
  unfold X.release in R. cbn [memory automatics] in R, Eq.
  destruct M as [|[b u] M]; [discriminate|]. destruct (Nat.eqb a b); [|discriminate].
  injection R as <-. injection Eq as _ Eq. split; [exact S|]. split; [exists rest; exact Eq|].
  split; [intros x I; exact (B x (or_intror I))|exact P].
Qed.

Lemma declared : forall G K s v k, arranged G K s ->
  (forall a, scoped (Automatic a :: K) (new_cell a v) (k (at_cell a))) ->
  ordered (ghosted G (Running (Begin v k) K s))
    (Running (k (at_cell (next s))) (Automatic (next s) :: K) (born v s)).
Proof.
  intros G K s v k (S & [rest Eq] & B & P) C.
  split.
  - split; [exact (conj I S)|]. split.
    + exists rest. cbn [born memory automatics map fst]. rewrite Eq. reflexivity.
    + split.
      * intros a [<-|H]; [apply Nat.lt_succ_diag_r|exact (Nat.lt_lt_succ_r _ _ (B a H))].
      * intros a H. exact (Nat.lt_lt_succ_r _ _ (P a H)).
  - exists (new_cell (next s) v). split; [apply C|]. intros p. apply fresh_start; [exact B|exact P].
Qed.

(* At entry the code must respect its stack, including the frame that
   receives its result. A member can borrow only an existing name. *)
Definition entry (x : config) :=
  match x with
  | Running (Invoke i args k) K s =>
      scoped (Caller k :: K) closed (enter i args) /\
      (member_of i = true -> forall a, O.receiver args = Some a -> a < next s)
  | Running (Apply f args k) K _ => scoped (Caller k :: K) closed (open f args)
  | _ => True
  end.

Lemma called : forall G i args k K s,
  ordered G (Running (Invoke i args k) K s) -> entry (Running (Invoke i args k) K s) ->
  ordered (ghosted G (Running (Invoke i args k) K s)) (Running (enter i args) (Caller k :: K) s).
Proof.
  intros G i args k K s ((S & A & B & P) & fresh & (Ctor & _ & Ret) & Ok) [Code Bound].
  apply running_closed; [|exact Code].
  split; [exact (conj Ret S)|]. split; [exact A|]. split; [exact B|].
  unfold ghosted, O.after. destruct (begins i) eqn:Be.
  - destruct (Ctor eq_refl) as (p & -> & New).
    destruct (Ok p New) as [(g & c & L) _].
    intros a [Eq|I]; [|exact (P a I)]. injection Eq as <-.
    exact (B _ (in_map fst _ _ (lookup_in _ _ _ L))).
  - intros a [Eq|I]; [|exact (P a I)]. cbn [fst] in Eq.
    destruct (member_of i); [exact (Bound eq_refl _ Eq)|discriminate].
Qed.

Lemma left_call : forall G K s k G', arranged G (Caller k :: K) s ->
  O.grants G' = tl (O.grants G) -> arranged G' K s.
Proof.
  intros G K s k G' ([_ S] & A & B & P) Eq.
  split; [exact S|]. split; [exact A|]. split; [exact B|].
  unfold prior. rewrite Eq. intros a H. apply P. destruct (O.grants G); [exact H|right; exact H].
Qed.

Lemma advanced : forall G K s G', arranged G K s -> O.grants G' = O.grants G ->
  arranged G' K (tick s).
Proof.
  intros G K s G' (S & A & B & P) Eq. split; [exact S|]. split; [exact A|]. split.
  - intros a H. exact (Nat.lt_lt_succ_r _ _ (B a H)).
  - unfold prior. rewrite Eq. intros a H. exact (Nat.lt_lt_succ_r _ _ (P a H)).
Qed.

Lemma ordered_unwind : forall G ex K s e y, arranged G K s -> unwind ex K s = (e,y) ->
  ordered (ghosted G (Unwound ex K s)) y.
Proof.
  intros G ex [|f K] s e y A St; [injection St as _ <-; exact I|].
  destruct f; cbn [unwind] in St.
  - destruct (X.release a s) eqn:R; injection St as _ <-; [exact (released _ _ _ _ _ A R)|exact I].
  - destruct A as [[H S] Rest]. specialize (H ex).
    destruct (h ex) eqn:E; injection St as _ <-; [apply running_closed; [exact (conj S Rest)|exact H]|exact (conj S Rest)].
  - injection St as _ <-. exact I.
  - injection St as _ <-. destruct A as [[H S] Rest].
    apply running_closed; [exact (conj (conj I S) Rest)|exact (H ex)].
  - injection St as _ <-. exact I.
  - injection St as _ <-. exact (conj (proj2 (proj1 A)) (proj2 A)).
  - injection St as _ <-. eapply left_call; [exact A|reflexivity].
Qed.

Local Ltac take_step St :=
  repeat match type of St with context [match ?v with _ => _ end] => destruct v eqn:? end;
  unfold wrong in St; injection St as _ <-; try exact I.

Theorem ordered_step : forall E G x pick e y,
  ordered G x -> entry x -> NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  ordered (ghosted G x) y.
Proof.
  intros E G [c K s|ex K s|o] pick e y H En St; cbn [NativeUnrMachine.step] in St; [| |discriminate].
  2: { injection St as St. exact (ordered_unwind _ _ _ _ _ _ H St). }
  injection St as St. destruct H as (A & fresh & C & New).
  destruct c; cbn [perform] in St; cbn [scoped] in C.
  - take_step St; (apply running_closed; [exact A|apply C]).
  - take_step St; apply running_closed; [exact A|apply C].
  - take_step St. apply running_closed; [eapply written; [exact A|eassumption]|exact C].
  - take_step St. apply running_closed; [exact A|apply C].
  - take_step St; (apply running_closed; [exact A|apply C]).
  - take_step St; first [apply running_closed; [eapply advanced; [exact A|reflexivity]|exact C]
                        |eapply advanced; [exact A|reflexivity]].
  - take_step St. apply running_closed; [eapply advanced; [exact A|reflexivity]|apply C].
  - take_step St. apply running_closed; [eapply advanced; [exact A|reflexivity]|apply C].
  - take_step St. apply running_closed; [exact A|apply C].
  - take_step St. apply running_closed; [exact A|apply C].
  - take_step St. apply running_closed; [exact A|exact C].
  - take_step St. apply declared; [exact A|exact C].
  - take_step St. destruct C as [Ok [F C]]. apply running_closed; [|exact C].
    split; [exact (conj F (proj1 A))|]. destruct f; [contradiction|..]; exact (proj2 A).
  - destruct K as [|f K]; [injection St as _ <-; exact I|].
    destruct f; take_step St; apply running_closed; try exact C;
      first [eapply released; [exact A|eassumption] | exact (conj (proj2 (proj1 A)) (proj2 A))].
  - destruct K as [|[] K]; injection St as _ <-; try exact I.
    exact (conj (proj2 (proj1 A)) (proj2 A)).
  - take_step St. apply running_closed; [|exact (proj1 C)]. exact (conj (conj C (proj1 A)) (proj2 A)).
  - destruct K as [|[] K]; try (injection St as _ <-; exact I).
    destruct leaving; injection St as _ <-; apply running_closed.
    + exact (conj (proj2 (proj1 A)) (proj2 A)).
    + apply (proj2 (proj1 (proj1 A))).
    + exact A.
    + exact (proj1 (proj1 (proj1 A))).
  - injection St as _ <-. apply called; [split; [exact A|exists fresh; exact (conj C New)]|exact En].
  - injection St as _ <-. apply running_closed; [|exact En]. split; [exact (conj C (proj1 A))|].
    split; [exact (proj1 (proj2 A))|]. split; [exact (proj1 (proj2 (proj2 A)))|].
    intros a [Eq|I]; [discriminate|exact (proj2 (proj2 (proj2 A)) a I)].
  - destruct K as [|[] K]; injection St as _ <-; try exact I.
    apply running_closed; [eapply left_call; [exact A|reflexivity]|apply (proj1 (proj1 A))].
  - injection St as _ <-. exact A.
  - injection St as _ <-. exact I.
Qed.

Lemma ordered_begun : forall i, owed i ->
  ordered (O.Ghost (next (store_at i)) [] [(None,O.Shared)]) (launched i (symbol i)).
Proof.
  intros i Owed. apply running_closed.
  - split; [exact I|]. split; [exists (map fst (memory (store_at i))); reflexivity|]. split.
    + intros a InA. destruct (NativeKernelReachedTokens.root_lookup a _ InA) as [cl L].
      assert (B : NativeCxxLogic.below (next (store_at i)) (memory (store_at i))).
      { destruct i as [c im|x|c im|x].
        - exact (proj1 (caller_supplied c im (proj1 Owed))).
        - exact (proj1 Owed).
        - exact (proj1 (open_caller_supplied c im (proj1 Owed))).
        - exact (proj1 Owed). }
      exact (B a cl L).
    + intros a [Eq|[]]. discriminate.
  - assert (No : begins (symbol i) = false) by (destruct i; vm_compute; reflexivity).
    cbn [scoped]. rewrite No. split; [discriminate|]. split; [destruct i; discriminate|intros; exact I].
Qed.

Definition entries := forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> entry (snd d).

Theorem ordered_along : entries -> forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> ordered G (snd d).
Proof.
  intros En i G d Ow Fit Le. induction Le as [sigma|G d a e d' Le IH St].
  - exact (ordered_begun i Ow).
  - unfold stepping, pace in St.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:Step; [|discriminate].
    injection St as <- <-. exact (ordered_step _ _ _ _ _ _ IH (En i G d Ow Fit Le) Step).
Qed.

Theorem receiver_live : entries -> live_at_end.
Proof.
  intros En i sigma G p k K s Ow Fit Le _.
  destruct (ordered_along En i _ _ Ow Fit Le) as ((_ & A & _) & fresh & (_ & End & _) & _).
  exact (live_slot _ _ _ A (End eq_refl p eq_refl)).
Qed.

Theorem receiver_fresh : entries -> forall i sigma G j p k K s, owed i ->
  NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke j [RLoc p] k) K s) -> begins j = true -> startable G p s.
Proof.
  intros En i sigma G j p k K s Ow Fit Le Be.
  destruct (ordered_along En i _ _ Ow Fit Le) as (_ & fresh & (Ctor & _) & Ok).
  destruct (Ctor Be) as [q [Eq New]]. injection Eq as <-. exact (Ok _ New).
Qed.

Theorem after_stack : entries -> stays -> m7 host.
Proof. intros En. exact (after_push (receiver_live En)). Qed.
