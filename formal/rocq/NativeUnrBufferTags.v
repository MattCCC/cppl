(* The default constructor creates a buffer of class objects. Keep that
   fact in the simulation, separately from the generic heap invariant,
   which supports other element types as well. Use membership, not just
   lookup, so releasing a stack cell can never expose an untracked tag. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferLogic NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrKernelMembers NativeCxxHeapLogic.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation F := kernel_anatomy.

(* Client code preserves any property of each held cell, including
   the precise element class established at its declaration. *)
Section Stable.
Variable accept : nat -> cell -> Prop.
Definition tagged_with (own : nat -> bool) (M : list (nat * cell)) :=
  forall a cl, In (a,cl) M -> own a = true -> accept a cl.
Definition tags_with (own : nat -> bool) (x : config) :=
  match x with Running _ _ s | Unwound _ _ s => tagged_with own (memory s) | Stopped _ => True end.

Lemma preserve_assign : forall own M b p v M', tagged_with own M -> own (root p) = false ->
  assign b M p v = Some M' -> tagged_with own M'.
Proof.
  intros own M b p v M' T Free As. unfold assign in As.
  destruct (lookup (root p) M) as [cl|]; [|discriminate].
  destruct (current p cl); [|discriminate].
  destruct (path_set _ _ _) as [w|]; [|discriminate]. injection As as <-.
  intros a u I Ow. apply (T a u); [eapply in_update_other; [exact I|congruence]|exact Ow].
Qed.
Lemma preserve_release : forall own a s t, tagged_with own (memory s) -> X.release a s = Some t -> tagged_with own (memory t).
Proof.
  intros own a [M n] t T R. unfold X.release in R. cbn [memory] in R,T.
  destruct M as [|[b u] M]; [discriminate|]. destruct (a =? b); [|discriminate].
  injection R as <-. intros x cl I. exact (T x cl (or_intror I)).
Qed.

(* On a client step, a write to any part of an owned cell is already
   stray. A fresh name is beyond all owned names, even retired ones. *)
Lemma preserve_tags : forall E enter open pick own x e y,
  tags_with own x -> (forall a, own a = true -> a < clock_of x) ->
  strayb join own x = false -> NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  tags_with own y.
Proof.
  intros E enter open pick own [c K s|ex K s|o] e y T Bound Free St;
    cbn [NativeUnrMachine.step] in St; [| |discriminate].
  - destruct c; cbn [NativeUnrMachine.perform] in St; cbn [tags_with] in T; cbn [strayb] in Free;
      repeat match type of St with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold NativeUnrMachine.wrong in St; injection St as _ <-; cbn [tags_with NativeUnrMachine.tick memory born];
      try exact I; try exact T; try solve [eapply preserve_release; eassumption].
    + eapply preserve_assign; eassumption.
    + intros a u [Eq|I] Ow; [|exact (T a u I Ow)].
      injection Eq as <- <-. specialize (Bound _ Ow). cbn [clock_of] in Bound. lia.
  - unfold NativeUnrMachine.unwind in St. cbn [tags_with] in T.
    repeat match type of St with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold NativeUnrMachine.wrong in St; injection St as _ <-; cbn [tags_with]; try exact I; try exact T;
      eapply preserve_release; eassumption.
Qed.

End Stable.

Definition class_vector (_ : nat) (cl : cell) := exists c xs, contents cl = VVec (RClass c) xs.
Definition tagged := tagged_with class_vector.
Definition tags := tags_with class_vector.

Lemma tagged_class : forall own M a g t xs, tagged own M -> own a = true ->
  lookup a M = Some (Cell g (VVec t xs)) -> exists c, t = RClass c.
Proof.
  intros own M a g t xs T Ow L. destruct (T a _ (lookup_in _ _ _ L) Ow) as [c [ys Eq]].
  injection Eq as -> _. exists c. reflexivity.
Qed.
Lemma tagged_update : forall own a g t xs ys M,
  tagged own M -> own a = true -> lookup a M = Some (Cell g (VVec t xs)) ->
  tagged own (update a (Cell (S g) (VVec t ys)) M).
Proof.
  intros own a g t xs ys M T Ow L. destruct (tagged_class _ _ _ _ _ _ T Ow L) as [c ->].
  clear L. induction M as [|[b cl] M IH]; [exact T|]. cbn [update].
  destruct (Nat.eqb_spec a b) as [->|Ne].
  - intros x u [Eq|I] Ox.
    + injection Eq as <- <-. exists c,ys. reflexivity.
    + exact (T x u (or_intror I) Ox).
  - intros x u [Eq|I] Ox.
    + exact (T x u (or_introl Eq) Ox).
    + exact (IH (fun a z J => T a z (or_intror J)) x u I Ox).
Qed.

Lemma tagged_assign : forall own M b p v M', tagged own M -> own (root p) = false ->
  assign b M p v = Some M' -> tagged own M'.
Proof. exact (preserve_assign class_vector). Qed.
Lemma tagged_release : forall own a s t, tagged own (memory s) -> X.release a s = Some t -> tagged own (memory t).
Proof. exact (preserve_release class_vector). Qed.

(* On a client step, a write to any part of an owned cell is already
   stray. A fresh name is beyond all owned names, even retired ones. *)
Lemma tags_step : forall E enter open pick own x e y,
  tags own x -> (forall a, own a = true -> a < clock_of x) ->
  strayb join own x = false -> NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  tags own y.
Proof. exact (preserve_tags class_vector). Qed.

Lemma tags_sub : forall own own' x, tags own x -> (forall a, own' a = true -> own a = true) -> tags own' x.
Proof.
  intros own own' [c K s|e K s|o] T Sub; [| |exact I]; intros a cl I Ow; exact (T a cl I (Sub a Ow)).
Qed.

Lemma tags_client : forall E P p x pick e y,
  sees E (NativeUnrHost.entered captured) (kernel_buffer E) join (member E) p x ->
  outside join p = true -> strayb join (held p) x = false -> tags (held p) x ->
  NativeUnrMachine.step P (NativeUnrHost.entered captured) (opened captured)
     pick x = Some (e,y) -> tags (held p) y.
Proof.
  intros E P p x pick e y Sn Out Free Tags St.
  refine (tags_step _ _ _ _ _ _ _ _ Tags _ Free St).
  destruct Sn as [c K own h T|ex K own h T| | ]; try discriminate Out; exact (proj2 T).
Qed.

Lemma tagged_return : forall own (s s' : state) (v v' : rv),
  Some (Returned s v) = Some (Returned s' v') -> tagged own (memory s) -> tagged own (memory s').
Proof. intros own s s' v v' Eq T. injection Eq as <- _. exact T. Qed.
