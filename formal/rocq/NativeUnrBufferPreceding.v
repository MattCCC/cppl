(* The actual last load, including its continuation and the ghost
   used to judge accesses. No search for another field of equal size. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxPlatform
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferReview NativeUnrBufferInput NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferClosures NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferUnwind NativeUnrBufferVisible.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation examined := (@scoped with_closures with_sizes).

Definition preceding x K s c := forall args ret, c = Invoke 95 args ret ->
  exists p v k, x = Running (Load p k) K s /\ fetch (memory s) p = Some v /\
    observation_of p v args /\ k v = c.

Definition last_read x y :=
  match y with Running c K s => preceding x K s c | _ => True end.

Lemma tracked : forall K fresh args k, examined K fresh (Invoke 95 args k) ->
  observed fresh args.
Proof.
  intros K fresh args k [_ [_ Call]].
  exact (proj1 (proj1 (@calling_rest with_closures _ _ _ Call) eq_refl eq_refl)).
Qed.
Lemma no_observation : forall x K s c, examined K closed c -> preceding x K s c.
Proof. intros x K s c C args ret Eq. subst c. exact (False_rect _ (tracked _ _ _ _ C)). Qed.

Lemma loaded_here : forall K s p k v, fetch (memory s) p = Some v ->
  examined K (loaded p v) (k v) -> preceding (Running (Load p k) K s) K s (k v).
Proof.
  intros K s p k v Read C args ret Eq. exists p,v,k. split; [reflexivity|].
  split; [exact Read|]. split; [rewrite Eq in C; exact (tracked _ _ _ _ C)|reflexivity].
Qed.

Lemma preceding_step : forall E pick x e y, @in_frames with_sizes with_closures x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) -> last_read x y.
Proof.
  intros E pick x e y Frames Step.
  pose proof (@entry_reviewed with_sizes x Frames) as Body.
  destruct Frames as [G H]. destruct x as [c K s|ex K s|o]; cbn [NativeUnrMachine.step] in Step; [| |discriminate].
  2: { destruct H as [S _]. destruct K as [|[] K]; cbn [unwind] in Step;
         repeat match type of Step with context [match ?v with _ => _ end] => destruct v eqn:? end;
         injection Step as _ <-; try exact I; apply no_observation.
       all: pose proof (proj1 S ex) as HS; try match goal with Eq : _ = Some _ |- _ => rewrite Eq in HS end; exact HS. }
  destruct H as [[S _] [fresh [C _]]].
  destruct c; cbn [perform] in Step; cbn [scoped] in C.
  { destruct (fetch (memory s) p) as [v|] eqn:Read; [|injection Step as _ <-; exact I].
    destruct v; injection Step as _ <-; try exact I; (apply loaded_here; [exact Read|apply C]). }
  { destruct (fetch (memory s) p) as [v|] eqn:Read; injection Step as _ <-; try exact I.
    intros args ret Eq. specialize (C v). rewrite Eq in C. exact (False_rect _ (tracked _ _ _ _ C)). }
  { destruct (assign structural (memory s) p v); injection Step as _ <-; try exact I.
    destruct C as [[_ Code]|(q & z & r & _ & _ & _ & -> & _)].
    - exact (no_observation _ _ _ _ Code).
    - intros args ret Eq. discriminate. }
  all: repeat match type of Step with context [match ?v with _ => _ end] => destruct v eqn:? end;
    injection Step as _ <-; try exact I.
  all: try match goal with
    | Body : @scoped_body _ _ (Running (Invoke _ _ _) _ _) |- _ => apply no_observation; exact Body
    | Body : @scoped_body _ _ (Running (Apply _ _ _) _ _) |- _ => apply no_observation; exact Body
    end.
  all: try solve [apply no_observation; first [exact C|apply C|exact (proj2 (proj2 C))
      |exact (proj1 C)|exact (proj1 (proj1 S))|apply (proj2 (proj1 S))|apply (proj1 S)]].
  intros args ret Eq. specialize (C (next s) I). rewrite Eq in C. exact (False_rect _ (tracked _ _ _ _ C)).
Qed.

Theorem reserve_last : forall i G sigma args ret K s, owed i ->
  led i G (sigma,Running (Invoke 95 args ret) K s) ->
  exists q v k r m,
    led i G (sigma,Running (Load (NativeCxxValue.member q F_facts) k) K s) /\
    fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ args = [r;RVal (VSize m)] /\ k v = Invoke 95 args ret.
Proof.
  intros * Ow Run. remember (sigma,Running (Invoke 95 args ret) K s) as d eqn:Here.
  destruct Run as [tau|G [tau x] a e d Run Step].
  - destruct i; discriminate Here.
  - subst d. unfold stepping, pace in Step. cbn [snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as _ <- ->.
    pose proof (@frames_from with_sizes with_closures i Ow (include_all _ _) (@entry_reviewed with_sizes) G _ Run) as F.
    destruct (preceding_step _ _ _ _ _ F One args ret eq_refl) as
      (p & v & k & Before & Read & (q & r & m & -> & Size & Args) & Call).
    cbn [snd] in Before. subst x. exists q,v,k,r,m. exact (conj Run (conj Read (conj Size (conj Args Call)))).
Qed.
