(* Member initialization is tied to the clock of the allocating Begin.
   Once all public arguments are installed, a constructor cannot write
   a field of an older object, even across nested calls and cleanup. *)
From Stdlib Require Import List Arith Bool ZArith Lia Relations.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxLogic
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferReview
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferBindings NativeUnrBufferStatements
  NativeUnrBufferClosures NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferWorld NativeUnrBufferOrigins NativeUnrBufferDirect
  NativeUnrBufferCountOrigin NativeUnrBufferGeneration NativeUnrBufferPlacement
  NativeUnrBufferStoreSites.

From CppL Require NativeKernelGuardWalks.
Local Open Scope nat_scope.

Section Construction.
Variable i : invocation.
Local Instance inspect : traversal := Inspect with_closures.
Local Instance post : monitor := AfterPlacement (next (placed i)).

Definition prepared c K := stacked K /\ scoped K closed c.

Lemma opening_body : forall x y z u k K,
  retiring k K -> prepared (bound_body x y z u k) K.
Proof.
  intros * Ret.
  assert (Ready : stacked K /\ forall v, scoped K closed (k v)).
  { induction Ret as [|k K a Ret [S H]].
    - exact (conj (conj (fun _ => I) I) (fun _ => I)).
    - exact (conj (conj I S) H). }
  destruct Ready as [Stack Done]. split; [exact Stack|]. unfold bound_body.
  refine (@body_scope inspect post _ _ _ _ _ _ K k Done).
  - exact (@all_bodies with_closures post _ _ _ NativeKernelGuardWalks.check_tree_is eq_refl).
  - repeat (apply linked_cons; [|exact I]). apply linked_empty.
Qed.

Definition monitoring x :=
  next (placed i) <= clock_of x /\ @in_frames post inspect x.

Lemma begin_monitoring : forall G sigma c K, owed i ->
  led i G (sigma,Running c K (placed i)) -> prepared c K ->
  monitoring (Running c K (placed i)).
Proof.
  intros * Ow Run [Stack Code].
  destruct (frames_along _ _ _ Ow Run) as (H & [_ Rest] & _).
  split; [apply Nat.le_refl|]. exists H.
  apply running_closed; [exact (conj Stack Rest)|exact Code].
Qed.

Lemma advance_monitoring : forall G sigma x a e d,
  checking i -> owed i -> led i G (sigma,x) ->
  stepping i a (sigma,x) = Some (e,d) -> monitoring x -> monitoring (snd d).
Proof.
  intros * Check Ow Run Step [Clock Frame].
  assert (Path : follows i (G,(sigma,x)) (ghosted G x,d)).
  { apply rt_step. split; [reflexivity|now exists a,e]. }
  pose proof (proj2 (suffix_later _ _ _ Check Ow Path Run)) as Later.
  split; [exact (Nat.le_trans _ _ _ Clock (O.later_bound _ _ Later))|].
  unfold stepping,pace in Step. cbn [snd] in Step.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
  injection Step as _ <-.
  refine (@in_frames_if post inspect _ _ _ _ _ _ Frame (@entry_reviewed post x Frame) One).
  intros v k K s ->. exact Clock.
Qed.

Theorem construction_prefix : forall G d, checking i -> owed i -> led i G d ->
  installation_path (placed i) prepared (snd d) \/ monitoring (snd d).
Proof.
  intros * Check Ow Run. induction Run as [sigma|G [sigma x] a e d Run IH Step].
  - left. exact (checking_installation i prepared Check Ow opening_body).
  - cbn [snd] in IH. destruct IH as [Early|Active].
    + inversion Early as [c K Code Eq|u f v Force Init Next Eq]; subst.
      * right. exact (advance_monitoring _ _ _ _ _ _ Check Ow Run Step
          (begin_monitoring _ _ _ _ Ow Run Code)).
      * left. unfold stepping,pace in Step. cbn [snd] in Step.
        rewrite Force in Step. injection Step as _ <-. exact Next.
    + right. exact (advance_monitoring _ _ _ _ _ _ Check Ow Run Step Active).
Qed.

Lemma changed_store : forall G sigma p w k K s N, checking i -> owed i ->
  led i G (sigma,Running (Write false p w k) K s) ->
  assign false (memory s) p w = Some N -> ~ extends (memory s) N ->
  @in_frames post inspect (Running (Write false p w k) K s).
Proof.
  intros * Check Ow Run Put Changed.
  destruct (construction_prefix _ _ Check Ow Run) as [Early|[_ Frame]]; [|exact Frame].
  cbn [snd] in Early. inversion Early as [c J Code Eq|u e y Force Init Later Eq]; subst.
  - exact (proj2 (begin_monitoring _ _ _ _ Ow Run Code)).
  - specialize (Force (NativeUnrKernelMembers.allocator (environment i)) 0). cbn [NativeUnrMachine.step perform] in Force.
    rewrite Put in Force. injection Force as <- <-. contradiction (Changed Init).
Qed.

End Construction.
