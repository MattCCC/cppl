(* Preservation of element addresses during a member invocation. This
   includes every nested call, loop turn and exception continuation. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeKernelProgram
  NativeUnrTarget NativeUnrBufferMachine NativeUnrBufferLibrary NativeUnrBufferSource
  NativeUnrFrameSpots NativeUnrBufferHost NativeUnrBufferJoin.
From CppL Require NativeUnrFrameBodies.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope bprog_scope.

Definition disciplined x :=
  match x with
  | BRunning c K _ => legal c /\ Forall saved K
  | BUnwound _ K _ => Forall saved K
  | BStopped _ => True
  end.

Local Lemma location : forall own h p, object (spot_at own h p).
Proof.
  intros. unfold spot_at. destruct (resolve kernel_anatomy own h p) as [l|] eqn:Here; [|exact I].
  unfold resolve in Here.
  repeat lazymatch type of Here with
  | (match ?v with _ => _ end = _) => destruct v; try discriminate Here
  end; injection Here as <-; exact I.
Qed.

Local Lemma member_program : forall F i seen asks structural p args, Forall item args ->
  within item (member_call F i seen asks structural p args).
Proof.
  intros * Args. unfold member_call.
  eapply chain with (P:=any).
  - destruct seen; [apply loads; exact I|apply peeks].
  - intros v _. destruct (header_parts F v) as [[[t data] n]|]; [|apply blocked].
    eapply chain with (P:=any).
    + intros k K. destruct asks; apply K; exact I.
    + intros. link; [apply calls; constructor; [exact I|exact Args]|].
      eapply chain with (P:=any).
      * destruct structural; [unfold renew; elementary|apply pure]; exact I.
      * intros. apply pure. assumption.
Qed.
Local Lemma deed_program : forall i d own h a t, legal (text_of i d own h a t BReturn).
Proof.
  intros. destruct d; cbn [text_of]; apply member_program;
    first [intros r R; exact R|repeat constructor; apply location].
Qed.

Lemma starting : forall E m,
  disciplined (BRunning (j_text (joint_of (NativeUnrBufferJoin.member E) m)) [] (p_store m)).
Proof.
  intros E m. split; [|constructor]. unfold joint_of, NativeUnrBufferJoin.member.
  repeat lazymatch goal with
    | |- legal (j_text (match ?v with _ => _ end)) => destruct v
    | |- legal (j_text nothing) => exact I
    | |- legal (j_text (Joint (text_of _ _ _ _ _ _ BReturn) _ _)) => apply deed_program
    | |- legal (j_text (Joint (member_body _ _ _ _ ?t ?i [] BReturn) _ _)) =>
        exact (NativeUnrFrameBodies.entered kernel_names E t kernel_functions i [] (Forall_nil _))
    end.
Qed.

Local Ltac top K Rest :=
  destruct K as [|frame K]; [exact I|];
  inversion Rest as [|? ? Head Tail]; subst;
  destruct frame; cbn [saved] in Head; try exact I.

Lemma next_command : forall E x e y,
  bstep E (kernel_buffer E) x = Some (e,y) -> disciplined x -> disciplined y.
Proof.
  intros E [c K h|ex K h|] e y Step Ok; [| |discriminate Step].
  - injection Step as Eq. apply (f_equal (@snd event bconfig)) in Eq.
    cbn [snd] in Eq. rewrite <- Eq. clear Eq.
    destruct Ok as [Body Rest]. destruct c; cbn [legal] in Body;
      cbn [NativeUnrBufferMachine.perform snd].
    + destruct (spot_fetch h l) as [v|]; [destruct (proper v)|]; try exact I.
      exact (conj (proj2 Body v) Rest).
    + destruct (spot_fetch h l) as [v|]; [exact (conj (Body v) Rest)|exact I].
    + destruct (spot_assign _ _ _ _); [exact (conj (proj2 Body) Rest)|exact I].
    + match goal with |- context [serve ?a ?b ?c ?d] => destruct (serve a b c d) end; [exact Rest|exact (conj (Body _) Rest)].
    + destruct (freed _ _ _); [exact (conj Body Rest)|exact I].
    + match goal with |- context [serve ?a ?b ?c ?d] => destruct (serve a b c d) end; [exact Rest|exact (conj Body Rest)].
    + exact (conj Body Rest).
    + split; [apply Body|constructor; [exact I|exact Rest]].
    + split; [exact (proj2 Body)|constructor; [exact (proj1 Body)|assumption]].
    + top K Rest; try exact (conj Body Tail).
      destruct (popped _ _); [exact (conj Body Tail)|exact I].
    + split; [exact (proj1 Body)|constructor; assumption].
    + top K Rest. destruct leaving as [x|].
      * exact (conj (proj2 Head _ Body) Tail).
      * exact (conj (proj1 Head) Rest).
    + split; [apply NativeUnrFrameBodies.entered; exact (proj1 Body)|].
      constructor; [exact (proj2 Body)|assumption].
    + top K Rest. exact (conj (Head _ Body) Tail).
    + exact Rest.
    + exact I.
  - injection Step as Eq. apply (f_equal (@snd event bconfig)) in Eq.
    cbn [snd] in Eq. rewrite <- Eq. clear Eq.
    unfold NativeUnrBufferMachine.unwind. top K Ok; try exact Tail.
    + destruct (popped a h); [exact Tail|exact I].
    + specialize (Head ex).
      match type of Head with match ?v with _ => _ end => destruct v end;
        [exact (conj Head Tail)|exact Tail].
Qed.
