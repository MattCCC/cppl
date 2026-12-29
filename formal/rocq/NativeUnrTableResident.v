From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableProjection NativeUnrTableQuestions
  NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableRangeSteps NativeUnrSpecialSource.
From CppL Require NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module B := NativeUnrBufferEndpoint.
Module H := NativeUnrBufferHost.
Lemma dispatch_is_marked : forall s p w x, dispatch_site s p = Some (w,x) -> at_table p = true.
Proof.
  intros s p w initial Dispatch. destruct p as [E [sigma [c K own h| | |]]]; try discriminate.
  destruct c; try discriminate.
  lazymatch goal with j : BinNums.positive |- _ =>
    repeat match goal with
    | H : context [dispatch_site _ (_,(_,H.PRunning (Invoke ?id _ _) _ _ _))] |- _ =>
      let rec split_id x :=
        first [is_var x; destruct x; try discriminate Dispatch |
          lazymatch x with BinNums.xI ?a => split_id a | BinNums.xO ?a => split_id a end] in
      split_id id
    end
  end.
  all: reflexivity.
Qed.

(* A borrow keeps its header and backing cells across the intervening
   client steps. The next member uses the site left by reception. *)
Definition resident_step (x : segment) : option (event * segment) :=
  match x with
  | AtClient s p =>
    if at_table p then segment_step (AtSite s p)
    else match B.stepP p with
         | Some (e,q) => Some (e,AtClient s q)
         | None => None end
  | _ => segment_step x
  end.

Local Abbreviation runs := (walk segment event resident_step).

Lemma resident_client : forall s p es q,
  walk B.point event non_table_step p es q -> runs (AtClient s p) es (AtClient s q).
Proof.
  intros * Run. induction Run as [x|x e y fs z Step Rest IH];[constructor|].
  destruct (non_table_step_exact _ _ _ Step) as [Outside Next].
  econstructor;[cbn [resident_step];now rewrite Outside,Next|exact IH].
Qed.

Lemma resident_text : forall x es y, walk segment event segment_step x es y -> runs x es y.
Proof.
  intros * Run. induction Run as [x|x e y fs z Step Rest IH];[constructor|].
  eapply Move;[|exact IH]. destruct x; [exact Step|exact Step|discriminate].
Qed.

Lemma resident_member : forall s p es t q,
  walk segment event segment_step (AtSite s p) es (AtClient t q) ->
  runs (AtClient s p) es (AtClient t q).
Proof.
  intros * Run. inversion Run as [|? e y tail ? Step Rest]; subst.
  eapply Move;[|exact (resident_text _ _ _ Rest)].
  assert (Member : at_table p = true).
  { cbn [segment_step] in Step. unfold launch_site in Step.
    destruct (dispatch_site s p) as [[w x]|] eqn:Dispatch;[|discriminate Step].
    exact (dispatch_is_marked _ _ _ _ Dispatch). }
  cbn [resident_step]. now rewrite Member.
Qed.

Lemma resident_join : forall x es y fs z, runs x es y -> runs y fs z -> runs x (es ++ fs) z.
Proof.
  intros * Run Tail. induction Run; [exact Tail|econstructor; eauto].
Qed.
