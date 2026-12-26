(* The argument of a push is determined by the source expression.
   Project this information from the same invariant that accounts for
   closures and the destructor's slot, on the actual led history. *)
From Stdlib Require Import List String Bool ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeUnrTarget
  NativeUnrHost NativeUnrMachine NativeUnrMarks NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferInput
  NativeUnrBufferFactSource NativeUnrBufferClosures NativeUnrBufferGrants NativeUnrScope.
From CppL Require NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Theorem reachable_push : forall i sigma G j mk p r k K s, owed i ->
  led i G (sigma, Running (Invoke j [RLoc p;r] k) K s) ->
  mark_at marks j = Some mk -> mark_role mk = Method "push_back" -> safe_operand r.
Proof.
  intros i sigma G j mk p r k K s Ow Run Mk Role.
  destruct (frames_along i G _ Ow Run) as (H & _ & fresh & (_ & _ & Check & _) & _).
  assert (P : pushing j = true) by (unfold pushing; rewrite Mk, Role; reflexivity).
  exact (Check P).
Qed.

Theorem push_separate : forall i sigma G j mk p r k K s, owed i ->
  led i G (sigma, Running (Invoke j [RLoc p;r] k) K s) ->
  mark_at marks j = Some mk -> mark_role mk = Method "push_back" ->
  match r with RMove _ => False | RLoc q => ~ object_place G q | RVal _ => True end.
Proof.
  intros i sigma G j mk p r k K s Ow Run Mk Role.
  pose proof (reachable_push _ _ _ _ _ _ _ _ _ _ Ow Run Mk Role) as P.
  destruct r; try exact P. intros [W _]. exact (P W).
Qed.

Definition granted_access G x :=
  match x with
  | Running (Load p _) _ _ | Running (Peek p _) _ _ =>
      object_place G p -> O.grant G = Some (root p)
  | Running (Write _ p _ _) _ _ =>
      In (root p) (O.objects G) -> O.grant G = Some (root p)
  | _ => True
  end.

Definition protected := forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> granted_access G (snd d).

Theorem uses_protected : protected -> object_access.
Proof.
  intros Protect i G [sigma x] Ow Fit Run.
  pose proof (Protect i G _ Ow Fit Run) as Access.
  destruct x as [c K s| |]; try exact I. destruct c; try exact I; try exact Access.
  destruct args as [|[v|p|p] [|r [|b rest]]]; try exact I.
  intros mk Mk Role _. exact (push_separate _ _ _ _ _ _ _ _ _ _ Ow Run Mk Role).
Qed.

Theorem origin_at_declaration : reserve_sites -> reserve_origin.
Proof.
  intros Sites i sigma G p n k K s t xs z Ow Fit Run Object Vec Ask.
  destruct (Sites i sigma G p n k K s Ow Fit Run Object) as
    (pi & tau & kind & current & env & tail & finish & Ks & u & H & ys & v & path & Le & Rows & Ev & Node & Steps).
  destruct (frames_along i H _ Ow Le) as (D & (_ & _ & Bound & _) & _).
  exact (measured i pi tau kind current env tail finish Ks u ys v path _ Bound Rows Ev Node Steps t xs z Vec Ask).
Qed.

Theorem protected_stays : protected -> reserve_origin -> stays.
Proof. intro Protect. exact (object_stays (uses_protected Protect)). Qed.

Theorem after_protection : protected -> reserve_origin -> m7 host.
Proof. intros Protect Origin. exact (after_closures (protected_stays Protect Origin)). Qed.

Theorem after_declaration : protected -> reserve_sites -> m7 host.
Proof. intros Protect Sites. exact (after_protection Protect (origin_at_declaration Sites)). Qed.
