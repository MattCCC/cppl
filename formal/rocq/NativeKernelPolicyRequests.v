(* What the replay of a call asks for when a policy picks the order of the
   operands while they are evaluated. The order that the policy takes from a
   store is recorded (NativeKernelOrderTrace.itinerary). In that order the texts
   of the operands, and after them the text of the body, are one program of the
   machine, and it performs the replay. So a platform that serves the requests of
   this program refuses the replay nothing; of the other orders nothing is
   asked. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxPermutations.
From CppL Require Import NativeUnrMachine NativeUnrRealize NativeUnrProgram NativeUnrRun NativeKernelRunRequests.
From CppL Require Import NativeKernelOperandChoice NativeKernelAdaptiveOrder NativeKernelOrderCompiler NativeKernelOrderTrace.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The programs ps are the texts of the operands us. *)
Definition written (E : platform) (us : list operand) (ps : list (L.prog rv)) : Prop :=
  Forall2 (fun u p => performs E (act u) p) us ps.

(* The i-th of the texts that are left, as NativeKernelOperandChoice.take_operand
   takes the operand. *)
Fixpoint take_text {X} (i : nat) (head : X) (rest : list X) : list X * X * list X :=
  match i, rest with
  | S i, x :: xs => let '(ls, p, rs) := take_text i x xs in (head :: ls, p, rs)
  | _, _ => ([], head, rest)
  end.
Fixpoint one_by_one (ps : list (L.prog rv)) (body : list rv -> L.prog rv) : L.prog rv :=
  match ps with
  | [] => body []
  | p :: ps => L.sequel p (fun r => one_by_one ps (fun rs => body (r :: rs)))
  end.
(* The texts ps in the order of plan, each value put where its operand stands,
   and the body on the values. *)
Fixpoint planned (plan : list nat) (ps : list (L.prog rv)) (body : list rv -> L.prog rv) : L.prog rv :=
  match plan, ps with
  | i :: plan, head :: tail =>
      let '(ls, p, rs) := take_text i head tail in
      L.sequel p (fun r => planned plan (ls ++ rs) (fun values => body (put_result (length ls) r values)))
  | _, _ => one_by_one ps body
  end.

Lemma take_alike : forall (R : operand -> L.prog rv -> Prop) i u us p ps, R u p -> Forall2 R us ps ->
  let '(ls, v, rs) := take_operand i u us in let '(ls', q, rs') := take_text i p ps in
  Forall2 R ls ls' /\ R v q /\ Forall2 R rs rs'.
Proof.
  intros R i. induction i as [|i IH]; intros u us p ps H F; [cbn; repeat split; [constructor | exact H | exact F]|].
  inversion F as [|x q xs qs Hx Fx]; subst; [cbn; repeat split; [constructor | exact H | constructor]|]. cbn [take_operand take_text].
  specialize (IH x xs q qs Hx Fx). destruct (take_operand i x xs) as [[ls v] rs], (take_text i q qs) as [[ls' w] rs'].
  destruct IH as (Hl & Hv & Hr). repeat split; [constructor; assumption | exact Hv | exact Hr].
Qed.

Lemma in_turn_performed : forall E us ps, written E us ps -> forall k body, (forall rs, performs E (k rs) (body rs)) ->
  performs E (in_turn false us k) (one_by_one ps body).
Proof.
  intros E us ps W. induction W as [|u p us ps H W IH]; intros k body K near; cbn [in_turn one_by_one]; [exact (K [] near)|].
  apply realizes_sequel; [exact (H near)|]. intros r. exact (IH (fun rs => k (r :: rs)) (fun rs => body (r :: rs)) (fun rs => K (r :: rs)) near).
Qed.
Theorem planned_performed : forall E plan us ps, written E us ps -> forall k body, (forall rs, performs E (k rs) (body rs)) ->
  performs E (compile_plan rv plan us k) (planned plan ps body).
Proof.
  intros E plan. induction plan as [|i plan IH]; intros us ps W k body K; [exact (in_turn_performed E us ps W k body K)|].
  destruct W as [|u p us ps H W]; [intros near; exact (K [] near)|]. cbn [compile_plan planned].
  pose proof (take_alike _ i u us p ps H W) as T. destruct (take_operand i u us) as [[ls v] rs], (take_text i p ps) as [[ls' q] rs'].
  destruct T as (Hl & Hv & Hr). intros near. unfold advance. apply realizes_sequel; [exact (Hv near)|]. intros r.
  refine (IH (ls ++ rs) (ls' ++ rs') (Forall2_app Hl Hr) _ _ _ near). intros values. unfold splice. rewrite (Forall2_length Hl). apply K.
Qed.

(* At the depth at which it is recorded, the order is the policy's. *)
Theorem attempts_taken : forall A pick fuel history us (k : list rv -> exec A) d s, length us <= fuel ->
  choose_remaining A pick fuel history us k d s = compile_plan A (attempts pick fuel history us d s) us k d s.
Proof.
  intros A pick fuel. induction fuel as [|fuel IH]; intros history [|head tail] k d s Size; cbn [length] in Size; try reflexivity; [lia|].
  cbn [choose_remaining attempts]. destruct (take_operand (pick history s head tail) head tail) as [[ls u] rs] eqn:Pick. cbn [compile_plan].
  rewrite (take_at_position _ _ _ _ _ (proj1 (take_operand_split _ _ _ _ _ _ Pick))). unfold advance, chain.
  destruct (act u d s) as [[t r|t e| |]|]; try reflexivity. apply IH. rewrite (take_operand_length _ _ _ _ _ _ Pick). lia.
Qed.

(* E grants what the replay of pick from s asks for: at a depth at which it has
   come to an end, whichever, E serves the requests of the texts in the order
   taken. *)
Definition grants_policy (E : platform) (pick : next_pick) (us : list operand) (k : list rv -> exec rv)
    (ps : list (L.prog rv)) (body : list rv -> L.prog rv) (s : state) : Prop :=
  forall d o, adaptive_order rv pick us k d s = Some o -> grants E (planned (itinerary pick us d s) ps body) s.

Theorem policy_outcome : forall E pick us k ps body s, written E us ps -> (forall rs, performs E (k rs) (body rs)) ->
  grants_policy E pick us k ps body s ->
  forall d t e, adaptive_order rv pick us k d s = Some (Raised t e) -> storage_failure e = false.
Proof.
  intros E pick us k ps body s W K Grant d t e End. pose proof (Grant d _ End) as G. unfold adaptive_order in End.
  rewrite (attempts_taken rv pick (length us) [] us k d s (le_n _)) in End.
  exact (granted_outcome E _ _ s (planned_performed E _ us ps W k body K) G d t e End).
Qed.
