(* Bind const references from the caller store, before looking at a
   verdict. Aliases retain the original place, including the version
   and path. Only by-value temporaries consume fresh names. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxFrames NativeCxxHeapLogic NativeCxxOperands NativeCxxOrderBridge
  NativeKernelEncoding NativeKernelArgumentOwners NativeKernelAcceptance
  NativeKernelPublicBindings NativeKernelPublicTrace NativeObligations.
Import ListNotations.
Local Open Scope nat_scope.

Definition install (s : state) r :=
  match r with
  | RVal v => (State ((next s,Cell 0 v) :: memory s) (S (next s)),at_cell (next s))
  | RLoc p | RMove p => (s,p)
  end.

Lemma installed : forall s r v, below (next s) (memory s) -> argument_is s v r ->
  let '(t,p) := install s r in
  binding_at r v (memory s) (next s) (memory t) (next t) p /\
  below (next t) (memory t) /\ extends (memory s) (memory t) /\
  fetch (memory t) p = Some v.
Proof.
  intros [M n] [w|p|p] v B Read; specialize (Read 0); cbn [install memory next] in *.
  - injection Read as ->. split;[repeat split|]. split.
    + apply below_cons;[eapply below_later;[exact B|lia]|lia].
    + split;[eapply extends_cons;[apply extends_refl|exact B|lia]|].
      eapply fetch_cell. apply lookup_cons_eq.
  - split;[repeat split|]. split;[exact B|]. split;[apply extends_refl|].
    cbn [read] in Read. unfold load in Read. cbn [memory] in Read.
    destruct (fetch M p) as [[]|]; congruence.
  - split;[repeat split|]. split;[exact B|]. split;[apply extends_refl|].
    cbn [read] in Read. unfold load in Read. cbn [memory] in Read.
    destruct (fetch M p) as [[]|]; congruence.
Qed.

Definition bind_inputs c :=
  let '(a,ctx) := install (before c) (context_argument c) in
  let '(b,q) := install a (goal_argument c) in
  let '(d,k) := install b (evidence_argument c) in
  let '(t,lim) := install d (limits_argument c) in
  (t,ctx,q,k,lim).

Lemma bound : forall c, supplied c ->
  let '(t,ctx,q,k,lim) := bind_inputs c in
  parameters (memory (before c)) (next (before c))
    (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c)
    (definitions c) (revision c) (goal c) (evidence c) (limits c)
    (memory t) (next t) ctx q k lim.
Proof.
  intros c (B & A & G & K & D & _).
  unfold bind_inputs.
  pose proof (installed _ _ _ B A) as R.
  destruct (install (before c) (context_argument c)) as [a ctx]. destruct R as (Ra & Ba & Xa & Fa).
  assert (Later : forall u v r, extends (memory (before c)) (memory u) ->
    argument_is (before c) v r -> argument_is u v r).
  { intros [M n] v r H F. destruct (before c) as [N l]. exact (argument_later _ _ _ _ _ _ F H). }
  pose proof (installed _ _ _ Ba (Later a _ _ Xa G)) as R.
  destruct (install a (goal_argument c)) as [b q]. destruct R as (Rb & Bb & Xb & Fb).
  pose proof (extends_trans _ _ _ Xa Xb) as Xab.
  pose proof (installed _ _ _ Bb (Later b _ _ Xab K)) as R.
  destruct (install b (evidence_argument c)) as [d k]. destruct R as (Rd & Bd & Xd & Fd).
  pose proof (extends_trans _ _ _ Xab Xd) as Xad.
  pose proof (installed _ _ _ Bd (Later d _ _ Xad D)) as R.
  destruct (install d (limits_argument c)) as [t lim]. destruct R as (Rt & Bt & Xt & Ft).
  exists (memory a),(next a),(memory b),(next b),(memory d),(next d).
  split;[exact Ra|]. split;[exact Rb|]. split;[exact Rd|]. split;[exact Rt|].
  split;[exact Bt|]. split;[exact (extends_trans _ _ _ Xad Xt)|].
  pose proof (extends_trans _ _ _ Xd Xt) as Xdt.
  exact (conj (fetch_extends _ _ _ _ Fa (extends_trans _ _ _ Xb Xdt))
    (conj (fetch_extends _ _ _ _ Fb Xdt) (conj (fetch_extends _ _ _ _ Fd Xt) Ft))).
Qed.

(* Use the same free/move and interference decision as the operand
   engine. A start tick is not a permanent assumption on all orders. *)
Definition prepare c us :=
  let '(t,ctx,q,k,lim) := bind_inputs c in
  (started us t,ctx,q,k,lim).

Theorem prepared : forall c us, supplied c ->
  let '(s,ctx,q,k,lim) := prepare c us in
  below (next s) (memory s) /\
  fetch (memory s) ctx = Some (enc_context (definitions c) (revision c)) /\
  fetch (memory s) q = Some (enc_prop (goal c)) /\
  fetch (memory s) k = Some (enc_evid (evidence c)) /\
  fetch (memory s) lim = Some (enc_limits (limits c)).
Proof.
  intros c us Ready. pose proof (bound _ Ready) as R. unfold prepare.
  destruct (bind_inputs c) as [[[[[M n] ctx] q] k] lim].
  destruct R as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & _ & Reads).
  destruct (started_state us M n) as (j & -> & Time).
  split;[exact (below_later n j M B Time)|exact Reads].
Qed.

(* Retire just the cells allocated by install, in reverse order.
   The caller owns all the other objects, including borrowed members. *)
Definition retire s r (result : option state) :=
  match r,result with
  | RVal _,Some t => release (next s) t
  | _,_ => result
  end.

Lemma retire_install : forall s r n,
  let t := fst (install s r) in
  next s <= next t /\ retire s r (Some (State (memory t) n)) = Some (State (memory s) n).
Proof.
  intros s [] n; cbn [install fst memory next retire release]; try rewrite Nat.eqb_refl;
    (split; [lia|reflexivity]).
Qed.

Definition retire_inputs c result :=
  let a := fst (install (before c) (context_argument c)) in
  let b := fst (install a (goal_argument c)) in
  let d := fst (install b (evidence_argument c)) in
  retire (before c) (context_argument c)
    (retire a (goal_argument c) (retire b (evidence_argument c)
      (retire d (limits_argument c) result))).

Theorem prepared_retired : forall c us n,
  let '(s,_,_,_,_) := prepare c us in
  next (before c) <= next s /\
  retire_inputs c (Some (State (memory s) n)) = Some (State (memory (before c)) n).
Proof.
  intros c us n. unfold prepare,bind_inputs,retire_inputs.
  pose proof (retire_install (before c) (context_argument c) n) as A.
  destruct (install (before c) (context_argument c)) as [a ctx]. cbn [fst] in *.
  pose proof (retire_install a (goal_argument c) n) as G.
  destruct (install a (goal_argument c)) as [b q]. cbn [fst] in *.
  pose proof (retire_install b (evidence_argument c) n) as K.
  destruct (install b (evidence_argument c)) as [d k]. cbn [fst] in *.
  pose proof (retire_install d (limits_argument c) n) as D.
  destruct (install d (limits_argument c)) as [[M l] lim]. cbn [fst] in *.
  destruct (started_state us M l) as (j & -> & Time).
  destruct A as [L1 A]. destruct G as [L2 G]. destruct K as [L3 K]. destruct D as [L4 D].
  cbn [memory next] in *. split;[lia|]. now rewrite D,K,G,A.
Qed.
