(* The two public calls on every platform that has the ABI of a caller's.

   What a caller owes speaks of its platform only through the sizes and
   alignments of objects: that its arguments lie in memory. So a caller that
   may enter check or Context::define on one platform may enter it on every
   platform with the same ABI, whatever that says at any count of its clock
   (`supplied_every`, `extendable_every`). NativeUnrCalls then gives the end of
   every run of the call there (`check_every`, `define_every`), and
   NativeUnrPlatforms turns that into the two premises NativeUnrAdaptive
   asks of machine A: on every sequence of answers the machine with its picks
   ends and reaches no bad configuration (`call_paces`).

   Under M7 (NativeUnrScope.m7): a host that answers the questions of a
   container itself is compared with the proven host on a platform that is
   known only after its run. This module is why that platform, whichever it
   is, has a complete run of the proven host from the same call. *)
From Stdlib Require Import List ZArith Bool Arith.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeKernelArgumentOwners NativeKernelSourceDispatch KernelEntry NativeObligations
  NativeUnrMachine NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrCheck NativeUnrCompose NativeUnrHost NativeUnrCalls.
Import ListNotations.
Local Open Scope nat_scope.

(* The same call, and the same definition, on another platform. *)
Definition on_machine (c : call) (F : platform) : call :=
  Call F (low_byte_first c) (depth c) (before c) (definitions c) (revision c) (model_context c) (goal c) (evidence c)
    (limits c) (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c).
Definition on_host (x : extension) (F : platform) : extension :=
  Extension F (host_low_byte_first x) (host_depth x) (store_before x) (context_cell x) (context_path x)
    (context_definitions x) (context_revision x) (given_id x) (given_name x) (given_parameters x) (given_result x)
    (given_body x) (definition_argument x).
Definition answered (i : invocation) (pi : nat -> reply) : invocation :=
  match i with
  | Check c im => Check (on_machine c (replying (machine c) pi)) im
  | Define x => Define (on_host x (replying (host x) pi))
  end.
Lemma answered_environment : forall i pi, environment (answered i pi) = replying (environment i) pi.
Proof. intros [c im|x] pi; reflexivity. Qed.
Lemma answered_launched : forall i pi f, launched (answered i pi) f = launched i f.
Proof. intros [c im|x] pi f; reflexivity. Qed.

(* That objects lie in memory is said of the ABI alone. *)
Lemma native_every : forall E pi low under vs, native E low under vs -> native (replying E pi) low under vs.
Proof. intros E pi low under vs H. exact H. Qed.

Lemma supplied_every : forall c pi, supplied c -> supplied (on_machine c (replying (machine c) pi)).
Proof.
  intros c pi (B & A1 & A2 & A3 & A4 & R1 & R2 & R3 & R4).
  exact (conj B (conj A1 (conj A2 (conj A3 (conj A4 (conj (native_every _ pi _ _ _ R1) (conj (native_every _ pi _ _ _ R2)
    (conj (native_every _ pi _ _ _ R3) (native_every _ pi _ _ _ R4))))))))).
Qed.
Lemma extendable_every : forall x pi, extendable x -> extendable (on_host x (replying (host x) pi)).
Proof.
  intros x pi (B & F & A & Arg & Apart & H1 & H2).
  exact (conj B (conj F (conj A (conj Arg (conj Apart (conj (native_every _ pi _ _ _ H1) (native_every _ pi _ _ _ H2))))))).
Qed.

(* Every run of the call ends there, as the boundary asks, and not badly. *)
Theorem check_every : forall c im pi, supplied c -> exists o,
  leads (replying (machine c) pi) (entered captured) (opened captured)
    (fun es => check_facts (on_machine c (replying (machine c) pi)) es o)
    (launched (Check c im) entry_point) (Stopped o) /\
  o <> Undefined /\ o <> Terminated.
Proof.
  intros c im pi S. destruct (check_ends _ im (supplied_every c pi S)) as [o L]. exists o. split; [exact L|].
  destruct (leads_run _ _ _ _ _ _ L) as (es & _ & Facts).
  destruct o as [t r|t e| |]; [split; discriminate | split; discriminate | exact (False_ind _ Facts) | exact (False_ind _ Facts)].
Qed.
Theorem define_every : forall x pi, extendable x -> exists o,
  leads (replying (host x) pi) (entered captured) (opened captured)
    (fun es => boundary (Define (on_host x (replying (host x) pi))) es o)
    (launched (Define x) define_point) (Stopped o) /\
  extends_well (on_host x (replying (host x) pi)) (Some o) /\ o <> Undefined /\ o <> Terminated.
Proof.
  intros x pi R. destruct (define_ends _ (extendable_every x pi R)) as (o & L & Well). exists o.
  split; [exact L|]. split; [exact Well|].
  destruct o as [t r|t e| |]; [split; discriminate | split; discriminate | exact (False_ind _ Well) | exact (False_ind _ Well)].
Qed.

(* The call as machine A of NativeUnrAdaptive: its premises `ends` and `safe`. *)
Definition ready (i : invocation) : Prop := match i with Check c _ => supplied c | Define x => extendable x end.
Definition stepping (i : invocation) : reply -> drawing -> option (event * drawing) :=
  pace (environment i) (entered captured) (opened captured).
Definition begun (i : invocation) (sigma : nat -> nat) : drawing := (sigma, launched i (symbol i)).

Theorem call_paces : forall i sigma, ready i -> forall pi,
  Acc (after drawing reply event count (stepping i) pi) (begun i sigma) /\
  forall d, reaches drawing reply event count (stepping i) pi (begun i sigma) d -> ~ lost d.
Proof.
  intros [c im|x] sigma R pi; unfold stepping, begun; cbn [environment symbol].
  - destruct (check_every c im pi R) as (o & L & NU & NT). split.
    + exact (paces_end _ _ _ pi _ _ o L sigma).
    + exact (paces_safe _ _ _ pi _ _ o L NU NT sigma).
  - destruct (define_every x pi R) as (o & L & _ & NU & NT). split.
    + exact (paces_end _ _ _ pi _ _ o L sigma).
    + exact (paces_safe _ _ _ pi _ _ o L NU NT sigma).
Qed.
