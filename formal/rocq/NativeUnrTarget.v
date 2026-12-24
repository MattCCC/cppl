(* M7, docs/TRUST.md 5.5 and docs/ROADMAP.md. This is an OPEN target.
   A host must be fixed independently of the proof. In particular neither
   the source interpreter nor a filter on its successful replays supplies
   the set of starts, transitions or terminal configurations. *)
From Stdlib Require Import List NArith ZArith.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel
  EvidenceReplay ContextAdmission NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeKernelObjects NativeKernelEncoding NativeSourceOctets
  KernelEntry NativeObligations NativeKernelImageStorage NativeKernelPublicStack
  NativeKernelSoundness NativeKernelCallerLifetime NativeKernelOpenCaller.
Import ListNotations.
Local Open Scope nat_scope.

(* The objects of the last two have a gap: an empty Box, or a variant an
   exception left without a value. An object that was moved from is an object of
   its class still, one of these or a whole one: the defaulted moves leave a
   null Box, and a vector and a string that are empty. VMoved is only the word
   of the semantics for a place that has no value here; a caller inside the
   semantics that passes one has no run. *)
Inductive invocation :=
| Check : call -> image -> invocation
| Define : extension -> invocation
| CheckGap : open_call -> image -> invocation
| DefineGap : open_extension -> invocation.

Definition symbol i :=
  match i with Check _ _ | CheckGap _ _ => entry_point | Define _ | DefineGap _ => define_point end.
Definition environment i :=
  match i with
  | Check c _ => machine c
  | Define x => host x
  | CheckGap c _ => open_machine c
  | DefineGap x => open_host x
  end.

(* The adapter must expose *all* allowed orders, including exceptional
   transitions, and identify the first undefined operation even when no
   later observation is possible. Events are in execution order. *)
Inductive operation :=
| Access | Construct | Destroy | Allocate | Release | Library | Integer
| Floating | Control | Throw | Unwind | Publish.
Inductive event :=
| Action : operation -> event
| BeginCell : value -> event
| EndCell : nat -> event
| ChangeCell : bool -> place -> value -> event
| Tick | CatchStorage
| DepthRead : list Z -> bool -> event
| RequestAt : nat -> nat -> list need -> event
| Fault : operation -> event.

Record semantics := Machine {
  configuration : Type;
  start : list (list N * list N) -> positive -> configuration -> Prop;
  observe_arguments : configuration -> option invocation;
  transition : configuration -> event -> configuration -> Prop;
  observe_exit : configuration -> option (outcome state rv)
}.

(* In particular no configurable max_term_depth is used as translation
   fuel, and no mere existence of a possibly inconsistent model suffices. *)
Definition publication c r v :=
  exists P k payload,
    r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true payload) /\
    accepted P (revision c) payload /\ v = enc_of_prop P /\
    goal c = native_of_prop P /\ evidence c = KernelEntry.native_of_evid k /\
    (Z.of_nat (max_term_depth (limits c)) < 4294967295)%Z /\
    v <> enc_of_prop PFalse /\
    forall C, context_of (definitions c) C ->
      inhabited (model C) /\
      (exists l, forall l', l <= l' ->
        kernel_check_at_normal C (S (max_term_depth (limits c))) l' check_certificate P k = true) /\
      forall M : model C, Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.

Definition represented i :=
  match i with
  | Check c im => check_caller c im (before c) = true /\
      admitted (rows_of (definitions c)) /\ context_of (definitions c) (model_context c)
  | Define x => extendable x
  | CheckGap c im => open_caller c im (open_before c) = true /\ has_gap c /\
      admitted (rows_of (open_definitions c)) /\ context_of (open_definitions c) (open_model c)
  | DefineGap x => open_extendable x /\ definition_has_gap x
  end.

Definition check_exit c im o :=
  ends_exactly c (Some o) /\
  match o with
  | Returned t _ | Raised t _ =>
      check_caller c im t = true /\ caller_intact c t /\ advances_store (before c) t /\
      (forall p, expired (before c) p -> expired t p) /\
      match o with
      | Returned _ r => forall v, verdict_of r = Publishes v -> publication c r v
      | _ => True
      end
  | _ => False
  end.

(* A goal or an evidence with a gap is refused, or a request for storage is:
   nothing is published, and the caller finds its objects as they were. *)
Definition gap_exit c im o :=
  refuses_gap c (Some o) /\
  match o with
  | Returned t _ | Raised t _ =>
      open_caller c im t = true /\ advances_store (open_before c) t /\
      (forall p, expired (open_before c) p -> expired t p)
  | _ => False
  end.
(* The same of a Definition with a gap. The Context is as it was, and so is
   every other object but one the Definition was moved from. *)
Definition definition_gap_exit x o :=
  refuses_definition x (Some o) /\
  match o with Returned t _ | Raised t _ => next (open_store x) <= next t | _ => False end.

(* The failure must occur on THIS path, at the actual allocator index. *)
Definition caused E trace x :=
  exists op part ds, In (RequestAt op part ds) trace /\ serve E op part ds = Some x.

Definition post i trace o :=
  (match o with Raised _ x => caused (environment i) trace x | _ => True end) /\
  match i with
  | Check c im => check_exit c im o
  | Define x => extends_well x (Some o)
  | CheckGap c im => gap_exit c im o
  | DefineGap x => definition_gap_exit x o
  end.

Section Host.
Variable H : semantics.
Implicit Types s t : configuration H.
Inductive path : configuration H -> list event -> configuration H -> Prop :=
| Here s : path s [] s
| More s t u e es : transition H s e t -> path t es u -> path s (e :: es) u.

Definition successor t s := exists e, transition H s e t.
Definition defined e := match e with Fault _ => False | _ => True end.

(* Acc rules out even a single divergent choice. Progress rules out a
   stuck prefix. An outcome is a physical observation after all cleanup.
   An absent observation is never interpreted as an exception or refusal. *)
Definition completes i s :=
  Acc successor s /\
  forall trace t, path s trace t ->
    Forall defined trace /\
    match observe_exit H t with
    | None => exists u, successor u t
    | Some o => (forall u, ~ successor u t) /\ post i trace o
    end.

Definition at_entry f s :=
  exists i, observe_arguments H s = Some i /\ symbol i = f /\
    represented i /\ completes i s.

Definition universal_native_refinement :=
  forall f, f = entry_point \/ f = define_point ->
    (exists s, start H source_octets f s) /\
    forall s, start H source_octets f s -> at_entry f s.
End Host.
