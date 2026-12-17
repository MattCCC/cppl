(* What the native kernel refinement has to prove, stated apart from the development that proves it.

   Each statement is a closed proposition over the interpreter of the pinned
   kernel sources, the model's checker and its semantics. A theorem discharges
   one only by having it as its type, so a conclusion that became weaker, a
   further premise, an execution path left out or a refinement merely assumed
   is a theorem of another type, which verify_native_obligations.sh refuses.

   This file states; formal/rocq proves. Nothing here may be changed to fit a
   proof (docs/TRUST.md 5.5). *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay
  NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation NativeCxxLogic KernelEntry.
Import ListNotations.

(* A caller passes an object or a place that holds it. *)
Definition argument_is (s : state) (v : value) (r : rv) : Prop := forall d, read r d s = Some (Returned s v).

(* The model's context of the definitions a native Context holds. *)
Definition rows_of (ds : list definition) : list replay_definition :=
  map (fun d => ReplayDefinition (def_id d) (def_parameters d) (def_result d) (def_body d)) ds.
Definition context_of (ds : list definition) (C : context) : Prop :=
  (forall d, c_sig C d = replay_sig (rows_of ds) d) /\ (forall d, c_body C d = replay_body (rows_of ds) d).

(* One call of `check`, on any platform that keeps the contracts of
   NativeCxxPlatform, with any of its requests refused, and any native objects
   given, the ones no model term denotes included. *)
Record call := Call {
  machine : platform; low_byte_first : bool; depth : nat; before : state;
  definitions : list definition; revision : option nat; model_context : context;
  goal : native_prop; evidence : native_evid; limits : core_limits;
  context_argument : rv; goal_argument : rv; evidence_argument : rv; limits_argument : rv }.
(* The object lies in the memory of the machine: its integers are spelled by
   bytes and its storage by blocks that do not overlap. No bound on a number or
   a length is asked for; those follow. *)
Definition lies (c : call) (v : value) : Prop := native (machine c) (low_byte_first c) kernel_underlying [v].
Definition callable (c : call) : Prop :=
  below (next (before c)) (memory (before c)) /\
  context_of (definitions c) (model_context c) /\
  argument_is (before c) (enc_context (definitions c) (revision c)) (context_argument c) /\
  argument_is (before c) (enc_prop (goal c)) (goal_argument c) /\
  argument_is (before c) (enc_evid (evidence c)) (evidence_argument c) /\
  argument_is (before c) (enc_limits (limits c)) (limits_argument c) /\
  lies c (enc_context (definitions c) (revision c)) /\ lies c (enc_prop (goal c)) /\
  lies c (enc_evid (evidence c)) /\ lies c (enc_limits (limits c)).
Definition run (c : call) : option (outcome state rv) :=
  kernel (machine c) entry_point
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c] (depth c) (before c).

(* The model accepts this goal on this evidence, the two being the trees the
   native objects are. *)
Definition model_accepts (c : call) (P : prop) : Prop :=
  goal c = native_of_prop P /\
  exists e normal_fuel linear_fuel,
    evidence c = native_of_evid e /\
    kernel_check_at_normal (model_context c) normal_fuel linear_fuel check_certificate P e = true.

(* The request that stopped the operation. The library rejects an invalid
   count before asking the allocator. A valid request can only be refused by
   the allocator, and an array larger than the largest object has its own
   exception. The reported count and limit must be those of that request. *)
Definition failure_of (E : platform) (e : exception_kind) : Prop :=
  exists op part d,
    match demand_of E op d with
    | Enough => False
    | Invalid asked limit =>
        e = invalid_length E op d asked limit /\ (limit < asked)%Z /\ limit_of E limit
    | Ask r =>
        (e = AllocationFailure /\ valid_request r /\ refuses E op part r = true) \/
        (e = ArrayLengthFailure (Some (bytes r, difference_max)) /\ (difference_max < bytes r)%Z)
    end.
(* Every way a run can end. An acceptance publishes the goal given, and the
   model accepts it; the caller's objects are as they were. Only a failure to
   get storage escapes as an exception, and no run has undefined behaviour or
   terminates. A run still going at this depth has said nothing. *)
Definition ends_well (c : call) (o : option (outcome state rv)) : Prop :=
  match o with
  | None => True
  | Some (Returned after r) =>
      match verdict_of r with
      | Publishes published => published = enc_prop (goal c) /\ exists P, model_accepts c P
      | Refuses => True
      | NoVerdict => False
      end /\
      argument_is after (enc_prop (goal c)) (goal_argument c) /\
      argument_is after (enc_evid (evidence c)) (evidence_argument c)
  | Some (Raised after e) => memory after = memory (before c) /\ failure_of (machine c) e
  | Some Undefined => False
  | Some Terminated => False
  end.
Definition native_kernel_refinement : Prop := forall c, callable c -> ends_well c (run c).

(* Every call ends at some depth, and at that depth however much more is given. *)
Definition native_kernel_terminates : Prop := forall c, callable c ->
  exists d, forall more,
    kernel (machine c) entry_point
      [context_argument c; goal_argument c; evidence_argument c; limits_argument c] (d + more)%nat (before c) <> None.

(* What the two are for: what the native kernel publishes holds in every model
   of the admitted definitions. *)
Definition native_kernel_soundness : Prop := forall c after r published,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes published ->
  exists P, published = enc_of_prop P /\
    forall M : model (model_context c), Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Theorem refinement_suffices : native_kernel_refinement -> native_kernel_soundness.
Proof.
  intros R c after r published Hc Run V. specialize (R c Hc). rewrite Run in R.
  cbn [ends_well] in R. rewrite V in R.
  destruct R as [[Same [P [Goal [e [n [l [_ Accept]]]]]]] _].
  exists P. split; [now rewrite Same, Goal|]. intro M.
  eapply kernel_check_at_normal_sound; [|exact Accept].
  intros s k K sg. exact (check_certificate_sound s k K sg).
Qed.
Definition native_kernel_consistent : Prop := forall c after r published,
  callable c -> run c = Some (Returned after r) -> verdict_of r = Publishes published ->
  inhabited (model (model_context c)) -> published <> enc_of_prop PFalse.

(* The checking judgment's own endpoints, restated. *)
Definition checker_is_sound : Prop := forall (C : context) (M : model C) (P : prop) (e : evid certificate),
  kernel_check C P e = true -> Semantics.holds (m_carrier C M) (m_interp C M) [] P.
Definition checker_is_consistent : Prop := forall (C : context), model C -> forall e : evid certificate,
  kernel_check C PFalse e = false.
Definition solvable (s : system) : Prop := exists sg, Forall (sat sg) (constraints s) /\
  forall a b, In (a, b) (disjunctions s) -> sat sg a \/ sat sg b.
Definition certificates_refute : Prop := forall (s : system) (k : certificate), check_certificate s k = true -> ~ solvable s.

(* Which rule an evidence term applies. A new rule leaves this match
   incomplete, and all_rules short, until it is covered. *)
Inductive rule : Type :=
| Refl | AllI | AllE | Hyp | ImpI | ImpE | EqE | Cond | Lin | AndI | AndE | OrI | OrE | FalseE | Ind | ExI | ExE
| FloatRow | IntRow.
Definition all_rules : list rule :=
  [Refl; AllI; AllE; Hyp; ImpI; ImpE; EqE; Cond; Lin; AndI; AndE; OrI; OrE; FalseE; Ind; ExI; ExE; FloatRow; IntRow].
Definition rule_of (e : evid certificate) : rule :=
  match e with
  | ERefl => Refl | EAllI _ _ => AllI | EAllE _ _ _ => AllE | EHyp _ => Hyp | EImpI _ _ => ImpI
  | EImpE _ _ _ => ImpE | EEqE _ _ _ _ _ _ => EqE | Checker.ECond _ _ _ _ _ _ _ => Cond | ELin _ _ => Lin
  | EAndI _ _ => AndI | EAndE _ _ _ => AndE | EOrI _ _ => OrI | EOrE _ _ _ _ => OrE | EFalseE _ => FalseE
  | EInd _ _ _ => Ind | EExI _ _ _ _ => ExI | EExE _ _ _ => ExE | EFloat _ _ => FloatRow | EInt _ _ => IntRow
  end.
Definition every_rule_listed : Prop := forall r : rule, In r all_rules.
(* The rules an evidence term applies anywhere. *)
Fixpoint applied (e : evid certificate) : list rule :=
  rule_of e ::
  match e with
  | ERefl | EHyp _ | EFloat _ _ | EInt _ _ => []
  | EAllI _ a | EAllE _ a _ | EImpI _ a | EAndE _ a _ | EOrI a _ | EFalseE a | EExI _ _ _ a => applied a
  | EImpE _ a b | EEqE _ _ _ _ a b | Checker.ECond _ _ _ _ _ a b | EAndI a b | EInd _ a b | EExE _ a b =>
      applied a ++ applied b
  | EOrE _ a b c => applied a ++ applied b ++ applied c
  | ELin fs _ => flat_map (fun f => applied (snd f)) fs
  end.
Definition empty_context : context :=
  Build_context (fun _ => None) (fun _ => None)
    (fun d ps R H => match H in _ = o return match o with Some _ => ty_ok R = true | None => True end with eq_refl => I end)
    (fun d ps R b H _ => match H in _ = o return match o with Some _ => type_of (fun _ => None) (rev ps) b = Some R | None => True end with eq_refl => I end).

(* No rule is dead in the model or in the source, and none accepts whatever it
   is given: each is applied by evidence accepted, and by evidence refused. *)
Definition every_rule_accepts : Prop := forall r : rule, exists P e,
  In r (applied e) /\ kernel_check empty_context P e = true.
Definition every_rule_refuses : Prop := forall r : rule, exists P e,
  In r (applied e) /\ kernel_check empty_context P e = false.

(* The source on a goal and evidence of the model, nothing defined or refused. *)
Definition plain_call (P : prop) (e : evid certificate) : call :=
  Call plain_platform true (Z.to_nat 20000) (State [] 0) [] None empty_context (native_of_prop P) (native_of_evid e)
    declared_limits (RVal (enc_context [] None)) (RVal (enc_of_prop P)) (RVal (enc_evid (native_of_evid e)))
    (RVal (enc_limits declared_limits)).
Definition source_says (c : call) : verdict :=
  match run c with Some (Returned _ r) => verdict_of r | _ => NoVerdict end.
Definition every_rule_publishes : Prop := forall r : rule, exists P e published,
  In r (applied e) /\ source_says (plain_call P e) = Publishes published.

(* The premise of the refinement can be met, by values and by places, and each
   way a run may end is one some run ends. *)
Definition acceptance_reachable : Prop := exists c published, callable c /\ source_says c = Publishes published.
Definition acceptance_reachable_by_reference : Prop := exists c published,
  callable c /\ source_says c = Publishes published /\
  Forall (fun r => exists p, r = RLoc p)
    [context_argument c; goal_argument c; evidence_argument c; limits_argument c].
Definition rejection_reachable : Prop := exists c, callable c /\ source_says c = Refuses.
Definition exhaustion_reachable : Prop := exists c s, callable c /\ run c = Some (Raised s AllocationFailure).
Definition length_failure_reachable : Prop :=
  exists c s asked limit, callable c /\ (limit < asked)%Z /\
    run c = Some (Raised s (LengthFailure (Some (asked, limit)))).

(* The specification itself: falsity holds in no interpretation, the empty
   context has a model, so soundness is about something, and distinct goals are
   distinct objects, so a published proposition cannot be read as another. *)
Definition falsity_is_false : Prop := forall Abs (I : interp Abs) rho, ~ Semantics.holds Abs I rho PFalse.
Definition a_model_exists : Prop := inhabited (model empty_context).
Definition goals_are_told_apart : Prop := forall P Q, native_of_prop P = native_of_prop Q -> P = Q.
Definition truth_is_not_trivial : Prop :=
  (exists P e, kernel_check empty_context P e = true) /\ (forall e, kernel_check empty_context PFalse e = false).
