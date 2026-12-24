(* What the native kernel refinement has to prove, stated apart from the development that proves it.

   Each statement is a closed proposition over the interpreter of the pinned
   kernel sources, the model's checker and its semantics. A theorem discharges
   one only by having it as its type, so a conclusion that became weaker, a
   further premise, an execution path left out or a refinement merely assumed
   is a theorem of another type, which verify_native_obligations.sh refuses.

   This file states; formal/rocq proves. Nothing here may be changed to fit a
   proof (docs/TRUST.md 5.5). *)
From Stdlib Require Import String List ZArith Bool Permutation.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay ContextAdmission
  NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxPermutations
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
   the allocator, and a request for more bytes than the largest object has is
   a kind of std::bad_alloc of its own. The reported count and limit must be
   those of that request. *)
Definition failure_of (E : platform) (e : exception_kind) : Prop :=
  exists op part d,
    match demand_of E op d with
    | Enough => False
    | Invalid asked limit =>
        e = invalid_length E op d asked limit /\ (limit < asked)%Z /\ limit_of E limit
    | Ask r =>
        (e = AllocationFailure /\ valid_request r /\ refuses E op part r = true) \/
        (e = StorageFailure (bytes r, difference_max) /\ (difference_max < bytes r)%Z)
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

Local Open Scope string_scope.

(* ------------------------------------------------------------------------ *)
(* The ending of a call of check, exactly.                                   *)

(* The caller's memory after the call: every cell is as it was, no address
   below the next fresh one is given out again, and the four arguments read
   as the objects they were. *)
Definition left_as_it_was (c : call) (after : state) : Prop :=
  memory after = memory (before c) /\ (next (before c) <= next after)%nat /\
  argument_is after (enc_context (definitions c) (revision c)) (context_argument c) /\
  argument_is after (enc_prop (goal c)) (goal_argument c) /\
  argument_is after (enc_evid (evidence c)) (evidence_argument c) /\
  argument_is after (enc_limits (limits c)) (limits_argument c).

(* An Acceptance is the object whose proposition is a goal the model accepts,
   whose revision is that of the context given and which is valid; a
   Rejection is any object of the error side. An exception is a failure to
   get storage that the platform gave for some sequence of requests. Memory
   is as it was on every ending. *)
Definition ends_exactly (c : call) (o : option (outcome state rv)) : Prop :=
  match o with
  | None => True
  | Some (Returned after r) =>
      ((exists P,
          r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true
                 (VObj C_Acceptance
                    [(F_proposition_, enc_of_prop P); (F_revision, VShared (revision c)); (F_valid, VBool true)])) /\
          model_accepts c P)
       \/ (exists v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v)))
      /\ left_as_it_was c after
  | Some (Raised after e) =>
      left_as_it_was c after /\ storage_failure e = true /\ served (machine c) e /\ failure_of (machine c) e
  | Some Undefined => False
  | Some Terminated => False
  end.
Definition native_kernel_exact : Prop := forall c, callable c -> ends_exactly c (run c).

(* The exact ending is one of the endings of the refinement. *)
Theorem exact_suffices : native_kernel_exact -> native_kernel_refinement.
Proof.
  intros X c Hc. specialize (X c Hc). destruct (run c) as [[t r|t x| |]|]; cbn [ends_exactly ends_well] in *; try exact X.
  - destruct X as [V (_ & _ & _ & A2 & A3 & _)]. split; [|split; assumption].
    destruct V as [(P & -> & HP) | (v & ->)]; [|exact I].
    cbn [verdict_of]. split; [|exists P; exact HP]. destruct HP as [-> _]. reflexivity.
  - destruct X as [(HM & _) (_ & _ & F)]. split; assumption.
Qed.

(* ------------------------------------------------------------------------ *)
(* Contexts.                                                                 *)

(* Context::define of context.cpp, run from its source. *)
Definition define_point : positive := Eval vm_compute in kernel_named "kernel/src/context.cpp" "Context::define" 0.

(* A Definition object as a caller builds it: its types are whatever was
   written, types of the model or not, and its body is any native term. *)
Definition definition_object (id : nat) (name : string) (parameters : list raw_type) (result : raw_type)
    (body : native_term) : value :=
  VObj C_Definition
    [(F_id, VObj C_DefId [(F_value, V_index id)]); (F_name, VStr name);
     (F_parameters, VVec (RClass C_Type) (map enc_type parameters)); (F_result, enc_type result);
     (F_body, enc_term body)].

(* One call of Context::define, on any platform that keeps the contracts of
   NativeCxxPlatform, with any of its requests refused. The Context is an
   object of the caller or a member of one, and holds definitions it
   admitted. The Definition is given as a temporary, as an object that is
   copied, or as one that is moved from. *)
Record extension := Extension {
  host : platform; host_low_byte_first : bool; host_depth : nat; store_before : state;
  context_cell : nat; context_path : list step;
  context_definitions : list definition; context_revision : option nat;
  given_id : nat; given_name : string; given_parameters : list raw_type; given_result : raw_type;
  given_body : native_term;
  definition_argument : rv }.
Definition context_place (x : extension) : place := Place (context_cell x) None (context_path x).
Definition context_before (x : extension) : value := enc_context (context_definitions x) (context_revision x).
Definition given_definition (x : extension) : value :=
  definition_object (given_id x) (given_name x) (given_parameters x) (given_result x) (given_body x).
Definition hosted (x : extension) (v : value) : Prop := native (host x) (host_low_byte_first x) kernel_underlying [v].
(* Two places are apart: they lie in different cells, or in one cell where
   neither path begins with the other. Neither is then the other, an object
   that holds it or a part of it. *)
Definition apart (p q : place) : Prop :=
  root p = root q ->
  (forall rest, path p <> (path q ++ rest)%list) /\ (forall rest, path q <> (path p ++ rest)%list).
(* An object moved from is apart from the Context: it is a Definition, which
   holds no Context, and it is no part of the Context, whose definitions are
   reached as constants only. It may lie beside the Context in one cell, as
   another member of an object that holds both. *)
Definition extendable (x : extension) : Prop :=
  below (next (store_before x)) (memory (store_before x)) /\
  fetch (memory (store_before x)) (context_place x) = Some (context_before x) /\
  admitted (rows_of (context_definitions x)) /\
  argument_is (store_before x) (given_definition x) (definition_argument x) /\
  (forall p, definition_argument x = RMove p -> apart p (context_place x)) /\
  hosted x (context_before x) /\ hosted x (given_definition x).
Definition run_define (x : extension) : option (outcome state rv) :=
  kernel (host x) define_point [RLoc (context_place x); definition_argument x] (host_depth x) (store_before x).

(* The definition of the model a Definition object is: its types are types
   of the model and its body is a term of the model. *)
Definition denoted (x : extension) (d : definition) : Prop :=
  def_id d = given_id x /\ def_name d = given_name x /\
  map admit_native_type (given_parameters x) = map Some (def_parameters d) /\
  admit_native_type (given_result x) = Some (def_result d) /\
  given_body x = native_of_term (def_body d).
(* The caller's memory once the parameter is initialized: as it was, except
   that an object moved from is left moved from. *)
Definition handed_over (x : extension) (M : heap) : Prop :=
  match definition_argument x with
  | RVal _ | RLoc _ => M = memory (store_before x)
  | RMove p => assign false (memory (store_before x)) p VMoved = Some M
  end.

(* Every way a run of define can end. It appends the definition the object
   is, which is admitted under the definitions held, with a revision made from the
   counter, and changes no cell but the Context's: that cell holds what it
   held once the parameter was initialized, with the Context at its place
   replaced by the extended one, so an object beside the Context is as the
   call left it. Or it refuses, and then the Context and every other cell are
   as they were. Only a failure to get storage escapes as an exception, and
   then too the Context is as it was. No run has undefined behaviour or
   terminates. *)
Definition extends_well (x : extension) (o : option (outcome state rv)) : Prop :=
  match o with
  | None => True
  | Some (Returned after r) =>
      (next (store_before x) <= next after)%nat /\
      exists M, handed_over x M /\
        ((exists d revision g v g' v',
            r = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\ denoted x d /\
            admits (rows_of (context_definitions x))
              (ReplayDefinition (def_id d) (def_parameters d) (def_result d) (def_body d)) /\
            lookup (context_cell x) M = Some (Cell g v) /\
            path_set (context_path x) (enc_context (context_definitions x ++ [d]) (Some revision)) v = Some v' /\
            memory after = update (context_cell x) (Cell g' v') M /\
            fetch (memory after) (context_place x) = Some (enc_context (context_definitions x ++ [d]) (Some revision)) /\
            (next (store_before x) <= revision)%nat) \/
         (exists e, r = RVal (VExp RUnit (RClass C_CoreError) false e) /\ memory after = M /\
            fetch (memory after) (context_place x) = Some (context_before x)))
  | Some (Raised after e) =>
      storage_failure e = true /\ failure_of (host x) e /\
      (next (store_before x) <= next after)%nat /\ handed_over x (memory after) /\
      fetch (memory after) (context_place x) = Some (context_before x)
  | Some Undefined => False
  | Some Terminated => False
  end.
Definition native_definition_refinement : Prop := forall x, extendable x -> extends_well x (run_define x).
Definition native_definition_terminates : Prop := forall x, extendable x ->
  exists d, forall more,
    kernel (host x) define_point [RLoc (context_place x); definition_argument x] (d + more)%nat (store_before x) <> None.

(* What a Context holds to begin with is admitted, and define keeps it so:
   whatever a Context holds after a run of define is admitted. *)
Definition nothing_is_admitted : Prop := admitted (rows_of []).
Definition native_definition_keeps_admitted : Prop := forall x after r,
  extendable x -> run_define x = Some (Returned after r) ->
  exists ds revision, fetch (memory after) (context_place x) = Some (enc_context ds revision) /\ admitted (rows_of ds).
Theorem definition_refinement_suffices : native_definition_refinement -> native_definition_keeps_admitted.
Proof.
  intros R x after r Hx Run. specialize (R x Hx). rewrite Run in R. cbn [extends_well] in R.
  destruct R as [_ [M [_ [(d & revision & g & v & g' & v' & _ & _ & A & _ & _ & _ & F & _) | (e & _ & _ & F)]]]].
  - exists (context_definitions x ++ [d])%list, (Some revision). split; [exact F|].
    unfold rows_of. rewrite map_app. cbn [map]. apply admitted_more; [|exact A].
    destruct Hx as (_ & _ & H & _). exact H.
  - exists (context_definitions x), (context_revision x). split; [exact F|]. destruct Hx as (_ & _ & H & _). exact H.
Qed.

(* Definitions that are admitted are a context of the model, and it has a model. So
   the premise of the refinement of check can be met for every Context that
   define builds, and soundness in every model says something there. *)
Definition admitted_contexts_exist : Prop := forall ds, admitted (rows_of ds) -> exists C, context_of ds C.
Definition admitted_contexts_have_models : Prop := forall ds (C : context),
  admitted (rows_of ds) -> context_of ds C -> inhabited (model C).

(* What the native kernel publishes under a Context that define built: the
   context has a model, the published proposition holds in every model of
   it, and it is never falsity. *)
Definition native_kernel_sound_when_admitted : Prop := forall c after r published,
  callable c -> admitted (rows_of (definitions c)) ->
  run c = Some (Returned after r) -> verdict_of r = Publishes published ->
  inhabited (model (model_context c)) /\ published <> enc_of_prop PFalse /\
  exists P, published = enc_of_prop P /\
    forall M : model (model_context c), Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.

(* The definitions of the Contexts that define builds: none, as the
   default-constructed Context holds, and what a run of define that returned
   left in a Context that held such, whether it appended or refused. A copy of
   a Context holds what the Context holds. That the definitions held are
   admitted is not asked of the caller of define: the call need only be one
   that is extendable once they are. *)
Inductive define_builds : list definition -> Prop :=
| builds_nothing : define_builds []
| builds_more : forall x after r ds revision,
    define_builds (context_definitions x) ->
    (admitted (rows_of (context_definitions x)) -> extendable x) ->
    run_define x = Some (Returned after r) ->
    fetch (memory after) (context_place x) = Some (enc_context ds revision) ->
    define_builds ds.

(* What the native kernel publishes under a Context built so: check and the
   runs of define that led to its Context are composed, and no premise about
   the definitions is left to the caller. *)
Definition native_kernel_sound_when_built : Prop := forall c after r published,
  callable c -> define_builds (definitions c) ->
  run c = Some (Returned after r) -> verdict_of r = Publishes published ->
  inhabited (model (model_context c)) /\ published <> enc_of_prop PFalse /\
  exists P, published = enc_of_prop P /\
    forall M : model (model_context c), Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.

(* ------------------------------------------------------------------------ *)
(* Revision tokens.                                                          *)

(* Whether a value carries the shared token k somewhere. The revision of a
   Context is such a token. *)
Fixpoint carries (k : nat) (v : value) : bool :=
  let all := fix all (vs : list value) := match vs with [] => false | v :: vs => carries k v || all vs end in
  let fields := fix fields (fs : list (sym * value)) := match fs with
    | [] => false | (_, v) :: fs => carries k v || fields fs end in
  let rows := fix rows (rs : list (value * value)) := match rs with
    | [] => false | (a, b) :: rs => carries k a || carries k b || rows rs end in
  match v with
  | VShared (Some j) => Nat.eqb j k
  | VObj _ fs => fields fs
  | VVec _ vs | VInit vs => all vs
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v | VUniq (Some v) => carries k v
  | VMap _ _ _ rs => rows rs
  | _ => false
  end.

(* Every token an object of the store carries is below the counter: the
   machine makes a token in one place, from the counter, and moves the counter
   on. An argument given as a value carries only such tokens; one given as a
   place lies in the store. *)
Definition tokens_below (s : state) : Prop :=
  forall a c, lookup a (memory s) = Some c -> forall k, carries k (contents c) = true -> (k < next s)%nat.
Definition passes_below (n : nat) (r : rv) : Prop :=
  match r with RVal v => forall k, carries k v = true -> (k < n)%nat | RLoc _ | RMove _ => True end.

(* The machine starts with no object, and every function of the kernel
   sources keeps the tokens below the counter: on every platform, at every
   depth and on every ending it leaves such a store, does not move the counter
   back, and returns only tokens below the counter it leaves. *)
Definition tokens_start_below : Prop := tokens_below (State [] 0).
Definition tokens_stay_below : Prop := forall E i args d s o,
  tokens_below s -> Forall (passes_below (next s)) args -> kernel E i args d s = Some o ->
  match o with
  | Returned t r => tokens_below t /\ (next s <= next t)%nat /\ passes_below (next t) r
  | Raised t _ => tokens_below t /\ (next s <= next t)%nat
  | Undefined | Terminated => True
  end.

(* The revision define issues is new: no object of the store define was
   called on carries it. So a Context holds the revision of another only by
   being copied or moved from it. *)
Definition revision_is_new : Prop := forall x after r d revision,
  extendable x -> tokens_below (store_before x) ->
  run_define x = Some (Returned after r) ->
  fetch (memory after) (context_place x) = Some (enc_context (context_definitions x ++ [d]) (Some revision)) ->
  forall a c, lookup a (memory (store_before x)) = Some c -> carries revision (contents c) = false.

(* ------------------------------------------------------------------------ *)
(* The objects of a call.                                                    *)

(* The objects of a store, the newest first. What an object owns is part of
   its value, so it ends with the object. *)
Definition store_objects (s : state) : list nat := map fst (memory s).

(* A function of the kernel sources ends with the objects it was called with.
   Each object it made has ended, and each object of its caller is still
   there, when it returns and when it raises, whatever allocation the platform
   refuses. The premises are those of tokens_stay_below. *)
Definition calls_leave_objects : Prop := forall E i args d s o,
  tokens_below s -> Forall (passes_below (next s)) args -> kernel E i args d s = Some o ->
  match o with
  | Returned t _ => store_objects t = store_objects s
  | Raised t _ => store_objects t = store_objects s
  | Undefined | Terminated => True
  end.

(* ------------------------------------------------------------------------ *)
(* The order of operands.                                                    *)

(* The operands of a group that names nothing moved and is no braced list are
   evaluated in an order the platform chooses, after the counter moves once.
   Every such order is an arrangement of the operands, each evaluated once
   with its effects, and every arrangement is the order of some platform. The
   arrangements are the permutations. *)
Definition orders_are_arrangements : Prop := forall A E us (k : list rv -> exec A) s, free false us = true ->
  exists order run, arranged A us order run /\
    forall d, among E false us k d s = run k d (State (memory s) (S (next s))).
Definition arrangements_are_orders : Prop := forall A us order run, arranged A us order run -> free false us = true ->
  forall n, exists E, forall (k : list rv -> exec A) d M, among E false us k d (State M n) = run k d (State M (S n)).
Definition arrangements_are_permutations : Prop := forall A us order,
  (exists run, arranged A us order run) <-> Permutation order us.

(* ------------------------------------------------------------------------ *)
(* Each ending of define is one some run has, and check publishes under a   *)
(* Context that holds a definition.                                          *)

Definition definition_reachable : Prop := exists x after d revision,
  extendable x /\ run_define x = Some (Returned after (RVal (VExp RUnit (RClass C_CoreError) true VUnit))) /\
  fetch (memory after) (context_place x) = Some (enc_context (context_definitions x ++ [d]) (Some revision)).
(* define admits a Definition that is moved from beside the Context, out of
   the cell the Context lies in, and leaves it moved from. *)
Definition definition_moved_from_beside_reachable : Prop := exists x after p d revision,
  extendable x /\ definition_argument x = RMove p /\ root p = context_cell x /\
  run_define x = Some (Returned after (RVal (VExp RUnit (RClass C_CoreError) true VUnit))) /\
  fetch (memory after) (context_place x) = Some (enc_context (context_definitions x ++ [d]) (Some revision)) /\
  fetch (memory after) p = Some VMoved.
Definition definition_refusal_reachable : Prop := exists x after e,
  extendable x /\ run_define x = Some (Returned after (RVal (VExp RUnit (RClass C_CoreError) false e))).
Definition definition_exhaustion_reachable : Prop := exists x after,
  extendable x /\ run_define x = Some (Raised after AllocationFailure).
Definition defined_context_reachable : Prop := exists c published,
  callable c /\ definitions c <> [] /\ admitted (rows_of (definitions c)) /\ source_says c = Publishes published.

(* ------------------------------------------------------------------------ *)
(* Objects with a gap (RFC 0069).                                            *)

(* An exception or a move leaves a variant without a value or a Box without
   its object, and a caller can hand such an object over. NativeKernelOpenObjects
   has the trees of all objects of the two classes (`any_prop`, `any_evid`),
   the object of each (`enc_any_prop`, `enc_any_evid`), and what the guard of
   the kernel decides: `walk_prop` and `walk_evid` are true where no gap is. *)
From CppL Require Import NativeKernelOpenObjects.

(* One call of check on any objects of the two classes. *)
Record open_call := OpenCall {
  open_machine : platform; open_low_byte_first : bool; open_depth : nat; open_before : state;
  open_definitions : list definition; open_revision : option nat; open_model : context;
  open_goal : any_prop; open_evidence : any_evid; open_limits : core_limits;
  open_context_argument : rv; open_goal_argument : rv; open_evidence_argument : rv; open_limits_argument : rv }.
Definition open_lies (c : open_call) (v : value) : Prop :=
  native (open_machine c) (open_low_byte_first c) kernel_underlying [v].
(* As `callable`, with the two objects any of their class. *)
Definition open_callable (c : open_call) : Prop :=
  below (next (open_before c)) (memory (open_before c)) /\
  context_of (open_definitions c) (open_model c) /\
  argument_is (open_before c) (enc_context (open_definitions c) (open_revision c)) (open_context_argument c) /\
  argument_is (open_before c) (enc_any_prop (open_goal c)) (open_goal_argument c) /\
  argument_is (open_before c) (enc_any_evid (open_evidence c)) (open_evidence_argument c) /\
  argument_is (open_before c) (enc_limits (open_limits c)) (open_limits_argument c) /\
  open_lies c (enc_context (open_definitions c) (open_revision c)) /\ open_lies c (enc_any_prop (open_goal c)) /\
  open_lies c (enc_any_evid (open_evidence c)) /\ open_lies c (enc_limits (open_limits c)).
Definition open_run (c : open_call) : option (outcome state rv) :=
  kernel (open_machine c) entry_point
    [open_context_argument c; open_goal_argument c; open_evidence_argument c; open_limits_argument c]
    (open_depth c) (open_before c).
Definition has_gap (c : open_call) : Prop :=
  walk_prop (open_goal c) = false \/ walk_evid (open_evidence c) = false.
(* The registered call of an open one: the trees with their gaps closed. *)
Definition whole_call (c : open_call) : call :=
  Call (open_machine c) (open_low_byte_first c) (open_depth c) (open_before c) (open_definitions c)
    (open_revision c) (open_model c) (filled_prop (open_goal c)) (filled_evid (open_evidence c)) (open_limits c)
    (open_context_argument c) (open_goal_argument c) (open_evidence_argument c) (open_limits_argument c).

(* The ending of a call that was given a gap: a Rejection, or no storage for
   one; memory as it was. *)
Definition refuses_gap (c : open_call) (o : option (outcome state rv)) : Prop :=
  match o with
  | None => True
  | Some (Returned after r) =>
      (exists v, r = RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v)) /\
      memory after = memory (open_before c)
  | Some (Raised after e) =>
      memory after = memory (open_before c) /\ storage_failure e = true /\ failure_of (open_machine c) e
  | Some Undefined => False
  | Some Terminated => False
  end.
Definition native_kernel_refuses_gaps : Prop := forall c,
  open_callable c -> has_gap c -> refuses_gap c (open_run c).
Definition native_kernel_terminates_on_gaps : Prop := forall c, open_callable c -> has_gap c ->
  exists d, forall more,
    kernel (open_machine c) entry_point
      [open_context_argument c; open_goal_argument c; open_evidence_argument c; open_limits_argument c]
      (d + more)%nat (open_before c) <> None.
Definition gap_refusal_reachable : Prop := exists c after v,
  open_callable c /\ has_gap c /\
  open_run c = Some (Returned after (RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false v))).
(* On whole arguments the call ends as the registered call of the filled trees. *)
Definition native_kernel_keeps_whole : Prop := forall c, open_callable c ->
  walk_prop (open_goal c) = true -> walk_evid (open_evidence c) = true ->
  ends_exactly (whole_call c) (open_run c).

(* A Definition is an identifier, a name, the types of the parameters, a result
   type and a body, of which every type and term may have a gap. *)
Record any_definition := AnyDefinition {
  any_id : nat; any_name : string; any_parameters : list any_type; any_result : any_type; any_body : any_term }.
Definition enc_any_definition (d : any_definition) : value :=
  VObj C_Definition
    [(F_id, VObj C_DefId [(F_value, V_index (any_id d))]); (F_name, VStr (any_name d));
     (F_parameters, VVec (RClass C_Type) (map enc_any_type (any_parameters d))); (F_result, enc_any_type (any_result d));
     (F_body, enc_any_term (any_body d))].
Definition walk_definition (d : any_definition) : bool :=
  forallb walk_type (any_parameters d) && walk_type (any_result d) && walk_term (any_body d).

(* `extension`, with the Definition any of its class. *)
Record open_extension := OpenExtension {
  open_host : platform; open_host_low_byte_first : bool; open_host_depth : nat; open_store : state;
  open_context_cell : nat; open_context_path : list step;
  open_held : list definition; open_held_revision : option nat;
  open_given : any_definition;
  open_definition_argument : rv }.
Definition open_context_place (x : open_extension) : place := Place (open_context_cell x) None (open_context_path x).
Definition open_context_before (x : open_extension) : value := enc_context (open_held x) (open_held_revision x).
Definition open_hosted (x : open_extension) (v : value) : Prop :=
  native (open_host x) (open_host_low_byte_first x) kernel_underlying [v].
(* As `extendable`. *)
Definition open_extendable (x : open_extension) : Prop :=
  below (next (open_store x)) (memory (open_store x)) /\
  fetch (memory (open_store x)) (open_context_place x) = Some (open_context_before x) /\
  admitted (rows_of (open_held x)) /\
  argument_is (open_store x) (enc_any_definition (open_given x)) (open_definition_argument x) /\
  (forall p, open_definition_argument x = RMove p -> apart p (open_context_place x)) /\
  open_hosted x (open_context_before x) /\ open_hosted x (enc_any_definition (open_given x)).
Definition open_run_define (x : open_extension) : option (outcome state rv) :=
  kernel (open_host x) define_point [RLoc (open_context_place x); open_definition_argument x] (open_host_depth x) (open_store x).
Definition definition_has_gap (x : open_extension) : Prop := walk_definition (open_given x) = false.
(* The registered extension of the same call, with the gaps of the body closed. *)
Definition whole_extension (x : open_extension) : extension :=
  Extension (open_host x) (open_host_low_byte_first x) (open_host_depth x) (open_store x) (open_context_cell x) (open_context_path x)
    (open_held x) (open_held_revision x) (any_id (open_given x)) (any_name (open_given x)) (any_parameters (open_given x))
    (any_result (open_given x)) (filled_term (any_body (open_given x))) (open_definition_argument x).

(* The store once the parameter is made: as it was, except that an object moved
   from is left moved from, as `handed_over` has it. *)
Definition open_handed_over (x : open_extension) (M : heap) : Prop :=
  match open_definition_argument x with
  | RVal _ | RLoc _ => M = memory (open_store x)
  | RMove p => assign false (memory (open_store x)) p VMoved = Some M
  end.
(* The ending of a call that was given a gap: a CoreError, or no storage for the
   parameter or for the error. The Context is as it was, and so is every other
   object of the caller but one the Definition was moved from. *)
Definition refuses_definition (x : open_extension) (o : option (outcome state rv)) : Prop :=
  match o with
  | None => True
  | Some (Returned after r) =>
      (exists e, r = RVal (VExp RUnit (RClass C_CoreError) false e)) /\
      open_handed_over x (memory after) /\ fetch (memory after) (open_context_place x) = Some (open_context_before x)
  | Some (Raised after e) =>
      storage_failure e = true /\ failure_of (open_host x) e /\
      open_handed_over x (memory after) /\ fetch (memory after) (open_context_place x) = Some (open_context_before x)
  | Some Undefined => False
  | Some Terminated => False
  end.
Definition native_definition_refuses_gaps : Prop := forall x,
  open_extendable x -> definition_has_gap x -> refuses_definition x (open_run_define x).
Definition native_definition_terminates_on_gaps : Prop := forall x, open_extendable x -> definition_has_gap x ->
  exists d, forall more,
    kernel (open_host x) define_point [RLoc (open_context_place x); open_definition_argument x] (d + more)%nat (open_store x) <> None.
Definition definition_gap_refusal_reachable : Prop := exists x after e,
  open_extendable x /\ definition_has_gap x /\
  open_run_define x = Some (Returned after (RVal (VExp RUnit (RClass C_CoreError) false e))).
(* On a whole Definition the call ends as the registered extension does. *)
Definition native_definition_keeps_whole : Prop := forall x, open_extendable x -> walk_definition (open_given x) = true ->
  extends_well (whole_extension x) (open_run_define x).
