(* Context ancestry without assuming admission, a checker verdict, or
   a successful run of the interpreter. Copies preserve the two indices.
   After a move the empty source has the default indices again. *)
From Stdlib Require Import List Wellfounded.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelEncoding NativeKernelPublicStack NativeSourceOctets KernelEntry
  NativeObligations NativeKernelAdmittedContexts NativeKernelDefinitionRefinement
  NativeKernelTokens
  NativeKernelArgumentOwners NativeKernelOpenCaller
  NativeUnrTarget NativeUnrProgress NativeUnrCompose NativeUnrKernel.
Import ListNotations.

Definition final_store (o : outcome state rv) :=
  match o with Returned t _ | Raised t _ => Some t | _ => None end.

Section Host.
Variable H : semantics.
Inductive ancestry : list definition -> option nat -> Prop :=
| Default : ancestry [] None
| After x s es u o t ds token :
    ancestry (context_definitions x) (context_revision x) ->
    start H source_octets define_point s ->
    observe_arguments H s = Some (Define x) ->
    NativeUnrTarget.path H s es u -> observe_exit H u = Some o ->
    final_store o = Some t ->
    fetch (memory t) (context_place x) = Some (enc_context ds token) ->
    ancestry ds token
| AfterGap x s es u o t ds token :
    ancestry (open_held x) (open_held_revision x) ->
    start H source_octets define_point s ->
    observe_arguments H s = Some (DefineGap x) ->
    NativeUnrTarget.path H s es u -> observe_exit H u = Some o ->
    final_store o = Some t ->
    fetch (memory t) (open_context_place x) = Some (enc_context ds token) ->
    ancestry ds token.

Definition physical i :=
  match i with
  | Check c im => check_caller c im (before c) = true /\
      context_of (definitions c) (model_context c)
  | Define x =>
      below (next (store_before x)) (memory (store_before x)) /\
      (forall p, definition_argument x = RMove p -> apart p (context_place x)) /\
      exists owners im, definition_image x owners im
  | CheckGap c im => open_caller c im (open_before c) = true /\ has_gap c /\
      context_of (open_definitions c) (open_model c)
  | DefineGap x =>
      below (next (open_store x)) (memory (open_store x)) /\ definition_has_gap x /\
      (forall p, open_definition_argument x = RMove p -> apart p (open_context_place x)) /\
      exists owners im, open_definition_image x owners im
  end.
Definition prior i :=
  match i with
  | Check c _ => ancestry (definitions c) (revision c)
  | Define x => ancestry (context_definitions x) (context_revision x)
  | CheckGap c _ => ancestry (open_definitions c) (open_revision c)
  | DefineGap x => ancestry (open_held x) (open_held_revision x)
  end.

Definition native_entry_contract :=
  forall f, f = entry_point \/ f = define_point ->
    (exists s, start H source_octets f s) /\
    forall s, start H source_octets f s ->
      exists i, observe_arguments H s = Some i /\ symbol i = f /\ physical i /\ prior i.

(* The induction hypothesis about earlier calls can be used to
   interpret the current one. There is no recursive premise about
   executions of the current function. *)
Definition step_inputs i :=
  match i with
  | Check c _ => supplied c
  | CheckGap c _ => open_supplied c /\ has_gap c
  | Define _ | DefineGap _ => inputs i
  end.

Definition native_transition_simulation :=
  forall i s, start H source_octets (symbol i) s -> observe_arguments H s = Some i ->
    step_inputs i -> exists inv W smaller rank, well_founded smaller /\ inv [] s /\
      local_steps H (boundary i) inv W smaller rank.

Variable Entries : native_entry_contract.
Variable Steps : native_transition_simulation.

Lemma finish_definition : forall x s es u o,
  start H source_octets define_point s -> observe_arguments H s = Some (Define x) ->
  define_builds (context_definitions x) ->
  NativeUnrTarget.path H s es u -> observe_exit H u = Some o ->
  extendable x /\ exists turns d, run_define (with_choice x turns d) = Some o.
Proof.
  intros * Start Args Built Walk Exit.
  destruct (proj2 (Entries _ (or_intror eq_refl)) _ Start)
    as (i & Read & _ & Image & _).
  rewrite Args in Read. injection Read as <-.
  destruct Image as (Base & Apart & View).
  assert (Ready : inputs (Define x)) by exact (conj Base (conj Built (conj Apart View))).
  split;[exact (represented_from_inputs built_admitted _ Ready)|].
  destruct (Steps (Define x) s Start Args Ready) as (inv & W & lt & rank & _ & Init & Each).
  pose proof (proj2 (preserve H _ _ _ _ _ Each _ _ _ Walk [] Init)) as At.
  specialize (Each _ _ At). rewrite Exit in Each. exact (proj1 (proj2 Each)).
Qed.
Lemma finish_gap : forall x s es u o,
  start H source_octets define_point s -> observe_arguments H s = Some (DefineGap x) ->
  define_builds (open_held x) ->
  NativeUnrTarget.path H s es u -> observe_exit H u = Some o ->
  definition_gap_exit x o.
Proof.
  intros * Start Args Built Walk Exit.
  destruct (proj2 (Entries _ (or_intror eq_refl)) _ Start)
    as (i & Read & _ & Image & _).
  rewrite Args in Read. injection Read as <-.
  destruct Image as (Base & Gap & Apart & View).
  assert (Ready : inputs (DefineGap x)) by exact (conj Base (conj Gap (conj Built (conj Apart View)))).
  destruct (Steps (DefineGap x) s Start Args Ready) as (inv & W & lt & rank & _ & Init & Each).
  pose proof (proj2 (preserve H _ _ _ _ _ Each _ _ _ Walk [] Init)) as At.
  specialize (Each _ _ At). rewrite Exit in Each. exact (proj1 (proj2 Each)).
Qed.

(* On a refusal use the returned Context itself. On a throw the
   Context is unchanged even if the caller's Definition was moved. A
   call with a gap ends in one of these two ways. *)
Theorem from_ancestry : forall ds token, ancestry ds token -> define_builds ds.
Proof.
  intros ds token Prior. induction Prior as [|x s es u o t ds token Earlier IH Start Args Walk Exit Store Read
                                             |x s es u o t ds token Earlier IH Start Args Walk Exit Store Read].
  - constructor.
  - destruct (finish_definition _ _ _ _ _ Start Args IH Walk Exit) as [Ready (turns & d & Run)].
    destruct o as [a r|a e| |];try discriminate; injection Store as ->.
    + exact (builds_more (with_choice x turns d) t r ds token IH (fun _ => choice_extendable _ _ _ Ready) Run Read).
    + pose proof (source_definition_refinement (with_choice x turns d) (choice_extendable _ _ _ Ready)) as Well.
      rewrite Run in Well. destruct Well as (_ & _ & _ & _ & Same).
      change (fetch (memory t) (context_place x) = Some (context_before x)) in Same.
      rewrite Read in Same. unfold context_before in Same.
      rewrite (context_definitions_unique ds (context_definitions x) token (context_revision x)
        ltac:(congruence)). exact IH.
  - destruct (finish_gap _ _ _ _ _ Start Args IH Walk Exit) as [Refused _].
    assert (Same : fetch (memory t) (open_context_place x) = Some (open_context_before x)).
    { destruct o as [a r|a e| |];try discriminate; injection Store as ->;
        [exact (proj2 (proj2 Refused))|exact (proj2 (proj2 (proj2 Refused)))]. }
    rewrite Read in Same. unfold open_context_before in Same.
    rewrite (context_definitions_unique ds (open_held x) token (open_held_revision x)
      ltac:(congruence)). exact IH.
Qed.

(* The token consequence is conditional on the old store's clock.
   The proof does not ask that any particular new token be fresh. *)
Theorem observed_revision : forall x s es u t r d token,
  start H source_octets define_point s -> observe_arguments H s = Some (Define x) ->
  NativeUnrTarget.path H s es u -> observe_exit H u = Some (Returned t r) ->
  fetch (memory t) (context_place x) =
    Some (enc_context (context_definitions x ++ [d]) (Some token)) ->
  tokens_below (store_before x) ->
  forall a c, lookup a (memory (store_before x)) = Some c -> carries token (contents c) = false.
Proof.
  intros * Start Args Walk Exit Read Clock.
  destruct (proj2 (Entries _ (or_intror eq_refl)) _ Start)
    as (i & Observed & _ & _ & Earlier).
  rewrite Args in Observed. injection Observed as <-.
  destruct (finish_definition _ _ _ _ _ Start Args (from_ancestry _ _ Earlier) Walk Exit)
    as [Ready (turns & fuel & Run)].
  exact (new_revision_is_new (with_choice x turns fuel) t r d token (choice_extendable _ _ _ Ready) Clock Run Read).
Qed.

Theorem images_and_steps : native_host_simulation H.
Proof.
  intros f Public. destruct (Entries _ Public) as [Can Decode].
  split;[exact Can|]. intros s Start.
  destruct (Decode _ Start) as (i & Args & Name & Raw & Past).
  assert (Ready : inputs i).
  { destruct i as [c im|x|c im|x].
    - exact (conj (proj1 Raw) (conj (from_ancestry _ _ Past) (proj2 Raw))).
    - exact (conj (proj1 Raw) (conj (from_ancestry _ _ Past) (proj2 Raw))).
    - exact (conj (proj1 Raw) (conj (proj1 (proj2 Raw)) (conj (from_ancestry _ _ Past) (proj2 (proj2 Raw))))).
    - exact (conj (proj1 Raw) (conj (proj1 (proj2 Raw)) (conj (from_ancestry _ _ Past) (proj2 (proj2 Raw))))). }
  exists i. split;[exact Args|]. split;[exact Name|]. split;[exact Ready|].
  apply Steps;[now rewrite Name|exact Args|].
  destruct i as [c im|x|c im|x];[exact (caller_supplied c im (proj1 Ready))|exact Ready| |exact Ready].
  exact (conj (open_caller_supplied c im (proj1 Ready)) (proj1 (proj2 Ready))).
Qed.

Theorem refinement_from_history : universal_native_refinement H.
Proof. exact (refinement_from_steps H images_and_steps). Qed.
End Host.
