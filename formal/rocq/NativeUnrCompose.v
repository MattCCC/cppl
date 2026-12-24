(* Backward proof rule for the open M7 target. One invariant and
   descent proof per entry state suffice. The local rule ranges over
   the machine's successors, never the successors of a replay. *)
From Stdlib Require Import List Wellfounded.
From CppL Require Import ContextAdmission NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxRepresentation NativeCxxOrderBridge NativeKernelEncoding
  NativeKernelRepresentation NativeKernelInterface NativeKernelChecker
  NativeKernelImageStorage NativeKernelPublicStack NativeKernelArgumentOwners
  NativeSourceOctets KernelEntry NativeObligations NativeKernelOpenObjects NativeKernelOpenDefinition NativeKernelOpenCaller
  NativeUnrTarget NativeUnrProgress NativeUnrCheck NativeUnrGap.
Import ListNotations.

(* A decoder can supply the definition history rather than a logical
   admission proof. For define, check the two objects together, with
   their places in that same image. *)
Definition definition_image x owners im :=
  read_image (host x) (host_low_byte_first x) kernel_underlying owners im = true /\
  exposes (memory (store_before x)) owners (RLoc (context_place x)) (context_before x) /\
  exposes (memory (store_before x)) owners (definition_argument x) (given_definition x).
(* The same of any Definition of its class, and that on a whole one it is the
   same. *)
Definition open_definition_image x owners im :=
  read_image (open_host x) (open_host_low_byte_first x) kernel_underlying owners im = true /\
  exposes (memory (open_store x)) owners (RLoc (open_context_place x)) (open_context_before x) /\
  exposes (memory (open_store x)) owners (open_definition_argument x) (enc_any_definition (open_given x)).
Theorem image_of_whole : forall x owners im, walk_definition (open_given x) = true ->
  (open_definition_image x owners im <-> definition_image (whole_extension x) owners im).
Proof. intros x owners im W. unfold open_definition_image. rewrite (walked_definition _ W). reflexivity. Qed.

Definition inputs i :=
  match i with
  | Check c im => check_caller c im (before c) = true /\
      define_builds (definitions c) /\ context_of (definitions c) (model_context c)
  | Define x =>
      below (next (store_before x)) (memory (store_before x)) /\
      define_builds (context_definitions x) /\
      (forall p, definition_argument x = RMove p -> apart p (context_place x)) /\
      exists owners im, definition_image x owners im
  | CheckGap c im => open_caller c im (open_before c) = true /\ has_gap c /\
      define_builds (open_definitions c) /\ context_of (open_definitions c) (open_model c)
  | DefineGap x =>
      below (next (open_store x)) (memory (open_store x)) /\ definition_has_gap x /\
      define_builds (open_held x) /\
      (forall p, open_definition_argument x = RMove p -> apart p (open_context_place x)) /\
      exists owners im, open_definition_image x owners im
  end.

(* The depth of the translation, and the numbers by which it names the orders
   of operands, belong to the proof of the call. The native caller supplies
   and predicts neither. All answers to requests stay those of the host. *)
Definition with_choice x turns d :=
  Extension (turning (host x) turns) (host_low_byte_first x) d (store_before x)
    (context_cell x) (context_path x) (context_definitions x) (context_revision x)
    (given_id x) (given_name x) (given_parameters x) (given_result x)
    (given_body x) (definition_argument x).
Lemma choice_extendable : forall x turns d, extendable x -> extendable (with_choice x turns d).
Proof. intros x turns d Ready. exact Ready. Qed.
Lemma choice_well : forall x turns d o, extends_well (with_choice x turns d) o -> extends_well x o.
Proof. intros x turns d o Well. exact Well. Qed.
(* Naming the orders as the host does is one of the ways. *)
Lemma own_choice : forall x, with_choice x (turn (host x)) (host_depth x) = x.
Proof. intros []. unfold with_choice. cbn. f_equal. unfold turning. destruct host. reflexivity. Qed.

Definition boundary i es o :=
  match i with
  | Check c _ => check_facts c es o
  | Define x =>
      (exists turns d, run_define (with_choice x turns d) = Some o) /\
      match o with Raised _ e => caused (host x) es e | _ => True end
  | CheckGap c _ => gap_facts c es o
  | DefineGap x => definition_gap_exit x o /\ match o with Raised _ e => caused (open_host x) es e | _ => True end
  end.

(* H, including observation of the original physical arguments and of
   the actual return object, is fixed before any invariant is chosen. *)
Definition native_host_simulation H :=
  forall f, f = entry_point \/ f = define_point ->
    (exists s, start H source_octets f s) /\
    forall s, start H source_octets f s ->
      exists i, observe_arguments H s = Some i /\ symbol i = f /\ inputs i /\
      exists inv W smaller rank, well_founded smaller /\ inv [] s /\
        local_steps H (boundary i) inv W smaller rank.

Section Components.
Variable built : forall ds, define_builds ds -> admitted (rows_of ds).
Variable definitions_ok : native_definition_refinement.

Lemma represented_from_inputs : forall i, inputs i -> represented i.
Proof.
  intros [c im|x|c im|x].
  - intros [Image [History Tables]]. exact (conj Image (conj (built _ History) Tables)).
  - intros (B & History & Apart & owners & im & Image & Context & Given).
    pose proof (proj1 (image_exact _ _ _ _) (ex_intro _ im Image)) as Objects.
    split;[exact B|]. split;[exact (borrow_fetch _ _ _ _ Context)|].
    split;[exact (built _ History)|].
    split;[exact (read_exposed _ _ _ _ _ _ _ Objects Given)|]. split;[exact Apart|].
    split;[exact (borrow_native _ _ _ _ _ _ _ Objects Context)|
           exact (exposed_native _ _ _ _ _ _ _ Objects Given)].
  - intros (Image & Gap & History & Tables). exact (conj Image (conj Gap (conj (built _ History) Tables))).
  - intros (B & Gap & History & Apart & owners & im & Image & Context & Given).
    pose proof (proj1 (image_exact _ _ _ _) (ex_intro _ im Image)) as Objects. split;[|exact Gap].
    split;[exact B|]. split;[exact (borrow_fetch _ _ _ _ Context)|].
    split;[exact (built _ History)|].
    split;[exact (read_exposed _ _ _ _ _ _ _ Objects Given)|]. split;[exact Apart|].
    split;[exact (borrow_native _ _ _ _ _ _ _ Objects Context)|
           exact (exposed_native _ _ _ _ _ _ _ Objects Given)].
Qed.

Lemma boundary_sound : forall i es o, represented i -> boundary i es o -> post i es o.
Proof.
  intros [c im|x|c im|x] es o Ready Done.
  - exact (facts_sound _ _ _ _ Ready Done).
  - destruct Done as [(turns & d & Run) Failure]. split;[exact Failure|].
    pose proof (definitions_ok (with_choice x turns d) (choice_extendable _ _ _ Ready)) as Result.
    rewrite Run in Result. exact (choice_well _ _ _ _ Result).
  - exact (gap_facts_sound _ _ _ _ Ready Done).
  - exact (conj (proj2 Done) (proj1 Done)).
Qed.

Theorem compose : forall H, native_host_simulation H -> universal_native_refinement H.
Proof.
  intros H Local f Public. destruct (Local f Public) as [Can Start].
  split;[exact Can|]. intros s Begin.
  destruct (Start s Begin) as (i & Observe & Name & Input & inv & W & lt & rank & WF & Init & Step).
  pose proof (represented_from_inputs i Input) as Ready.
  exists i. split;[exact Observe|]. split;[exact Name|]. split;[exact Ready|].
  exact (run_to_boundary H (boundary i) inv W lt rank WF Step i s Init
    (fun es o => boundary_sound i es o Ready)).
Qed.
End Components.
