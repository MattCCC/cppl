(* The checker's proof state over the platform E, the frames F and the store S.

   NativeKernelChecker.proof_state speaks of the checker's store alone: the
   locals and the assumptions are two sequences in two cells. `proof_frames`
   adds the source side: the same two sequences are the elements of two live
   FrameBuffers of a source store F (NativeKernelFrames.frames). It names no
   capacity and no array, so it is the same claim before and after a call
   that reallocated.

   `proof_frames_reframe` is the general step: whatever a part of the run did
   to the source store and to the two sequences, if it wrote no other cell of
   the checker's store and left frames for the contexts it ends with, the
   proof state holds for those contexts.

   `validate_frames` and `check_under_frames` are that step for a call of
   validate_proposition and of check_under, for every proposition and every
   evidence. They are statements about the run on the checker's sequences
   (NativeKernelChecker.validate_at, check_under_at): F is the source store
   the call started from, and the claim on return is that its buffers still
   stand for the sequences, so that a source run resumes from them. They do
   not run frame_buffer.hpp for the pushes and pops inside the call. That
   source run, for every proposition, is the open part recorded in
   NativeKernelFrames.

   `validate_then_frames` is two such calls in a row, the shape of an
   implication, a conjunction and a disjunction in validate_proposition: the
   second starts from the proof state the first returned, with no claim
   about where the first left the arrays. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Certificate Checker NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface
  NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers
  NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferCheck NativeKernelEvidence
  NativeKernelPropositions NativeKernelCheckRefinement NativeKernelFrameBufferNested NativeKernelFrames.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The proof state of the checker, and its two sequences as the elements of
   the two buffers of the source store: the locals in object 0 and the
   assumptions in object 2, with whatever room they have. *)
Definition proof_frames (E : platform) ds L G H pc pd pl pa (F S : state) : Prop :=
  proof_state ds L G H pc pd pl pa (memory S) (next S) /\
  exists cl ca, frames E F S (stacks pl pa G H cl ca).

(* The two buffers, by content. *)
Lemma proof_frames_buffers : forall pl pa G H cl ca,
  buffer_in (stacks pl pa G H cl ca) 0 pl binders (types_of G) /\
  buffer_in (stacks pl pa G H cl ca) 2 pa hypotheses (assumptions_of H).
Proof.
  intros pl pa G H cl ca. split.
  - exists (Buffer pl binders (types_of G) cl). repeat split.
  - exists (Buffer pa hypotheses (assumptions_of H) ca). repeat split.
Qed.

(* The reframe lemma of the proof state. From V to W only the two sequences
   were written, the counter did not go back, and the source store F' has
   frames for the contexts G' and H' the part ended with. Where F' has the
   arrays and how much room is left to it. *)
Theorem proof_frames_reframe : forall E ds L G H pc pd pl pa F V m F' W l G' H' cl ca,
  proof_frames E ds L G H pc pd pl pa F (State V m) -> m <= l ->
  preserved (initial_stacks pl pa G H) V W ->
  frames E F' (State W l) (stacks pl pa G' H' cl ca) ->
  every ty_fits G' -> every premise_fits H' ->
  proof_frames E ds L G' H' pc pd pl pa F' (State W l).
Proof.
  intros E ds L G H pc pd pl pa F V m F' W l G' H' cl ca [P _] Later Keep Fr TG TH.
  cbn [memory next] in P. split.
  - exact (resume_state E ds L G H pc pd pl pa V m F' W l G' H' cl ca P Later Keep (proj2 Fr) TG TH).
  - exists cl, ca. exact Fr.
Qed.

(* A return of the checker that wrote the two sequences back as they were:
   the frames the call started from still stand for them. *)
Lemma framed_frames : forall E ds L G H pc pd pl pa F V m t cl ca,
  proof_state ds L G H pc pd pl pa V m -> frames E F (State V m) (stacks pl pa G H cl ca) ->
  m <= next t -> framed V pl pa (locals_value G) (premises_value H) t ->
  proof_frames E ds L G H pc pd pl pa F t.
Proof.
  intros E ds L G H pc pd pl pa F V m [W l] cl ca St [B T] Later Fm. cbn [next] in Later.
  pose proof (retag_stacks E F V m (State W l) pl pa G H cl ca T Fm) as T'.
  pose proof St as (_ & _ & _ & _ & _ & _ & _ & FG & _ & FH & _).
  split.
  - exact (resume_state E ds L G H pc pd pl pa V m F W l G H cl ca St Later
      (apart_preserved pl pa G H V W
         (framed_outside V pl pa (locals_value G) (premises_value H) (State W l) Fm)) T' FG FH).
  - exists cl, ca. split; [exact B | exact T'].
Qed.

(* An object of the caller that is neither sequence reads the same after
   such a return. *)
Lemma gives_framed : forall V pl pa vl va t r v,
  framed V pl pa vl va t -> away r pl pa -> gives V r v -> gives (memory t) r v.
Proof.
  intros V pl pa vl va t r v [gl [ga Eq]] Aw Gv. rewrite Eq.
  exact (gives_update_away pl (Cell gl vl) r v (update pa (Cell ga va) V) pl pa Aw (or_introl eq_refl)
           (gives_update_away pa (Cell ga va) r v V pl pa Aw (or_intror eq_refl) Gv)).
Qed.

(* validate_proposition, on any proposition. *)
Definition validation (refuse : platform) (pc : rv) (pl : nat) (b pd : rv) (depth : nat) :=
  kernel refuse (check_function "validate_proposition" 0)
    [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))].

Theorem validate_frames : forall E refuse ds L G H pc pd pl pa b depth P F V m,
  proof_frames E ds L G H pc pd pl pa F (State V m) ->
  gives V b (enc_prop P) -> fits_prop P -> away b pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  wp (validation refuse pc pl b pd depth)
    (fun t r => m <= next t /\ framed V pl pa (locals_value G) (premises_value H) t /\
       proof_frames E ds L G H pc pd pl pa F t /\ validated ds G P r)
    (fun t x => m <= next t /\ disturbed V pl pa t /\ only_allocation x)
    (State V m).
Proof.
  intros E refuse ds L G H pc pd pl pa b depth P F V m [St [cl [ca Fr]]] Gb FP Ab Dp.
  cbn [memory next] in St. unfold validation.
  eapply wp_mono;
    [exact (validate_spec type_of_ok describe_kind_holds refuse ds L G H pc pl pa b pd depth P V m St Gb FP Ab Dp)
    | | intros t x X; exact X].
  intros t r [Later [Fm Val]]. split; [exact Later|]. split; [exact Fm|]. split; [|exact Val].
  exact (framed_frames E ds L G H pc pd pl pa F V m t cl ca St Fr Later Fm).
Qed.

(* Two validations in a row on the same buffers: an implication, a
   conjunction or a disjunction. The second is run from the state the first
   returned. *)
Theorem validate_then_frames : forall E refuse ds L G H pc pd pl pa b c depth P Q F V m,
  proof_frames E ds L G H pc pd pl pa F (State V m) ->
  gives V b (enc_prop P) -> fits_prop P -> away b pl pa ->
  gives V c (enc_prop Q) -> fits_prop Q -> away c pl pa ->
  (Z.of_nat depth < 4294967296)%Z ->
  wp (validation refuse pc pl b pd depth)
    (fun t r => m <= next t /\ proof_frames E ds L G H pc pd pl pa F t /\ validated ds G P r /\
       wp (validation refuse pc pl c pd depth)
         (fun u r' => next t <= next u /\ proof_frames E ds L G H pc pd pl pa F u /\ validated ds G Q r')
         (fun u x => next t <= next u /\ disturbed (memory t) pl pa u /\ only_allocation x) t)
    (fun t x => m <= next t /\ disturbed V pl pa t /\ only_allocation x)
    (State V m).
Proof.
  intros E refuse ds L G H pc pd pl pa b c depth P Q F V m St Gb FP Ab Gc FQ Ac Dp.
  eapply wp_mono;
    [exact (validate_frames E refuse ds L G H pc pd pl pa b depth P F V m St Gb FP Ab Dp)
    | | intros t x X; exact X].
  intros [W l] r [Later [Fm [St' Val]]].
  split; [exact Later|]. split; [exact St'|]. split; [exact Val|].
  eapply wp_mono;
    [exact (validate_frames E refuse ds L G H pc pd pl pa c depth Q F W l St'
              (gives_framed V pl pa (locals_value G) (premises_value H) (State W l) c (enc_prop Q) Fm Ac Gc)
              FQ Ac Dp)
    | | intros u x X; exact X].
  intros u r' [Later' [_ [St'' Val']]]. split; [exact Later'|]. split; [exact St'' | exact Val'].
Qed.

(* check_under, on any goal and any evidence. *)
Theorem check_under_frames : forall E refuse ds L G H pc pd pl pa b c depth P e F V m,
  proof_frames E ds L G H pc pd pl pa F (State V m) ->
  gives V b (enc_of_prop P) -> prop_fits P -> away b pl pa ->
  gives V c (enc_evid e) -> fits_evid e -> away c pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  wp (kernel refuse (check_function "check_under" 0)
        [pc; RLoc (at_cell pl); RLoc (at_cell pa); b; c; pd; RVal (VInt (KU 32) (Z.of_nat depth))])
    (fun t r => m <= next t /\ framed V pl pa (locals_value G) (premises_value H) t /\
       proof_frames E ds L G H pc pd pl pa F t /\ checked_under ds L G H P e r)
    (fun t x => m <= next t /\ disturbed V pl pa t /\ substitution_fails x)
    (State V m).
Proof.
  intros E refuse ds L G H pc pd pl pa b c depth P e F V m [St [cl [ca Fr]]] Gb FP Ab Gc Fe Ac Dp.
  cbn [memory next] in St.
  eapply wp_mono;
    [exact (check_under_holds refuse ds L G H pc pl pa b c pd depth P e V m St Gb FP Ab Gc Fe Ac Dp)
    | | intros t x X; exact X].
  intros t r [Later [Fm Res]]. split; [exact Later|]. split; [exact Fm|]. split; [|exact Res].
  exact (framed_frames E ds L G H pc pd pl pa F V m t cl ca St Fr Later Fm).
Qed.
