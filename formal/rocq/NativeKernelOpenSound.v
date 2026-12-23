(* Soundness of the candidate of RFC 0069 for every caller: no premise says that
   the objects handed over are complete.

   `candidate_run` is a call of `check` in the program with both files of the
   candidate changed. It runs as in the program of NativeKernelGuardText at
   every depth (`candidate_run_is`), so NativeKernelOpenRefusal and
   NativeKernelOpenWhole speak of it, and the statements registered for the
   pinned `check` hold of it as well (`candidate_keeps_registered`).

   `guarded_define_builds` are the definitions of the Contexts that runs of the
   guarded `define` build from the default one, given any Definition objects, as
   NativeObligations.define_builds are those of the pinned text; they are
   admitted (`guarded_builds_admitted`).

   `candidate_sound`: a call under such a Context that publishes was given no
   gap, and it publishes the proposition it was given. That holds in every model
   of the definitions, there is a model, and it is never falsity. A run that
   defines `five` and one that then proves five() = 5 show that such calls are
   published (`candidate_publishes_somewhere`). *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay ContextAdmission NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxRepresentation NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation NativeKernelInterface KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelAdmittedContexts NativeKernelDefinitionWitnesses NativeKernelOpenObjects NativeKernelGuardText NativeKernelOpenCoverage NativeKernelOpenRefusal NativeKernelOpenWhole
  NativeKernelGuardDefineText NativeKernelGuardDefineRun NativeKernelOpenDefinition NativeKernelOpenDefinitionRefusal NativeKernelOpenDefinitionWhole.
Import ListNotations.
Local Open Scope nat_scope.

Definition candidate_run (c : open_call) : option (outcome state rv) :=
  candidate (open_machine c) guarded_check_point (open_arguments c) (open_depth c) (open_before c).
Theorem candidate_run_is : forall c, candidate_run c = open_run c.
Proof. intros c. exact (candidate_check_runs _ _ _ _). Qed.

(* The registered statements about `check`, native_kernel_exact and
   native_kernel_terminates, of the candidate. Those about `define` are
   NativeKernelOpenDefinitionWhole.candidate_definition_refinement and
   every_definition_terminates. *)
Theorem candidate_keeps_registered : forall c, callable c ->
  ends_exactly c (candidate_run (open_of c)) /\
  exists d, forall more, candidate (machine c) guarded_check_point [context_argument c; goal_argument c; evidence_argument c; limits_argument c] (d + more) (before c) <> None.
Proof.
  intros c Hc. pose proof Hc as (_ & _ & _ & _ & _ & _ & _ & R2 & R3 & _). apply lies_representable, prop_fits' in R2. apply lies_representable, evidence_fits in R3. split.
  - rewrite candidate_run_is. exact (guarded_ends_exactly kernel_keeps_whole c Hc R2 R3).
  - destruct (guarded_check_terminates (open_of c) (proj1 (registered_call_is_open c Hc R2 R3))) as [d H]. exists d. intros more. rewrite candidate_check_runs. exact (H more).
Qed.

(* ------------------------------------------------------------------------ *)
(* Contexts.                                                                *)

Inductive guarded_define_builds : list definition -> Prop :=
| guarded_builds_nothing : guarded_define_builds []
| guarded_builds_more : forall x after r ds revision,
    guarded_define_builds (open_held x) ->
    (admitted (rows_of (open_held x)) -> open_extendable x) ->
    open_run_define x = Some (Returned after r) ->
    fetch (memory after) (open_context_place x) = Some (enc_context ds revision) ->
    guarded_define_builds ds.
Theorem guarded_builds_admitted : forall ds, guarded_define_builds ds -> admitted (rows_of ds).
Proof.
  intros ds B. induction B as [|x after r ds1 revision Bx IH Hx Run F]; [exact nothing_admitted|].
  destruct (every_definition_keeps_admitted x after r (Hx IH) Run) as (ds2 & revision' & F' & A). rewrite F in F'.
  assert (E : ds1 = ds2) by (apply (context_definitions_unique ds1 ds2 revision revision'); congruence). rewrite E. exact A.
Qed.

(* ------------------------------------------------------------------------ *)
(* Publications.                                                            *)

Lemma candidate_publishes_whole : forall c after r published, open_callable c -> candidate_run c = Some (Returned after r) -> verdict_of r = Publishes published ->
  ~ has_gap c /\ published = enc_any_prop (open_goal c) /\ exists P, published = enc_of_prop P /\ model_accepts (whole_call c) P.
Proof.
  intros c after r published Hc Run V. rewrite candidate_run_is in Run.
  assert (Whole : ~ has_gap c).
  { intros Gap. pose proof (kernel_refuses_gaps c Hc Gap) as H. rewrite Run in H. destruct H as [[v ->] _]. discriminate V. }
  split; [exact Whole|]. unfold has_gap in Whole.
  assert (WP : walk_prop (open_goal c) = true) by (destruct (walk_prop (open_goal c)); [reflexivity | exfalso; auto]).
  assert (We : walk_evid (open_evidence c) = true) by (destruct (walk_evid (open_evidence c)); [reflexivity | exfalso; auto]).
  pose proof (kernel_keeps_whole c Hc WP We) as H. rewrite Run in H. destruct H as [[(P & -> & A) | (v & ->)] _]; [|discriminate V].
  injection V as <-. split; [|exists P; exact (conj eq_refl A)].
  rewrite <- (walked_prop_object _ WP). unfold enc_of_prop. rewrite <- (proj1 A). reflexivity.
Qed.

Theorem candidate_sound : forall c after r published, open_callable c -> guarded_define_builds (open_definitions c) ->
  candidate_run c = Some (Returned after r) -> verdict_of r = Publishes published ->
  ~ has_gap c /\ published = enc_any_prop (open_goal c) /\
  inhabited (model (open_model c)) /\ published <> enc_of_prop PFalse /\
  exists P, published = enc_of_prop P /\ forall M : model (open_model c), Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros c after r published Hc B Run V.
  destruct (candidate_publishes_whole c after r published Hc Run V) as (Whole & Given & P & Is & _ & e & n & l & _ & Accept).
  assert (Holds : forall M : model (open_model c), Semantics.holds (m_carrier _ M) (m_interp _ M) [] P).
  { intros M. exact (kernel_check_at_normal_sound (open_model c) M n l check_certificate (fun s k K sg => check_certificate_sound s k K sg) P e Accept). }
  assert (I : inhabited (model (open_model c))) by exact (admitted_context_has_model _ _ (guarded_builds_admitted _ B) (proj1 (proj2 Hc))).
  split; [exact Whole|]. split; [exact Given|]. split; [exact I|]. split; [|exists P; exact (conj Is Holds)].
  destruct I as [M]. rewrite Is. intros E. unfold enc_of_prop in E. pose proof (native_false P (enc_prop_false _ E)) as ->. exact (Holds M).
Qed.

(* ------------------------------------------------------------------------ *)
(* A call that is published.                                                *)

(* The guarded define appends `five`, and the guarded check then proves
   five() = 5 by reflexivity under a Context that holds it. *)
Definition five_given : open_extension := open_of_extension (offer_five plain_platform).
Definition five_after : state := match open_run_define five_given with Some (Returned s _) => s | _ => start end.
Definition five_revision : option nat :=
  match fetch (memory five_after) (open_context_place five_given) with Some (VObj _ [_; (_, VShared k)]) => k | _ => None end.
Local Ltac small := cbn; unfold fits_width, fits_byte, fits_index, fits_size, fits_wide; repeat split; first [exact I | lia].
Lemma five_guarded : guarded_define_builds [five].
Proof.
  apply (guarded_builds_more five_given five_after (RVal (VExp RUnit (RClass C_CoreError) true VUnit)) [five] five_revision); [exact guarded_builds_nothing | | |].
  - intros _. apply registered_extension_is_open; [exact (five_offered false) | exact I | |]; small.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
Theorem candidate_publishes_somewhere : exists c after r, open_callable c /\ guarded_define_builds (open_definitions c) /\ open_definitions c = [five] /\
  candidate_run c = Some (Returned after r) /\ verdict_of r = Publishes (enc_of_prop uses_five).
Proof.
  exists (open_of (defined_call five_context uses_five ERefl)). do 2 eexists.
  split; [apply registered_call_is_open; [exact defined_callable | |]; small|].
  split; [exact five_guarded|]. split; [reflexivity|]. split; vm_compute; reflexivity.
Qed.
