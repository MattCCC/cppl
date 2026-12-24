(* Soundness of `check` for every caller: no premise says that the objects
   handed over are complete.

   `open_define_builds` are the definitions of the Contexts that runs of
   `Context::define` build from the default one, given any Definition objects,
   as NativeObligations.define_builds are those of runs that were given whole
   ones; they are admitted (`open_builds_admitted`).

   `kernel_sound_on_any_objects`: a call under such a Context that publishes was
   given no gap, and it publishes the proposition it was given. That holds in
   every model of the definitions, there is a model, and it is never falsity. A
   run that defines `five` and one that then proves five() = 5 show that such
   calls are published (`kernel_publishes_somewhere`). *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear KernelFuel EvidenceReplay ContextAdmission NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxRepresentation NativeKernelProgram NativeKernelEncoding NativeKernelRepresentation NativeKernelInterface KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelAdmittedContexts NativeKernelDefinitionWitnesses NativeKernelOpenObjects NativeKernelOpenCoverage NativeKernelOpenRefusal NativeKernelOpenWhole
  NativeKernelOpenDefinition NativeKernelOpenDefinitionRefusal NativeKernelOpenDefinitionWhole.
Import ListNotations.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* Contexts.                                                                *)

Inductive open_define_builds : list definition -> Prop :=
| open_builds_nothing : open_define_builds []
| open_builds_more : forall x after r ds revision,
    open_define_builds (open_held x) ->
    (admitted (rows_of (open_held x)) -> open_extendable x) ->
    open_run_define x = Some (Returned after r) ->
    fetch (memory after) (open_context_place x) = Some (enc_context ds revision) ->
    open_define_builds ds.
Theorem open_builds_admitted : forall ds, open_define_builds ds -> admitted (rows_of ds).
Proof.
  intros ds B. induction B as [|x after r ds1 revision Bx IH Hx Run F]; [exact nothing_admitted|].
  destruct (every_definition_keeps_admitted x after r (Hx IH) Run) as (ds2 & revision' & F' & A). rewrite F in F'.
  assert (E : ds1 = ds2) by (apply (context_definitions_unique ds1 ds2 revision revision'); congruence). rewrite E. exact A.
Qed.

(* ------------------------------------------------------------------------ *)
(* Publications.                                                            *)

Lemma kernel_publishes_whole : forall c after r published, open_callable c -> open_run c = Some (Returned after r) -> verdict_of r = Publishes published ->
  ~ has_gap c /\ published = enc_any_prop (open_goal c) /\ exists P, published = enc_of_prop P /\ model_accepts (whole_call c) P.
Proof.
  intros c after r published Hc Run V.
  assert (Whole : ~ has_gap c).
  { intros Gap. pose proof (kernel_refuses_gaps c Hc Gap) as H. rewrite Run in H. destruct H as [[v ->] _]. discriminate V. }
  split; [exact Whole|]. unfold has_gap in Whole.
  assert (WP : walk_prop (open_goal c) = true) by (destruct (walk_prop (open_goal c)); [reflexivity | exfalso; auto]).
  assert (We : walk_evid (open_evidence c) = true) by (destruct (walk_evid (open_evidence c)); [reflexivity | exfalso; auto]).
  pose proof (kernel_keeps_whole c Hc WP We) as H. rewrite Run in H. destruct H as [[(P & -> & A) | (v & ->)] _]; [|discriminate V].
  injection V as <-. split; [|exists P; exact (conj eq_refl A)].
  rewrite <- (walked_prop_object _ WP). unfold enc_of_prop. rewrite <- (proj1 A). reflexivity.
Qed.

Theorem kernel_sound_on_any_objects : forall c after r published, open_callable c -> open_define_builds (open_definitions c) ->
  open_run c = Some (Returned after r) -> verdict_of r = Publishes published ->
  ~ has_gap c /\ published = enc_any_prop (open_goal c) /\
  inhabited (model (open_model c)) /\ published <> enc_of_prop PFalse /\
  exists P, published = enc_of_prop P /\ forall M : model (open_model c), Semantics.holds (m_carrier _ M) (m_interp _ M) [] P.
Proof.
  intros c after r published Hc B Run V.
  destruct (kernel_publishes_whole c after r published Hc Run V) as (Whole & Given & P & Is & _ & e & n & l & _ & Accept).
  assert (Holds : forall M : model (open_model c), Semantics.holds (m_carrier _ M) (m_interp _ M) [] P).
  { intros M. exact (kernel_check_at_normal_sound (open_model c) M n l check_certificate (fun s k K sg => check_certificate_sound s k K sg) P e Accept). }
  assert (I : inhabited (model (open_model c))) by exact (admitted_context_has_model _ _ (open_builds_admitted _ B) (proj1 (proj2 Hc))).
  split; [exact Whole|]. split; [exact Given|]. split; [exact I|]. split; [|exists P; exact (conj Is Holds)].
  destruct I as [M]. rewrite Is. intros E. unfold enc_of_prop in E. pose proof (native_false P (enc_prop_false _ E)) as ->. exact (Holds M).
Qed.

(* ------------------------------------------------------------------------ *)
(* A call that is published.                                                *)

(* `define` appends `five`, and `check` then proves five() = 5 by reflexivity
   under a Context that holds it. *)
Definition five_given : open_extension := open_of_extension (offer_five plain_platform).
Definition five_after : state := match open_run_define five_given with Some (Returned s _) => s | _ => start end.
Definition five_revision : option nat :=
  match fetch (memory five_after) (open_context_place five_given) with Some (VObj _ [_; (_, VShared k)]) => k | _ => None end.
Local Ltac small := cbn; unfold fits_width, fits_byte, fits_index, fits_size, fits_wide; repeat split; first [exact I | lia].
Lemma five_built : open_define_builds [five].
Proof.
  apply (open_builds_more five_given five_after (RVal (VExp RUnit (RClass C_CoreError) true VUnit)) [five] five_revision); [exact open_builds_nothing | | |].
  - intros _. apply registered_extension_is_open; [exact (five_offered false) | exact I | |]; small.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
Theorem kernel_publishes_somewhere : exists c after r, open_callable c /\ open_define_builds (open_definitions c) /\ open_definitions c = [five] /\
  open_run c = Some (Returned after r) /\ verdict_of r = Publishes (enc_of_prop uses_five).
Proof.
  exists (open_of (defined_call five_context uses_five ERefl)). do 2 eexists.
  split; [apply registered_call_is_open; [exact defined_callable | |]; small|].
  split; [exact five_built|]. split; [reflexivity|]. split; vm_compute; reflexivity.
Qed.
