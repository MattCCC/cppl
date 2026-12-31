(* Compose the existing represented-value evaluators at explicit limits.
   The same inclusive term depth drives typing, normalization, Reader and
   Builder, with an independent structural translation fuel. This does not
   establish actual C++ execution correspondence or absence of C++ UB. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Semantics Checker Certificate Normalize Linear
  KernelFuel NativeBudget NativeNormalizerExecution NativePrimitiveExecution
  NativePolynomialBuilder NativeBooleanBuilder NativeSystemTransport NativeCertificateExecution
  NativeCertificateRunner NativeExecution NativeControlExecution NativeCheckerFrames NativeAcceptance
  NativeRecursiveValue NativeRecursiveLifetime NativeLayoutInjectivity NativeBoxSource NativeBuilderAdmission.
Import ListNotations.
Local Open Scope nat_scope.

Record configured_limits := {
  configured_depth : nat;
  configured_degree : nat;
  configured_terms : nat;
  configured_steps : Z;
  configured_linear_fuel : nat;
  configured_index : nat;
  configured_facts : nat;
  configured_certificates : certificate_limits;
  configured_certificate_fuel : nat;
  configured_proof_fuel : nat
}.

Definition configured_normal (C : context) (L : configured_limits) :=
  builder_normal_configured C (configured_depth L) (configured_degree L)
    (configured_steps L) (configured_terms L).

Theorem configured_normal_exact : forall C L t r,
  (0 <= configured_steps L <= uint64_max)%Z ->
  configured_normal C L t = Some r ->
  r = norm (c_sig C) (c_body C) (S (configured_depth L)) t.
Proof.
  intros C L t r B E.
  exact (@builder_normal_configured_exact C (configured_depth L) (configured_degree L)
    (configured_steps L) (configured_terms L) t r B E).
Qed.

Definition configured_build (C : context) (L : configured_limits) G Fs P :=
  admitted_builder C (configured_depth L) (configured_facts L)
    (boolean_builder_with_terms C (configured_depth L) (configured_degree L) (configured_steps L)
      (configured_terms L) (configured_linear_fuel L)) G Fs P.

Theorem configured_build_valid : forall C L G Fs P s,
  configured_build C L G Fs P = Some s ->
  Forall (fun F => Typing.valid (c_sig C) G F = true) Fs /\ Typing.valid (c_sig C) G P = true.
Proof. intros C L G Fs P s E. unfold configured_build in E.
  eapply admitted_builder_valid_result; exact E. Qed.

Theorem configured_build_refines : forall C L,
  (0 <= configured_steps L <= uint64_max)%Z ->
  builder_correspondence_at C (S (configured_depth L)) (configured_linear_fuel L) (configured_build C L).
Proof.
  intros C L B. unfold configured_build. apply admitted_builder_refines.
  now apply boolean_builder_with_terms_correspondence.
Qed.
Definition configured_certificate (L : configured_limits) (system_allowed : system -> bool) s k :=
  system_allowed s && certificate_runner_accept s (configured_certificates L)
    (configured_certificate_fuel L) k.
Definition configured_arithmetic C L system_allowed G Fs P k :=
  match configured_build C L G Fs P with
  | Some s => configured_certificate L system_allowed s k | None => false end.

(* A producer checkpoint is taken between facts, before the goal. The same
   context, limits and binders govern both halves. The state includes all
   four tables as well as the ordered rows and variable numbers. *)
Section Prefix.
Variables (C : context) (L : configured_limits) (G : list ty).
Let run := NativeRecursiveBuilder.recursive_value_run_with_terms C (configured_depth L)
  (configured_degree L) (configured_steps L) (configured_terms L) G.
Let translate := extended_facts_run_with_terms C (configured_depth L) (configured_degree L)
  (configured_steps L) (configured_terms L) run (configured_linear_fuel L).

Lemma translate_append : forall before after st,
  translate st (before ++ after) =
  match translate st before with Some saved => translate saved after | None => None end.
Proof.
  intros before after. induction before as [|F rest IH]; intros st; [reflexivity|].
  unfold translate in *. cbn [app extended_facts_run_with_terms].
  destruct (extended_eq_run_with_terms C (configured_depth L) (configured_degree L)
    (configured_steps L) (configured_terms L) run false (configured_linear_fuel L) st F);
    [apply IH|reflexivity].
Qed.

Definition save_prefix before :=
  if forallb (native_arithmetic_eq (c_sig C) G (configured_depth L)) before
  then translate Linear.empty before else None.

Definition resume_build count saved after P :=
  if (count + List.length after <=? configured_facts L) &&
     builder_inputs_admitted (c_sig C) G (configured_depth L) after P then
    match saved with
    | Some st =>
      match translate st after with
      | Some last => option_map NativeBuilderRows.builder_system
          (extended_eq_run_with_terms C (configured_depth L) (configured_degree L)
             (configured_steps L) (configured_terms L) run true (configured_linear_fuel L) last P)
      | None => None
      end
    | None => None
    end
  else None.

Theorem resume_build_exact : forall before after P,
  resume_build (List.length before) (save_prefix before) after P =
  configured_build C L G (before ++ after) P.
Proof.
  intros before after P.
  unfold resume_build, save_prefix, configured_build, admitted_builder, builder_inputs_admitted.
  rewrite length_app, forallb_app.
  destruct (List.length before + List.length after <=? configured_facts L); [|reflexivity].
  destruct (Z.of_nat (configured_depth L) <? uint32_max)%Z; [|reflexivity].
  destruct (forallb (native_arithmetic_eq (c_sig C) G (configured_depth L)) before);
    cbn [andb]; destruct (forallb (native_arithmetic_eq (c_sig C) G (configured_depth L)) after &&
              native_arithmetic_goal (c_sig C) G (configured_depth L) P); [|reflexivity..].
  unfold boolean_builder_with_terms. cbv beta zeta. fold run translate.
  rewrite translate_append. destruct (translate Linear.empty before); reflexivity.
Qed.
End Prefix.

Theorem configured_arithmetic_exact : forall C L system_allowed G Fs P k,
  (0 <= configured_steps L <= uint64_max)%Z ->
  configured_arithmetic C L system_allowed G Fs P k = true ->
  lin_ok_at_normal (S (configured_depth L)) (configured_linear_fuel L) check_certificate (c_sig C) (c_body C) G Fs P k = true.
Proof.
  intros C L system_allowed G Fs P k B E. unfold configured_arithmetic in E.
  destruct (configured_build C L G Fs P) as [s|] eqn:R; [|discriminate].
  unfold configured_build in R. apply admitted_builder_success in R as [_ [_ R]].
  unfold configured_certificate in E. apply andb_true_iff in E as [_ K].
  pose proof (boolean_builder_with_terms_correspondence C (configured_depth L) (configured_degree L)
    (configured_steps L) (configured_terms L) (configured_linear_fuel L) B) as H.
  unfold builder_correspondence_at in H. destruct (H G Fs P s R) as [t [T Q]].
  unfold lin_ok_at_normal. rewrite T. eapply certificate_transport; [exact Q|].
  eapply certificate_runner_accept_exact; exact K.
Qed.

Definition configured_depth_admitted (L : configured_limits) : bool :=
  (Z.of_nat (configured_depth L) <? uint32_max)%Z.
Definition configured_frame_fuel (L : configured_limits) : nat :=
  Nat.min (S (configured_depth L)) (configured_proof_fuel L).
Lemma configured_frame_fuel_depth : forall L, configured_frame_fuel L <= S (configured_depth L).
Proof. intros. apply Nat.le_min_l. Qed.
Lemma configured_frame_fuel_model : forall L, configured_frame_fuel L <= configured_proof_fuel L.
Proof. intros. apply Nat.le_min_r. Qed.
Definition configured_frame_check C L system_allowed pol P e : option (outcome checker_stacks bool) :=
  if configured_depth_admitted L then
    frame_public (c_sig C) (configured_depth L) (configured_normal C L)
      (configured_arithmetic C L system_allowed) (configured_index L) (configured_facts L)
      pol (configured_frame_fuel L) P e
  else Some (Returned empty_frames false).

Theorem configured_frame_refines : forall C L system_allowed pol P e after,
  (0 <= configured_steps L <= uint64_max)%Z ->
  configured_frame_check C L system_allowed pol P e = Some (Returned after true) ->
  kernel_check_at_normal C (S (configured_depth L)) (configured_linear_fuel L) check_certificate P e = true /\
  frames_wf after /\ local_values after = [] /\ assumption_values after = [].
Proof.
  intros C L system_allowed pol P e after B E. unfold configured_frame_check in E.
  destruct (configured_depth_admitted L); [|discriminate].
  apply frame_public_refines in E as [R Rest]. split; [|exact Rest].
  unfold kernel_check_at_normal, kernel_check_with_fuels. eapply execute_public_refines_with_normal; [| |exact R].
  - intros t r H. symmetry. eapply configured_normal_exact; [exact B|exact H].
  - intros G Fs Q k H. eapply configured_arithmetic_exact; [exact B|exact H].
Qed.
Theorem configured_frame_sound : forall (C : context) (M : model C) L system_allowed pol P e after,
  (0 <= configured_steps L <= uint64_max)%Z ->
  configured_frame_check C L system_allowed pol P e = Some (Returned after true) ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M L system_allowed pol P e after B E.
  pose proof (configured_frame_refines C L system_allowed pol P e after B E) as [K _].
  eapply kernel_check_at_normal_sound; [exact check_certificate_sound|exact K].
Qed.
Theorem configured_frame_invalid_depth_refused : forall C L system_allowed pol P e,
  (uint32_max <= Z.of_nat (configured_depth L))%Z ->
  configured_frame_check C L system_allowed pol P e = Some (Returned empty_frames false).
Proof.
  intros C L system_allowed pol P e B. unfold configured_frame_check, configured_depth_admitted.
  apply Z.ltb_ge in B. now rewrite B.
Qed.

(* Preserve the distinction between refusal, exhaustion and exceptional copy.
   Use the existing live-tree witness and publication operation. *)
Definition configured_owned_check C L system_allowed pol budget
  (h : recursive_heap) (goal evidence : owned_tree) (P : prop) (e : evid certificate)
  : acceptance_result :=
  if configured_depth_admitted L then
    if live_matches h goal (prop_layout P) && live_matches h evidence (evid_layout e) then
      publish_acceptance budget goal h (configured_frame_check C L system_allowed pol P e)
    else Some Undefined
  else Some (Returned h None).

Theorem configured_owned_acceptance_inv : forall C L system_allowed pol budget h goal evidence P e after copy,
  configured_owned_check C L system_allowed pol budget h goal evidence P e = Some (Returned after (Some copy)) ->
  configured_depth_admitted L = true /\
  read_live_tree h goal = Some (prop_layout P) /\
  read_live_tree h evidence = Some (evid_layout e) /\
  (exists frames, configured_frame_check C L system_allowed pol P e = Some (Returned frames true)) /\
  checked_recursive_copy budget goal h = Returned after copy.
Proof.
  intros C L system_allowed pol budget h goal evidence P e after copy E.
  unfold configured_owned_check in E.
  destruct (configured_depth_admitted L) eqn:D; [|discriminate].
  destruct (live_matches h goal (prop_layout P) && live_matches h evidence (evid_layout e)) eqn:B;
    [|discriminate]. apply andb_true_iff in B as [P0 E0].
  apply live_matches_exact in P0, E0.
  apply publication_requires_success in E as [frames [F R]].
  split; [reflexivity|]. split; [exact P0|]. split; [exact E0|].
  split; [exists frames; exact F|exact R].
Qed.

Theorem configured_owned_refines : forall C L system_allowed pol budget h goal evidence P e after copy,
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf h ->
  configured_owned_check C L system_allowed pol budget h goal evidence P e = Some (Returned after (Some copy)) ->
  kernel_check_at_normal C (S (configured_depth L)) (configured_linear_fuel L) check_certificate P e = true /\
  recursive_heap_wf after /\ read_live_tree after copy = Some (prop_layout P) /\
  read_live_tree after goal = Some (prop_layout P) /\
  read_live_tree after evidence = Some (evid_layout e) /\
  trees_disjoint goal copy /\ trees_disjoint evidence copy.
Proof.
  intros C L system_allowed pol budget h goal evidence P e after copy B W E.
  apply configured_owned_acceptance_inv in E as [_ [G [V [[frames F] R]]]].
  apply live_read_exact in G as [GR GS]. apply live_read_exact in V as [VR VS].
  pose proof (configured_frame_refines C L system_allowed pol P e frames B F) as [K _].
  pose proof (published_copy_preserves_root h goal budget after copy evidence W VR R) as [VR' DV].
  rewrite checked_copy_live_equivalence in R by exact GR.
  destruct (recursive_copy_success h goal budget after copy W GR R) as [W' [GR' [CR [DG CS]]]].
  split; [exact K|]. split; [exact W'|].
  split; [apply live_read_exact; split; [exact CR|now rewrite CS, GS]|].
  split; [apply live_read_exact; auto|].
  split; [apply live_read_exact; auto|auto].
Qed.

Theorem configured_owned_sound : forall (C : context) (M : model C) L system_allowed pol budget h goal evidence P e after copy,
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf h ->
  configured_owned_check C L system_allowed pol budget h goal evidence P e = Some (Returned after (Some copy)) ->
  forall accepted, read_live_tree after copy = Some (prop_layout accepted) ->
  accepted = P /\ holds (m_carrier C M) (m_interp C M) [] accepted.
Proof.
  intros C M L system_allowed pol budget h goal evidence P e after copy B W E accepted A.
  pose proof (configured_owned_refines C L system_allowed pol budget h goal evidence P e after copy B W E)
    as [K [_ [R _]]].
  assert (EqP : accepted = P) by (eapply live_read_payload_unique; [apply prop_layout_injective|exact A|exact R]).
  split; [exact EqP|]. subst accepted.
  eapply kernel_check_at_normal_sound; [exact check_certificate_sound|exact K].
Qed.

(* Test the same leaf at an independently configured depth and at the exact
   boundary. Use a short chain so the regression does not duplicate the
   large default-depth reduction already exercised in KernelFuel. *)
Definition configured_chain_limits depth : configured_limits :=
  {| configured_depth := depth;
     configured_degree := 8;
     configured_terms := 16;
     configured_steps := 100%Z;
     configured_linear_fuel := 16;
     configured_index := 64;
     configured_facts := 8;
     configured_certificates := {| certificate_max_nodes := 8;
       certificate_max_depth := depth; certificate_size_max := 16 |};
     configured_certificate_fuel := 16;
     configured_proof_fuel := 16 |}.

(* Call 2 unfolds through Call 1 and Call 0 to a literal at depth 3.
   Native normalization refuses entry beyond the limit, even for a literal. *)
Example configured_arithmetic_exact_depth :
  configured_arithmetic chain_context (configured_chain_limits 3) (fun _ => true)
    [] [chain_arithmetic_fact] PFalse chain_arithmetic_certificate = true.
Proof. vm_compute. reflexivity. Qed.
Example configured_arithmetic_refuses_short_depth :
  configured_arithmetic chain_context (configured_chain_limits 2) (fun _ => true)
    [] [chain_arithmetic_fact] PFalse chain_arithmetic_certificate = false.
Proof. vm_compute. reflexivity. Qed.
Example configured_public_exact_depth :
  match configured_frame_check chain_context (configured_chain_limits 3)
    (fun _ => true) exact_growth chain_arithmetic_goal chain_arithmetic_proof with
  | Some (Returned _ true) => true | _ => false end = true.
Proof. vm_compute. reflexivity. Qed.
Example configured_public_short_depth :
  match configured_frame_check chain_context (configured_chain_limits 2)
    (fun _ => true) exact_growth chain_arithmetic_goal chain_arithmetic_proof with
  | Some (Returned _ true) => true | _ => false end = false.
Proof. vm_compute. reflexivity. Qed.
