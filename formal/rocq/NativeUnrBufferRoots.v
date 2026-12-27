(* The caller can keep unrelated storage with arbitrary pointers. Only
   values passed to check are roots here. Establish both the absence
   of machine places in those trees and the type of every facts field,
   including the pieces of a proof with a gap. *)
From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import Syntax NativeTypeAdmission NativeExecution NativeCxxValue NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeKernelObjects NativeKernelBoxes NativeKernelEncoding NativeKernelRepresentation
  NativeKernelOpenObjects NativeKernelOpenCoverage NativeKernelArgumentOwners NativeKernelPublicStack
  NativeKernelOpenCaller NativeKernelOpenRefusal NativeKernelSoundness NativeKernelAcceptance NativeKernelProgram
  NativeKernelSourceDispatch KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine
  NativeUnrEntry NativeUnrBufferAgreement NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin NativeUnrBufferCalls
  NativeUnrBufferContracts NativeUnrBufferLogic NativeUnrBufferInput NativeUnrBufferStack NativeUnrBufferEndpoint NativeUnrBufferDefinitions
  NativeUnrBufferActive NativeUnrBufferGuarded NativeUnrBufferElement NativeUnrBufferEvidence.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition input_node v :=
  match v with
  | VPtr (Some _) | VRef _ | VSpan _ _ _ | VIter _ _ => False
  | VObj _ fs =>
      match field_get F_facts fs with
      | None => True
      | Some (VVec (RClass cl) _) => cl = C_ArithmeticFact
      | _ => False
      end
  | _ => True
  end.
(* Keep the original input predicate available even for arbitrary
   heaps. Encoded inputs also contain no map or initializer-list nodes. *)
Definition valid_subject w :=
  plain_subject w ||
  match w with
  | VObj c [(f,VUniq _)] => Pos.eqb c C_Box && Pos.eqb f F_own
  | _ => false end.

Definition checked_node (detail : bool) :=
  if detail then fun v =>
    match v with
    | VObj _ _ => input_node v /\ valid_subject v = true
    | VPtr _ | VMap _ _ _ _ | VInit _ => False
    | _ => input_node v
    end
  else input_node.

Section Encoding.
Variable detail : bool.
Local Abbreviation tree := (O.every (checked_node detail)).

Lemma input_alt : forall i x, tree x -> tree (VAlt i x).
Proof. intros i x H y [<-|InX]; [destruct detail; exact I|exact (H _ InX)]. Qed.
Lemma input_box : forall v, tree v -> tree (box v).
Proof.
  intros v T. apply O.every_obj; [destruct detail; [exact (conj I eq_refl)|exact I]|]. constructor; [|constructor].
  intros y [<-|H]; [destruct detail; exact I|exact (T _ H)].
Qed.
Lemma input_vector : forall A (f : A -> value) t xs,
  Forall (fun x => tree (f x)) xs -> tree (VVec t (map f xs)).
Proof. intros. apply O.every_vec; [destruct detail; exact I|]. now apply Forall_map. Qed.

Local Ltac fields :=
  lazymatch goal with
  | |- tree (VObj _ _) =>
      apply O.every_obj; [destruct detail;
        [split; first [exact I|reflexivity]|first [exact I|reflexivity]]|];
      repeat (apply Forall_cons; [cbn [snd]|]); try apply Forall_nil
  | |- tree (VAlt _ _) => apply input_alt
  | |- tree (box _) => apply input_box
  | |- tree (VVec _ (map _ _)) => apply input_vector
  | |- tree (match ?o with Some _ => _ | None => _ end) =>
      destruct o; cbn [in_box] in *
  | |- tree (enc_int _ _) => unfold enc_int
  | |- tree (VPair _ _) => unfold VPair
  | |- tree empty_box => unfold empty_box
  | |- tree (VUniq None) => apply O.every_leaf; [reflexivity|destruct detail; exact I]
  | |- tree (VInt _ _) => apply O.every_leaf; [reflexivity|destruct detail; exact I]
  | |- tree (VEnum _ _) => apply O.every_leaf; [reflexivity|destruct detail; exact I]
  | |- tree (VStr _) => apply O.every_leaf; [reflexivity|destruct detail; exact I]
  | |- tree (VShared _) => apply O.every_leaf; [reflexivity|destruct detail; exact I]
  | |- tree VValueless => apply input_alt; apply O.every_leaf; [reflexivity|destruct detail; exact I]
  | |- tree VMoved => apply O.every_leaf; [reflexivity|destruct detail; exact I]
  end.

Local Ltac parts := repeat first [assumption | fields].

Lemma open_types : forall T, tree (enc_any_type_node T).
Proof.
  induction T using raw_type_ind'; cbn [enc_any_type_node]; parts.
  all: eapply Forall_impl; [|eassumption]; intros item Inner; parts.
Qed.

Lemma open_terms : forall t, tree (enc_any_term_node t).
Proof.
  induction t using any_term_ind'; cbn [enc_any_term_node]; parts.
  all: first [unfold enc_any_type; parts; apply open_types |
    eapply Forall_impl; [|eassumption]; intros item Inner; parts].
Qed.

Local Ltac objects :=
  repeat first [assumption | apply open_types | apply open_terms | fields |
    lazymatch goal with
    | |- tree (enc_any_type _) => unfold enc_any_type
    | |- tree (enc_any_term _) => unfold enc_any_term
    end].

Lemma open_propositions : forall p, tree (enc_any_prop_node p).
Proof. induction p using any_prop_ind'; cbn [enc_any_prop_node]; objects. Qed.

Lemma open_certificates : forall c, tree (enc_any_certificate_node c).
Proof.
  induction c using any_certificate_ind'; cbn [enc_any_certificate_node]; parts.
  all: apply Forall_forall; intros row _; unfold enc_row; parts.
Qed.

Lemma open_evidence_trees : forall e, tree (enc_any_evid_node e).
Proof.
  induction e using any_evid_ind'; cbn [enc_any_evid_node].
  all: unfold enc_any_prop, enc_any_certificate; repeat first [assumption |
    apply open_certificates | apply open_propositions | apply open_types | apply open_terms |
    fields | lazymatch goal with
    | |- tree (enc_any_type _) => unfold enc_any_type
    | |- tree (enc_any_term _) => unfold enc_any_term
    | |- tree (VBool _) => unfold VBool
    end].
  all: first [solve [apply Forall_forall; intros T _; unfold enc_any_type; objects] |
    eapply Forall_impl; [|eassumption]; intros [statement subproof] Inner; cbn [fst snd] in *;
      repeat first [assumption | apply open_propositions | fields]].
Qed.

Lemma context_types : forall T, tree (enc_type_node T).
Proof.
  induction T using raw_type_ind'; cbn [enc_type_node]; parts.
  all: eapply Forall_impl; [|eassumption]; intros item Inner; parts.
Qed.

Lemma context_terms : forall t, tree (enc_term_node t).
Proof.
  induction t using native_term_ind'; cbn [enc_term_node]; parts.
  all: first [unfold enc_type; parts; apply context_types |
    eapply Forall_impl; [|eassumption]; intros item Inner; parts].
Qed.

Lemma context_tree : forall ds rev, tree (enc_context ds rev).
Proof.
  intros. unfold enc_context. parts. apply Forall_forall. intros d _.
  unfold enc_definition, enc_ty, enc_of_term, enc_type, enc_term. parts.
  - apply Forall_forall. intros T _. parts. apply context_types.
  - apply context_types.
  - apply context_terms.
Qed.

Lemma limits_tree : forall l, tree (enc_limits l).
Proof. intro. unfold enc_limits. parts. Qed.

Definition checked_value i v := tree v /\ O.sized (fits_elements (environment i)) v.
Definition checked_argument i r :=
  exists v, argument_is (store_at i) v r /\ checked_value i v.

Theorem checking_shapes : forall i, checking i -> owed i -> Forall (checked_argument i) (arguments i).
Proof.
  intros [c im|x|c im|x] Check Ow; try contradiction.
  - destruct (caller_supplied c im (proj1 Ow)) as (_ & A & B & C & D & RA & RB & RC & RD).
    apply lies_representable in RA, RB, RC, RD.
    repeat (apply Forall_cons; [|]); [| | | |constructor].
    + exists (enc_context (definitions c) (revision c)). split; [exact A|].
      split; [apply context_tree|exact (represented_sizes _ _ _ RA)].
    + exists (enc_prop (goal c)). split; [exact B|].
      split; [|exact (represented_sizes _ _ _ RB)].
      rewrite <- (proj2 (prop_is_open _ (prop_fits' _ _ RB))).
      unfold enc_any_prop. parts. apply open_propositions.
    + exists (enc_evid (evidence c)). split; [exact C|].
      split; [|exact (represented_sizes _ _ _ RC)].
      rewrite <- (proj2 (evid_is_open _ (evidence_fits _ _ RC))).
      unfold enc_any_evid. parts. apply open_evidence_trees.
    + exists (enc_limits (limits c)). split; [exact D|].
      split; [apply limits_tree|exact (represented_sizes _ _ _ RD)].
  - destruct (open_caller_supplied c im (proj1 Ow)) as (_ & A & B & C & D & RA & RB & RC & RD).
    apply open_representable in RA, RB, RC, RD.
    repeat (apply Forall_cons; [|]); [| | | |constructor].
    + exists (enc_context (open_definitions c) (open_revision c)). split; [exact A|].
      split; [apply context_tree|exact (represented_sizes _ _ _ RA)].
    + exists (enc_any_prop (open_goal c)). split; [exact B|].
      split; [|exact (represented_sizes _ _ _ RB)]. unfold enc_any_prop. parts. apply open_propositions.
    + exists (enc_any_evid (open_evidence c)). split; [exact C|].
      split; [|exact (represented_sizes _ _ _ RC)]. unfold enc_any_evid. parts. apply open_evidence_trees.
    + exists (enc_limits (open_limits c)). split; [exact D|].
      split; [apply limits_tree|exact (represented_sizes _ _ _ RD)].
Qed.

End Encoding.

Local Abbreviation tree := (O.every input_node).

Definition incoming i v := tree v /\ O.sized (fits_elements (environment i)) v.
Definition supplied_tree i r :=
  exists v, argument_is (store_at i) v r /\ incoming i v.

Theorem checking_trees : forall i, checking i -> owed i -> Forall (supplied_tree i) (arguments i).
Proof. exact (checking_shapes false). Qed.

Lemma checked_subject : forall w, checked_node true w -> valid_subject w = true.
Proof.
  intros w Valid. destruct w; try reflexivity; try contradiction.
  exact (proj2 Valid).
Qed.

Definition subtree i w :=
  exists r v path, In r (arguments i) /\ argument_is (store_at i) v r /\ path_get path v = Some w.

Lemma checked_part : forall detail i v path w, checked_value detail i v -> path_get path v = Some w -> checked_value detail i w.
Proof.
  intros detail i v path w [T S] Get. split.
  - exact (O.every_path_get (checked_node detail)
      ltac:(destruct detail; [exact (fun _ _ => conj I eq_refl)|exact (fun _ _ => I)]) _ _ _ Get T).
  - exact (O.every_path_get (O.fitting _) (fun _ _ => I) _ _ _ Get S).
Qed.

Lemma incoming_part : forall i v path w, incoming i v -> path_get path v = Some w -> incoming i w.
Proof. exact (checked_part false). Qed.

Theorem checking_subtree : forall i v, checking i -> owed i -> subtree i v -> incoming i v.
Proof.
  intros i w Check Ow (r & v & path & Here & A & Get).
  destruct (proj1 (Forall_forall _ _) (checking_trees _ Check Ow) r Here) as (u & B & Tree).
  specialize (B 0). rewrite (A 0) in B. injection B as <-. exact (incoming_part _ _ _ _ Tree Get).
Qed.

Lemma incoming_strict : forall i v W, incoming i v ->
  O.strict_val (O.sized (fits_elements (environment i))) W v.
Proof.
  intros i v W [T S]. split; [split; [|exact S]|].
  all: eapply O.every_impl; [|exact T]; intros x H; destruct x; try exact I;
    try contradiction; match goal with o : option place |- _ => destruct o; [contradiction|exact I] end.
Qed.

Definition initial_world i := O.World (next (store_at i)) [] [].

Lemma supplied_owned : forall i r, checking i -> owed i -> supplied_tree i r ->
  O.ok_at (O.sized (fits_elements (environment i))) (initial_world i) O.Owned r.
Proof.
  intros i [v|p|p] Check Ow (w & Read & Tree).
  { specialize (Read 0). injection Read as ->. exact (incoming_strict _ _ _ Tree). }
  all: assert (B : below (next (store_at i)) (memory (store_at i))).
  all: try solve [intros a cl L; exact (checking_below _ Check Ow a
    (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ L)))].
  all: split; [split; [|intros []]|intros []].
  all: eapply fetch_root; [|exact B];
    exact (proj2 (proj2 (proj2 (NativeUnrEntry.installed _ _ _ B Read)))).
Qed.

Theorem checking_operands : forall i, checking i -> owed i ->
  O.ok_args (O.sized (fits_elements (environment i))) (initial_world i)
    (fun _ => O.Owned) 0 (arguments i).
Proof.
  intros i Check Ow. pose proof (checking_trees _ Check Ow) as T.
  generalize 0. induction T as [|r rs One _ Rest]; intro n; [exact I|].
  exact (conj (supplied_owned _ _ Check Ow One) (Rest (S n))).
Qed.

Lemma incoming_room : forall i parent w m, incoming i parent ->
  step_get (PField F_facts) parent = Some w -> size_of w = Some m ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (NativeCxxInteger.convert (KU 64) (Z.of_nat m)) = true.
Proof.
  intros i parent w m [Tree Sizes] Get Size.
  pose proof (Tree parent (O.nodes_self _)) as Fields.
  pose proof (O.sized_step_get _ _ _ _ Sizes Get w (O.nodes_self _)) as Bound.
  destruct parent; try discriminate Get.
  cbn [input_node] in Fields. cbn [step_get] in Get. rewrite Get in Fields.
  destruct w; try contradiction. match goal with t : rty |- _ => destruct t; try contradiction end.
  subst. injection Size as <-.
  change (fits_elements (environment i) (RClass C_ArithmeticFact) (List.length xs)) in Bound.
  rewrite (NativeUnrBufferLogic.convert_size _ (NativeUnrBufferContracts.fits_word _ _ _ Bound)).
  exact (NativeUnrKernelMembers.roomy_by _ _ _ _ fact_part Bound).
Qed.

(* If a count is too large, none of its possible source fields can
   belong to an input tree. Quantify over all matching fields because
   an unrelated owner could contain a different field of the same size. *)
Definition unaccounted i M m :=
  forall q parent w, fetch M q = Some parent -> step_get (PField F_facts) parent = Some w ->
    size_of w = Some m -> ~ incoming i parent.

Theorem not_from_argument : forall i M m q parent w, checking i -> owed i ->
  unaccounted i M m -> fetch M q = Some parent ->
  step_get (PField F_facts) parent = Some w -> size_of w = Some m -> ~ subtree i parent.
Proof.
  intros i M m q parent w Check Ow No Read Get Size S.
  exact (No q parent w Read Get Size (checking_subtree _ _ Check Ow S)).
Qed.

Definition remaining_counts := forall i G sigma p k K s q v m xs, checking i -> owed i ->
  NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  accounts (listed G) G -> NativeUnrBufferTags.tagged (listed G) (memory s) ->
  O.whole p -> active i G K s p ->
  fetch (memory s) p = Some (VVec (RClass C_Proposition) xs) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v ->
  size_of v = Some m -> unaccounted i (memory s) m ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (NativeCxxInteger.convert (KU 64) (Z.of_nat m)) = true.

Theorem outside_inputs : facts_space <-> remaining_counts.
Proof.
  split.
  - intros Space i G sigma p k K s q v m xs Check Ow Fit Run A T W Live Vec Field Size _.
    exact (Space _ _ _ _ _ _ _ _ _ _ _ Check Ow Fit Run A T W Live Vec Field Size).
  - intros Rest i G sigma p k K s q v m xs Check Ow Fit Run A T W Live Vec Field Size.
    destruct (NativeUnrKernelMembers.roomy _ _ _) eqn:Room; [reflexivity|].
    rewrite <- Room. apply (Rest _ _ _ _ _ _ _ _ _ _ _ Check Ow Fit Run A T W Live Vec Field Size).
    intros b parent w Read Get Count Tree. rewrite (incoming_room i parent w m Tree Get Count) in Room.
    discriminate.
Qed.

Theorem stays_roots : stays <-> client_access /\ remaining_counts.
Proof. rewrite stays_facts, outside_inputs. reflexivity. Qed.

Theorem after_roots : client_access -> remaining_counts -> m7 host.
Proof. intros A R. exact (after_element A (proj2 outside_inputs R)). Qed.

