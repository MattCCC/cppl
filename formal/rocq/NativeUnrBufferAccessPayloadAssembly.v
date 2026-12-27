(* The operands supplied to FrameBuffer::push_back stay in their argument
   tree until copied. The one aggregate reads its premise through Box and
   converts the count independently. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax
  NativeCxxParser NativeCxxTyping NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferReview NativeUnrBufferStack
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferVisible NativeUnrBufferLinks
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferCountOrigin
  NativeUnrBufferDirect NativeUnrBufferLexical NativeUnrBufferOperandOrigin NativeUnrBufferOperandHistory
  NativeUnrBufferSelectorPointer NativeUnrBufferCounts NativeUnrBufferRepairShape
  NativeUnrBufferAccessSteps NativeUnrBufferAccessControl NativeUnrBufferAccessPrograms
  NativeUnrBufferAccessDispatch NativeUnrBufferAccessGrant NativeUnrBufferAccessRoute NativeUnrBufferAccessPlans.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferSelected
  NativeUnrBufferFactPath NativeUnrBufferWholeUses NativeUnrBufferAccessSpecial.
From CppL Require Import NativeUnrBufferAccessPayload NativeUnrBufferAccessPayloadSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.

Section Projection.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a : nat.
Local Abbreviation reads := (read_place i a).
Local Abbreviation yields n := (delivers i a n).

Definition slot p := reads p /\ argument_slot i p.

Lemma slot_step : forall p g st, slot p -> slot (extend g p st).
Proof.
  intros * [[Vis _] Arg]. split; [exact (part_read _ _ _ _ _ Vis)|].
  eapply NativeUnrBufferSelected.projected_slot; [exact Arg|].
  split; [reflexivity|now exists [st]].
Qed.

Lemma slot_field : forall p f, argument_slot i p -> slot (NativeCxxValue.member p f).
Proof.
  intros * Arg. split.
  - apply (part_read i a p 0 (PField f)). destruct Arg as [Old|[New _]]; [now right|now left].
  - eapply NativeUnrBufferSelected.projected_slot; [exact Arg|].
    split; [reflexivity|now exists [PField f]].
Qed.

Lemma checked_load : forall n p (Q : value -> Prop), reads p ->
  (forall G sigma k K s v, NativeUnrBufferDistance.pending i a n G sigma (Running (Load p k) K s) ->
    fetch (memory s) p = Some v -> Q v) ->
  yields n (L.load p) Q.
Proof.
  intros * Read Get K k Catch Return s G sigma Try.
  change (NativeUnrBufferDistance.pending i a n G sigma (Running (Load p k) K s)) in Try.
  pose proof Try as (Check & Ow & _ & _ & Run & _).
  destruct (NativeUnrBufferDirect.read_next _ _ _ _ _ _ _ Check Ow Run) as (v & Fetch & _).
  exact (NativeUnrBufferAccessSpecial.known_load i a n K p k s v Read Fetch
    (Return v (Get _ _ _ _ _ v Try Fetch) s) _ _ Try).
Qed.

Lemma slot_indirect : forall n p, slot p -> yields n (L.pointee (RLoc p)) slot.
Proof.
  intros * [Read Arg]. unfold L.pointee.
  assert (Safe : yields n (L.load p) (fun v => subject v = true)).
  { apply checked_load; [exact Read|].
    intros * (Check & Ow & _ & _ & Run & _) Get.
    exact (current_test _ _ _ _ _ _ _ _ subject Check Ow Run Arg
      (or_intror eq_refl) Get (subject_at_entry _ _ Check Ow Arg)). }
  eapply bind_result; [exact Safe|]. intros v Good.
  destruct v; try discriminate Good; try apply fault_result.
  all: first [destruct o|destruct good]; [|apply fault_result].
  all: intros K k Catch Next; apply protect_part; intro g; apply Next, slot_step; now split.
Qed.

Theorem slot_star : forall n p, slot p ->
  yields n (Text.dereference (stars kernel_tables) (RLoc p)) (borrowed slot).
Proof.
  exact (tracked_star i a slot (fun _ H => proj1 H)
    (fun p H => slot_field p F_own (proj2 H)) slot_indirect).
Qed.
End Projection.

Section Operands.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Variable path : path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation writes := (write_place i a).
Local Abbreviation yields := (delivers i a n).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation known := (locals z i a check_scope).
Local Abbreviation input := (borrowed (slot i a)).

Lemma guarded_load : forall b picked parent,
  linear i z path -> from_node (on_path path) parent b picked -> writes (at_cell b) ->
  yields (L.load (at_cell b)) (fun v => container_value v \/ v = VPtr picked \/ v = VPtr None).
Proof.
  intros * Whole Node Right. apply checked_load; [exact (writable_read _ _ _ Right)|].
  intros * Try Read. destruct (pending_load path z i a n b Right G sigma k K s Try) as (after & Edge).
  destruct Try as [Check [Ow _]].
  destruct Node as (name & ty & j & w & J & h & t & init & _ & _ & _ & _ &
    c & _ & Started & Clock & Guard).
  pose proof (born_before_read _ _ _ _ _ _ _ _ _ _ _ init Check Ow Whole Edge
    (ex_intro _ J (ex_intro _ c (conj Started Clock)))) as Alloc.
  destruct (selector_read _ _ _ _ _ _ _ Check Ow Alloc eq_refl Read) as [Ok|Bad];
    [exact Ok|exact (False_rect _ (protected_selector _ _ _ _ _ Check Ow Guard Bad))].
Qed.

Definition selected_pointer (P : place -> Prop) parent env x :=
  exists b picked, assoc x env = Some (LObj RPtr (at_cell b)) /\
    from_node (on_path path) parent b picked /\ forall p, picked = Some p -> P p.

Definition selected_field (P : place -> Prop) g r :=
  exists p, r = RLoc (NativeCxxValue.member p g) /\ P p.

Lemma selected_arrow : forall (P : place -> Prop) env parent x f g,
  linear i z path -> known env -> selected_pointer P parent env x ->
  W.named check_scope x = false -> arrow_site x f g ->
  yields (evaluated check_scope env (EArrow (EId x []) f)) (selected_field P g).
Proof.
  intros * Whole [_ Rights] (b & picked & Bound & Node & Arg) Name (Plain & Iter & Token & Ref).
  pose proof (Rights _ _ Bound) as Local. cbn [local_right] in Local. rewrite Name in Local.
  pose proof (guarded_load _ _ _ Whole Node Local) as Guard.
  assert (Points : yields (L.pointee (RLoc (at_cell b))) P).
  { unfold L.pointee. eapply bind_result; [exact Guard|].
    intros v [Container|[->| ->]]; [destruct v; try contradiction|destruct picked as [p|]|];
      try apply fault_result.
    apply done_result. exact (Arg p eq_refl). }
  assert (PlainRead : yields (L.sequel (L.pointee (RLoc (at_cell b)))
    (fun p => L.done (RLoc p))) (fun r => exists p, r = RLoc p /\ P p)).
  { eapply bind_result; [exact Points|]. intros p Slot. apply done_result.
    exact (ex_intro _ p (conj eq_refl Slot)). }
  assert (Indirect : yields (Text.arrow (arrows kernel_tables) (RLoc (at_cell b))) (fun r => exists p, r = RLoc p /\ P p)).
  { unfold Text.arrow. eapply bind_result; [exact Guard|].
    intros v [Container|[->| ->]]; [destruct v; try contradiction| |]; exact PlainRead. }
  assert (Eval : evaluated check_scope env (EArrow (EId x []) f) =
     L.sequel (Text.arrow (arrows kernel_tables) (RLoc (at_cell b))) (Text.field_access false g)).
  { unfold evaluated. cbn [Text.eval]. rewrite Plain,Iter,Token,Ref.
    unfold Text.variable_named. rewrite Bound. reflexivity. }
  rewrite Eval. eapply bind_result; [exact Indirect|].
  intros _r (p & -> & Slot). apply done_result. exact (ex_intro _ p (conj eq_refl Slot)).
Qed.

Definition input_field g r :=
  exists p, r = RLoc (NativeCxxValue.member p g) /\ argument_slot i p.

Lemma arrow_field : forall env parent x f g,
  linear i z path -> known env -> argument_slot i parent -> pointer_local (on_path path) parent env x ->
  W.named check_scope x = false -> arrow_site x f g ->
  yields (evaluated check_scope env (EArrow (EId x []) f)) (input_field g).
Proof.
  intros * Whole Known Arg (b & picked & Bound & Node) Name Field.
  refine (selected_arrow (argument_slot i) env parent x f g Whole Known _ Name Field).
  exists b,picked. split; [exact Bound|]. split; [exact Node|]. intros p ->.
  exact (NativeUnrBufferSelected.projected_slot _ _ _ Arg
    (NativeUnrBufferFactPath.node_projection _ _ _ _ Node)).
Qed.

Lemma arrow_slot : forall env parent x f g,
  linear i z path -> known env -> argument_slot i parent -> pointer_local (on_path path) parent env x ->
  W.named check_scope x = false -> arrow_site x f g ->
  yields (evaluated check_scope env (EArrow (EId x []) f)) input.
Proof.
  intros * Whole Known Arg Local Name Form. eapply widen_result.
  - exact (arrow_field _ _ _ _ _ Whole Known Arg Local Name Form).
  - intros r (p & -> & Part). exact (slot_field i a p g Part).
Qed.

Definition payload_operand r :=
  match r with
  | RVal v => carried i a v
  | RLoc p => slot i a p
  | RMove _ => False end.

Theorem assumption_source : forall env parent,
  linear i z path -> known env -> argument_slot i parent ->
  watched (on_path path) parent env "implication" ->
  yields (evaluated check_scope env assumption_term) payload_operand.
Proof.
  intros * Whole Known Arg Local.
  assert (Premise : yields (evaluated check_scope env
    (EUn UDeref (EArrow (EId "implication" []) "premise"))) input).
  { change (yields (L.sequel
      (evaluated check_scope env (EArrow (EId "implication" []) "premise"))
      (Text.dereference (stars kernel_tables))) input).
    eapply bind_result.
    - exact (arrow_slot env parent "implication" "premise" F_premise Whole Known Arg Local
        eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
    - intros [v|p|p] Good; try contradiction. exact (slot_star i a n p Good). }
  assert (Count : yields (evaluated check_scope env
    (ECall (EMember (EId "locals" []) "size") [])) gives).
  { eapply method_expression; [exact Known|reflexivity|reflexivity|discriminate|intros e []]. }
  change (yields
    (L.sequel (evaluated check_scope env (EUn UDeref (EArrow (EId "implication" []) "premise")))
      (fun r => L.sequel (evaluated check_scope env (ECall (EMember (EId "locals" []) "size") []))
        (fun count => L.sequel
          (Text.constructed kernel_layout kernel_tables (RClass 82%positive) true [r;count])
          (fun v => L.done (RVal v))))) payload_operand).
  eapply bind_result; [exact Premise|]. intros [v|p|p] Good; try contradiction.
  eapply bind_result; [exact Count|]. intros d D.
  eapply bind_result; [exact (assumption_program i a n (RLoc p) d (proj1 Good) D (proj2 Good))|].
  intros v Value. apply done_result. exact Value.
Qed.

Definition push_name e := match e with
  | EArrow (EId x []) _ | EMember (EId x []) _ => x
  | _ => "implication"
  end.

(* All seven captured sites, including both occurrences of the quantified
   binder, use the same lexical information about their parent. *)
Theorem pushed_inputs : forall env parent e, In [e] (flat_map pushed kernel_functions) ->
  checking i -> owed i -> linear i z path -> known env -> argument_slot i parent ->
  watched (on_path path) parent env (push_name e) ->
  yields (evaluated check_scope env e) payload_operand.
Proof.
  intros * Site Check Ow Whole Known Arg Watch.
  assert (Field : forall x f g, W.named check_scope x = false -> arrow_site x f g ->
    pointer_local (on_path path) parent env x ->
    yields (evaluated check_scope env (EArrow (EId x []) f)) payload_operand).
  { intros * Name Form Local. eapply widen_result.
    - exact (arrow_slot _ _ _ _ _ Whole Known Arg Local Name Form).
    - intros [v|q|q] Good; first [contradiction|exact Good]. }
  rewrite pushed_terms in Site.
  destruct Site as [H|[H|[H|[H|[H|[H|[H|[]]]]]]]]; injection H as <-.
  7: exact (assumption_source _ _ Whole Known Arg Watch).
  4: { destruct (fact_source _ _ _ _ _ Check Ow Whole Arg Watch) as (q & Bound & Part).
       rewrite (proj1 (fact_argument _ _ _ Bound Part)). apply done_result.
       exact (slot_field _ _ q F_proposition Part). }
  all: first [apply (Field _ _ F_binder); [reflexivity|repeat split; reflexivity|exact Watch]
             |apply (Field _ _ F_type); [reflexivity|repeat split; reflexivity|exact Watch]].
Qed.

(* This is the conversion in the marked push body under its grant.
   The receiver may be any of the three FrameBuffer instantiations. *)
Theorem payload_into : forall r p K cl k, payload_operand r ->
  NativeUnrBufferDistance.catches i a n K ->
  (forall v, carried i a v -> under (track := Via path) z i a n p K (k v)) ->
  under (track := Via path) z i a n p K (L.into kernel_layout (RClass cl) r k).
Proof.
  intros * Good Catch Next. apply push_payload; [exact Catch| | |].
  - destruct r; first [contradiction|exact (proj1 Good)].
  - destruct r; first [contradiction|exact (proj2 Good)].
  - intros v V Tree. exact (Next v (conj V Tree)).
Qed.

End Operands.
