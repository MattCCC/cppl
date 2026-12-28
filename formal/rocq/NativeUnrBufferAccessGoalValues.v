(* Resolve both generated goals at the point where their arguments
   have finished evaluating. The factories use that heap, independently
   of which source operand ran first. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeKernelProgram NativeKernelEncoding NativeUnrTarget
  NativeUnrMachine NativeUnrPlatforms NativeUnrMarks NativeUnrBufferJoin
  NativeUnrBufferReview NativeUnrBufferEndpoint NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferAccessPrograms NativeUnrBufferAccessPlans
  NativeUnrBufferAccessDispatch NativeUnrBufferAccessBuiltins NativeUnrBufferAccessFieldCalls
  NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadAssembly
  NativeUnrBufferAccessPayloadSnapshot NativeUnrBufferAccessPayloadObjects
  NativeUnrBufferAccessPayloadFresh NativeUnrBufferAccessValidation.
From CppL Require NativeUnrSource NativeUnrBufferOperandOrigin NativeUnrLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module Trace := NativeUnrBufferOperandOrigin.
Module Text := NativeUnrSource.
Module L := NativeUnrLibrary.
#[local] Instance policy : reference_policy := SeparateMembers.

Definition made_source (deep : bool) := if deep then "introduction" else "transport".
Definition made_expr (deep : bool) :=
  if deep then ECall (EFunction 205) [EArrow (EId "introduction" []) "binder";
    EUn UDeref (EArrow (EId "introduction" []) "body")]
  else ECall (EFunction 199) [EArrow (EId "transport" []) "type";
    EArrow (EId "transport" []) "lhs"; EArrow (EId "transport" []) "rhs"].

Section Goals.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation known := (locals z i a check_scope).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation source := (borrowed (slot i a)).

Definition made_proposition r :=
  exists fs, r = RVal (VObj C_Proposition fs) /\ results (VObj C_Proposition fs) /\
    local_data (VObj C_Proposition fs) /\ fresh_fields fs.

Lemma generated_result : forall tag c fs,
  (tag = 0 /\ c = C_Eq \/ tag = 6 /\ c = C_Exists) ->
  local_data (VObj c fs) -> results (VObj c fs) ->
  made_proposition (RVal (generated_goal tag c fs)).
Proof.
  intros * Tag Data Safe.
  exists [(F_node,VAlt tag (VObj c fs))]. split; [reflexivity|]. split.
  - apply O.every_obj; [constructor; [intros _; reflexivity|constructor]|].
    constructor; [|constructor]. intros v [<-|Inside]; [exact I|exact (Safe v Inside)].
  - split.
    + apply object_local; [reflexivity|]. constructor; [now apply variant_local|constructor].
    + exists fs. destruct Tag as [[-> ->]|[-> ->]]; [now left|now right].
Qed.

Lemma boxed_result : forall v, results v -> results (box v).
Proof.
  intros v Safe. apply O.every_obj; [constructor; [intros _; reflexivity|constructor]|].
  constructor; [|constructor]. intros w [<-|Inside]; [exact I|exact (Safe w Inside)].
Qed.

Lemma made_exists_given : forall p q, factory_value i a p -> factory_value i a q ->
  runs (Text.call 205 [p;q]) made_proposition.
Proof.
  intros * Binder Body K k Catch Next s.
  refine (heap_exists_given i a n (memory s) K p q k Catch Binder Body _ s eq_refl).
  intros fs gs X Y PX PY u _. apply Next, generated_result.
  - right. now split.
  - apply object_local; [reflexivity|]. constructor; [exact X|].
    constructor; [apply box_local; exact Y|constructor].
  - apply O.every_obj.
    + constructor; [intros _; reflexivity|]. constructor; [intros _; reflexivity|constructor].
    + constructor; [exact PX|]. constructor; [apply boxed_result; exact PY|constructor].
Qed.

Lemma made_exists : forall p q, slot i a p -> slot i a q ->
  runs (Text.call 205 [RLoc p;RLoc q]) made_proposition.
Proof. intros p q. exact (made_exists_given (RLoc p) (RLoc q)). Qed.

Lemma made_equality_given : forall p q r, factory_value i a p -> factory_value i a q -> factory_value i a r ->
  runs (Text.call 199 [p;q;r]) made_proposition.
Proof.
  intros * Ty Left Right K k Catch Next s.
  refine (heap_equality_given i a n (memory s) K p q r k Catch Ty Left Right _ s eq_refl).
  intros fs gs hs X Y Z PX PY PZ u _. apply Next, generated_result.
  - left. now split.
  - apply object_local; [reflexivity|]. constructor; [exact X|].
    constructor; [exact Y|]. constructor; [exact Z|constructor].
  - apply O.every_obj.
    + constructor; [intros _; reflexivity|]. constructor; [intros _; reflexivity|].
      constructor; [intros _; reflexivity|constructor].
    + constructor; [exact PX|]. constructor; [exact PY|]. constructor; [exact PZ|constructor].
Qed.

Lemma made_equality : forall p q r, slot i a p -> slot i a q -> slot i a r ->
  runs (Text.call 199 [RLoc p;RLoc q;RLoc r]) made_proposition.
Proof. intros p q r. exact (made_equality_given (RLoc p) (RLoc q) (RLoc r)). Qed.

Theorem made_value : forall env deep, Trace.linear i z path -> known env ->
  input_at i a path (SelectorName (made_source deep)) env ->
  runs (evaluated check_scope env (made_expr deep)) made_proposition.
Proof.
  intros env [] Whole Known (parent & Arg & Local); cbn [made_source] in Local;
    unfold made_expr, evaluated; cbn [Text.eval];
    eapply positioned_units with (P := fun _ => source) (out := fun _ => factory_value i a).
  - intros pos e At. apply nth_error_In in At.
    cbn [call_arguments filter Text.drops_self negb] in At. destruct At as [<-|[<-|[]]].
    + exact (arrow_slot z path i a n env parent "introduction" "binder" F_binder
        Whole Known Arg Local eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
    + change (runs (L.sequel
        (evaluated check_scope env (EArrow (EId "introduction" []) "body"))
        (Text.dereference (stars kernel_tables))) source).
      eapply bind_result.
      * exact (arrow_slot z path i a n env parent "introduction" "body" F_body
          Whole Known Arg Local eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
      * intros [v|p|p] Good; try contradiction. exact (slot_star i a n p Good).
  - intros d e [v|p|p] At Good; try contradiction.
    destruct d as [|[|d]].
    + exact (factory_copy i a n C_Type p Good).
    + exact (factory_copy i a n C_Proposition p Good).
    + destruct d; discriminate At.
  - intros rs Len All. change (List.length rs = 2) in Len.
    destruct rs as [|x [|y [|extra more]]]; try discriminate Len.
    destruct All as [X [Y _]]. exact (made_exists_given x y X Y).
  - intros pos e At. apply nth_error_In in At.
    cbn [call_arguments filter Text.drops_self negb] in At. destruct At as [<-|[<-|[<-|[]]]].
    + exact (arrow_slot z path i a n env parent "transport" "type" F_type
        Whole Known Arg Local eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
    + exact (arrow_slot z path i a n env parent "transport" "lhs" F_lhs
        Whole Known Arg Local eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
    + exact (arrow_slot z path i a n env parent "transport" "rhs" F_rhs
        Whole Known Arg Local eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
  - intros d e [v|p|p] At Good; try contradiction.
    destruct d as [|[|[|d]]].
    + exact (factory_copy i a n C_Type p Good).
    + exact (factory_copy i a n C_Term p Good).
    + exact (factory_copy i a n C_Term p Good).
    + destruct d; discriminate At.
  - intros rs Len All. change (List.length rs = 3) in Len.
    destruct rs as [|x [|y [|r [|extra more]]]]; try discriminate Len.
    destruct All as [X [Y [R _]]]. exact (made_equality_given x y r X Y R).
Qed.
End Goals.
