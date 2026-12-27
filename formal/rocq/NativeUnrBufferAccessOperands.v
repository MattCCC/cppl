(* Permissions for object projections. Spans need visibility of their
   base only. A pointer, iterator or reference is followed using the
   permission of its stored target, not the address holding the link. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxInteger NativeCxxValue NativeCxxMachine
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferVisible
  NativeUnrBufferDirect NativeUnrBufferLinks NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrMarks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Marks := NativeUnrMarks.

Section Operands.
Context {refs : reference_policy}.
Context {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation reads := (read_place i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation yields := (delivers i a n).

Lemma part_result : forall p st, visible i p -> yields (L.part p st) reads.
Proof.
  intros * Seen K k Catch Ret. apply protect_part. intro g.
  apply Ret, part_read. exact Seen.
Qed.
Lemma writable_part : forall p st, writes p -> yields (L.part p st) writes.
Proof.
  intros * Place K k Catch Ret. apply protect_part. intro g. apply Ret.
  eapply write_projection; [exact Place|split; [reflexivity|now exists [st]]].
Qed.
Lemma location_result : forall p st, visible i p ->
  yields (L.sequel (L.part p st) (fun q => L.done (RLoc q))) gives.
Proof.
  intros * Seen. eapply bind_result; [apply part_result; exact Seen|].
  intros q Place. apply done_result. exact Place.
Qed.

Theorem pointee_result : forall r, gives r -> yields (L.pointee r) reads.
Proof.
  intros r Good. unfold L.pointee. eapply bind_result; [apply read_result; exact Good|].
  intros v V. pose proof (V _ (O.nodes_self _)) as Node.
  destruct v; try apply fault_result.
  - destruct o; [|apply fault_result]. destruct r; [apply fault_result| |];
      apply part_result; exact (proj1 Good).
  - destruct good; [|apply fault_result]. destruct r; [apply fault_result| |];
      apply part_result; exact (proj1 Good).
  - destruct o; [|apply fault_result]. destruct r; [apply fault_result| |];
      apply part_result; exact (proj1 Good).
  - destruct p; [apply done_result; exact Node|apply fault_result].
  - eapply bind_result; [apply load_result; exact Node|].
    intros w _. destruct w; try apply fault_result.
    + destruct (Nat.ltb _ _); [apply part_result; exact (proj1 Node)|apply fault_result].
    + apply part_result. exact (proj1 Node).
Qed.

Lemma text_subscript : forall s j,
  yields (match String.get j s with
    | Some c => L.done (RVal (VInt KChar (Z.of_N (Ascii.N_of_ascii c))))
    | None => L.fault Access
    end) gives.
Proof.
  intros s j. destruct (String.get j s); [|apply fault_result].
  apply done_result, O.every_leaf; [reflexivity|exact I].
Qed.
Lemma span_subscript : forall p f count j, visible i p ->
  yields (if j <? count then
    L.sequel (L.part p (PIdx (f + j))) (fun q => L.done (RLoc q))
    else L.fault Access) gives.
Proof.
  intros * Seen. destruct (j <? count); [apply location_result; exact Seen|apply fault_result].
Qed.
Theorem subscript_result : forall r index, gives r -> yields (L.subscript r index) gives.
Proof.
  intros r index Good. unfold L.subscript.
  eapply bind_result with (P := fun _ => True); [apply given_result; intros; exact I|].
  intros j _. destruct r as [v|p|p].
  { change (results v) in Good. pose proof (Good _ (O.nodes_self _)) as Node.
    destruct v; try apply fault_result; [apply text_subscript|apply span_subscript; exact Node]. }
  all: eapply bind_result; [apply load_result; first [exact Good|apply writable_read; exact Good]|];
    intros v V; pose proof (V _ (O.nodes_self _)) as Node; destruct v; try apply fault_result;
    [apply text_subscript
    |destruct (j <? _); [apply location_result; exact (proj1 Good)|apply fault_result]
    |apply span_subscript; exact Node].
Qed.

Lemma holds_result : forall t r, gives r -> yields (L.holds t r) (fun _ => True).
Proof.
  intros t r Good. unfold L.holds. eapply bind_result; [apply read_result; exact Good|].
  intros v _. destruct v; try apply fault_result. apply done_result. exact I.
Qed.

Lemma null_result : gives (RVal (VPtr None)).
Proof. apply O.every_leaf; [reflexivity|exact I]. Qed.
Theorem get_if_result : forall t r, gives r -> yields (L.get_if t r) gives.
Proof.
  intros t r Good. unfold L.get_if. eapply bind_result; [apply read_result; exact Good|].
  intros v V. destruct v; try apply fault_result.
  destruct p as [p|]; [|apply done_result; exact null_result].
  assert (Read : reads p) by exact (V _ (O.nodes_self _)).
  eapply bind_result; [apply load_result; exact Read|].
  intros w _. destruct w; try apply fault_result.
  destruct (has_type t _); [|apply done_result; exact null_result].
  eapply bind_result; [apply part_result; exact (proj1 Read)|].
  intros q Place. apply done_result, O.every_leaf; [reflexivity|exact Place].
Qed.

Theorem alternative_result : forall t r, gives r -> yields (L.get_alternative t r) gives.
Proof.
  intros t r Good. unfold L.get_alternative. eapply bind_result; [apply read_result; exact Good|].
  intros v V. destruct v; try apply fault_result.
  destruct (has_type t _); [|intros K k Catch Ret; apply protect_raise; exact Catch].
  destruct r.
  - apply done_result. intros z Here. exact (V _ (or_intror Here)).
  - apply location_result. exact (proj1 Good).
  - eapply bind_result; [apply writable_part; exact Good|].
    intros q Place. apply done_result. exact Place.
Qed.

Lemma field_value : forall v, results v ->
  yields (match v with VRef p => L.done (RLoc p) | _ => L.done (RVal v) end) gives.
Proof. intros v V. destruct v; apply done_result; try exact V. apply member_read. exact (V _ (O.nodes_self _)). Qed.
Lemma field_place : forall p (reference : bool) plain, reads p -> gives plain ->
  yields (if reference then
    L.sequel (L.peek p) (fun v => L.done (match v with VRef q => RLoc q | _ => plain end))
    else L.done plain) gives.
Proof.
  intros p [|] plain Place Good; [|apply done_result; exact Good].
  eapply bind_result; [apply peek_result; exact Place|]. intros v V.
  apply done_result. destruct v; try exact Good. apply member_read. exact (V _ (O.nodes_self _)).
Qed.

Theorem field_result : forall reference f r, gives r ->
  yields (Text.field_access reference f r) gives.
Proof.
  intros reference f [v|p|p] Good.
  - destruct v; try apply fault_result.
    cbn [Text.field_access]. destruct (field_get f _) as [w|] eqn:Found; [|apply fault_result].
    apply field_value. intros z Here.
    apply Good. right. exact (O.nodes_field_get _ _ _ Found z Here).
  - apply field_place; exact (part_read _ _ p 0 (PField f) (proj1 Good)).
  - apply field_place; [exact (part_read _ _ p 0 (PField f) (proj1 Good))|].
    change (writes (NativeCxxValue.member p f)). eapply write_projection; [exact Good|].
    split; [reflexivity|now exists [PField f]].
Qed.

Lemma members_result : forall p, reads p -> yields (L.members_of p) (Forall reads).
Proof.
  intros p Place. unfold L.members_of. eapply bind_result; [apply load_result; exact Place|].
  intros v _. destruct v; try apply fault_result.
  apply done_result, Forall_forall. intros q Here. apply in_map_iff in Here as [x [<- _]].
  exact (part_read _ _ p 0 (PField (fst x)) (proj1 Place)).
Qed.

(* Both the span window and the vector or map range enumerate actual
   children. The base of a span need not itself be readable. *)
Lemma projected_places : forall p g (index : nat -> NativeCxxValue.step) js,
  visible i p ->
  Forall reads (map (fun j => Place (root p) g (NativeCxxValue.path p ++ [index j])) js).
Proof.
  intros * Seen. apply Forall_forall. intros q Here. apply in_map_iff in Here as [j [<- _]].
  split.
  - eapply visible_part; [|exact Seen]. split; [reflexivity|now exists [index j]].
  - intro Whole. exact (False_rect _ (O.inner_place _ _ _ _ Whole)).
Qed.

Theorem span_places_result : forall p f count, visible i p ->
  yields (L.span_places p f count) (Forall reads).
Proof.
  intros p f count Seen. unfold L.span_places.
  pose proof (fun g => projected_places p g PIdx (seq f count) Seen) as All.
  destruct (NativeCxxValue.path p) as [|st tail] eqn:Route in All |- *; [|destruct st];
    try solve [intros K k Catch Ret; apply protect_part; intro g; apply Ret, All].
  destruct p as [[|b] [g|] path]; try apply fault_result.
  cbn in Route. subst path. destruct tail as [|st tail]; [|apply fault_result].
  destruct f, count; try apply fault_result. apply done_result. constructor.
Qed.

Lemma element_places : forall p, reads p -> yields (L.elements (RLoc p)) (Forall reads).
Proof.
  intros p Place. cbn [L.elements]. eapply bind_result; [apply load_result; exact Place|].
  intros v V. eapply bind_result; [apply part_result; exact (proj1 Place)|].
  intros q _. destruct v; try apply fault_result.
  - apply done_result, projected_places. exact (proj1 Place).
  - apply done_result, projected_places. exact (proj1 Place).
  - apply span_places_result. exact (V _ (O.nodes_self _)).
Qed.

Theorem elements_result : forall r, gives r -> yields (L.elements r) (Forall reads).
Proof.
  intros [v|p|p] Good.
  - destruct v; try apply fault_result. apply span_places_result. exact (Good _ (O.nodes_self _)).
  - apply element_places. exact Good.
  - exact (element_places p (writable_read i a p Good)).
Qed.

Section Range.
Variable body : place -> L.prog control.
Variable Q : control -> Prop.
Hypothesis Next : Q CNext.
Hypothesis Body : forall p, reads p -> yields (body p) Q.

Lemma each_result : forall ps, Forall reads ps -> yields (L.for_each ps body) Q.
Proof.
  intros ps All. induction All as [|p ps Read All IH]; [apply done_result; exact Next|].
  cbn [L.for_each]. eapply bind_result; [apply Body; exact Read|].
  intros [] Good; first [exact IH|apply done_result; assumption].
Qed.

Lemma over_elements : forall r, gives r ->
  yields (L.sequel (L.elements r) (fun ps => L.for_each ps body)) Q.
Proof.
  intros r Good. eapply bind_result; [apply elements_result; exact Good|exact each_result].
Qed.

(* This temporary starts with a load of the range, so its allocation
   cannot be the start of a marked object. *)
Lemma over_temporary : forall v, results v ->
  yields (L.with_cell v (fun p =>
    L.sequel (L.elements (RLoc p)) (fun ps => L.for_each ps body))) Q.
Proof.
  intros v V K k Catch Ret. apply protect_ordinary; [exact V| |].
  - intros b (t & j & ret & _ & Eq & _). discriminate.
  - intros b Place. apply (over_elements (RLoc (at_cell b)) (writable_read i a _ Place)).
    + apply catch_automatic. exact Catch.
    + intros c Good. apply protect_leave. exact (Ret c Good).
Qed.

Theorem range_over_result : forall r, gives r -> yields (Text.range_over r body) Q.
Proof.
  intros [v|p|p] Good; [|exact (over_elements (RLoc p) Good)|exact (over_elements (RMove p) Good)].
  destruct v; try solve [apply over_temporary; exact Good].
  - apply over_elements. exact Good.
  - apply over_temporary. intros z [<-|Inside]; [exact I|exact (Good _ (or_intror Inside))].
Qed.

Lemma turns_result : forall star advance,
  (forall it, gives it -> yields (Text.call star [it]) gives) ->
  (forall it, gives it -> yields (Text.call advance [it]) gives) ->
  forall rows it last, gives it -> yields (Text.turns_over star advance rows it last body) Q.
Proof.
  intros star advance Star Step rows. induction rows as [|rows IH]; intros it last Good;
    cbn [Text.turns_over]; destruct (Text.same_spot it last);
    try solve [apply done_result; exact Next|apply fault_result].
  eapply bind_result; [apply Star; exact Good|]. intros x X.
  eapply bind_result with (P := Q); [destruct x; first [apply fault_result|apply Body; exact X]|].
  intros [] C; try solve [apply done_result; assumption].
  all: eapply bind_result; [apply Step; exact Good|intros; now apply IH].
Qed.

(* Only the table branch delegates operations to the call induction.
   The receiver of begin and end is the original location. *)
Theorem range_from_result : forall M sc e r, gives r ->
  (forall p first past star advance, r = RLoc p ->
    Marks.table_here M sc e = true ->
    Marks.table_entry M (Marks.Calls "begin") [] = Some first ->
    Marks.table_entry M (Marks.Calls "end") [] = Some past ->
    Marks.table_entry M Marks.Reads [] = Some star ->
    Marks.table_entry M Marks.Advances [] = Some advance ->
    yields (Text.call first [r]) gives /\ yields (Text.call past [r]) gives /\
    (forall it, gives it -> yields (Text.call star [it]) gives) /\
    (forall it, gives it -> yields (Text.call advance [it]) gives)) ->
  yields (Text.range_from M sc e r body) Q.
Proof.
  intros M sc e r Good Calls. unfold Text.range_from.
  destruct (Marks.table_here M sc e); [|exact (range_over_result r Good)].
  destruct (Marks.table_entry M (Marks.Calls "begin") []); [|exact (range_over_result r Good)].
  destruct (Marks.table_entry M (Marks.Calls "end") []); [|exact (range_over_result r Good)].
  destruct (Marks.table_entry M Marks.Reads []); [|exact (range_over_result r Good)].
  destruct (Marks.table_entry M Marks.Advances []); [|exact (range_over_result r Good)].
  destruct r as [v|addr|addr]; try solve [apply range_over_result; exact Good].
  eapply bind_result; [apply load_result; exact Good|]. intros v _.
  destruct v; try solve [apply range_over_result; exact Good].
  edestruct (Calls addr) as (First & Past & Star & Step); try reflexivity.
  eapply bind_result; [exact First|]. intros it It.
  eapply bind_result; [exact Past|]. intros last _. exact (turns_result _ _ Star Step _ it last It).
Qed.
End Range.
End Operands.
