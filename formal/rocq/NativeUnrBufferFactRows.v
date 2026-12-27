(* A range in check_under binds a reference to a location selected by
   elements. Record the pointer read and the actual container read,
   including malformed values, before restricting the result to vectors. *)
From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferStack
  NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferTableScope
  NativeUnrBufferDispatch NativeUnrBufferControl.
From CppL Require NativeUnrRun NativeUnrSource NativeUnrLibrary NativeUnrBufferFactSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Source := NativeUnrBufferFactSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition offset (p b : place) st :=
  root b = root p /\ NativeCxxValue.path b = NativeCxxValue.path p ++ [st].
Definition indexed_by p b tag f n :=
  exists j, f <= j < f + n /\ offset p b (tag j).
Definition selected_element p v b :=
  match v with
  | VVec _ xs => indexed_by p b PIdx 0 (List.length xs)
  | VMap _ _ _ xs => indexed_by p b PRow 0 (List.length xs)
  | VSpan q f n => indexed_by q b PIdx f n
  | _ => False end.
Definition at_rows (seen : config -> Prop) p b :=
  exists h K s v, seen (Running (Load p h) K s) /\ fetch (memory s) p = Some v /\
    selected_element p v b.
Definition reference_from (seen : config -> Prop) a b :=
  exists h K s v, seen (Running (Load (at_cell a) h) K s) /\
    fetch (memory s) (at_cell a) = Some v /\ v <> VPtr None /\ ~ container_value v /\
    forall p, v = VPtr (Some p) -> at_rows seen (NativeCxxValue.member p F_facts) b.

Section Range.
Variables (seen : config -> Prop) (public : rv -> Prop) (guard : requirement).
Local Instance focus : traversal := TraceAt seen public guard.
Local Instance record : monitor := BeforeEvidence.
Lemma each_in : forall ps body, (forall p, In p ps -> respects (body p)) ->
  respects (L.for_each ps body).
Proof.
  intro ps. induction ps as [|p ps IH]; intros body B; [apply done_scope|].
  cbn [L.for_each]. apply bind_scope; [apply B; now left|].
  assert (Later : respects (L.for_each ps body)).
  { apply IH. intros q InQ. apply B. now right. }
  intros []; first [apply done_scope|exact Later].
Qed.

Definition indexed_places p stamp tag f n :=
  map (fun j => Place (root p) stamp (NativeCxxValue.path p ++ [tag j])) (seq f n).
Lemma each_index : forall p stamp tag f n body,
  (forall b, indexed_by p b tag f n -> respects (body b)) ->
  respects (L.for_each (indexed_places p stamp tag f n) body).
Proof.
  intros * B. apply each_in. intros b Here. apply B.
  apply in_map_iff in Here as [j [<- At]]. apply in_seq in At.
  exists j. exact (conj At (conj eq_refl eq_refl)).
Qed.
Lemma span_index : forall p f n body,
  (forall b, indexed_by p b PIdx f n -> respects (body b)) ->
  respects (L.sequel (L.span_places p f n) (fun ps => L.for_each ps body)).
Proof.
  intros p f n body B K k Ret.
  assert (Regular : forall stamp, scoped K closed (L.for_each (indexed_places p stamp PIdx f n) body k)).
  { intros stamp. exact (each_index _ _ _ _ _ _ B K k Ret). }
  unfold L.span_places, L.sequel. unfold indexed_places in Regular.
  destruct (NativeCxxValue.path p) as [|st tail] in Regular |- *; [intro g; exact (Regular (version (extend g p (PIdx 0))))|].
  destruct st; try solve [intro g; exact (Regular (version (extend g p (PIdx 0))))].
  destruct p as [[|a] [v|] [|step [|z zs]]]; try exact I.
  all: destruct step; try exact I.
  all: destruct f,n; first [exact I|apply Ret].
Qed.
Lemma elements_in : forall p body,
  (forall b, at_rows seen p b -> respects (body b)) ->
  respects (Text.range_over (RLoc p) body).
Proof.
  intros p body B K k Ret v s Here Read. left.
  assert (Items : forall b, selected_element p v b -> respects (body b)).
  { intros b One. apply B. eexists _,K,s,v. exact (conj Here (conj Read One)). }
  intro g. destruct v; try exact I.
  all: first [exact (each_index _ (version (extend g p (PIdx 0))) _ _ _ _ Items K k Ret) |
    exact (span_index _ _ _ _ Items K k Ret)].
Qed.
Definition members b body := Text.range_over (RLoc (NativeCxxValue.member b F_facts)) body.
Lemma any_member : forall q body, (forall b, respects (body b)) -> respects (members q body).
Proof. intros. apply over_scope. assumption. Qed.

Lemma pointee_range : forall a body,
  (forall b, reference_from seen a b -> respects (body b)) ->
  respects (L.sequel (L.pointee (RLoc (at_cell a))) (fun q => members q body)).
Proof.
  intros a body B K k Ret v s Here Read.
  assert (Otherwise : ~ container_value v -> (forall p, v <> VPtr p) ->
    scoped K closed (L.sequel (L.pointee (RLoc (at_cell a))) (fun q => members q body) k)).
  { intros NotContainer Apart. apply bind_scope; [apply pointee_scope| |exact Ret].
    intro q. apply any_member. intro b. apply B.
    eexists _,K,s,v. split; [exact Here|]. split; [exact Read|]. split; [apply Apart|]. split; [exact NotContainer|].
    intros z Eq. exact (False_rect _ (Apart (Some z) Eq)). }
  destruct v; try solve [left; exact I];
    try solve [exact (Otherwise (fun bad => bad) (fun p Eq => ltac:(discriminate Eq)) _ s Here Read)].
  match goal with o : option place |- _ => destruct o as [q|] end; [|left; exact I].
  left. apply fresh_scope. refine (elements_in (NativeCxxValue.member q F_facts) body _ K k Ret).
  intros b At. apply B. eexists _,K,s,_. split; [exact Here|]. split; [exact Read|].
  split; [discriminate|]. split; [exact (fun bad => bad)|]. intros z Eq. injection Eq as <-. exact At.
Qed.

Definition through_arrow a body :=
  L.sequel (Text.arrow (arrows kernel_tables) (RLoc (at_cell a)))
    (fun obj => L.sequel (Text.field_access false F_facts obj)
      (fun r => Text.range_over r body)).
Lemma arrow_range : forall a body,
  (forall b, reference_from seen a b -> respects (body b)) ->
  respects (through_arrow a body).
Proof.
  intros a body B K k Ret v s Here Read.
  destruct v; try solve [left; apply fresh_scope; exact (pointee_range a body B K k Ret)].
  assert (Other : respects (through_arrow a body)).
  { unfold through_arrow. apply bind_scope; [apply arrow_scope|].
    intro. apply bind_scope; [apply field_scope|].
    intro. apply over_scope. intro b. apply B.
    eexists _,K,s,_. split; [exact Here|]. split; [exact Read|].
    split; [discriminate|]. split; [exact (fun bad => bad)|]. intros z Eq. discriminate Eq. }
  exact (Other K k Ret _ s Here Read).
Qed.

Lemma row_loop : forall env a body,
  assoc "arithmetic" env = Some (LObj RPtr (at_cell a)) ->
  (forall b, reference_from seen a b -> respects (body b)) ->
  respects (L.sequel (evaluated check_scope env Source.field_expr)
    (fun r => Text.range_from marks check_scope Source.field_expr r body)).
Proof.
  intros * Name B K k Ret.
  change (scoped K closed (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks
    Source.under_scope env Source.field_expr (fun r => Text.range_over r body k))).
  rewrite (Source.field_eval env _ _ _ Name). exact (arrow_range a body B K k Ret).
Qed.
End Range.
