(* Bind resolved library calls to the existing Program summaries. The summary
   and its proof conditions have separate authority: matching the identifier
   and the operation is necessary, not sufficient, for a library theorem. *)
From Stdlib Require Import List String Bool Arith NArith Lia.
From CppL Require Import RefinementWire RefinementWireEquality CompilationVirInventory
  CompilationReplay CompilationCoverage CompilationKernelDecode Syntax.
From CppL Require Import CompilationSnapshotSchema.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b)) (at level 100, a at next level, right associativity).
Module CompilationLibraryBindings.
Module WireField := CompilationSnapshotSchema.Field.
Import CompilationVirInventory.
Record library_site := LibrarySite {
  call_path : path;
  call_symbol : datum;
  call_operation : datum;
  call_arguments : list datum
}.
Definition library_site_of o := match fields "VCall" (observed o) with
  | Some [symbol;_;DList args;_;DSome operation;_;_;DNone;DBool false] =>
    Some (LibrarySite (address o) symbol operation args)
  | _ => None end.
Fixpoint collect_options {A B} (f : A -> option B) xs := match xs with
  | [] => [] | x::rest => match f x with
    | Some y => y::collect_options f rest | None => collect_options f rest end end.
Lemma collect_options_sound : forall A B (f : A -> option B) xs y,
  In y (collect_options f xs) -> exists x, In x xs /\ f x = Some y.
Proof.
  intros A B f xs. induction xs as [|x xs IH]; intros y E; simpl in E; [contradiction|].
  destruct (f x) as [v|] eqn:F.
  - destruct E as [<-|E]; [exists x; split; [now left|exact F]|]. destruct (IH y E) as [z [I M]]. exists z. split; [now right|exact M].
  - destruct (IH y E) as [z [I M]]. exists z. split; [now right|exact M].
Qed.
Lemma collect_options_complete : forall A B (f : A -> option B) xs x y,
  In x xs -> f x = Some y -> In y (collect_options f xs).
Proof.
  intros A B f xs. induction xs as [|z xs IH]; intros x y E F; simpl in E; [contradiction|].
  simpl. destruct E as [<-|E]; [rewrite F; now left|]. destruct (f z); [right|]; eapply IH; eauto.
Qed.
Definition library_sites fuel module_ := collect_options library_site_of (enumerate fuel module_).
Theorem library_site_exact : forall fuel module_ s,
  In s (library_sites fuel module_) -> exists name effects validation dispatch,
  at_path (call_path s) module_ = Some (DRecord "VCall"
    [call_symbol s;name;DList (call_arguments s);effects;DSome (call_operation s);validation;dispatch;DNone;DBool false]).
Proof.
  intros fuel m s E. unfold library_sites in E. apply collect_options_sound in E as [o [I S]].
  pose proof (enumeration_sound _ _ _ I) as At. destruct o as [p d].
  unfold library_site_of in S. simpl in S,At.
  destruct (fields "VCall" d) as [fs|] eqn:F; [|discriminate].
  apply fields_exact in F. subst d.
  destruct fs as [|symbol [|name [|args [|effects [|op [|validation [|dispatch [|membership [|dependent [|extra rest]]]]]]]]]]; try discriminate;
    try solve [repeat match type of S with context[match ?v with _ => _ end] => destruct v; try discriminate S end].
  destruct args as [|arguments| | | | | |]; try discriminate.
  destruct op as [| | |operation| | | |]; try discriminate.
  destruct membership; try discriminate.
  destruct dependent as [| | | | | |flag|]; try discriminate.
  destruct flag; try discriminate.
  inversion S; subst. simpl. eauto 10.
Qed.
Definition matches_summary fuel s summary := match summary with
  | DRecord "OLibrary" [symbol;_;op;DList params;_;_;_] =>
    WireEquality.equal fuel symbol (call_symbol s) && WireEquality.equal fuel op (call_operation s) &&
    Nat.eqb (List.length params) (List.length (call_arguments s))
  | _ => false end.
Record bound_library := BoundLibrary { bound_site : library_site; bound_summary : datum }.
Definition bind_site fuel summaries site :=
  option_map (BoundLibrary site) (CompilationReplay.select (matches_summary fuel site) summaries).
Definition library_bindings fuel snapshot : option (list bound_library) :=
  m <- field "Compilation" WireField.Compilation.f_module snapshot ;; p <- field "Compilation" WireField.Compilation.program snapshot ;;
  ss <- CompilationCoverage.get_list "OProgram" WireField.OProgram.library p ;;
  let fix go sites := match sites with
    | [] => Some []
    | s::rest => b <- bind_site fuel ss s ;; bs <- go rest ;; Some (b::bs) end in
  go (library_sites fuel m).
Theorem bound_summary_exact : forall fuel summaries s b,
  bind_site fuel summaries s = Some b -> bound_site b = s /\
  In (bound_summary b) summaries /\ matches_summary fuel s (bound_summary b) = true.
Proof.
  intros fuel summaries s b E. unfold bind_site in E.
  destruct (CompilationReplay.select (matches_summary fuel s) summaries) as [d|] eqn:D; [|discriminate].
  inversion E; subst. simpl. apply CompilationReplay.select_sound in D. auto.
Qed.
Definition decode_summary fuel summary := match summary with
  | DRecord "OLibrary" [_;_;_;parameters;result;preconditions;postcondition] =>
    ps <- list_of (CompilationKernelDecode.decode_type fuel) parameters ;;
    r <- CompilationKernelDecode.decode_type fuel result ;;
    pre <- list_of (CompilationKernelDecode.decode_prop fuel) preconditions ;;
    post <- optional (CompilationKernelDecode.decode_prop fuel) postcondition ;;
    Some (ps,r,pre,post)
  | _ => None end.
Definition library_signature := (list ty * ty * list prop * option prop)%type.
Definition bound_signature fuel b : option library_signature := decode_summary fuel (bound_summary b).
Definition check_all_signatures fuel bs := forallb (fun b => match bound_signature fuel b with Some _ => true | None => false end) bs.
Theorem signatures_decoded : forall fuel bs b,
  check_all_signatures fuel bs = true -> In b bs -> exists sig_, bound_signature fuel b = Some sig_.
Proof.
  intros fuel bs b E I. unfold check_all_signatures in E. apply forallb_forall with (x:=b) in E; auto.
  destruct (bound_signature fuel b) eqn:S; [eauto|discriminate].
Qed.
(* Local model authority: each summary has a representation relation and
   an operation contract in the selected standard-library implementation.
   There is no rule turning a merely matched summary into a theorem. *)
Section LibraryMeaning.
Context (State Value : Type).
Variable invoke_library : library_site -> State -> option (State * Value).
Variable precondition : library_signature -> State -> Prop.
Variable postcondition : library_signature -> State -> State -> Value -> Prop.
Definition library_model_contract fuel (b : bound_library) :=
  forall signature before after value,
  bound_signature fuel b = Some signature -> precondition signature before ->
  invoke_library (bound_site b) before = Some (after,value) -> postcondition signature before after value.
Definition every_model_valid fuel bs := Forall (library_model_contract fuel) bs.
Theorem library_call_postcondition : forall fuel bs b signature before after value,
  every_model_valid fuel bs -> In b bs -> bound_signature fuel b = Some signature ->
  precondition signature before -> invoke_library (bound_site b) before = Some (after,value) ->
  postcondition signature before after value.
Proof.
  intros fuel bs b sig_ before after value V I S P E.
  unfold every_model_valid in V. apply Forall_forall with (x:=b) in V; eauto.
Qed.
Inductive library_run fuel (bs : list bound_library) : State -> list (library_signature * Value) -> State -> Prop :=
| LibraryStop : forall s, library_run fuel bs s [] s
| LibraryStep : forall b signature s t u value rest,
    In b bs -> bound_signature fuel b = Some signature -> precondition signature s ->
    invoke_library (bound_site b) s = Some (t,value) -> library_run fuel bs t rest u ->
    library_run fuel bs s ((signature,value)::rest) u.
Variable invariant : State -> Prop.
Hypothesis initial_model_invariant : forall signature s t value,
  invariant s -> postcondition signature s t value -> invariant t.
Theorem library_sequence_invariant : forall fuel bs s ev t,
  every_model_valid fuel bs -> invariant s -> library_run fuel bs s ev t -> invariant t.
Proof.
  intros fuel bs s ev t V I R. induction R; [exact I|]. apply IHR.
  eapply initial_model_invariant; [exact I|eapply library_call_postcondition; eauto].
Qed.
End LibraryMeaning.
End CompilationLibraryBindings.
