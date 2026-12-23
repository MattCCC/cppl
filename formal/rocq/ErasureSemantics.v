(* SPEC: ERASE-002 to ERASE-007, ERASE-010 to ERASE-012, ERASE-016 to ERASE-018.
   Interpret an elaborated translation unit in an arbitrary ordinary C++
   context. The input state may retain the entire translation and the
   observation relation may involve all units at once. In particular there
   is no assumption of compositional name lookup, purity, determinism,
   normal termination, or absence of observable effects. *)
From Stdlib Require Import List String Bool Arith NArith Lia.
From CppL Require Import RefinementWire CompilationErasure ErasureUnit
  ErasureSource ErasureCorrespondence ErasurePreservation ErasureLayout.
Import ListNotations CompilationErasure ErasureUnit ErasureSource ErasurePreservation ErasureCorrespondence
  ErasureLayout.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module ErasureSemantics.

(* Runtime meanings of source declarations. The frontend resolves the
   family, its arguments and which predicates have runtime users before
   projection. In particular whether to provide the predicate is a source
   property. A later omission of ALL its calls cannot change it. *)
Definition declaration_text original ds s d :=
  match d with
  | TypeDecl name indices base predicate dynamic =>
    place_text original ds s (
      (match indices with [] => [] | _ => literal "template <" ++ indices ++ literal "> " end) ++
      literal "using " ++ name ++ literal " = " ++ base ++ literal ";" ++
      if dynamic then
        literal " [[maybe_unused]] static inline bool __cppl_v_" ++ name ++
        literal "(" ++ base ++ literal " self) { return static_cast<bool>(" ++
        predicate ++ literal "); }"
      else [])
  | Test name _ => place_text original ds s (literal "__cppl_v_" ++ name)
  | Family name arity =>
    place_text original ds s (name ++ literal "<0" ++
      List.concat (repeat (literal ", 0") (Nat.pred arity)) ++ literal ">")
  | CaseStatement =>
    erase_segment [s] ds (start s) (removelast (original_chunk original s)) ++ [59%N]
  end.

(* The mathematical erasure function is total on source programs. No
   bounds of the wire format or replay result enter its definition. *)
Definition replacement_at original ds (e : span * declaration) :=
  Lowering (fst e) (declaration_text original ds (fst e) (snd e)).
Definition erase u :=
  splice 0 (erase_segment (annotations (syntax u)) (directives u) 0 (text u))
    (map (replacement_at (text u) (directives u)) (declarations (syntax u))).

(* Feed one ordinary C++ byte to a consumer. This interface can buffer
   everything up to end of input. Annotation text contributes layout and
   directives only. Runtime declarations are interpreted at their own
   sites, without moving the argument of a validation or its side effects. *)
Section Input.
Context {State : Type} (step : State -> byte -> State).
Definition feed (st : State) (xs : list byte) := fold_left step xs st.
Fixpoint interpret original ds pos st xs entries :=
  match entries with
  | [] => feed st xs
  | (s,d)::rest =>
    let gap := start s - pos in
    let before := feed st (firstn gap xs) in
    let after := feed before (declaration_text original ds s d) in
    interpret original ds (finish s) after (skipn (gap + size s) xs) rest
  end.
Definition source_input u st :=
  interpret (text u) (directives u) 0 st (read_syntax (directives u) 0 (text u) (syntax u))
    (declarations (syntax u)).

(* No equation between source and target observations is a premise. The
   only link to the lowering implementation is a checked recipe at the
   corresponding syntax leaf. *)
Lemma declaration_input : forall xs ds rs s d r l,
  corresponds rs (s,d) r = true -> lower xs ds rs r = Some l ->
  replaced l = s /\ replacement l = declaration_text xs ds s d.
Proof.
  intros xs ds rs s d [t a] l E L. unfold corresponds in E.
  cbn [fst snd] in E. repeat rewrite andb_true_iff in E. destruct E as [[A B] D].
  apply span_eq_exact in A. subst t.
  destruct (recipe_dec (recipe_of d) a) as [Eq|Eq]; [subst a|discriminate].
  destruct d as [n i b p dynamic|n at_|n arity|]; cbn [lower recipe_of fst snd] in L.
  - apply Bool.eqb_prop in D. cbn [fst] in D. inversion L; subst l. split; [reflexivity|].
    cbn [replacement declaration_text]. unfold alias_text,validator.
    rewrite D. destruct i; repeat rewrite app_assoc; reflexivity.
  - destruct (has_validator rs n at_); [|discriminate].
    inversion L; subst l. split; reflexivity.
  - inversion L; subst l. split; reflexivity.
  - destruct (_ && _ && _) in L; [|discriminate].
    inversion L; subst l. split; reflexivity.
Qed.

Lemma interpret_splice : forall original ds entries pos xs st,
  interpret original ds pos st xs entries =
  feed st (splice pos xs (map (replacement_at original ds) entries)).
Proof.
  intros original ds entries. induction entries as [|[s d] rest IH]; intros pos xs st.
  - reflexivity.
  - cbn [interpret map splice replacement_at fst snd replaced replacement].
    rewrite IH.
    unfold feed. now rewrite !fold_left_app.
Qed.

Theorem language_erasure : forall u, ordered_syntax u ->
  forall st, source_input u st = feed st (erase u).
Proof.
  intros u Order st. unfold source_input. rewrite syntax_layout by exact Order.
  apply interpret_splice.
Qed.

Lemma exact_declarations : forall xs ds rs remaining ls,
  Forall2 (fun r l => lower xs ds rs r = Some l) remaining ls ->
  forall entries, pair_declarations rs entries remaining = true ->
    map (replacement_at xs ds) entries = ls.
Proof.
  intros xs ds rs remaining ls L.
  induction L as [|r l more ls Head Tail IH]; intros [|[s d] rest] P; try discriminate P.
  - reflexivity.
  - cbn [pair_declarations] in P. apply andb_true_iff in P as [C P].
    destruct (declaration_input _ _ _ _ _ _ _ C Head) as [S R].
    cbn [map]. rewrite (IH _ P). f_equal. destruct l as [t bs].
    cbn [replaced replacement] in *. now subst.
Qed.

Lemma same_mask : forall es masks ds,
  (forall i, in_spans es i = in_spans masks i) ->
  forall xs pos, erase_segment es ds pos xs = erase_segment masks ds pos xs.
Proof.
  intros es masks ds M xs. induction xs as [|x xs IH]; intro pos; [reflexivity|].
  cbn [erase_segment]. rewrite IH. unfold erase_byte. now rewrite M.
Qed.

(* This is the general erasure theorem for the supported source syntax.
   Source evaluation takes only the pre-projection program. The target
   interpreter takes only the bytes selected for ordinary C++ compilation. *)
Theorem erasure_correct : forall path source wire,
  check_program path source wire = true ->
  exists u xs ys p rs,
    read_program path source = Some u /\ decode_unit path wire = Some (xs,ys,p,rs) /\
    text u = xs /\ check_unit path wire = true /\
    ordered_syntax u /\ erase u = ys /\
    forall st, source_input u st = feed st ys.
Proof.
  intros path source wire E. pose proof E as H. unfold check_program in E.
  destruct (read_program path source) as [u|] eqn:U; [|discriminate].
  destruct (decode_unit path wire) as [[[[xs ys] p] rs]|] eqn:W; [|discriminate].
  destruct (check_program_exact _ _ _ _ _ _ _ _ U W H) as [Check Match].
  destruct (matching_source _ _ _ _ Match) as [X [D [M P]]].
  exists u,xs,ys,p,rs. split; [reflexivity|]. split; [reflexivity|].
  split; [exact X|]. split; [exact Check|].
  apply unit_projection in Check as [a [b [q [recs [V [L _]]]]]].
  rewrite W in V. inversion V; subst a b q recs.
  pose proof (read_program_order _ _ _ U) as Order.
  assert (Output : erase u = ys).
  { apply andb_true_iff in E as [E _]. apply andb_true_iff in E as [E _].
    unfold erase. rewrite X,D, (same_mask _ _ _ M), (exact_declarations _ _ _ _ _ L _ P).
    symmetry. now apply checked_splice. }
  split; [exact Order|]. split; [exact Output|].
  intro st. now rewrite language_erasure by exact Order; rewrite Output.
Qed.
End Input.

(* Instantiate the consumer at lossless buffering. Quantify over arbitrary
   relations on the complete ordered, named translation units. An observation
   can be a finite or infinite trace, termination kind, lifetime history,
   exceptional exit, refusal, ABI observation, or a combination of them. *)
Definition buffer (acc : list byte) (x : byte) := x :: acc.
Definition unit_input u := rev (source_input buffer u []).
Lemma buffer_exact : forall xs, rev (feed buffer [] xs) = xs.
Proof.
  assert (E : forall xs st, feed buffer st xs = rev xs ++ st).
  { induction xs as [|x xs IH]; intros st; [reflexivity|].
    change (feed buffer (x::st) xs = (rev xs ++ [x]) ++ st).
    rewrite IH, <- app_assoc. reflexivity. }
  intro xs. rewrite E,app_nil_r,rev_involutive. reflexivity.
Qed.

(* The language statement has no protocol premise. In particular it applies
   to arbitrarily large programs and to units with no proof obligations.
   One shared C++ interpretation sees the complete program at once. *)
Definition source_file (u : string * program) := (fst u,unit_input (snd u)).
Definition erased_file (u : string * program) := (fst u,erase (snd u)).
Theorem runtime_erasure : forall (Observation : Type)
    (cpp : list (string * list byte) -> Observation -> Prop) units,
  Forall (fun u => ordered_syntax (snd u)) units ->
  forall observation,
    cpp (map source_file units) observation <-> cpp (map erased_file units) observation.
Proof.
  intros Observation cpp units Order obs.
  assert (E : map source_file units = map erased_file units).
  { induction Order as [|[path u] rest H _ IH]; [reflexivity|].
    cbn [map]. rewrite IH. unfold source_file at 1. unfold unit_input.
    rewrite language_erasure by exact H. now rewrite buffer_exact. }
  now rewrite E.
Qed.

Definition capture := (string * RefinementWire.datum * RefinementWire.datum)%type.
Definition accepted (c : capture) :=
  let '(path,source,wire) := c in check_program path source wire.
Definition before (c : capture) :=
  let '(path,source,_) := c in
  option_map (fun u => (path,unit_input u)) (read_program path source).
Definition after (c : capture) :=
  let '(path,_,wire) := c in
  match decode_unit path wire with
  | Some (_,ys,_,_) => Some (path,ys)
  | None => None end.

Fixpoint collect {T : Type} (read : capture -> option T) units :=
  match units with
  | [] => Some []
  | u::more =>
    match read u,collect read more with
    | Some x,Some xs => Some (x::xs)
    | _,_ => None end
  end.

Theorem program_inputs : forall units,
  forallb accepted units = true ->
  exists inputs, collect before units = Some inputs /\
                 collect after units = Some inputs.
Proof.
  induction units as [|[[path source] wire] units IH]; intro E.
  - now exists [].
  - apply andb_true_iff in E as [A B]. destruct (IH B) as [inputs [I J]].
    destruct (erasure_correct buffer path source wire A)
      as [u [xs [ys [p [rs [U [W [_ [_ [_ [_ R]]]]]]]]]]].
    exists ((path,ys)::inputs).
    cbn [collect before after]. rewrite U,W,I,J. cbn [option_map].
    unfold unit_input. rewrite R,buffer_exact. auto.
Qed.

Definition semantics {Observation : Type}
    (cpp : list (string * list byte) -> Observation -> Prop) read units observation :=
  exists inputs, collect read units = Some inputs /\ cpp inputs observation.

Theorem observable_erasure : forall (Observation : Type)
    (cpp : list (string * list byte) -> Observation -> Prop) units,
  forallb accepted units = true ->
  forall observation, semantics cpp before units observation <-> semantics cpp after units observation.
Proof.
  intros Observation cpp units E obs.
  destruct (program_inputs units E) as [inputs [A B]].
  unfold semantics. rewrite A,B. reflexivity.
Qed.
End ErasureSemantics.
