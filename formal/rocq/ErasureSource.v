(* SPEC: ERASE-001 to ERASE-005, ERASE-016 to ERASE-018.
   The pre-projection observation is a contextual syntax tree, not the
   recognizer's later erasure report. Ordinary C++ is the literal source
   between its leaves. There are no emitted bytes or edits in this input. *)
From Stdlib Require Import List String Bool Arith NArith Lia.
From CppL Require Import RefinementWire RefinementWireEquality ErasureGrammar
  CompilationErasure ErasureUnit.
Import ListNotations RefinementWire CompilationErasure ErasureUnit.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Notation "x <- a ;; b" := (bind a (fun x => b))
  (at level 100, a at next level, right associativity).
Module ErasureSource.
Module G := ErasureGrammar.

Inductive declaration :=
| TypeDecl (name indices base predicate : list byte) (dynamic : bool)
| Test (name : list byte)
| Family (name : list byte) (arity : nat)
| CaseStatement.

Inductive leaf :=
| Annotation (kind : G.role)
| Runtime (meaning : declaration).

Definition annotation tag written :=
  match G.classify written with
  | Some G.Law => if String.eqb tag "LawDeclaration" then Some G.Law else None
  | Some G.InlineLaw => if String.eqb tag "LawDeclaration" then Some G.InlineLaw else None
  | Some G.InlineBody => if String.eqb tag "LawBody" then Some G.InlineBody else None
  | Some G.ProofBody => if String.eqb tag "ProofDeclaration" then Some G.ProofBody else None
  | Some G.Modifier =>
    if (String.eqb tag "Verified" && G.matches written "verified") ||
       (String.eqb tag "Pure" && G.matches written "pure") ||
       ((String.eqb tag "UnsafeBlock" || String.eqb tag "UnsafeFunction") && G.matches written "unsafe")
    then Some G.Modifier else None
  | Some G.Contract => if String.eqb tag "Contract" || String.eqb tag "LoopSpecification"
                       then Some G.Contract else None
  | Some G.Ghost => if String.eqb tag "GhostDeclaration" then Some G.Ghost else None
  | _ => None end.

(* The source claim includes its semicolon, even for an unbraced if.
   Its evidence alone has no computational interpretation. *)
Definition evidence s := Span (start s) (Nat.pred (size s)).
Definition read_leaf xs ds d : option (span * leaf) :=
  match d with
  | DRecord "TypeDeclaration" [whole;name;indices;base;predicate;DBool dynamic] =>
    s <- decode_span whole ;; n <- raw_bytes name ;; i <- raw_bytes indices ;;
    b <- raw_bytes base ;; p <- raw_bytes predicate ;;
    if nonempty n && nonempty b && nonempty p && negb (dynamic && nonempty i)
    then Some (s,Runtime (TypeDecl n i b p dynamic)) else None
  | DRecord "Validation" [whole;name] =>
    s <- decode_span whole ;; n <- raw_bytes name ;;
    if nonempty n then Some (s,Runtime (Test n)) else None
  | DRecord "IndexedType" [whole;fields] =>
    s <- decode_span whole ;; ts <- tokens s fields ;;
    if covers xs ds s ts then
      open_at <- find (fun t => byte_equal (original_chunk xs t) (literal "<")) ts ;;
      n <- count_indices xs (filter (fun t => start open_at <? start t) ts) [] 0 0 false ;;
      name <- carrier_name xs ts n ;;
      Some (s,Runtime (Family name n))
    else None
  | DRecord "PathSplit" [whole] =>
    s <- decode_span whole ;;
    if G.split (syntax_bytes xs ds s) then Some (s,Runtime CaseStatement) else None
  | DRecord "PathClaim" [whole] =>
    s <- decode_span whole ;;
    match role_of xs ds (evidence s) with
    | Some G.Contradiction =>
      if (1 <? size s) && N.eqb (nth (finish (evidence s)) xs 0%N) 59%N
      then Some (s,Annotation G.Contradiction) else None
    | _ => None end
  | DRecord tag [whole] =>
    s <- decode_span whole ;; k <- annotation tag (syntax_bytes xs ds s) ;;
    Some (s,Annotation k)
  | _ => None end.

Record program := Program {
  text : list byte;
  directives : list span;
  syntax : list (span * leaf)
}.

Definition read_program path d :=
  match d with
  | DRecord "ErasureSource" [DNat 1%N;file;original;lines;tree] =>
    name <- raw_bytes file ;; xs <- raw_bytes original ;;
    ds <- list_of decode_span lines ;;
    if nonempty name && byte_equal name (encode_bytes path) &&
       ordered_from 0 ds && forallb (within (List.length xs)) ds then
      ns <- list_of (read_leaf xs ds) tree ;;
      let spans := map fst ns in
      if ordered_from 0 spans && forallb (fun s => (0 <? size s) && within (List.length xs) s) spans
      then Some (Program xs ds ns) else None
    else None
  | _ => None end.

Fixpoint annotations ns : list span :=
  match ns with
  | [] => []
  | (s,Annotation G.Contradiction)::rest => evidence s :: annotations rest
  | (s,Annotation _)::rest => s :: annotations rest
  | (_,Runtime _)::rest => annotations rest
  end.
Fixpoint declarations ns : list (span * declaration) :=
  match ns with
  | [] => []
  | (_,Annotation _)::rest => declarations rest
  | (s,Runtime d)::rest => (s,d)::declarations rest
  end.

Definition span_eq s t := Nat.eqb (start s) (start t) && Nat.eqb (size s) (size t).
Lemma span_eq_exact : forall s t, span_eq s t = true <-> s = t.
Proof.
  intros [a b] [c d]. unfold span_eq. cbn. rewrite andb_true_iff,!Nat.eqb_eq.
  split; [intros [-> ->]|intro E; inversion E]; auto.
Qed.

(* The native inventory groups annotations by owner. The syntax observation
   is in source order. Empty contracts consume no source byte. *)
Definition included xs ys :=
  forallb (fun s => Nat.eqb (size s) 0 || existsb (span_eq s) ys) xs.
Lemma included_at : forall xs ys i,
  included xs ys = true -> in_spans xs i = true -> in_spans ys i = true.
Proof.
  intros xs ys i I H. apply in_spans_exact in H as [s [A B]].
  unfold included in I. apply forallb_forall with (x:=s) in I; [|exact A].
  apply orb_true_iff in I as [E|E].
  - apply Nat.eqb_eq in E. apply contains_exact in B. unfold finish in B. lia.
  - apply existsb_exists in E as [t [T E]]. apply span_eq_exact in E. subst t.
    apply in_spans_exact. now exists s.
Qed.

Definition recipe_of (d : declaration) :=
  match d with
  | TypeDecl n i b p _ => Alias n i b p
  | Test n => Validate n
  | Family n a => Carrier n a
  | CaseStatement => Split end.
Definition recipe_dec : forall x y : recipe, {x=y}+{x<>y}.
Proof. decide equality; first [apply Nat.eq_dec|apply list_eq_dec,N.eq_dec]. Defined.
Definition corresponds rs (entry : span * declaration) (r : span * recipe) :=
  span_eq (fst entry) (fst r) &&
  (if recipe_dec (recipe_of (snd entry)) (snd r) then true else false) &&
  match snd entry with
  | TypeDecl name _ _ _ dynamic => Bool.eqb dynamic (needs_validator rs name)
  | _ => true end.
Fixpoint pair_declarations rs entries rest :=
  match entries,rest with
  | [],[] => true
  | e::es,r::more => corresponds rs e r && pair_declarations rs es more
  | _,_ => false end.

Definition matches_source u xs p rs :=
  let es := annotations (syntax u) in
  byte_equal (text u) xs && WireEquality.equal_list span_eq (directives u) (directive_spans p) &&
  included es (proof_spans p) && included (proof_spans p) es &&
  pair_declarations rs (declarations (syntax u)) rs.

(* Each input is mandatory. In particular a pair of mutually consistent
   substitutions in the later plan and output cannot change the program. *)
Definition check_program path source wire :=
  match read_program path source, decode_unit path wire with
  | Some u,Some (xs,ys,p,rs) => checked_source p xs ys && matches_source u xs p rs
  | _,_ => false end.

Theorem matching_source : forall u xs p rs,
  matches_source u xs p rs = true ->
  text u = xs /\ directives u = directive_spans p /\
  (forall i, in_spans (annotations (syntax u)) i = in_spans (proof_spans p) i) /\
  pair_declarations rs (declarations (syntax u)) rs = true.
Proof.
  intros u xs p rs E. unfold matches_source in E. repeat rewrite andb_true_iff in E.
  destruct E as [[[[A B] C] D] F]. apply byte_equal_sound in A.
  apply WireEquality.equal_list_sound in B; [|intros x y H; now apply span_eq_exact].
  split; [exact A|]. split; [exact B|]. split; [|exact F].
  intro i. pose proof (included_at _ _ i C) as Fwd. pose proof (included_at _ _ i D) as Back.
  destruct (in_spans _ i), (in_spans _ i); intuition discriminate.
Qed.

Theorem check_program_exact : forall path source wire u xs ys p rs,
  read_program path source = Some u -> decode_unit path wire = Some (xs,ys,p,rs) ->
  check_program path source wire = true ->
  check_unit path wire = true /\ matches_source u xs p rs = true.
Proof.
  intros path source wire u xs ys p rs A B E.
  unfold check_program in E. unfold check_unit. rewrite A,B in E. rewrite B. now apply andb_true_iff.
Qed.
End ErasureSource.
