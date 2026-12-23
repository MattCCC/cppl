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
| Test (name : list byte) (declared : nat)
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
  | DRecord "Validation" [whole;name;declared] =>
    s <- decode_span whole ;; n <- raw_bytes name ;; at_ <- natural declared ;;
    if nonempty n then Some (s,Runtime (Test n at_)) else None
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

(* What math mode put in place of one mathematical declaration: the
   declaration's bytes in the written unit and the C++L fragment standing
   for it. The fragment keeps no line break of its own; the declaration's
   line breaks follow it, so every later line keeps its number. *)
Record substitution := Substitution { site : span; fragment : list byte }.
Definition decode_substitution d :=
  match d with
  | DRecord "MathematicalDeclaration" [whole;bytes] =>
    s <- decode_span whole ;; f <- raw_bytes bytes ;; Some (Substitution s f)
  | _ => None end.
Definition blank_newline (x : byte) := if N.eqb x 10%N then 32%N else x.
Definition placed w m :=
  match fragment m with [] => [32%N] | _ => map blank_newline (fragment m) end ++
  repeat 10%N (line_count (original_chunk w (site m))).
(* The observed program is computed from the written unit. Each
   substitution is in source order and lies inside the written bytes. The
   second result is the place of each fragment in the program. *)
Fixpoint substitute_from (w : list byte) pos out ms : option (list byte * list span) :=
  match ms with
  | [] => Some (skipn pos w,[])
  | m::rest =>
    let s := site m in
    let gap := firstn (start s - pos) (skipn pos w) in
    let put := placed w m in
    let here := out + List.length gap in
    if (pos <=? start s) && (0 <? size s) && within (List.length w) s then
      r <- substitute_from w (finish s) (here + List.length put) rest ;;
      Some (gap ++ put ++ fst r,Span here (List.length put) :: snd r)
    else None
  end.
Definition substitute w ms := substitute_from w 0 0 ms.

Record program := Program {
  text : list byte;
  directives : list span;
  syntax : list (span * leaf);
  written : list byte;
  substitutions : list substitution
}.

(* The written unit and what math mode replaced in it, not the program
   after that replacement alone. Version 3 records the declaration of each
   runtime test. Earlier versions are refused. *)
Definition read_program path d :=
  match d with
  | DRecord "ErasureSource" [DNat 3%N;file;original;replacements;lines;tree] =>
    name <- raw_bytes file ;; w <- raw_bytes original ;;
    ms <- list_of decode_substitution replacements ;;
    out <- substitute w ms ;;
    let xs := fst out in
    ds <- list_of decode_span lines ;;
    if nonempty name && byte_equal name (encode_bytes path) &&
       ordered_from 0 ds && forallb (within (List.length xs)) ds then
      ns <- list_of (read_leaf xs ds) tree ;;
      let spans := map fst ns in
      if ordered_from 0 spans && forallb (fun s => (0 <? size s) && within (List.length xs) s) spans
      then Some (Program xs ds ns w ms) else None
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
  | Test n at_ => Validate n at_
  | Family n a => Carrier n a
  | CaseStatement => Split end.
Definition recipe_dec : forall x y : recipe, {x=y}+{x<>y}.
Proof. decide equality; first [apply Nat.eq_dec|apply list_eq_dec,N.eq_dec]. Defined.
Definition corresponds rs (entry : span * declaration) (r : span * recipe) :=
  span_eq (fst entry) (fst r) &&
  (if recipe_dec (recipe_of (snd entry)) (snd r) then true else false) &&
  match snd entry with
  | TypeDecl _ _ _ _ dynamic => Bool.eqb dynamic (needs_validator rs (start (fst entry)))
  | _ => true end.
Fixpoint pair_declarations rs entries rest :=
  match entries,rest with
  | [],[] => true
  | e::es,r::more => corresponds rs e r && pair_declarations rs es more
  | _,_ => false end.

(* GRAMMAR 3.1. Math mode replaces only a whole mathematical declaration:
   it starts at a word boundary and holds no directive line. *)
Definition whole_declaration w m :=
  let s := site m in
  let chunk := original_chunk w s in
  match G.mathematical chunk with Some G.Mathematical => true | _ => false end &&
  negb (preceding_word w s) && negb (existsb (N.eqb 35%N) chunk).
(* A fragment is erased: every byte of it that is not a space lies in a
   proof span, no proof span crosses its boundary, no Law of a fragment
   takes the ordinary C++ right after it as its body, and no directive
   meets it. *)
Definition body_after (xs : list byte) p s e :=
  Nat.eqb (start e) (finish s) &&
  match role_of xs (directive_spans p) e with Some G.InlineBody => true | _ => false end.
Definition fragment_erased (xs : list byte) p s :=
  disjoint_from (directive_spans p) s &&
  forallb (fun e => (negb (overlap s e) || (start s <=? start e) && (finish e <=? finish s)) &&
                    negb (body_after xs p s e)) (proof_spans p) &&
  forallb (fun i => G.space (nth i xs 32%N) || in_spans (proof_spans p) i) (seq (start s) (size s)).
Definition mathematics u p :=
  match substitute (written u) (substitutions u) with
  | Some (xs,fs) =>
    byte_equal xs (text u) && forallb (whole_declaration (written u)) (substitutions u) &&
    forallb (fragment_erased xs p) fs
  | None => false end.

Definition matches_source u xs p rs :=
  let es := annotations (syntax u) in
  byte_equal (text u) xs && WireEquality.equal_list span_eq (directives u) (directive_spans p) &&
  included es (proof_spans p) && included (proof_spans p) es &&
  pair_declarations rs (declarations (syntax u)) rs && mathematics u p.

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
  destruct E as [[[[[A B] C] D] F] _]. apply byte_equal_sound in A.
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

(* Reduce each site to its line breaks and keep every other byte: the
   text both sides of a substitution agree on. The list starts at [base]. *)
Fixpoint collapse (xs : list byte) (base : nat) (regions : list span) : list byte :=
  match regions with
  | [] => xs
  | s::rest =>
    let gap := start s - base in
    firstn gap xs ++ filter (N.eqb 10%N) (firstn (size s) (skipn gap xs)) ++
    collapse (skipn (gap + size s) xs) (finish s) rest
  end.

Lemma firstn_prefix : forall (a b : list byte), firstn (List.length a) (a ++ b) = a.
Proof. induction a as [|x a IH]; intro b; cbn; [reflexivity|]. now rewrite IH. Qed.
Lemma skipn_prefix : forall (a b : list byte) n, skipn (List.length a + n) (a ++ b) = skipn n b.
Proof. induction a as [|x a IH]; intros b n; cbn; [reflexivity|]. apply IH. Qed.
Lemma skipn_whole : forall (a b : list byte), skipn (List.length a) (a ++ b) = b.
Proof. induction a as [|x a IH]; intro b; cbn; [reflexivity|]. apply IH. Qed.
Lemma skipn_twice : forall (xs : list byte) a b, skipn a (skipn b xs) = skipn (a + b) xs.
Proof.
  intros xs a b. revert xs. induction b as [|b IH]; intro xs.
  - now rewrite Nat.add_0_r.
  - destruct xs as [|x xs]; cbn.
    + now destruct (a + S b), a.
    + rewrite Nat.add_succ_r. apply IH.
Qed.
Lemma newlines_exact : forall xs, filter (N.eqb 10%N) xs = repeat 10%N (line_count xs).
Proof.
  unfold line_count. induction xs as [|x xs IH]; [reflexivity|]. cbn [filter].
  destruct (N.eqb 10%N x) eqn:E; [|exact IH].
  apply N.eqb_eq in E. subst x. cbn [List.length repeat]. f_equal. exact IH.
Qed.
Lemma blank_lines : forall f, filter (N.eqb 10%N) (map blank_newline f) = [].
Proof.
  induction f as [|x f IH]; [reflexivity|]. cbn [map filter]. unfold blank_newline.
  destruct (N.eqb x 10%N) eqn:E; [exact IH|]. rewrite N.eqb_sym,E. exact IH.
Qed.
Lemma repeated_lines : forall n, filter (N.eqb 10%N) (repeat 10%N n) = repeat 10%N n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat filter]. rewrite IH. reflexivity. Qed.
(* A fragment brings no line break of its own. *)
Lemma placed_lines : forall w m,
  filter (N.eqb 10%N) (placed w m) = filter (N.eqb 10%N) (original_chunk w (site m)).
Proof.
  intros w m. unfold placed. rewrite filter_app,repeated_lines,(newlines_exact (original_chunk w (site m))).
  destruct (fragment m); [reflexivity|]. now rewrite blank_lines.
Qed.

(* The program and the written unit agree outside the replaced
   declarations and the fragments, byte for byte and line for line. *)
Theorem substitute_collapse : forall w ms pos out ys fs,
  substitute_from w pos out ms = Some (ys,fs) ->
  collapse ys out fs = collapse (skipn pos w) pos (map site ms).
Proof.
  intros w ms. induction ms as [|m ms IH]; intros pos out ys fs H; cbn [substitute_from] in H.
  - inversion H. reflexivity.
  - lazymatch type of H with
    | (if ?c then _ else _) = _ => destruct c eqn:C; [|discriminate]
    end.
    apply andb_true_iff in C as [[P _]%andb_true_iff _]. apply Nat.leb_le in P.
    lazymatch type of H with
    | bind ?a _ = _ => destruct a as [[t gs]|] eqn:R; [|discriminate]
    end.
    cbn [bind fst snd] in H. inversion H; subst ys fs. clear H.
    apply IH in R. cbn [collapse map]. unfold finish in R |- *. cbn [start size].
    set (gap := firstn (start (site m) - pos) (skipn pos w)) in *.
    replace (out + List.length gap - out) with (List.length gap) by lia.
    rewrite firstn_prefix,skipn_whole,firstn_prefix,skipn_prefix,skipn_whole,placed_lines,R.
    rewrite !skipn_twice. unfold original_chunk.
    replace (start (site m) - pos + pos) with (start (site m)) by lia.
    replace (start (site m) - pos + size (site m) + pos) with (start (site m) + size (site m)) by lia.
    reflexivity.
Qed.

(* The observed program is the written unit with each recorded site
   replaced. Each site is a whole mathematical declaration, and each
   fragment put in its place is erased by the checked plan. *)
Theorem matching_mathematics : forall u xs p rs,
  matches_source u xs p rs = true ->
  exists fs, substitute (written u) (substitutions u) = Some (xs,fs) /\
    collapse xs 0 fs = collapse (written u) 0 (map site (substitutions u)) /\
    (forall m, In m (substitutions u) ->
       G.mathematical (original_chunk (written u) (site m)) = Some G.Mathematical /\
       preceding_word (written u) (site m) = false) /\
    (forall s, In s fs ->
       (forall e, In e (proof_spans p) ->
          (overlap s e = true -> start s <= start e /\ finish e <= finish s) /\ body_after xs p s e = false) /\
       forall i, contains s i = true -> G.space (nth i xs 32%N) = false ->
         in_spans (proof_spans p) i = true /\ in_spans (directive_spans p) i = false).
Proof.
  intros u xs p rs E. unfold matches_source in E. repeat rewrite andb_true_iff in E.
  destruct E as [[[[[A _] _] _] _] M]. apply byte_equal_sound in A.
  unfold mathematics in M. destruct (substitute (written u) (substitutions u)) as [[ys fs]|] eqn:S; [|discriminate].
  apply andb_true_iff in M as [[Y W]%andb_true_iff F]. apply byte_equal_sound in Y. subst ys xs.
  exists fs. split; [reflexivity|]. split.
  { pose proof (substitute_collapse _ _ _ _ _ _ S) as L. exact L. }
  split.
  - intros m I. apply forallb_forall with (x:=m) in W; [|exact I].
    unfold whole_declaration in W. apply andb_true_iff in W as [[K B]%andb_true_iff _].
    split; [|now apply negb_true_iff in B].
    destruct (G.mathematical _) as [[]|]; first [reflexivity|discriminate].
  - intros s I. apply forallb_forall with (x:=s) in F; [|exact I].
    unfold fragment_erased in F. apply andb_true_iff in F as [[D O]%andb_true_iff T]. split.
    + intros e J. apply forallb_forall with (x:=e) in O; [|exact J]. cbv beta in O.
      apply andb_true_iff in O as [O B]. split; [|now apply negb_true_iff in B].
      intro V. rewrite V in O. cbn in O. apply andb_true_iff in O as [O1 O2].
      apply Nat.leb_le in O1. apply Nat.leb_le in O2. lia.
    + intros i C Sp. apply contains_exact in C as C'.
      apply forallb_forall with (x:=i) in T; [|apply in_seq; unfold finish in C'; lia].
      cbv beta in T. unfold byte in T, Sp. rewrite Sp in T. cbn in T. split; [exact T|].
      destruct (in_spans (directive_spans p) i) eqn:Dir; [|reflexivity].
      apply in_spans_exact in Dir as [d [Id Cd]].
      unfold disjoint_from in D. apply forallb_forall with (x:=d) in D; [|exact Id].
      assert (Ov : overlap s d = true) by (apply overlap_exact; exists i; now rewrite C,Cd).
      now rewrite Ov in D.
Qed.

(* ERASE-005 for a unit that writes mathematics. The erasure certification
   starts from the text the user wrote: the checked program is that text
   with each whole mathematical declaration replaced by a fragment, equal to
   it outside those sites, and the certified runtime unit is that program
   with every specification construct erased, the fragments among them. *)
Theorem written_unit_erasure : forall path source wire,
  check_program path source wire = true ->
  exists u xs ys p rs fs,
    read_program path source = Some u /\ decode_unit path wire = Some (xs,ys,p,rs) /\
    text u = xs /\ render p xs = Some ys /\ classified p xs = true /\
    substitute (written u) (substitutions u) = Some (xs,fs) /\
    collapse xs 0 fs = collapse (written u) 0 (map site (substitutions u)) /\
    (forall m, In m (substitutions u) ->
       G.mathematical (original_chunk (written u) (site m)) = Some G.Mathematical /\
       preceding_word (written u) (site m) = false) /\
    (forall s, In s fs ->
       (forall e, In e (proof_spans p) ->
          (overlap s e = true -> start s <= start e /\ finish e <= finish s) /\ body_after xs p s e = false) /\
       forall i, contains s i = true -> G.space (nth i xs 32%N) = false ->
         in_spans (proof_spans p) i = true /\ in_spans (directive_spans p) i = false).
Proof.
  intros path source wire E. pose proof E as H. unfold check_program in E.
  destruct (read_program path source) as [u|] eqn:U; [|discriminate].
  destruct (decode_unit path wire) as [[[[xs ys] p] rs]|] eqn:W; [|discriminate].
  apply andb_true_iff in E as [C M].
  unfold checked_source in C. apply andb_true_iff in C as [K L]. apply check_exact in K as [R _].
  destruct (matching_source _ _ _ _ M) as [X _].
  destruct (matching_mathematics _ _ _ _ M) as [fs [S [Q [D F]]]].
  exists u,xs,ys,p,rs,fs. split; [reflexivity|]. split; [reflexivity|].
  split; [exact X|]. split; [exact R|]. split; [exact L|].
  split; [exact S|]. split; [exact Q|]. split; [exact D|]. exact F.
Qed.
End ErasureSource.
