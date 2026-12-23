(* Independent byte-level rechecker for the actual source, runtime projection
   and canonical-lowering inventory. It does not derive a C++ program from a
   count of erased bytes. It consumes the exact source once, and compares
   every emitted byte. Proof-only spans may overlap, but lowerings may not
   overlap either those spans or each other. *)
From Stdlib Require Import List String Bool Arith NArith Lia.
From CppL Require Import RefinementWire RefinementWireEquality CompilationKernelDecode CompilationSnapshotSchema.
From CppL Require Import ErasureGrammar.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b)) (at level 100, a at next level, right associativity).
Module CompilationErasure.
Module WireField := CompilationSnapshotSchema.Field.
Definition byte := N.
Record span := Span { start : nat; size : nat }.
Definition finish s := start s + size s.
Definition contains s pos := (start s <=? pos) && (pos <? finish s).
Definition within bound s := (start s <=? bound) && (size s <=? bound - start s).
Definition overlap a b := (start a <? finish b) && (start b <? finish a) && (0 <? size a) && (0 <? size b).
Definition in_spans spans pos := existsb (fun s => contains s pos) spans.
Lemma contains_exact : forall s p, contains s p = true <-> start s <= p < finish s.
Proof. intros. unfold contains. rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt. reflexivity. Qed.
Lemma within_exact : forall n s, within n s = true <-> finish s <= n.
Proof. intros. unfold within,finish. rewrite andb_true_iff,!Nat.leb_le. lia. Qed.
Lemma overlap_exact : forall a b, overlap a b = true <-> exists p, contains a p = true /\ contains b p = true.
Proof.
  intros a b. unfold overlap. repeat rewrite andb_true_iff. repeat rewrite Nat.ltb_lt.
  split.
  - intros [[[A B] C] D]. exists (Nat.max (start a) (start b)). rewrite !contains_exact.
    unfold finish in *. lia.
  - intros [p [A B]]. apply contains_exact in A,B. unfold finish in *. lia.
Qed.
Lemma in_spans_exact : forall spans p, in_spans spans p = true <-> exists s, In s spans /\ contains s p = true.
Proof. intros. apply existsb_exists. Qed.
Definition erase_byte (erased directives : list span) pos b :=
  if in_spans erased pos && negb (in_spans directives pos) then
    if N.eqb b 10%N then b else 32%N else b.
Fixpoint erase_segment erased directives pos xs :=
  match xs with [] => [] | x::rest => erase_byte erased directives pos x :: erase_segment erased directives (S pos) rest end.
Lemma segment_length : forall es ds p xs, List.length (erase_segment es ds p xs) = List.length xs.
Proof. intros es ds p xs. revert p. induction xs; simpl; auto. Qed.
Lemma segment_append : forall es ds pos a b,
  erase_segment es ds pos (a++b) = erase_segment es ds pos a ++ erase_segment es ds (pos + List.length a) b.
Proof.
  intros es ds pos a. revert pos. induction a as [|x xs IH]; intros pos b; simpl.
  - now rewrite Nat.add_0_r.
  - rewrite IH, Nat.add_succ_r. reflexivity.
Qed.
Theorem segment_preserves_at : forall es ds pos xs i x,
  nth_error xs i = Some x -> in_spans es (pos+i) = false \/ in_spans ds (pos+i) = true ->
  nth_error (erase_segment es ds pos xs) i = Some x.
Proof.
  intros es ds pos xs. revert pos. induction xs as [|x xs IH]; intros pos [|i] y N H; simpl in N; try discriminate.
  - inversion N; subst x. simpl. unfold erase_byte. rewrite Nat.add_0_r in H.
    destruct H as [E|D]; [rewrite E|rewrite D, Bool.andb_false_r]; reflexivity.
  - simpl. apply IH; [exact N|]. replace (S pos+i) with (pos+S i) by lia. exact H.
Qed.
Theorem segment_erases_at : forall es ds pos xs i x,
  nth_error xs i = Some x -> in_spans es (pos+i) = true -> in_spans ds (pos+i) = false ->
  nth_error (erase_segment es ds pos xs) i = Some (if N.eqb x 10%N then x else 32%N).
Proof.
  intros es ds pos xs. revert pos. induction xs as [|x xs IH]; intros pos [|i] y N E D; simpl in N; try discriminate.
  - inversion N; subst x. simpl. unfold erase_byte. rewrite Nat.add_0_r in E,D. now rewrite E,D.
  - simpl. apply IH; [exact N| |]; replace (S pos+i) with (pos+S i) by lia; assumption.
Qed.
Definition line_count (xs : list byte) := List.length (filter (N.eqb 10%N) xs).
Lemma erased_byte_newline : forall es ds pos x, N.eqb 10%N (erase_byte es ds pos x) = N.eqb 10%N x.
Proof.
  intros. unfold erase_byte. destruct (in_spans es pos && negb (in_spans ds pos)); [|reflexivity].
  destruct (N.eqb x 10%N) eqn:E; [reflexivity|]. rewrite N.eqb_sym in E. rewrite E. reflexivity.
Qed.
Theorem segment_preserves_lines : forall es ds pos xs,
  line_count (erase_segment es ds pos xs) = line_count xs.
Proof.
  intros es ds pos xs. revert pos. unfold line_count. induction xs as [|x xs IH]; intro pos; [reflexivity|].
  cbn [erase_segment filter]. rewrite erased_byte_newline.
  destruct (N.eqb 10%N x); cbn [List.length]; rewrite IH; reflexivity.
Qed.
Record lowering := Lowering { replaced : span; replacement : list byte }.
Record plan := Plan { proof_spans : list span; directive_spans : list span; lowerings : list lowering }.
Fixpoint ordered_from pos xs := match xs with [] => true | s::rest => (pos <=? start s) && ordered_from (finish s) rest end.
Definition disjoint_from xs s := forallb (fun t => negb (overlap s t)) xs.
Definition plan_valid n p :=
  forallb (within n) (proof_spans p) && forallb (within n) (directive_spans p) &&
  ordered_from 0 (directive_spans p) && ordered_from 0 (map replaced (lowerings p)) &&
  forallb (fun l => within n (replaced l) && (0 <? size (replaced l)) &&
                   disjoint_from (proof_spans p) (replaced l)) (lowerings p).
Definition decode_span d : option span := match d with DRecord "ByteSpan" [a;b] =>
  x <- natural a ;; y <- natural b ;; Some (Span x y) | _ => None end.
Definition raw_bytes d := match d with DBytes xs => if forallb valid_byte xs then Some xs else None | _ => None end.
Definition decode_lowering d := match d with DRecord "RuntimeLowering" [s;text] =>
  p <- decode_span s ;; b <- raw_bytes text ;; Some (Lowering p b) | _ => None end.
Definition decode_plan d := match d with DRecord "ErasurePlan" [es;ds;ls] =>
  e <- list_of decode_span es ;; x <- list_of decode_span ds ;; l <- list_of decode_lowering ls ;;
  Some (Plan e x l) | _ => None end.
Definition byte_equal := WireEquality.equal_list N.eqb.
Definition rest_of_line_blank xs :=
  let fix scan xs := match xs with [] => true | x::rest =>
    if N.eqb x 10%N then true else
    existsb (N.eqb x) [32%N;9%N;13%N] && scan rest end in scan xs.
Fixpoint column_from (column : nat) (xs : list byte) :=
  match xs with [] => column | x::rest => column_from (if N.eqb x 10%N then 0 else S column) rest end.
Lemma column_append : forall c xs ys, column_from c (xs++ys) = column_from (column_from c xs) ys.
Proof. intros c xs. revert c. induction xs; intros c ys; simpl; auto. Qed.
Definition directives_within ds s := filter (overlap s) ds.
Definition original_chunk (xs : list byte) s := firstn (size s) (skipn (start s) xs).
(* SPEC: ERASE-017. A substring elsewhere, or a longer directive with this
   prefix, can change which declarations a pragma affects. Count from the
   start of the lowering, since its first line can change length. *)
Fixpoint line_start (lines : nat) (xs : list byte) : option (list byte) :=
  match lines, xs with
  | O, _ => Some xs
  | S n, x::rest => line_start (if N.eqb x 10%N then n else lines) rest
  | _, [] => None
  end.
Definition directive_at_line written emitted offset count :=
  let before := firstn offset written in
  let n := line_count before in
  (0 <? n) && (0 <? count) && (offset + count <? List.length written) &&
  Nat.eqb (column_from 0 before) 0 &&
  match line_start n emitted with
  | Some tail =>
    let line := firstn (S count) (skipn offset written) in
    N.eqb (last line 0%N) 10%N && byte_equal line (firstn (S count) tail)
  | None => false end.
Definition lowering_directives xs ds l :=
  forallb (fun d => (start (replaced l) <=? start d) &&
      directive_at_line (original_chunk xs (replaced l)) (replacement l)
        (start d - start (replaced l)) (size d))
    (directives_within ds (replaced l)).
Fixpoint transform es ds original (pos sc rc : nat) remaining ls : option (list byte) :=
  match ls with
  | [] => Some (erase_segment es ds pos remaining)
  | l::rest =>
      let s := replaced l in
      let gap := start s - pos in
      let prefix := firstn gap remaining in
      let written := firstn (size s) (skipn gap remaining) in
      let tail := skipn (gap + size s) remaining in
      let kept := erase_segment es ds pos prefix in
      let sc' := column_from sc (prefix ++ written) in
      let rc' := column_from rc (kept ++ replacement l) in
      if (pos <=? start s) && (gap + size s <=? List.length remaining) &&
         Nat.eqb (line_count written) (line_count (replacement l)) &&
         lowering_directives original ds l && (Nat.eqb sc' rc' || rest_of_line_blank tail) then
        after <- transform es ds original (finish s) sc' rc' tail rest ;;
        Some (kept ++ replacement l ++ after)
      else None
  end.
Definition render p source :=
  if plan_valid (List.length source) p then transform (proof_spans p) (directive_spans p) source 0 0 0 source (lowerings p)
  else None.
Definition check p source runtime := match render p source with
  | Some expected => byte_equal expected runtime && Nat.eqb (line_count source) (line_count runtime)
  | None => false end.
Theorem byte_equal_sound : forall a b, byte_equal a b = true -> a = b.
Proof.
  intros a b. apply WireEquality.equal_list_sound. intros x y E. now apply N.eqb_eq.
Qed.
Theorem check_exact : forall p source runtime,
  check p source runtime = true -> render p source = Some runtime /\ line_count source = line_count runtime /\
  plan_valid (List.length source) p = true.
Proof.
  intros p source runtime E. unfold check in E. destruct (render p source) as [expected|] eqn:R; [|discriminate].
  apply andb_true_iff in E as [B L]. apply byte_equal_sound in B. subst expected. apply Nat.eqb_eq in L.
  split; [reflexivity|]. split; [exact L|]. unfold render in R. destruct (plan_valid (List.length source) p); congruence.
Qed.
Theorem render_refuses_bad_plan : forall p xs, plan_valid (List.length xs) p = false -> render p xs = None.
Proof. intros. unfold render. now rewrite H. Qed.
Theorem render_no_lowerings : forall p xs,
  plan_valid (List.length xs) p = true -> lowerings p = [] -> render p xs = Some (erase_segment (proof_spans p) (directive_spans p) 0 xs).
Proof. intros. unfold render. rewrite H,H0. reflexivity. Qed.
Theorem no_lowering_keeps_runtime_byte : forall p source runtime i x,
  check p source runtime = true -> lowerings p = [] -> nth_error source i = Some x ->
  in_spans (proof_spans p) i = false \/ in_spans (directive_spans p) i = true -> nth_error runtime i = Some x.
Proof.
  intros p source runtime i x E N At Kept. apply check_exact in E as [R [_ V]].
  rewrite (render_no_lowerings p source V N) in R. inversion R; subst runtime.
  eapply segment_preserves_at; eauto.
Qed.
(* Verify the source grammar before accepting a proof mask. A standalone
   block is never a proof. Its start must be the exact end of a Law
   header without a semicolon, and every such header requires its body. *)
Definition syntax_bytes xs ds s :=
  erase_segment (directives_within ds s) [] (start s) (original_chunk xs s).
Definition role_of xs ds s := ErasureGrammar.classify (syntax_bytes xs ds s).
Definition preceding_word xs s := match start s with
  | 0 => false | S i => ErasureGrammar.word_char (nth i xs 32%N) end.
(* WORD-014. Whether `::` is the next token from [pos] on, past white space
   and directive lines. The word before it is then the first component of a
   C++ qualified name, `pure::inner g();`, and no C++L specifier. *)
Fixpoint scope_follows (ds : list span) pos (xs : list byte) :=
  match xs with
  | [] => false
  | x::rest =>
    if ErasureGrammar.space x || in_spans ds pos then scope_follows ds (S pos) rest
    else N.eqb x 58%N && match rest with y::_ => N.eqb y 58%N | [] => false end
  end.
Definition source_boundary xs ds es s :=
  match role_of xs ds s with
  | None => false
  | Some ErasureGrammar.EmptyRegion => Nat.eqb (size s) 0
  | Some ErasureGrammar.InlineBody => existsb (fun h => Nat.eqb (finish h) (start s) &&
      match role_of xs ds h with Some ErasureGrammar.InlineLaw => true | _ => false end) es
  | Some r =>
    negb (preceding_word xs s) &&
    match r with
    | ErasureGrammar.InlineLaw => existsb (fun b => Nat.eqb (finish s) (start b) &&
        match role_of xs ds b with Some ErasureGrammar.InlineBody => true | _ => false end) es
    | ErasureGrammar.Modifier => negb (ErasureGrammar.word_char (nth (finish s) xs 32%N)) &&
        negb (scope_follows ds (finish s) (skipn (finish s) xs))
    | ErasureGrammar.Contradiction => N.eqb (nth (finish s) xs 0%N) 59%N
    | _ => true end
  end.
Definition classified p xs :=
  forallb (source_boundary xs (directive_spans p) (proof_spans p)) (proof_spans p).
Definition checked_source p xs ys := check p xs ys && classified p xs.
Theorem classified_at : forall p xs ys i,
  checked_source p xs ys = true -> in_spans (proof_spans p) i = true ->
  exists s r, In s (proof_spans p) /\ contains s i = true /\
    role_of xs (directive_spans p) s = Some r /\ r <> ErasureGrammar.EmptyRegion /\
    source_boundary xs (directive_spans p) (proof_spans p) s = true.
Proof.
  intros p xs ys i E I. apply andb_true_iff in E as [_ A].
  apply in_spans_exact in I as [s [H C]]. unfold classified in A.
  apply forallb_forall with (x:=s) in A; [|exact H].
  pose proof A as B. unfold source_boundary in B.
  destruct (role_of xs (directive_spans p) s) as [r|] eqn:R in B; [|discriminate].
  exists s,r. repeat split; try assumption. intros ->. apply Nat.eqb_eq in B.
  apply contains_exact in C. unfold finish in C. lia.
Qed.
Theorem inline_body_bound : forall p xs s,
  classified p xs = true -> In s (proof_spans p) ->
  role_of xs (directive_spans p) s = Some ErasureGrammar.InlineBody ->
  exists h, In h (proof_spans p) /\ finish h = start s /\
    role_of xs (directive_spans p) h = Some ErasureGrammar.InlineLaw.
Proof.
  intros p xs s E I R. unfold classified in E.
  apply forallb_forall with (x:=s) in E; [|exact I]. unfold source_boundary in E. rewrite R in E.
  apply existsb_exists in E as [h [H T]]. apply andb_true_iff in T as [P Q]. apply Nat.eqb_eq in P.
  exists h. split; [assumption|]. split; [assumption|].
  destruct (role_of xs (directive_spans p) h) as [[]|]; first [reflexivity|discriminate].
Qed.
(* WORD-014. No checked plan erases a word that begins a C++ qualified name. *)
Theorem modifier_before_scope : forall p xs s,
  classified p xs = true -> In s (proof_spans p) ->
  role_of xs (directive_spans p) s = Some ErasureGrammar.Modifier ->
  scope_follows (directive_spans p) (finish s) (skipn (finish s) xs) = false.
Proof.
  intros p xs s E I R. unfold classified in E.
  apply forallb_forall with (x:=s) in E; [|exact I]. unfold source_boundary in E. rewrite R in E.
  apply andb_true_iff in E as [_ [_ F]%andb_true_iff]. now apply negb_true_iff.
Qed.
Definition check_snapshot snapshot :=
  match field "Compilation" WireField.Compilation.source snapshot, field "Compilation" WireField.Compilation.runtime snapshot, field "Compilation" WireField.Compilation.erasure_plan snapshot with
  | Some original,Some actual,Some metadata =>
    match raw_bytes original,raw_bytes actual,decode_plan metadata with
    | Some source,Some runtime,Some p => checked_source p source runtime | _,_,_ => false end
  | _,_,_ => false end.
Theorem checked_snapshot_bytes : forall snapshot,
  check_snapshot snapshot = true -> exists source runtime p,
  (exists d, field "Compilation" WireField.Compilation.source snapshot = Some d /\ raw_bytes d = Some source) /\
  (exists d, field "Compilation" WireField.Compilation.runtime snapshot = Some d /\ raw_bytes d = Some runtime) /\
  (exists d, field "Compilation" WireField.Compilation.erasure_plan snapshot = Some d /\ decode_plan d = Some p) /\ render p source = Some runtime.
Proof.
  intros snapshot E. unfold check_snapshot in E.
  destruct (field "Compilation" WireField.Compilation.source snapshot) as [a|] eqn:A; try discriminate.
  destruct (field "Compilation" WireField.Compilation.runtime snapshot) as [b|] eqn:B; try discriminate.
  destruct (field "Compilation" WireField.Compilation.erasure_plan snapshot) as [c|] eqn:C; try discriminate.
  destruct (raw_bytes a) as [xs|] eqn:X; try discriminate. destruct (raw_bytes b) as [ys|] eqn:Y; try discriminate.
  destruct (decode_plan c) as [p|] eqn:P; try discriminate.
  apply andb_true_iff in E as [E _]. apply check_exact in E as [R _].
  exists xs,ys,p. repeat split; eauto.
Qed.
End CompilationErasure.
