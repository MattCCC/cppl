(* SPEC: ERASE-002, ERASE-005, ERASE-010, ERASE-017.
   Consequences for complete checked outputs, including lowerings. *)
From Stdlib Require Import String List Bool Arith NArith Lia.
From CppL Require Import RefinementWire RefinementWireEquality CompilationErasure ErasureUnit ErasureCorrespondence.
Import ListNotations CompilationErasure ErasureUnit ErasureCorrespondence.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module ErasurePreservation.

(* The layout checks can refuse an output. Once they pass, no source byte
   that was blanked can influence it, even through the choice of a gap. *)
Fixpoint splice pos (xs : list byte) ls :=
  match ls with
  | [] => xs
  | l::rest =>
    let s := replaced l in
    let gap := start s - pos in
    firstn gap xs ++ replacement l ++
      splice (finish s) (skipn (gap + size s) xs) rest
  end.

Lemma mask_prefix : forall es ds pos xs n,
  firstn n (erase_segment es ds pos xs) = erase_segment es ds pos (firstn n xs).
Proof.
  intros es ds pos xs. revert pos. induction xs as [|x xs IH]; intros pos [|n]; try reflexivity.
  cbn [firstn erase_segment]. now rewrite IH.
Qed.
Lemma mask_suffix : forall es ds pos xs n,
  skipn n (erase_segment es ds pos xs) = erase_segment es ds (pos+n) (skipn n xs).
Proof.
  intros es ds pos xs. revert pos. induction xs as [|x xs IH]; intros pos [|n]; try reflexivity.
  - now rewrite Nat.add_0_r.
  - cbn [skipn erase_segment]. rewrite IH, Nat.add_succ_r. reflexivity.
Qed.
Lemma transform_splice : forall es ds original ls pos sc rc xs ys,
  transform es ds original pos sc rc xs ls = Some ys ->
  ys = splice pos (erase_segment es ds pos xs) ls.
Proof.
  intros es ds original ls. induction ls as [|l ls IH]; intros pos sc rc xs ys E.
  - now inversion E.
  - cbn [transform] in E.
    destruct (_ && _ && _ && _ && _) eqn:G in E; [|discriminate].
    repeat rewrite andb_true_iff in G. destruct G as [[[[A _] _] _] _]. apply Nat.leb_le in A.
    unfold RefinementWire.bind in E.
    destruct (transform _ _ _ _ _ _ _ _) as [tail|] eqn:R in E; [|discriminate].
    inversion E; subst ys. cbn [splice]. rewrite mask_prefix, mask_suffix.
    replace (pos + (start (replaced l) - pos + size (replaced l))) with (finish (replaced l))
      by (unfold finish; lia).
    now rewrite (IH _ _ _ _ _ R).
Qed.
Lemma checked_splice : forall p xs ys,
  check p xs ys = true ->
  ys = splice 0 (erase_segment (proof_spans p) (directive_spans p) 0 xs) (lowerings p).
Proof.
  intros p xs ys E. apply check_exact in E as [R [_ V]].
  unfold render in R. rewrite V in R. eapply transform_splice; exact R.
Qed.

(* Equal layout, unchanged directives and runtime bytes, arbitrary non-LF
   changes to proof-only bytes. No restriction on replacement lengths. *)
Inductive proof_edits es ds : nat -> list byte -> list byte -> Prop :=
| EditsEnd : forall pos, proof_edits es ds pos [] []
| EditsByte : forall pos x y xs ys,
    (x = y \/ (in_spans es pos = true /\ in_spans ds pos = false /\
               N.eqb x 10%N = false /\ N.eqb y 10%N = false)) ->
    proof_edits es ds (S pos) xs ys -> proof_edits es ds pos (x::xs) (y::ys).

Theorem proof_noninterference : forall p xs xs' ys ys',
  proof_edits (proof_spans p) (directive_spans p) 0 xs xs' ->
  check p xs ys = true -> check p xs' ys' = true -> ys = ys'.
Proof.
  intros p xs xs' ys ys' Edits E E'.
  rewrite (checked_splice _ _ _ E), (checked_splice _ _ _ E'). f_equal.
  clear E E'. induction Edits as [pos|pos x y a b H _ IH]; [reflexivity|].
  cbn [erase_segment]. rewrite IH. destruct H as [->|[A [B [C D]]]]; [reflexivity|].
  unfold erase_byte. now rewrite A,B,C,D.
Qed.

Lemma emitted : forall es ds original pos sc rc xs ls ys,
  projects es ds original pos sc rc xs ls ys ->
  forall l, In l ls -> exists a b, ys = a ++ replacement l ++ b.
Proof.
  intros es ds original pos sc rc xs ls ys P. induction P as
    [|pos sc rc gap kept written l xs ls ys G A B C D F R IH]; intros other I.
  - contradiction.
  - destruct I as [<-|I].
    + now exists kept,ys.
    + destruct (IH _ I) as [a [b ->]]. exists (kept ++ replacement l ++ a),b.
      now rewrite !app_assoc.
Qed.

Definition occurs xs ys ds rs r :=
  exists text a b,
    lower xs ds rs r = Some (Lowering (fst r) text) /\ ys = a ++ text ++ b.

Lemma related_member {A B} (R : A -> B -> Prop) : forall as_ bs r,
  Forall2 R as_ bs -> In r as_ -> exists l, In l bs /\ R r l.
Proof.
  intros as_ bs r H. induction H as [|h l t ls H _ IH]; intro I.
  - contradiction.
  - destruct I as [<-|I]; [exists l; auto with datatypes|].
    destruct (IH I) as [k [K P]]. exists k. auto with datatypes.
Qed.

Lemma recipe_emitted : forall path d xs ys p rs r,
  check_unit path d = true -> decode_unit path d = Some (xs,ys,p,rs) -> In r rs ->
  occurs xs ys (directive_spans p) rs r.
Proof.
  intros path d xs ys p rs r E U I.
  apply unit_projection in E as [a [b [q [recipes [V [L [_ [_ P]]]]]]]].
  rewrite U in V. inversion V; subst a b q recipes.
  destruct (related_member _ _ _ _ L I) as [[s text] [A B]].
  destruct (emitted _ _ _ _ _ _ _ _ _ P _ A) as [pre [post Eq]].
  exists text,pre,post. split; [|exact Eq].
  rewrite B. unfold lower in B. destruct (snd r); repeat match type of B with
    | context [if ?c then _ else _] => destruct c
    end; inversion B; reflexivity.
Qed.

Definition selects name (r : span * recipe) :=
  match snd r with Alias n _ _ _ => byte_equal n name | _ => false end.

(* Both halves of a dynamic check occur in the very same output. The callee
   includes no argument expression. The argument remains in the runtime
   region, subject to checked_locations, or has its own checked lowering. *)
Theorem validation_preserved : forall path d xs ys p rs s name,
  check_unit path d = true -> decode_unit path d = Some (xs,ys,p,rs) ->
  In (s,Validate name) rs ->
  exists decl base predicate a b c e,
    filter (selects name) rs = [(decl,Alias name [] base predicate)] /\
    ys = a ++ place_text xs (directive_spans p) s (validator name) ++ b /\
    ys = c ++ place_text xs (directive_spans p) decl
      (literal "using " ++ name ++ literal " = " ++ base ++ literal ";" ++
       literal " [[maybe_unused]] static inline bool " ++ validator name ++
       literal "(" ++ base ++ literal " self) { return static_cast<bool>(" ++
       predicate ++ literal "); }") ++ e.
Proof.
  intros path d xs ys p rs s name E U I.
  destruct (recipe_emitted _ _ _ _ _ _ _ E U I) as [call [a [b [C Out]]]].
  cbn [lower fst snd] in C. destruct (has_validator rs name) eqn:H; [|discriminate].
  inversion C; subst call. unfold has_validator in H. fold (selects name) in H.
  destruct (filter (selects name) rs) as [|[decl recipe'] rest] eqn:F; [discriminate|].
  destruct recipe' as [n indices base pred| | |]; try discriminate.
  destruct indices,rest; try discriminate.
  assert (A : In (decl,Alias n [] base pred) rs /\ byte_equal n name = true).
  { change (In (decl,Alias n [] base pred) rs /\ selects name (decl,Alias n [] base pred) = true).
    apply filter_In. rewrite F. now left. }
  destruct A as [A B]. apply byte_equal_sound in B. subst n.
  destruct (recipe_emitted _ _ _ _ _ _ _ E U A) as [body [c [e [L Body]]]].
  assert (N : needs_validator rs name = true).
  { unfold needs_validator. apply existsb_exists. exists (s,Validate name). split; [assumption|].
    cbn [snd]. unfold byte_equal. clear. induction name as [|x more IH]; [reflexivity|].
    cbn [WireEquality.equal_list]. rewrite N.eqb_refl. exact IH. }
  cbn [lower fst snd] in L. unfold alias_text in L. rewrite N in L. inversion L; subst body.
  exists decl,base,pred,a,b,c,e. repeat split; assumption.
Qed.
End ErasurePreservation.
