(* C++L 1.2.0: dependent family application and arbitrary refinement laws.
   No runtime object is added by checking a proof; proof terms remain in Prop. *)
From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Section DependentFamily.
Context {Index : Type}.
Variable Family : Index -> Type.
Definition application (index : Index) : Type := Family index.
Definition packed : Type := {index : Index & Family index}.
Definition pack (index : Index) (value : Family index) : packed :=
  existT Family index value.
Definition tag (entry : packed) : Index := projT1 entry.
Theorem dependent_application_beta : forall index (value : Family index),
    tag (pack index value) = index.
Proof. reflexivity. Qed.
End DependentFamily.

Section ArbitraryRefinement.
Context {A : Type}.
Variable P : A -> Prop.
Definition refined : Type := {x : A | P x}.
Definition erase (r : refined) : A := proj1_sig r.
Definition introduce (x : A) (proof : P x) : refined := exist P x proof.
Theorem admission_requires_proof : forall x proof,
    P (erase (introduce x proof)).
Proof. intros. exact proof. Qed.
Theorem admission_has_no_runtime_transformation : forall x proof,
    erase (introduce x proof) = x.
Proof. reflexivity. Qed.
Theorem elimination_supplies_predicate : forall r,
    P (erase r).
Proof. intros [x PX]. exact PX. Qed.
End ArbitraryRefinement.

Section RefinementTransport.
Context {A B : Type}.
Variables P : A -> Prop.
Variable Q : B -> Prop.
Variable transform : A -> B.
Variable proof_transfer : forall x, P x -> Q (transform x).
Definition map_refined (input : {x : A | P x}) : {x : B | Q x} :=
  match input with
  | exist _ value evidence => exist Q (transform value) (proof_transfer value evidence)
  end.
Theorem map_refinement_erases : forall input,
    proj1_sig (map_refined input) = transform (proj1_sig input).
Proof. intros [value evidence]. reflexivity. Qed.
End RefinementTransport.

Section DecidableAdmission.
Context {A : Type}.
Variable P : A -> Prop.
Variable decide : forall value, {P value} + {~ P value}.
Definition checked_refine (value : A) : option {x : A | P x} :=
  match decide value with
  | left proof => Some (exist P value proof)
  | right _ => None
  end.
Theorem successful_refinement_sound : forall value result,
    checked_refine value = Some result ->
    P (proj1_sig result) /\ proj1_sig result = value.
Proof.
  intros value result H. unfold checked_refine in H.
  destruct (decide value) as [Proof|Refusal]; [|discriminate].
  inversion H; subst. simpl. auto.
Qed.
Theorem failed_refinement_has_no_proof : forall value,
    checked_refine value = None -> ~ P value.
Proof.
  intros value H. unfold checked_refine in H.
  destruct (decide value) as [Proof|Refusal]; [discriminate|assumption].
Qed.
End DecidableAdmission.

Section FunctionInvariants.
Context {State Input Output : Type}.
Variables pre : State -> Input -> Prop.
Variable invariant : State -> Prop.
Variable post : State -> Input -> State -> Output -> Prop.
Variable implementation : State -> Input -> State * Output.
Definition checked_function : Prop :=
  forall entry input, invariant entry -> pre entry input ->
    let '(exit_state, output) := implementation entry input in
      invariant exit_state /\ post entry input exit_state output.
Theorem checked_function_preserves_invariant :
    checked_function -> forall entry input,
    invariant entry -> pre entry input ->
    invariant (fst (implementation entry input)).
Proof.
  intros Valid entry input Inv Pre.
  specialize (Valid entry input Inv Pre).
  destruct (implementation entry input) as [exit_state output].
  now destruct Valid.
Qed.
Theorem checked_function_preserves_postcondition :
    checked_function -> forall entry input,
    invariant entry -> pre entry input ->
    post entry input (fst (implementation entry input)) (snd (implementation entry input)).
Proof.
  intros Valid entry input Inv Pre.
  specialize (Valid entry input Inv Pre).
  destruct (implementation entry input) as [exit_state output].
  now destruct Valid.
Qed.
End FunctionInvariants.
Section IndexedTransport.
Context {I A : Type}.
Variable P : I -> A -> Prop.
Definition indexed_refinement (index : I) := { value : A | P index value }.
Definition transport_index (i j : I) (same : i = j) (value : indexed_refinement i) : indexed_refinement j :=
  match same in _ = k return indexed_refinement k with eq_refl => value end.
Theorem transport_index_erases : forall i j same value,
  proj1_sig (transport_index i j same value) = proj1_sig value.
Proof. intros i j E v. destruct E. reflexivity. Qed.
Theorem transport_index_membership : forall i j same value,
  P j (proj1_sig (transport_index i j same value)).
Proof. intros. exact (proj2_sig (transport_index i j same value)). Qed.
Definition weaken_index (i j : I) (transfer : forall x, P i x -> P j x)
    (value : indexed_refinement i) : indexed_refinement j :=
  exist (P j) (proj1_sig value) (transfer _ (proj2_sig value)).
Theorem weaken_index_erases : forall i j transfer value,
  proj1_sig (weaken_index i j transfer value) = proj1_sig value.
Proof. reflexivity. Qed.
End IndexedTransport.
(* Kernel-level representation of a predicate family. The index is the outer
   binder and the value is the inner binder. A term-index application leaves
   the value binder in place, rather than accidentally capturing it. *)
From CppL Require Syntax Typing.
Definition apply_predicate_family (index : Syntax.term) (body : Syntax.prop) : Syntax.prop :=
  Syntax.pinst index 1 body.
Definition close_predicate_family (value index : Syntax.term) (body : Syntax.prop) : Syntax.prop :=
  Syntax.pinst value 0 (apply_predicate_family index body).

Lemma apply_predicate_family_definition : forall index body,
  apply_predicate_family index body = Syntax.pinst index 1 body.
Proof. reflexivity. Qed.

Theorem apply_predicate_family_typed : forall sig
  (sig_ok : forall d ps R, sig d = Some (ps, R) -> Syntax.ty_ok R = true)
  scope index_type value_type index body,
  Typing.type_of sig scope index = Some index_type ->
  Typing.valid sig (value_type :: index_type :: scope) body = true ->
  Typing.valid sig (value_type :: scope) (apply_predicate_family index body) = true.
Proof.
  intros sig sig_ok scope index_type value_type index body Typed Valid.
  unfold apply_predicate_family.
  change (Typing.valid sig ([value_type] ++ scope)
    (Syntax.pinst index (length [value_type]) body) = true).
  rewrite (Typing.valid_pinst sig sig_ok body [value_type] index_type scope index Typed).
  exact Valid.
Qed.
(* An arbitrary finite family telescope, specialized from its outermost
   index toward the distinguished value binder. All actuals are terms in the
   ambient scope, not terms under the remaining family binders. *)
Fixpoint specialize_family (indices : list Syntax.term) (body : Syntax.prop) : Syntax.prop :=
  match indices with
  | nil => body
  | index :: rest => specialize_family rest (Syntax.pinst index (S (length rest)) body)
  end.

Lemma specialize_family_empty : forall body, specialize_family nil body = body.
Proof. reflexivity. Qed.
Lemma specialize_family_single : forall index body,
  specialize_family (index :: nil) body = apply_predicate_family index body.
Proof. reflexivity. Qed.

(* Types are in source order, whereas the core context is de Bruijn order.
   The distinguished value binder remains first. *)
Theorem specialize_family_typed : forall sig
  (sig_ok : forall d ps R, sig d = Some (ps, R) -> Syntax.ty_ok R = true)
  ambient value_type indices types body,
  Forall2 (fun index T => Typing.type_of sig ambient index = Some T) indices types ->
  Typing.valid sig (value_type :: rev types ++ ambient) body = true ->
  Typing.valid sig (value_type :: ambient) (specialize_family indices body) = true.
Proof.
  intros sig sig_ok ambient value_type indices types body H.
  revert body. induction H as [|index T rest Ts Typed Rest IH]; intros body Valid.
  - exact Valid.
  - cbn [specialize_family]. apply IH.
    assert (L : length rest = length Ts) by (clear -Rest; induction Rest; simpl; congruence).
    assert (K : S (length rest) = length (value_type :: rev Ts)).
    { simpl. now rewrite length_rev, L. }
    rewrite K.
    change (Typing.valid sig ((value_type :: rev Ts) ++ ambient)
      (Syntax.pinst index (length (value_type :: rev Ts)) body) = true).
    rewrite (Typing.valid_pinst sig sig_ok body (value_type :: rev Ts) T ambient index Typed).
    replace ((value_type :: rev Ts) ++ T :: ambient)
      with (value_type :: rev (T :: Ts) ++ ambient).
    + exact Valid.
    + simpl. now rewrite <- app_assoc.
Qed.
From CppL Require Semantics.
Section FamilySemantics.
Variable Abs : Type.
Variable I : Semantics.interp Abs.

Lemma family_inst_prefix : forall prefix ambient index body,
  Semantics.holds Abs I (prefix ++ ambient)
    (Syntax.pinst index (length prefix) body) <->
  Semantics.holds Abs I (prefix ++ Semantics.eval Abs I ambient index :: ambient) body.
Proof.
  intros prefix ambient index body.
  rewrite Semantics.holds_pinst by (rewrite length_app; lia).
  rewrite firstn_app, firstn_all, Nat.sub_diag. simpl. rewrite app_nil_r.
  rewrite skipn_app, skipn_all, Nat.sub_diag. simpl. reflexivity.
Qed.

(* This specializes the actual core proposition, not an external predicate
   family. Every actual index is evaluated in the original ambient scope,
   before the distinguished value and the other index binders are inserted. *)
Theorem specialize_family_semantics : forall indices body ambient value,
  Semantics.holds Abs I (value :: ambient) (specialize_family indices body) <->
  Semantics.holds Abs I
    (value :: rev (map (Semantics.eval Abs I ambient) indices) ++ ambient) body.
Proof.
  induction indices as [|index rest IH]; intros body ambient value.
  - reflexivity.
  - cbn [specialize_family]. rewrite IH.
    set (prefix := value :: rev (map (Semantics.eval Abs I ambient) rest)).
    assert (L : S (length rest) = length prefix).
    { unfold prefix. simpl. now rewrite length_rev, length_map. }
    rewrite L.
    change (Semantics.holds Abs I (prefix ++ ambient)
      (Syntax.pinst index (length prefix) body) <->
      Semantics.holds Abs I (value :: rev (map (Semantics.eval Abs I ambient) (index :: rest)) ++ ambient) body).
    rewrite family_inst_prefix. unfold prefix. simpl.
    now rewrite <- app_assoc.
Qed.

Theorem close_family_semantics : forall indices body ambient value,
  Semantics.holds Abs I ambient
    (Syntax.pinst value 0 (specialize_family indices body)) <->
  Semantics.holds Abs I
    (Semantics.eval Abs I ambient value :: rev (map (Semantics.eval Abs I ambient) indices) ++ ambient) body.
Proof.
  intros. rewrite Semantics.holds_pinst0. apply specialize_family_semantics.
Qed.
End FamilySemantics.

(* REFINE-066, DEP-009. The bridge supplies canonical terms and a partial
   default for each parameter. A default is read at its declaration with
   the completed prefix in scope. Returning None covers absent defaults
   and failed evaluation. ERASE-019 is checked on the declaration before
   admitting these functions, independently of their returned values. *)
Section IndexCompletion.
Variable sig : nat -> option (list Syntax.ty * Syntax.ty).
Variable ambient : list Syntax.ty.
Definition index_parameter := (Syntax.ty * (list Syntax.term -> option Syntax.term))%type.

Fixpoint complete_indices (parameters : list index_parameter)
    (prefix written : list Syntax.term) : option (list Syntax.term) :=
  match parameters with
  | [] => match written with [] => Some [] | _ => None end
  | (T, default) :: rest =>
      let actual := match written with [] => default prefix | x :: _ => Some x end in
      match actual with
      | None => None
      | Some x =>
          match Typing.type_of sig ambient x with
          | Some U =>
              if Syntax.ty_eqb U T then
                option_map (cons x) (complete_indices rest (prefix ++ [x]) (tl written))
              else None
          | None => None
          end
      end
  end.

Theorem complete_indices_explicit : forall parameters prefix written indices,
  complete_indices parameters prefix written = Some indices ->
  (exists suffix, indices = written ++ suffix) /\
  Forall2 (fun x T => Typing.type_of sig ambient x = Some T) indices (map fst parameters) /\
  complete_indices parameters prefix indices = Some indices.
Proof.
  induction parameters as [|[T default] rest IH]; intros prefix written indices H.
  - destruct written; inversion H. split; [now exists []|]. split; constructor.
  - cbn [complete_indices] in H.
    destruct (match written with [] => default prefix | x :: _ => Some x end)
      as [x|] eqn:Actual; [|discriminate].
    destruct (Typing.type_of sig ambient x) as [U|] eqn:Typed; [|discriminate].
    destruct (Syntax.ty_eqb U T) eqn:E; [|discriminate].
    apply Syntax.ty_eqb_eq in E. subst U.
    destruct (complete_indices rest (prefix ++ [x]) (tl written)) as [xs|] eqn:C; [|discriminate].
    inversion H; subst indices.
    destruct (IH _ _ _ C) as [[extra Tail] [Types Replay]].
    split.
    + destruct written as [|y ys]; [now exists (x :: xs)|].
      inversion Actual; subst y. exists extra. now rewrite Tail.
    + split; [now constructor|]. cbn [complete_indices tl].
      now rewrite Typed, Syntax.ty_eqb_refl, Replay.
Qed.

Theorem completed_family_typed : forall
  (sig_ok : forall d ps R, sig d = Some (ps, R) -> Syntax.ty_ok R = true)
  parameters written indices value_type body,
  complete_indices parameters [] written = Some indices ->
  Typing.valid sig (value_type :: rev (map fst parameters) ++ ambient) body = true ->
  Typing.valid sig (value_type :: ambient) (specialize_family indices body) = true.
Proof.
  intros sig_ok parameters written indices value_type body C V.
  destruct (complete_indices_explicit _ _ _ _ C) as [_ [Types _]].
  exact (specialize_family_typed sig sig_ok ambient value_type indices _ body Types V).
Qed.
End IndexCompletion.
