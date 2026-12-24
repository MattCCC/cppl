(* What a call of define does to the Contexts of the store it is given: it
   makes one, and every other is one that was there before; a call with a gap
   makes none. A Context holds no other and nothing moved from, so neither the
   object define moves from nor the Context it writes can lie inside a whole
   one. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeTypeAdmission NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxFrames NativeCxxTokens NativeKernelObjects NativeKernelEncoding NativeObligations NativeKernelOpenObjects
  NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelProjectionApart NativeUnrHistory.
Import ListNotations.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* Values no part of which, the value itself included, is odd.               *)

Definition odd (moved : bool) (v : value) : bool :=
  match v with VMoved => moved | VObj c _ => Pos.eqb c C_Context | _ => false end.
Fixpoint even (m : bool) (v : value) : bool :=
  let all := fix all (vs : list value) := match vs with [] => true | v :: vs => even m v && all vs end in
  let members := fix members (fs : list (sym * value)) := match fs with
    | [] => true | (_, v) :: fs => even m v && members fs end in
  let rows := fix rows (rs : list (value * value)) := match rs with
    | [] => true | (a, b) :: rs => (even m a && even m b) && rows rs end in
  negb (odd m v) &&
  match v with
  | VObj _ fs => members fs
  | VVec _ vs | VInit vs => all vs
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v | VUniq (Some v) => even m v
  | VMap _ _ _ rs => rows rs
  | _ => true
  end.

Lemma even_obj : forall m c fs, even m (VObj c fs) = negb (Pos.eqb c C_Context) && forallb (fun f => even m (snd f)) fs.
Proof.
  intros m c fs. cbn [even odd]. f_equal. induction fs as [|[f v] fs IH]; [reflexivity|]. cbn [forallb snd]. now rewrite IH.
Qed.
Lemma even_vec : forall m t vs, even m (VVec t vs) = forallb (even m) vs.
Proof. intros m t vs. cbn [even odd negb andb]. induction vs as [|v vs IH]; [reflexivity|]. cbn [forallb]. now rewrite IH. Qed.
Lemma even_map : forall m o k t rs, even m (VMap o k t rs) = forallb (fun r => even m (fst r) && even m (snd r)) rs.
Proof.
  intros m o k t rs. cbn [even odd negb andb]. induction rs as [|[a b] rs IH]; [reflexivity|]. cbn [forallb fst snd]. now rewrite IH.
Qed.
Lemma even_itself : forall m v, even m v = true -> odd m v = false.
Proof. intros m v H. destruct v; cbn [even] in H; try reflexivity; apply andb_true_iff in H as [H _]; now apply negb_true_iff in H. Qed.

Lemma even_step : forall m st v w, step_get st v = Some w -> even m v = true -> even m w = true.
Proof.
  intros m st v w E H. destruct st, v; cbn [step_get] in E; try discriminate.
  - rewrite even_obj in H. apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H. exact (H _ (field_get_in _ _ _ E)).
  - destruct (Nat.eqb i i0); [injection E as <-; exact H | discriminate].
  - rewrite even_vec, forallb_forall in H. apply H. eapply nth_error_In. exact E.
  - destruct o; [injection E as <-; exact H | discriminate].
  - destruct good; [injection E as <-; exact H | discriminate].
  - destruct good; [discriminate | injection E as <-; exact H].
  - destruct o; [injection E as <-; exact H | discriminate].
  - rewrite even_map, forallb_forall in H. destruct (nth_error rows i) as [r|] eqn:R; cbn [option_map] in E; [|discriminate].
    injection E as <-. specialize (H r (nth_error_In _ _ R)). apply andb_true_iff in H as [A B].
    unfold VPair. rewrite even_obj. cbn [forallb snd]. rewrite A, B. reflexivity.
Qed.
Lemma even_path : forall m p v w, path_get p v = Some w -> even m v = true -> even m w = true.
Proof.
  intros m p. induction p as [|st p IH]; intros v w E H; cbn [path_get] in E; [injection E as <-; exact H|].
  destruct (step_get st v) as [u|] eqn:S; [|discriminate]. exact (IH u w E (even_step m st v u S H)).
Qed.

(* ------------------------------------------------------------------------ *)
(* The objects a Context is made of.                                         *)

Lemma vector_even : forall m A (encode : A -> value) t xs, Forall (fun x => even m (encode x) = true) xs ->
  even m (VVec t (map encode xs)) = true.
Proof. intros m A encode t xs H. rewrite even_vec. induction H as [|x xs X _ IH]; [reflexivity|]. cbn [map forallb]. now rewrite X. Qed.

Lemma typed_even : forall m T, even m (enc_type T) = even m (enc_type_node T).
Proof. intros m T. unfold enc_type. rewrite even_obj. cbn [forallb snd]. rewrite andb_true_r. reflexivity. Qed.
Lemma types_even : forall m t Ts, Forall (fun T => even m (enc_type_node T) = true) Ts ->
  even m (VVec t (map (fun T => VObj C_Type [(F_node, enc_type_node T)]) Ts)) = true.
Proof.
  intros m t Ts H. apply (vector_even m _ enc_type). eapply Forall_impl; [|exact H]. intros T E. now rewrite typed_even.
Qed.
Lemma terms_even : forall m t ts, Forall (fun t => even m (enc_term_node t) = true) ts ->
  even m (VVec t (map (fun t => VObj C_Term [(F_node, enc_term_node t)]) ts)) = true.
Proof.
  intros m t ts H. apply (vector_even m _ enc_term). eapply Forall_impl; [|exact H]. intros u E.
  unfold enc_term. rewrite even_obj. cbn [forallb snd]. rewrite E. reflexivity.
Qed.
Lemma even_alt : forall m i v, even m (VAlt i v) = even m v.
Proof. reflexivity. Qed.
Lemma termed_even : forall m t, even m (enc_term t) = even m (enc_term_node t).
Proof. intros m t. unfold enc_term. rewrite even_obj. cbn [forallb snd]. rewrite andb_true_r. reflexivity. Qed.
Ltac parts := repeat first [rewrite even_alt | rewrite even_obj]; cbn [forallb snd Pos.eqb negb andb];
  repeat match goal with |- andb _ _ = true => apply andb_true_iff; split end; rewrite ?typed_even, ?termed_even; try reflexivity.

(* A type or a term of any shape has no Context in it. *)
Lemma raw_type_even : forall T, even false (enc_type_node T) = true.
Proof.
  induction T as [w s|i Ts H|k Ts H|F|] using raw_type_ind'; cbn [enc_type_node]; try reflexivity; parts; exact (types_even false _ _ H).
Qed.
Lemma native_term_even : forall t, even false (enc_term_node t) = true.
Proof.
  induction t as [i|w s v|d ts H|o w s ts H|D i ts H|D ts H|F b|o T ts H] using native_term_ind'; cbn [enc_term_node]; try reflexivity; parts.
  all: first [exact (terms_even false _ _ H) | apply raw_type_even].
Qed.
Lemma given_even : forall x, even false (given_definition x) = true.
Proof.
  intros x. unfold given_definition, definition_object. parts.
  - apply (vector_even false _ enc_type). apply Forall_forall. intros T _. rewrite typed_even. apply raw_type_even.
  - apply raw_type_even.
  - apply native_term_even.
Qed.

(* Nor has one with gaps, so neither has a Definition of that kind. *)
Lemma any_typed_even : forall m T, even m (enc_any_type T) = even m (enc_any_type_node T).
Proof. intros m T. unfold enc_any_type. rewrite even_obj. cbn [forallb snd]. rewrite andb_true_r. reflexivity. Qed.
Lemma any_termed_even : forall m t, even m (enc_any_term t) = even m (enc_any_term_node t).
Proof. intros m t. unfold enc_any_term. rewrite even_obj. cbn [forallb snd]. rewrite andb_true_r. reflexivity. Qed.
Lemma any_types_even : forall m t Ts, Forall (fun T => even m (enc_any_type_node T) = true) Ts ->
  even m (VVec t (map (fun T => VObj C_Type [(F_node, enc_any_type_node T)]) Ts)) = true.
Proof.
  intros m t Ts H. apply (vector_even m _ enc_any_type). eapply Forall_impl; [|exact H]. intros T E. now rewrite any_typed_even.
Qed.
Lemma any_terms_even : forall m t ts, Forall (fun t => even m (enc_any_term_node t) = true) ts ->
  even m (VVec t (map (fun t => VObj C_Term [(F_node, enc_any_term_node t)]) ts)) = true.
Proof.
  intros m t ts H. apply (vector_even m _ enc_any_term). eapply Forall_impl; [|exact H]. intros u E. now rewrite any_termed_even.
Qed.
Ltac any_parts := parts; rewrite ?any_typed_even, ?any_termed_even; try reflexivity.
Lemma any_type_even : forall T, even false (enc_any_type_node T) = true.
Proof.
  induction T as [w s|i Ts H|k Ts H|F|] using raw_type_ind'; cbn [enc_any_type_node]; try reflexivity; any_parts;
    exact (any_types_even false _ _ H).
Qed.
Lemma any_term_even : forall t, even false (enc_any_term_node t) = true.
Proof.
  induction t as [i|w s v|d ts H|o w s ts H|D i ts H|D ts H|F b|o T ts H|] using any_term_ind'; cbn [enc_any_term_node];
    try reflexivity; any_parts.
  all: first [exact (any_terms_even false _ _ H) | apply any_type_even].
Qed.
Lemma any_given_even : forall d, even false (enc_any_definition d) = true.
Proof.
  intros d. unfold enc_any_definition. any_parts.
  - apply (vector_even false _ enc_any_type). apply Forall_forall. intros T _. rewrite any_typed_even. apply any_type_even.
  - apply any_type_even.
  - apply any_term_even.
Qed.

(* One of the model has nothing moved from in it either. *)
Lemma type_even : forall T, even true (enc_type_node (encode_native_type T)) = true.
Proof.
  induction T as [w s|i Ts H|U k H|F] using ty_ind'; cbn [encode_native_type enc_type_node]; try reflexivity; parts.
  - apply types_even. apply Forall_map. exact H.
  - apply types_even. constructor; [exact H | constructor].
Qed.
Lemma term_even : forall t, even true (enc_term_node (native_of_term t)) = true.
Proof.
  induction t as [i|w s v|d ts H|o w s ts H|D i t H|D t u H G|F b|o T ts H] using term_ind';
    cbn [native_of_term enc_term_node]; try reflexivity; parts; try apply type_even; apply terms_even.
  1, 2, 5: apply Forall_map; exact H.
  1: constructor; [exact H | constructor].
  constructor; [exact H|]. constructor; [exact G | constructor].
Qed.
Lemma definition_even : forall d, even true (enc_definition d) = true.
Proof.
  intros d. unfold enc_definition, enc_ty, enc_of_term. parts.
  - apply (vector_even true _ (fun T => enc_type (encode_native_type T))). apply Forall_forall. intros T _.
    rewrite typed_even. apply type_even.
  - apply type_even.
  - apply term_even.
Qed.
Lemma inside_context : forall ds token p w, p <> [] -> path_get p (enc_context ds token) = Some w -> odd true w = false.
Proof.
  intros ds token [|st p] w N E; [contradiction N; reflexivity|]. unfold enc_context in E. cbn [path_get] in E.
  destruct (step_get st _) as [u|] eqn:S; [|discriminate]. destruct st as [f| | | | | | |]; cbn [step_get] in S; try discriminate.
  assert (H : even true u = true).
  { apply field_get_in in S. destruct S as [S|[S|[]]]; injection S as _ <-; [|reflexivity].
    apply vector_even. apply Forall_forall. intros d _. apply definition_even. }
  apply even_itself. exact (even_path true p u w E H).
Qed.

(* ------------------------------------------------------------------------ *)
(* What a place reads once another has been written.                          *)

Lemma one_within : forall p q, divergent p q = false -> (exists rest, q = p ++ rest) \/ (exists rest, p = q ++ rest).
Proof.
  induction p as [|a p IH]; intros q D; [left; now exists q|]. destruct q as [|b q]; [right; now exists (a :: p)|].
  cbn [divergent] in D. destruct (NativeCxxOperands.step_same a b) eqn:S; [|discriminate].
  apply NativeCxxOperands.step_same_iff in S. subst b. destruct (IH q D) as [[rest ->]|[rest ->]]; [left | right]; now exists rest.
Qed.
Lemma written_over : forall p w v v' q u, path_set p w v = Some v' -> path_get q v' = Some u ->
  path_get q v = Some u \/
  (exists rest, q = p ++ rest /\ path_get rest (path_written p w) = Some u) \/
  (exists rest, rest <> [] /\ path_get rest u = Some (path_written p w)).
Proof.
  intros p w v v' q u S G. destruct (divergent p q) eqn:D.
  - left. rewrite <- G. symmetry. exact (path_write_frame _ _ _ _ S _ D).
  - right. destruct (one_within p q D) as [[rest ->]|[rest ->]].
    + left. exists rest. split; [reflexivity|]. rewrite <- G. symmetry. exact (descendant_observation _ _ _ _ rest S).
    + pose proof (path_readback _ _ _ _ S) as R. rewrite path_get_app, G in R. destruct rest as [|st rest].
      * left. exists []. split; [now rewrite !app_nil_r|]. cbn [path_get] in R |- *. congruence.
      * right. exists (st :: rest). split; [discriminate | exact R].
Qed.

(* Something moved from cannot replace an entry of a map. *)
Lemma moved_written : forall p v v', path_set p VMoved v = Some v' -> path_written p VMoved = VMoved.
Proof.
  intros p v v' S. apply canonical_path_write. intros i. reflexivity.
Qed.

(* Every Context there is after an object was moved from was there before. *)
Lemma context_unmoved : forall M p M' q ds token, assign false M p VMoved = Some M' ->
  fetch M' q = Some (enc_context ds token) -> fetch M q = Some (enc_context ds token).
Proof.
  intros M p M' q ds token A F. unfold assign in A. destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c); [|discriminate]. destruct (path_set (path p) VMoved (contents c)) as [v|] eqn:S; [|discriminate].
  injection A as <-. unfold fetch in F |- *. rewrite lookup_update_any, L in F. destruct (Nat.eqb_spec (root q) (root p)) as [->|]; [|exact F].
  rewrite L. unfold current in F |- *. cbn [generation contents] in F.
  destruct (match version q with Some g => Nat.eqb g (generation c) | None => true end); [|discriminate].
  destruct (written_over _ _ _ _ _ _ S F) as [Same|[(rest & _ & R)|(rest & N & R)]]; [exact Same| |].
  - rewrite (moved_written _ _ _ S) in R. destruct rest as [|[]]; discriminate R.
  - rewrite (moved_written _ _ _ S) in R. pose proof (inside_context _ _ _ _ N R) as O. discriminate O.
Qed.

(* Every Context there is after define is the one it wrote or was there before. *)
Lemma context_untouched : forall x M, handed_over x M -> forall q ds token,
  fetch M q = Some (enc_context ds token) -> fetch (memory (store_before x)) q = Some (enc_context ds token).
Proof.
  intros x M H q ds token F. unfold handed_over in H. destruct (definition_argument x) as [v|p|p]; [subst M; exact F | subst M; exact F|].
  exact (context_unmoved _ _ _ _ _ _ H F).
Qed.
Theorem contexts_after : forall x o t q ds token, extends_well x (Some o) -> final_store o = Some t ->
  fetch (memory t) q = Some (enc_context ds token) ->
  (exists p, fetch (memory (store_before x)) p = Some (enc_context ds token)) \/
  fetch (memory t) (context_place x) = Some (enc_context ds token).
Proof.
  intros x o t q ds token Well Store F. destruct o as [s r|s e| |]; try discriminate; injection Store as ->; cbn [extends_well] in Well.
  - destruct Well as [_ (M & Over & [(d & revision & g & v & g' & v' & _ & _ & _ & L & S & E & Now & _)|(e & _ & E & _)])].
    2: { left. exists q. apply (context_untouched x M Over). now rewrite <- E. }
    unfold fetch in F. rewrite E, lookup_update_any, L in F.
    destruct (Nat.eqb_spec (root q) (context_cell x)) as [Same|Other].
    2: { left. exists q. apply (context_untouched x M Over). exact F. }
    cbn [contents] in F. destruct (current q (Cell g' v')); [|discriminate].
    set (new := enc_context (context_definitions x ++ [d]) (Some revision)) in *.
    assert (W : path_written (context_path x) new = new).
    { pose proof (path_readback _ _ _ _ S) as R. unfold fetch in Now. rewrite E, lookup_update_any, L in Now.
      cbn [root context_place] in Now. rewrite Nat.eqb_refl in Now.
      change (path_get (context_path x) v' = Some new) in Now. congruence. }
    destruct (written_over _ _ _ _ _ _ S F) as [Before|[(rest & _ & R)|(rest & N & R)]].
    + left. exists (Place (context_cell x) None (NativeCxxValue.path q)). apply (context_untouched x M Over).
      unfold fetch. cbn [root version NativeCxxValue.path current]. rewrite L. exact Before.
    + rewrite W in R. destruct rest as [|st rest]; [cbn [path_get] in R; right; rewrite Now; exact R|].
      assert (N : st :: rest <> []) by discriminate. pose proof (inside_context _ _ _ _ N R) as O. discriminate O.
    + rewrite W in R. pose proof (inside_context _ _ _ _ N R) as O. discriminate O.
  - destruct Well as (_ & _ & _ & Over & _). left. exists q. exact (context_untouched x _ Over q ds token F).
Qed.

(* A call with a gap writes no Context: every one there is after it was there
   before, in the same place. *)
Theorem contexts_after_gap : forall x o t q ds token, refuses_definition x (Some o) -> final_store o = Some t ->
  fetch (memory t) q = Some (enc_context ds token) -> fetch (memory (open_store x)) q = Some (enc_context ds token).
Proof.
  intros x o t q ds token Refused Store F.
  assert (Over : open_handed_over x (memory t)).
  { destruct o as [s r|s e| |]; try discriminate; injection Store as ->; cbn [refuses_definition] in Refused;
      [exact (proj1 (proj2 Refused)) | exact (proj1 (proj2 (proj2 Refused)))]. }
  unfold open_handed_over in Over. destruct (open_definition_argument x) as [v|p|p].
  1, 2: rewrite <- Over; exact F.
  exact (context_unmoved _ _ _ _ _ _ Over F).
Qed.

(* The object define moves from, a Definition, holds no Context. It is apart
   from the Context as soon as it is no part of it. *)
Lemma apart_from_context : forall M cell path ds token p v, fetch M (Place cell None path) = Some (enc_context ds token) ->
  fetch M p = Some v -> even false v = true ->
  (root p = cell -> forall rest, NativeCxxValue.path p <> path ++ rest) -> apart p (Place cell None path).
Proof.
  intros M cell path ds token p v C D Even Out Same. cbn [root NativeCxxValue.path] in *. split; [exact (Out Same)|]. intros rest E.
  unfold fetch in C, D. cbn [root version NativeCxxValue.path] in C. rewrite Same in D.
  destruct (lookup cell M) as [c|]; [|discriminate].
  cbn [current version] in C. destruct (current p c); [|discriminate]. rewrite E, path_get_app, D in C.
  pose proof (even_itself _ _ (even_path false _ _ _ C Even)) as O. discriminate O.
Qed.
Lemma moved_apart : forall x p, fetch (memory (store_before x)) (context_place x) = Some (context_before x) ->
  fetch (memory (store_before x)) p = Some (given_definition x) ->
  (root p = context_cell x -> forall rest, NativeCxxValue.path p <> context_path x ++ rest) -> apart p (context_place x).
Proof. intros x p C D Out. exact (apart_from_context _ _ _ _ _ _ _ C D (given_even x) Out). Qed.
Lemma gap_moved_apart : forall x p, fetch (memory (open_store x)) (open_context_place x) = Some (open_context_before x) ->
  fetch (memory (open_store x)) p = Some (enc_any_definition (open_given x)) ->
  (root p = open_context_cell x -> forall rest, NativeCxxValue.path p <> open_context_path x ++ rest) -> apart p (open_context_place x).
Proof. intros x p C D Out. exact (apart_from_context _ _ _ _ _ _ _ C D (any_given_even (open_given x)) Out). Qed.
