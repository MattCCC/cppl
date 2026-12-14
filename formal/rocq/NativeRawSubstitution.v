(* Representation-level model of the eight C++ Term alternatives. Unlike
   Syntax.term, projection/element carry arbitrary child vectors. All term
   payloads other than these vectors use their already represented values;
   this does not establish a C++ ABI or allocation/lifetime theorem. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import Syntax Typing CheckedSubstitution NativeSubstitutionExecution.
Import ListNotations.
Local Open Scope nat_scope.

#[warnings="-register-all"]
Inductive raw_term : Type :=
| RawVar : nat -> raw_term
| RawLit : nat -> bool -> Z -> raw_term
| RawCall : nat -> list raw_term -> raw_term
| RawPrim : op -> nat -> bool -> list raw_term -> raw_term
| RawProj : ty -> nat -> list raw_term -> raw_term
| RawElem : ty -> list raw_term -> raw_term
| RawFLit : fmt -> Z -> raw_term
| RawFPrim : fop -> ty -> list raw_term -> raw_term.

Fixpoint encode_term (t : term) : raw_term :=
  match t with
  | Var i => RawVar i
  | Lit w s z => RawLit w s z
  | Call d ts => RawCall d (map encode_term ts)
  | Prim o w s ts => RawPrim o w s (map encode_term ts)
  | Proj D i u => RawProj D i [encode_term u]
  | Elem D u x => RawElem D [encode_term u; encode_term x]
  | FLit F b => RawFLit F b
  | FPrim o T ts => RawFPrim o T (map encode_term ts)
  end.
Fixpoint decode_term (t : raw_term) : option term :=
  match t with
  | RawVar i => Some (Var i)
  | RawLit w s z => Some (Lit w s z)
  | RawCall d ts => lift1 (Call d) (collect (map decode_term ts))
  | RawPrim o w s ts => lift1 (Prim o w s) (collect (map decode_term ts))
  | RawProj D i [u] => lift1 (Proj D i) (decode_term u)
  | RawElem D [u;x] => lift2 (Elem D) (decode_term u) (decode_term x)
  | RawProj _ _ _ | RawElem _ _ => None
  | RawFLit F b => Some (FLit F b)
  | RawFPrim o T ts => lift1 (FPrim o T) (collect (map decode_term ts))
  end.
Lemma decode_encoded_rows : forall ts,
  Forall (fun t => decode_term (encode_term t) = Some t) ts ->
  collect (map decode_term (map encode_term ts)) = Some ts.
Proof. intros ts H. induction H as [|x xs X Xs IH]; cbn [map collect]; [reflexivity|]. now rewrite X, IH. Qed.
Theorem decode_encoded_term : forall t, decode_term (encode_term t) = Some t.
Proof.
  apply term_ind'.
  - intros i. reflexivity.
  - intros w s z. reflexivity.
  - intros d ts H. cbn [encode_term decode_term]. rewrite decode_encoded_rows by exact H. reflexivity.
  - intros o w s ts H. cbn [encode_term decode_term]. rewrite decode_encoded_rows by exact H. reflexivity.
  - intros D i t H. cbn [encode_term decode_term]. now rewrite H.
  - intros D t u Ht Hu. cbn [encode_term decode_term]. now rewrite Ht, Hu.
  - intros F b. reflexivity.
  - intros o T ts H. cbn [encode_term decode_term]. rewrite decode_encoded_rows by exact H. reflexivity.
Qed.
Theorem encode_term_injective : forall a b, encode_term a = encode_term b -> a=b.
Proof.
  intros a b E. pose proof (decode_encoded_term a) as A. rewrite E, decode_encoded_term in A. congruence.
Qed.

(* The C++ recursion does not require the logical arity to walk its vector.
   In particular copies of malformed projection/element vectors are traversed
   without inventing or dropping children. *)
Fixpoint raw_walk (step : nat -> option raw_term) (t : raw_term) : option raw_term :=
  match t with
  | RawVar i => step i
  | RawLit w s z => Some (RawLit w s z)
  | RawCall d ts => lift1 (RawCall d) (collect (map (raw_walk step) ts))
  | RawPrim o w s ts => lift1 (RawPrim o w s) (collect (map (raw_walk step) ts))
  | RawProj D i ts => lift1 (RawProj D i) (collect (map (raw_walk step) ts))
  | RawElem D ts => lift1 (RawElem D) (collect (map (raw_walk step) ts))
  | RawFLit F b => Some (RawFLit F b)
  | RawFPrim o T ts => lift1 (RawFPrim o T) (collect (map (raw_walk step) ts))
  end.
Lemma raw_rows_commute : forall (f : term -> option term) (g : raw_term -> option raw_term) xs,
  Forall (fun x => g (encode_term x) = option_map encode_term (f x)) xs ->
  collect (map g (map encode_term xs)) = option_map (map encode_term) (collect (map f xs)).
Proof.
  intros f g xs H. induction H as [|x xs X Xs IH]; cbn [map collect]; [reflexivity|].
  rewrite X, IH. destruct (f x), (collect (map f xs)); reflexivity.
Qed.
Lemma raw_walk_encoded_step : forall (f : nat -> option term) g t,
  (forall i, g i = option_map encode_term (f i)) ->
  raw_walk g (encode_term t) = option_map encode_term (checked_tsubst f t).
Proof.
  intros f g t H. revert t. apply term_ind'.
  - intros i. exact (H i).
  - intros w s z. reflexivity.
  - intros d ts R. cbn [raw_walk encode_term checked_tsubst]. rewrite (raw_rows_commute (checked_tsubst f) _ _ R). destruct (collect (map (checked_tsubst f) ts)); reflexivity.
  - intros o w s ts R. cbn [raw_walk encode_term checked_tsubst]. rewrite (raw_rows_commute (checked_tsubst f) _ _ R). destruct (collect (map (checked_tsubst f) ts)); reflexivity.
  - intros D i t R. cbn [raw_walk encode_term checked_tsubst map collect]. rewrite R. destruct (checked_tsubst f t); reflexivity.
  - intros D t u Rt Ru. cbn [raw_walk encode_term checked_tsubst map collect]. rewrite Rt, Ru. destruct (checked_tsubst f t), (checked_tsubst f u); reflexivity.
  - intros F b. reflexivity.
  - intros o T ts R. cbn [raw_walk encode_term checked_tsubst]. rewrite (raw_rows_commute (checked_tsubst f) _ _ R). destruct (collect (map (checked_tsubst f) ts)); reflexivity.
Qed.
Theorem raw_walk_encoded : forall f t,
  raw_walk (fun i => option_map encode_term (f i)) (encode_term t) =
  option_map encode_term (checked_tsubst f t).
Proof. intros. apply raw_walk_encoded_step. reflexivity. Qed.
Lemma collect_rows_length : forall A B (f : A -> option B) xs ys,
  collect (map f xs) = Some ys -> length xs = length ys.
Proof.
  intros A B f xs. induction xs as [|x xs IH]; intros ys E; cbn [map collect] in E.
  - inversion E. reflexivity.
  - destruct (f x) as [v|] eqn:V; cbn [lift2] in E; [|discriminate].
    destruct (collect (map f xs)) as [us|] eqn:C; cbn [lift2] in E; [|discriminate].
    injection E as <-. cbn [length]. now rewrite (IH us eq_refl).
Qed.
Theorem raw_projection_preserves_arity : forall f D i ts out,
  raw_walk f (RawProj D i ts) = Some out -> exists us, out = RawProj D i us /\ length ts = length us.
Proof.
  intros f D i ts out E. cbn [raw_walk] in E.
  destruct (collect (map (raw_walk f) ts)) as [us|] eqn:C; cbn [lift1] in E; [|discriminate].
  injection E as <-. exists us. split; [reflexivity|eapply collect_rows_length; exact C].
Qed.
Theorem raw_element_preserves_arity : forall f D ts out,
  raw_walk f (RawElem D ts) = Some out -> exists us, out = RawElem D us /\ length ts = length us.
Proof.
  intros f D ts out E. cbn [raw_walk] in E.
  destruct (collect (map (raw_walk f) ts)) as [us|] eqn:C; cbn [lift1] in E; [|discriminate].
  injection E as <-. exists us. split; [reflexivity|eapply collect_rows_length; exact C].
Qed.

Definition interpreted_shift m n c t :=
  if n =? 0 then Some t else checked_tsubst (native_shift_index m n c) t.
Definition raw_shift m n c t :=
  if n =? 0 then Some t else raw_walk (fun i => option_map encode_term (native_shift_index m n c i)) t.
Lemma interpreted_shift_refines : forall m n c t u,
  interpreted_shift m n c t = Some u -> u = shift n c t.
Proof.
  intros m n c t u E. unfold interpreted_shift in E. destruct (n =? 0) eqn:N.
  - apply Nat.eqb_eq in N. subst n. injection E as <-. symmetry. apply shift_zero.
  - rewrite shift_as_tsubst. eapply checked_tsubst_refines; [|exact E].
    intros i r R. apply native_shift_index_checked in R. unfold checked_shift_sg, shift_sg in *.
    destruct (i <? c); [inversion R; reflexivity|].
    destruct (checked_index_add m i n) as [j|] eqn:J; cbn [lift1] in R; [|discriminate].
    apply checked_index_add_exact in J as [-> _]. inversion R. reflexivity.
Qed.
Theorem raw_shift_encoded : forall m n c t,
  raw_shift m n c (encode_term t) = option_map encode_term (interpreted_shift m n c t).
Proof. intros. unfold raw_shift, interpreted_shift. destruct (n =? 0); [reflexivity|apply raw_walk_encoded]. Qed.
Theorem raw_shift_refines : forall m n c t out,
  raw_shift m n c (encode_term t) = Some out -> decode_term out = Some (shift n c t).
Proof.
  intros m n c t out E. rewrite raw_shift_encoded in E.
  destruct (interpreted_shift m n c t) as [u|] eqn:U; cbn [option_map] in E; [|discriminate].
  apply interpreted_shift_refines in U. injection E as <-. rewrite decode_encoded_term, U. reflexivity.
Qed.
Definition interpreted_inst_index m a k i :=
  if i =? k then interpreted_shift m k 0 a else if k <? i then Some (Var (i-1)) else Some (Var i).
Definition raw_inst_index m a k i :=
  if i =? k then raw_shift m k 0 a else if k <? i then Some (RawVar (i-1)) else Some (RawVar i).
Lemma raw_inst_index_encoded : forall m a k i,
  raw_inst_index m (encode_term a) k i = option_map encode_term (interpreted_inst_index m a k i).
Proof. intros. unfold raw_inst_index, interpreted_inst_index. destruct (i =? k); [apply raw_shift_encoded|destruct (k <? i); reflexivity]. Qed.
Definition raw_instantiate m a k t := raw_walk (raw_inst_index m a k) t.
(* Extensionality of the variable operation is established through the
   recursive vector walk, without functional extensionality. *)
Theorem raw_instantiate_refines : forall m a k t out,
  raw_instantiate m (encode_term a) k (encode_term t) = Some out -> decode_term out = Some (inst a k t).
Proof.
  intros m a k t out E. unfold raw_instantiate in E.
  rewrite (raw_walk_encoded_step (interpreted_inst_index m a k)) in E by apply raw_inst_index_encoded.
  destruct (checked_tsubst (interpreted_inst_index m a k) t) as [u|] eqn:U; cbn [option_map] in E; [|discriminate].
  injection E as <-. rewrite decode_encoded_term. f_equal. rewrite inst_as_tsubst.
  eapply checked_tsubst_refines; [|exact U]. intros i r R. unfold interpreted_inst_index, inst_sg in *.
  destruct (i =? k); [eapply interpreted_shift_refines; exact R|destruct (k <? i); inversion R; reflexivity].
Qed.

Theorem interpreted_shift_executes : forall m n c t u,
  interpreted_shift m n c t = Some u -> native_term_shift m n c t u.
Proof.
  intros m n c t u E. unfold interpreted_shift in E. destruct (n =? 0) eqn:N.
  - apply Nat.eqb_eq in N. injection E as <-. now apply NSZero.
  - apply Nat.eqb_neq in N. apply NSWalk; [exact N|]. eapply native_walk_complete; [|exact E]. auto.
Qed.
Theorem raw_shift_derives_execution : forall m n c t out,
  raw_shift m n c (encode_term t) = Some out ->
  exists u, out = encode_term u /\ native_term_shift m n c t u.
Proof.
  intros m n c t out E. rewrite raw_shift_encoded in E.
  destruct (interpreted_shift m n c t) as [u|] eqn:U; cbn [option_map] in E; [|discriminate].
  injection E as <-. exists u. split; [reflexivity|now apply interpreted_shift_executes].
Qed.
Lemma interpreted_inst_index_executes : forall m a k i u,
  interpreted_inst_index m a k i = Some u -> native_inst_index m a k i u.
Proof.
  intros m a k i u E. unfold interpreted_inst_index, native_inst_index in *.
  destruct (i =? k); [now apply interpreted_shift_executes|destruct (k <? i); congruence].
Qed.
Theorem raw_inst_derives_execution : forall m a k t out,
  raw_instantiate m (encode_term a) k (encode_term t) = Some out ->
  exists u, out = encode_term u /\ native_term_inst m a k t u.
Proof.
  intros m a k t out E. unfold raw_instantiate in E.
  rewrite (raw_walk_encoded_step (interpreted_inst_index m a k)) in E by apply raw_inst_index_encoded.
  destruct (checked_tsubst (interpreted_inst_index m a k) t) as [u|] eqn:U; cbn [option_map] in E; [|discriminate].
  injection E as <-. exists u. split; [reflexivity|]. unfold native_term_inst.
  eapply native_walk_complete; [|exact U]. intros. now apply interpreted_inst_index_executes.
Qed.
