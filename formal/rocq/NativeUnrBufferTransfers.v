(* Pure conversions may carry links from their operands or from declared
   defaults. They cannot manufacture a new pointer, reference, iterator
   or span. A permission can distinguish all four, down to the selector
   and generation, without imposing any restriction on scalar payloads. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine
  NativeUnrBufferJoin NativeUnrBufferStored.

Import ListNotations.

(* The same traversal can also check an immediate relation between
   a field name and the value installed there by initialization. *)
Definition slots (Q : sym -> value -> Prop) v :=
  match v with VObj _ fs => Forall (fun kv => Q (fst kv) (snd kv)) fs | _ => True end.

Definition allowed_default (P : value -> Prop) (d : option value) :=
  match d with Some v => O.every P v | None => True end.

Definition may_build (L : sym -> option (list (sym * rty * option value)))
    (t : rty) (d : option value) (v : value) :=
  d = Some v \/ (exists n, blank L n t = Some v) \/ (exists n, fresh L n t = Some v) \/
  (exists n x, coerce L n t x = Some v).

Module Fields.
Section Transfer.
Variable P : value -> Prop.
Variable Q : sym -> value -> Prop.
Hypothesis plain : forall x, ~ is_link x -> slots Q x -> P x.
Hypothesis expose : forall x, P x -> slots Q x.
Hypothesis move_slot : forall f v, Q f v -> Q f (moved_from v).
Hypothesis pairs : forall v, Q s_first v /\ Q s_second v.
Local Abbreviation keeps := (O.every P).

Lemma transfer_leaf : forall x, ~ is_link x -> slots Q x -> O.nodes x = [x] -> keeps x.
Proof. intros. apply O.every_leaf; [assumption|now apply plain]. Qed.

Lemma transfer_child : forall x y, ~ is_link x -> slots Q x -> O.nodes x = x :: O.nodes y ->
  (keeps x <-> keeps y).
Proof.
  intros * Plain Guard Nodes. unfold O.every. rewrite Nodes. split.
  - intros H z Here. exact (H z (or_intror Here)).
  - intros H z [<-|Here]; [exact (plain _ Plain Guard)|exact (H z Here)].
Qed.

Lemma transfer_init : forall vs, keeps (VInit vs) <-> Forall keeps vs.
Proof.
  intro vs. rewrite Forall_forall. split.
  - intros H v I z Here. apply H. right. apply in_flat_map. now exists v.
  - intros H z [<-|Here]; [apply plain; [exact (fun h => h)|exact I]|].
    apply in_flat_map in Here as [v [I Here]]. exact (H v I z Here).
Qed.

Lemma transfer_fields : forall c fs,
  keeps (VObj c fs) <-> Forall (fun f => Q (fst f) (snd f) /\ keeps (snd f)) fs.
Proof.
  intros c fs. split.
  - intros H. apply Forall_forall. intros f I. split.
    + exact (proj1 (Forall_forall _ _) (expose _ (H _ (O.nodes_self _))) f I).
    + intros z Here. apply H. right. apply in_flat_map. now exists f.
  - intros All. apply O.every_obj.
    + apply plain; [exact (fun h => h)|]. apply Forall_forall.
      intros f InF. exact (proj1 (proj1 (Forall_forall _ _) All f InF)).
    + apply Forall_forall. intros f InF. exact (proj2 (proj1 (Forall_forall _ _) All f InF)).
Qed.

Local Ltac unpack E :=
  repeat lazymatch type of E with
  | Some _ = Some _ => injection E as <-
  | None = Some _ => discriminate E
  | option_map _ ?o = Some _ => destruct o eqn:?; cbn [option_map] in E
  | (if ?b then _ else _) = Some _ => destruct b
  | match ?x with _ => _ end = Some _ => destruct x eqn:?
  end.
Local Ltac leaf := apply transfer_leaf; [exact (fun h => h)|constructor|reflexivity].
Local Ltac peel :=
  repeat match goal with
  | |- keeps ?v => lazymatch (eval cbn [O.nodes] in (O.nodes v)) with
    | _ :: O.nodes ?w => apply (proj2 (transfer_child v w (fun h => h) I eq_refl))
    end
  | H : keeps ?v |- _ => lazymatch (eval cbn [O.nodes] in (O.nodes v)) with
    | _ :: O.nodes ?w => apply (proj1 (transfer_child v w (fun h => h) I eq_refl)) in H
    end
  end.

Theorem moved_links : forall v, keeps v -> keeps (moved_from v).
Proof.
  fix rec 1. intros [| | |c fs| |t [x|]| | | | | | | | | | | | | | |] H;
    cbn [moved_from is_scalar option_map]; try exact H; try leaf.
  1: { destruct (Pos.eqb c s_pair); [|leaf].
    apply transfer_fields in H. apply transfer_fields.
    induction fs as [|[f x] fs IH]; [constructor|].
    apply Forall_cons_iff in H as [[Key X] F]. constructor; [|exact (IH F)].
    split; [exact (move_slot _ _ Key)|exact (rec x X)]. }
  all: try solve [apply (proj2 (transfer_child
    (VOpt t (Some (moved_from x))) (moved_from x) (fun h => h) I eq_refl));
    exact (rec x (proj1 (transfer_child (VOpt t (Some x)) x (fun h => h) I eq_refl) H))].
  all: lazymatch goal with
       | |- keeps (?f (moved_from ?x)) =>
         apply (proj2 (transfer_child (f (moved_from x)) (moved_from x) (fun h => h) I eq_refl));
         exact (rec x (proj1 (transfer_child (f x) x (fun h => h) I eq_refl) H))
       end.
Qed.

Variable layout : sym -> option (list (sym * rty * option value)).
Hypothesis defaults : forall c fs, layout c = Some fs ->
  Forall (fun f => allowed_default P (snd f)) fs.

Hypothesis layout_slots : forall c fs, layout c = Some fs ->
  Forall (fun fld => forall v, may_build layout (snd (fst fld)) (snd fld) v ->
    Q (fst (fst fld)) v) fs.

(* Both default initialization and value initialization walk the same
   field list. The recursive call differs on uninitialized integers. *)
Lemma default_fields : forall (build : rty -> option value),
  (forall t v, build t = Some v -> keeps v) ->
  (forall t v, build t = Some v ->
    (exists n, blank layout n t = Some v) \/ (exists n, fresh layout n t = Some v)) ->
  forall c fs w,
  layout c = Some fs ->
  option_map (VObj c)
    ((fix fields (l : list (sym * rty * option value)) := match l with
      | [] => Some []
      | (f,u,d) :: l =>
          match match d with Some v => Some v | None => build u end, fields l with
          | Some v, Some vs => Some ((f,v) :: vs) | _,_ => None end
      end) fs) = Some w -> keeps w.
Proof.
  intros build Bound From c fs w L. pose proof (defaults c fs L) as D.
  pose proof (layout_slots _ _ L) as Law. clear L. revert w.
  induction fs as [|[[f u] d] fs IH]; intros w E; cbn [option_map] in E.
  - injection E as <-. leaf.
  - apply Forall_cons_iff in D as [Head Tail]. apply Forall_cons_iff in Law as [Ready Rest].
    cbn [snd allowed_default] in Head.
    destruct (match d with Some v => Some v | None => build u end) as [v|] eqn:V; [|discriminate].
    match type of E with option_map _ (match ?r with _ => _ end) = _ =>
      destruct r as [l|] eqn:R; [|discriminate] end.
    injection E as <-. apply transfer_fields. constructor.
    + split.
      * apply Ready. destruct d as [x|].
        -- now left.
        -- destruct (From _ _ V) as [Blank|Fresh]; [right; now left|right; right; now left].
      * destruct d; [injection V as <-; exact Head|exact (Bound u v V)].
    + apply (proj1 (transfer_fields c l)), IH; [exact Tail|exact Rest|].
      first [reflexivity|now rewrite R].
Qed.

Theorem blank_links : forall n t v, blank layout n t = Some v -> keeps v.
Proof.
  induction n as [|n IH]; intros t v E; cbn [blank] in E; [discriminate|].
  destruct t as [k|e| |c|a b|u|u|u e|ts|o a b| | |u| | | |];
    try discriminate; try (injection E as <-; leaf).
  - destruct (layout c) as [fs|] eqn:L; [|discriminate].
    exact (default_fields _ IH (fun _ _ H => or_introl (ex_intro _ _ H)) c fs v L E).
  - unpack E. apply transfer_fields. constructor.
    + split; [apply pairs|eapply IH; eassumption].
    + constructor; [split; [apply pairs|eapply IH; eassumption]|constructor].
  - unpack E. peel. eapply IH; eassumption.
  - destruct ts; [discriminate|]. unpack E. peel. eapply IH; eassumption.
Qed.

Theorem fresh_links : forall n t v, fresh layout n t = Some v -> keeps v.
Proof.
  induction n as [|n IH]; intros t v E; cbn [fresh] in E; [discriminate|].
  destruct t as [k|e| |c|a b|u|u|u e|ts|o a b| | |u| | | |];
    try (injection E as <-; leaf); try exact (blank_links _ _ _ E).
  destruct (layout c) as [fs|] eqn:L; [|discriminate].
  exact (default_fields _ IH (fun _ _ H => or_intror (ex_intro _ _ H)) c fs v L E).
Qed.

Lemma vector_links : forall n, (forall t v w, coerce layout n t v = Some w -> keeps v -> keeps w) ->
  forall u xs ys,
  (fix all (t : rty) (vs : list value) := match vs with
   | [] => Some []
   | v :: vs => match coerce layout n t v, all t vs with
       | Some x, Some l => Some (x :: l) | _,_ => None end end) u xs = Some ys ->
  Forall keeps xs -> Forall keeps ys.
Proof.
  intros n Convert u xs. induction xs as [|v xs IH]; intros ys E H; cbv beta iota zeta in E.
  - injection E as <-. constructor.
  - apply Forall_cons_iff in H as [Head Tail]. unpack E.
    constructor; [eapply Convert; [eassumption|exact Head]|apply IH; [first [reflexivity|assumption]|exact Tail]].
Qed.

Lemma field_links : forall n, (forall t v w, coerce layout n t v = Some w -> keeps v -> keeps w) ->
  forall fs xs l,
  (fix fields (fs : list (sym * rty * option value)) (vs : list value) := match fs, vs with
   | [], [] => Some []
   | (f,u,_) :: fs, v :: vs =>
       match coerce layout n u v, fields fs vs with
       | Some x, Some xs => Some ((f,x) :: xs) | _,_ => None end
   | (f,u,d) :: fs, [] =>
       match match d with Some v => Some v | None => blank layout 8 u end, fields fs [] with
       | Some x, Some xs => Some ((f,x) :: xs) | _,_ => None end
   | [], _ :: _ => None end) fs xs = Some l ->
  Forall (fun f => allowed_default P (snd f)) fs ->
  Forall (fun fld => forall v, may_build layout (snd (fst fld)) (snd fld) v ->
    Q (fst (fst fld)) v) fs ->
  Forall keeps xs -> Forall (fun f => Q (fst f) (snd f) /\ keeps (snd f)) l.
Proof.
  intros n Convert fs. induction fs as [|[[f u] d] fs IH]; intros [|v xs] l E D Law H;
    cbv beta iota zeta in E; try discriminate; [injection E as <-; constructor| |];
    apply Forall_cons_iff in D as [Def Tail]; apply Forall_cons_iff in Law as [Ready Rest].
  - unpack E. constructor; [|exact (IH [] _ ltac:(eassumption) Tail Rest H)].
    cbn [snd allowed_default] in Def. destruct d as [default_v|].
    + match goal with Eq : Some default_v = Some _ |- _ => injection Eq as <- end.
      split; [apply Ready; left; reflexivity|exact Def].
    + split; [apply Ready; right; left; eexists; eassumption|eapply blank_links; eassumption].
  - apply Forall_cons_iff in H as [X L]. unpack E. constructor.
    + split; [apply Ready; right; right; right; do 2 eexists; eassumption|].
      eapply Convert; [eassumption|exact X].
    + exact (IH xs _ ltac:(eassumption) Tail Rest L).
Qed.

Local Ltac children :=
  repeat match goal with
  | H : keeps (VInit (_ :: _)) |- _ => apply transfer_init in H
  | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H as [? ?]
  end.
Local Ltac elements :=
  first [apply transfer_init; assumption | repeat (first [assumption | constructor])].

Theorem coerced_links : forall n t v w, coerce layout n t v = Some w -> keeps v -> keeps w.
Proof.
  induction n as [|n IH]; intros t v w E H; cbn [coerce] in E; [discriminate|].
  destruct t, v; unpack E; try exact H; try leaf;
    try solve [match goal with
    | H : keeps ?v |- keeps (VAlt ?i ?v) =>
        exact (proj2 (transfer_child (VAlt i v) v (fun h => h) I eq_refl) H)
    end]; children; peel; try assumption; try (eapply IH; [eassumption|assumption]).
  all: try solve [apply O.every_vec; [apply plain; [exact (fun h => h)|exact I]|];
    eapply vector_links; [exact IH|eassumption|elements]].
  all: try solve [apply transfer_fields; eapply field_links;
    [exact IH|eassumption|eapply defaults; eassumption|eapply layout_slots; eassumption|elements]].
  all: try solve [match goal with
    | A : coerce _ _ _ _ = Some ?x, B : coerce _ _ _ _ = Some ?y |- keeps (VPair ?x ?y) =>
        unfold VPair; apply transfer_fields; constructor;
        [split; [apply pairs|exact (IH _ _ _ A ltac:(assumption))]|constructor;
          [split; [apply pairs|exact (IH _ _ _ B ltac:(assumption))]|constructor]]
    end].
  all: try solve [eapply blank_links; eassumption].
  all: try solve [eapply IH; [eassumption|apply transfer_init; elements]].
  all: try solve [match goal with H : keeps (VOpt _ ?o) |- _ => destruct o; [peel; assumption|leaf] end].
  all: eapply IH; [eassumption|peel; assumption].
Qed.

Theorem adapted_links : forall old v w, adapt layout old v = Some w -> keeps v -> keeps w.
Proof.
  intros old v w E H. unfold adapt in E. generalize dependent conversion_depth. intros n E.
  destruct old; cbv beta iota zeta in E;
    try solve [eapply coerced_links; [exact E|exact H]].
  all: destruct v; unpack E; first [exact H|leaf].
Qed.
End Transfer.
End Fields.

(* With no field check, these are exactly the original link lemmas,
   including their use for the origin of a particular link. *)
Section Links.
Variable P : value -> Prop.
Hypothesis plain : forall x, ~ is_link x -> P x.
Local Abbreviation keeps := (O.every P).
Local Abbreviation free := (fun (_ : sym) (_ : value) => True).
Local Abbreviation accept := (fun x H (_ : slots free x) => plain x H).

Lemma unguarded : forall x, P x -> slots free x.
Proof. intros [] _; try exact I. apply Forall_forall. intros. exact I. Qed.

Theorem moved_links : forall v, keeps v -> keeps (moved_from v).
Proof. exact (Fields.moved_links P free accept unguarded (fun _ _ _ => I)). Qed.

Variable layout : sym -> option (list (sym * rty * option value)).
Hypothesis defaults : forall c fs, layout c = Some fs ->
  Forall (fun f => allowed_default P (snd f)) fs.

Local Ltac unconstrained lemma :=
  refine (lemma P free accept unguarded (fun _ => conj I I) layout defaults _);
  intros; apply Forall_forall; intros; exact I.

Theorem blank_links : forall n t v, blank layout n t = Some v -> keeps v.
Proof. unconstrained Fields.blank_links. Qed.

Theorem fresh_links : forall n t v, fresh layout n t = Some v -> keeps v.
Proof. unconstrained Fields.fresh_links. Qed.

Theorem coerced_links : forall n t v w, coerce layout n t v = Some w -> keeps v -> keeps w.
Proof. unconstrained Fields.coerced_links. Qed.

Theorem adapted_links : forall old v w, adapt layout old v = Some w -> keeps v -> keeps w.
Proof. unconstrained Fields.adapted_links. Qed.
End Links.
