(* Data-member access over the existing complete-object heap and recursive
   value representation. Paths identify storage-bearing leaves, not byte
   addresses. Overlapping storage, union activity, bit fields and independent
   member lifetime changes are outside this fragment. Layouts are supplied
   by the target's object-layout interface. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess
  NativeRecursiveValue NativeMemoryOperations.
Import ListNotations.
Local Open Scope nat_scope.

Module SubobjectAccess.
Definition path := list bool.
Definition path_eq_dec : forall (a b : path), {a = b} + {a <> b} :=
  list_eq_dec Bool.bool_dec.
Fixpoint read_atom (p : path) (v : value_tree) : option atom :=
  match p, v with
  | [], VAtom a => Some a
  | false::rest, VPair l _ => read_atom rest l
  | true::rest, VPair _ r => read_atom rest r
  | _, _ => None end.
Fixpoint write_atom (p : path) (v : value_tree) (a : atom) : option value_tree :=
  match p, v with
  | [], VAtom _ => Some (VAtom a)
  | false::rest, VPair l r => option_map (fun x => VPair x r) (write_atom rest l a)
  | true::rest, VPair l r => option_map (VPair l) (write_atom rest r a)
  | _, _ => None end.
Theorem write_atom_domain : forall p v a,
  (exists w, write_atom p v a = Some w) <-> (exists old, read_atom p v = Some old).
Proof.
  induction p as [|b p IH]; intros v a.
  - destruct v; simpl; try (split; intros [x E]; discriminate E).
    split; intros; eexists; reflexivity.
  - destruct v as [old| |l r|tag x|x|x]; try (destruct b; simpl; split; intros [y E]; discriminate E).
    destruct b; simpl.
    + destruct (write_atom p r a) eqn:R; simpl.
      * split; intros; [apply (proj1 (IH r a)); eauto|eauto].
      * split; [intros [x E]; discriminate|intro E; apply (proj2 (IH r a)) in E; destruct E as [x X]; congruence].
    + destruct (write_atom p l a) eqn:R; simpl.
      * split; intros; [apply (proj1 (IH l a)); eauto|eauto].
      * split; [intros [x E]; discriminate|intro E; apply (proj2 (IH l a)) in E; destruct E as [x X]; congruence].
Qed.
Theorem write_atom_read : forall p v a w,
  write_atom p v a = Some w -> read_atom p w = Some a.
Proof.
  induction p as [|b p IH]; intros v a w E.
  - destruct v; simpl in E; try discriminate. inversion E; reflexivity.
  - destruct v as [old| |l r|tag x|x|x]; destruct b; simpl in E; try discriminate.
    + destruct (write_atom p r a) eqn:R; simpl in E; try discriminate.
      inversion E; subst w. simpl. eapply IH; eauto.
    + destruct (write_atom p l a) eqn:R; simpl in E; try discriminate.
      inversion E; subst w. simpl. eapply IH; eauto.
Qed.
Theorem write_atom_other : forall p q v a w,
  p <> q -> write_atom p v a = Some w -> read_atom q w = read_atom q v.
Proof.
  induction p as [|b p IH]; intros q v a w N E.
  - destruct v; simpl in E; try discriminate. inversion E; subst w.
    destruct q as [|c q]; [contradiction|destruct c; reflexivity].
  - destruct v as [old| |l r|tag x|x|x]; destruct b; simpl in E; try discriminate.
    + destruct (write_atom p r a) as [r'|] eqn:R; simpl in E; try discriminate.
      inversion E; subst w. destruct q as [|c q]; [reflexivity|]. destruct c; simpl; [|reflexivity].
      eapply IH; [intro Q; apply N; now subst q|exact R].
    + destruct (write_atom p l a) as [l'|] eqn:R; simpl in E; try discriminate.
      inversion E; subst w. destruct q as [|c q]; [reflexivity|]. destruct c; simpl; [reflexivity|].
      eapply IH; [intro Q; apply N; now subst q|exact R].
Qed.

Inductive atom_kind := Natural | Integer | Boolean | Text.
Definition kind_of (a : atom) : atom_kind :=
  match a with ANat _ => Natural | AInt _ => Integer | ABool _ => Boolean | AString _ => Text end.
Definition kind_eq_dec : forall a b : atom_kind, {a=b}+{a<>b}.
Proof. decide equality. Defined.
Record member := Member {
  member_path : path;
  member_offset : nat;
  member_bytes : nat;
  member_alignment : nat;
  member_type : nat;
  member_kind : atom_kind;
  member_writable : bool
}.
Record member_pointer := MemberPointer {
  root_token : nat;
  selected_path : path;
  selected_offset : nat;
  selected_type : nat
}.
Definition member_bounds (l : object_layout) (m : member) : bool :=
  (0 <? member_bytes m) && (0 <? member_alignment m) &&
  (member_offset m + member_bytes m <=? object_bytes l) &&
  ((object_base l + member_offset m) mod member_alignment m =? 0).
Definition member_disjoint (a b : member) : bool :=
  (member_offset a + member_bytes a <=? member_offset b) ||
  (member_offset b + member_bytes b <=? member_offset a).
Fixpoint table_valid (l : object_layout) (ms : list member) : bool :=
  match ms with
  | [] => true
  | m::rest => member_bounds l m &&
      forallb (fun n => (if path_eq_dec (member_path m) (member_path n) then false else true) &&
                       member_disjoint m n) rest && table_valid l rest
  end.
Theorem member_bounds_exact : forall l m,
  member_bounds l m = true -> 0 < member_bytes m /\ 0 < member_alignment m /\
  member_offset m + member_bytes m <= object_bytes l /\
  (object_base l + member_offset m) mod member_alignment m = 0.
Proof.
  intros l m E. unfold member_bounds in E. repeat rewrite andb_true_iff in E.
  destruct E as [[[A B] C] D]. apply Nat.ltb_lt in A,B. apply Nat.leb_le in C.
  apply Nat.eqb_eq in D. auto.
Qed.
Theorem table_member_bounds : forall l ms m,
  table_valid l ms = true -> In m ms -> member_bounds l m = true.
Proof.
  intros l ms. induction ms as [|h rest IH]; intros m V I; [contradiction|].
  simpl in V. repeat rewrite andb_true_iff in V. destruct V as [[B _] T].
  destruct I as [<-|I]; [exact B|eapply IH; eauto].
Qed.
Lemma member_disjoint_sym : forall a b, member_disjoint a b = member_disjoint b a.
Proof. intros. unfold member_disjoint. apply orb_comm. Qed.
Theorem table_distinct_ranges : forall l ms a b,
  table_valid l ms = true -> In a ms -> In b ms -> a <> b ->
  member_path a <> member_path b /\ member_disjoint a b = true.
Proof.
  intros l ms. induction ms as [|h rest IH]; intros a b V A B N; [contradiction|].
  simpl in V. repeat rewrite andb_true_iff in V. destruct V as [[_ H] T].
  rewrite forallb_forall in H. destruct A as [<-|A], B as [<-|B].
  - contradiction.
  - specialize (H b B). apply andb_true_iff in H as [P D].
    destruct (path_eq_dec (member_path h) (member_path b)); [discriminate|auto].
  - specialize (H a A). apply andb_true_iff in H as [P D].
    destruct (path_eq_dec (member_path h) (member_path a)); [discriminate|].
    split; [congruence|now rewrite member_disjoint_sym].
  - eapply IH; eauto.
Qed.
Definition matches (p : member_pointer) (m : member) : bool :=
  (if path_eq_dec (selected_path p) (member_path m) then true else false) &&
  (selected_offset p =? member_offset m) && (selected_type p =? member_type m).
Definition lookup_member (l : object_layout) (ms : list member) (p : member_pointer) : option member :=
  if table_valid l ms then match filter (matches p) ms with [m] => Some m | _ => None end
  else None.
Theorem lookup_member_exact : forall l ms p m,
  lookup_member l ms p = Some m -> In m ms /\ table_valid l ms = true /\
  selected_path p = member_path m /\ selected_offset p = member_offset m /\
  selected_type p = member_type m /\ member_bounds l m = true.
Proof.
  intros l ms p m E. unfold lookup_member in E.
  destruct (table_valid l ms) eqn:T; [|discriminate].
  destruct (filter (matches p) ms) as [|x [|y ys]] eqn:F; try discriminate.
  inversion E; subst x. assert (I : In m (filter (matches p) ms)) by (rewrite F; simpl; auto).
  apply filter_In in I as [I M]. unfold matches in M. repeat rewrite andb_true_iff in M.
  destruct M as [[P O] K]. destruct (path_eq_dec (selected_path p) (member_path m)); [|discriminate].
  apply Nat.eqb_eq in O,K. repeat split; try assumption; try reflexivity.
  eapply table_member_bounds; eauto.
Qed.
Definition complete_pointer p := {| pointer_token := root_token p; pointer_offset := 0 |}.
Definition root_access l := {| access_bytes := object_bytes l; access_alignment := object_alignment l;
                               access_type := object_type l |}.
Definition layout_table := nat -> list member.
Definition read (layouts : layout_table) (p : member_pointer) : computation (laid_memory value_tree) atom := fun s =>
  match laid_layout s (root_token p) with
  | None => Undefined
  | Some l => match lookup_member l (layouts (object_type l)) p with
    | None => Undefined
    | Some m => bind (laid_read (complete_pointer p) (root_access l)) (fun v => fun t =>
        match read_atom (member_path m) v with
        | Some a => if kind_eq_dec (kind_of a) (member_kind m) then Returned t a else Undefined
        | None => Undefined end) s end end.
Definition store (layouts : layout_table) (p : member_pointer) (a : atom) : computation (laid_memory value_tree) unit := fun s =>
  match laid_layout s (root_token p) with
  | None => Undefined
  | Some l => match lookup_member l (layouts (object_type l)) p with
    | None => Undefined
    | Some m => if member_writable m then
        bind (laid_read (complete_pointer p) (root_access l)) (fun v => fun t =>
          match read_atom (member_path m) v with
          | Some old => if kind_eq_dec (kind_of old) (member_kind m) then
              if kind_eq_dec (kind_of a) (member_kind m) then
                match write_atom (member_path m) v a with
                | Some w => laid_store (complete_pointer p) (root_access l) w t
                | None => Undefined end else Undefined else Undefined
          | None => Undefined end) s else Undefined end end.
Theorem read_exact : forall layouts p s t a,
  read layouts p s = Returned t a -> t = s /\ exists l m v,
    laid_layout s (root_token p) = Some l /\ lookup_member l (layouts (object_type l)) p = Some m /\
    laid_read (complete_pointer p) (root_access l) s = Returned s v /\
    read_atom (member_path m) v = Some a /\ kind_of a = member_kind m.
Proof.
  intros layouts p s t a E. unfold read in E.
  destruct (laid_layout s (root_token p)) as [l|] eqn:L; [|discriminate].
  destruct (lookup_member l (layouts (object_type l)) p) as [m|] eqn:M; [|discriminate].
  apply bind_returned in E as [u [v [R E]]].
  pose proof R as Root. apply laid_read_exact in Root as [-> _].
  destruct (read_atom (member_path m) v) as [x|] eqn:X; [|discriminate].
  destruct (kind_eq_dec (kind_of x) (member_kind m)); [|discriminate].
  inversion E; subst. split; [reflexivity|]. exists l,m,v. auto.
Qed.
Theorem store_exact : forall layouts p a s t,
  store layouts p a s = Returned t tt -> exists l m v old w,
    laid_layout s (root_token p) = Some l /\ lookup_member l (layouts (object_type l)) p = Some m /\
    member_writable m = true /\ kind_of old = member_kind m /\ kind_of a = member_kind m /\
    laid_read (complete_pointer p) (root_access l) s = Returned s v /\
    read_atom (member_path m) v = Some old /\ write_atom (member_path m) v a = Some w /\
    laid_store (complete_pointer p) (root_access l) w s = Returned t tt.
Proof.
  intros layouts p a s t E. unfold store in E.
  destruct (laid_layout s (root_token p)) as [l|] eqn:L; [|discriminate].
  destruct (lookup_member l (layouts (object_type l)) p) as [m|] eqn:M; [|discriminate].
  destruct (member_writable m) eqn:W; [|discriminate].
  apply bind_returned in E as [u [v [R E]]].
  pose proof R as Root. apply laid_read_exact in Root as [-> _].
  destruct (read_atom (member_path m) v) as [old|] eqn:O; [|discriminate].
  destruct (kind_eq_dec (kind_of old) (member_kind m)); [|discriminate].
  destruct (kind_eq_dec (kind_of a) (member_kind m)); [|discriminate].
  destruct (write_atom (member_path m) v a) as [w|] eqn:S; [|discriminate].
  exists l,m,v,old,w. repeat split; assumption || reflexivity.
Qed.
Theorem store_wf : forall layouts p a s t,
  laid_wf s -> store layouts p a s = Returned t tt -> laid_wf t.
Proof.
  intros layouts p a s t W E. apply store_exact in E as [l [m [v [old [w H]]]]].
  destruct H as [L [M [Writable [K [K2 [R [O [U S]]]]]]]].
  eapply laid_store_wf; eauto.
Qed.
Theorem store_read_same : forall layouts p a s t,
  store layouts p a s = Returned t tt -> read layouts p t = Returned t a.
Proof.
  intros layouts p a s t E. apply store_exact in E as [l [m [v [old [w [L [M [_ [_ [K [_ [_ [U S]]]]]]]]]]]]].
  destruct (MemoryOperations.write_preserves_layout _ _ _ _ _ S) as [Layout _].
  pose proof (MemoryOperations.store_read_same _ _ _ _ _ S) as R.
  unfold read. rewrite Layout,L,M. unfold bind. rewrite R.
  rewrite (write_atom_read _ _ _ _ U). destruct (kind_eq_dec (kind_of a) (member_kind m)); congruence.
Qed.
Theorem store_read_other_root : forall layouts p q a b s t,
  root_token p <> root_token q -> store layouts p a s = Returned t tt ->
  read layouts q s = Returned s b -> read layouts q t = Returned t b.
Proof.
  intros layouts p q a b s t N S R.
  apply store_exact in S as [l [m [v [old [w H]]]]].
  destruct H as [L [M [Writable [K [K2 [Read [O [U S]]]]]]]].
  apply read_exact in R as [_ [lq [mq [vq [Lq [Mq [Rq [B Kq]]]]]]]].
  destruct (MemoryOperations.write_preserves_layout _ _ _ _ _ S) as [Layout _].
  assert (Different : pointer_token (complete_pointer q) <> pointer_token (complete_pointer p)).
  { exact (not_eq_sym N). }
  pose proof (MemoryOperations.store_read_other _ _ _ _ _ _ _ _ S Different Rq) as Root.
  unfold read. rewrite Layout,Lq,Mq. unfold bind. rewrite Root,B.
  destruct (kind_eq_dec (kind_of b) (member_kind mq)); congruence.
Qed.
Theorem store_read_sibling : forall layouts p q a b s t,
  root_token p = root_token q -> selected_path p <> selected_path q ->
  store layouts p a s = Returned t tt -> read layouts q s = Returned s b ->
  read layouts q t = Returned t b.
Proof.
  intros layouts p q a b s t Token Distinct S R.
  apply store_exact in S as [l [m [v [old [w H]]]]].
  destruct H as [L [M [Writable [K [K2 [Read [O [U S]]]]]]]].
  apply read_exact in R as [_ [lq [mq [vq [Lq [Mq [Rq [B Kq]]]]]]]].
  assert (LayoutSame : lq = l) by (rewrite Token in L; congruence). subst lq.
  assert (Ptr : complete_pointer q = complete_pointer p).
  { unfold complete_pointer. now rewrite Token. }
  rewrite Ptr in Rq. assert (PayloadSame : vq = v) by congruence. subst vq.
  pose proof (lookup_member_exact _ _ _ _ M) as [_ [_ [P _]]].
  pose proof (lookup_member_exact _ _ _ _ Mq) as [_ [_ [Q _]]].
  assert (Paths : member_path m <> member_path mq) by congruence.
  destruct (MemoryOperations.write_preserves_layout _ _ _ _ _ S) as [Layout _].
  pose proof (MemoryOperations.store_read_same _ _ _ _ _ S) as Root.
  unfold read. rewrite Layout,Lq,Mq. unfold bind. rewrite Ptr,Root.
  rewrite (write_atom_other _ _ _ _ _ Paths U),B.
  destruct (kind_eq_dec (kind_of b) (member_kind mq)); congruence.
Qed.
Theorem dead_root_refused : forall layouts p s slot,
  owns (laid_heap s) slot (root_token p) -> read layouts p (laid_drop s slot) = Undefined.
Proof.
  intros layouts p s slot O. unfold read, laid_drop. cbn [laid_layout]. unfold owns in O.
  rewrite O, update_same. reflexivity.
Qed.
End SubobjectAccess.
