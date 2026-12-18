(* Objects in the memory of a machine: how the values of NativeCxxValue lie in
   bytes and blocks, and what that says about them.

   A native memory is a set of blocks of storage, no two of which share a byte,
   within the addresses a std::size_t can tell apart. Every array, string
   buffer, owned object and map entry of an object lies in a block of its own
   that is large enough and aligned for it, and an integer is the number its
   bytes spell. Nothing more is asked of the objects a program is given. That
   their integers are in range and their containers are no longer than the
   library allows is a consequence, `native_representable`, and not a premise:
   an object of n elements of type T takes n * sizeof(T) bytes of one block, and
   no block is larger than the greatest distance within an object. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* Integers in bytes: [basic.fundamental], two's complement, in either order. *)

Definition byte_value (b : Z) : Prop := 0 <= b < 256.
Fixpoint spelled (bs : list Z) : Z := match bs with [] => 0 | b :: bs => b + 256 * spelled bs end.
Definition signed_value (bits z : Z) : Z := if z <? 2 ^ (bits - 1) then z else z - 2 ^ bits.
(* The bytes of an integer object of the kind, the first of them at the lowest
   address, and its value. A bool holds 0 or 1. *)
Definition spells (low_first : bool) (k : ikind) (bs : list Z) (z : Z) : Prop :=
  let n := spelled (if low_first then bs else rev bs) in
  Forall byte_value bs /\
  match k with
  | KBool => List.length bs = 1%nat /\ z = n /\ n < 2
  | KChar => List.length bs = 1%nat /\ z = signed_value 8 n
  | KU bits => 8 * Z.of_nat (List.length bs) = bits /\ z = n
  | KI bits => 8 * Z.of_nat (List.length bs) = bits /\ 0 < bits /\ z = signed_value bits n
  | KLiteral => False
  end.

Lemma spelled_range : forall bs, Forall byte_value bs -> 0 <= spelled bs < 2 ^ (8 * Z.of_nat (List.length bs)).
Proof.
  intros bs H. induction H as [|b bs B _ IH]; [cbn; lia|]. cbn [spelled List.length]. unfold byte_value in B.
  replace (8 * Z.of_nat (S (List.length bs))) with (8 + 8 * Z.of_nat (List.length bs)) by lia.
  rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. nia.
Qed.
Lemma signed_range : forall bits n, 0 < bits -> 0 <= n < 2 ^ bits -> - 2 ^ (bits - 1) <= signed_value bits n < 2 ^ (bits - 1).
Proof.
  intros bits n P H. unfold signed_value. assert (D : 2 ^ bits = 2 * 2 ^ (bits - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  destruct (Z.ltb_spec n (2 ^ (bits - 1))); lia.
Qed.
Theorem spells_in_kind : forall low k bs z, spells low k bs z -> in_kind k z = true.
Proof.
  intros low k bs z [B H]. assert (R : 0 <= spelled (if low then bs else rev bs) < 2 ^ (8 * Z.of_nat (List.length bs))).
  { destruct low; [apply spelled_range, B|]. rewrite <- length_rev. apply spelled_range. apply Forall_rev, B. }
  destruct k; cbn [in_kind].
  - destruct H as (L & -> & T). apply andb_true_intro. split; first [apply Z.leb_le | apply Z.ltb_lt]; lia.
  - destruct H as (L & ->). rewrite L in R. change (8 * Z.of_nat 1) with 8 in R. pose proof (signed_range 8 _ ltac:(lia) R) as S.
    change (2 ^ (8 - 1)) with 128 in S. apply andb_true_intro. split; first [apply Z.leb_le | apply Z.ltb_lt]; lia.
  - destruct H as (L & P & ->). rewrite L in R. pose proof (signed_range bits _ P R). apply andb_true_intro. split; first [apply Z.leb_le | apply Z.ltb_lt]; lia.
  - destruct H as (L & ->). rewrite L in R. apply andb_true_intro. split; first [apply Z.leb_le | apply Z.ltb_lt]; lia.
  - contradiction.
Qed.

(* ------------------------------------------------------------------------ *)
(* Blocks of storage.                                                        *)

Record block := Block { base : Z; extent : Z }.
(* In the order of their addresses each block ends where the next begins or
   before, and the last within the addresses there are. No object, and so no
   block, has bytes further apart than a std::ptrdiff_t can say. *)
Fixpoint laid (from : Z) (bs : list block) : Prop :=
  match bs with
  | [] => from <= size_max + 1
  | b :: bs => from <= base b /\ 0 <= extent b <= difference_max /\ laid (base b + extent b) bs
  end.
Definition disjoint (bs : list block) : Prop := exists cs, Permutation bs cs /\ laid 0 cs.

Definition total (bs : list block) : Z := fold_right (fun b n => extent b + n) 0 bs.
Lemma total_permutation : forall a b, Permutation a b -> total a = total b.
Proof. intros a b H. induction H; unfold total in *; cbn [fold_right] in *; lia. Qed.
Lemma laid_total : forall bs from, laid from bs -> from + total bs <= size_max + 1.
Proof.
  induction bs as [|b bs IH]; intros from H; unfold total in *; cbn [laid fold_right] in *; [lia|].
  destruct H as (H1 & _ & H2). specialize (IH _ H2). lia.
Qed.
Lemma laid_extent : forall bs from b, laid from bs -> In b bs -> 0 <= extent b <= difference_max.
Proof. induction bs as [|c bs IH]; intros from b H I; [destruct I|]. destruct H as (_ & H1 & H2). destruct I as [<-|I]; [exact H1 | exact (IH _ _ H2 I)]. Qed.
(* Storage that does not overlap is no more than there are addresses. *)
Theorem disjoint_total : forall bs, disjoint bs -> total bs <= size_max + 1.
Proof. intros bs (cs & P & L). rewrite (total_permutation _ _ P). pose proof (laid_total _ _ L). lia. Qed.
Theorem disjoint_extent : forall bs b, disjoint bs -> In b bs -> 0 <= extent b <= difference_max.
Proof. intros bs b (cs & P & L) I. exact (laid_extent _ _ _ L (Permutation_in _ P I)). Qed.

(* ------------------------------------------------------------------------ *)
(* Values in memory.                                                         *)

Section Representation.
Variable E : platform.

(* The storage an object owns beside its own bytes, and the integers in it. *)
Fixpoint stored (v : value) : list need :=
  let all := fix all (vs : list value) := match vs with [] => [] | v :: vs => stored v ++ all vs end in
  let fields := fix fields (fs : list (sym * value)) := match fs with [] => [] | (_, v) :: fs => stored v ++ fields fs end in
  let rows k w := fix rows (rs : list (value * value)) := match rs with
    | [] => [] | (a, b) :: rs => Row k w :: stored a ++ stored b ++ rows rs end in
  match v with
  | VStr s => [Text (String.length s)]
  | VObj _ fs => fields fs
  | VVec t vs => Elements t (List.length vs) :: all vs
  | VInit vs => all vs
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v => stored v
  | VUniq (Some v) => Object (object_type v) :: stored v
  | VMap _ k w rs => rows k w rs
  | _ => []
  end.
(* How many bytes of a block it takes at least. A string that is short enough
   takes none, and is no longer than any string then. *)
Definition takes (d : need) : Z :=
  match d with
  | Elements t n => Z.of_nat n * object_size E t
  | Text n => if Z.of_nat n <=? inline_text E then 0 else Z.of_nat n + 1
  | Object t => object_size E t
  | Row k w => row_size E k w
  | _ => 0
  end.
Definition alignment_of (d : need) : Z :=
  match d with
  | Elements t _ | Object t => object_alignment E t
  | Row k w => row_alignment E k w
  | _ => 1
  end.
(* A string is no longer than the longest there can be: [string.capacity]. *)
Definition houses (d : need) (b : block) : Prop :=
  takes d <= extent b /\ (takes d = 0 \/ (alignment_of d | base b)) /\
  match d with Text n => Z.of_nat n <= text_limit E | _ => True end.

(* The integers and enumerations of a value are spelled by bytes, and no part of
   it is without a value. *)
Variable low_first : bool.
Variable underlying : sym -> ikind.
Fixpoint written (v : value) : Prop :=
  let all := fix all (vs : list value) : Prop := match vs with [] => True | v :: vs => written v /\ all vs end in
  let fields := fix fields (fs : list (sym * value)) : Prop := match fs with [] => True | (_, v) :: fs => written v /\ fields fs end in
  let rows := fix rows (rs : list (value * value)) : Prop :=
    match rs with [] => True | (a, b) :: rs => written a /\ written b /\ rows rs end in
  match v with
  | VInt k z => exists bs, spells low_first k bs z
  | VEnum e z => exists bs, spells low_first (underlying e) bs z
  | VObj _ fs => fields fs
  | VVec _ vs => all vs
  | VOpt _ (Some v) | VExp _ _ _ v | VAlt _ v | VUniq (Some v) => written v
  | VMap _ _ _ rs => rows rs
  | VInit _ | VUnexpected _ | VMoved | VUninit _ => False
  | _ => True
  end.

(* Objects that lie in one memory together. *)
Definition native (vs : list value) : Prop :=
  Forall written vs /\ exists bs, disjoint bs /\ Forall2 houses (flat_map stored vs) bs.

(* ------------------------------------------------------------------------ *)
(* What the representation says about a value.                               *)

Fixpoint representable (v : value) : Prop :=
  let all := fix all (vs : list value) : Prop := match vs with [] => True | v :: vs => representable v /\ all vs end in
  let fields := fix fields (fs : list (sym * value)) : Prop := match fs with [] => True | (_, v) :: fs => representable v /\ fields fs end in
  let rows := fix rows (rs : list (value * value)) : Prop :=
    match rs with [] => True | (a, b) :: rs => representable a /\ representable b /\ rows rs end in
  match v with
  | VInt k z => in_kind k z = true
  | VEnum e z => in_kind (underlying e) z = true
  | VStr s => Z.of_nat (String.length s) <= difference_max /\ Z.of_nat (String.length s) <= text_limit E
  | VObj _ fs => fields fs
  | VVec t vs => Z.of_nat (List.length vs) * object_size E t <= difference_max /\ all vs
  | VOpt _ (Some v) | VExp _ _ _ v | VAlt _ v | VUniq (Some v) => representable v
  | VMap _ k w rs => Z.of_nat (List.length rs) * row_size E k w <= size_max + 1 /\ rows rs
  | VInit _ | VUnexpected _ | VMoved | VUninit _ => False
  | _ => True
  end.

Definition fitting (d : need) : Prop :=
  match d with
  | Elements t n => Z.of_nat n * object_size E t <= difference_max
  | Text n => Z.of_nat n <= difference_max /\ Z.of_nat n <= text_limit E
  | _ => True
  end.
Lemma takes_natural : forall d, 0 <= takes d.
Proof.
  intros d. destruct d; cbn [takes]; try lia.
  - pose proof (object_positive E t). nia.
  - destruct (_ <=? _); lia.
  - pose proof (object_positive E t). lia.
  - pose proof (row_positive E k v). lia.
Qed.
Lemma housed_total : forall ds bs, Forall2 houses ds bs -> fold_right (fun d n => takes d + n) 0 ds <= total bs.
Proof. intros ds bs H. induction H as [|d b ds bs [H _] _ IH]; unfold total in *; cbn [fold_right] in *; lia. Qed.
Lemma housed_fitting : forall ds bs, disjoint bs -> Forall2 houses ds bs -> Forall fitting ds.
Proof.
  intros ds bs D H. assert (X : Forall (fun b => extent b <= difference_max) bs) by (apply Forall_forall; intros b I; exact (proj2 (disjoint_extent _ _ D I))).
  clear D. induction H as [|d b ds bs [T [_ L]] _ IH]; [constructor|]. inversion_clear X as [|? ? Xb Xs]. constructor; [|exact (IH Xs)].
  destruct d; cbn [takes fitting] in *; try exact Logic.I; [lia|]. split; [|exact L].
  pose proof (inline_text_fits E). destruct (Z.leb_spec (Z.of_nat n) (inline_text E)); lia.
Qed.

Definition sum (ds : list need) : Z := fold_right (fun d n => takes d + n) 0 ds.
Lemma sum_app : forall a b, sum (a ++ b) = sum a + sum b.
Proof. intros a b. unfold sum. induction a as [|d a IH]; cbn [app fold_right]; lia. Qed.
Lemma sum_natural : forall ds, 0 <= sum ds.
Proof. intros ds. unfold sum. induction ds as [|d ds IH]; cbn [fold_right]; [lia|]. pose proof (takes_natural d). lia. Qed.
Definition settles (v : value) : Prop :=
  written v -> Forall fitting (stored v) -> sum (stored v) <= size_max + 1 -> representable v.

Lemma settles_all : forall vs, Forall settles vs ->
  (fix all (vs : list value) : Prop := match vs with [] => True | v :: vs => written v /\ all vs end) vs ->
  Forall fitting ((fix all (vs : list value) := match vs with [] => [] | v :: vs => stored v ++ all vs end) vs) ->
  sum ((fix all (vs : list value) := match vs with [] => [] | v :: vs => stored v ++ all vs end) vs) <= size_max + 1 ->
  (fix all (vs : list value) : Prop := match vs with [] => True | v :: vs => representable v /\ all vs end) vs.
Proof.
  intros vs H. induction H as [|v vs Hv _ IH]; intros W F S; [exact Logic.I|]. destruct W as [Wv Ws].
  apply Forall_app in F as [Fv Fs]. rewrite sum_app in S. pose proof (sum_natural (stored v)).
  match type of Fs with Forall _ ?r => pose proof (sum_natural r) end.
  split; [apply Hv; [exact Wv | exact Fv | lia] | apply IH; [exact Ws | exact Fs | lia]].
Qed.
Lemma settles_fields : forall fs, Forall (fun f => settles (snd f)) fs ->
  (fix fields (fs : list (sym * value)) : Prop := match fs with [] => True | (_, v) :: fs => written v /\ fields fs end) fs ->
  Forall fitting ((fix fields (fs : list (sym * value)) := match fs with [] => [] | (_, v) :: fs => stored v ++ fields fs end) fs) ->
  sum ((fix fields (fs : list (sym * value)) := match fs with [] => [] | (_, v) :: fs => stored v ++ fields fs end) fs) <= size_max + 1 ->
  (fix fields (fs : list (sym * value)) : Prop := match fs with [] => True | (_, v) :: fs => representable v /\ fields fs end) fs.
Proof.
  intros fs H. induction H as [|[f v] fs Hv _ IH]; intros W F S; [exact Logic.I|]. cbn [snd] in Hv. destruct W as [Wv Ws].
  apply Forall_app in F as [Fv Fs]. rewrite sum_app in S. pose proof (sum_natural (stored v)).
  match type of Fs with Forall _ ?r => pose proof (sum_natural r) end.
  split; [apply Hv; [exact Wv | exact Fv | lia] | apply IH; [exact Ws | exact Fs | lia]].
Qed.
Lemma settles_rows : forall k w rs, Forall (fun r => settles (fst r) /\ settles (snd r)) rs ->
  (fix rows (rs : list (value * value)) : Prop :=
     match rs with [] => True | (a, b) :: rs => written a /\ written b /\ rows rs end) rs ->
  Forall fitting ((fix rows (rs : list (value * value)) := match rs with
    | [] => [] | (a, b) :: rs => Row k w :: stored a ++ stored b ++ rows rs end) rs) ->
  sum ((fix rows (rs : list (value * value)) := match rs with
    | [] => [] | (a, b) :: rs => Row k w :: stored a ++ stored b ++ rows rs end) rs) <= size_max + 1 ->
  Z.of_nat (List.length rs) * row_size E k w <=
    sum ((fix rows (rs : list (value * value)) := match rs with
      | [] => [] | (a, b) :: rs => Row k w :: stored a ++ stored b ++ rows rs end) rs) /\
  (fix rows (rs : list (value * value)) : Prop :=
     match rs with [] => True | (a, b) :: rs => representable a /\ representable b /\ rows rs end) rs.
Proof.
  intros k w rs H. induction H as [|[a b] rs [Ha Hb] _ IH]; intros W F S; [split; [cbn; lia | exact Logic.I]|].
  cbn [fst snd] in Ha, Hb. destruct W as (Wa & Wb & Ws). inversion_clear F as [|? ? _ F'].
  apply Forall_app in F' as [Fa F']. apply Forall_app in F' as [Fb Fs].
  match type of Fs with Forall _ ?r => pose proof (sum_natural r) as N; set (rest := r) in * end.
  assert (Q : sum (Row k w :: stored a ++ stored b ++ rest) = row_size E k w + sum (stored a) + sum (stored b) + sum rest)
    by (change (takes (Row k w) + sum (stored a ++ stored b ++ rest) = row_size E k w + sum (stored a) + sum (stored b) + sum rest);
        rewrite !sum_app; cbn [takes]; lia).
  rewrite Q in S |- *. pose proof (sum_natural (stored a)). pose proof (sum_natural (stored b)). pose proof (row_positive E k w).
  destruct (IH Ws Fs ltac:(lia)) as [C R]. split; [cbn [List.length]; nia|]. split; [apply Ha; [exact Wa | exact Fa | lia]|].
  split; [apply Hb; [exact Wb | exact Fb | lia] | exact R].
Qed.

(* Values by what they are made of. *)
Lemma value_parts : forall P : value -> Prop,
  (forall c fs, Forall (fun f => P (snd f)) fs -> P (VObj c fs)) -> (forall t vs, Forall P vs -> P (VVec t vs)) ->
  (forall t v, P v -> P (VOpt t (Some v))) -> (forall t e g v, P v -> P (VExp t e g v)) -> (forall i v, P v -> P (VAlt i v)) ->
  (forall v, P v -> P (VUniq (Some v))) -> (forall o k w rs, Forall (fun r => P (fst r) /\ P (snd r)) rs -> P (VMap o k w rs)) ->
  (forall vs, P (VInit vs)) -> (forall v, P (VUnexpected v)) ->
  (forall v, match v with
     | VObj _ _ | VVec _ _ | VOpt _ (Some _) | VExp _ _ _ _ | VAlt _ _ | VUniq (Some _) | VMap _ _ _ _ | VInit _ | VUnexpected _ => True
     | _ => P v end) -> forall v, P v.
Proof.
  intros P HO HV HOpt HE HA HU HM HI HX H. fix self 1. intros v. destruct v; match goal with |- P ?x => try exact (H x) end; try apply HI; try apply HX.
  - apply HO. induction fields as [|[f w] fs IH]; constructor; [exact (self w) | exact IH].
  - apply HV. induction xs as [|w ws IH]; constructor; [exact (self w) | exact IH].
  - destruct o as [w|]; [exact (HOpt _ w (self w)) | exact (H (VOpt t None))].
  - apply HE, self.
  - apply HA, self.
  - destruct o as [w|]; [exact (HU w (self w)) | exact (H (VUniq None))].
  - apply HM. induction rows as [|[a b] rs IH]; constructor; [split; [exact (self a) | exact (self b)] | exact IH].
Qed.
Theorem value_settles : forall v, settles v.
Proof.
  apply value_parts; unfold settles.
  - intros c fs H. exact (settles_fields fs H).
  - intros t vs H W F S. cbn [stored] in F, S. inversion_clear F as [|? ? Fv Fs]. split; [exact Fv|].
    apply (settles_all vs H); [exact W | exact Fs|]. cbn [sum fold_right] in S. pose proof (takes_natural (Elements t (List.length vs))).
    unfold sum. lia.
  - intros t v H. exact H.
  - intros t e g v H. exact H.
  - intros i v H. exact H.
  - intros v H W F S. cbn [stored] in F, S. inversion_clear F as [|? ? _ Fs]. apply H; [exact W | exact Fs|].
    cbn [sum fold_right] in S. pose proof (takes_natural (Object (object_type v))). unfold sum. lia.
  - intros o k w rs H W F S. destruct (settles_rows k w rs H W F S) as [C R]. split; [|exact R].
    cbn [stored] in S. lia.
  - intros vs [].
  - intros v [].
  - intros [k z|e z|s| | |t [v|]| | | |[v|]|o| |p|p|p f c|p i|c| | | |k]; try exact Logic.I; intros W F _; try exact Logic.I; try contradiction.
    + destruct W as [bs W]. exact (spells_in_kind _ _ _ _ W).
    + destruct W as [bs W]. exact (spells_in_kind _ _ _ _ W).
    + cbn [stored] in F. exact (Forall_inv F).
Qed.

(* Every object of a native memory is representable: its integers are in the
   range of their types, its vectors no larger than an object can be and its
   strings no longer than a string can be. *)
Theorem native_representable : forall vs, native vs -> Forall representable vs.
Proof.
  intros vs [W (bs & D & H)]. pose proof (housed_fitting _ _ D H) as F. pose proof (housed_total _ _ H) as T.
  pose proof (disjoint_total _ D) as B. fold (sum (flat_map stored vs)) in T. assert (S : sum (flat_map stored vs) <= size_max + 1) by lia.
  clear H T B D bs. induction vs as [|v vs IH]; [constructor|]. inversion_clear W as [|? ? Wv Ws]. cbn [flat_map] in F, S.
  apply Forall_app in F as [Fv Fs]. rewrite sum_app in S. pose proof (sum_natural (stored v)). pose proof (sum_natural (flat_map stored vs)).
  constructor; [apply value_settles; [exact Wv | exact Fv | lia] | apply IH; [exact Ws | exact Fs | lia]].
Qed.


(* Storage of the whole value, including everything after an empty box.
   The list of requests made by a copy can be a strict prefix of this list. *)
Lemma representable_stored_held : forall v, representable v -> Forall (held E) (stored v).
Proof.
  apply (value_parts (fun v => representable v -> Forall (held E) (stored v))).
  - intros c fs H. induction H as [|[f v] fs Hv _ IH]; intros R; [constructor|].
    destruct R as [Rv Rs]. cbn [stored]. apply Forall_app. split; [apply Hv, Rv | apply IH, Rs].
  - intros t vs H [L R]. cbn [stored]. constructor; [exact L|].
    clear L. induction H as [|v vs Hv _ IH]; [constructor|]. destruct R as [Rv Rs].
    cbn. apply Forall_app. split; [apply Hv, Rv | apply IH, Rs].
  - intros t v H. exact H.
  - intros t e g v H. exact H.
  - intros i v H. exact H.
  - intros v H R. constructor; [exact Logic.I | apply H, R].
  - intros o k w rs H [_ R]. cbn [stored]. induction H as [|[a b] rs [Ha Hb] _ IH]; [constructor|].
    destruct R as [A [B Rs]]. constructor; [exact Logic.I|].
    apply Forall_app. split; [apply Ha, A|]. apply Forall_app. split; [apply Hb, B | apply IH, Rs].
  - intros vs [].
  - intros v [].
  - intros [k z|e z|s| | |t [v|]| | | |[v|]|o| |p|p|p f c|p i|c| | | |k]; try exact Logic.I;
      intros R; constructor; [exact R | constructor].
Qed.

Theorem native_stored_held : forall vs, native vs ->
  Forall (held E) (flat_map stored vs).
Proof.
  intros vs H. apply native_representable in H. induction H; [constructor|].
  cbn [flat_map]. apply Forall_app. split; [apply representable_stored_held; assumption | assumption].
Qed.

(* A copy may stop at an empty box. Every request it reaches is for
   storage of a size the source object already has. *)
Lemma held_sequence : forall a b : list need * bool,
  Forall (held E) (fst a) -> Forall (held E) (fst b) ->
  Forall (held E) (fst (and_then a b)).
Proof.
  intros [ds []] [ds' done] A B; cbn [and_then fst snd] in *; [apply Forall_app; auto | exact A].
Qed.

Lemma representable_copy_held : forall v, representable v -> Forall (held E) (copy_needs v).
Proof.
  apply (value_parts (fun v => representable v -> Forall (held E) (copy_needs v))).
  - intros c fs H. induction H as [|[f v] fs Hv _ IH]; intros R; [constructor|].
    destruct R as [Rv Rs]. unfold copy_needs. cbn [copy_demands]. apply held_sequence; [apply Hv, Rv | apply IH, Rs].
  - intros t vs H. unfold copy_needs. cbn [copy_demands]. intros [L R]. apply held_sequence.
    + constructor; [exact L | constructor].
    + clear L. induction H as [|v vs Hv _ IH]; [constructor|]. destruct R as [Rv Rs].
      apply held_sequence; [apply Hv, Rv | apply IH, Rs].
  - intros t v H. exact H.
  - intros t e g v H. exact H.
  - intros i v H. exact H.
  - intros v H R. unfold copy_needs. cbn [copy_demands]. apply held_sequence.
    + constructor; [exact Logic.I | constructor].
    + apply H, R.
  - intros o k w rs H. unfold copy_needs. cbn [copy_demands]. intros [_ R].
    induction H as [|[a b] rs [Ha Hb] _ IH]; [constructor|]. destruct R as [A [B Rs]].
    apply held_sequence; [constructor; [exact Logic.I | constructor]|].
    apply held_sequence; [apply Ha, A|]. apply held_sequence; [apply Hb, B | apply IH, Rs].
  - intros vs [].
  - intros v [].
  - intros [k z|e z|s| | |t [v|]| | | |[v|]|o| |p|p|p f c|p i|c| | | |k]; try exact Logic.I;
      intros R; constructor; [exact R | constructor].
Qed.

Theorem native_copy_held : forall vs, native vs ->
  Forall (held E) (flat_map copy_needs vs).
Proof.
  intros vs H. apply native_representable in H. induction H; [constructor|].
  cbn [flat_map]. apply Forall_app. split; [apply representable_copy_held; assumption | assumption].
Qed.

(* This concerns the library length test. A valid length still needs a
   successful allocation at the capacity chosen by the library. *)
Theorem native_copy_length : forall vs op, native vs ->
  Forall (fun d => forall a l, demand_of E op d <> Invalid a l) (flat_map copy_needs vs).
Proof.
  intros vs op H. apply native_copy_held in H. induction H as [|d ds Hd _ IH]; [constructor|].
  constructor; [|exact IH]. intros a l D.
  assert (T : too_long E d) by (apply (demand_invalid E op d); eauto).
  assert (W : difference_max <= size_max) by (unfold difference_max, size_max, size_bits; lia).
  destruct d; cbn [held] in Hd; cbn [too_long] in T; try contradiction; try lia;
    apply (existing_length E) in Hd; lia.
Qed.
End Representation.

(* ------------------------------------------------------------------------ *)
(* Memories exist: integers in range have bytes, and the storage of any       *)
(* objects can be laid out one block after the other while there is room.     *)

Fixpoint digits (n : nat) (z : Z) : list Z := match n with O => [] | S n => z mod 256 :: digits n (z / 256) end.
Lemma digits_bytes : forall n z, Forall byte_value (digits n z).
Proof. induction n as [|n IH]; intros z; constructor; [apply Z.mod_pos_bound; lia | apply IH]. Qed.
Lemma digits_length : forall n z, List.length (digits n z) = n.
Proof. induction n as [|n IH]; intros z; cbn [digits List.length]; [reflexivity | now rewrite IH]. Qed.
Lemma spelled_digits : forall n z, spelled (digits n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intros z; cbn [digits spelled]; [now rewrite Z.mod_1_r|]. rewrite IH.
  replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  rewrite Z.rem_mul_r by (try apply Z.pow_nonzero; lia). lia.
Qed.
Definition bytes_for (low_first : bool) (n : nat) (z : Z) : list Z := if low_first then digits n z else rev (digits n z).
Definition whole (k : ikind) : bool :=
  match k with KBool | KChar => true | KI b | KU b => (0 <? b) && (b mod 8 =? 0) | KLiteral => false end.
Theorem spells_exists : forall low k z, whole k = true -> in_kind k z = true -> exists bs, spells low k bs z.
Proof.
  intros low k z W H.
  assert (S : forall n, spelled (if low then bytes_for low n z else rev (bytes_for low n z)) = z mod 2 ^ (8 * Z.of_nat n)
      /\ Forall byte_value (bytes_for low n z) /\ List.length (bytes_for low n z) = n).
  { intros n. unfold bytes_for. destruct low; rewrite ?rev_involutive, ?length_rev, spelled_digits, digits_length;
      (split; [reflexivity | split; [|reflexivity]]); [apply digits_bytes | apply Forall_rev, digits_bytes]. }
  assert (C : forall b, 0 < b -> - 2 ^ (b - 1) <= z < 2 ^ (b - 1) -> z = signed_value b (z mod 2 ^ b)).
  { intros b P R. assert (D : 2 ^ b = 2 * 2 ^ (b - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia). unfold signed_value.
    destruct (Z.le_gt_cases 0 z).
    - rewrite Z.mod_small by lia. destruct (Z.ltb_spec z (2 ^ (b - 1))); lia.
    - replace (z mod 2 ^ b) with (z + 2 ^ b) by (apply (Z.mod_unique _ _ (-1)); [left|]; lia).
      destruct (Z.ltb_spec (z + 2 ^ b) (2 ^ (b - 1))); lia. }
  destruct k; cbn [whole in_kind] in *; try discriminate W; apply andb_prop in H as [H1 H2].
  - apply Z.leb_le in H1, H2. destruct (S 1%nat) as (V & B & L). exists (bytes_for low 1 z). unfold spells. rewrite V.
    split; [exact B|]. split; [exact L|]. change (2 ^ (8 * Z.of_nat 1)) with 256. rewrite Z.mod_small by lia. lia.
  - apply Z.leb_le in H1, H2. destruct (S 1%nat) as (V & B & L). exists (bytes_for low 1 z). unfold spells. rewrite V.
    split; [exact B|]. split; [exact L|]. apply C; [lia|]. change (2 ^ (8 - 1)) with 128. lia.
  - apply andb_prop in W as [P M]. apply Z.ltb_lt in P. apply Z.eqb_eq in M. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    pose proof (Z.div_mod bits 8 ltac:(lia)) as D. assert (N : 8 * Z.of_nat (Z.to_nat (bits / 8)) = bits) by (rewrite Z2Nat.id; lia).
    destruct (S (Z.to_nat (bits / 8))) as (V & B & L). exists (bytes_for low (Z.to_nat (bits / 8)) z). unfold spells. rewrite V, N, L.
    split; [exact B|]. split; [exact N|]. split; [exact P|]. apply C; lia.
  - apply andb_prop in W as [P M]. apply Z.ltb_lt in P. apply Z.eqb_eq in M. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    pose proof (Z.div_mod bits 8 ltac:(lia)) as D. assert (N : 8 * Z.of_nat (Z.to_nat (bits / 8)) = bits) by (rewrite Z2Nat.id; lia).
    destruct (S (Z.to_nat (bits / 8))) as (V & B & L). exists (bytes_for low (Z.to_nat (bits / 8)) z). unfold spells. rewrite V, N, L.
    split; [exact B|]. split; [exact N|]. rewrite Z.mod_small by lia. reflexivity.
Qed.

Section Layout.
Variable E : platform.
Variable low_first : bool.
Variable underlying : sym -> ikind.

(* The next multiple of an alignment. *)
Definition align_up (from a : Z) : Z := (from + a - 1) / a * a.
Fixpoint place_blocks (ds : list need) (from : Z) : option (list block) :=
  match ds with
  | [] => if from <=? size_max + 1 then Some [] else None
  | d :: ds =>
      let at_ := align_up from (alignment_of E d) in
      if (takes E d <=? difference_max) && (0 <? alignment_of E d)
         && match d with Text n => Z.of_nat n <=? text_limit E | _ => true end
      then option_map (cons (Block at_ (takes E d))) (place_blocks ds (at_ + takes E d))
      else None
  end.
Lemma align_up_spec : forall from a, 0 < a -> from <= align_up from a /\ (a | align_up from a).
Proof.
  intros from a P. unfold align_up. split; [|eexists; reflexivity].
  pose proof (Z.div_mod (from + a - 1) a ltac:(lia)). pose proof (Z.mod_pos_bound (from + a - 1) a P). lia.
Qed.
Lemma placed : forall ds from bs, place_blocks ds from = Some bs -> laid from bs /\ Forall2 (houses E) ds bs.
Proof.
  induction ds as [|d ds IH]; intros from bs H; cbn [place_blocks] in H.
  - destruct (Z.leb_spec from (size_max + 1)); [|discriminate]. injection H as <-. split; [assumption | constructor].
  - destruct ((takes E d <=? difference_max) && (0 <? alignment_of E d) && _) eqn:C; [|discriminate].
    apply andb_prop in C as [C T]. apply andb_prop in C as [C A]. apply Z.leb_le in C. apply Z.ltb_lt in A.
    destruct (place_blocks ds _) as [cs|] eqn:R; [|discriminate]. injection H as <-. destruct (IH _ _ R) as [L F].
    destruct (align_up_spec from _ A) as [U D]. pose proof (takes_natural E d). split.
    + cbn [laid base extent]. split; [exact U|]. split; [lia | exact L].
    + constructor; [|exact F]. split; [cbn [extent]; lia|]. split; [right; exact D|].
      destruct d; try exact Logic.I. apply Z.leb_le, T.
Qed.
Fixpoint writable (v : value) : bool :=
  let all := fix all (vs : list value) : bool := match vs with [] => true | v :: vs => writable v && all vs end in
  let fields := fix fields (fs : list (sym * value)) : bool := match fs with [] => true | (_, v) :: fs => writable v && fields fs end in
  let rows := fix rows (rs : list (value * value)) : bool :=
    match rs with [] => true | (a, b) :: rs => writable a && (writable b && rows rs) end in
  match v with
  | VInt k z => whole k && in_kind k z
  | VEnum e z => whole (underlying e) && in_kind (underlying e) z
  | VObj _ fs => fields fs
  | VVec _ vs => all vs
  | VOpt _ (Some v) | VExp _ _ _ v | VAlt _ v | VUniq (Some v) => writable v
  | VMap _ _ _ rs => rows rs
  | VInit _ | VUnexpected _ | VMoved | VUninit _ => false
  | _ => true
  end.
Lemma writable_written : forall v, writable v = true -> written low_first underlying v.
Proof.
  apply (value_parts (fun v => writable v = true -> written low_first underlying v)).
  - intros c fs H. cbn [writable written]. induction H as [|[f v] fs Hv _ IH]; intros W; [exact Logic.I|].
    apply andb_prop in W as [W1 W2]. split; [exact (Hv W1) | exact (IH W2)].
  - intros t vs H. cbn [writable written]. induction H as [|v vs Hv _ IH]; intros W; [exact Logic.I|].
    apply andb_prop in W as [W1 W2]. split; [exact (Hv W1) | exact (IH W2)].
  - intros t v H. exact H.
  - intros t e g v H. exact H.
  - intros i v H. exact H.
  - intros v H. exact H.
  - intros o k w rs H. cbn [writable written]. induction H as [|[a b] rs [Ha Hb] _ IH]; intros W; [exact Logic.I|].
    apply andb_prop in W as [W1 W2]. apply andb_prop in W2 as [W2 W3]. split; [exact (Ha W1)|]. split; [exact (Hb W2) | exact (IH W3)].
  - intros vs H. discriminate H.
  - intros v H. discriminate H.
  - intros [k z|e z|s| | |t [v|]| | | |[v|]|o| |p|p|p f c|p i|c| | | |k]; try exact Logic.I; cbn [writable written]; intros W;
      try exact Logic.I; try discriminate W; apply andb_prop in W as [W1 W2]; exact (spells_exists low_first _ _ W1 W2).
Qed.
Definition laid_out (vs : list value) : bool :=
  forallb writable vs && match place_blocks (flat_map (stored) vs) 0 with Some _ => true | None => false end.
Theorem laid_out_native : forall vs, laid_out vs = true -> native E low_first underlying vs.
Proof.
  intros vs H. unfold laid_out in H. apply andb_prop in H as [W P]. split.
  - apply Forall_forall. intros v I. apply writable_written. exact (proj1 (forallb_forall _ _) W v I).
  - destruct (place_blocks (flat_map stored vs) 0) as [bs|] eqn:B; [|discriminate]. destruct (placed _ _ _ B) as [L F].
    exists bs. split; [exists bs; split; [apply Permutation_refl | exact L] | exact F].
Qed.
End Layout.
