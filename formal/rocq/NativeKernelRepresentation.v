(* The kernel's objects in memory. A caller's objects lie in the blocks of one
   native memory (NativeCxxRepresentation); that the members of a term or a
   proof are in range and its vectors no longer than the library allows, which
   is what the refinement proofs ask of their arguments, follows from that. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Certificate NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxRepresentation NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelTrees NativeKernelInterface.
Import ListNotations.
Local Open Scope nat_scope.

(* The type below an enumeration, from its declaration. *)
Definition kernel_underlying_table : list (sym * ikind) := Eval vm_compute in
  flat_map (fun e => match intern kernel_names (enum_name e), resolved kernel_names (Scope [""%string] ""%string ""%string []) (enum_underlying e) with
    | Some s, Some (RInt k) => [(s, k)] | _, _ => [] end) (prg_enums kernel_program).
Definition kernel_underlying (e : sym) : ikind :=
  match find (fun r => Pos.eqb e (fst r)) kernel_underlying_table with Some (_, k) => k | None => KLiteral end.
(* Every enumeration of the kernel has one. *)
Theorem enumerations_have_types :
  List.length kernel_underlying_table = List.length (prg_enums kernel_program).
Proof. vm_compute. reflexivity. Qed.

Section Members.
Variable E : platform.
Abbreviation representable := (representable E kernel_underlying).
Abbreviation all_representable := (fix all (vs : list value) : Prop := match vs with [] => True | v :: vs => representable v /\ all vs end).

Lemma array_fits : forall t n, (Z.of_nat n * object_size E t <= difference_max)%Z -> fits_size n.
Proof.
  intros t n H. apply existing_distance in H. unfold fits_size, difference_max, size_bits in *.
  change (2 ^ 63)%Z with (2 ^ (64 - 1))%Z. lia.
Qed.
Lemma text_fits : forall s, representable (VStr s) -> fits_size (String.length s).
Proof.
  intros s [H _]. unfold fits_size, difference_max, size_bits in *. change (2 ^ 63)%Z with (2 ^ (64 - 1))%Z. lia.
Qed.
Lemma elements_fit : forall A (enc : A -> value) (P : A -> Prop) l,
  Forall (fun a => representable (enc a) -> P a) l -> all_representable (map enc l) -> every P l.
Proof.
  intros A enc P l H. induction H as [|a l Ha _ IH]; intros R; [exact Logic.I|]. destruct R as [R1 R2].
  split; [exact (Ha R1) | exact (IH R2)].
Qed.
Lemma elements_fit_all : forall A (enc : A -> value) (P : A -> Prop) l,
  (forall a, representable (enc a) -> P a) -> all_representable (map enc l) -> every P l.
Proof. intros A enc P l H. apply elements_fit. apply Forall_forall. auto. Qed.

(* Numbers in the range of their types. *)
Lemma unsigned_fits : forall b z, in_kind (KU b) z = true -> (0 <= z < 2 ^ b)%Z.
Proof. intros b z H. cbn [in_kind] in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia. Qed.
Lemma signed_fits : forall b z, in_kind (KI b) z = true -> (- 2 ^ (b - 1) <= z < 2 ^ (b - 1))%Z.
Proof. intros b z H. cbn [in_kind] in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia. Qed.
Lemma index_fits : forall n, in_kind (KU 32) (Z.of_nat n) = true -> fits_index n.
Proof. intros n H. apply unsigned_fits in H. exact (proj2 H). Qed.
Lemma width_fits : forall n, in_kind (KU 16) (Z.of_nat n) = true -> fits_width n.
Proof. intros n H. apply unsigned_fits in H. exact (proj2 H). Qed.
Lemma byte_fits : forall n, in_kind (KU 8) (Z.of_nat n) = true -> fits_byte n.
Proof. intros n H. apply unsigned_fits in H. exact (proj2 H). Qed.
Lemma wide_fits : forall z, in_kind (KI 128) z = true -> fits_wide z.
Proof. intros z H. apply signed_fits in H. exact H. Qed.
Lemma long_fits : forall z, in_kind (KI 64) z = true -> fits_long z.
Proof. intros z H. apply signed_fits in H. exact H. Qed.
Lemma word_fits : forall z, in_kind (KU 64) z = true -> fits_word z.
Proof. intros z H. apply unsigned_fits in H. exact H. Qed.

Lemma type_fits : forall T, representable (enc_type T) -> fits_type T.
Proof.
  induction T as [w s | i ts H | k ts H | F |] using raw_type_ind'; intros R; destruct R as [R _].
  - destruct R as (R1 & R2 & _). split; [apply width_fits, R1 | apply byte_fits, R2].
  - destruct R as (R1 & (R2 & R3) & _). rewrite length_map in R2. split; [apply text_fits, R1|]. split; [exact (array_fits _ _ R2)|].
    exact (elements_fit _ enc_type _ _ H R3).
  - destruct R as ((R1 & R2) & R3 & _). rewrite length_map in R1. split; [apply wide_fits, R3|]. split; [exact (array_fits _ _ R1)|].
    exact (elements_fit _ enc_type _ _ H R2).
  - destruct R as (R & _). apply byte_fits, R.
  - destruct R.
Qed.
Lemma term_fits' : forall t, representable (enc_term t) -> fits_term t.
Proof.
  induction t as [i | w s v | d ts H | o w s ts H | D i ts H | D ts H | F b | o T ts H] using native_term_ind'; intros R; destruct R as [R _].
  - destruct R as ((R & _) & _). apply index_fits, R.
  - destruct R as ((R1 & R2 & _) & R3 & _). split; [apply width_fits, R1|]. split; [apply byte_fits, R2 | apply wide_fits, R3].
  - destruct R as ((R1 & _) & (R2 & R3) & _). rewrite length_map in R2. split; [apply index_fits, R1|]. split; [exact (array_fits _ _ R2)|].
    exact (elements_fit _ enc_term _ _ H R3).
  - destruct R as (R1 & (R2 & R3 & _) & (R4 & R5) & _). rewrite length_map in R4. split; [apply byte_fits, R1|].
    split; [apply width_fits, R2|]. split; [apply byte_fits, R3|]. split; [exact (array_fits _ _ R4)|].
    exact (elements_fit _ enc_term _ _ H R5).
  - destruct R as (R1 & R2 & (R3 & R4) & _). rewrite length_map in R3. split; [apply type_fits, R1|]. split; [apply index_fits, R2|].
    split; [exact (array_fits _ _ R3)|]. exact (elements_fit _ enc_term _ _ H R4).
  - destruct R as (R1 & (R3 & R4) & _). rewrite length_map in R3. split; [apply type_fits, R1|]. split; [exact (array_fits _ _ R3)|].
    exact (elements_fit _ enc_term _ _ H R4).
  - destruct R as (R1 & R2 & _). split; [apply byte_fits, R1 | apply word_fits, R2].
  - destruct R as (R1 & R2 & (R3 & R4) & _). rewrite length_map in R3. split; [apply byte_fits, R1|]. split; [apply type_fits, R2|].
    split; [exact (array_fits _ _ R3)|]. exact (elements_fit _ enc_term _ _ H R4).
Qed.
Lemma box_representable : forall v, representable (box v) -> representable v.
Proof. intros v [H _]. exact H. Qed.
Lemma prop_fits' : forall P, representable (enc_prop P) -> fits_prop P.
Proof.
  induction P as [T a b | T P IH | P IHP Q IHQ | P IHP Q IHQ | P IHP Q IHQ | | T P IH]; intros R; destruct R as [R _].
  - destruct R as (R1 & R2 & R3 & _). split; [apply type_fits, R1|]. split; apply term_fits'; assumption.
  - destruct R as (R1 & R2 & _). split; [apply type_fits, R1 | apply IH, (box_representable _ R2)].
  - destruct R as (R1 & R2 & _). split; [apply IHP, (box_representable _ R1) | apply IHQ, (box_representable _ R2)].
  - destruct R as (R1 & R2 & _). split; [apply IHP, (box_representable _ R1) | apply IHQ, (box_representable _ R2)].
  - destruct R as (R1 & R2 & _). split; [apply IHP, (box_representable _ R1) | apply IHQ, (box_representable _ R2)].
  - exact Logic.I.
  - destruct R as (R1 & R2 & _). split; [apply type_fits, R1 | apply IH, (box_representable _ R2)].
Qed.
Lemma certificate_fits : forall k, representable (enc_certificate k) -> fits_certificate k.
Proof.
  induction k as [ms | ts c a IHa b IHb | i a IHa b IHb]; intros R; destruct R as [R _].
  - destruct R as ((R1 & R2) & _). rewrite length_map in R1. split; [exact (array_fits _ _ R1)|].
    refine (elements_fit_all _ (enc_row (KI 128)) _ _ _ R2). intros m (M1 & M2 & _). split; [apply index_fits, M1 | apply wide_fits, M2].
  - destruct R as ((R1 & R2) & R3 & R4 & R5 & _). rewrite length_map in R1. split; [exact (array_fits _ _ R1)|]. split.
    { refine (elements_fit_all _ (enc_row (KI 64)) _ _ _ R2). intros m (M1 & M2 & _). split; [apply index_fits, M1 | apply long_fits, M2]. }
    split; [apply long_fits, R3|]. split; [apply IHa, (box_representable _ R4) | apply IHb, (box_representable _ R5)].
  - destruct R as (R1 & R2 & R3 & _). split; [apply index_fits, R1|].
    split; [apply IHa, (box_representable _ R2) | apply IHb, (box_representable _ R3)].
Qed.
Lemma evidence_fits : forall e, representable (enc_evid e) -> fits_evid e.
Proof.
  fix self 1. intros e R.
  assert (B : forall a, representable (box (enc_evid a)) -> representable (enc_evid a)) by (intros a; apply box_representable).
  assert (P : forall p, representable (box (enc_prop p)) -> fits_prop p) by (intros p H; exact (prop_fits' p (box_representable _ H))).
  destruct e; destruct R as [R _].
  - exact Logic.I.
  - destruct R as (R1 & R2 & _). split; [apply type_fits, R1 | apply self, B, R2].
  - destruct R as (R1 & R2 & R3 & _). split; [apply P, R1|]. split; [apply self, B, R2 | apply term_fits', R3].
  - destruct R as ((R & _) & _). apply index_fits, R.
  - destruct R as (R1 & R2 & _). split; [apply P, R1 | apply self, B, R2].
  - destruct R as (R1 & R2 & R3 & _). split; [apply P, R1|]. split; apply self, B; assumption.
  - destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & _). split; [apply type_fits, R1|]. split; [apply term_fits', R2|].
    split; [apply term_fits', R3|]. split; [apply P, R4|]. split; apply self, B; assumption.
  - destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & _). split; [apply type_fits, R1|]. split; [apply term_fits', R2|].
    split; [apply term_fits', R3|]. split; [apply term_fits', R4|]. split; [apply P, R5|]. split; apply self, B; assumption.
  - destruct R as ((R1 & R2) & R3 & _). rewrite length_map in R1. split; [exact (array_fits _ _ R1)|]. split; [|apply certificate_fits, R3].
    clear R1 R3. revert R2. induction fs as [|f fs IH]; intros R; [exact Logic.I|]. destruct R as [(F1 & F2 & _) Rs].
    split; [split; [apply prop_fits', F1 | apply self, B, F2] | apply IH, Rs].
  - destruct R as (R1 & R2 & _). split; apply self, B; assumption.
  - destruct R as (R1 & R2 & _). split; [apply P, R1 | apply self, B, R2].
  - destruct R as (R1 & _). exact (self e (B e R1)).
  - destruct R as (R1 & R2 & R3 & R4 & _). split; [apply P, R1|]. split; [apply self, B, R2|]. split; apply self, B; assumption.
  - destruct R as (R1 & _). exact (self e (B e R1)).
  - destruct R as (R1 & R2 & R3 & _). split; [apply type_fits, R1|]. split; apply self, B; assumption.
  - destruct R as (R1 & R2 & R3 & R4 & _). split; [apply type_fits, R1|]. split; [apply term_fits', R2|]. split; [apply P, R3 | apply self, B, R4].
  - destruct R as (R1 & R2 & R3 & _). split; [apply P, R1|]. split; apply self, B; assumption.
  - destruct R as (R1 & (R2 & R3) & _). rewrite length_map in R2. split; [apply index_fits, R1|]. split; [exact (array_fits _ _ R2)|].
    exact (elements_fit_all _ enc_type _ _ type_fits R3).
  - destruct R as (R1 & (R2 & R3) & _). rewrite length_map in R2. split; [apply index_fits, R1|]. split; [exact (array_fits _ _ R2)|].
    exact (elements_fit_all _ enc_type _ _ type_fits R3).
Qed.
Lemma ty_member_fits : forall T, representable (enc_ty T) -> ty_fits T.
Proof. intros T R. apply ty_fits_iff, type_fits, R. Qed.
Lemma term_member_fits : forall t, representable (enc_of_term t) -> term_fits t.
Proof. intros t R. apply term_fits_iff, term_fits', R. Qed.

Lemma definition_member_fits : forall d, representable (enc_definition d) -> definition_fits d.
Proof.
  intros d R. destruct R as ((R1 & _) & R2 & (R3 & R4) & R5 & R6 & _). rewrite length_map in R3.
  split; [apply index_fits, R1|]. split; [apply text_fits, R2|]. split; [exact (array_fits _ _ R3)|].
  split; [exact (elements_fit_all _ enc_ty _ _ ty_member_fits R4)|]. split; [apply ty_member_fits, R5 | apply term_member_fits, R6].
Qed.
Theorem context_member_fits : forall ds revision, representable (enc_context ds revision) -> context_fits ds.
Proof.
  intros ds revision R. destruct R as ((R1 & R2) & _). rewrite length_map in R1.
  split; [exact (array_fits _ _ R1) | exact (elements_fit_all _ enc_definition _ _ definition_member_fits R2)].
Qed.
Theorem limits_member_fit : forall L, representable (enc_limits L) -> limits_fit L.
Proof.
  intros L R. destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & _).
  split; [apply word_fits, R1|]. repeat (split; [apply index_fits; assumption|]). apply index_fits. assumption.
Qed.
End Members.
