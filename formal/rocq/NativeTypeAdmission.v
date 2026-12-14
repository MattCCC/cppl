(* A state-threaded model of types.cpp::is_supported(Type). Native Type has
   malformed states that Syntax.ty cannot express. Decode those explicitly;
   consuming the shared node budget and the depth budget can only refuse.
   This is a model of the source traversal, not a proof of std::variant or
   std::vector memory representation. *)
From Stdlib Require Import ZArith List Bool String Lia.
From CppL Require Import Syntax.
Import ListNotations.
Local Open Scope nat_scope.

#[warnings="-register-all"]
Inductive raw_type : Type :=
| RawInt : nat -> nat -> raw_type
| RawValue : string -> list raw_type -> raw_type
| RawIndexed : Z -> list raw_type -> raw_type
| RawFloat : nat -> raw_type
| RawInvalid : raw_type.

(* The enum is Signed=0, Unsigned=1, Binary32=0, Binary64=1. *)
Definition decode_int_type (w s : nat) : option ty :=
  match s with
  | 0 => if int_ty_ok w true then Some (TInt w true) else None
  | 1 => if int_ty_ok w false then Some (TInt w false) else None
  | _ => None
  end.

Definition decode_float_type (f : nat) : option ty :=
  match f with 0 => Some (TFloat Binary32) | 1 => Some (TFloat Binary64) | _ => None end.

Lemma decode_int_type_valid : forall w s T,
  decode_int_type w s = Some T -> ty_ok T = true.
Proof.
  intros w [|[|s]] T E; cbn [decode_int_type] in E; try discriminate.
  - destruct (int_ty_ok w true) eqn:B; inversion E; subst; exact B.
  - destruct (int_ty_ok w false) eqn:B; inversion E; subst; exact B.
Qed.
Lemma decode_float_type_valid : forall f T,
  decode_float_type f = Some T -> ty_ok T = true.
Proof. intros [|[|f]] T E; inversion E; reflexivity. Qed.

Definition pack_type (T : option ty) (remaining : nat) : option (ty * nat) :=
  match T with Some t => Some (t, remaining) | None => None end.

(* A vector is traversed left to right with the SAME budget, as in the
   native lambda's reference capture. A fresh budget per child is wrong. *)
Fixpoint decode_type_vector (decode : nat -> raw_type -> option (ty * nat))
  (remaining : nat) (xs : list raw_type) : option (list ty * nat) :=
  match xs with
  | [] => Some ([], remaining)
  | x :: rest =>
      match decode remaining x with
      | Some (t, rem) =>
          match decode_type_vector decode rem rest with
          | Some (ts, final) => Some (t :: ts, final)
          | None => None
          end
      | None => None
      end
  end.

Definition decode_contract (decode : nat -> raw_type -> option (ty * nat)) : Prop :=
  forall n x t rem, decode n x = Some (t,rem) -> ty_ok t = true /\ rem < n.

Lemma decode_vector_valid : forall decode,
  decode_contract decode -> forall xs n ts rem,
  decode_type_vector decode n xs = Some (ts,rem) ->
  Forall (fun t => ty_ok t = true) ts /\ rem <= n.
Proof.
  intros decode H xs. induction xs as [|x xs IH]; intros n ts rem E;
    cbn [decode_type_vector] in E.
  - inversion E; subst. split; [constructor|lia].
  - destruct (decode n x) as [[t k]|] eqn:D; [|discriminate].
    destruct (decode_type_vector decode k xs) as [[ys j]|] eqn:V; [|discriminate].
    inversion E; subst.
    destruct (H _ _ _ _ D) as [T K].
    destruct (IH _ _ _ V) as [Y J]. split; [constructor; assumption|lia].
Qed.

Lemma value_type_valid : forall name ts,
  Forall (fun t => ty_ok t = true) ts -> ty_ok (TValue name ts) = true.
Proof.
  intros name ts H. induction H as [|t ts T H IH]; cbn [ty_ok].
  - reflexivity.
  - rewrite T. exact IH.
Qed.

(* depth_fuel=65 at depth zero (depth 64 is accepted). remaining=4096
   initially; every visited node spends exactly one unit on success. *)
Fixpoint decode_native_type (depth_fuel remaining : nat) (x : raw_type)
  {struct depth_fuel} : option (ty * nat) :=
  match depth_fuel, remaining with
  | S depth, S rem =>
      match x with
      | RawInt w s => pack_type (decode_int_type w s) rem
      | RawFloat f => pack_type (decode_float_type f) rem
      | RawIndexed extent [elem] =>
          if (0 <? extent)%Z then
            match decode_native_type depth rem elem with
            | Some (T,k) => Some (TIndexed T (Z.to_nat extent),k)
            | None => None
            end
          else None
      | RawValue name ts =>
          if (0 <? String.length name) && (String.length name <=? 4096) && (List.length ts <=? 256) then
            match decode_type_vector (decode_native_type depth) rem ts with
            | Some (Ts,k) => Some (TValue name Ts,k)
            | None => None
            end
          else None
      | _ => None
      end
  | _, _ => None
  end.

Theorem native_type_admission_refines : forall depth,
  decode_contract (decode_native_type depth).
Proof.
  induction depth as [|depth IH]; unfold decode_contract in *;
    intros [|n] x T rem E; try discriminate.
  destruct x as [w s|name ts|extent es|f|]; cbn [decode_native_type] in E.
  - unfold pack_type in E. destruct (decode_int_type w s) as [U|] eqn:D; [|discriminate].
    inversion E; subst. split; [eapply decode_int_type_valid; eauto|lia].
  - destruct ((0 <? String.length name) && (String.length name <=? 4096) && (List.length ts <=? 256)); [|discriminate].
    destruct (decode_type_vector (decode_native_type depth) n ts) as [[Ts k]|] eqn:D; [|discriminate].
    inversion E; subst. destruct (decode_vector_valid _ IH _ _ _ _ D) as [V K].
    split; [apply value_type_valid; exact V|lia].
  - destruct es as [|elem [|extra rest]]; try discriminate.
    destruct (0 <? extent)%Z eqn:P; [|discriminate].
    destruct (decode_native_type depth n elem) as [[U k]|] eqn:D; [|discriminate].
    inversion E; subst. destruct (IH _ _ _ _ D) as [V K].
    split; [|lia]. cbn [ty_ok]. rewrite V. cbn [andb].
    apply Nat.leb_le. apply Z.ltb_lt in P. lia.
  - unfold pack_type in E. destruct (decode_float_type f) as [U|] eqn:D; [|discriminate].
    inversion E; subst. split; [eapply decode_float_type_valid; eauto|lia].
  - discriminate.
Qed.

Definition admit_native_type (x : raw_type) : option ty :=
  option_map fst (decode_native_type 65 4096 x).

(* Invert the projection once, without reducing the decoder at its full
   depth and node budgets during proof checking. *)
Lemma admitted_native_type_result : forall x T,
  admit_native_type x = Some T -> exists k, decode_native_type 65 4096 x = Some (T,k).
Proof.
  intros x T. unfold admit_native_type. generalize (decode_native_type 65 4096 x).
  intros [[U k]|] E; [|discriminate]. inversion E; subst. now exists k.
Qed.

Theorem admitted_native_type_valid : forall x T,
  admit_native_type x = Some T -> ty_ok T = true.
Proof.
  intros x T E. apply admitted_native_type_result in E as [k D].
  exact (proj1 (native_type_admission_refines 65 4096 x T k D)).
Qed.

(* The native structural equality of admitted type trees is not nominal-name
   equality alone: all observations, extents, signedness and formats matter.
   Re-encoding a successfully decoded type reconstructs the exact raw tree.
   This is independent of the diagnostic string or its lexical ordering. *)
Fixpoint encode_native_type (T : ty) : raw_type :=
  match T with
  | TInt w s => RawInt w (if s then 0 else 1)
  | TValue name ts => RawValue name (map encode_native_type ts)
  | TIndexed U k => RawIndexed (Z.of_nat k) [encode_native_type U]
  | TFloat F => RawFloat (match F with Binary32 => 0 | Binary64 => 1 end)
  end.

Lemma decode_vector_inverse : forall decode,
  (forall n x t k, decode n x = Some (t,k) -> encode_native_type t = x) ->
  forall xs n ts k, decode_type_vector decode n xs = Some (ts,k) ->
  map encode_native_type ts = xs.
Proof.
  intros decode H xs. induction xs as [|x xs IH]; intros n ts k E;
    cbn [decode_type_vector] in E.
  - inversion E; reflexivity.
  - destruct (decode n x) as [[t j]|] eqn:D; [|discriminate].
    destruct (decode_type_vector decode j xs) as [[ys p]|] eqn:V; [|discriminate].
    inversion E; subst. cbn [map]. f_equal.
    + eapply H; eauto.
    + eapply IH; eauto.
Qed.

Theorem native_type_decode_inverse : forall depth n x t k,
  decode_native_type depth n x = Some (t,k) -> encode_native_type t = x.
Proof.
  induction depth as [|depth IH]; intros [|n] x t k E; try discriminate.
  destruct x as [w s|name ts|extent es|f|]; cbn [decode_native_type] in E.
  - unfold pack_type in E. destruct s as [|[|s]]; cbn [decode_int_type] in E; try discriminate.
    + destruct (int_ty_ok w true); inversion E; reflexivity.
    + destruct (int_ty_ok w false); inversion E; reflexivity.
  - destruct ((0 <? String.length name) && (String.length name <=? 4096) && (List.length ts <=? 256)); [|discriminate].
    destruct (decode_type_vector (decode_native_type depth) n ts) as [[Ts j]|] eqn:D; [|discriminate].
    inversion E; subst. cbn [encode_native_type]. f_equal.
    eapply decode_vector_inverse; [exact IH|exact D].
  - destruct es as [|elem [|extra rest]]; try discriminate.
    destruct (0 <? extent)%Z eqn:P; [|discriminate].
    destruct (decode_native_type depth n elem) as [[U j]|] eqn:D; [|discriminate].
    inversion E; subst. cbn [encode_native_type].
    rewrite Z2Nat.id by (apply Z.ltb_lt in P; lia).
    rewrite (IH _ _ _ _ D). reflexivity.
  - unfold pack_type in E. destruct f as [|[|f]]; inversion E; reflexivity.
  - discriminate.
Qed.

Theorem admitted_native_type_inverse : forall x T,
  admit_native_type x = Some T -> encode_native_type T = x.
Proof.
  intros x T E. apply admitted_native_type_result in E as [k D].
  exact (native_type_decode_inverse _ _ _ _ _ D).
Qed.

Theorem admitted_native_type_identity : forall x y T U,
  admit_native_type x = Some T -> admit_native_type y = Some U ->
  (x = y <-> T = U).
Proof.
  intros x y T U X Y. split.
  - intros E. subst y. rewrite X in Y. congruence.
  - intros E. subst U. rewrite <- (admitted_native_type_inverse _ _ X),
      <- (admitted_native_type_inverse _ _ Y). reflexivity.
Qed.

(* Exact node accounting: every successful traversal spends once per
   encountered native variant, including empty value signatures. *)
Fixpoint raw_type_nodes (x : raw_type) : nat :=
  match x with
  | RawValue _ ts | RawIndexed _ ts =>
      S (fold_right (fun t acc => raw_type_nodes t + acc) 0 ts)
  | _ => 1
  end.

Lemma decode_vector_exact_nodes : forall decode,
  (forall n x t k, decode n x = Some (t,k) -> k + raw_type_nodes x = n) ->
  forall xs n ts k, decode_type_vector decode n xs = Some (ts,k) ->
  k + fold_right (fun t acc => raw_type_nodes t + acc) 0 xs = n.
Proof.
  intros decode H xs. induction xs as [|x xs IH]; intros n ts k E;
    cbn [decode_type_vector] in E.
  - inversion E; subst. simpl. lia.
  - destruct (decode n x) as [[t j]|] eqn:D; [|discriminate].
    destruct (decode_type_vector decode j xs) as [[ys p]|] eqn:V; [|discriminate].
    inversion E; subst. cbn [fold_right].
    pose proof (H _ _ _ _ D). pose proof (IH _ _ _ V). lia.
Qed.

Theorem native_type_exact_nodes : forall depth n x t k,
  decode_native_type depth n x = Some (t,k) -> k + raw_type_nodes x = n.
Proof.
  induction depth as [|depth IH]; intros [|n] x t k E; try discriminate.
  destruct x as [w s|name ts|extent es|f|]; cbn [decode_native_type] in E.
  - unfold pack_type in E. destruct (decode_int_type w s); inversion E; subst; simpl; lia.
  - destruct ((0 <? String.length name) && (String.length name <=? 4096) && (List.length ts <=? 256)); [|discriminate].
    destruct (decode_type_vector (decode_native_type depth) n ts) as [[Ts j]|] eqn:D; [|discriminate].
    inversion E; subst. cbn [raw_type_nodes].
    pose proof (decode_vector_exact_nodes _ IH _ _ _ _ D). lia.
  - destruct es as [|elem [|extra rest]]; try discriminate.
    destruct (0 <? extent)%Z; [|discriminate].
    destruct (decode_native_type depth n elem) as [[U j]|] eqn:D; [|discriminate].
    inversion E; subst. cbn [raw_type_nodes fold_right].
    pose proof (IH _ _ _ _ D). lia.
  - unfold pack_type in E. destruct (decode_float_type f); inversion E; subst; simpl; lia.
  - discriminate.
Qed.

Corollary admitted_native_type_node_bound : forall x T,
  admit_native_type x = Some T -> raw_type_nodes x <= 4096.
Proof.
  intros x T E. apply admitted_native_type_result in E as [k D].
  pose proof (native_type_exact_nodes _ _ _ _ _ D). lia.
Qed.

(* Regression examples exercise the malformed native representations. *)
Example native_type_invalid_signedness : admit_native_type (RawInt 32 2) = None.
Proof. reflexivity. Qed.
Example native_type_invalid_float_enum : admit_native_type (RawFloat 2) = None.
Proof. reflexivity. Qed.
Example native_type_invalid_index_arity : admit_native_type (RawIndexed 4 [RawInt 8 0;RawInt 8 0]) = None.
Proof. reflexivity. Qed.
Example native_type_invalid_extent : admit_native_type (RawIndexed (-1)%Z [RawInt 8 0]) = None.
Proof. reflexivity. Qed.
Example native_type_empty_name : admit_native_type (RawValue EmptyString []) = None.
Proof. reflexivity. Qed.
Example native_type_shared_budget :
  decode_native_type 4 2 (RawValue "x"%string [RawInt 8 0;RawInt 8 1]) = None.
Proof. reflexivity. Qed.
Example native_type_depth_budget :
  decode_native_type 1 4 (RawIndexed 4 [RawInt 8 0]) = None.
Proof. reflexivity. Qed.
Example native_type_success :
  decode_native_type 3 4 (RawValue "x"%string [RawIndexed 2 [RawFloat 1];RawInt 8 1]) =
  Some (TValue "x"%string [TIndexed (TFloat Binary64) 2;TInt 8 false],0).
Proof. reflexivity. Qed.
