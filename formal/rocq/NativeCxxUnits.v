(* The arguments of a call as units ([expr.call]/8): each unit evaluates its
   argument and then initializes its parameter from it, and the units run one
   after the other in the order the platform chooses. A by-value parameter is
   initialized where its argument was evaluated: the copy may ask for storage,
   and a move empties the object it moves from before the next unit starts.

   The interpreter needs the units and idempotence of integer conversion.
   NativeCxxUnitRules proves their effects and order properties separately. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxOperands.
Import ListNotations.
Local Open Scope exec_scope.

(* ------------------------------------------------------------------------ *)
(* A conversion converts what it gave to itself.                            *)

Lemma centered_mod : forall b z, (centered b z mod 2 ^ b = z mod 2 ^ b)%Z.
Proof.
  intros b z. unfold centered. destruct (Z.ltb_spec b 0) as [N|N].
  - rewrite (Z.pow_neg_r 2 b N), !Z.mod_0_r. rewrite (Z.pow_neg_r 2 (b - 1)) by lia.
    destruct (z <? 0)%Z; lia.
  - assert (P : (0 < 2 ^ b)%Z) by (apply Z.pow_pos_nonneg; lia).
    destruct (z mod 2 ^ b <? 2 ^ (b - 1))%Z.
    + apply Z.mod_mod. lia.
    + replace (z mod 2 ^ b - 2 ^ b)%Z with (z mod 2 ^ b + (-1) * 2 ^ b)%Z by lia.
      rewrite Z_mod_plus_full. apply Z.mod_mod. lia.
Qed.
(* What convert gives to an integer outside the type. *)
Definition outside (k : ikind) (z : Z) : Z :=
  match k with KBool => 1 | KChar => centered 8 z | KI b => centered b z | KU b => modular b z | KLiteral => z end.
Lemma outside_idem : forall k z, outside k (outside k z) = outside k z.
Proof.
  intros [| |b|b|] z; cbn [outside]; try reflexivity.
  - unfold centered at 1. rewrite centered_mod. reflexivity.
  - unfold centered at 1. rewrite centered_mod. reflexivity.
  - unfold modular. destruct (Z.eq_dec (2 ^ b) 0) as [E|E]; [rewrite E, !Z.mod_0_r; reflexivity | apply Z.mod_mod; exact E].
Qed.
Lemma convert_idem : forall k z, convert k (convert k z) = convert k z.
Proof.
  intros k z. change (convert k z) with (if in_kind k z then z else outside k z).
  change (convert k ?y) with (if in_kind k y then y else outside k y).
  destruct (in_kind k z) eqn:I; [rewrite I; reflexivity|].
  destruct (in_kind k (outside k z)); [reflexivity | apply outside_idem].
Qed.
Lemma convert_in : forall k z, in_kind k z = true -> convert k z = z.
Proof. intros k z I. change (convert k z) with (if in_kind k z then z else outside k z). rewrite I. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* Units.                                                                   *)

(* How the callee takes what an operand gives. *)
Inductive taking : Type := ByReference | ByValue (t : rty).
(* The parameter is initialized where its argument was evaluated. *)
Definition settle (E : platform) (layout : sym -> option (list (sym * rty * option value))) (m : taking) (r : rv) : exec rv :=
  match m with ByReference => ret r | ByValue t => v <- into E layout t r ; ret (RVal v) end.
(* Successful scalar initialization preserves the store and counter
   by scalar_settle_still. *)
Definition scalar_type (t : rty) : bool :=
  match t with RInt _ | REnum _ | RPtr | RSpan | ROrder | RUnit => true | _ => false end.
(* A nominally scalar parameter need not receive a scalar object.
   Inspecting a span never copies its source. Other lvalue conversions
   can copy storage or encounter an empty box before conversion fails. *)
Definition parameter_role (r : role) (m : taking) : role :=
  match m, r with
  | ByReference, _ => r
  | ByValue RSpan, Name => Name
  | ByValue (RInt _), Constant => Constant
  | _, _ => Action
  end.
Definition unit_kind (u : operand) (m : taking) : role :=
  match m with ByReference => kind u | ByValue t => parameter_role (kind u) (ByValue t) end.
Definition unit_of (E : platform) (layout : sym -> option (list (sym * rty * option value))) (u : operand) (m : taking) : operand :=
  Operand (unit_kind u m) (r <- act u ; settle E layout m r) (spent u).
