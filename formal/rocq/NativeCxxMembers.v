(* The size of a class against the sizes of its members.

   A platform of NativeCxxPlatform gives every type a size of its own. Its
   laws relate the sizes of two types in one place only, a row of a map
   (row_holds). C++ relates more: a member that is not a reference is a
   subobject, and the storage of a subobject lies within the storage of its
   object ([intro.object]), so a class is no smaller than such a member.

   `nested` states that for a table of the members of each class. It is a
   premise about the layout of the target, not a law of the record:
   `lopsided` is a platform on which a class is smaller than a member, and
   there room for as many of the member as a sequence of the class may hold
   is refused for the length (`lopsided_reserve`), so what follows below is
   false without the premise (`nested_reserve_not_a_law`).

   What follows from it is that count: as many elements of the member's type
   as an existing sequence of the class holds are within the limit of the
   platform (`nested_count`), so a reserve of that many is asked of the
   allocator and not refused for its length (`nested_reserve`). The one
   reserve of a FrameBuffer in the kernel is such a one: a buffer of
   Proposition is asked for as many elements as a sequence of ArithmeticFact
   holds, and each ArithmeticFact has a Proposition (check.cpp).

   `bounded` keeps the premise, and a platform with one size for every type
   meets it for every table. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxAddressSpace.
Import ListNotations.
Local Open Scope Z_scope.

(* parts c: the types of the members of the class c that are subobjects. *)
Definition nested (E : platform) (parts : sym -> list rty) : Prop :=
  forall c t, In t (parts c) -> object_size E t <= object_size E (RClass c).

(* A count that an existing sequence of the class has is one a sequence of a
   member's type may have. *)
Theorem nested_count : forall E parts c t n k, nested E parts -> In t (parts c) ->
  n * object_size E (RClass c) <= difference_max -> 0 <= k <= n -> k <= max_size E t.
Proof. intros E parts c t n k N I Fits K. exact (existing_length_of E t (RClass c) n k Fits (N c t I) K). Qed.

(* So room for that many is never refused for the length. *)
Theorem nested_reserve : forall E parts c t op m n k, nested E parts -> In t (parts c) ->
  Z.of_nat n * object_size E (RClass c) <= difference_max -> 0 <= k <= Z.of_nat n ->
  forall a l, demand_of E op (Reserve t m k) <> Invalid a l.
Proof. intros E parts c t op m n k N I Fits K. exact (existing_reserve E op t (RClass c) m n k Fits (N c t I) K). Qed.

Theorem plain_nested : forall parts, nested plain_platform parts.
Proof. intros parts c t _. vm_compute. intro H. discriminate H. Qed.

Theorem bounded_nested : forall E parts, nested E parts -> nested (bounded E) parts.
Proof. intros E parts N c t I. exact (N c t I). Qed.

(* The laws of a platform do not give it. On this one the class 1 has 16
   bytes and every other type 32, and the limit of a sequence is what fits the
   greatest distance, as in libstdc++. *)
Definition lop_size (t : rty) : Z := match t with RClass 1%positive => 16 | _ => 32 end.
Lemma lop_size_cases : forall t, lop_size t = 16 \/ lop_size t = 32.
Proof.
  intros t. destruct t; try (right; reflexivity).
  match goal with c : sym |- _ => destruct c end; [right|right|left]; reflexivity.
Qed.

Definition lopsided : platform.
Proof.
  refine {| object_size := lop_size; object_alignment := fun _ => 16;
     row_size := fun _ _ => 64; row_alignment := fun _ _ => 16; shared_size := 32; shared_alignment := 16;
     max_size := fun t => difference_max / lop_size t; text_limit := difference_max - 1; inline_text := 15;
     spare := fun _ => 0; grown := fun _ wanted => 2 * wanted; buffer := fun _ => false;
     refuses := fun _ _ _ => false; turn := fun n => n |}; intros;
    repeat match goal with
    | t : rty |- _ => destruct (lop_size_cases t) as [Size|Size]; rewrite Size; clear Size t
    end;
    first [exists 4; split; [lia | reflexivity] | exists 1; reflexivity | exists 2; reflexivity
      | vm_compute; intuition discriminate].
Defined.

Theorem lopsided_not_nested : ~ nested lopsided (fun _ => [RStr]).
Proof.
  intros N. specialize (N 1%positive RStr (or_introl eq_refl)). vm_compute in N. apply N. reflexivity.
Qed.

(* There a sequence of the class may have a count for which room for as many
   of the member is refused for the length. *)
Theorem lopsided_reserve : exists n, 0 <= n /\
  n * object_size lopsided (RClass 1%positive) <= difference_max /\
  forall op m, demand_of lopsided op (Reserve RStr m n) = Invalid n (max_size lopsided RStr).
Proof.
  exists (difference_max / 16). split; [vm_compute; intro H; discriminate H|].
  split; [vm_compute; intro H; discriminate H|].
  intros op m. cbn [demand_of].
  replace (max_size lopsided RStr <? difference_max / 16) with true by (vm_compute; reflexivity).
  reflexivity.
Qed.

(* So nested_reserve without its premise is false. The count is never
   computed: it is the number of the statement above, taken as given. *)
Theorem nested_reserve_not_a_law : ~ (forall E c t op m n k,
  Z.of_nat n * object_size E (RClass c) <= difference_max -> 0 <= k <= Z.of_nat n ->
  forall a l, demand_of E op (Reserve t m k) <> Invalid a l).
Proof.
  intros H. destruct lopsided_reserve as [z [Pos [Fits Refused]]].
  refine (H lopsided 1%positive RStr 0%nat 0%nat (Z.to_nat z) z _ _ _ _ (Refused 0%nat 0%nat));
    rewrite (Z2Nat.id z Pos); [exact Fits | lia].
Qed.
