(* CoreLimits in context.hpp. On the 32-byte, 8-aligned ABI the
   six unsigned members occupy bytes [0,28). No type punning and no
   read of the trailing padding. The adapter owes this layout, object
   identity, the live generation and the contents of the physical block. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxPlatform NativeCxxRepresentation
  NativeKernelObjects NativeKernelEncoding NativeKernelInterface.
Import ListNotations.
Local Open Scope Z_scope.

Record region := Region {
  address : Z;
  region_size : Z;
  lifetime : option nat;
  octet : Z -> option Z
}.

(* Pointer to a CoreLimits within its enclosing live allocation. *)
Record reference := Ref { offset : Z; stamp : nat }.

Definition readable b p :=
  match lifetime b with
  | None => false
  | Some n =>
      Nat.eqb n (stamp p) && (0 <? address b) && (region_size b <=? difference_max) &&
      (address b + region_size b <=? size_max + 1) &&
      (0 <=? offset p) && (offset p + 32 <=? region_size b) &&
      ((address b + offset p) mod 8 =? 0)
  end.

Fixpoint bytes_at (f : Z -> option Z) (a : Z) (count : nat) : option (list Z) :=
  match count with
  | O => Some []
  | S k =>
      match f a with
      | Some z => if (0 <=? z) && (z <? 256) then
          option_map (cons z) (bytes_at f (a + 1) k) else None
      | None => None
      end
  end.

Definition load_word (low : bool) b p off count :=
  option_map (fun bs => spelled (if low then bs else rev bs))
    (bytes_at (octet b) (address b + offset p + off) count).

Definition decode (low : bool) b p :=
  if readable b p then
    match load_word low b p 0 8, load_word low b p 8 4, load_word low b p 12 4,
          load_word low b p 16 4, load_word low b p 20 4, load_word low b p 24 4 with
    | Some a, Some d, Some t, Some m, Some f, Some k =>
        Some (Limits a (Z.to_nat d) (Z.to_nat t) (Z.to_nat m) (Z.to_nat f) (Z.to_nat k))
    | _,_,_,_,_,_ => None
    end
  else None.

(* Independently load just the member read by the first if in check. *)
Definition rejected_depth low b p :=
  if readable b p then option_map (fun n => n =? 4294967295) (load_word low b p 8 4)
  else None.

Lemma bytes_exact : forall f n a bs, bytes_at f a n = Some bs ->
  length bs = n /\ Forall byte_value bs /\
  forall i z, nth_error bs i = Some z -> f (a + Z.of_nat i) = Some z.
Proof.
  intros f n. induction n as [|n IH]; intros a bs Read.
  - injection Read as <-. split;[reflexivity|]. split;[constructor|]. intros [] z; discriminate.
  - cbn [bytes_at] in Read. destruct (f a) as [z|] eqn:At; [|discriminate].
    destruct ((0 <=? z) && (z <? 256)) eqn:B;[|discriminate].
    destruct (bytes_at f (a+1) n) as [tail|] eqn:T;[|discriminate].
    injection Read as <-. destruct (IH _ _ T) as [Len [Good All]].
    split;[cbn; now rewrite Len|]. split.
    + constructor;[|exact Good]. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in B. exact B.
    + intros [|i] w Hit.
      * injection Hit as <-. now rewrite Z.add_0_r.
      * replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. now apply All.
Qed.

Lemma load_range : forall low b p off n z, load_word low b p off n = Some z ->
  0 <= z < 2 ^ (8 * Z.of_nat n).
Proof.
  intros * Read. unfold load_word in Read.
  destruct (bytes_at _ _ _) as [bs|] eqn:At; [|discriminate].
  injection Read as <-. destruct (bytes_exact _ _ _ _ At) as [<- [Good _]].
  destruct low;[now apply spelled_range|].
  pose proof (spelled_range _ (Forall_rev Good)) as R. now rewrite length_rev in R.
Qed.

(* This entails bounds and alignment for each member access, including
   the final byte of a member, not only the address of the header. *)
Theorem member_bounds : forall b p, readable b p = true ->
  lifetime b = Some (stamp p) /\
  forall off width, In (off,width) [(0,8);(8,4);(12,4);(16,4);(20,4);(24,4)] ->
    let a := address b + offset p + off in
    a mod width = 0 /\ address b <= a /\ a + width <= address b + region_size b /\
    0 < a /\ a + width - 1 <= size_max.
Proof.
  intros b p. unfold readable. destruct (lifetime b) as [g|];[|discriminate].
  rewrite !andb_true_iff, Nat.eqb_eq, Z.ltb_lt, !Z.leb_le, Z.eqb_eq.
  intros [[[[[[-> Pos] Size] Top] Start] End] Aligned].
  split;[reflexivity|]. intros off width Member. cbv zeta.
  pose proof (Z.div_mod (address b + offset p) 8 ltac:(discriminate)) as Eq.
  cbn [In] in Member. repeat destruct Member as [Pair|Member]; try contradiction;
    injection Pair as <- <-.
  all: split; [apply Z.mod_divide; [discriminate|]|repeat split; lia].
  all: match goal with
    | |- (8 | ?a + 0) => exists (a / 8); lia
    | |- (4 | ?a + ?j) => let k := eval compute in (j / 4) in
      exists (2 * (a / 8) + k); lia
  end.
Qed.

Theorem decoded_limits : forall low b p L, decode low b p = Some L ->
  readable b p = true /\ limits_fit L /\
  load_word low b p 8 4 = Some (Z.of_nat (max_term_depth L)) /\
  rejected_depth low b p = Some (Z.of_nat (max_term_depth L) =? 4294967295).
Proof.
  intros * Read. unfold decode in Read.
  destruct (readable b p) eqn:Live;[|discriminate].
  repeat match type of Read with
  | context [load_word ?l ?m ?r ?o ?n] =>
      let H := fresh "Load" in let z := fresh "z" in
      destruct (load_word l m r o n) as [z|] eqn:H;[pose proof (load_range _ _ _ _ _ _ H)|discriminate]
  end.
  injection Read as <-. split; [reflexivity|].
  unfold rejected_depth. rewrite Live.
  unfold limits_fit, fits_index, fits_word.
  cbn [max_normalization_steps max_term_depth max_polynomial_terms max_monomial_degree
    max_arithmetic_facts max_certificate_nodes].
  rewrite !Z2Nat.id by lia. repeat split; try lia; try congruence.
  match goal with H : load_word _ _ _ 8 4 = _ |- _ => now rewrite H end.
Qed.

Theorem depth_branch : forall low b p L flag,
  decode low b p = Some L -> rejected_depth low b p = Some flag ->
  if flag then Z.of_nat (max_term_depth L) = 4294967295
  else Z.of_nat (S (max_term_depth L)) < 2 ^ 32.
Proof.
  intros * Read Branch.
  destruct (decoded_limits _ _ _ _ Read) as [_ [[_ [Fit _]] [_ Guard]]].
  rewrite Guard in Branch. injection Branch as <-.
  unfold fits_index in Fit. destruct (Z.eqb_spec (Z.of_nat (max_term_depth L)) 4294967295); lia.
Qed.

Example stale_limits : forall f, decode true (Region 64 32 (Some 1%nat) f) (Ref 0 0) = None.
Proof. reflexivity. Qed.
Example truncated_limits : forall f, decode true (Region 64 31 (Some 0%nat) f) (Ref 0 0) = None.
Proof. reflexivity. Qed.
Example padding_not_read :
  decode true (Region 64 32 (Some 0%nat) (fun a => if a <? 92 then Some 0 else None)) (Ref 0 0)
  = Some (Limits 0 0 0 0 0 0).
Proof. reflexivity. Qed.
Example reject_maximum :
  rejected_depth false (Region 64 32 (Some 0%nat) (fun _ => Some 255)) (Ref 0 0) = Some true.
Proof. reflexivity. Qed.
