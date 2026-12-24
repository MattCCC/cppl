(* The Builder of kernel/src/linear.cpp: the order of the keys of its maps,
   what a lookup and an insertion do to its tables, the changes of its cell
   that keep it the model's state, and the steps that run its members. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear.
From CppL Require NativeTermOrder NativeTermIdentity.
From CppL Require NativeCxxSearch NativeCxxDirected.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).
Abbreviation fuel_header name nth := ltac:(function_number "kernel/include/cppl/kernel/builder_fuel.hpp" name nth) (only parsing).

(* ------------------------------------------------------------------------ *)
(* The order of the keys.                                                   *)

Definition enc_key (k : nat * bool * term) : value := let '(w, s, t) := k in enc_typed w s t.
Definition key_fits (k : nat * bool * term) : Prop := let '(w, s, t) := k in fits_width w /\ term_fits t.
Definition key_lt (a b : nat * bool * term) : Prop :=
  let '(w, s, t) := a in let '(w', s', t') := b in key_less w s t w' s' t'.
(* TypedTermOrder::operator(), decision by decision. *)
Definition key_ltb (a b : nat * bool * term) : bool :=
  let '(w, s, t) := a in let '(w', s', t') := b in
  if Nat.eqb w w' then
    if Bool.eqb s s' then match tcmp t t' with Lt => true | _ => false end else Nat.ltb (sign_number s) (sign_number s')
  else Nat.ltb w w'.
Definition same_key (a b : nat * bool * term) : bool := let '(w, s, t) := a in let '(w', s', t') := b in key_eqb w s t w' s' t'.

Lemma key_ltb_lt : forall a b, key_ltb a b = true <-> key_lt a b.
Proof.
  intros [[w s] t] [[w' s'] t']. unfold key_ltb, key_lt, key_less.
  destruct (Nat.eqb_spec w w') as [<-|W].
  - destruct s, s'; cbn [Bool.eqb sign_number Nat.ltb Nat.leb]; destruct (tcmp t t'); split; intros H;
      first [ discriminate H | reflexivity
            | right; split; [reflexivity | first [left; lia | right; split; reflexivity]]
            | destruct H as [H|[_ [H|[H1 H2]]]]; first [lia | discriminate | reflexivity] ].
  - rewrite Nat.ltb_lt. split; [intros H; left; exact H | intros [H|[H _]]; [exact H | contradiction]].
Qed.
Lemma key_lt_irrefl : forall a, ~ key_lt a a.
Proof.
  intros [[w s] t] H. destruct H as [H|[_ [H|[_ H]]]]; [lia | lia | rewrite NativeTermOrder.term_compare_self in H; discriminate].
Qed.
Lemma key_lt_trans : forall a b c, key_lt a b -> key_lt b c -> key_lt a c.
Proof.
  intros [[w s] t] [[w' s'] t'] [[w'' s''] t'']. unfold key_lt, key_less.
  intros [H1|[E1 [H1|[F1 H1]]]] [H2|[E2 [H2|[F2 H2]]]]; subst; try (left; lia);
    right; split; try reflexivity; try (left; lia).
  right. split; [reflexivity | eapply NativeTermOrder.term_compare_trans; eassumption].
Qed.
Lemma key_lt_total : forall a b, key_lt a b \/ a = b \/ key_lt b a.
Proof.
  intros [[w s] t] [[w' s'] t']. unfold key_lt, key_less.
  destruct (Nat.lt_total w w') as [H|[<-|H]]; [left; left; exact H | | right; right; left; exact H].
  destruct s, s'; cbn [sign_number];
    try solve [left; right; split; [reflexivity | left; lia] | right; right; right; split; [reflexivity | left; lia]].
  all: destruct (tcmp t t') eqn:C.
  all: first [ apply NativeTermIdentity.term_compare_equal_exact in C; subst; right; left; reflexivity
             | left; right; split; [reflexivity | right; split; reflexivity]
             | right; right; right; split; [reflexivity | right; split; [reflexivity|]];
               rewrite NativeTermOrder.term_compare_reverse, C; reflexivity ].
Qed.
Lemma key_lt_asym : forall a b, key_lt a b -> ~ key_lt b a.
Proof. intros a b H K. exact (key_lt_irrefl a (key_lt_trans _ _ _ H K)). Qed.
Lemma same_key_eq : forall a b, same_key a b = true <-> a = b.
Proof.
  intros [[w s] t] [[w' s'] t']. unfold same_key, key_eqb. rewrite !andb_true_iff, Nat.eqb_eq, NativeTermIdentity.term_eqb_exact.
  split; [intros [[-> B] ->]; apply Bool.eqb_prop in B; subst; reflexivity|].
  intros E. injection E as -> -> ->. repeat split. apply Bool.eqb_reflx.
Qed.
Lemma same_key_refl : forall a, same_key a a = true.
Proof. intros. apply same_key_eq. reflexivity. Qed.
Lemma same_key_lt : forall a b, key_lt a b -> same_key a b = false.
Proof.
  intros a b H. destruct (same_key a b) eqn:E; [|reflexivity]. apply same_key_eq in E. subst. exfalso. exact (key_lt_irrefl _ H).
Qed.
Lemma key_ltb_false : forall a b, key_ltb a b = false <-> ~ key_lt a b.
Proof. intros. rewrite <- key_ltb_lt. destruct (key_ltb a b); split; congruence. Qed.

(* ------------------------------------------------------------------------ *)
(* TypedTermOrder::operator().                                              *)

(* The built-in < on two enumerators of one scoped enumeration compares their values. *)
Lemma wp_less_enums : forall refuse e a b (Q : state -> value -> Prop) E s,
  Q s (VBool (a <? b)%Z) -> wp (binary refuse BLt (VEnum e a) (VEnum e b)) Q E s.
Proof. intros refuse e a b Q E s H. unfold binary. rewrite Pos.eqb_refl. apply wp_ret. exact H. Qed.

Section Order.
Hypothesis compare_ok : compare_refines.

Lemma compare_rule : forall refuse a b t u M n,
  below n M -> gives M a (enc_of_term t) -> gives M b (enc_of_term u) -> term_fits t -> term_fits u ->
  pure (kernel refuse (arithmetic_function "compare" 0) [a; b]) M n (yields (VOrder (tcmp t u))) only_allocation.
Proof. exact compare_ok. Qed.
#[local] Hint Resolve compare_rule : kernel_specs.
Ltac enum_less := lazymatch goal with |- wp (binary _ BLt (VEnum _ _) (VEnum _ _)) _ _ _ => apply wp_less_enums; cbv beta iota end.
Ltac order_run := repeat ((repeat (first [enum_less | step])); try (split_if; try (exfalso; congruence))).

Lemma typed_order_spec : forall refuse k k' M n,
  below n M -> key_fits k -> key_fits k' ->
  pure (kernel refuse (here "TypedTermOrder::operator()" 0)
          [RVal (VObj C_TypedTermOrder []); RVal (enc_key k); RVal (enc_key k')]) M n
    (yields (VBool (key_ltb k k'))) only_allocation.
Proof.
  intros refuse [[w s] t] [[w' s'] t'] M n B [W T] [W' T']. unfold enc_key, enc_typed, enc_int. numerals.
  enter. repeat bind. order_run.
  all: leave; unfold yields, key_ltb; destruct (Nat.eqb_spec w w'); try lia;
    destruct s, s'; cbn [Bool.eqb sign_number] in *; try discriminate; try reflexivity; booleans.
Qed.

(* The comparison a map of the Builder runs. *)
Definition typed_comparator (less : precedes) : Prop :=
  forall a b M n, below n M -> key_fits a -> key_fits b ->
    pure (less (enc_key a) (enc_key b)) M n (fun x => x = key_ltb a b) only_allocation.
Lemma typed_map_order : forall refuse us,
  for_class C_TypedTermOrder us = Some (here "TypedTermOrder::operator()" 0) ->
  typed_comparator (map_order (kernel refuse) us (Some C_TypedTermOrder)).
Proof.
  intros refuse us F a b M n B A Bk. unfold map_order. cbv beta iota. rewrite F.
  unfold pure. apply wp_chain. eapply wp_pure; [apply typed_order_spec; assumption | |].
  - intros n' r L Y. unfold yields in Y. subst r. apply wp_chain. unfold read. apply wp_ret. apply wp_truthy_bool.
    unfold returns. cbn [memory next]. split; [reflexivity | split; [exact L | reflexivity]].
  - intros n' e L X. unfold returns. cbn [memory next]. split; [reflexivity | split; [exact L | exact X]].
Qed.

(* The same on the two keys where they are: the key of a row of a table and
   the key a member of the table was given. *)
Lemma typed_order_at : forall refuse a b k k' M n,
  below n M -> gives M a (enc_key k) -> gives M b (enc_key k') -> key_fits k -> key_fits k' ->
  pure (kernel refuse (here "TypedTermOrder::operator()" 0) [RVal (VObj C_TypedTermOrder []); a; b]) M n
    (yields (VBool (key_ltb k k'))) only_allocation.
Proof.
  intros refuse a b [[w s] t] [[w' s'] t'] M n B A1 A2 [W T] [W' T']. unfold enc_key, enc_typed, enc_int in *. numerals.
  enter. cbn [located]. apply pure_cell; [below_tac|]. intros M1 p1 n1 B1 Ln X1 F1.
  repeat bind. order_run.
  all: leave; unfold yields, key_ltb; destruct (Nat.eqb_spec w w'); try lia;
    destruct s, s'; cbn [Bool.eqb sign_number] in *; try discriminate; try reflexivity; booleans.
Qed.
(* The comparison a member of a table of the Builder runs. *)
Lemma typed_map_compare : forall refuse us,
  for_class C_TypedTermOrder us = Some (here "TypedTermOrder::operator()" 0) ->
  NativeCxxDirected.compares_at (nat * bool * term) enc_key key_fits key_ltb (map_compare (kernel refuse) us C_TypedTermOrder).
Proof.
  intros refuse us F a b x y M n B A Bk Fx Fy. unfold map_compare. rewrite F.
  unfold pure. apply wp_chain. eapply wp_pure; [exact (typed_order_at refuse a b x y M n B A Bk Fx Fy) | |].
  - intros n' r L Y. unfold yields in Y. subst r. apply wp_chain. unfold read. apply wp_ret. apply wp_truthy_bool.
    unfold returns. cbn [memory next]. split; [reflexivity | split; [exact L | reflexivity]].
  - intros n' e L X. unfold returns. cbn [memory next]. split; [reflexivity | split; [exact L | exact X]].
Qed.
End Order.

(* ------------------------------------------------------------------------ *)
(* Searching a table.                                                       *)

(* The keys below a key, and whether it is there. *)
Definition keys_below (k : nat * bool * term) (ks : list (nat * bool * term)) : nat :=
  List.length (filter (fun k' => key_ltb k' k) ks).
Definition key_in (k : nat * bool * term) (ks : list (nat * bool * term)) : bool := existsb (same_key k) ks.

Lemma same_key_gt : forall a b, key_lt b a -> same_key a b = false.
Proof.
  intros a b H. destruct (same_key a b) eqn:E; [|reflexivity]. apply same_key_eq in E. subst. exfalso. exact (key_lt_irrefl _ H).
Qed.
Lemma keys_above_none : forall k ks, Forall (key_lt k) ks -> keys_below k ks = 0 /\ key_in k ks = false.
Proof.
  intros k ks H. induction H as [|k' ks H1 H2 IH]; [split; reflexivity|].
  destruct IH as [IH1 IH2]. unfold keys_below, key_in in *. cbn [filter existsb].
  replace (key_ltb k' k) with false by (symmetry; apply key_ltb_false; apply key_lt_asym; exact H1).
  rewrite (same_key_lt _ _ H1). cbn [orb]. split; assumption.
Qed.
(* Keys above one at most k are above k. *)
Lemma keys_above_le : forall k k1 ks, Forall (key_lt k1) ks -> key_lt k k1 \/ k = k1 -> Forall (key_lt k) ks.
Proof.
  intros k k1 ks F [H|<-]; [|exact F]. rewrite Forall_forall in *. intros x Hx. eapply key_lt_trans; [exact H | apply F, Hx].
Qed.
Lemma key_not_below : forall k k1, key_ltb k1 k = false -> key_lt k k1 \/ k = k1.
Proof.
  intros k k1 H. apply key_ltb_false in H. destruct (key_lt_total k k1) as [K|[K|K]]; [left | right | contradiction]; exact K.
Qed.

Lemma wp_position_keys : forall less rows ks k i (Q : state -> nat * bool -> Prop) E M n,
  typed_comparator less -> below n M -> map fst rows = map enc_key ks -> StronglySorted key_lt ks ->
  every key_fits ks -> key_fits k ->
  (forall n', n <= n' -> Q (State M n') (i + keys_below k ks, key_in k ks)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (position less (enc_key k) rows i) Q E (State M n).
Proof.
  intros less rows. induction rows as [|[k0 v0] rows IH]; intros [|k1 ks] k i Q E M n C B Hm Hs F K HQ HE;
    cbn [map fst] in Hm; try discriminate Hm.
  - cbn [position]. apply wp_ret. specialize (HQ n (le_n n)). unfold keys_below, key_in in HQ.
    cbn [filter existsb List.length] in HQ. rewrite Nat.add_0_r in HQ. exact HQ.
  - injection Hm as -> Hm. cbn [every] in F. destruct F as [F1 F]. apply StronglySorted_inv in Hs as [Hs Hk].
    cbn [position]. apply wp_chain. eapply wp_pure; [exact (C k1 k M n B F1 K) | | ].
    2: { intros n' e L X. apply HE; [exact L | exact X]. }
    intros n' x L X. cbv beta in X. subst x. destruct (key_ltb k1 k) eqn:Lt.
    + apply (IH ks k (S i) Q E M n'); [exact C | eapply below_later; [exact B | exact L] | exact Hm | exact Hs | exact F | exact K | | ].
      * intros n'' L'. replace (S i + keys_below k ks, key_in k ks) with (i + keys_below k (k1 :: ks), key_in k (k1 :: ks)).
        { apply HQ. lia. }
        apply key_ltb_lt in Lt. unfold keys_below, key_in. cbn [filter existsb]. rewrite (same_key_gt _ _ Lt).
        rewrite (proj2 (key_ltb_lt _ _) Lt). cbn [List.length orb]. f_equal. lia.
      * intros n'' x L' X. apply HE; [lia | exact X].
    + apply wp_chain. eapply wp_pure; [exact (C k k1 M n' (below_later _ _ _ B L) K F1) | |].
      2: { intros n'' e L' X. apply HE; [lia | exact X]. }
      intros n'' y L' Y. cbv beta in Y. subst y. apply wp_ret.
      pose proof (key_not_below k k1 Lt) as Hle. pose proof (keys_above_le k k1 ks Hk Hle) as Fk.
      destruct (keys_above_none k ks Fk) as [B1 B2].
      replace (i, negb (key_ltb k k1)) with (i + keys_below k (k1 :: ks), key_in k (k1 :: ks)); [apply HQ; lia|].
      unfold keys_below, key_in in *. cbn [filter existsb]. rewrite Lt, B1, B2. cbn [List.length]. rewrite Nat.add_0_r, orb_false_r.
      destruct Hle as [H|<-].
      * rewrite (same_key_lt _ _ H), (proj2 (key_ltb_lt _ _) H). reflexivity.
      * rewrite same_key_refl. replace (key_ltb k k) with false by (symmetry; apply key_ltb_false, key_lt_irrefl). reflexivity.
Qed.

(* A table searched as the platform names the comparisons (NativeCxxDirected):
   the order is a strict weak one, and on sorted keys the search ends at the
   row the search along the rows ends at. *)
Lemma typed_weak_order : NativeCxxSearch.weak_order (nat * bool * term) key_fits key_ltb.
Proof.
  split; [intros a _; apply key_ltb_false, key_lt_irrefl|]. split.
  - intros a b c _ _ _ E F. apply key_ltb_lt in E, F. apply key_ltb_lt. exact (key_lt_trans a b c E F).
  - intros a b c _ _ _ Ab Ba Bc Cb. apply key_ltb_false in Ab, Ba, Bc, Cb.
    assert (a = b) as -> by (destruct (key_lt_total a b) as [H|[H|H]]; [contradiction | exact H | contradiction]).
    split; apply key_ltb_false; assumption.
Qed.
Lemma sorted_ltb : forall ks, StronglySorted key_lt ks -> StronglySorted (fun x y => key_ltb x y = true) ks.
Proof.
  intros ks S. induction S as [|a l S IH Hd]; constructor; [exact IH|].
  eapply Forall_impl; [|exact Hd]. intros b L. apply key_ltb_lt. exact L.
Qed.
Lemma seat_keys : forall k ks, StronglySorted key_lt ks ->
  seat (nat * bool * term) key_ltb k ks = (keys_below k ks, key_in k ks).
Proof.
  intros k ks. induction ks as [|k1 ks IH]; intros S; [reflexivity|].
  apply StronglySorted_inv in S as [S F]. cbn [seat]. unfold keys_below, key_in in *. cbn [filter existsb].
  destruct (key_ltb k1 k) eqn:Lt.
  - rewrite (IH S). cbn [fst snd List.length]. apply key_ltb_lt in Lt. rewrite (same_key_gt _ _ Lt). reflexivity.
  - pose proof (key_not_below k k1 Lt) as Hle. destruct (keys_above_none k ks (keys_above_le k k1 ks F Hle)) as [B1 B2].
    unfold keys_below, key_in in B1, B2. rewrite B1, B2, orb_false_r. f_equal.
    destruct Hle as [H|<-].
    + rewrite (same_key_lt _ _ H), (proj2 (key_ltb_lt _ _) H). reflexivity.
    + rewrite same_key_refl. replace (key_ltb k k) with false by (symmetry; apply key_ltb_false, key_lt_irrefl). reflexivity.
Qed.
(* The search of the rows of a table in the store, for the key where it is.
   `count` is the number of the rows however it is written. *)
Lemma wp_find_row_keys : forall refuse less p key o kt wt rows ks k count (Q : state -> nat * bool -> Prop) E M n,
  NativeCxxDirected.compares_at (nat * bool * term) enc_key key_fits key_ltb less -> below n M ->
  fetch M p = Some (VMap o kt wt rows) -> gives M key (enc_key k) ->
  map fst rows = map enc_key ks -> StronglySorted key_lt ks -> every key_fits ks -> key_fits k ->
  count = List.length rows ->
  (forall n', n <= n' -> Q (State M n') (keys_below k ks, key_in k ks)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (find_row refuse less p key count) Q E (State M n).
Proof.
  intros refuse less p key o kt wt rows ks k count Q E M n C B Fp G Hm So F Fk -> HQ HE.
  eapply (NativeCxxDirected.wp_find_row refuse _ enc_key key_fits key_ltb typed_weak_order);
    [exact C | exact B | exact Fp | exact G | exact Hm | apply every_forall; exact F | exact Fk | exact (sorted_ltb ks So) | | exact HE].
  intros n' L. rewrite (seat_keys k ks So). exact (HQ n' L).
Qed.
(* The comparisons a library repeats once it has the storage of a new row,
   for a key the table lacks. *)
Lemma wp_again_keys : forall refuse less p key o kt wt rows ks k count (Q : state -> bounds -> Prop) E M n,
  NativeCxxDirected.compares_at (nat * bool * term) enc_key key_fits key_ltb less -> below n M ->
  fetch M p = Some (VMap o kt wt rows) -> gives M key (enc_key k) ->
  map fst rows = map enc_key ks -> StronglySorted key_lt ks -> every key_fits ks -> key_fits k ->
  key_in k ks = false -> count = List.length rows ->
  (forall n' b, n <= n' -> Q (State M n') b) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (again refuse count (ask_row less p key)
        (Bounds (keys_below k ks) (keys_below k ks) (keys_below k ks) (keys_below k ks))) Q E (State M n).
Proof.
  intros refuse less p key o kt wt rows ks k count Q E M n C B Fp G Hm So F Fk Miss -> HQ HE.
  pose proof (NativeCxxDirected.wp_again_row refuse _ enc_key key_fits key_ltb typed_weak_order less p key o kt wt rows ks k Q E M n
                C B Fp G Hm (proj1 (every_forall _ _ _) F) Fk (sorted_ltb ks So)) as R.
  rewrite (seat_keys k ks So) in R. cbn [fst snd] in R. exact (R Miss HQ HE).
Qed.

Lemma sorted_key_at : forall ks k, StronglySorted key_lt ks -> key_in k ks = true -> nth_error ks (keys_below k ks) = Some k.
Proof.
  induction ks as [|k1 ks IH]; intros k S H; [discriminate H|]. apply StronglySorted_inv in S as [S F].
  unfold key_in, keys_below in *. cbn [existsb filter] in *. destruct (key_ltb k1 k) eqn:Lt.
  - apply key_ltb_lt in Lt. rewrite (same_key_gt _ _ Lt) in H. cbn [orb List.length nth_error] in *. apply IH; assumption.
  - pose proof (key_not_below k k1 Lt) as Hle. destruct (keys_above_none k ks (keys_above_le k k1 ks F Hle)) as [B1 B2].
    unfold keys_below, key_in in B1, B2. rewrite B1. rewrite B2, orb_false_r in H. apply same_key_eq in H. subst. reflexivity.
Qed.

Lemma sorted_insert_key : forall ks k, StronglySorted key_lt ks -> key_in k ks = false ->
  StronglySorted key_lt (insert_at (keys_below k ks) k ks).
Proof.
  induction ks as [|k1 ks IH]; intros k S H; [unfold insert_at; cbn; repeat constructor|].
  apply StronglySorted_inv in S as [S F]. unfold key_in, keys_below in *. cbn [existsb filter] in *.
  apply orb_false_iff in H as [H1 H2]. destruct (key_ltb k1 k) eqn:Lt.
  - apply key_ltb_lt in Lt. cbn [List.length]. unfold insert_at in *. cbn [firstn skipn app]. constructor; [apply IH; assumption|].
    rewrite Forall_forall in *. intros x Hx. apply in_app_or in Hx as [Hx|[<-|Hx]].
    + apply F. rewrite <- (firstn_skipn (List.length (filter (fun k' => key_ltb k' k) ks)) ks). apply in_or_app. left. exact Hx.
    + exact Lt.
    + apply F. rewrite <- (firstn_skipn (List.length (filter (fun k' => key_ltb k' k) ks)) ks). apply in_or_app. right. exact Hx.
  - pose proof (key_not_below k k1 Lt) as Hle. assert (Hlt : key_lt k k1) by (destruct Hle as [K|<-]; [exact K | rewrite same_key_refl in H1; discriminate]).
    pose proof (keys_above_le k k1 ks F Hle) as Fk. destruct (keys_above_none k ks Fk) as [B1 _]. unfold keys_below in B1. rewrite B1.
    unfold insert_at. cbn [firstn skipn app]. constructor; [constructor; [exact S | exact F]|]. constructor; [exact Hlt | exact Fk].
Qed.


Lemma sorted_map_of : forall A B (f : A -> B) (R : B -> B -> Prop) l,
  StronglySorted (fun a b => R (f a) (f b)) l <-> StronglySorted R (map f l).
Proof.
  intros A B f R l. induction l as [|x l IH]; cbn [map]; split; intros H; try constructor.
  - apply StronglySorted_inv in H as [H F]. apply IH, H.
  - apply StronglySorted_inv in H as [H F]. rewrite Forall_forall in *. intros y Hy. apply in_map_iff in Hy as [z [<- Hz]]. apply F, Hz.
  - apply StronglySorted_inv in H as [H F]. apply IH, H.
  - apply StronglySorted_inv in H as [H F]. rewrite Forall_forall in *. intros y Hy. apply F, in_map, Hy.
Qed.
Lemma every_of_map : forall A B (f : A -> B) (P : B -> Prop) (Q : A -> Prop) l,
  (forall a, Q a -> P (f a)) -> every Q l -> every P (map f l).
Proof. intros A B f P Q l H. induction l as [|x l IH]; cbn [map every]; [tauto|]. intros [Hx Hl]. split; [apply H, Hx | apply IH, Hl]. Qed.
Lemma every_weaken : forall A (P Q : A -> Prop) l, (forall a, P a -> Q a) -> every P l -> every Q l.
Proof. intros A P Q l H. induction l as [|x l IH]; cbn [every]; [tauto|]. intros [Hx Hl]. split; [apply H, Hx | apply IH, Hl]. Qed.
Lemma every_insert_at : forall A (P : A -> Prop) j a l, every P l -> P a -> every P (insert_at j a l).
Proof.
  intros A P j a l H Ha. apply every_forall. apply every_forall in H. rewrite Forall_forall in *. intros x Hx.
  apply in_insert_at in Hx as [->|Hx]; [exact Ha | apply H, Hx].
Qed.

(* ------------------------------------------------------------------------ *)
(* The tables: the model's first entry for each key.                        *)

Lemma key_in_of : forall A (rows : list (nat * bool * term * A)) w s t a, In (w, s, t, a) rows -> key_in (w, s, t) (map key_of rows) = true.
Proof.
  intros A rows w s t a H. unfold key_in. apply existsb_exists. exists (w, s, t). split; [|apply same_key_refl].
  apply in_map_iff. exists (w, s, t, a). split; [reflexivity | exact H].
Qed.
Lemma insert_keys : forall A (rows : list (nat * bool * term * A)) j r,
  map key_of (insert_at j r rows) = insert_at j (key_of r) (map key_of rows).
Proof. intros. apply map_insert_at. Qed.
Lemma sorted_rows : forall A (rows : list (nat * bool * term * A)), keys_increasing rows -> StronglySorted key_lt (map key_of rows).
Proof. intros A rows H. exact (proj1 (sorted_map_of _ _ key_of key_lt rows) H). Qed.
Lemma insert_rows_sorted : forall A (rows : list (nat * bool * term * A)) w s t a,
  keys_increasing rows -> key_in (w, s, t) (map key_of rows) = false ->
  keys_increasing (insert_at (keys_below (w, s, t) (map key_of rows)) (w, s, t, a) rows).
Proof.
  intros A rows w s t a H K. unfold keys_increasing. apply (proj2 (sorted_map_of _ _ key_of key_lt _)). rewrite insert_keys.
  apply sorted_insert_key; [apply sorted_rows, H | exact K].
Qed.

Lemma find_var_app : forall l1 l2 w s t,
  find_var (l1 ++ l2) w s t = match find_var l1 w s t with Some i => Some i | None => find_var l2 w s t end.
Proof. induction l1 as [|[[[w' s'] t'] i] l1 IH]; intros; cbn [app find_var]; [reflexivity|]. destruct (key_eqb _ _ _ _ _ _); [reflexivity | apply IH]. Qed.
Lemma find_value_app : forall l1 l2 w s t,
  find_value (l1 ++ l2) w s t = match find_value l1 w s t with Some e => Some e | None => find_value l2 w s t end.
Proof. induction l1 as [|[[[w' s'] t'] e] l1 IH]; intros; cbn [app find_value]; [reflexivity|]. destruct (key_eqb _ _ _ _ _ _); [reflexivity | apply IH]. Qed.
Lemma mem_div_app : forall l1 l2 w s t, mem_div (l1 ++ l2) w s t = mem_div l1 w s t || mem_div l2 w s t.
Proof. induction l1 as [|[[w' s'] t'] l1 IH]; intros; cbn [app mem_div]; [reflexivity|]. rewrite IH, orb_assoc. reflexivity. Qed.
Lemma key_eqb_same : forall w s t w' s' t', key_eqb w s t w' s' t' = true <-> (w, s, t) = (w', s', t').
Proof. intros. exact (same_key_eq (w, s, t) (w', s', t')). Qed.

Lemma var_table_found : forall vt S w s t, var_table vt S -> key_in (w, s, t) (map key_of vt) = true ->
  exists i, nth_error vt (keys_below (w, s, t) (map key_of vt)) = Some (w, s, t, i) /\ find_var (svarmap S) w s t = Some i.
Proof.
  intros vt S w s t [Hs Hin] K. pose proof (sorted_key_at _ _ (sorted_rows _ _ Hs) K) as N. rewrite nth_error_map in N.
  destruct (nth_error vt _) as [[[[w' s'] t'] i]|] eqn:E; [|discriminate N]. cbn [option_map key_of fst] in N. injection N as -> -> ->.
  exists i. split; [reflexivity|]. apply Hin. eapply nth_error_In. exact E.
Qed.
Lemma var_table_missing : forall vt S w s t, var_table vt S -> key_in (w, s, t) (map key_of vt) = false ->
  find_var (svarmap S) w s t = None.
Proof.
  intros vt S w s t [_ Hin] K. destruct (find_var _ w s t) as [i|] eqn:F; [|reflexivity].
  apply Hin in F. rewrite (key_in_of _ _ _ _ _ _ F) in K. discriminate K.
Qed.
Lemma var_table_insert : forall vt S w s t i, var_table vt S -> find_var (svarmap S) w s t = None ->
  var_table (insert_at (keys_below (w, s, t) (map key_of vt)) (w, s, t, i) vt) (with_varmap S w s t i).
Proof.
  intros vt S w s t i [Hs Hin] Fn.
  assert (K : key_in (w, s, t) (map key_of vt) = false)
    by (destruct (key_in _ _) eqn:K; [destruct (var_table_found vt S w s t (conj Hs Hin) K) as [i' [_ F]]; congruence | reflexivity]).
  split; [apply insert_rows_sorted; assumption|].
  intros w' s' t' i'. cbn [svarmap with_varmap]. rewrite find_var_app, in_insert_at, Hin.
  destruct (find_var (svarmap S) w' s' t') as [j|] eqn:F'.
  - split; [intros [E|E]; [injection E as -> -> -> ->; congruence | exact E] | intros E; right; exact E].
  - cbn [find_var]. destruct (key_eqb w' s' t' w s t) eqn:Ek.
    + apply key_eqb_same in Ek. injection Ek as -> -> ->.
      split; [intros [E|E]; [injection E as ->; reflexivity | discriminate E] | intros E; injection E as ->; left; reflexivity].
    + split; [intros [E|E]; [injection E as -> -> -> ->; rewrite (proj2 (key_eqb_same _ _ _ _ _ _) eq_refl) in Ek; discriminate Ek
                            | discriminate E] | intros E; discriminate E].
Qed.
Lemma var_table_kept : forall vt S w s t i i', var_table vt S -> find_var (svarmap S) w s t = Some i' ->
  var_table vt (with_varmap S w s t i).
Proof.
  intros vt S w s t i i' [Hs Hin] Fs. split; [exact Hs|].
  intros w' s' t' j. cbn [svarmap with_varmap]. rewrite find_var_app, Hin.
  destruct (find_var (svarmap S) w' s' t') as [k|] eqn:F'; [reflexivity|]. cbn [find_var].
  destruct (key_eqb w' s' t' w s t) eqn:Ek; [apply key_eqb_same in Ek; injection Ek as -> -> ->; congruence | reflexivity].
Qed.

Lemma value_table_found : forall xt S w s t, value_table xt S -> key_in (w, s, t) (map key_of xt) = true ->
  exists rows k e, nth_error xt (keys_below (w, s, t) (map key_of xt)) = Some (w, s, t, (rows, k)) /\
    find_value (svalues S) w s t = Some e /\ expr_same rows k e.
Proof.
  intros xt S w s t [Hs [Hin Hout]] K. pose proof (sorted_key_at _ _ (sorted_rows _ _ Hs) K) as N. rewrite nth_error_map in N.
  destruct (nth_error xt _) as [[[[w' s'] t'] [rows k]]|] eqn:E; [|discriminate N]. cbn [option_map key_of fst] in N.
  injection N as -> -> ->. destruct (Hin w s t rows k (nth_error_In _ _ E)) as [e [F X]]. exists rows, k, e. auto.
Qed.
Lemma value_table_missing : forall xt S w s t, value_table xt S -> key_in (w, s, t) (map key_of xt) = false ->
  find_value (svalues S) w s t = None.
Proof.
  intros xt S w s t [_ [_ Hout]] K. destruct (find_value _ w s t) as [e|] eqn:F; [|reflexivity].
  destruct (Hout _ _ _ _ F) as [rows [k I]]. rewrite (key_in_of _ _ _ _ _ _ I) in K. discriminate K.
Qed.
Lemma value_table_insert : forall xt S w s t rows k e, value_table xt S -> find_value (svalues S) w s t = None ->
  expr_same rows k e ->
  value_table (insert_at (keys_below (w, s, t) (map key_of xt)) (w, s, t, (rows, k)) xt) (with_value S w s t e).
Proof.
  intros xt S w s t rows k e [Hs [Hin Hout]] Fn X.
  assert (K : key_in (w, s, t) (map key_of xt) = false)
    by (destruct (key_in _ _) eqn:K; [destruct (value_table_found xt S w s t (conj Hs (conj Hin Hout)) K) as (? & ? & ? & _ & F & _); congruence
                                     | reflexivity]).
  split; [apply insert_rows_sorted; assumption|]. cbn [svalues with_value]. split.
  - intros w' s' t' rows' k' I. apply in_insert_at in I as [E|I].
    + injection E as -> -> -> -> ->. exists e. rewrite find_value_app, Fn. cbn [find_value].
      rewrite (proj2 (key_eqb_same _ _ _ _ _ _) eq_refl). split; [reflexivity | exact X].
    + destruct (Hin _ _ _ _ _ I) as [e' [F X']]. exists e'. rewrite find_value_app, F. split; [reflexivity | exact X'].
  - intros w' s' t' e' F. rewrite find_value_app in F. destruct (find_value (svalues S) w' s' t') as [e''|] eqn:F'.
    + destruct (Hout _ _ _ _ F') as [rows' [k' I]]. exists rows', k'. apply in_insert_at. right. exact I.
    + cbn [find_value] in F. destruct (key_eqb w' s' t' w s t) eqn:Ek; [|discriminate F].
      apply key_eqb_same in Ek. injection Ek as -> -> ->. exists rows, k. apply in_insert_at. left. reflexivity.
Qed.
Lemma value_table_kept : forall xt S w s t e e', value_table xt S -> find_value (svalues S) w s t = Some e' ->
  value_table xt (with_value S w s t e).
Proof.
  intros xt S w s t e e' [Hs [Hin Hout]] Fs. split; [exact Hs|]. cbn [svalues with_value]. split.
  - intros w' s' t' rows k I. destruct (Hin _ _ _ _ _ I) as [e'' [F X]]. exists e''. rewrite find_value_app, F. split; [reflexivity | exact X].
  - intros w' s' t' e'' F. rewrite find_value_app in F. destruct (find_value (svalues S) w' s' t') as [x|] eqn:F'; [exact (Hout _ _ _ _ F')|].
    cbn [find_value] in F. destruct (key_eqb w' s' t' w s t) eqn:Ek; [|discriminate F].
    apply key_eqb_same in Ek. injection Ek as -> -> ->. congruence.
Qed.

Lemma division_table_found : forall dt S w s t, division_table dt S -> key_in (w, s, t) dt = true -> mem_div (sdivs S) w s t = true.
Proof.
  intros dt S w s t [Hs Hin] K. apply Hin. pose proof (sorted_key_at _ _ Hs K) as N. eapply nth_error_In. exact N.
Qed.
Lemma division_table_missing : forall dt S w s t, division_table dt S -> key_in (w, s, t) dt = false -> mem_div (sdivs S) w s t = false.
Proof.
  intros dt S w s t [_ Hin] K. destruct (mem_div _ w s t) eqn:F; [|reflexivity]. apply Hin in F.
  assert (key_in (w, s, t) dt = true) by (unfold key_in; apply existsb_exists; exists (w, s, t); split; [exact F | apply same_key_refl]).
  congruence.
Qed.
Lemma division_table_insert : forall dt S w s t, division_table dt S -> mem_div (sdivs S) w s t = false ->
  division_table (insert_at (keys_below (w, s, t) dt) (w, s, t) dt) (with_div S w s t).
Proof.
  intros dt S w s t [Hs Hin] Fn.
  assert (K : key_in (w, s, t) dt = false)
    by (destruct (key_in _ _) eqn:K; [rewrite (division_table_found dt S w s t (conj Hs Hin) K) in Fn; discriminate Fn | reflexivity]).
  split; [apply sorted_insert_key; assumption|].
  intros w' s' t'. cbn [sdivs with_div]. rewrite mem_div_app, in_insert_at, Hin. cbn [mem_div]. rewrite orb_false_r.
  split.
  - intros [E|E]; [injection E as -> -> ->; rewrite (proj2 (key_eqb_same _ _ _ _ _ _) eq_refl); apply orb_true_r | rewrite E; reflexivity].
  - intros E. apply orb_true_iff in E as [E|E]; [right; exact E | left; apply key_eqb_same in E; exact E].
Qed.

(* ------------------------------------------------------------------------ *)
(* The range table: indices in increasing order.                            *)

Definition index_below (i : nat) (rt : list (nat * (Z * Z))) : nat := List.length (filter (fun x => Nat.ltb (fst x) i) rt).
Definition index_in (i : nat) (rt : list (nat * (Z * Z))) : bool := existsb (fun x => Nat.eqb (fst x) i) rt.
Definition ranges_increasing (rt : list (nat * (Z * Z))) : Prop := StronglySorted (fun a b => fst a < fst b) rt.

Lemma index_above_none : forall i rt, Forall (fun x => i <= fst x) rt -> index_below i rt = 0.
Proof.
  intros i rt F. unfold index_below. induction F as [|x rt H F IH]; [reflexivity|].
  cbn [filter]. destruct (Nat.ltb_spec (fst x) i); [lia | exact IH].
Qed.
Lemma index_above_absent : forall i rt, Forall (fun x => i < fst x) rt -> index_in i rt = false.
Proof.
  intros i rt F. unfold index_in. induction F as [|x rt H F IH]; [reflexivity|].
  cbn [existsb]. destruct (Nat.eqb_spec (fst x) i); [lia | exact IH].
Qed.

Lemma wp_position_index : forall rows rt i k (Q : state -> nat * bool -> Prop) E s,
  map fst rows = map (fun x => V_index (fst x)) rt -> ranges_increasing rt ->
  Q s (k + index_below i rt, index_in i rt) -> wp (position natural_order (V_index i) rows k) Q E s.
Proof.
  intros rows. induction rows as [|[k0 v0] rows IH]; intros [|x rt] i k Q E s Hm Hs HQ; cbn [map fst] in Hm; try discriminate Hm.
  - cbn [position]. apply wp_ret. unfold index_below, index_in in HQ. cbn [filter existsb List.length] in HQ.
    rewrite Nat.add_0_r in HQ. exact HQ.
  - injection Hm as -> Hm. apply StronglySorted_inv in Hs as [Hs Hx]. cbn [position natural_order ikind_eqb].
    apply wp_chain. apply wp_ret. destruct (Z.ltb_spec (Z.of_nat (fst x)) (Z.of_nat i)) as [Lt|Ge].
    + apply IH with (rt := rt); [exact Hm | exact Hs |].
      replace (S k + index_below i rt) with (k + index_below i (x :: rt)) by
        (unfold index_below; cbn [filter]; destruct (Nat.ltb_spec (fst x) i); [cbn [List.length]; lia | lia]).
      replace (index_in i rt) with (index_in i (x :: rt)) by
        (unfold index_in; cbn [existsb]; destruct (Nat.eqb_spec (fst x) i); [lia | reflexivity]).
      exact HQ.
    + apply wp_chain. apply wp_ret. apply wp_ret.
      assert (F : Forall (fun y => i <= fst y) (x :: rt)).
      { constructor; [lia|]. rewrite Forall_forall in *. intros y Hy. specialize (Hx y Hy). cbv beta in Hx. lia. }
      rewrite (index_above_none i (x :: rt) F), Nat.add_0_r in HQ.
      replace (negb (Z.of_nat i <? Z.of_nat (fst x))%Z) with (index_in i (x :: rt)); [exact HQ|].
      unfold index_in. cbn [existsb]. destruct (Nat.eqb_spec (fst x) i) as [E1|E1].
      * rewrite E1, Z.ltb_irrefl. reflexivity.
      * assert (Lt : i < fst x) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia.
        assert (A : index_in i rt = false).
        { apply index_above_absent. rewrite Forall_forall in *. intros y Hy. specialize (Hx y Hy). cbv beta in Hx. lia. }
        unfold index_in in A. rewrite A. reflexivity.
Qed.

Lemma find_range_app : forall l1 l2 i,
  find_range (l1 ++ l2) i = match find_range l1 i with Some r => Some r | None => find_range l2 i end.
Proof. induction l1 as [|[j r] l1 IH]; intros; cbn [app find_range]; [reflexivity|]. destruct (Nat.eqb i j); [reflexivity | apply IH]. Qed.

Lemma index_at : forall rt i, ranges_increasing rt -> index_in i rt = true ->
  exists p, nth_error rt (index_below i rt) = Some (i, p).
Proof.
  induction rt as [|[j p] rt IH]; intros i S H; [discriminate H|]. apply StronglySorted_inv in S as [S F].
  unfold index_in, index_below in *. cbn [existsb filter fst] in *. destruct (Nat.ltb_spec j i).
  - destruct (Nat.eqb_spec j i); [lia|]. cbn [orb List.length nth_error] in *. apply IH; assumption.
  - destruct (Nat.eqb_spec j i) as [->|Ne].
    + assert (A : index_below i rt = 0).
      { apply index_above_none. rewrite Forall_forall in *. intros y Hy. specialize (F y Hy). cbv beta in F. cbn [fst] in F. lia. }
      unfold index_below in A. rewrite A. exists p. reflexivity.
    + assert (A : index_in i rt = false).
      { apply index_above_absent. rewrite Forall_forall in *. intros y Hy. specialize (F y Hy). cbv beta in F. cbn [fst] in F. lia. }
      unfold index_in in A. rewrite A in H. discriminate H.
Qed.

Lemma insert_index_sorted : forall rt i p, ranges_increasing rt -> index_in i rt = false ->
  ranges_increasing (insert_at (index_below i rt) (i, p) rt).
Proof.
  induction rt as [|[j q] rt IH]; intros i p S H; [unfold insert_at; cbn; repeat constructor|].
  apply StronglySorted_inv in S as [S F]. unfold index_in, index_below in *. cbn [existsb filter fst] in *.
  apply orb_false_iff in H as [H1 H2]. apply Nat.eqb_neq in H1. destruct (Nat.ltb_spec j i).
  - cbn [List.length]. unfold insert_at in *. cbn [firstn skipn app]. constructor; [apply IH; assumption|].
    rewrite Forall_forall in *. intros x Hx. apply in_app_or in Hx as [Hx|[<-|Hx]].
    + apply F. rewrite <- (firstn_skipn (List.length (filter (fun x => Nat.ltb (fst x) i) rt)) rt). apply in_or_app. left. exact Hx.
    + cbn [fst]. exact H.
    + apply F. rewrite <- (firstn_skipn (List.length (filter (fun x => Nat.ltb (fst x) i) rt)) rt). apply in_or_app. right. exact Hx.
  - assert (A : index_below i rt = 0).
    { apply index_above_none. rewrite Forall_forall in *. intros y Hy. specialize (F y Hy). cbv beta in F. cbn [fst] in F. lia. }
    unfold index_below in A. rewrite A. unfold insert_at. cbn [firstn skipn app]. constructor; [constructor; [exact S | exact F]|]. constructor; [cbn [fst]; lia|].
    rewrite Forall_forall in *. intros y Hy. specialize (F y Hy). cbv beta in F. cbn [fst] in *. lia.
Qed.

Lemma range_table_found : forall rt S i, range_table rt S -> index_in i rt = true ->
  exists p, nth_error rt (index_below i rt) = Some (i, p) /\ find_range (sranges S) i = Some p.
Proof.
  intros rt S i [Hs Hin] K. destruct (index_at rt i Hs K) as [p E]. exists p. split; [exact E|]. apply Hin. eapply nth_error_In. exact E.
Qed.
Lemma range_table_missing : forall rt S i, range_table rt S -> index_in i rt = false -> find_range (sranges S) i = None.
Proof.
  intros rt S i [_ Hin] K. destruct (find_range _ i) as [p|] eqn:F; [|reflexivity]. apply Hin in F.
  assert (index_in i rt = true) by (unfold index_in; apply existsb_exists; exists (i, p); split; [exact F | apply Nat.eqb_refl]).
  congruence.
Qed.
Lemma range_table_insert : forall rt S i p, range_table rt S -> find_range (sranges S) i = None ->
  range_table (insert_at (index_below i rt) (i, p) rt) (with_range S i p).
Proof.
  intros rt S i p [Hs Hin] Fn.
  assert (K : index_in i rt = false)
    by (destruct (index_in i rt) eqn:K; [destruct (range_table_found rt S i (conj Hs Hin) K) as (? & _ & F); congruence | reflexivity]).
  split; [apply insert_index_sorted; assumption|].
  intros j q. cbn [sranges with_range]. rewrite find_range_app, in_insert_at, Hin.
  destruct (find_range (sranges S) j) as [x|] eqn:F'.
  - split; [intros [E|E]; [injection E as -> ->; congruence | exact E] | intros E; right; exact E].
  - cbn [find_range]. destruct (Nat.eqb_spec j i) as [->|Ne].
    + split; [intros [E|E]; [injection E as ->; reflexivity | discriminate E] | intros E; injection E as ->; left; reflexivity].
    + split; [intros [E|E]; [injection E as -> ->; lia | discriminate E] | intros E; discriminate E].
Qed.
Lemma range_table_kept : forall rt S i p p', range_table rt S -> find_range (sranges S) i = Some p' ->
  range_table rt (with_range S i p).
Proof.
  intros rt S i p p' [Hs Hin] Fs. split; [exact Hs|].
  intros j q. cbn [sranges with_range]. rewrite find_range_app, Hin.
  destruct (find_range (sranges S) j) as [x|] eqn:F'; [reflexivity|]. cbn [find_range].
  destruct (Nat.eqb_spec j i) as [->|Ne]; [congruence | reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
(* Frames: the Builder's cell changed in its tables and variables.          *)

Definition hint_fits (h : Z * Z) : Prop := fits_wide (fst h) /\ fits_wide (snd h).
Definition enc_vars (vs : list avar) (hints : list (Z * Z)) : list value := map (fun p => enc_avar (fst p) (snd p)) (combine vs hints).

(* What builder_of asks of the parts of the object. *)
Definition builder_parts (r : nat) (St : Linear.state) (hints : list (Z * Z)) vt xt dt rt : Prop :=
  List.length hints = List.length (svars St) /\ var_table vt St /\ value_table xt St /\ division_table dt St /\
  range_table rt St /\ state_fits St /\ tables_fit vt xt dt rt /\ every hint_fits hints /\ r <= fuel_bound.

(* A read past the Builder's cell, which is the only one a member changes. *)

Section Frames.
Variables (ds : list definition) (L : core_limits) (G : list ty).

Lemma builder_at_parts : forall N c0 r St, builder_at N c0 ds L G r St ->
  exists g pc pl lv hints vt xt dt rt,
    lookup c0 N = Some (Cell g (enc_builder pc pl lv r (enc_vars (svars St) hints) St vt xt dt rt)) /\
    builder_parts r St hints vt xt dt rt /\
    forall g' r' St' hints' vt' xt' dt' rt', builder_parts r' St' hints' vt' xt' dt' rt' ->
      builder_at (update c0 (Cell g' (enc_builder pc pl lv r' (enc_vars (svars St') hints') St' vt' xt' dt' rt')) N) c0 ds L G r' St'.
Proof.
  intros N c0 r St (g & b & pc & pl & lv & revision & q & first & t & before & after & Lk & Bo & Npc & Fpc & Cf & Npl & Fpl & Lf &
    Elv & Nq & Lb & Fq & Gs & Gf).
  destruct Bo as (hints & vt & xt & dt & rt & Hl & Eb & Vt & Xt & Dt & Rt & SF & TF & HF & Fb). subst b.
  exists g, pc, pl, lv, hints, vt, xt, dt, rt. split; [exact Lk|]. split; [unfold builder_parts, hint_fits; tauto|].
  intros g' r' St' hints' vt' xt' dt' rt' (Hl' & Vt' & Xt' & Dt' & Rt' & SF' & TF' & HF' & Fb').
  assert (Lk' : lookup c0 (update c0 (Cell g' (enc_builder pc pl lv r' (enc_vars (svars St') hints') St' vt' xt' dt' rt')) N) =
    Some (Cell g' (enc_builder pc pl lv r' (enc_vars (svars St') hints') St' vt' xt' dt' rt')))
    by (rewrite (lookup_update c0 _ c0 N _ Lk), Nat.eqb_refl; reflexivity).
  exists g', (enc_builder pc pl lv r' (enc_vars (svars St') hints') St' vt' xt' dt' rt'), pc, pl, lv, revision, q, first, t, before, after.
  rewrite !(fetch_past_update c0 _ _ _ N Lk) by lia.
  split; [exact Lk'|]. split; [|tauto].
  exists hints', vt', xt', dt', rt'. unfold hint_fits in HF'. tauto.
Qed.

End Frames.

Lemma combine_snoc : forall A B (l1 : list A) (l2 : list B) a b, List.length l1 = List.length l2 ->
  (combine (l1 ++ [a]) (l2 ++ [b]) = combine l1 l2 ++ [(a, b)])%list.
Proof. induction l1 as [|x l1 IH]; intros [|y l2] a b E; cbn in *; try discriminate E; [reflexivity|]. rewrite IH by lia. reflexivity. Qed.

Lemma enc_vars_snoc : forall St hints v h, List.length hints = List.length (svars St) ->
  (enc_vars (svars (with_var St v)) (hints ++ [h]) = enc_vars (svars St) hints ++ [enc_avar v h])%list.
Proof. intros St hints v h E. unfold enc_vars. cbn [svars with_var]. rewrite combine_snoc by lia. rewrite map_app. reflexivity. Qed.

Lemma parts_fuel : forall r r' St hints vt xt dt rt, builder_parts r St hints vt xt dt rt -> r' <= fuel_bound ->
  builder_parts r' St hints vt xt dt rt.
Proof. unfold builder_parts. tauto. Qed.

Lemma parts_var : forall r St hints vt xt dt rt v h, builder_parts r St hints vt xt dt rt ->
  avar_fits v -> int_ty_ok (aw v) (asg v) = true -> hint_fits h -> (Z.of_nat (S (List.length (svars St))) <= 2 ^ 32)%Z ->
  builder_parts r (with_var St v) (hints ++ [h])%list vt xt dt rt.
Proof.
  intros r St hints vt xt dt rt v h (Hl & Vt & Xt & Dt & Rt & (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9) & TF & HF & Fb) Fv Tv Fh Room.
  unfold builder_parts, var_table, value_table, division_table, range_table, state_fits in *.
  cbn [svars svarmap svalues sdivs sranges scons sdisj with_var]. rewrite !length_app. cbn [List.length]. rewrite !Nat.add_1_r.
  split; [lia|]. split; [exact Vt|]. split; [exact Xt|]. split; [exact Dt|]. split; [exact Rt|].
  split; [split; [exact Room | split; [apply every_app; [exact A2 | cbn [every]; tauto] | split; [tauto | split; [tauto | split; [tauto | split; [tauto |
    split; [apply every_app; [exact A7 | cbn [every]; tauto] | split; [apply consistent_var; exact A8 | exact A9]]]]]]]]|].
  split; [exact TF|]. split; [apply every_app; [exact HF | cbn [every]; tauto] | exact Fb].
Qed.

(* The invariant of the model's state, and the numbers it records. *)
Lemma state_fits_change : forall St St', state_fits St -> svars St' = svars St -> scons St' = scons St -> sdisj St' = sdisj St ->
  consistent St' -> supported St' -> state_fits St'.
Proof. intros St St' (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9) E1 E2 E3 C U. unfold state_fits. rewrite E1, E2, E3. tauto. Qed.

Lemma parts_varmap : forall r St hints vt xt dt rt w s t i v, builder_parts r St hints vt xt dt rt ->
  find_var (svarmap St) w s t = None -> fits_width w -> term_fits t -> fits_index i ->
  nth_error (svars St) i = Some v -> arole v = RValue -> aw v = w -> asg v = s -> aterm v = t ->
  builder_parts r (with_varmap St w s t i) hints (insert_at (keys_below (w, s, t) (map key_of vt)) (w, s, t, i) vt) xt dt rt.
Proof.
  intros r St hints vt xt dt rt w s t i v (Hl & Vt & Xt & Dt & Rt & SF & (T1 & T2 & T3 & T4) & HF & Fb) Fn Fw Ft Fi N R Ew Es Et.
  split; [exact Hl|]. split; [apply var_table_insert; assumption|].
  unfold value_table, division_table, range_table in *. cbn [svars svarmap svalues sdivs sranges with_varmap].
  split; [exact Xt | split; [exact Dt | split; [exact Rt | split; [|split; [|tauto]]]]].
  - apply (state_fits_change St); try reflexivity; [exact SF | eapply consistent_varmap; [apply SF | eassumption..] | apply SF].
  - split; [apply every_insert_at; [exact T1 | tauto] | tauto].
Qed.

Lemma parts_varmap_kept : forall r St hints vt xt dt rt w s t i i' v, builder_parts r St hints vt xt dt rt ->
  find_var (svarmap St) w s t = Some i' ->
  nth_error (svars St) i = Some v -> arole v = RValue -> aw v = w -> asg v = s -> aterm v = t ->
  builder_parts r (with_varmap St w s t i) hints vt xt dt rt.
Proof.
  intros r St hints vt xt dt rt w s t i i' v (Hl & Vt & Xt & Dt & Rt & SF & TF & HF & Fb) Fs N R Ew Es Et.
  split; [exact Hl|]. split; [eapply var_table_kept; eassumption|].
  unfold value_table, division_table, range_table in *. cbn [svars svarmap svalues sdivs sranges with_varmap].
  split; [exact Xt | split; [exact Dt | split; [exact Rt | split; [|tauto]]]].
  apply (state_fits_change St); try reflexivity; [exact SF | eapply consistent_varmap; [apply SF | eassumption..] | apply SF].
Qed.

Lemma supported_value : forall St w s t e, supported St -> int_ty_ok w s = true -> supported (with_value St w s t e).
Proof.
  intros St w s t e [U1 U2] Ok. split; [|exact U2]. intros w' s' t' e' H. cbn [svalues with_value] in H. rewrite find_value_snoc in H.
  destruct (find_value (svalues St) w' s' t') as [x|] eqn:F; [exact (U1 _ _ _ _ F)|].
  cbn [find_value] in H. destruct (key_eqb w' s' t' w s t) eqn:K; [|discriminate H]. apply key_eqb_iff in K as (-> & -> & _). exact Ok.
Qed.

Lemma parts_value : forall r St hints vt xt dt rt w s t rows k e, builder_parts r St hints vt xt dt rt ->
  find_value (svalues St) w s t = None -> expr_same rows k e -> fits_width w -> term_fits t -> rows_fit rows -> fits_wide k ->
  described St w s t e -> int_ty_ok w s = true ->
  builder_parts r (with_value St w s t e) hints vt (insert_at (keys_below (w, s, t) (map key_of xt)) (w, s, t, (rows, k)) xt) dt rt.
Proof.
  intros r St hints vt xt dt rt w s t rows k e (Hl & Vt & Xt & Dt & Rt & SF & (T1 & T2 & T3 & T4) & HF & Fb) Fn X Fw Ft Fr Fk D Ok.
  split; [exact Hl|]. split; [unfold var_table in *; cbn [svarmap with_value]; exact Vt|].
  split; [apply value_table_insert; assumption|].
  unfold division_table, range_table in *. cbn [svars svarmap svalues sdivs sranges with_value].
  split; [exact Dt | split; [exact Rt | split; [apply (state_fits_change St); try reflexivity;
    [exact SF | apply consistent_value; [apply SF | exact D] | apply supported_value; [apply SF | exact Ok]] | split; [|tauto]]]].
  split; [exact T1 | split; [apply every_insert_at; [exact T2 | cbn [fst snd]; tauto] | tauto]].
Qed.

Lemma parts_value_kept : forall r St hints vt xt dt rt w s t e e', builder_parts r St hints vt xt dt rt ->
  find_value (svalues St) w s t = Some e' -> described St w s t e -> int_ty_ok w s = true ->
  builder_parts r (with_value St w s t e) hints vt xt dt rt.
Proof.
  intros r St hints vt xt dt rt w s t e e' (Hl & Vt & Xt & Dt & Rt & SF & TF & HF & Fb) Fs D Ok.
  split; [exact Hl|]. split; [unfold var_table in *; cbn [svarmap with_value]; exact Vt|].
  split; [eapply value_table_kept; eassumption|].
  unfold division_table, range_table in *. cbn [svars svarmap svalues sdivs sranges with_value].
  split; [exact Dt | split; [exact Rt | split; [apply (state_fits_change St); try reflexivity;
    [exact SF | apply consistent_value; [apply SF | exact D] | apply supported_value; [apply SF | exact Ok]] | tauto]]].
Qed.

Lemma parts_div : forall r St hints vt xt dt rt w s t, builder_parts r St hints vt xt dt rt ->
  mem_div (sdivs St) w s t = false -> fits_width w -> term_fits t ->
  builder_parts r (with_div St w s t) hints vt xt (insert_at (keys_below (w, s, t) dt) (w, s, t) dt) rt.
Proof.
  intros r St hints vt xt dt rt w s t (Hl & Vt & Xt & Dt & Rt & SF & (T1 & T2 & T3 & T4) & HF & Fb) Fn Fw Ft.
  split; [exact Hl|]. split; [unfold var_table in *; cbn [svarmap with_div]; exact Vt|].
  split; [unfold value_table in *; cbn [svalues with_div]; exact Xt|].
  split; [apply division_table_insert; assumption|].
  unfold range_table in *. cbn [svars svarmap svalues sdivs sranges with_div].
  split; [exact Rt | split; [apply (state_fits_change St); try reflexivity;
    [exact SF | apply (consistent_same St); try reflexivity; apply SF | apply SF] | split; [|tauto]]].
  split; [exact T1 | split; [exact T2 | split; [apply every_insert_at; [exact T3 | tauto] | exact T4]]].
Qed.

Lemma narrow_wide : forall z, narrow z -> fits_wide z.
Proof. intros z H. unfold narrow in H. unfold fits_wide. lia. Qed.
Lemma supported_range : forall St i p, supported St -> find_range (sranges St) i <> None \/ (narrow (fst p) /\ narrow (snd p)) ->
  supported (with_range St i p).
Proof.
  intros St i p [U1 U2] H. split; [exact U1|]. intros j q F. cbn [sranges with_range] in F. rewrite find_range_app in F.
  destruct (find_range (sranges St) j) as [x|] eqn:F'; [injection F as <-; exact (U2 _ _ F')|].
  cbn [find_range] in F. destruct (Nat.eqb_spec j i) as [->|]; [|discriminate F]. injection F as <-.
  destruct H as [H|H]; [contradiction | exact H].
Qed.

Lemma parts_range : forall r St hints vt xt dt rt i p, builder_parts r St hints vt xt dt rt ->
  find_range (sranges St) i = None -> fits_index i -> narrow (fst p) -> narrow (snd p) ->
  builder_parts r (with_range St i p) hints vt xt dt (insert_at (index_below i rt) (i, p) rt).
Proof.
  intros r St hints vt xt dt rt i p (Hl & Vt & Xt & Dt & Rt & SF & (T1 & T2 & T3 & T4) & HF & Fb) Fn Fi F1 F2.
  split; [exact Hl|]. split; [unfold var_table in *; cbn [svarmap with_range]; exact Vt|].
  split; [unfold value_table in *; cbn [svalues with_range]; exact Xt|].
  split; [unfold division_table in *; cbn [sdivs with_range]; exact Dt|].
  split; [apply range_table_insert; assumption|].
  pose proof (narrow_wide _ F1). pose proof (narrow_wide _ F2).
  split; [apply (state_fits_change St); try reflexivity; [exact SF | apply (consistent_same St); try reflexivity; apply SF |
    apply supported_range; [apply SF | right; split; assumption]] | split; [|tauto]].
  split; [exact T1 | split; [exact T2 | split; [exact T3 | apply every_insert_at; [exact T4 | cbn [fst snd]; tauto]]]].
Qed.

Lemma parts_range_kept : forall r St hints vt xt dt rt i p p', builder_parts r St hints vt xt dt rt ->
  find_range (sranges St) i = Some p' -> builder_parts r (with_range St i p) hints vt xt dt rt.
Proof.
  intros r St hints vt xt dt rt i p p' (Hl & Vt & Xt & Dt & Rt & SF & TF & HF & Fb) Fs.
  split; [exact Hl|]. split; [unfold var_table in *; cbn [svarmap with_range]; exact Vt|].
  split; [unfold value_table in *; cbn [svalues with_range]; exact Xt|].
  split; [unfold division_table in *; cbn [sdivs with_range]; exact Dt|].
  split; [eapply range_table_kept; eassumption|].
  split; [apply (state_fits_change St); try reflexivity; [exact SF | apply (consistent_same St); try reflexivity; apply SF |
    apply supported_range; [apply SF | left; congruence]] | tauto].
Qed.

(* The keys of the rows of the tables. *)
Lemma var_rows_keys : forall vt, map fst (map var_row vt) = map enc_key (map key_of vt).
Proof. intros vt. rewrite !map_map. apply map_ext. intros [[[w s] t] i]. reflexivity. Qed.
Lemma value_rows_keys : forall xt, map fst (map value_row xt) = map enc_key (map key_of xt).
Proof. intros xt. rewrite !map_map. apply map_ext. intros [[[w s] t] e]. reflexivity. Qed.
Lemma division_rows_keys : forall dt, map fst (map division_row dt) = map enc_key dt.
Proof. intros dt. rewrite !map_map. apply map_ext. intros [[w s] t]. reflexivity. Qed.
Lemma range_rows_index : forall rt, map fst (map range_row rt) = map (fun x => V_index (fst x)) rt.
Proof. intros rt. rewrite !map_map. reflexivity. Qed.

Lemma var_keys_fit : forall vt xt dt rt, tables_fit vt xt dt rt -> every key_fits (map key_of vt).
Proof. intros vt xt dt rt (T & _). apply (every_of_map _ _ key_of key_fits (fun r => let '(w, s, t, i) := r in fits_width w /\ term_fits t /\ fits_index i)); [|exact T]. intros [[[w s] t] i]. cbn. tauto. Qed.
Lemma value_keys_fit : forall vt xt dt rt, tables_fit vt xt dt rt -> every key_fits (map key_of xt).
Proof. intros vt xt dt rt (_ & T & _). apply (every_of_map _ _ key_of key_fits (fun r => let '(w, s, t, e) := r in fits_width w /\ term_fits t /\ rows_fit (fst e) /\ fits_wide (snd e))); [|exact T]. intros [[[w s] t] e]. cbn. tauto. Qed.
Lemma division_keys_fit : forall vt xt dt rt, tables_fit vt xt dt rt -> every key_fits dt.
Proof. intros vt xt dt rt (_ & _ & T & _). apply (every_weaken _ (fun r => let '(w, s, t) := r in fits_width w /\ term_fits t)); [|exact T]. intros [[w s] t]. cbn. tauto. Qed.
Lemma int_ty_ok_width : forall w s, int_ty_ok w s = true -> fits_width w.
Proof.
  intros w s H. unfold int_ty_ok, int_ok in H. unfold fits_width.
  apply orb_true_iff in H as [H|H]; apply andb_true_iff in H as [H1 H2]; [apply Nat.leb_le in H2 | apply Nat.eqb_eq in H1]; lia.
Qed.
(* Comparing two iterators of one container. *)
Lemma enc_vars_length : forall vs hints, List.length hints = List.length vs -> List.length (enc_vars vs hints) = List.length vs.
Proof. intros vs hints E. unfold enc_vars. rewrite length_map, length_combine. lia. Qed.

(* ------------------------------------------------------------------------ *)
(* Objects the members make.                                                *)

Lemma coerce_avar : forall role w sn t k1 lo k2 hi,
  coerce kernel_layout conversion_depth (RClass C_ArithmeticVariable)
    (VInit [VEnum E_VariableRole role; enc_int w sn; enc_of_term t; VInt k1 lo; VInt k2 hi]) =
  Some (VObj C_ArithmeticVariable [(F_role, VEnum E_VariableRole role); (F_type, enc_int w sn); (F_term, enc_of_term t);
          (F_lowest, VInt (KI 128) (convert (KI 128) lo)); (F_highest, VInt (KI 128) (convert (KI 128) hi))]).
Proof. intros. unfold enc_of_term, enc_term, enc_int. generalize (enc_term_node (native_of_term t)). intros node. reflexivity. Qed.

Lemma coerce_avar_object : forall role ty t k1 lo k2 hi,
  coerce kernel_layout conversion_depth (RClass C_ArithmeticVariable)
    (VInit [VEnum E_VariableRole role; VObj C_IntType ty; enc_of_term t; VInt k1 lo; VInt k2 hi]) =
  Some (VObj C_ArithmeticVariable [(F_role, VEnum E_VariableRole role); (F_type, VObj C_IntType ty); (F_term, enc_of_term t);
          (F_lowest, VInt (KI 128) (convert (KI 128) lo)); (F_highest, VInt (KI 128) (convert (KI 128) hi))]).
Proof. intros. unfold enc_of_term, enc_term. generalize (enc_term_node (native_of_term t)). intros node. reflexivity. Qed.


(* ------------------------------------------------------------------------ *)
(* Running the members.                                                     *)

(* The frame of BuilderFuel::Scope is run from its source. *)
Lemma inlined_scope : inlined (fuel_header "detail::BuilderFuel::Scope::constructor" 0) /\
  inlined (fuel_header "detail::BuilderFuel::Scope::~" 0) /\ inlined (fuel_header "detail::BuilderFuel::Scope::operator bool" 0).
Proof. repeat split. Qed.
#[export] Hint Extern 1 (inlined _) => apply inlined_scope : inlined_functions.

(* A lookup in a map keyed by typed terms: the position of the key, decided by TypedTermOrder. *)
Lemma division_rows_sorted : forall dt, division_keys_increasing dt -> StronglySorted key_lt dt.
Proof. intros dt H. unfold division_keys_increasing in H. induction H as [|x l H IH F]; constructor; [exact IH|].
  eapply Forall_impl; [|exact F]. intros [[w' s'] t'] K. destruct x as [[w s] t]. exact K. Qed.
Ltac key_order := match goal with C : compare_refines |- _ => eapply (typed_map_compare C); reflexivity end.
Ltac key_fit := cbn [key_fits]; split; [first [assumption | eapply int_ty_ok_width; eassumption] | assumption].
(* The key an object of the Builder holds. *)
Ltac typed_key_of v :=
  lazymatch v with
  | VObj _ [(_, VObj _ [(_, VInt _ (Z.of_nat ?w)); (_, VEnum _ (Z.of_nat (sign_number ?s)))]); (_, enc_of_term ?t)] => constr:((w, s, t))
  | enc_key ?k => constr:(k)
  | enc_typed ?w ?s ?t => constr:((w, s, t))
  end.
(* The key a member of a table was given, where it is. *)
Ltac with_key M key cont :=
  lazymatch key with
  | RVal ?v => let k := typed_key_of v in cont k
  | RLoc ?q =>
      let v := fresh "v" in let F := fresh "F" in
      evar (v : value); assert (F : fetch M q = Some v) by (subst v; cbn [memory]; own_fetch);
      let x := eval unfold v in v in
      let k := typed_key_of x in clear F; clear v; cont k
  end.
Ltac key_given := cbn [gives memory]; first [reflexivity | own_fetch].
Ltac table_keys := first [apply var_rows_keys | apply value_rows_keys | apply division_rows_keys].
Ltac table_sorted :=
  first [ match goal with V : var_table ?vt _ |- StronglySorted _ (map key_of ?vt) => exact (sorted_rows _ _ (proj1 V)) end
        | match goal with V : value_table ?xt _ |- StronglySorted _ (map key_of ?xt) => exact (sorted_rows _ _ (proj1 V)) end
        | match goal with V : division_table ?dt _ |- StronglySorted _ ?dt => exact (division_rows_sorted _ (proj1 V)) end ].
Ltac table_fit :=
  first [eapply var_keys_fit; eassumption | eapply value_keys_fit; eassumption | eapply division_keys_fit; eassumption].
Ltac table_count := rewrite ?length_map; reflexivity.
(* The search of a table for the key of a member, and the comparisons after
   the storage of a new row. *)
Ltac find_key :=
  lazymatch goal with
  | |- wp (find_row _ _ ?p ?key _) _ _ (State ?M _) =>
      with_key M key ltac:(fun k =>
        eapply (wp_find_row_keys _ _ p key _ _ _ _ _ k);
        [key_order | below_tac | cbn [memory]; own_fetch | key_given | table_keys | table_sorted | table_fit | key_fit
        | table_count | | ])
  | |- wp (again _ _ (ask_row _ ?p ?key) _) _ _ (State ?M _) =>
      with_key M key ltac:(fun k =>
        eapply (wp_again_keys _ _ p key _ _ _ _ _ k);
        [key_order | below_tac | cbn [memory]; own_fetch | key_given | table_keys | table_sorted | table_fit | key_fit
        | assumption | table_count
        | let n1 := fresh "again_n" in let b := fresh "again_b" in let L := fresh "again_L" in intros n1 b L; cbv beta iota | ])
  end.
(* What the search decides, as facts about the model's tables. *)
Ltac key_decided Kin :=
  lazymatch type of Kin with
  | key_in ?kk (map key_of ?tb) = true =>
      let Hb := fresh "Hb" in assert (Hb : keys_below kk (map key_of tb) < List.length (map key_of tb))
        by (apply nth_error_Some; rewrite sorted_key_at by (first [match goal with V : var_table tb _ |- _ => exact (sorted_rows _ _ (proj1 V)) end
              | match goal with V : value_table tb _ |- _ => exact (sorted_rows _ _ (proj1 V)) end | exact Kin]); discriminate);
      rewrite length_map in Hb;
      first
      [ match goal with V : var_table tb _ |- _ =>
          let i0 := fresh "i" in let Hn := fresh "Hn" in let Hf := fresh "Hf" in destruct (var_table_found _ _ _ _ _ V Kin) as (i0 & Hn & Hf) end
      | match goal with V : value_table tb _ |- _ =>
          let rx := fresh "rx" in let kx := fresh "kx" in let ex := fresh "ex" in let Hn := fresh "Hn" in let Hf := fresh "Hf" in let Hx := fresh "Hx" in
          destruct (value_table_found _ _ _ _ _ V Kin) as (rx & kx & ex & Hn & Hf & Hx) end ]
  | key_in _ (map key_of ?tb) = false =>
      first
      [ match goal with V : var_table tb _ |- _ => let Hf := fresh "Hf" in pose proof (var_table_missing _ _ _ _ _ V Kin) as Hf end
      | match goal with V : value_table tb _ |- _ => let Hf := fresh "Hf" in pose proof (value_table_missing _ _ _ _ _ V Kin) as Hf end ]
  | key_in _ ?tb = true =>
      match goal with V : division_table tb _ |- _ => let Hf := fresh "Hf" in pose proof (division_table_found _ _ _ _ _ V Kin) as Hf end
  | key_in _ ?tb = false =>
      match goal with V : division_table tb _ |- _ => let Hf := fresh "Hf" in pose proof (division_table_missing _ _ _ _ _ V Kin) as Hf end
  end.
(* A step of a member of the Builder, where `step` does not take it. *)
Ltac builder_step := first [ match goal with
  | H : ?x = RVal (enc_of_term ?t) /\ _ |- _ => is_var x; lazymatch t with
      | ?f _ => let k := fresh "k" in let K := fresh "K" in remember t as k eqn:K
      | ?f _ _ => let k := fresh "k" in let K := fresh "K" in remember t as k eqn:K
      | ?f _ _ _ => let k := fresh "k" in let K := fresh "K" in remember t as k eqn:K end
  | H : ?x = RVal _ /\ _ |- _ => is_var x;
    let E := fresh "E" in let F := fresh "F" in destruct H as [E F]; subst x end | lazymatch goal with
  | |- wp (load _) _ _ _ => eapply wp_load; [cbn [memory]; own_fetch | reflexivity | cbv beta iota]
  | |- wp (peek _) _ _ _ => eapply wp_peek; [cbn [memory]; own_fetch | cbv beta iota]
  | |- wp (store_converted _ _ (VInt _ _)) _ _ _ =>
      eapply wp_store_int; [cbn [memory]; own_fetch | first [left; reflexivity | right; eexists; reflexivity] | convert_tac |]
  | |- wp (copy _ ?v) _ _ _ =>
      lazymatch eval lazy in (is_scalar v) with
      | true => fail
      | _ => let m := fresh "m" in let L := fresh "L" in
             apply wp_copy_once; [first [copying_tac | solve [copy_with ltac:(apply tree_copies; assumption)]] | intros m L
               | let x := fresh "x" in let X := fresh "X" in intros m x L X]; cbv beta iota
      end
  | |- wp (initialize _ kernel_layout (RClass 22%positive) (VInit [VEnum _ _; _; enc_of_term _; VInt _ _; VInt _ _])) _ _ _ =>
      eapply wp_initialize_class; [first [apply coerce_avar | apply coerce_avar_object] | cbv beta iota];
      repeat match goal with |- context [convert ?k ?z] => closed_number z; let r := eval vm_compute in (convert k z) in change (convert k z) with r end
  | |- wp (binary _ BNe (VIter _ _) (VIter _ _)) _ _ _ => eapply wp_iterators_differ; [cbn [memory]; own_fetch | cbv beta iota]
  | |- context [snd (?a, key_in ?k ?ks)] => cbn [fst snd Nat.add]; let Kin := fresh "Kin" in
      first [match goal with H : key_in k ks = _ |- _ => rewrite H end
            | destruct (key_in k ks) eqn:Kin; key_decided Kin; rewrite ?length_map ]
  | |- wp (if negb (Nat.eqb ?x ?y) then _ else _) _ _ _ =>
      rewrite ?length_map; match goal with |- wp (if negb (Nat.eqb ?x ?y) then _ else _) _ _ _ => destruct (Nat.eqb_spec x y) end; cbn [negb]; try (exfalso; lia)
  | |- wp (part _ _) _ _ _ => eapply wp_part_at; [cbn [root memory at_cell member]; lookup_tac
      | unfold current; cbn [version generation at_cell member]; rewrite ?Nat.eqb_refl; reflexivity
      | cbn [extend is_dynamic root version path at_cell member generation List.app]; cbv beta iota]
  | |- wp (anchor _) _ _ _ => eapply wp_anchor_at; [cbn [root memory at_cell member]; lookup_tac
      | unfold current; cbn [version generation at_cell member]; rewrite ?Nat.eqb_refl; reflexivity
      | cbn [root version path at_cell generation member]; cbv beta iota]
  | |- forall n' : nat, _ <= n' -> _ => let n1 := fresh "n" in let L := fresh "L" in intros n1 L
  | |- forall (n' : nat) (x : exception_kind), _ <= n' -> _ =>
      let n1 := fresh "n" in let x := fresh "x" in let L := fresh "L" in let X := fresh "X" in intros n1 x L X
  | |- wp (find_row _ _ _ _ _) _ _ _ => find_key
  | |- wp (again _ _ _ _) _ _ _ => find_key
  | |- wp (destroying _ _) _ _ _ => apply wp_destroying
  | |- wp (if negb true then _ else _) _ _ _ => apply wp_branch_not
  | |- wp (if negb false then _ else _) _ _ _ => apply wp_branch_not end | step ].
Ltac builder_run := repeat (repeat builder_step; try (split_if; try (exfalso; congruence))).

(* variable, when the key is in the map already. *)
Lemma variable_found_model : forall sig bodies G nf l St w s fs i, find_var (svarmap St) w s (rfactors w s fs) = Some i ->
  Linear.variable sig bodies G nf (S l) St w s fs = Some (St, i).
Proof. intros sig bodies G nf l St w s fs i F. cbn [Linear.variable]. rewrite F. reflexivity. Qed.
(* The index a row of the map of variables holds is a uint32_t. *)
Lemma var_row_index_fits : forall vt xt dt rt j w s t i, tables_fit vt xt dt rt -> nth_error vt j = Some (w, s, t, i) ->
  (Z.of_nat i mod 4294967296 = Z.of_nat i)%Z.
Proof.
  intros vt xt dt rt j w s t i (T & _) E. apply every_forall in T. rewrite Forall_forall in T.
  destruct (T _ (nth_error_In _ _ E)) as (_ & _ & Fi). unfold fits_index in Fi. apply Z.mod_small. lia.
Qed.
(* The end of variable when the key is in the map: the Builder as it was, and the index of its row. *)
Ltac variable_found_post :=
  lazymatch goal with |- exists _ : cell, _ =>
    cbn [memory next]; rewrite ?Z.sub_add;
    match goal with |- exists _, update ?c0 ?X ?N = _ /\ _ => exists X; split; [reflexivity | split; [lia | left]] end;
    match goal with Hn : nth_error ?vt _ = Some (_, _, _, ?i), T : tables_fit ?vt _ _ _ |- _ =>
      rewrite (var_row_index_fits _ _ _ _ _ _ _ _ _ T Hn) end;
    match goal with Hf : find_var (svarmap ?St) ?w ?s ?k = Some ?i, K : ?k = rfactors ?w ?s ?fs |- _ =>
      exists (V_index i), St; split; [reflexivity | split; [match goal with |- builder_at (update ?c0 ?X ?N) _ _ _ _ _ _ =>
        replace (update c0 X N) with N; [assumption | symmetry; apply update_self; assumption] end | exists i; split; [reflexivity|]]];
      exists 1; intros l' Hl'; destruct l' as [|l']; [lia|]; apply variable_found_model; rewrite <- K; exact Hf end
  end.
