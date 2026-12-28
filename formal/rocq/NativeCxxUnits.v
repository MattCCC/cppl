(* The arguments of a call as units ([expr.call]/8): each unit evaluates its
   argument and then initializes its parameter from it, and the units run one
   after the other in the order the platform chooses. A by-value parameter is
   initialized where its argument was evaluated: the copy may ask for storage,
   and a move empties the object it moves from before the next unit starts.

   The proof rule below covers every order of units that change the store,
   provided the changes commute: the store after a set of units is then the
   same whatever the order, and each unit needs to be followed only from the
   stores some set of the others can leave. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder.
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

(* Splits a hypothesis coerce ... = Some w into the cases of coerce. *)
Ltac coerce_cases H :=
  cbn [coerce] in H; cbv beta iota zeta in H;
  repeat (match type of H with
  | Some _ = Some _ => injection H as <-
  | None = Some _ => discriminate H
  | context [blank ?l (S (S ?n)) (RExp ?a ?b)] =>
      change (blank l (S (S n)) (RExp a b)) with (option_map (VExp a b true) (blank l (S n) a)) in H
  | context [option_map _ ?o] => destruct o eqn:?; cbn [option_map] in H
  | context [match ?x with _ => _ end] => destruct x eqn:?; cbv beta iota zeta in H
  end).

Lemma coerce_fixed : forall layout f t v w, coerce layout (S f) t v = Some w ->
  forall f', coerce layout (S f') t w = Some w.
Proof.
  intros layout f t v w H f'. destruct t; destruct v; coerce_cases H.
  all: cbn [has_type] in *; try discriminate.
  all: cbn [coerce]; cbv beta iota zeta; try rewrite convert_idem; try (rewrite convert_in by assumption); try reflexivity.
  all: repeat (match goal with |- context [match ?x with _ => _ end] => destruct x eqn:?; cbv beta iota zeta; cbn [has_type] in * end);
    try congruence.
  all: rewrite ?Pos.eqb_refl in *; congruence.
Qed.
Lemma coerce_not_braced : forall layout f t v w, coerce layout (S f) t v = Some w -> forall xs, w <> VInit xs.
Proof.
  intros layout f t v w H. destruct t; destruct v; coerce_cases H.
  all: intros ys E; subst; cbn [has_type] in *; discriminate.
Qed.

(* A value that initializing an object of type t gives unchanged. *)
Definition settled (layout : sym -> option (list (sym * rty * option value))) (t : rty) (w : value) : Prop :=
  (forall xs, w <> VInit xs) /\ coerce layout conversion_depth t w = Some w.

Lemma coerce_settled : forall layout t v w, coerce layout conversion_depth t v = Some w -> settled layout t w.
Proof.
  intros layout t v w H. split; [exact (coerce_not_braced _ _ _ _ _ H) | exact (coerce_fixed _ _ _ _ _ H _)].
Qed.
Lemma initialize_plain : forall E layout t w, (forall xs, w <> VInit xs) ->
  initialize E layout t w = of_option (coerce layout conversion_depth t w).
Proof. intros E layout t w N. destruct t; destruct w; try reflexivity; exfalso; eapply N; reflexivity. Qed.
Lemma settled_initialize : forall E layout t w, settled layout t w ->
  forall d s, initialize E layout t w d s = Some (Returned s w).
Proof. intros E layout t w [N C] d s. rewrite (initialize_plain _ _ _ _ N), C. reflexivity. Qed.
Lemma into_value : forall E layout t v d s, into E layout t (RVal v) d s = initialize E layout t v d s.
Proof. intros E layout t v d s. destruct t; reflexivity. Qed.
Lemma into_plain : forall E layout t r, t <> RSpan ->
  forall d s, into E layout t r d s = (v <- obtain E r ; initialize E layout t v) d s.
Proof. intros E layout t r N d s. destruct t; try reflexivity. contradiction. Qed.

(* A copy gives the value copied, a conversion what it converted to. *)
Lemma copy_value : forall E v d s s' w, copy E v d s = Some (Returned s' w) -> w = v.
Proof.
  intros E v d s s' w H. unfold copy, chain, acquire, ret, raise, undefined in H.
  destruct (copying v); [destruct (owns_storage v)|..]; try (destruct (serve _ _ _ _)); try discriminate H; injection H as _ <-; reflexivity.
Qed.
Lemma of_option_value : forall A (o : option A) d s s' w, of_option o d s = Some (Returned s' w) -> o = Some w.
Proof. intros A [a|] d s s' w H; unfold of_option, ret, undefined in H; [injection H as _ <-; reflexivity | discriminate H]. Qed.

(* Initializing reads the store only for a range given by two iterators, and
   copies only a braced list it makes a vector of; otherwise it converts. *)
Lemma initialize_shape : forall E layout t v,
  (forall d s, initialize E layout t v d s = of_option (coerce layout conversion_depth t v) d s) \/
  (exists p q j, t = RStr /\ v = VInit [VIter p 0; VIter q j]) \/
  (exists u p q j, t = RVec u /\ v = VInit [VIter p 0; VIter q j]) \/
  (exists u, t = RVec u /\ forall d s, initialize E layout t v d s = (w <- of_option (coerce layout conversion_depth t v) ; copy E w) d s).
Proof.
  intros E layout t v.
  destruct t; try (left; intros; reflexivity); destruct v; try (left; intros; reflexivity);
    lazymatch goal with |- context [VInit ?l] => destruct l as [|x [|y [|z zs]]] end; try (left; intros; reflexivity);
    try (right; right; right; eexists; split; [reflexivity | intros; reflexivity]);
    destruct x; try (left; intros; reflexivity); try (right; right; right; eexists; split; [reflexivity | intros; reflexivity]);
    destruct i; try (left; intros; reflexivity); try (right; right; right; eexists; split; [reflexivity | intros; reflexivity]);
    destruct y; try (left; intros; reflexivity); try (right; right; right; eexists; split; [reflexivity | intros; reflexivity]).
  - right; left. eexists _, _, _. split; reflexivity.
  - right; right; left. eexists _, _, _, _. split; reflexivity.
Qed.
Ltac settled_by_type := split; [intros ys Ey; discriminate Ey | unfold conversion_depth; cbn [coerce has_type]; reflexivity].
Lemma initialize_settled : forall E layout t v d s s' w,
  initialize E layout t v d s = Some (Returned s' w) -> settled layout t w.
Proof.
  intros E layout t v d s s' w H.
  destruct (initialize_shape E layout t v) as [Ep | [(p & q & j & -> & ->) | [(u & p & q & j & -> & ->) | (u & -> & Ep)]]].
  - rewrite Ep in H. exact (coerce_settled _ _ _ _ (of_option_value _ _ _ _ _ _ H)).
  - cbn [initialize] in H. unfold chain in H. destruct (load p d s) as [[s1 x|s1 ex| |]|]; try discriminate H.
    destruct x; try discriminate H. unfold acquire in H. destruct (serve _ _ _ _); try discriminate H.
    unfold ret in H. injection H as _ <-. settled_by_type.
  - cbn [initialize] in H. unfold chain in H. destruct (load p d s) as [[s1 x|s1 ex| |]|]; try discriminate H.
    destruct x; try discriminate H; apply copy_value in H; subst w; settled_by_type.
  - rewrite Ep in H. destruct (coerce layout conversion_depth (RVec u) v) as [x|] eqn:O; [|discriminate H].
    cbv beta iota delta [chain of_option ret] in H. apply copy_value in H. subst w. exact (coerce_settled _ _ _ _ O).
Qed.

(* What a by-value parameter was initialized to is taken again unchanged and
   without any effect: the callee may initialize its parameter from it as it
   does from any argument. This holds of every type, a span included. *)
Theorem into_settled : forall E layout t r d s s' w,
  into E layout t r d s = Some (Returned s' w) -> settled layout t w.
Proof.
  intros E layout t r d s s' w H.
  assert (D : t = RSpan \/ t <> RSpan) by (destruct t; (left; reflexivity) || (right; discriminate)).
  destruct D as [->|N].
  - destruct r as [v|p|p]; [rewrite into_value in H; exact (initialize_settled _ _ _ _ _ _ _ _ H)| |];
      unfold into, chain in H; destruct (load p d s) as [[s1 x|s1 ex| |]|]; try discriminate H;
      destruct x; try discriminate H; try (destruct (part p (PIdx 0) d s1) as [[s2 q|s2 ex| |]|]; try discriminate H);
      unfold ret in H; injection H as _ <-; settled_by_type.
  - rewrite into_plain in H by exact N. unfold chain in H.
    destruct (obtain E r d s) as [[s1 x|s1 ex| |]|]; try discriminate H. exact (initialize_settled _ _ _ _ _ _ _ _ H).
Qed.
Theorem settled_again : forall E layout t r d s s' v,
  into E layout t r d s = Some (Returned s' v) ->
  forall d' s'', into E layout t (RVal v) d' s'' = Some (Returned s'' v).
Proof.
  intros E layout t r d s s' v H d' s''. rewrite into_value. exact (settled_initialize _ _ _ _ (into_settled _ _ _ _ _ _ _ _ H) d' s'').
Qed.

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

(* The callee side: a parameter settled to v is v again. *)
Theorem settle_again : forall E layout t r d s s' v,
  settle E layout (ByValue t) r d s = Some (Returned s' (RVal v)) ->
  forall d' s'', into E layout t (RVal v) d' s'' = Some (Returned s'' v).
Proof.
  intros E layout t r d s s' v H. unfold settle, chain in H.
  destruct (into E layout t r d s) as [[s1 x|s1 ex| |]|] eqn:I; try discriminate H. cbn in H. injection H as _ <-.
  exact (settled_again _ _ _ _ _ _ _ _ I).
Qed.

(* A value converted to a scalar type is a scalar, an integer without a value,
   or a braced list, and none of them owns storage. *)
Lemma scalar_coerce : forall layout f t v w, scalar_type t = true -> coerce layout (S f) t v = Some w ->
  owns_storage v = false /\ (is_scalar v = true \/ (exists xs, v = VInit xs) \/ (exists k, v = VUninit k)).
Proof.
  intros layout f t v w T H. destruct t; try discriminate T; destruct v; coerce_cases H.
  all: repeat match goal with Hx : has_type _ ?x = true |- _ => is_var x; destruct x; cbn [has_type] in Hx; try discriminate Hx end.
  all: cbn [has_type] in *; try discriminate.
  all: cbn [owns_storage is_scalar]; split; [reflexivity|]; first [left; reflexivity | right; left; eexists; reflexivity | right; right; eexists; reflexivity].
Qed.
Lemma load_state : forall p d s s' v, load p d s = Some (Returned s' v) -> s' = s /\ fetch (memory s) p = Some v /\ proper v = true.
Proof.
  intros p d s s' v H. unfold load in H. destruct (fetch (memory s) p) as [v0|]; [|discriminate H].
  destruct v0; try discriminate H; injection H as <- <-; repeat split; reflexivity.
Qed.
Lemma copy_state : forall E v d s s' w, copy E v d s = Some (Returned s' w) -> s' = s \/ owns_storage v = true.
Proof.
  intros E v d s s' w H. unfold copy, chain, acquire, ret, raise, undefined in H.
  destruct (copying v); [destruct (owns_storage v)|..]; try (destruct (serve _ _ _ _)); try discriminate H; injection H as <- _; auto.
Qed.
Lemma part_state : forall p st d s s' q, part p st d s = Some (Returned s' q) -> s' = s.
Proof.
  intros p st d s s' q H. unfold part in H. destruct (lookup (root p) (memory s)); [destruct (current p c)|]; try discriminate H.
  injection H as <- _. reflexivity.
Qed.
Lemma initialize_scalar : forall E layout t v d s s' w, scalar_type t = true ->
  initialize E layout t v d s = Some (Returned s' w) -> s' = s /\ coerce layout conversion_depth t v = Some w.
Proof.
  intros E layout t v d s s' w T H.
  destruct (initialize_shape E layout t v) as [Ep | [(p & q & j & -> & _) | [(u & p & q & j & -> & _) | (u & -> & _)]]]; try discriminate T.
  rewrite Ep in H. destruct (coerce layout conversion_depth t v) as [x|]; cbv [of_option ret undefined] in H; [|discriminate H].
  injection H as <- <-. split; reflexivity.
Qed.

(* Initializing a parameter of a scalar type changes neither the store nor the
   counter, but where it moves from an object holding a braced list that was
   never given a type. *)
Theorem scalar_settle_still : forall E layout t r d s s' r', scalar_type t = true ->
  settle E layout (ByValue t) r d s = Some (Returned s' r') ->
  s' = s \/ exists p xs, r = RMove p /\ fetch (memory s) p = Some (VInit xs).
Proof.
  intros E layout t r d s s' r' T H. unfold settle, chain in H.
  destruct (into E layout t r d s) as [[s1 x|s1 ex| |]|] eqn:I; try discriminate H. unfold ret in H. injection H as <- _.
  assert (D : t = RSpan \/ t <> RSpan) by (destruct t; (left; reflexivity) || (right; discriminate)).
  assert (Span : forall p, into E layout RSpan (RLoc p) d s = Some (Returned s1 x) \/ into E layout RSpan (RMove p) d s = Some (Returned s1 x) -> s1 = s).
  { intros p Hp. assert (Hq : (v <- load p ; match v with
      | VVec _ xs => q <- part p (PIdx 0) ; ret (VSpan (Place (root p) (version q) (path p)) 0 (List.length xs))
      | VSpan _ _ _ => ret v | _ => undefined end) d s = Some (Returned s1 x)) by (destruct Hp as [Hp|Hp]; exact Hp).
    unfold chain in Hq. destruct (load p d s) as [[s2 y|s2 ex| |]|] eqn:L; try discriminate Hq.
    apply load_state in L. destruct L as (-> & _). destruct y; try discriminate Hq;
      try (destruct (part p (PIdx 0) d s) as [[s3 q|s3 ex| |]|] eqn:Pq; try discriminate Hq; apply part_state in Pq; subst s3);
      unfold ret in Hq; injection Hq as <- _; reflexivity. }
  destruct r as [v|p|p].
  - rewrite into_value in I. left. exact (proj1 (initialize_scalar _ _ _ _ _ _ _ _ T I)).
  - destruct D as [->|N]; [left; exact (Span p (or_introl I))|].
    left. rewrite into_plain in I by exact N. cbn [obtain] in I. unfold chain in I.
    destruct (load p d s) as [[s2 y|s2 ex| |]|] eqn:L; try discriminate I. apply load_state in L. destruct L as (-> & _ & _).
    destruct (copy E y d s) as [[s3 z|s3 ex| |]|] eqn:Cp; try discriminate I.
    pose proof (copy_value _ _ _ _ _ _ Cp) as ->. apply initialize_scalar in I; [|exact T]. destruct I as [-> I].
    destruct (scalar_coerce _ _ _ _ _ T I) as [O _]. destruct (copy_state _ _ _ _ _ _ Cp) as [E3|E3]; [exact E3 | congruence].
  - destruct D as [->|N]; [left; exact (Span p (or_intror I))|].
    rewrite into_plain in I by exact N. cbn [obtain] in I. unfold chain in I.
    destruct (load p d s) as [[s2 y|s2 ex| |]|] eqn:L; try discriminate I. apply load_state in L. destruct L as (-> & Fy & Py).
    destruct (is_scalar y) eqn:Sy.
    + left. unfold ret in I. apply initialize_scalar in I; [|exact T]. exact (proj1 I).
    + destruct (store false p (moved_from y) d s) as [[s3 []|s3 ex| |]|]; try discriminate I. unfold ret in I.
      apply initialize_scalar in I; [|exact T]. destruct I as [_ I].
      destruct (scalar_coerce _ _ _ _ _ T I) as [_ [Sc|[(xs & ->)|(k & ->)]]]; [congruence | | discriminate Py].
      right. exists p, xs. split; [reflexivity | exact Fy].
Qed.
(* Computations that agree from s. *)
Lemma wp_same : forall A (m m' : exec A) Q X s, (forall d, m d s = m' d s) -> wp m Q X s -> wp m' Q X s.
Proof. intros A m m' Q X s H (o & [n R] & P). exists o. split; [exists n; intros d L; rewrite <- H; exact (R d L) | exact P]. Qed.
(* A unit is its operand and then the settling. *)
Lemma wp_unit : forall E layout u m Q X s,
  wp (act u) (fun t r => wp (settle E layout m r) Q X t) X s -> wp (act (unit_of E layout u m)) Q X s.
Proof. intros E layout u m Q X s H. apply wp_chain. exact H. Qed.
Lemma wp_unit_reference : forall E layout u Q X s, wp (act u) Q X s -> wp (act (unit_of E layout u ByReference)) Q X s.
Proof. intros E layout u Q X s H. apply wp_unit. eapply wp_mono; [exact H | intros t r K; apply wp_ret, K | auto]. Qed.

(* ------------------------------------------------------------------------ *)
(* The base rule: operands in any order, the store threaded through them.   *)

(* The operands of p one after another from store M and counter c: what each
   gave and how far it moved the counter, and the store and counter they leave. *)
Inductive passed : heap -> list (nat * operand) -> nat -> list (nat * (rv * nat)) -> heap -> nat -> Prop :=
| passed_none : forall M c, passed M [] c [] M c
| passed_one : forall M i u p c r d N fs M' c',
    ends (act u) (State M c) (Returned (State N (d + c)) r) -> passed N p (d + c) fs M' c' ->
    passed M ((i, u) :: p) c ((i, (r, d)) :: fs) M' c'.

(* The counter they leave is the sum of the distances. *)
Lemma passed_total : forall M p c fs M' c', passed M p c fs M' c' -> c' = total (map snd fs) + c.
Proof. intros M p c fs M' c' F. induction F; [reflexivity|]. cbn [map snd total]. lia. Qed.

(* I says of the operands still to come which stores they may start from. *)
Lemma wp_each_along : forall A X n (I : list (nat * operand) -> heap -> Prop) p got (k : list (nat * rv) -> exec A) Q M c,
  I p M -> n <= c ->
  (forall pre i u rest, p = pre ++ (i, u) :: rest -> forall N j, I ((i, u) :: rest) N -> n <= j ->
     wp (act u) (fun t _ => I rest (memory t) /\ exists d, next t = further d j) X (State N j)) ->
  (forall fs M' c', passed M p c fs M' c' -> I [] M' -> wp (k (rev_append (map kept fs) got)) Q X (State M' c')) ->
  wp (each p got k) Q X (State M c).
Proof.
  intros A X n I p. induction p as [|[i u] p IH]; intros got k Q M c HI L Step K; cbn [each].
  - exact (K [] M c (passed_none M c) HI).
  - apply wp_chain. destruct (Step [] i u p eq_refl M c HI L) as (o & R & P). exists o. split; [exact R|].
    destruct o as [[N c'] r|t e| |]; try exact P.
    destruct P as (HN & d & Ec). cbn [memory next] in HN, Ec. rewrite further_add in Ec. subst c'.
    apply IH; [exact HN | lia | |].
    + intros pre i' u' rest Ep. apply (Step ((i, u) :: pre) i' u' rest). rewrite Ep. reflexivity.
    + intros fs M' c' F HI'. exact (K ((i, (r, d)) :: fs) M' c' (passed_one M i u p c r d N fs M' c' R F) HI').
Qed.

(* The operands of a group without moves, in whichever order the platform
   takes, with an invariant I p rest N: in the order p, the store N is one the
   operands still to come (rest) may start from. *)
Theorem wp_passed_along : forall E A us (K : list rv -> exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) M n
    (I : list (nat * operand) -> list (nat * operand) -> heap -> Prop),
  free false us = true ->
  (forall p, Permutation p (indexed 0 us) -> I p p M) ->
  (forall p pre i u rest, Permutation p (indexed 0 us) -> p = pre ++ (i, u) :: rest ->
     forall N j, I p ((i, u) :: rest) N -> n <= j ->
     wp (act u) (fun t _ => I p rest (memory t) /\ exists d, next t = further d j) X (State N j)) ->
  (forall p fs M' c', Permutation p (indexed 0 us) -> passed M p (S n) fs M' c' -> I p [] M' ->
     wp (match gathered (List.length us) 0 (rev_append (map kept fs) []) with Some rs => K rs | None => undefined end) Q X (State M' c')) ->
  wp (among E false us K) Q X (State M n).
Proof.
  intros E A us K Q X M n I F H0 Step C. unfold among. rewrite F.
  change (wp (in_any_order (turn E n) us K) Q X (State M (S n))). unfold in_any_order.
  set (p := ordered (List.length us) (turn E n) (indexed 0 us)).
  assert (P : Permutation p (indexed 0 us)) by (apply ordered_perm, indexed_length).
  apply (wp_each_along _ X n (I p)); [exact (H0 p P) | lia | |].
  - intros pre i u rest Ep N j HI L. exact (Step p pre i u rest P Ep N j HI L).
  - intros fs M' c' Fd HI. exact (C p fs M' c' P Fd HI).
Qed.

(* The same with an invariant G of the store that every operand keeps. *)
Theorem wp_passed : forall E A us (K : list rv -> exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) M n
    (G : heap -> Prop),
  free false us = true -> G M ->
  (forall u, In u us -> forall N j, G N -> n <= j ->
     wp (act u) (fun t _ => G (memory t) /\ exists d, next t = further d j) X (State N j)) ->
  (forall p fs M' c', Permutation p (indexed 0 us) -> passed M p (S n) fs M' c' ->
     wp (match gathered (List.length us) 0 (rev_append (map kept fs) []) with Some rs => K rs | None => undefined end) Q X (State M' c')) ->
  wp (among E false us K) Q X (State M n).
Proof.
  intros E A us K Q X M n G F HG Step C. apply (wp_passed_along E A us K Q X M n (fun _ _ N => G N) F).
  - intros p _. exact HG.
  - intros p pre i u rest P Ep N j HN L. apply (Step u); [|exact HN | exact L].
    assert (H : In (i, u) (indexed 0 us)) by (apply (Permutation_in _ P); rewrite Ep; apply in_or_app; right; left; reflexivity).
    apply indexed_in in H. rewrite Nat.sub_0_r in H. exact (nth_error_In _ _ (proj2 H)).
  - intros p fs M' c' P Fd _. exact (C p fs M' c' P Fd).
Qed.

(* ------------------------------------------------------------------------ *)
(* Operands whose effects commute.                                         *)

(* An operand, what it does to the store when it returns (None: nothing), and
   what it gives from a counter j: how far it moves the counter and its result.
   The effect is a function of the store, so a run of the operand from any
   store some others left is described by one function. *)
Record piece : Type := Piece { op : operand ; effect : option (heap -> heap) ; gives : nat -> nat -> rv -> Prop }.

Definition does (w : piece) : heap -> heap := match effect w with Some f => f | None => fun N => N end.
Definition acts (w : piece) : bool := match effect w with Some _ => true | None => false end.
Definition does_at (ws : list piece) (i : nat) : heap -> heap :=
  match nth_error ws i with Some w => does w | None => fun N => N end.
Definition acts_at (ws : list piece) (i : nat) : bool :=
  match nth_error ws i with Some w => acts w | None => false end.
(* The store after the pieces at the positions S, from M. *)
Definition done_by (ws : list piece) (S : list nat) (M : heap) : heap := fold_left (fun N i => does_at ws i N) S M.
Definition all_done (ws : list piece) (M : heap) : heap := fold_left (fun N w => does w N) ws M.
(* The positions of the pieces other than the i-th. *)
Definition all_others (ws : list piece) (i : nat) : list nat := filter (fun j => negb (Nat.eqb j i)) (seq 0 (List.length ws)).
(* Those of them that change the store. *)
Definition others (ws : list piece) (i : nat) : list nat := filter (acts_at ws) (all_others ws i).
(* The sub-lists of l, in the order of l. *)
Fixpoint subs {X} (l : list X) : list (list X) :=
  match l with [] => [[]] | x :: l => subs l ++ map (cons x) (subs l) end.

Lemma filter_subs : forall X (g : X -> bool) l, In (filter g l) (subs l).
Proof.
  intros X g l. induction l as [|x l IH]; cbn [filter subs]; [left; reflexivity|].
  apply in_or_app. destruct (g x); [right; apply in_map, IH | left; exact IH].
Qed.
Lemma subs_trans : forall X (l2 l1 S : list X), In S (subs l1) -> In l1 (subs l2) -> In S (subs l2).
Proof.
  intros X l2. induction l2 as [|x l2 IH]; intros l1 S H1 H2; cbn [subs] in H2 |- *.
  - destruct H2 as [<-|[]]. exact H1.
  - apply in_app_or in H2. apply in_or_app. destruct H2 as [H2|H2]; [left; exact (IH _ _ H1 H2)|].
    apply in_map_iff in H2. destruct H2 as (l1' & <- & H2). cbn [subs] in H1. apply in_app_or in H1.
    destruct H1 as [H1|H1]; [left; exact (IH _ _ H1 H2)|].
    apply in_map_iff in H1. destruct H1 as (S' & <- & H1). right. apply in_map. exact (IH _ _ H1 H2).
Qed.
Lemma others_all : forall ws i S, In S (subs (others ws i)) -> In S (subs (all_others ws i)).
Proof. intros ws i S H. exact (subs_trans _ _ _ _ H (filter_subs _ _ _)). Qed.

Lemma does_still : forall ws i N, acts_at ws i = false -> does_at ws i N = N.
Proof.
  intros ws i N H. unfold acts_at, does_at in *. destruct (nth_error ws i) as [w|]; [|reflexivity].
  unfold acts, does in *. destruct (effect w); [discriminate | reflexivity].
Qed.
Lemma done_by_acting : forall ws D M, done_by ws D M = done_by ws (filter (acts_at ws) D) M.
Proof.
  intros ws D. induction D as [|i D IH]; intros M; [reflexivity|]. cbn [filter]. unfold done_by. cbn [fold_left].
  destruct (acts_at ws i) eqn:A; cbn [fold_left]; [apply IH|]. rewrite (does_still _ _ _ A). apply IH.
Qed.
Lemma fold_perm : forall (f : nat -> heap -> heap), (forall a b N, f a (f b N) = f b (f a N)) ->
  forall l l', Permutation l l' -> forall M, fold_left (fun N i => f i N) l M = fold_left (fun N i => f i N) l' M.
Proof.
  intros f C l l' P. induction P as [| x l l' P IH | x y l | l l' l'' P1 IH1 P2 IH2]; intros M; cbn [fold_left].
  - reflexivity.
  - apply IH.
  - rewrite C. reflexivity.
  - rewrite IH1. apply IH2.
Qed.

(* The effects of the pieces commute. *)
Definition commuting (ws : list piece) : Prop :=
  forall w w' f f', In w ws -> In w' ws -> effect w = Some f -> effect w' = Some f' -> forall N, f (f' N) = f' (f N).

Lemma does_commute : forall ws, commuting ws -> forall i j N, does_at ws i (does_at ws j N) = does_at ws j (does_at ws i N).
Proof.
  intros ws Com i j N. unfold does_at. destruct (nth_error ws i) as [w|] eqn:Wi; destruct (nth_error ws j) as [w'|] eqn:Wj; try reflexivity.
  unfold does. destruct (effect w) as [f|] eqn:F; destruct (effect w') as [f'|] eqn:F'; try reflexivity.
  exact (Com w w' f f' (nth_error_In _ _ Wi) (nth_error_In _ _ Wj) F F' N).
Qed.

(* The operands done before the i-th, in whatever order, leave the store some
   sub-list of the others that change it leaves. *)
Lemma done_by_others : forall ws, commuting ws ->
  forall D i M, NoDup D -> ~ In i D -> (forall x, In x D -> x < List.length ws) ->
  exists S, In S (subs (others ws i)) /\ done_by ws D M = done_by ws S M.
Proof.
  intros ws Com D i M N Ni L. exists (filter (fun j => existsb (Nat.eqb j) D) (others ws i)). split; [apply filter_subs|].
  rewrite done_by_acting. apply fold_perm; [exact (does_commute ws Com)|].
  apply NoDup_Permutation.
  - apply NoDup_filter. exact N.
  - apply NoDup_filter, NoDup_filter, NoDup_filter, seq_NoDup.
  - intros x. unfold others, all_others. rewrite !filter_In, in_seq, existsb_exists, Bool.negb_true_iff, Nat.eqb_neq. split.
    + intros [H A]. split; [split; [split; [split; [lia | exact (L x H)] | intros ->; exact (Ni H)] | exact A] |].
      exists x. split; [exact H | apply Nat.eqb_refl].
    + intros [[_ A] (y & H & E)]. apply Nat.eqb_eq in E. subst y. split; [exact H | exact A].
Qed.

Lemma done_by_seq : forall rest pre M,
  fold_left (fun N i => does_at (pre ++ rest) i N) (seq (List.length pre) (List.length rest)) M = fold_left (fun N w => does w N) rest M.
Proof.
  intros rest. induction rest as [|w rest IH]; intros pre M; [reflexivity|]. cbn [List.length seq fold_left].
  assert (Dw : does_at (pre ++ w :: rest) (List.length pre) = does w).
  { unfold does_at. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  rewrite Dw. replace (pre ++ w :: rest) with ((pre ++ [w]) ++ rest) by (rewrite <- app_assoc; reflexivity).
  replace (S (List.length pre)) with (List.length (pre ++ [w])) by (rewrite length_app; cbn; lia). apply IH.
Qed.
Lemma done_by_all : forall ws M, done_by ws (seq 0 (List.length ws)) M = all_done ws M.
Proof. intros ws M. exact (done_by_seq ws [] M). Qed.

Lemma indexed_seq : forall (R : nat -> rv * nat -> Prop) X (us : list X) k (fs : list (nat * (rv * nat))),
  Forall2 (fun iu f => fst f = fst iu /\ R (fst iu) (snd f)) (indexed k us) fs ->
  Forall2 R (seq k (List.length us)) (map snd fs) /\ map fst fs = seq k (List.length us).
Proof.
  intros R X us. induction us as [|u us IH]; intros k fs F; cbn [indexed] in F.
  - inversion F. split; constructor.
  - inversion F as [|iu f p fs' (Hi & Hg) Fs]; subst. destruct (IH _ _ Fs) as [G Ix].
    cbn [fst snd] in Hi, Hg. cbn [map List.length seq]. split; [constructor; [exact Hg | exact G] | rewrite Hi, Ix; reflexivity].
Qed.
(* What the operands gave, by position, in the order they are written: the
   same as followed_gathered, with what is known of each result depending on
   its position. *)
Lemma gathered_indexed : forall (R : nat -> rv * nat -> Prop) (us : list operand) (p : list (nat * operand)) (fs : list (nat * (rv * nat))),
  Permutation p (indexed 0 us) ->
  Forall2 (fun iu f => fst f = fst iu /\ R (fst iu) (snd f)) p fs ->
  exists gs, Forall2 R (seq 0 (List.length us)) gs /\ total gs = total (map snd fs) /\
    gathered (List.length us) 0 (rev_append (map kept fs) []) = Some (map fst gs).
Proof.
  intros R us p fs P G.
  destruct (@Permutation_Forall2 _ _ _ _ _ _ P G) as (fs' & Pf & G').
  destruct (indexed_seq _ _ _ _ _ G') as [Gs Ix].
  exists (map snd fs'). split; [exact Gs|]. split; [exact (total_perm _ _ (Permutation_map snd (Permutation_sym Pf)))|].
  assert (N : NoDup (map fst (rev (map kept fs)))).
  { apply (Permutation_NoDup (l := seq 0 (List.length us))); [|apply seq_NoDup].
    rewrite <- Ix, map_rev, map_map.
    transitivity (map fst fs); [exact (Permutation_map fst (Permutation_sym Pf)) | apply Permutation_rev]. }
  replace (List.length us) with (List.length (map fst (map snd fs'))).
  2: { rewrite !length_map. apply (f_equal (@List.length nat)) in Ix. rewrite length_map, length_seq in Ix. exact Ix. }
  apply gathered_found. intros k r Hk. cbn [Nat.add]. rewrite rev_append_rev, app_nil_r.
  rewrite map_map, nth_error_map in Hk. destruct (nth_error fs' k) as [f|] eqn:Hf; [|discriminate Hk].
  cbn [option_map] in Hk. injection Hk as <-.
  assert (Ek : fst f = k).
  { pose proof (map_nth_error fst k fs' Hf) as Hi. rewrite Ix in Hi.
    assert (Lk : k < List.length us).
    { rewrite <- (length_seq (List.length us) 0). apply nth_error_Some. rewrite Hi. discriminate. }
    apply nth_error_nth with (d := 0) in Hi. rewrite seq_nth in Hi by exact Lk. cbn [Nat.add] in Hi. symmetry. exact Hi. }
  apply found_in; [exact N|]. apply -> in_rev. rewrite <- Ek.
  exact (in_map kept fs f (Permutation_in f (Permutation_sym Pf) (nth_error_In _ _ Hf))).
Qed.

(* Each operand, from every store a sub-list of the others that change it
   leave and from every later counter: it leaves the store as its effect makes
   it, and what it gives is described by gives. It throws only what X allows. *)
Definition from_others (X : state -> exception_kind -> Prop) (ws : list piece) (M : heap) (n : nat) : Prop :=
  forall i w, nth_error ws i = Some w -> forall S, In S (subs (others ws i)) -> forall j, n <= j ->
    wp (act (op w)) (fun t r => memory t = does w (done_by ws S M) /\ exists d, next t = further d j /\ gives w j d r)
      X (State (done_by ws S M) j).
(* What is known of the result at position i. *)
Definition given (ws : list piece) (n i : nat) (g : rv * nat) : Prop :=
  forall w, nth_error ws i = Some w -> exists j, n <= j /\ gives w j (snd g) (fst g).

Lemma nodup_split : forall (D l : list nat) i, NoDup (D ++ i :: l) -> NoDup D /\ ~ In i D.
Proof.
  intros D l i N. split; [exact (NoDup_app_remove_r _ _ (NoDup_remove_1 _ _ _ N))|].
  intros H. apply (NoDup_remove_2 _ _ _ N). apply in_or_app. left. exact H.
Qed.

Lemma passed_gives : forall X ws M n, commuting ws -> from_others X ws M n ->
  forall N p c fs M' c', passed N p c fs M' c' ->
  forall D, N = done_by ws D M -> n <= c -> NoDup (D ++ map fst p) -> (forall x, In x (D ++ map fst p) -> x < List.length ws) ->
  (forall i u, In (i, u) p -> exists w, nth_error ws i = Some w /\ op w = u) ->
  M' = done_by ws (D ++ map fst p) M /\ Forall2 (fun iu f => fst f = fst iu /\ given ws n (fst iu) (snd f)) p fs.
Proof.
  intros X ws M n Com B N p c fs M' c' F.
  induction F as [N c | N i u p c r d N1 fs M' c' R F IH]; intros D EN L Nd Lt Op.
  - split; [rewrite app_nil_r; exact EN | constructor].
  - cbn [map] in Nd, Lt. destruct (nodup_split _ _ _ Nd) as [ND Ni].
    destruct (Op i u (or_introl eq_refl)) as (w & Hw & <-).
    destruct (done_by_others ws Com D i M ND Ni (fun x H => Lt x (in_or_app _ _ _ (or_introl H)))) as (S & HS & ES).
    destruct (B i w Hw S HS c L) as (o & R' & P). rewrite <- ES, <- EN in R', P.
    rewrite (ends_unique _ _ _ _ _ R' R) in P. destruct P as (H1 & d' & H2 & H3). cbn [memory next] in H1, H2.
    rewrite further_add in H2. assert (d' = d) by lia. subst d'.
    assert (EN1 : N1 = done_by ws (D ++ [i]) M).
    { rewrite H1, EN. unfold done_by. rewrite fold_left_app. cbn [fold_left]. unfold does_at at 2. rewrite Hw. reflexivity. }
    destruct (IH (D ++ [i]) EN1 ltac:(lia)) as [HM Fs].
    + rewrite <- app_assoc. exact Nd.
    + intros x H. apply Lt. rewrite <- app_assoc in H. exact H.
    + intros i' u' H. exact (Op i' u' (or_intror H)).
    + split; [rewrite HM, <- app_assoc; reflexivity|]. constructor; [|exact Fs].
      cbn [fst snd]. split; [reflexivity|]. intros w' Hw'. rewrite Hw in Hw'. injection Hw' as <-. exists c. split; [exact L | exact H3].
Qed.

Lemma given_pieces : forall n ws0 ws gs k, (forall i w, nth_error ws i = Some w -> nth_error ws0 (k + i) = Some w) ->
  Forall2 (given ws0 n) (seq k (List.length ws)) gs -> Forall2 (fun w g => exists j, n <= j /\ gives w j (snd g) (fst g)) ws gs.
Proof.
  intros n ws0 ws. induction ws as [|w ws IH]; intros gs k H F; cbn [List.length seq] in F; inversion F as [|i g ix gs' Hg Fs]; subst.
  - constructor.
  - constructor.
    + apply Hg. rewrite <- (Nat.add_0_r k). exact (H 0 w eq_refl).
    + apply (IH _ (S k)); [|exact Fs]. intros i w' E. replace (S k + i) with (k + S i) by lia. exact (H (S i) w' E).
Qed.

(* Operands in any order whose effects on the store commute: each is followed
   from the stores the others that change it can leave before it, and the rest
   from the store all of them leave, whatever is known of what each gave. *)
Theorem wp_effects : forall E A (ws : list piece) (K : list rv -> exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) M n,
  free false (map op ws) = true ->
  commuting ws ->
  from_others X ws M n ->
  (forall gs, Forall2 (fun w g => exists j, n <= j /\ gives w j (snd g) (fst g)) ws gs ->
     wp (K (map fst gs)) Q X (State (all_done ws M) (total gs + S n))) ->
  wp (among E false (map op ws) K) Q X (State M n).
Proof.
  intros E A ws K Q X M n F Com B C.
  assert (Lu : List.length (map op ws) = List.length ws) by apply length_map.
  assert (Fst : forall p, Permutation p (indexed 0 (map op ws)) -> Permutation (map fst p) (seq 0 (List.length ws))).
  { intros p P. rewrite <- Lu, <- indexed_first. exact (Permutation_map fst P). }
  assert (Op : forall p, Permutation p (indexed 0 (map op ws)) -> forall i u, In (i, u) p -> exists w, nth_error ws i = Some w /\ op w = u).
  { intros p P i u H. apply (Permutation_in _ P), indexed_in in H. rewrite Nat.sub_0_r, nth_error_map in H.
    destruct H as [_ H]. destruct (nth_error ws i) as [w|]; [|discriminate H]. injection H as <-. exists w. split; reflexivity. }
  assert (Nd : forall p, Permutation p (indexed 0 (map op ws)) -> NoDup (map fst p))
    by (intros p P; exact (Permutation_NoDup (Permutation_sym (Fst p P)) (seq_NoDup _ _))).
  assert (Lt : forall p, Permutation p (indexed 0 (map op ws)) -> forall x, In x (map fst p) -> x < List.length ws).
  { intros p P x H. apply (Permutation_in _ (Fst p P)), in_seq in H. lia. }
  apply (wp_passed_along E A (map op ws) K Q X M n (fun p rest N => exists pre, p = pre ++ rest /\ N = done_by ws (map fst pre) M) F).
  - intros p _. exists []. split; reflexivity.
  - intros p pre i u rest P Ep N j (pre' & Ep' & EN) L.
    rewrite Ep in Ep'. apply app_inv_tail in Ep'. subst pre'.
    pose proof (Nd p P) as Np. rewrite Ep, map_app in Np. cbn [map fst] in Np. destruct (nodup_split _ _ _ Np) as [ND Ni].
    destruct (done_by_others ws Com (map fst pre) i M ND Ni) as (S & HS & ES).
    { intros x H. apply (Lt p P). rewrite Ep, map_app. apply in_or_app. left. exact H. }
    destruct (Op p P i u) as (w & Hw & <-); [rewrite Ep; apply in_or_app; right; left; reflexivity|].
    rewrite EN, ES. eapply wp_mono; [exact (B i w Hw S HS j L) | | intros t e H; exact H].
    intros t r (Hm & d & Hd & _). split; [|exists d; exact Hd].
    exists (pre ++ [(i, op w)]). split; [rewrite Ep, <- app_assoc; reflexivity|].
    rewrite Hm, map_app, <- ES. transitivity (does_at ws i (done_by ws (map fst pre) M)); [unfold does_at; rewrite Hw; reflexivity | unfold done_by; rewrite fold_left_app; reflexivity].
  - intros p fs M' c' P Fd (pre & Ep & EM). rewrite app_nil_r in Ep. subst pre.
    destruct (passed_gives X ws M n Com B _ _ _ _ _ _ Fd [] eq_refl ltac:(lia) (Nd p P) (Lt p P) (Op p P)) as [_ G].
    destruct (gathered_indexed (given ws n) (map op ws) p fs P G) as (gs & Gs & T & Gd). rewrite Gd.
    rewrite (passed_total _ _ _ _ _ _ Fd), <- T.
    replace M' with (all_done ws M).
    2: { rewrite EM, <- done_by_all. unfold done_by. apply fold_perm; [exact (does_commute ws Com) | exact (Permutation_sym (Fst p P))]. }
    apply C. rewrite Lu in Gs. exact (given_pieces n ws ws gs 0 (fun i w H => H) Gs).
Qed.

(* The same with each operand followed from every sub-list of all the others. *)
Corollary wp_effects_all : forall E A (ws : list piece) (K : list rv -> exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) M n,
  free false (map op ws) = true ->
  commuting ws ->
  (forall i w, nth_error ws i = Some w -> forall S, In S (subs (all_others ws i)) -> forall j, n <= j ->
    wp (act (op w)) (fun t r => memory t = does w (done_by ws S M) /\ exists d, next t = further d j /\ gives w j d r)
      X (State (done_by ws S M) j)) ->
  (forall gs, Forall2 (fun w g => exists j, n <= j /\ gives w j (snd g) (fst g)) ws gs ->
     wp (K (map fst gs)) Q X (State (all_done ws M) (total gs + S n))) ->
  wp (among E false (map op ws) K) Q X (State M n).
Proof.
  intros E A ws K Q X M n F Com B C. apply wp_effects; [exact F | exact Com | | exact C].
  intros i w Hw S HS. exact (B i w Hw S (others_all ws i S HS)).
Qed.

(* Where no operand changes the store, each is followed from the store the
   group starts in only. *)
Lemma others_still : forall ws i, (forall w, In w ws -> effect w = None) -> others ws i = [].
Proof.
  intros ws i H. unfold others. induction (all_others ws i) as [|x l IH]; [reflexivity|]. cbn [filter].
  assert (A : acts_at ws x = false).
  { unfold acts_at. destruct (nth_error ws x) as [w|] eqn:W; [|reflexivity]. unfold acts. rewrite (H w (nth_error_In _ _ W)). reflexivity. }
  rewrite A. exact IH.
Qed.
Lemma wp_ends : forall A (m : exec A) Q X s, wp m Q X s -> wp m (fun t a => Q t a /\ ends m s (Returned t a)) X s.
Proof. intros A m Q X s (o & R & P). exists o. split; [exact R|]. destruct o; try exact P. split; [exact P | exact R]. Qed.

(* The rule for operands that leave the store as it was is the case of
   wp_effects where no operand has an effect: wp_each_order follows from it. *)
Theorem each_order_by_effects : forall E A us (K : list rv -> exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) M n,
  free false us = true -> Forall (safe X M n) us ->
  (forall gs, Forall2 (gave M n) us gs -> wp (K (map fst gs)) Q X (State M (total gs + S n))) ->
  wp (among E false us K) Q X (State M n).
Proof.
  intros E A us K Q X M n F Safe C.
  set (ws := map (fun u => Piece u None (fun j d r => ends (act u) (State M j) (Returned (State M (d + j)) r))) us).
  assert (Us : map op ws = us) by (unfold ws; rewrite map_map; apply map_id).
  assert (Nn : forall w, In w ws -> effect w = None) by (intros w H; unfold ws in H; apply in_map_iff in H; destruct H as (u & <- & _); reflexivity).
  rewrite <- Us. apply wp_effects.
  - rewrite Us. exact F.
  - intros w w' f f' Hw _ Ef _. rewrite (Nn w Hw) in Ef. discriminate Ef.
  - intros i w Hw S HS j L.
    rewrite (others_still ws i Nn) in HS. destruct HS as [<-|[]].
    unfold ws in Hw. rewrite nth_error_map in Hw. destruct (nth_error us i) as [u|] eqn:Hu; [|discriminate Hw]. injection Hw as <-.
    pose proof (proj1 (Forall_forall _ _) Safe u (nth_error_In _ _ Hu) j L) as Su.
    eapply wp_mono; [exact (wp_ends _ _ _ _ _ Su) | | intros t e H; exact H].
    intros [Mt ct] r ((Hm & d & Hd & _) & R). cbn [memory next] in Hm, Hd. subst Mt ct.
    split; [reflexivity|]. exists d. split; [reflexivity|]. cbn [gives]. rewrite further_add in R. exact R.
  - intros gs G.
    assert (AD : all_done ws M = M) by (unfold all_done, ws; clear; induction us as [|u us IH]; [reflexivity | exact IH]).
    rewrite AD. apply C. unfold ws in G. clear -G. revert gs G.
    induction us as [|u us IH]; intros gs G; cbn [map] in G; inversion G as [|w g ws' gs' Hg Gs]; subst; constructor; [exact Hg | exact (IH _ Gs)].
Qed.

(* ------------------------------------------------------------------------ *)
(* The two effects that occur: a move, and a copy or read, which has none.  *)

Lemma lookup_update_other : forall a b c m, a <> b -> lookup a (update b c m) = lookup a m.
Proof.
  intros a b c m N. induction m as [|[x e] m IH]; [reflexivity|]. cbn [update]. destruct (Nat.eqb b x) eqn:Bx; cbn [lookup].
  - apply Nat.eqb_eq in Bx. subst x. rewrite (proj2 (Nat.eqb_neq a b) N). reflexivity.
  - destruct (Nat.eqb a x); [reflexivity | exact IH].
Qed.
Lemma update_comm : forall a b c e m, a <> b -> update a c (update b e m) = update b e (update a c m).
Proof.
  intros a b c e m N. induction m as [|[x f] m IH]; [reflexivity|]. cbn [update].
  destruct (Nat.eqb b x) eqn:Bx; destruct (Nat.eqb a x) eqn:Ax; cbn [update]; rewrite ?Ax, ?Bx.
  - apply Nat.eqb_eq in Ax, Bx. congruence.
  - reflexivity.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

(* What moving from the object at p does to the store, as obtain does it; a
   store where that is undefined is left as it is. *)
Definition emptied (p : place) (N : heap) : heap :=
  match fetch N p with
  | Some v => if is_scalar v then N else match assign false N p (moved_from v) with Some N' => N' | None => N end
  | None => N
  end.
(* The same, as what it does to the cell of p. *)
Definition emptied_cell (p : place) (c : cell) : option cell :=
  if current p c then
    match path_get (path p) (contents c) with
    | Some v => if is_scalar v then None
                else match path_set (path p) (moved_from v) (contents c) with Some x => Some (Cell (generation c) x) | None => None end
    | None => None
    end
  else None.
Lemma emptied_local : forall p N, emptied p N =
  match lookup (root p) N with
  | Some c => match emptied_cell p c with Some c' => update (root p) c' N | None => N end
  | None => N
  end.
Proof.
  intros p N. unfold emptied, fetch, assign, emptied_cell. destruct (lookup (root p) N) as [c|]; [|reflexivity].
  destruct (current p c); [|reflexivity]. destruct (path_get (path p) (contents c)) as [v|]; [|reflexivity].
  destruct (is_scalar v); [reflexivity|]. destruct (path_set (path p) (moved_from v) (contents c)); reflexivity.
Qed.
(* A move changes no cell but that of its object. *)
Lemma lookup_emptied : forall a p N, a <> root p -> lookup a (emptied p N) = lookup a N.
Proof.
  intros a p N D. rewrite emptied_local. destruct (lookup (root p) N) as [c|]; [|reflexivity].
  destruct (emptied_cell p c); [exact (lookup_update_other _ _ _ _ D) | reflexivity].
Qed.
Lemma emptied_fetch : forall p q N, root q <> root p -> fetch (emptied p N) q = fetch N q.
Proof. intros p q N D. unfold fetch. rewrite (lookup_emptied _ _ _ D). reflexivity. Qed.
Lemma lookup_emptied_all : forall a ps M, Forall (fun p => a <> root p) ps ->
  lookup a (fold_left (fun N p => emptied p N) ps M) = lookup a M.
Proof.
  intros a ps. induction ps as [|p ps IH]; intros M F; [reflexivity|]. inversion F as [|p' ps' D Fs]; subst.
  cbn [fold_left]. rewrite (IH _ Fs). exact (lookup_emptied _ _ _ D).
Qed.
(* Moves from objects of different roots commute. *)
Theorem emptied_commute : forall p q N, root p <> root q -> emptied p (emptied q N) = emptied q (emptied p N).
Proof.
  intros p q N D. rewrite (emptied_local p (emptied q N)), (lookup_emptied (root p) q N D).
  rewrite (emptied_local q (emptied p N)), (lookup_emptied (root q) p N (not_eq_sym D)).
  rewrite (emptied_local p N), (emptied_local q N).
  destruct (lookup (root p) N) as [cp|]; [destruct (emptied_cell p cp) as [cp'|]|];
    destruct (lookup (root q) N) as [cq|]; try destruct (emptied_cell q cq) as [cq'|]; try reflexivity.
  apply update_comm. exact D.
Qed.
(* Pieces whose effects are moves from the same object or from objects of
   different roots commute. *)
Lemma commuting_moves : forall ws,
  (forall w f, In w ws -> effect w = Some f -> exists p, f = emptied p) ->
  (forall w w' p q, In w ws -> In w' ws -> effect w = Some (emptied p) -> effect w' = Some (emptied q) -> p = q \/ root p <> root q) ->
  commuting ws.
Proof.
  intros ws H1 H2 w w' f f' Hw Hw' Ef Ef' N.
  destruct (H1 w f Hw Ef) as (p & ->). destruct (H1 w' f' Hw' Ef') as (q & ->).
  destruct (H2 w w' p q Hw Hw' Ef Ef') as [<-|D]; [reflexivity | exact (emptied_commute p q N D)].
Qed.

Lemma fetch_alike : forall p N M, lookup (root p) N = lookup (root p) M -> fetch N p = fetch M p.
Proof. intros p N M H. unfold fetch. rewrite H. reflexivity. Qed.
Lemma assign_alike : forall b p w N M, lookup (root p) N = lookup (root p) M -> assign b M p w <> None -> assign b N p w <> None.
Proof.
  intros b p w N M H A. unfold assign in *. rewrite H.
  destruct (lookup (root p) M) as [c|]; [destruct (current p c); [destruct (path_set (path p) w (contents c))|]|]; congruence.
Qed.
Lemma load_proper : forall p v s d, fetch (memory s) p = Some v -> proper v = true -> load p d s = Some (Returned s v).
Proof. intros p v s d F P. unfold load. rewrite F. destruct v; try discriminate P; reflexivity. Qed.

(* A by-value parameter moved into from a whole object that is not a scalar:
   the parameter has its value, the object is emptied, and the counter stays. *)
Theorem settle_move : forall E layout t p v N d c,
  t <> RSpan -> fetch N p = Some v -> proper v = true -> is_scalar v = false ->
  assign false N p (moved_from v) <> None -> settled layout t v ->
  settle E layout (ByValue t) (RMove p) d (State N c) = Some (Returned (State (emptied p N) c) (RVal v)).
Proof.
  intros E layout t p v N d c Nt F P Sc A St. unfold settle. unfold chain at 1. rewrite (into_plain E layout t (RMove p) Nt).
  unfold chain at 1. cbn [obtain]. unfold chain at 1. rewrite (load_proper p v (State N c) d F P). cbv beta iota. rewrite Sc.
  destruct (assign false N p (moved_from v)) as [N'|] eqn:As; [|contradiction].
  unfold chain at 1, store. cbn [memory next]. rewrite As. unfold ret at 1. cbv beta iota.
  rewrite (settled_initialize E layout t v St d (State N' c)). cbv beta iota.
  unfold emptied. rewrite F, Sc, As. unfold ret. reflexivity.
Qed.

(* A unit that moves from a variable, from a store that agrees with M on the
   object: the proof done in M carries over to every store the other units
   leave, when they change other roots only (lookup_emptied). *)
Theorem wp_unit_move : forall E layout t p v M N k sp (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop) j,
  t <> RSpan -> lookup (root p) N = lookup (root p) M ->
  fetch M p = Some v -> proper v = true -> is_scalar v = false -> assign false M p (moved_from v) <> None -> settled layout t v ->
  Q (State (emptied p N) j) (RVal v) ->
  wp (act (unit_of E layout (Operand k (ret (RMove p)) sp) (ByValue t))) Q X (State N j).
Proof.
  intros E layout t p v M N k sp Q X j Nt Al F P Sc A St HQ. apply wp_unit. cbn [act]. apply wp_ret.
  apply (wp_now _ _ (State (emptied p N) j) (RVal v)); [|exact HQ]. intros d.
  apply settle_move; [exact Nt | rewrite (fetch_alike _ _ _ Al); exact F | exact P | exact Sc | exact (assign_alike _ _ _ _ _ Al A) | exact St].
Qed.

(* A unit that copies a variable or reads a scalar: the store is as it was, the
   counter moves on by one where the copy asks for storage, and the only
   exception is a refusal of storage. *)
Theorem wp_unit_read : forall E layout t q v M N k sp (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop) j,
  t <> RSpan -> lookup (root q) N = lookup (root q) M ->
  fetch M q = Some v -> proper v = true -> copying v = CopyOk -> settled layout t v ->
  Q (State N (if owns_storage v then S j else j)) (RVal v) ->
  (forall x, only_allocation x -> X (State N (S j)) x) ->
  wp (act (unit_of E layout (Operand k (ret (RLoc q)) sp) (ByValue t))) Q X (State N j).
Proof.
  intros E layout t q v M N k sp Q X j Nt Al F P C St HQ HX. apply wp_unit. cbn [act]. apply wp_ret.
  unfold settle. apply wp_chain.
  apply (wp_same _ (v <- obtain E (RLoc q) ; initialize E layout t v)); [intros d; symmetry; exact (into_plain E layout t (RLoc q) Nt d _)|].
  apply wp_chain. cbn [obtain]. apply wp_chain. eapply wp_load; [cbn [memory]; rewrite (fetch_alike _ _ _ Al); exact F | exact P |].
  unfold copy. rewrite C. destruct (owns_storage v).
  - apply wp_chain, wp_acquire; [|exact HX]. apply wp_ret.
    apply (wp_now _ _ (State N (S j)) v); [intros d; exact (settled_initialize _ _ _ _ St d _) | apply wp_ret; exact HQ].
  - apply wp_ret. apply (wp_now _ _ (State N j) v); [intros d; exact (settled_initialize _ _ _ _ St d _) | apply wp_ret; exact HQ].
Qed.

(* A unit whose operand is a constant, from any store. *)
Theorem wp_unit_constant : forall E layout t v w k sp (Q : state -> rv -> Prop) X s,
  (forall xs, v <> VInit xs) -> coerce layout conversion_depth t v = Some w -> Q s (RVal w) ->
  wp (act (unit_of E layout (Operand k (ret (RVal v)) sp) (ByValue t))) Q X s.
Proof.
  intros E layout t v w k sp Q X s Nv C HQ. apply wp_unit. cbn [act]. apply wp_ret.
  apply (wp_now _ _ s (RVal w)); [|exact HQ]. intros d. unfold settle, chain.
  rewrite into_value, (initialize_plain _ _ _ _ Nv), C. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* Fixed order: a braced list, each element initialized before the next one
   is evaluated ([dcl.init.list]/4).                                        *)

Fixpoint in_order {A} (X : state -> exception_kind -> Prop) (us : list operand) (K : list rv -> exec A)
    (Q : state -> A -> Prop) (s : state) : Prop :=
  match us with
  | [] => wp (K []) Q X s
  | u :: us => wp (act u) (fun t r => in_order X us (fun rs => K (r :: rs)) Q t) X s
  end.
Theorem wp_in_order : forall A X us (K : list rv -> exec A) Q s, in_order X us K Q s -> wp (in_turn false us K) Q X s.
Proof.
  intros A X us. induction us as [|u us IH]; intros K Q s H; cbn [in_turn in_order] in *; [exact H|].
  apply wp_chain. eapply wp_mono; [exact H | intros t r H'; exact (IH _ _ _ H') | intros t e H'; exact H'].
Qed.
