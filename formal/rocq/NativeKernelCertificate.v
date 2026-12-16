(* The functions of kernel/src/certificate.cpp, run from their source: an
   arithmetic certificate the kernel accepts is one Certificate.v accepts. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Sorted.
From CppL Require Import Certificate NativeArithmeticCertificate.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelInterface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/certificate.cpp" name nth) (only parsing).
Abbreviation linear name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).
Abbreviation box_function name nth := ltac:(function_number "kernel/include/cppl/kernel/box.hpp" name nth) (only parsing).
Abbreviation C_Checker := ltac:(kernel_symbol "Checker") (only parsing).
Abbreviation F_system_ := ltac:(kernel_symbol "system_") (only parsing).
Abbreviation F_limits_ := ltac:(kernel_symbol "limits_") (only parsing).
Abbreviation F_active_ := ltac:(kernel_symbol "active_") (only parsing).
Abbreviation F_nodes_ := ltac:(kernel_symbol "nodes_") (only parsing).

(* ------------------------------------------------------------------------ *)
(* The checker of the model, from what the kernel checks.                   *)

(* What the kernel checks at a node, with its 128-bit arithmetic. *)
Lemma refutes_split : forall s act ts c a b,
  increasing_vars ts (nvars s) = true ->
  Certificate.refutes s (act ++ [{| terms := ts; constant := c |}]) a = true ->
  Certificate.refutes s (act ++ [negate_plus_one {| terms := ts; constant := c |}]) b = true ->
  Certificate.refutes s act (IntegerSplit ts c a b) = true.
Proof. intros s act ts c a b I A B. cbn [Certificate.refutes]. rewrite I, A, B. reflexivity. Qed.
Lemma refutes_cases : forall s act i a b m0 m1,
  nth_error (disjunctions s) i = Some (m0, m1) ->
  Certificate.refutes s (act ++ [m0]) a = true -> Certificate.refutes s (act ++ [m1]) b = true ->
  Certificate.refutes s act (DisjunctionCases i a b) = true.
Proof. intros s act i a b m0 m1 N A B. cbn [Certificate.refutes]. rewrite N, A, B. reflexivity. Qed.

(* The terms of a split, checked one by one. *)
Fixpoint split_ok (n : nat) (prev : option nat) (ts : list (nat * Z)) : bool :=
  match ts with
  | [] => true
  | (v, c) :: ts => Nat.ltb v n && negb (Z.eqb c 0) &&
                    match prev with Some u => Nat.ltb u v | None => true end && split_ok n (Some v) ts
  end.
Lemma split_ok_increasing : forall n ts prev,
  split_ok n prev ts = true -> increasing_vars ts n = true.
Proof.
  intros n ts. unfold increasing_vars. induction ts as [|[v c] ts IH]; intros prev H; [reflexivity|].
  cbn [split_ok] in H. apply andb_prop in H as [H R]. apply andb_prop in H as [H P]. apply andb_prop in H as [V C].
  specialize (IH (Some v) R). apply andb_prop in IH as [I F].
  cbn [map fst snd forallb]. rewrite V, C, F. cbn [negb andb]. rewrite andb_true_r.
  destruct ts as [|[u d] ts]; [reflexivity|]. cbn [split_ok] in R.
  apply andb_prop in R as [R _]. apply andb_prop in R as [_ U]. cbn [map fst increasing] in I |- *. rewrite U, I. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The table of coefficients of a contradiction.                            *)

(* Rows of an ordered table from uint32 to Wide. *)
Definition coefficient_rows (rs : list (nat * Z)) : list (value * value) :=
  map (fun r => (V_index (fst r), V_wide (snd r))) rs.
Abbreviation coefficient_table rs := (VMap None (RInt (KU 32)) (RInt (KI 128)) (coefficient_rows rs)) (only parsing).

(* The rows of the table hold, in increasing order, the coefficients of the
   variables the model's sum has. *)
Definition tabulates (rs : list (nat * Z)) (acc : coeffs) : Prop :=
  StronglySorted (fun x y => fst x < fst y) rs /\ NoDup (map fst acc) /\
  forall v z, In (v, z) rs <-> In v (map fst acc) /\ coeff_at v acc = z.

Lemma tabulates_nil : tabulates [] [].
Proof. split; [constructor | split; [constructor | cbn; tauto]]. Qed.

(* The row a key goes to. *)
Definition rows_before (v : nat) (rs : list (nat * Z)) : nat := List.length (filter (fun r => Nat.ltb (fst r) v) rs).
Definition row_found (v : nat) (rs : list (nat * Z)) : bool := existsb (fun r => Nat.eqb (fst r) v) rs.
Fixpoint row_set (v : nat) (z : Z) (rs : list (nat * Z)) : list (nat * Z) :=
  match rs with
  | [] => [(v, z)]
  | (u, y) :: rs' => if Nat.ltb u v then (u, y) :: row_set v z rs' else if Nat.eqb u v then (v, z) :: rs' else (v, z) :: rs
  end.

Lemma coeff_at_absent : forall v acc, ~ In v (map fst acc) -> coeff_at v acc = 0%Z.
Proof.
  intros v acc. induction acc as [|[u b] acc IH]; intros H; [reflexivity|]. cbn [map fst In] in H. cbn [coeff_at].
  destruct (Nat.eqb_spec u v); [tauto|]. apply IH. tauto.
Qed.
Lemma coeff_at_add : forall v u x acc, NoDup (map fst acc) ->
  coeff_at u (add_coeff v x acc) = if Nat.eqb u v then (coeff_at u acc + x)%Z else coeff_at u acc.
Proof.
  intros v u x acc. induction acc as [|[w b] acc IH]; intros U; cbn [add_coeff coeff_at].
  - destruct (Nat.eqb_spec v u), (Nat.eqb_spec u v); subst; try congruence; reflexivity.
  - inversion U as [|? ? Fresh Rest]; subst. destruct (Nat.eqb_spec w v) as [->|N].
    + cbn [coeff_at]. destruct (Nat.eqb_spec v u) as [->|]; [rewrite Nat.eqb_refl; reflexivity|].
      destruct (Nat.eqb_spec u v); [congruence | reflexivity].
    + cbn [coeff_at]. rewrite (IH Rest). destruct (Nat.eqb_spec w u) as [->|]; [|reflexivity].
      destruct (Nat.eqb_spec u v); [congruence | reflexivity].
Qed.
Lemma add_coeff_keys : forall v x acc u, In u (map fst (add_coeff v x acc)) <-> u = v \/ In u (map fst acc).
Proof.
  intros v x acc u. induction acc as [|[w b] acc IH]; cbn [add_coeff map fst In].
  - split; intros [H|H]; [left; congruence | destruct H | left; congruence | destruct H].
  - destruct (Nat.eqb_spec w v) as [->|N]; cbn [map fst In].
    + split; intros [H|H]; [right; left; exact H | right; right; exact H | left; congruence | exact H].
    + rewrite IH. tauto.
Qed.

Lemma sorted_after : forall v (z : Z) (rs : list (nat * Z)), StronglySorted (fun x y => fst x < fst y) ((v, z) :: rs) ->
  forall u y, In (u, y) rs -> v < u.
Proof.
  intros v z rs H u y I. apply StronglySorted_inv in H as [_ H]. rewrite Forall_forall in H. exact (H _ I).
Qed.
Lemma row_set_in : forall v z rs, StronglySorted (fun x y => fst x < fst y) rs ->
  forall u y, In (u, y) (row_set v z rs) <-> (u = v /\ y = z) \/ (u <> v /\ In (u, y) rs).
Proof.
  intros v z rs. induction rs as [|[w b] rs IH]; intros S u y; cbn [row_set In].
  - split; [intros [[= -> ->]|[]]; tauto | intros [[-> ->]|[_ []]]; tauto].
  - pose proof (sorted_after _ _ _ S) as A. apply StronglySorted_inv in S as [S _].
    destruct (Nat.ltb_spec w v) as [Lt|Ge].
    + cbn [In]. rewrite IH by exact S. split.
      * intros [[= -> ->]|H]; [right; split; [lia | left; reflexivity] | destruct H as [H|H]; [left; exact H | right; tauto]].
      * intros [H|[N [H|H]]]; [right; left; exact H | left; exact H | right; right; tauto].
    + destruct (Nat.eqb_spec w v) as [->|Ne]; cbn [In].
      * split; [intros [[= -> ->]|H]; [left; tauto | right; split; [intros ->; specialize (A _ _ H); lia | right; exact H]]|].
        intros [[-> ->]|[N [H|H]]]; [left; reflexivity | congruence | right; exact H].
      * split.
        -- intros [[= -> ->]|[[= -> ->]|H]]; [left; tauto | right; split; [lia | left; reflexivity] |].
           right. split; [intros ->; specialize (A _ _ H); lia | right; exact H].
        -- intros [[-> ->]|[N [H|H]]]; [left; reflexivity | right; left; exact H | right; right; exact H].
Qed.
Lemma row_set_sorted : forall v z rs, StronglySorted (fun x y => fst x < fst y) rs ->
  StronglySorted (fun x y => fst x < fst y) (row_set v z rs).
Proof.
  intros v z rs. induction rs as [|[w b] rs IH]; intros S; cbn [row_set].
  - repeat constructor.
  - pose proof (sorted_after _ _ _ S) as A. pose proof S as S0. apply StronglySorted_inv in S as [S _].
    destruct (Nat.ltb_spec w v) as [Lt|Ge].
    + constructor; [exact (IH S)|]. rewrite Forall_forall. intros [u y] I. apply (row_set_in v z rs S) in I.
      cbn [fst]. destruct I as [[-> _]|[_ I]]; [lia | exact (A _ _ I)].
    + destruct (Nat.eqb_spec w v) as [->|Ne].
      * constructor; [exact S|]. rewrite Forall_forall. intros [u y] I. exact (A _ _ I).
      * constructor; [exact S0|]. constructor; [cbn; lia|]. rewrite Forall_forall. intros [u y] I. cbn [fst].
        specialize (A _ _ I). lia.
Qed.

(* Adding to a coefficient. *)
Lemma tabulates_add : forall rs acc v x,
  tabulates rs acc -> tabulates (row_set v (coeff_at v acc + x) rs) (add_coeff v x acc).
Proof.
  intros rs acc v x (S & U & R). split; [apply row_set_sorted, S|]. split; [apply add_coeff_unique, U|].
  intros u y. rewrite (row_set_in _ _ _ S), add_coeff_keys, (coeff_at_add _ _ _ _ U), R.
  destruct (Nat.eqb_spec u v) as [->|N]; split; intros H; intuition congruence.
Qed.

(* The coefficient of a variable. *)
Lemma tabulates_found : forall rs acc v,
  tabulates rs acc -> exists z, (row_found v rs = true /\ In (v, z) rs \/ row_found v rs = false /\ z = 0%Z) /\
    coeff_at v acc = z.
Proof.
  intros rs acc v (S & U & R). destruct (row_found v rs) eqn:F.
  - unfold row_found in F. apply existsb_exists in F as [[u z] [I E]]. apply Nat.eqb_eq in E. cbn [fst] in E. subst u.
    exists z. split; [left; split; [reflexivity | exact I] | apply (R v z), I].
  - exists 0%Z. split; [right; split; reflexivity|]. apply coeff_at_absent. intros I.
    assert (In (v, coeff_at v acc) rs) as J by (apply R; split; [exact I | reflexivity]).
    assert (existsb (fun r => Nat.eqb (fst r) v) rs = true) by (apply existsb_exists; exists (v, coeff_at v acc); split; [exact J | apply Nat.eqb_refl]).
    unfold row_found in F. congruence.
Qed.

(* No variable is left exactly when every row is zero. *)
Lemma tabulates_zero : forall rs acc, tabulates rs acc ->
  (forall r, In r rs -> snd r = 0%Z) -> all_zero acc = true.
Proof.
  intros rs acc (S & U & R) Z. unfold all_zero. apply forallb_forall. intros [v z] I. apply Z.eqb_eq. cbn [snd].
  assert (In v (map fst acc)) as K by (apply (in_map fst) in I; exact I).
  assert (C : coeff_at v acc = z).
  { clear R S Z. induction acc as [|[u b] acc IH]; [destruct I|]. inversion U as [|? ? Fresh Rest]; subst.
    cbn [coeff_at]. destruct I as [[= -> ->]|I]; [rewrite Nat.eqb_refl; reflexivity|].
    destruct (Nat.eqb_spec u v) as [->|]; [|apply IH; auto; apply (in_map fst) in I; exact I].
    exfalso. apply Fresh. apply (in_map fst) in I. exact I. }
  rewrite <- C. apply (Z (v, coeff_at v acc)). apply R. split; [exact K | reflexivity].
Qed.

(* What the sum of the model computes over the first multipliers. *)
Lemma combination_step : forall act ms i p m row acc c acc' c',
  nth_error ms i = Some (p, m) -> checked_combination act (firstn i ms) [] 0 = Some (acc, c) ->
  (0 < m)%Z -> nth_error act p = Some row ->
  checked_terms m (terms row) acc = Some acc' -> checked_madd c (constant row) m = Some c' ->
  checked_combination act (firstn (S i) ms) [] 0 = Some (acc', c').
Proof.
  intros act ms i p m row acc c acc' c' N C P R T K.
  assert (Gen : forall l acc0 c0, checked_combination act (l ++ [(p, m)])%list acc0 c0 =
    match checked_combination act l acc0 c0 with
    | Some (a, k) => checked_combination act [(p, m)] a k | None => None end).
  { induction l as [|[q x] l IH]; intros acc0 c0; [reflexivity|]. cbn [app checked_combination].
    destruct (0 <? x)%Z; [|reflexivity]. destruct (nth_error act q); [|reflexivity].
    destruct (checked_terms x _ acc0); [|reflexivity]. destruct (checked_madd c0 _ x); [|reflexivity]. apply IH. }
  assert (E : firstn (S i) ms = (firstn i ms ++ [(p, m)])%list).
  { clear - N. revert ms N. induction i as [|i IH]; intros [|x ms] N; try discriminate; cbn [nth_error] in N.
    - injection N as ->. reflexivity.
    - rewrite !firstn_cons, (IH ms N). reflexivity. }
  rewrite E, Gen, C. cbn [checked_combination]. replace (0 <? m)%Z with true by (symmetry; apply Z.ltb_lt; exact P).
  rewrite R, T, K. reflexivity.
Qed.

Lemma firstn_snoc : forall A (l : list A) i x, nth_error l i = Some x -> firstn (S i) l = (firstn i l ++ [x])%list.
Proof.
  intros A l i x. revert l. induction i as [|i IH]; intros [|y l] N; try discriminate; cbn [nth_error] in N.
  - injection N as ->. reflexivity.
  - rewrite !firstn_cons, (IH l N). reflexivity.
Qed.

(* One more term of a constraint. *)
Lemma checked_terms_snoc : forall k l v a acc acc' z,
  checked_terms k l acc = Some acc' -> checked_madd (coeff_at v acc') a k = Some z ->
  checked_terms k (l ++ [(v, a)])%list acc = Some (add_coeff v (k * a) acc').
Proof.
  intros k l. induction l as [|[u b] l IH]; intros v a acc acc' z T M; cbn [app checked_terms] in *.
  - injection T as <-. rewrite M. reflexivity.
  - destruct (checked_madd (coeff_at u acc) b k); [|discriminate]. exact (IH _ _ _ _ _ T M).
Qed.

(* The 128-bit integers of the C++ are those of the model. *)
Lemma in_kind_wide : forall z, in_kind (KI 128) z = ReplayLimits.wide z.
Proof.
  intros z. apply Bool.eq_iff_eq_true. unfold ReplayLimits.wide. rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. split.
  - intros H. apply in_kind_range in H. cbn [lowest highest] in H. numerals. lia.
  - intros H. apply in_range. cbn [lowest highest]. numerals. lia.
Qed.
Lemma checked_madd_kinds : forall acc a k,
  in_kind (KI 128) (a * k) = true -> in_kind (KI 128) (acc + a * k) = true -> checked_madd acc a k = Some (acc + a * k)%Z.
Proof.
  intros acc a k A B. unfold checked_madd, checked_wide, NativeArithmeticCertificate.fits_wide. rewrite <- in_kind_wide, A.
  cbv beta iota. rewrite <- in_kind_wide, B. reflexivity.
Qed.

(* Rows of a sorted table. *)
Lemma rows_before_cons : forall v u y rs,
  rows_before v ((u, y) :: rs) = if Nat.ltb u v then S (rows_before v rs) else rows_before v rs.
Proof. intros. unfold rows_before. cbn [filter fst]. destruct (Nat.ltb u v); reflexivity. Qed.
Lemma row_found_cons : forall v u y rs, row_found v ((u, y) :: rs) = Nat.eqb u v || row_found v rs.
Proof. reflexivity. Qed.
Lemma rows_before_after : forall v rs, (forall u z, In (u, z) rs -> v <= u) -> rows_before v rs = 0.
Proof.
  intros v rs H. induction rs as [|[u z] rs IH]; [reflexivity|]. rewrite rows_before_cons.
  assert (v <= u) by (apply (H u z); left; reflexivity).
  replace (Nat.ltb u v) with false by (symmetry; apply Nat.ltb_ge; lia). apply IH. intros w y I. apply (H w y). right. exact I.
Qed.
Lemma row_found_after : forall v rs, (forall u z, In (u, z) rs -> v < u) -> row_found v rs = false.
Proof.
  intros v rs H. unfold row_found. apply not_true_iff_false. intros E. apply existsb_exists in E as [[u z] [I E]].
  apply Nat.eqb_eq in E. cbn [fst] in E. subst u. specialize (H v z I). lia.
Qed.
Lemma row_set_at : forall v w rs, StronglySorted (fun x y => fst x < fst y) rs ->
  nth_error (row_set v w rs) (rows_before v rs) = Some (v, w).
Proof.
  intros v w rs. induction rs as [|[u y] rs IH]; intros S; [reflexivity|].
  pose proof (sorted_after _ _ _ S) as A. apply StronglySorted_inv in S as [S _]. rewrite rows_before_cons. cbn [row_set].
  destruct (Nat.ltb_spec u v); [apply IH, S|].
  rewrite (rows_before_after v rs) by (intros x z I; specialize (A _ _ I); lia).
  destruct (Nat.eqb u v); reflexivity.
Qed.
Lemma row_set_same : forall v z rs, StronglySorted (fun x y => fst x < fst y) rs -> In (v, z) rs -> row_set v z rs = rs.
Proof.
  intros v z rs. induction rs as [|[u y] rs IH]; intros S I; [destruct I|].
  pose proof (sorted_after _ _ _ S) as A. apply StronglySorted_inv in S as [S _]. cbn [row_set].
  destruct I as [[= -> ->]|I].
  - rewrite Nat.ltb_irrefl, Nat.eqb_refl. reflexivity.
  - specialize (A _ _ I). replace (Nat.ltb u v) with true by (symmetry; apply Nat.ltb_lt; lia). rewrite (IH S I). reflexivity.
Qed.

(* Setting the coefficient of a row. *)
Fixpoint set_coefficient (k : nat) (w : Z) (rs : list (nat * Z)) : list (nat * Z) :=
  match rs, k with
  | [], _ => []
  | (u, _) :: rs, O => (u, w) :: rs
  | r :: rs, S k => r :: set_coefficient k w rs
  end.
Lemma set_row_set : forall v z w rs, StronglySorted (fun x y => fst x < fst y) rs ->
  set_coefficient (rows_before v rs) w (row_set v z rs) = row_set v w rs.
Proof.
  intros v z w rs. induction rs as [|[u y] rs IH]; intros S; [reflexivity|].
  pose proof (sorted_after _ _ _ S) as A. apply StronglySorted_inv in S as [S _]. rewrite rows_before_cons. cbn [row_set].
  destruct (Nat.ltb_spec u v); [cbn [set_coefficient]; rewrite (IH S); reflexivity|].
  rewrite (rows_before_after v rs) by (intros x t I; specialize (A _ _ I); lia).
  destruct (Nat.eqb u v); reflexivity.
Qed.
Lemma list_set_rows : forall rs k v z w, nth_error rs k = Some (v, z) ->
  list_set k (V_index v, V_wide w) (coefficient_rows rs) = Some (coefficient_rows (set_coefficient k w rs)).
Proof.
  intros rs. unfold coefficient_rows. induction rs as [|[u y] rs IH]; intros [|k] v z w N; cbn [nth_error] in N; try discriminate.
  - injection N as -> ->. reflexivity.
  - cbn [map list_set set_coefficient]. rewrite (IH k v z w N). reflexivity.
Qed.
Lemma insert_rows : forall v rs, row_found v rs = false -> StronglySorted (fun x y => fst x < fst y) rs ->
  insert_at (rows_before v rs) (V_index v, V_wide 0) (coefficient_rows rs) = coefficient_rows (row_set v 0 rs).
Proof.
  intros v rs. unfold insert_at. induction rs as [|[u z] rs IH]; intros F S; [reflexivity|].
  pose proof (sorted_after _ _ _ S) as A. apply StronglySorted_inv in S as [S _].
  rewrite row_found_cons in F. apply orb_false_iff in F as [F1 F2]. apply Nat.eqb_neq in F1.
  rewrite rows_before_cons. cbn [row_set]. unfold coefficient_rows in *. destruct (Nat.ltb_spec u v).
  - cbn [map firstn skipn app]. rewrite (IH F2 S). reflexivity.
  - rewrite (rows_before_after v rs) by (intros x t I; specialize (A _ _ I); lia).
    replace (Nat.eqb u v) with false by (symmetry; apply Nat.eqb_neq; exact F1). reflexivity.
Qed.

(* Reading and writing a coefficient in place. *)
Lemma path_set_row : forall rs k v z w, nth_error rs k = Some (v, z) ->
  path_set [PRow k; PField s_second] (V_wide w) (coefficient_table rs) = Some (coefficient_table (set_coefficient k w rs)).
Proof.
  intros rs k v z w N. cbn [path_set].
  assert (G : step_get (PRow k) (coefficient_table rs) = Some (VPair (V_index v) (V_wide z))).
  { cbn [step_get]. unfold coefficient_rows. rewrite nth_error_map, N. reflexivity. }
  rewrite G. unfold VPair. cbn [step_get step_set field_get field_set Pos.eqb s_first s_second option_map].
  rewrite (list_set_rows rs k v z w N). reflexivity.
Qed.
Lemma table_fetch : forall M a g rs k v z, lookup a M = Some (Cell g (coefficient_table rs)) -> nth_error rs k = Some (v, z) ->
  fetch M (member (Place a (Some g) [PRow k]) s_second) = Some (V_wide z).
Proof.
  intros M a g rs k v z L N. unfold fetch, member, current. cbn [root version path List.app]. rewrite L.
  cbn [generation contents]. rewrite Nat.eqb_refl. cbn [path_get step_get]. unfold coefficient_rows.
  rewrite nth_error_map, N. reflexivity.
Qed.
Lemma table_assign : forall M a g rs k v z w, lookup a M = Some (Cell g (coefficient_table rs)) -> nth_error rs k = Some (v, z) ->
  assign false M (member (Place a (Some g) [PRow k]) s_second) (V_wide w) =
    Some (update a (Cell g (coefficient_table (set_coefficient k w rs))) M).
Proof.
  intros M a g rs k v z w L N. unfold assign, member, current. cbn [root version path List.app]. rewrite L.
  cbn [generation contents]. rewrite Nat.eqb_refl. rewrite (path_set_row rs k v z w N). reflexivity.
Qed.

(* The position of a key among the rows. *)
Lemma natural_index : forall u v, natural_order (V_index u) (V_index v) = ret (Z.of_nat u <? Z.of_nat v)%Z.
Proof. reflexivity. Qed.
Lemma wp_position_rows : forall v rs i (Q : state -> nat * bool -> Prop) E s,
  StronglySorted (fun x y => fst x < fst y) rs -> Q s (i + rows_before v rs, row_found v rs) ->
  wp (position natural_order (V_index v) (coefficient_rows rs) i) Q E s.
Proof.
  intros v rs. induction rs as [|[u z] rs IH]; intros i Q E s So H.
  - apply wp_ret. rewrite Nat.add_0_r in H. exact H.
  - pose proof (sorted_after _ _ _ So) as A. apply StronglySorted_inv in So as [So _].
    rewrite rows_before_cons, row_found_cons in H. unfold coefficient_rows. cbn [map position fst snd]. fold (coefficient_rows rs).
    rewrite !natural_index. apply wp_chain_ret. destruct (Z.ltb_spec (Z.of_nat u) (Z.of_nat v)); cbv iota.
    + replace (Nat.ltb u v) with true in H by (symmetry; apply Nat.ltb_lt; lia).
      replace (Nat.eqb u v) with false in H by (symmetry; apply Nat.eqb_neq; lia). cbn [orb] in H.
      apply IH; [exact So|]. replace (S i + rows_before v rs) with (i + S (rows_before v rs)) by lia. exact H.
    + apply wp_chain_ret, wp_ret.
      replace (Nat.ltb u v) with false in H by (symmetry; apply Nat.ltb_ge; lia).
      rewrite (rows_before_after v rs), (row_found_after v rs), Nat.add_0_r, orb_false_r in H
        by (intros w y I; specialize (A _ _ I); cbn [fst] in A; lia).
      replace (negb (Z.of_nat v <? Z.of_nat u)%Z) with (Nat.eqb u v); [exact H|].
      destruct (Nat.eqb_spec u v), (Z.ltb_spec (Z.of_nat v) (Z.of_nat u)); cbn [negb]; first [reflexivity | lia].
Qed.

(* __builtin_*_overflow on a known object. *)
Lemma wp_overflowing : forall op k x y l l' p z0 (Q : state -> value -> Prop) E M n M',
  fetch M p = Some (VInt k z0) ->
  assign false M p (VInt k (convert k match op with BAdd => x + y | BSub => x - y | _ => x * y end)%Z) = Some M' ->
  Q (State M' n) (VBool (negb (in_kind k match op with BAdd => x + y | BSub => x - y | _ => x * y end)%Z)) ->
  wp (overflowing op (VInt l x) (VInt l' y) (VPtr (Some p))) Q E (State M n).
Proof.
  intros op k x y l l' p z0 Q E M n M' F A H. unfold overflowing. apply wp_chain. eapply wp_peek; [exact F|].
  apply wp_chain. eapply wp_store; [exact A|]. apply wp_ret. exact H.
Qed.
Lemma wp_position_first : forall v rs (Q : state -> nat * bool -> Prop) E s,
  StronglySorted (fun x y => fst x < fst y) rs -> Q s (rows_before v rs, row_found v rs) ->
  wp (position natural_order (V_index v) (coefficient_rows rs) 0) Q E s.
Proof. intros v rs Q E s So H. apply wp_position_rows; [exact So | exact H]. Qed.
Lemma row_at_before : forall v z rs, StronglySorted (fun x y => fst x < fst y) rs -> In (v, z) rs ->
  nth_error rs (rows_before v rs) = Some (v, z).
Proof. intros v z rs So I. rewrite <- (row_set_same v z rs So I) at 1. apply row_set_at, So. Qed.
Lemma update_head : forall a c e M, update a c ((a, e) :: M) = (a, c) :: M.
Proof. intros a c e M. cbn [update]. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma set_found : forall v z w rs, StronglySorted (fun x y => fst x < fst y) rs -> In (v, z) rs ->
  set_coefficient (rows_before v rs) w rs = row_set v w rs.
Proof. intros v z w rs So I. rewrite <- (row_set_same v z rs So I) at 2. apply set_row_set, So. Qed.
Lemma centered_wide : forall x, in_kind (KI 128) x = true ->
  ((x + 170141183460469231731687303715884105728) mod 340282366920938463463374607431768211456 -
   170141183460469231731687303715884105728 = x)%Z.
Proof. intros x H. apply in_kind_range in H. cbn [lowest highest] in H. numerals. rewrite Z.mod_small by lia. lia. Qed.

(* The positions named so far increase. *)
Lemma increasing_cons : forall x l, increasing (x :: l) = true -> increasing l = true.
Proof. intros x [|y l] H; [reflexivity|]. cbn [increasing] in H. apply andb_prop in H as [_ H]. exact H. Qed.
Lemma increasing_firstn : forall (ms : list (nat * Z)) i p mu,
  nth_error ms i = Some (p, mu) -> increasing (map fst (firstn i ms)) = true ->
  (i = 0 \/ exists p' mu', nth_error ms (i - 1) = Some (p', mu') /\ p' < p) ->
  increasing (map fst (firstn (S i) ms)) = true.
Proof.
  intros ms. induction ms as [|[q y] ms IH]; intros i p mu N I P; [destruct i; discriminate|].
  destruct i as [|i]; [reflexivity|]. cbn [nth_error] in N.
  rewrite firstn_cons in I. rewrite firstn_cons. cbn [map fst] in I |- *.
  assert (IH' : increasing (map fst (firstn (S i) ms)) = true).
  { apply (IH i p mu N (increasing_cons _ _ I)). destruct P as [P|(p' & mu' & P1 & P2)]; [discriminate|].
    destruct i as [|i]; [left; reflexivity|]. right. exists p', mu'. split; [|exact P2].
    cbn [Nat.sub nth_error] in P1. replace (S i - 1) with i by lia. exact P1. }
  destruct ms as [|[r t] ms]; [destruct i; discriminate|].
  rewrite firstn_cons in IH' |- *. cbn [map fst] in IH' |- *.
  change (Nat.ltb q r && increasing (r :: map fst (firstn i ms)) = true). rewrite IH', andb_true_r.
  destruct i as [|i].
  - cbn [nth_error] in N. injection N as -> ->. destruct P as [P|(p' & mu' & P1 & P2)]; [discriminate|].
    cbn [Nat.sub nth_error] in P1. injection P1 as -> ->. apply Nat.ltb_lt. exact P2.
  - rewrite firstn_cons in I. cbn [map fst] in I.
    change (Nat.ltb q r && increasing (r :: map fst (firstn i ms)) = true) in I. apply andb_prop in I as [I _]. exact I.
Qed.

(* Integers of 128 bits whose range is known. *)
Ltac wide_known x := first [assumption | apply in_range; cbn [lowest highest]; numerals; lia].
Ltac wides :=
  repeat match goal with
  | |- context [((?x + 170141183460469231731687303715884105728) mod 340282366920938463463374607431768211456 -
                 170141183460469231731687303715884105728)%Z] =>
      let K := fresh "K" in assert (K : in_kind (KI 128) x = true) by wide_known x; rewrite (centered_wide x K) in *; clear K
  | |- context [convert (KI 128) ?x] =>
      let K := fresh "K" in assert (K : in_kind (KI 128) x = true) by wide_known x; rewrite (convert_in_kind (KI 128) x K) in *; clear K
  end.

(* Every coefficient of the sum fits in 128 bits. *)
Definition wide_coeffs (acc : coeffs) : Prop := forall r, In r acc -> ReplayLimits.wide (snd r) = true.
Lemma add_coeff_wide : forall v x acc, wide_coeffs acc -> ReplayLimits.wide (coeff_at v acc + x) = true ->
  wide_coeffs (add_coeff v x acc).
Proof.
  intros v x acc. induction acc as [|[u b] acc IH]; intros W H; cbn [add_coeff coeff_at] in *.
  - intros r [<-|[]]. cbn [snd]. rewrite Z.add_0_l in H. exact H.
  - revert H. destruct (Nat.eqb_spec u v); intros H.
    + intros r [<-|I]; [exact H | apply W; right; exact I].
    + intros r [<-|I]; [apply W; left; reflexivity|].
      apply IH; [intros r' I'; apply W; right; exact I' | exact H | exact I].
Qed.
Lemma checked_terms_wide : forall k ts acc out, checked_terms k ts acc = Some out -> wide_coeffs acc -> wide_coeffs out.
Proof.
  intros k ts. induction ts as [|[v a] ts IH]; intros acc out T W; cbn [checked_terms] in T.
  - injection T as <-. exact W.
  - destruct (checked_madd (coeff_at v acc) a k) as [z|] eqn:M; [|discriminate].
    apply (IH _ _ T). apply add_coeff_wide; [exact W|].
    unfold checked_madd in M. destruct (checked_wide (a * k)) as [s|] eqn:C1; [|discriminate].
    apply checked_wide_exact in C1 as [-> _]. unfold checked_wide in M.
    destruct (NativeArithmeticCertificate.fits_wide (coeff_at v acc + a * k)) eqn:F; [|discriminate].
    rewrite (Z.mul_comm k a). exact F.
Qed.
Lemma checked_combination_wide : forall act ms acc c out k,
  checked_combination act ms acc c = Some (out, k) -> wide_coeffs acc -> wide_coeffs out.
Proof.
  intros act ms. induction ms as [|[p m] ms IH]; intros acc c out k E W; cbn [checked_combination] in E.
  - injection E as <- <-. exact W.
  - destruct (0 <? m)%Z; [|discriminate]. destruct (nth_error act p) as [row|]; [|discriminate].
    destruct (checked_terms m (terms row) acc) as [acc'|] eqn:T; [|discriminate].
    destruct (checked_madd c (constant row) m); [|discriminate]. exact (IH _ _ _ _ E (checked_terms_wide _ _ _ _ T W)).
Qed.
Lemma coeff_at_in : forall v acc, In v (map fst acc) -> In (v, coeff_at v acc) acc.
Proof.
  intros v acc. induction acc as [|[u b] acc IH]; intros I; [destruct I|]. cbn [map fst In coeff_at] in *.
  destruct (Nat.eqb_spec u v) as [->|N]; [left; reflexivity|]. right. apply IH. destruct I as [E|I]; [congruence | exact I].
Qed.
Lemma tabulated_wide : forall rs acc u z, tabulates rs acc -> wide_coeffs acc -> In (u, z) rs ->
  (- 170141183460469231731687303715884105728 <= z <= 170141183460469231731687303715884105727)%Z.
Proof.
  intros rs acc u z (So & U & R) W I. apply R in I as [K C]. subst z. apply coeff_at_in in K. apply W in K. cbn [snd] in K.
  unfold ReplayLimits.wide in K. apply andb_prop in K as [K1 K2]. apply Z.leb_le in K1. apply Z.ltb_lt in K2. numerals. lia.
Qed.
