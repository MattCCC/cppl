(* The search of a map that a function of the program orders.

   NativeCxxMachine finds the row of a key in a map under < by comparing it
   with the rows in their order (`position`). No map of the kernel that a
   function of the program orders does that. ordered_table.hpp walks a tree
   whose shape its history gave it. The standard leaves the comparisons of
   std::map open: libstdc++ asks comp(row, key) down its tree, comp(key, row)
   once, and some of them again after it has taken storage for a new row.
   TypedTermOrder and FactorOrder ask for storage through describe, so the
   rows a search compares with decide where it can fail, and a run of
   `position` is not the run of the map (NativeCxxSearch proves only that the
   two end at one row when both return).

   For such a map the machine runs `directed` (NativeCxxMachine). It asks the
   platform which row to compare with the key and which way round, and when
   to stop. The platform names a comparison by its number, which the search
   reads in binary, one digit at a counter, the digit being whether the
   number of the platform there is odd (`consult`): two platforms whose
   numbers differ by an even number at every counter name the same
   comparisons (`same_digits`), as they name the same order of two operands.
   It keeps what the answers say of sorted rows as two intervals
   (`bounds`), returns only when they have decided the row, asks a question of
   its own when the platform names none that is unanswered, and hears a
   bounded number of questions whose answer the earlier ones determine. The
   comparison gets the two keys where they are (`ask_row`).

   wp_find_row: on rows sorted by a strict weak order that the comparison
   computes, every such search ends at the row `position` ends at (`seat`),
   with the store as it was and no exception but a failed allocation,
   whatever the platform names. wp_again_row is the same for the comparisons
   after the storage of a new row is taken. Sorted rows are needed
   (`unsorted_rows_part`). Answers that no sorted rows give make the search
   undefined (`inconsistent_undefined`), as a comparison that is no strict
   weak order makes the map.

   consult_names, consult_names_none: whatever a search has asked, the
   platforms that give the digits of a comparison at the counters it reads
   next name that comparison to it, for every comparison with a row of the
   map, and those that give even numbers there name none. A search reads no
   counter twice, so a platform can spell one comparison after another. That
   some platform names every comparison of a whole search is an argument from
   these two and, on the host, from NativeUnrChoices.free_covered and
   NativeUnrAdequacy.chosen_on_the_way, where each digit is a choice made on
   the way; no theorem states it. The examples build such platforms for whole
   searches.

   The examples follow, on three rows, the walk of ordered_table.hpp, the
   search of libstdc++ with its repeated comparisons, and the scan, which is
   the search of a platform that names no question. walk_left, walk_right and
   walk_here are the steps of the walk on any rows; that every walk of the
   table's text is such a search is not proved here. `refused_at_the_root` is
   a run the scan does not have: a member of the map fails for storage at a
   comparison with a row the scan never reads, and the map is as it was.

   Relation to M7: the host that runs the kernel text keeps a map as rows and
   searches it this way (NativeUnrLibrary; NativeUnrClosed.kernel_refined is
   proved for it). That the walk of the table's text and every search of a
   conforming std::map are runs of that host under some platform is what the
   hosts of those texts have to show; it is not proved (tools/formal/UNR.md,
   "Why the table needs another library map"). *)
From Stdlib Require Import List ZArith Bool Arith Factorial Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeCxxSearch
  NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope exec_scope.

Lemma code_names : forall n q, row_of q < n -> question_of n (code_of q) = Some q.
Proof.
  intros n [j|j] L; cbn [row_of code_of question_of] in *.
  - assert (E : Nat.even (2 * j) = true) by (apply Nat.even_spec; exists j; lia).
    rewrite E, Nat.div2_double, Nat.mod_small by exact L. reflexivity.
  - assert (E : Nat.even (S (2 * j)) = false).
    { destruct (Nat.even (S (2 * j))) eqn:E; [|reflexivity]. apply Nat.even_spec in E. destruct E as [m E]. lia. }
    rewrite E, Nat.div2_succ_double, Nat.mod_small by exact L. reflexivity.
Qed.

(* The intervals narrow, and an unanswered question narrows them strictly. *)
Lemma learn_no_wider : forall q a b, bounds_gap (learn q a b) <= bounds_gap b.
Proof.
  intros [j|j] [|] [pl ph ql qh]; unfold bounds_gap, learn, tighten;
    cbn [before_min before_max upto_min upto_max]; lia.
Qed.
Lemma unanswered_narrows : forall q a b, unanswered q b = true -> bounds_gap (learn q a b) < bounds_gap b.
Proof.
  intros [j|j] a [pl ph ql qh] O; cbn [unanswered before_min before_max upto_min upto_max] in O;
    apply andb_true_iff in O as [Lo Hi]; apply Nat.leb_le in Lo; apply Nat.ltb_lt in Hi;
    destruct a; unfold bounds_gap, learn, tighten; cbn [before_min before_max upto_min upto_max]; lia.
Qed.
Lemma fallback_unanswered : forall b, inconsistent b = false -> pinned b = false -> unanswered (fallback b) b = true.
Proof.
  intros [pl ph ql qh] C D. unfold inconsistent, pinned, fallback in *. cbn [before_min before_max upto_min upto_max] in *.
  apply orb_false_iff in C as [C1 C2]. apply Nat.ltb_ge in C1, C2.
  destruct (Nat.ltb pl ph) eqn:L; cbn [unanswered before_min before_max upto_min upto_max].
  - apply andb_true_iff. split; [apply Nat.leb_le; lia | exact L].
  - apply Nat.ltb_ge in L. apply andb_false_iff in D as [D|D]; apply Nat.eqb_neq in D; [lia|].
    apply andb_true_iff. split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia.
Qed.

(* The walk of a search tree. A subtree holds the rows from lo up to hi, and
   the answers so far say that the key belongs among them. *)
Definition span (lo hi : nat) : bounds := Bounds lo hi lo hi.
Lemma walk_asks : forall lo hi j, lo <= j < hi ->
  unanswered (KeyFirst j) (span lo hi) = true /\ unanswered (RowFirst j) (learn (KeyFirst j) false (span lo hi)) = true.
Proof.
  intros lo hi j [L H]. unfold span, learn, tighten. cbn [unanswered before_min before_max upto_min upto_max]. split.
  - apply andb_true_iff. split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia.
  - apply andb_true_iff. split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia.
Qed.
Lemma walk_left : forall lo hi j, lo <= j < hi -> learn (KeyFirst j) true (span lo hi) = span lo j.
Proof. intros lo hi j [L H]. unfold span, learn, tighten. cbn [before_min before_max upto_min upto_max]. f_equal; lia. Qed.
Lemma walk_right : forall lo hi j, lo <= j < hi ->
  learn (RowFirst j) true (learn (KeyFirst j) false (span lo hi)) = span (S j) hi.
Proof. intros lo hi j [L H]. unfold span, learn, tighten. cbn [before_min before_max upto_min upto_max]. f_equal; lia. Qed.
Lemma walk_here : forall lo hi j, lo <= j < hi ->
  learn (RowFirst j) false (learn (KeyFirst j) false (span lo hi)) = Bounds j j (S j) (S j).
Proof. intros lo hi j [L H]. unfold span, learn, tighten. cbn [before_min before_max upto_min upto_max]. f_equal; lia. Qed.
(* Where the walk ends: at a row, or at an empty subtree. *)
Lemma walk_ends : forall lo j,
  pinned (span lo lo) = true /\ seated (span lo lo) = (lo, false) /\
  pinned (Bounds j j (S j) (S j)) = true /\ seated (Bounds j j (S j) (S j)) = (j, true).
Proof.
  intros lo j. unfold span, pinned, seated. cbn [before_min before_max upto_min upto_max].
  rewrite !Nat.eqb_refl, Nat.ltb_irrefl, (proj2 (Nat.ltb_lt j (S j)) (Nat.lt_succ_diag_r j)). repeat split.
Qed.

Section Directed.
Variable refuse : platform.
Variable rows : nat.                    (* how many rows the map has *)
Variable ask : row_question -> exec bool.   (* the comparison, run *)

Lemma question_row : forall c q, rows <> 0 -> question_of rows c = Some q -> row_of q < rows.
Proof.
  intros [|c] q N H; cbn [question_of] in H; [discriminate H|]. injection H as <-.
  destruct (Nat.even c); cbn [row_of]; apply Nat.mod_upper_bound; exact N.
Qed.
(* The platform spells some number, and the store is as it was. *)
Lemma wp_turn_number : forall count said (Q : state -> nat -> Prop) E M n,
  (forall n' c, n <= n' -> Q (State M n') c) -> wp (turn_number refuse count said) Q E (State M n).
Proof.
  induction count as [|count IH]; intros said Q E M n HQ; cbn [turn_number].
  - apply wp_ret. apply HQ. lia.
  - apply wp_chain. refine (wp_now _ _ (State M (S n)) (Nat.modulo (turn refuse n) 2) _ _ _ (fun _ => eq_refl) _).
    apply IH. intros n' c L. apply HQ. lia.
Qed.

Section Rule.
Variables (K : Type) (fits : K -> Prop) (lt : K -> K -> bool).
Variables (ks : list K) (k : K).
Hypothesis W : weak_order K fits lt.
Hypothesis Fits : Forall fits ks.
Hypothesis Fk : fits k.
Hypothesis Sorted : StronglySorted (fun x y => lt x y = true) ks.
Hypothesis Count : rows = length ks.

(* The two numbers the keys determine, and the answer they give a question. *)
Definition before : nat := fst (seat K lt k ks).
Definition upto : nat := before + Nat.b2n (snd (seat K lt k ks)).
Definition truth (q : row_question) : option bool :=
  match q with
  | RowFirst j => option_map (fun a => lt a k) (nth_error ks j)
  | KeyFirst j => option_map (fun a => lt k a) (nth_error ks j)
  end.
Definition within (b : bounds) : Prop :=
  before_min b <= before <= before_max b /\ upto_min b <= upto <= upto_max b /\
  before_max b <= rows /\ upto_max b <= rows.

(* A row is before the key exactly below the first number, and the key is not
   before a row exactly below the second. *)
Lemma thresholds : forall j a, nth_error ks j = Some a ->
  (lt a k = true <-> j < before) /\ (lt k a = false <-> j < upto).
Proof.
  intros j a At. unfold upto, before.
  destruct (nth_error_split ks j At) as (xs & ys & Eq & Len).
  pose proof Fits as F. rewrite Eq in F. apply Forall_app in F as [Fx Fa]. apply Forall_cons_iff in Fa as [Fa Fy].
  pose proof Sorted as So. rewrite Eq in So.
  destruct (sorted_parts K lt xs a ys So) as [_ [_ Before]].
  rewrite Eq. destruct (lt k a) eqn:Ka.
  - rewrite (seat_left K fits lt W k xs a ys Fk Fa Ka).
    pose proof (seat_bound K lt k xs) as Bd. pose proof (seat_row K lt k xs) as Row.
    rewrite (weak_asymmetric K fits lt W k a Fk Fa Ka).
    destruct (seat K lt k xs) as [p hit]. cbn [fst snd] in *.
    assert (Le : p + Nat.b2n hit <= j).
    { destruct (Nat.eq_dec p (length xs)) as [->|Ne].
      - rewrite (proj2 (nth_error_None xs (length xs)) (le_n _)) in Row. subst hit. cbn [Nat.b2n]. lia.
      - destruct hit; cbn [Nat.b2n]; lia. }
    split; split; intros H0; try discriminate H0; exfalso; lia.
  - destruct (lt a k) eqn:Ak.
    + rewrite (seat_right K fits lt W k xs a ys Fx Fk Fa Before Ak). cbn [fst snd].
      split; split; intros _; first [reflexivity | lia].
    + rewrite (seat_here K fits lt W k xs a ys Fx Fk Fa Before Ka Ak). cbn [fst snd Nat.b2n].
      split; split; intros H0; first [discriminate H0 | reflexivity | lia | (exfalso; lia)].
Qed.

Lemma before_bound : before <= rows.
Proof. unfold before. rewrite Count. apply seat_bound. Qed.
Lemma upto_near : before <= upto <= S before.
Proof. unfold upto. destruct (snd (seat K lt k ks)); cbn [Nat.b2n]; lia. Qed.
Lemma upto_bound : upto <= rows.
Proof.
  unfold upto, before. rewrite Count. pose proof (seat_bound K lt k ks) as Bd.
  destruct (snd (seat K lt k ks)) eqn:Hit; cbn [Nat.b2n]; [|lia].
  destruct (seat_hit K lt k ks Hit) as (a & At & _).
  assert (fst (seat K lt k ks) < length ks) by (apply nth_error_Some; rewrite At; discriminate). lia.
Qed.

Lemma truth_row : forall q, row_of q < rows -> exists a, truth q = Some a.
Proof.
  intros q L. rewrite Count in L. apply nth_error_Some in L.
  destruct q as [j|j]; cbn [truth row_of] in *; destruct (nth_error ks j) as [x|]; try contradiction;
    cbn [option_map]; eexists; reflexivity.
Qed.

Lemma learn_within : forall q a b, truth q = Some a -> within b -> within (learn q a b).
Proof.
  intros q a [pl ph ql qh] T In. pose proof upto_near as Near. unfold within in *.
  cbn [before_min before_max upto_min upto_max] in In.
  destruct q as [j|j]; cbn [truth] in T; destruct (nth_error ks j) as [x|] eqn:At; cbn [option_map] in T;
    try discriminate T; injection T as <-; destruct (thresholds j x At) as [T1 T2];
    assert (Row : j < rows) by (rewrite Count; apply nth_error_Some; rewrite At; discriminate).
  - destruct (lt x k) eqn:E; unfold learn, tighten; cbn [before_min before_max upto_min upto_max].
    + pose proof (proj1 T1 eq_refl). lia.
    + assert (~ j < before) by (intros H; apply T1 in H; discriminate H). lia.
  - destruct (lt k x) eqn:E; unfold learn, tighten; cbn [before_min before_max upto_min upto_max].
    + assert (~ j < upto) by (intros H; apply T2 in H; discriminate H). lia.
    + pose proof (proj1 T2 eq_refl). lia.
Qed.

Lemma within_consistent : forall b, within b -> inconsistent b = false.
Proof.
  intros [pl ph ql qh] In. unfold within, inconsistent in *. cbn [before_min before_max upto_min upto_max] in *.
  apply orb_false_iff. split; apply Nat.ltb_ge; lia.
Qed.
Lemma fallback_row : forall b, within b -> pinned b = false -> row_of (fallback b) < rows.
Proof.
  intros b In D. pose proof (fallback_unanswered b (within_consistent b In) D) as O.
  destruct b as [pl ph ql qh]. unfold within in In. cbn [before_min before_max upto_min upto_max] in In.
  destruct (fallback (Bounds pl ph ql qh)) as [j|j]; cbn [unanswered row_of before_min before_max upto_min upto_max] in *;
    apply andb_true_iff in O as [_ O]; apply Nat.ltb_lt in O; lia.
Qed.
(* Intervals that have decided the row name the row where the scan ends. *)
Lemma pinned_seated : forall b, within b -> pinned b = true -> seated b = seat K lt k ks.
Proof.
  intros [pl ph ql qh] In D. unfold within, pinned, seated in *. cbn [before_min before_max upto_min upto_max] in *.
  apply andb_true_iff in D as [D1 D2]. apply Nat.eqb_eq in D1, D2.
  rewrite (surjective_pairing (seat K lt k ks)). unfold upto, before in In.
  destruct (snd (seat K lt k ks)); cbn [Nat.b2n] in In; f_equal; try lia;
    [apply Nat.ltb_lt | apply Nat.ltb_ge]; lia.
Qed.
(* What a search that found no row for the key knows. *)
Lemma missed_within : snd (seat K lt k ks) = false ->
  let i := fst (seat K lt k ks) in within (Bounds i i i i) /\ pinned (Bounds i i i i) = true.
Proof.
  intros Miss i. pose proof before_bound as Bd. unfold within, pinned, upto, before in *. subst i.
  rewrite Miss. cbn [Nat.b2n before_min before_max upto_min upto_max]. rewrite !Nat.eqb_refl.
  split; [lia | reflexivity].
Qed.

(* The comparison computes the order of the keys and leaves the store M. *)
Definition answers (M : heap) : Prop := forall q a n, truth q = Some a -> below n M ->
  pure (ask q) M n (fun x => x = a) only_allocation.

Theorem wp_directed : forall M fuel spare b (Q : state -> bounds -> Prop) E n,
  answers M -> rows <> 0 -> below n M -> within b -> bounds_gap b + spare < fuel ->
  (forall n' b', n <= n' -> within b' -> pinned b' = true -> Q (State M n') b') ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (directed refuse rows ask fuel spare b) Q E (State M n).
Proof.
  intros M fuel. induction fuel as [|fuel IH]; intros spare b Q E n Asks Some_rows B In Fuel HQ HE; [lia|].
  cbn [directed]. rewrite (within_consistent b In). cbv beta iota. apply wp_chain.
  unfold consult. apply wp_turn_number. intros m c Lm. cbv beta zeta.
  assert (Bm : below m M) by (eapply below_later; [exact B | exact Lm]).
  assert (Put : forall q spare', row_of q < rows -> (unanswered q b = true /\ spare' <= spare) \/ spare' < spare ->
    wp (a <- ask q ; directed refuse rows ask fuel spare' (learn q a b)) Q E (State M m)).
  { intros q spare' Row Less. destruct (truth_row q Row) as [a Ta]. apply wp_chain.
    eapply wp_pure; [exact (Asks q a m Ta Bm) | |].
    - intros n' x L ->. apply IH; try assumption.
      + eapply below_later; [exact B | lia].
      + exact (learn_within q a b Ta In).
      + destruct Less as [[O Le]|Less]; [pose proof (unanswered_narrows q a b O) | pose proof (learn_no_wider q a b)]; lia.
      + intros n'' b' L' In' D. apply HQ; [lia | exact In' | exact D].
      + intros n'' y L' X. apply HE; [lia | exact X].
    - intros n' e L X. apply HE; [lia | exact X]. }
  assert (Rest : forall spare', spare' <= spare ->
    wp (if pinned b then ret b else (a <- ask (fallback b) ; directed refuse rows ask fuel spare' (learn (fallback b) a b)))
      Q E (State M m)).
  { intros spare' Le. destruct (pinned b) eqn:D.
    - apply wp_ret. apply HQ; [lia | exact In | exact D].
    - apply Put; [exact (fallback_row b In D) | left; split; [exact (fallback_unanswered b (within_consistent b In) D) | exact Le]]. }
  destruct (question_of rows c) as [q|] eqn:Nm.
  - pose proof (question_row _ q Some_rows Nm) as Row. destruct (unanswered q b) eqn:O.
    + apply Put; [exact Row | left; split; [exact O | lia]].
    + destruct spare as [|less]; [apply (Rest 0); lia | apply Put; [exact Row | right; lia]].
  - apply (Rest spare). lia.
Qed.

Theorem wp_sought : forall M (Q : state -> bounds -> Prop) E n,
  answers M -> below n M ->
  (forall n' b, n <= n' -> within b -> pinned b = true -> Q (State M n') b) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (sought refuse rows ask) Q E (State M n).
Proof.
  intros M Q E n Asks B HQ HE. unfold sought.
  pose proof before_bound as Bp. pose proof upto_bound as Bq. pose proof upto_near as Near.
  destruct (Nat.eqb rows 0) eqn:Z.
  - apply Nat.eqb_eq in Z. apply wp_ret. apply HQ; [lia | | reflexivity].
    unfold within. cbn [before_min before_max upto_min upto_max]. lia.
  - apply Nat.eqb_neq in Z. apply (wp_directed M); try assumption.
    + unfold within. cbn [before_min before_max upto_min upto_max]. lia.
    + unfold bounds_gap, slack. cbn [before_min before_max upto_min upto_max]. lia.
Qed.

Theorem wp_again : forall M b (Q : state -> bounds -> Prop) E n,
  answers M -> below n M -> within b -> pinned b = true ->
  (forall n' b', n <= n' -> within b' -> pinned b' = true -> Q (State M n') b') ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (again refuse rows ask b) Q E (State M n).
Proof.
  intros M b Q E n Asks B In D HQ HE. unfold again. destruct (Nat.eqb rows 0) eqn:Z.
  - apply wp_ret. apply HQ; [lia | exact In | exact D].
  - apply Nat.eqb_neq in Z. apply (wp_directed M); try assumption.
    destruct b as [pl ph ql qh]. unfold pinned, bounds_gap in *. cbn [before_min before_max upto_min upto_max] in *.
    apply andb_true_iff in D as [D1 D2]. apply Nat.eqb_eq in D1, D2. lia.
Qed.
End Rule.
End Directed.

(* ------------------------------------------------------------------------ *)
(* The search of the rows of a map in the store, with the comparison the map
   is ordered by, on the keys where they are. *)
Section Places.
Variable refuse : platform.
Variables (K : Type) (enc : K -> value) (fits : K -> Prop) (lt : K -> K -> bool).

(* The comparison computes the order of the keys that fit, wherever the two
   objects are, and leaves the store as it was. *)
Definition compares_at (less : precedes_at) : Prop := forall a b x y M n, below n M ->
  gives M a (enc x) -> gives M b (enc y) -> fits x -> fits y ->
  pure (less a b) M n (fun r => r = lt x y) only_allocation.

Lemma ask_row_answers : forall less p key o kt wt rs ks k M,
  compares_at less -> fetch M p = Some (VMap o kt wt rs) -> gives M key (enc k) ->
  map fst rs = map enc ks -> Forall fits ks -> fits k ->
  answers (ask_row less p key) K lt ks k M.
Proof.
  intros less p key o kt wt rs ks k M C Fp G Hm F Fk q a n T B. unfold ask_row.
  assert (Row : exists x v, nth_error ks (row_of q) = Some x /\ nth_error rs (row_of q) = Some (enc x, v) /\ fits x).
  { pose proof (keyed_row K enc rs ks (row_of q) Hm) as Row.
    destruct q as [j|j]; cbn [truth row_of] in *; destruct (nth_error ks j) as [x|] eqn:At; cbn [option_map] in T;
      try discriminate T; destruct Row as [v Row]; exists x, v;
      (split; [reflexivity | split; [exact Row | rewrite Forall_forall in F; exact (F x (nth_error_In _ _ At))]]). }
  destruct Row as (x & v & At & Row & Fx). unfold pure. apply wp_chain.
  eapply (wp_part M p (PRow (row_of q)) _ (VPair (enc x) v)); [exact Fp | apply extends_refl | cbn [step_get]; rewrite Row; reflexivity |].
  intros r Fr _.
  assert (Gr : gives M (RLoc (member r s_first)) (enc x)) by (exact (fetch_member M r s_first _ _ Fr eq_refl)).
  destruct q as [j|j]; cbn [truth row_of] in T, At; rewrite At in T; cbn [option_map] in T; injection T as <-.
  - exact (C _ _ x k M n B Gr G Fx Fk).
  - exact (C _ _ k x M n B G Gr Fk Fx).
Qed.

(* The rule of `position` (NativeCxxMaps.wp_position) holds of the search on
   sorted rows, on every platform. *)
Theorem wp_find_row : weak_order K fits lt ->
  forall less p key o kt wt rs ks k (Q : state -> nat * bool -> Prop) E M n,
  compares_at less -> below n M -> fetch M p = Some (VMap o kt wt rs) -> gives M key (enc k) ->
  map fst rs = map enc ks -> Forall fits ks -> fits k -> StronglySorted (fun x y => lt x y = true) ks ->
  (forall n', n <= n' -> Q (State M n') (seat K lt k ks)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (find_row refuse less p key (length rs)) Q E (State M n).
Proof.
  intros W less p key o kt wt rs ks k Q E M n C B Fp G Hm F Fk So HQ HE. unfold find_row. apply wp_chain.
  assert (Count : length rs = length ks).
  { pose proof (f_equal (@length value) Hm) as H. rewrite !length_map in H. exact H. }
  eapply (wp_sought refuse (length rs) (ask_row less p key) K fits lt ks k W F Fk So Count M); [ | exact B | | exact HE].
  - exact (ask_row_answers less p key o kt wt rs ks k M C Fp G Hm F Fk).
  - intros n' b L In D. apply wp_ret.
    assert (V : seated b = seat K lt k ks) by (eapply pinned_seated; eassumption).
    rewrite V. apply HQ, L.
Qed.

(* The comparisons after a search that found no row for the key. *)
Theorem wp_again_row : weak_order K fits lt ->
  forall less p key o kt wt rs ks k (Q : state -> bounds -> Prop) E M n,
  compares_at less -> below n M -> fetch M p = Some (VMap o kt wt rs) -> gives M key (enc k) ->
  map fst rs = map enc ks -> Forall fits ks -> fits k -> StronglySorted (fun x y => lt x y = true) ks ->
  snd (seat K lt k ks) = false ->
  (forall n' b, n <= n' -> Q (State M n') b) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (again refuse (length rs) (ask_row less p key)
        (Bounds (fst (seat K lt k ks)) (fst (seat K lt k ks)) (fst (seat K lt k ks)) (fst (seat K lt k ks))))
    Q E (State M n).
Proof.
  intros W less p key o kt wt rs ks k Q E M n C B Fp G Hm F Fk So Miss HQ HE.
  assert (Count : length rs = length ks).
  { pose proof (f_equal (@length value) Hm) as H. rewrite !length_map in H. exact H. }
  destruct (missed_within (length rs) K lt ks k Count Miss) as [In D].
  eapply (wp_again refuse (length rs) (ask_row less p key) K fits lt ks k W F Fk So Count M); [ | exact B | exact In | exact D | | exact HE].
  - exact (ask_row_answers less p key o kt wt rs ks k M C Fp G Hm F Fk).
  - intros n' b L _ _. apply HQ, L.
Qed.
End Places.

(* ------------------------------------------------------------------------ *)
(* The platform names every question. A search reads the number of a
   question digit by digit, each at a counter of its own, so a platform that
   gives the digits of a number at those counters names that number; and the
   number of every question among the rows, and of none, has no more digits
   than the search reads. Which number a platform gives at one counter is
   free of what it gives at another, so at every step of every search every
   question may be the one named, and none may be. *)
Fixpoint in_binary (width c : nat) : list nat :=
  match width with 0 => [] | S w => Nat.b2n (Nat.testbit c w) :: in_binary w c end.

Lemma turn_number_binary : forall refuse width c said from d M,
  (forall i, i < width -> Nat.modulo (turn refuse (from + i)) 2 = nth i (in_binary width c) 0) ->
  turn_number refuse width said d (State M from) =
    Some (Returned (State M (from + width)) (said * 2 ^ width + c mod 2 ^ width)).
Proof.
  intros refuse width c. induction width as [|w IH]; intros said from d M H; cbn [turn_number].
  - unfold ret. rewrite Nat.add_0_r, Nat.pow_0_r, Nat.mul_1_r, Nat.mod_1_r, Nat.add_0_r. reflexivity.
  - unfold chain, turn_digit. cbn [memory next].
    pose proof (H 0 (Nat.lt_0_succ w)) as H0. rewrite Nat.add_0_r in H0. cbn [in_binary nth] in H0. rewrite H0.
    rewrite (IH (2 * said + Nat.b2n (Nat.testbit c w)) (S from) d M).
    + replace (from + S w) with (S from + w) by lia.
      replace (said * 2 ^ S w + c mod 2 ^ S w) with ((2 * said + Nat.b2n (Nat.testbit c w)) * 2 ^ w + c mod 2 ^ w);
        [reflexivity|].
      rewrite Nat.pow_succ_r', (Nat.mul_comm 2 (2 ^ w)), Nat.Div0.mod_mul_r, Nat.testbit_spec'. ring.
    + intros i L. specialize (H (S i) ltac:(lia)). rewrite Nat.add_succ_r in H. cbn [in_binary nth] in H. exact H.
Qed.
Lemma in_binary_zero : forall width i, nth i (in_binary width 0) 0 = 0.
Proof.
  induction width as [|w IH]; intros [|i]; cbn [in_binary nth]; try reflexivity; [|apply IH].
  rewrite Nat.bits_0. reflexivity.
Qed.
Lemma code_fits : forall rows q, row_of q < rows -> code_of q < 2 ^ code_width rows.
Proof.
  intros rows q L. unfold code_width. destruct (Nat.log2_spec (2 * rows) ltac:(lia)) as [_ H].
  destruct q as [j|j]; cbn [row_of code_of] in *; lia.
Qed.

(* A platform that gives the digits of the number of a question at the
   counters a search reads next names that question to it. *)
Theorem consult_names : forall refuse rows q from d M, row_of q < rows ->
  (forall i, i < code_width rows ->
     Nat.modulo (turn refuse (from + i)) 2 = nth i (in_binary (code_width rows) (code_of q)) 0) ->
  exists c, consult refuse rows d (State M from) = Some (Returned (State M (from + code_width rows)) c) /\
            question_of rows c = Some q.
Proof.
  intros refuse rows q from d M L H. exists (code_of q). split; [|exact (code_names rows q L)].
  unfold consult. rewrite (turn_number_binary refuse (code_width rows) (code_of q) 0 from d M H).
  rewrite Nat.mod_small by (exact (code_fits rows q L)). reflexivity.
Qed.
(* One that gives even numbers at them names none. *)
Theorem consult_names_none : forall refuse rows from d M,
  (forall i, i < code_width rows -> Nat.modulo (turn refuse (from + i)) 2 = 0) ->
  exists c, consult refuse rows d (State M from) = Some (Returned (State M (from + code_width rows)) c) /\
            question_of rows c = None.
Proof.
  intros refuse rows from d M H. exists 0. split; [|reflexivity].
  unfold consult. rewrite (turn_number_binary refuse (code_width rows) 0 0 from d M).
  - rewrite Nat.Div0.mod_0_l. reflexivity.
  - intros i L. rewrite in_binary_zero. exact (H i L).
Qed.

(* ------------------------------------------------------------------------ *)
(* Rows with integer keys. A comparison outside `allowed` is undefined, so a
   search that returns issued no other. *)
Definition same_question (p q : row_question) : bool :=
  match p, q with
  | RowFirst i, RowFirst j | KeyFirst i, KeyFirst j => Nat.eqb i j
  | _, _ => false
  end.
Definition answering (keys : list Z) (allowed : list row_question) (key : Z) (q : row_question) : exec bool :=
  if existsb (same_question q) allowed then
    match nth_error keys (row_of q) with
    | Some a => ret match q with RowFirst _ => Z.ltb a key | KeyFirst _ => Z.ltb key a end
    | None => undefined
    end
  else undefined.
(* The platform E, but one that gives these numbers at the counters from 0
   on, and 0 after them. *)
Definition saying (E : platform) (ds : list nat) : platform := turning E (fun n => nth n ds 0).
(* The platform that names these questions among `rows` rows, one after the
   other from the counter `from` on, and then none: the comparisons below
   leave the counter where it is. *)
Definition naming (from rows : nat) (qs : list row_question) : platform :=
  saying plain_platform (List.repeat 0 from ++ flat_map (fun q => in_binary (code_width rows) (code_of q)) qs).

(* Three rows with the keys 10, 20 and 30. A question among them has three
   digits. *)
Definition three : list Z := [10; 20; 30]%Z.

(* ordered_table.hpp with 20 at the root: Less(key, node) and then
   Less(node, key) at each node, down to the row of 30. *)
Example table_walk_finds : forall d,
  let qs := [KeyFirst 1; RowFirst 1; KeyFirst 2; RowFirst 2] in
  sought (naming 0 3 qs) 3 (answering three qs 30) d (State [] 0) = Some (Returned (State [] 15) (Bounds 2 2 3 3)) /\
  seated (Bounds 2 2 3 3) = (2, true).
Proof. intros d. split; reflexivity. Qed.
(* The same table and a key it does not hold, which belongs before 30. *)
Example table_walk_misses : forall d,
  let qs := [KeyFirst 1; RowFirst 1; KeyFirst 2] in
  sought (naming 0 3 qs) 3 (answering three qs 25) d (State [] 0) = Some (Returned (State [] 12) (Bounds 2 2 2 2)) /\
  seated (Bounds 2 2 2 2) = (2, false).
Proof. intros d. split; reflexivity. Qed.
(* libstdc++, try_emplace of 25: comp(row, key) down the tree and comp(key,
   row) at the row it reaches; then, with the storage of the new row taken,
   comp(key, row) again and comp(row before it, key). *)
Example library_search : forall d,
  let first := [RowFirst 1; RowFirst 2; KeyFirst 2] in
  let after := [KeyFirst 2; RowFirst 1] in
  sought (naming 0 3 first) 3 (answering three first 25) d (State [] 0) = Some (Returned (State [] 12) (Bounds 2 2 2 2)) /\
  again (naming 12 3 after) 3 (answering three after 25) (Bounds 2 2 2 2) d (State [] 12) =
    Some (Returned (State [] 21) (Bounds 2 2 2 2)).
Proof. intros d. split; reflexivity. Qed.
(* A platform that names no question: the search compares with the rows in
   their order, as `position` does. *)
Example unnamed_is_the_scan : forall d,
  sought (naming 0 3 []) 3 (answering three [RowFirst 0; RowFirst 1; RowFirst 2; KeyFirst 2] 30) d (State [] 0) =
    Some (Returned (State [] 15) (Bounds 2 2 3 3)) /\
  position natural_order (VInt (KU 32) 30)
    [(VInt (KU 32) 10, VUnit); (VInt (KU 32) 20, VUnit); (VInt (KU 32) 30, VUnit)] 0 d (State [] 0) =
    Some (Returned (State [] 0) (2, true)).
Proof. intros d. split; reflexivity. Qed.
(* A platform that names one answered question for ever, the first row before
   the key (the digits 0, 0, 1), is heard `slack` times, and the search then
   asks its own. *)
Example repeated_is_bounded : forall d,
  sought (turning plain_platform (fun n => if Nat.eqb (Nat.modulo n 3) 2 then 1 else 0)) 3
    (answering three [RowFirst 0; RowFirst 1; RowFirst 2; KeyFirst 2] 30) d (State [] 0) =
    Some (Returned (State [] 45) (Bounds 2 2 3 3)).
Proof. intros d. reflexivity. Qed.
(* Rows that are not sorted, 2 and then 1, and the key 1. The platform asks
   about the second row only and the search finds the key there; the scan
   stops at the first row and reports no key. So the rule needs sorted rows. *)
Example unsorted_rows_part : forall d,
  let qs := [KeyFirst 1; RowFirst 1] in
  sought (naming 0 2 qs) 2 (answering [2; 1]%Z qs 1) d (State [] 0) = Some (Returned (State [] 9) (Bounds 1 1 2 2)) /\
  seated (Bounds 1 1 2 2) = (1, true) /\
  position natural_order (VInt (KU 32) 1) [(VInt (KU 32) 2, VUnit); (VInt (KU 32) 1, VUnit)] 0 d (State [] 0) =
    Some (Returned (State [] 0) (0, false)).
Proof. intros d. repeat split; reflexivity. Qed.
(* Answers that no sorted rows give: a row before the key that the key is
   before. The search is undefined. *)
Example inconsistent_undefined : forall d,
  sought (naming 0 3 [RowFirst 0; KeyFirst 0]) 3 (fun _ => ret true) d (State [] 0) = Some Undefined.
Proof. intros d. reflexivity. Qed.
(* The numbers of a platform are read by their parity: one that gives 9!
   more at every counter names the same questions. *)
Example same_digits : forall d,
  let qs := [KeyFirst 1; RowFirst 1; KeyFirst 2; RowFirst 2] in
  sought (turning plain_platform (fun n => fact 9 + turn (naming 0 3 qs) n)) 3 (answering three qs 30) d (State [] 0) =
    sought (naming 0 3 qs) 3 (answering three qs 30) d (State [] 0).
Proof. intros d. vm_compute. reflexivity. Qed.


(* ------------------------------------------------------------------------ *)
(* Members of a map in a store. The keys are vectors of one number, as the
   keys of the kernel's Work::terms are vectors: the map at cell 0 has [10],
   [20] and [30], and the caller's key is at cell 1. The comparison is < on
   the numbers, and it asks for storage first when one of them is 20, as a
   comparison of the kernel asks for the text of a description. *)
Definition one (z : Z) : value := VVec (RInt (KU 32)) [VInt (KU 32) z].
Definition cost (refuse : platform) : precedes_at := fun a b =>
  x <- read a ; y <- read b ;
  match x, y with
  | VVec _ [VInt _ u], VVec _ [VInt _ v] =>
      (if orb (Z.eqb u 20) (Z.eqb v 20) then acquire refuse [Text 16] else ret tt) ;; ret (Z.ltb u v)
  | _, _ => undefined
  end.
Definition table_rows : list (value * value) := [(one 10, VUnit); (one 20, VUnit); (one 30, VUnit)].
Definition table (key : value) (rows : list (value * value)) : heap :=
  [(1, Cell 0 key); (0, Cell 0 (VMap (Some 1%positive) (RVec (RInt (KU 32))) RAny rows))].
(* The digits 1, 0, 0 at the counters 2, 3 and 4, where the members below
   start their search: the comparison of the key with the row of [20], where
   the tree of ordered_table.hpp has its root. *)
Definition root_first : list nat := [0; 0; 1; 0; 0].
(* The platform that names it and refuses every request. *)
Definition at_the_root : platform := saying (example_platform true) root_first.

(* find and try_emplace of [10] fail for storage at the comparison with the
   root and leave the store as it was. The scan finds the key at the first
   row and never compares it with [20]: it asks for nothing. *)
Example refused_at_the_root : forall layout d,
  let s := State (table (one 10) table_rows) 2 in
  compared_find at_the_root layout (cost at_the_root) (at_cell 0) (RLoc (at_cell 1)) d s =
    Some (Raised (State (table (one 10) table_rows) 6) AllocationFailure) /\
  compared_emplace at_the_root layout (cost at_the_root) (at_cell 0) (RLoc (at_cell 1)) (ret VUnit) d s =
    Some (Raised (State (table (one 10) table_rows) 6) AllocationFailure) /\
  position (fun a b => cost at_the_root (RVal a) (RVal b)) (one 10) table_rows 0 d s = Some (Returned s (0, true)).
Proof. intros layout d. repeat split; reflexivity. Qed.
(* Where that storage is granted the search goes on, with comparisons of its
   own, to the row of [10]. *)
Example granted_at_the_root : forall layout d,
  let E := saying plain_platform root_first in
  compared_find E layout (cost E) (at_cell 0) (RLoc (at_cell 1)) d (State (table (one 10) table_rows) 2) =
    Some (Returned (State (table (one 10) table_rows) 15) (RVal (VIter (Place 0 (Some 0) []) 0))).
Proof. intros layout d. reflexivity. Qed.
(* try_emplace of a key the map has takes nothing from its arguments: the
   key, given to be moved from, is whole afterwards, and the mapped value is
   not asked for. *)
Example hit_takes_nothing : forall layout d,
  let E := saying plain_platform root_first in
  compared_emplace E layout (cost E) (at_cell 0) (RMove (at_cell 1)) undefined d (State (table (one 10) table_rows) 2) =
    Some (Returned (State (table (one 10) table_rows) 15) (RVal (VPair (VIter (Place 0 (Some 0) []) 0) (VBool false)))).
Proof. intros layout d. reflexivity. Qed.

(* try_emplace of [5], which the map lacks. The platform names the comparison
   of the key with the first row (the digits 0, 1, 0) at the search, from the
   counter 2, and again once the row is made, from the counter 9, where
   libstdc++ repeats it; the counter 8 is the request for the row. *)
Definition first_row (refuse : bool) : platform :=
  saying (example_platform refuse) [0; 0; 0; 1; 0; 0; 0; 0; 0; 0; 1; 0].
(* Refused the storage of the row, it raises before the key is moved from and
   before the mapped value is asked for. *)
Example row_refused : forall layout d,
  let E := first_row true in
  compared_emplace E layout (cost E) (at_cell 0) (RMove (at_cell 1)) undefined d (State (table (one 5) table_rows) 2) =
    Some (Raised (State (table (one 5) table_rows) 9) AllocationFailure).
Proof. intros layout d. reflexivity. Qed.
(* Granted it, the key is moved into the row, the mapped value follows, the
   comparison is made again with the new key, and the map changes last. *)
Example row_made : forall layout d,
  let E := first_row false in
  compared_emplace E layout (cost E) (at_cell 0) (RMove (at_cell 1)) (ret VUnit) d (State (table (one 5) table_rows) 2) =
    Some (Returned
      (State [(1, Cell 0 (VVec (RInt (KU 32)) []));
              (0, Cell 1 (VMap (Some 1%positive) (RVec (RInt (KU 32))) RAny ((one 5, VUnit) :: table_rows)))] 15)
      (RVal (VPair (VIter (Place 0 (Some 1) []) 0) (VBool true)))).
Proof. intros layout d. reflexivity. Qed.
