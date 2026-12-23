(* A search for a key that issues the comparisons the platform names.

   NativeCxxMachine finds the row of a key by comparing it with the rows in
   their order (`position`). No map of the kernel does that. ordered_table.hpp
   walks a tree whose shape its history gave it. The standard leaves the
   comparisons of std::map open: libstdc++ asks comp(row, key) down its tree,
   comp(key, row) once, and some of them again after it has taken storage for
   a new row. Where the comparison is a function of the program that asks for
   storage, as TypedTermOrder and FactorOrder do through describe, the rows a
   search compares with decide where it can fail, so a run of `position` is
   not the run of the map (NativeCxxSearch proves only that the two end at
   one row when both return).

   `directed` asks which row to compare with the key and which way round,
   and when to stop. It keeps what the answers say of sorted rows as two
   intervals (`bounds`), returns only when they have decided the row, asks a
   question of its own when the platform names none that is open, and hears a
   bounded number of questions whose answer the earlier ones determine.

   wp_search: on rows sorted by a strict weak order that the comparison
   computes, every such search ends at the row `position` ends at (`seat`),
   with the store as it was and no exception but a failed allocation,
   whatever the platform names. Sorted rows are needed
   (`unsorted_rows_part`). Answers that no sorted rows give make the search
   undefined (`contradiction_undefined`), as a comparison that is no strict
   weak order makes the map.

   The examples at the end follow, on three rows, the walk of
   ordered_table.hpp, the search of libstdc++ with its repeated comparisons,
   and the scan, which is the search of a platform that names no question.
   walk_left, walk_right and walk_here are the steps of the walk on any rows;
   that every walk of the table's text is such a search is not proved here.

   Relation to M7: the host that runs the kernel text keeps a map as rows.
   With this search in place of `position` for a comparison of the program,
   the walk of the table's text and every search of a conforming std::map are
   runs of that host under some platform (tools/formal/UNR.md, "Why the table
   needs another library map"). No other module uses this one yet. *)
From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeCxxSearch
  NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope exec_scope.

(* One comparison: is row j before the key, or the key before row j. *)
Inductive question : Type := RowFirst (j : nat) | KeyFirst (j : nat).
Definition row_of (q : question) : nat := match q with RowFirst j | KeyFirst j => j end.

(* What the answers say of a key and sorted rows: how many rows are before
   the key, and up to which row the key is not before the row. The second
   number is the first, or one more when a row is equivalent to the key. *)
Record bounds : Type := Bounds { before_min : nat; before_max : nat; upto_min : nat; upto_max : nat }.

(* What each interval says of the other. *)
Definition settle (b : bounds) : bounds :=
  let lo := Nat.max (upto_min b) (before_min b) in
  let hi := Nat.min (upto_max b) (S (before_max b)) in
  Bounds (Nat.max (before_min b) (Nat.pred lo)) (Nat.min (before_max b) hi) lo hi.
Definition learn (q : question) (answer : bool) (b : bounds) : bounds :=
  settle match q, answer with
         | RowFirst j, true => Bounds (Nat.max (before_min b) (S j)) (before_max b) (upto_min b) (upto_max b)
         | RowFirst j, false => Bounds (before_min b) (Nat.min (before_max b) j) (upto_min b) (upto_max b)
         | KeyFirst j, true => Bounds (before_min b) (before_max b) (upto_min b) (Nat.min (upto_max b) j)
         | KeyFirst j, false => Bounds (before_min b) (before_max b) (Nat.max (upto_min b) (S j)) (upto_max b)
         end.
(* The answer is not determined yet. *)
Definition open (q : question) (b : bounds) : bool :=
  match q with
  | RowFirst j => andb (Nat.leb (before_min b) j) (Nat.ltb j (before_max b))
  | KeyFirst j => andb (Nat.leb (upto_min b) j) (Nat.ltb j (upto_max b))
  end.
Definition decided (b : bounds) : bool :=
  andb (Nat.eqb (before_min b) (before_max b)) (Nat.eqb (upto_min b) (upto_max b)).
Definition contradicted (b : bounds) : bool :=
  orb (Nat.ltb (before_max b) (before_min b)) (Nat.ltb (upto_max b) (upto_min b)).
(* The row, and whether the key is there. *)
Definition verdict (b : bounds) : nat * bool := (before_min b, Nat.ltb (before_min b) (upto_min b)).
Definition width (b : bounds) : nat := (before_max b - before_min b) + (upto_max b - upto_min b).
(* A question that is open while the row is not decided. *)
Definition own (b : bounds) : question :=
  if Nat.ltb (before_min b) (before_max b) then RowFirst (before_min b) else KeyFirst (upto_min b).

(* The question a number of the platform names among n rows, and the number
   of a question. 0 names none. *)
Definition named (n c : nat) : option question :=
  match c with
  | 0 => None
  | S c => Some (if Nat.even c then RowFirst (Nat.div2 c mod n) else KeyFirst (Nat.div2 c mod n))
  end.
Definition code (q : question) : nat := match q with RowFirst j => S (2 * j) | KeyFirst j => S (S (2 * j)) end.
Lemma code_named : forall n q, row_of q < n -> named n (code q) = Some q.
Proof.
  intros n [j|j] L; cbn [row_of code named] in *.
  - assert (E : Nat.even (2 * j) = true) by (apply Nat.even_spec; exists j; lia).
    rewrite E, Nat.div2_double, Nat.mod_small by exact L. reflexivity.
  - assert (E : Nat.even (S (2 * j)) = false).
    { destruct (Nat.even (S (2 * j))) eqn:E; [|reflexivity]. apply Nat.even_spec in E. destruct E as [m E]. lia. }
    rewrite E, Nat.div2_succ_double, Nat.mod_small by exact L. reflexivity.
Qed.

(* The intervals narrow, and an open question narrows them strictly. *)
Lemma learn_no_wider : forall q a b, width (learn q a b) <= width b.
Proof.
  intros [j|j] [|] [pl ph ql qh]; unfold width, learn, settle;
    cbn [before_min before_max upto_min upto_max]; lia.
Qed.
Lemma open_narrows : forall q a b, open q b = true -> width (learn q a b) < width b.
Proof.
  intros [j|j] a [pl ph ql qh] O; cbn [open before_min before_max upto_min upto_max] in O;
    apply andb_true_iff in O as [Lo Hi]; apply Nat.leb_le in Lo; apply Nat.ltb_lt in Hi;
    destruct a; unfold width, learn, settle; cbn [before_min before_max upto_min upto_max]; lia.
Qed.
Lemma own_open : forall b, contradicted b = false -> decided b = false -> open (own b) b = true.
Proof.
  intros [pl ph ql qh] C D. unfold contradicted, decided, own in *. cbn [before_min before_max upto_min upto_max] in *.
  apply orb_false_iff in C as [C1 C2]. apply Nat.ltb_ge in C1, C2.
  destruct (Nat.ltb pl ph) eqn:L; cbn [open before_min before_max upto_min upto_max].
  - apply andb_true_iff. split; [apply Nat.leb_le; lia | exact L].
  - apply Nat.ltb_ge in L. apply andb_false_iff in D as [D|D]; apply Nat.eqb_neq in D; [lia|].
    apply andb_true_iff. split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia.
Qed.

(* The walk of a search tree. A subtree holds the rows from lo up to hi, and
   the answers so far say that the key belongs among them. *)
Definition span (lo hi : nat) : bounds := Bounds lo hi lo hi.
Lemma walk_asks : forall lo hi j, lo <= j < hi ->
  open (KeyFirst j) (span lo hi) = true /\ open (RowFirst j) (learn (KeyFirst j) false (span lo hi)) = true.
Proof.
  intros lo hi j [L H]. unfold span, learn, settle. cbn [open before_min before_max upto_min upto_max]. split.
  - apply andb_true_iff. split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia.
  - apply andb_true_iff. split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia.
Qed.
Lemma walk_left : forall lo hi j, lo <= j < hi -> learn (KeyFirst j) true (span lo hi) = span lo j.
Proof. intros lo hi j [L H]. unfold span, learn, settle. cbn [before_min before_max upto_min upto_max]. f_equal; lia. Qed.
Lemma walk_right : forall lo hi j, lo <= j < hi ->
  learn (RowFirst j) true (learn (KeyFirst j) false (span lo hi)) = span (S j) hi.
Proof. intros lo hi j [L H]. unfold span, learn, settle. cbn [before_min before_max upto_min upto_max]. f_equal; lia. Qed.
Lemma walk_here : forall lo hi j, lo <= j < hi ->
  learn (RowFirst j) false (learn (KeyFirst j) false (span lo hi)) = Bounds j j (S j) (S j).
Proof. intros lo hi j [L H]. unfold span, learn, settle. cbn [before_min before_max upto_min upto_max]. f_equal; lia. Qed.
(* Where the walk ends: at a row, or at an empty subtree. *)
Lemma walk_ends : forall lo j,
  decided (span lo lo) = true /\ verdict (span lo lo) = (lo, false) /\
  decided (Bounds j j (S j) (S j)) = true /\ verdict (Bounds j j (S j) (S j)) = (j, true).
Proof.
  intros lo j. unfold span, decided, verdict. cbn [before_min before_max upto_min upto_max].
  rewrite !Nat.eqb_refl, Nat.ltb_irrefl, (proj2 (Nat.ltb_lt j (S j)) (Nat.lt_succ_diag_r j)). repeat split.
Qed.

Section Directed.
Variable refuse : platform.
Variable rows : nat.                    (* how many rows the map has *)
Variable ask : question -> exec bool.   (* the comparison, run *)

(* The number the platform gives the question the counter names. *)
Definition chosen : exec nat := fun _ s => Some (Returned (State (memory s) (S (next s))) (turn refuse (next s))).

(* The search. `spare` bounds the questions asked although their answer is
   determined; fuel is what the intervals and those questions can use up. *)
Fixpoint directed (fuel spare : nat) (b : bounds) : exec bounds :=
  match fuel with
  | 0 => undefined
  | S fuel =>
      if contradicted b then undefined
      else
        c <- chosen ;
        let put q spare := (a <- ask q ; directed fuel spare (learn q a b)) in
        let rest spare := if decided b then ret b else put (own b) spare in
        match named rows c with
        | Some q => if open q b then put q spare
                    else match spare with S less => put q less | 0 => rest 0 end
        | None => rest spare
        end
  end.

Definition slack : nat := 2 * rows + 4.
(* A search from nothing known. A map without rows compares nothing. *)
Definition sought : exec bounds :=
  if Nat.eqb rows 0 then ret (Bounds 0 0 0 0)
  else directed (2 * rows + slack + 1) slack (Bounds 0 rows 0 rows).
(* Comparisons after the row is decided: a library may compare again once it
   has taken storage for a new row. *)
Definition again (b : bounds) : exec bounds :=
  if Nat.eqb rows 0 then ret b else directed (S slack) slack b.

Lemma named_row : forall c q, rows <> 0 -> named rows c = Some q -> row_of q < rows.
Proof.
  intros [|c] q N H; cbn [named] in H; [discriminate H|]. injection H as <-.
  destruct (Nat.even c); cbn [row_of]; apply Nat.mod_upper_bound; exact N.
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
Definition truth (q : question) : option bool :=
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
  - destruct (lt x k) eqn:E; unfold learn, settle; cbn [before_min before_max upto_min upto_max].
    + pose proof (proj1 T1 eq_refl). lia.
    + assert (~ j < before) by (intros H; apply T1 in H; discriminate H). lia.
  - destruct (lt k x) eqn:E; unfold learn, settle; cbn [before_min before_max upto_min upto_max].
    + assert (~ j < upto) by (intros H; apply T2 in H; discriminate H). lia.
    + pose proof (proj1 T2 eq_refl). lia.
Qed.

Lemma within_consistent : forall b, within b -> contradicted b = false.
Proof.
  intros [pl ph ql qh] In. unfold within, contradicted in *. cbn [before_min before_max upto_min upto_max] in *.
  apply orb_false_iff. split; apply Nat.ltb_ge; lia.
Qed.
Lemma own_row : forall b, within b -> decided b = false -> row_of (own b) < rows.
Proof.
  intros b In D. pose proof (own_open b (within_consistent b In) D) as O.
  destruct b as [pl ph ql qh]. unfold within in In. cbn [before_min before_max upto_min upto_max] in In.
  destruct (own (Bounds pl ph ql qh)) as [j|j]; cbn [open row_of before_min before_max upto_min upto_max] in *;
    apply andb_true_iff in O as [_ O]; apply Nat.ltb_lt in O; lia.
Qed.
(* Decided intervals name the row where the scan ends. *)
Lemma decided_verdict : forall b, within b -> decided b = true -> verdict b = seat K lt k ks.
Proof.
  intros [pl ph ql qh] In D. unfold within, decided, verdict in *. cbn [before_min before_max upto_min upto_max] in *.
  apply andb_true_iff in D as [D1 D2]. apply Nat.eqb_eq in D1, D2.
  rewrite (surjective_pairing (seat K lt k ks)). unfold upto, before in In.
  destruct (snd (seat K lt k ks)); cbn [Nat.b2n] in In; f_equal; try lia;
    [apply Nat.ltb_lt | apply Nat.ltb_ge]; lia.
Qed.

(* The comparison computes the order of the keys and leaves the store M. *)
Definition answers (M : heap) : Prop := forall q a n, truth q = Some a -> below n M ->
  pure (ask q) M n (fun x => x = a) only_allocation.

Theorem wp_directed : forall M fuel spare b (Q : state -> bounds -> Prop) E n,
  answers M -> rows <> 0 -> below n M -> within b -> width b + spare < fuel ->
  (forall n' b', n <= n' -> within b' -> decided b' = true -> Q (State M n') b') ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (directed fuel spare b) Q E (State M n).
Proof.
  intros M fuel. induction fuel as [|fuel IH]; intros spare b Q E n Asks Some_rows B In Fuel HQ HE; [lia|].
  cbn [directed]. rewrite (within_consistent b In). cbv beta iota. apply wp_chain.
  refine (wp_now _ _ (State M (S n)) (turn refuse n) _ _ _ (fun _ => eq_refl) _). cbv beta zeta.
  assert (Put : forall q spare', row_of q < rows -> (open q b = true /\ spare' <= spare) \/ spare' < spare ->
    wp (a <- ask q ; directed fuel spare' (learn q a b)) Q E (State M (S n))).
  { intros q spare' Row Less. destruct (truth_row q Row) as [a Ta]. apply wp_chain.
    eapply wp_pure; [exact (Asks q a (S n) Ta (below_later _ _ _ B (Nat.le_succ_diag_r n))) | |].
    - intros n' x L ->. apply IH; try assumption.
      + eapply below_later; [exact B | lia].
      + exact (learn_within q a b Ta In).
      + destruct Less as [[O Le]|Less]; [pose proof (open_narrows q a b O) | pose proof (learn_no_wider q a b)]; lia.
      + intros n'' b' L' In' D. apply HQ; [lia | exact In' | exact D].
      + intros n'' y L' X. apply HE; [lia | exact X].
    - intros n' e L X. apply HE; [lia | exact X]. }
  assert (Rest : forall spare', spare' <= spare ->
    wp (if decided b then ret b else (a <- ask (own b) ; directed fuel spare' (learn (own b) a b))) Q E (State M (S n))).
  { intros spare' Le. destruct (decided b) eqn:D.
    - apply wp_ret. apply HQ; [lia | exact In | exact D].
    - apply Put; [exact (own_row b In D) | left; split; [exact (own_open b (within_consistent b In) D) | exact Le]]. }
  destruct (named rows (turn refuse n)) as [q|] eqn:Nm.
  - pose proof (named_row _ q Some_rows Nm) as Row. destruct (open q b) eqn:O.
    + apply Put; [exact Row | left; split; [exact O | lia]].
    + destruct spare as [|less]; [apply (Rest 0); lia | apply Put; [exact Row | right; lia]].
  - apply (Rest spare). lia.
Qed.

Theorem wp_sought : forall M (Q : state -> bounds -> Prop) E n,
  answers M -> below n M ->
  (forall n' b, n <= n' -> within b -> decided b = true -> Q (State M n') b) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp sought Q E (State M n).
Proof.
  intros M Q E n Asks B HQ HE. unfold sought.
  pose proof before_bound as Bp. pose proof upto_bound as Bq. pose proof upto_near as Near.
  destruct (Nat.eqb rows 0) eqn:Z.
  - apply Nat.eqb_eq in Z. apply wp_ret. apply HQ; [lia | | reflexivity].
    unfold within. cbn [before_min before_max upto_min upto_max]. lia.
  - apply Nat.eqb_neq in Z. apply (wp_directed M); try assumption.
    + unfold within. cbn [before_min before_max upto_min upto_max]. lia.
    + unfold width, slack. cbn [before_min before_max upto_min upto_max]. lia.
Qed.

Theorem wp_again : forall M b (Q : state -> bounds -> Prop) E n,
  answers M -> below n M -> within b -> decided b = true ->
  (forall n' b', n <= n' -> within b' -> decided b' = true -> Q (State M n') b') ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (again b) Q E (State M n).
Proof.
  intros M b Q E n Asks B In D HQ HE. unfold again. destruct (Nat.eqb rows 0) eqn:Z.
  - apply wp_ret. apply HQ; [lia | exact In | exact D].
  - apply Nat.eqb_neq in Z. apply (wp_directed M); try assumption.
    destruct b as [pl ph ql qh]. unfold decided, width in *. cbn [before_min before_max upto_min upto_max] in *.
    apply andb_true_iff in D as [D1 D2]. apply Nat.eqb_eq in D1, D2. lia.
Qed.
End Rule.
End Directed.

(* The search of the rows of a map, with the comparison the map is ordered
   by: the row it ends at, and whether the key is there. *)
Definition asked (less : precedes) (key : value) (rs : list (value * value)) (q : question) : exec bool :=
  match nth_error rs (row_of q) with
  | Some (k, _) => match q with RowFirst _ => less k key | KeyFirst _ => less key k end
  | None => undefined
  end.
Definition search (refuse : platform) (less : precedes) (key : value) (rs : list (value * value)) : exec (nat * bool) :=
  b <- sought refuse (length rs) (asked less key rs) ; ret (verdict b).

(* The rule of `position` (NativeCxxMaps.wp_position) holds of the search on
   sorted rows, on every platform. *)
Theorem wp_search : forall refuse K enc fits lt, weak_order K fits lt ->
  forall less rs ks k (Q : state -> nat * bool -> Prop) E M n,
  compares_by K enc fits lt less -> below n M -> map fst rs = map enc ks -> Forall fits ks -> fits k ->
  StronglySorted (fun x y => lt x y = true) ks ->
  (forall n', n <= n' -> Q (State M n') (seat K lt k ks)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (search refuse less (enc k) rs) Q E (State M n).
Proof.
  intros refuse K enc fits lt W less rs ks k Q E M n C B Hm F Fk So HQ HE. unfold search. apply wp_chain.
  assert (Count : length rs = length ks).
  { pose proof (f_equal (@length value) Hm) as H. rewrite !length_map in H. exact H. }
  eapply (wp_sought refuse (length rs) (asked less (enc k) rs) K fits lt ks k W F Fk So Count M); [ | exact B | | exact HE].
  - intros q a n' T B'. unfold asked.
    destruct q as [j|j]; cbn [truth row_of] in *; pose proof (keyed_row K enc rs ks j Hm) as Row;
      destruct (nth_error ks j) as [x|] eqn:At; cbn [option_map] in T; try discriminate T;
      injection T as <-; destruct Row as [v Row]; rewrite Row;
      assert (Fx : fits x) by (rewrite Forall_forall in F; exact (F x (nth_error_In _ _ At)));
      [exact (C x k M n' B' Fx Fk) | exact (C k x M n' B' Fk Fx)].
  - intros n' b L In D. apply wp_ret.
    assert (V : verdict b = seat K lt k ks) by (eapply decided_verdict; eassumption).
    rewrite V. apply HQ, L.
Qed.

(* ------------------------------------------------------------------------ *)
(* Rows with integer keys. A comparison outside `allowed` is undefined, so a
   search that returns issued no other. *)
Definition same_question (p q : question) : bool :=
  match p, q with
  | RowFirst i, RowFirst j | KeyFirst i, KeyFirst j => Nat.eqb i j
  | _, _ => false
  end.
Definition answering (keys : list Z) (allowed : list question) (key : Z) (q : question) : exec bool :=
  if existsb (same_question q) allowed then
    match nth_error keys (row_of q) with
    | Some a => ret match q with RowFirst _ => Z.ltb a key | KeyFirst _ => Z.ltb key a end
    | None => undefined
    end
  else undefined.
(* The platform that names these questions from the counter `from` on, and
   then none. *)
Definition naming (from : nat) (qs : list question) : platform :=
  turning plain_platform (fun n => nth (n - from) (map code qs) 0).

(* Three rows with the keys 10, 20 and 30. *)
Definition three : list Z := [10; 20; 30]%Z.

(* ordered_table.hpp with 20 at the root: Less(key, node) and then
   Less(node, key) at each node, down to the row of 30. *)
Example table_walk_finds : forall d,
  let qs := [KeyFirst 1; RowFirst 1; KeyFirst 2; RowFirst 2] in
  sought (naming 0 qs) 3 (answering three qs 30) d (State [] 0) = Some (Returned (State [] 5) (Bounds 2 2 3 3)) /\
  verdict (Bounds 2 2 3 3) = (2, true).
Proof. intros d. split; reflexivity. Qed.
(* The same table and a key it does not hold, which belongs before 30. *)
Example table_walk_misses : forall d,
  let qs := [KeyFirst 1; RowFirst 1; KeyFirst 2] in
  sought (naming 0 qs) 3 (answering three qs 25) d (State [] 0) = Some (Returned (State [] 4) (Bounds 2 2 2 2)) /\
  verdict (Bounds 2 2 2 2) = (2, false).
Proof. intros d. split; reflexivity. Qed.
(* libstdc++, try_emplace of 25: comp(row, key) down the tree and comp(key,
   row) at the row it reaches; then, with the storage of the new row taken,
   comp(key, row) again and comp(row before it, key). *)
Example library_search : forall d,
  let first := [RowFirst 1; RowFirst 2; KeyFirst 2] in
  let after := [KeyFirst 2; RowFirst 1] in
  sought (naming 0 first) 3 (answering three first 25) d (State [] 0) = Some (Returned (State [] 4) (Bounds 2 2 2 2)) /\
  again (naming 4 after) 3 (answering three after 25) (Bounds 2 2 2 2) d (State [] 4) =
    Some (Returned (State [] 7) (Bounds 2 2 2 2)).
Proof. intros d. split; reflexivity. Qed.
(* A platform that names no question: the search compares with the rows in
   their order, as `position` does. *)
Example unnamed_is_the_scan : forall d,
  sought (naming 0 []) 3 (answering three [RowFirst 0; RowFirst 1; RowFirst 2; KeyFirst 2] 30) d (State [] 0) =
    Some (Returned (State [] 5) (Bounds 2 2 3 3)) /\
  position natural_order (VInt (KU 32) 30)
    [(VInt (KU 32) 10, VUnit); (VInt (KU 32) 20, VUnit); (VInt (KU 32) 30, VUnit)] 0 d (State [] 0) =
    Some (Returned (State [] 0) (2, true)).
Proof. intros d. split; reflexivity. Qed.
(* A platform that names one answered question for ever is heard `slack`
   times, and the search then asks its own. *)
Example repeated_is_bounded : forall d,
  sought (turning plain_platform (fun _ => code (RowFirst 0))) 3
    (answering three [RowFirst 0; RowFirst 1; RowFirst 2; KeyFirst 2] 30) d (State [] 0) =
    Some (Returned (State [] 15) (Bounds 2 2 3 3)).
Proof. intros d. reflexivity. Qed.
(* Rows that are not sorted, 2 and then 1, and the key 1. The platform asks
   about the second row only and the search finds the key there; the scan
   stops at the first row and reports no key. So wp_search needs sorted rows. *)
Example unsorted_rows_part : forall d,
  let qs := [KeyFirst 1; RowFirst 1] in
  sought (naming 0 qs) 2 (answering [2; 1]%Z qs 1) d (State [] 0) = Some (Returned (State [] 3) (Bounds 1 1 2 2)) /\
  verdict (Bounds 1 1 2 2) = (1, true) /\
  position natural_order (VInt (KU 32) 1) [(VInt (KU 32) 2, VUnit); (VInt (KU 32) 1, VUnit)] 0 d (State [] 0) =
    Some (Returned (State [] 0) (0, false)).
Proof. intros d. repeat split; reflexivity. Qed.
(* Answers that no sorted rows give: a row before the key that the key is
   before. The search is undefined. *)
Example contradiction_undefined : forall d,
  sought (naming 0 [RowFirst 0; KeyFirst 0]) 3 (fun _ => ret true) d (State [] 0) = Some Undefined.
Proof. intros d. reflexivity. Qed.
