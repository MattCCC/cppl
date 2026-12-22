(* The orders in which the machine evaluates operands without moves
   (in_any_order) are the evaluations of NativeCxxPermutations (arranged):
   the order of every choice of the platform is an arranged run, and every
   arranged run is the order of some choice. A run puts the result of the
   operand it evaluates at the place of that operand among those left; the
   machine keeps each result with the position of its operand and reads them
   back in the order they are written. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The run of the order the code chooses, built the way arranged builds one. *)
Fixpoint chosen_run {A} (m code : nat) (us : list operand) : evaluation A :=
  match m with
  | O => fun k => k []
  | S m' =>
      match taken_out (code mod m) us with
      | Some (u, rest) => fun k =>
          chain (act u) (fun r => chosen_run m' (code / m) rest (fun rs => k (put_result (code mod m) r rs)))
      | None => fun k => k []
      end
  end.

Lemma chosen_step : forall A m code us, @chosen_run A (S m) code us =
  match taken_out (code mod S m) us with
  | Some (u, rest) => fun k =>
      chain (act u) (fun r => chosen_run m (code / S m) rest (fun rs => k (put_result (code mod S m) r rs)))
  | None => fun k => k []
  end.
Proof. reflexivity. Qed.

Lemma taken_out_split : forall X (xs : list X) i x rest, taken_out i xs = Some (x, rest) ->
  exists left right, xs = left ++ x :: right /\ rest = left ++ right /\ length left = i.
Proof.
  intros X xs. induction xs as [|y xs IH]; intros [|i] x rest H; cbn [taken_out] in H; try discriminate.
  - injection H as <- <-. exists [], xs. split; [reflexivity | split; reflexivity].
  - destruct (taken_out i xs) as [[z zs]|] eqn:T; [|discriminate]. injection H as <- <-.
    destruct (IH i z zs T) as (l & r & -> & -> & L). exists (y :: l), r.
    split; [reflexivity | split; [reflexivity | cbn [length]; rewrite L; reflexivity]].
Qed.

Lemma taken_out_map : forall X Y (f : X -> Y) xs i x rest, taken_out i xs = Some (x, rest) ->
  taken_out i (map f xs) = Some (f x, map f rest).
Proof.
  intros X Y f xs. induction xs as [|y xs IH]; intros [|i] x rest H; cbn [taken_out map] in H |- *; try discriminate.
  - injection H as <- <-. reflexivity.
  - destruct (taken_out i xs) as [[z zs]|] eqn:T; [|discriminate]. injection H as <- <-.
    rewrite (IH i z zs T). reflexivity.
Qed.

Lemma put_result_length : forall n r rs, length (put_result n r rs) = S (length rs).
Proof.
  intros n r rs. unfold put_result. rewrite length_app. cbn [length].
  rewrite Nat.add_succ_r, <- length_app, firstn_skipn. reflexivity.
Qed.

Lemma combine_halves : forall X Y (a b : list X) (c e : list Y), length a = length c ->
  combine (a ++ b) (c ++ e) = combine a c ++ combine b e.
Proof.
  intros X Y a. induction a as [|x a IH]; intros b [|y c] e L; cbn [length] in L; try discriminate; [reflexivity|].
  cbn [app combine]. rewrite IH by lia. reflexivity.
Qed.

Lemma combine_first : forall X Y (a : list X) (b : list Y), length a = length b -> map fst (combine a b) = a.
Proof.
  intros X Y a. induction a as [|x a IH]; intros [|y b] L; cbn [length] in L; try discriminate; [reflexivity|].
  cbn [combine map fst]. rewrite IH by lia. reflexivity.
Qed.

Lemma combine_seq_in : forall X (rs : list X) i j r, nth_error rs j = Some r -> In (i + j, r) (combine (seq i (length rs)) rs).
Proof.
  intros X rs. induction rs as [|q rs IH]; intros i [|j] r H; cbn [nth_error] in H; try discriminate;
    cbn [length seq combine In].
  - injection H as <-. left. rewrite Nat.add_0_r. reflexivity.
  - right. replace (i + S j) with (S i + j) by lia. apply IH, H.
Qed.

Lemma indexed_second : forall X (xs : list X) i, map snd (indexed i xs) = xs.
Proof. intros X xs. induction xs as [|x xs IH]; intros i; cbn [indexed map snd]; [reflexivity | rewrite IH; reflexivity]. Qed.

(* The operands still to be evaluated, xs, each with its position: the machine
   evaluates them as the run of the same code does, when what follows the
   machine depends on the results it kept only through their positions. *)
Lemma each_run : forall A m code (xs : list (nat * operand)) got (K : list (nat * rv) -> exec A) (k : list rv -> exec A) d,
  length xs = m ->
  (forall rs got' t, length rs = m -> Permutation got' (combine (map fst xs) rs ++ got) -> K got' d t = k rs d t) ->
  forall s, each (ordered m code xs) got K d s = chosen_run m code (map snd xs) k d s.
Proof.
  intros A m. induction m as [|m IH]; intros code xs got K k d L H s.
  - destruct xs; [|discriminate]. cbn [ordered each chosen_run]. apply H; [reflexivity | apply Permutation_refl].
  - destruct (taken_out_some _ xs (code mod S m)) as ([i u] & rest & T); [rewrite L; apply Nat.mod_upper_bound; discriminate|].
    destruct (taken_out_split _ _ _ _ _ T) as (l & r & Ex & Er & Ll).
    rewrite ordered_step, T, chosen_step, (taken_out_map _ _ snd _ _ _ _ T). cbn [each snd].
    unfold chain. cbv beta. destruct (act u d s) as [[t q|t e| |]|]; try reflexivity.
    assert (Lr : length rest = m) by (rewrite Ex, length_app in L; rewrite Er, length_app; cbn [length] in L; lia).
    apply IH; [exact Lr|]. intros rs got' w Lrs P. apply H; [rewrite put_result_length, Lrs; reflexivity|].
    assert (Ls : length l <= length rs) by (rewrite Lrs, <- Lr, Er, length_app; lia).
    assert (Lf : length (map fst l) = length (firstn (length l) rs))
      by (rewrite length_map, length_firstn, Nat.min_l by exact Ls; reflexivity).
    rewrite Er, map_app, <- (firstn_skipn (length l) rs), combine_halves in P by exact Lf.
    rewrite Ex, map_app, <- Ll. unfold put_result. cbn [map fst]. rewrite combine_halves by exact Lf. cbn [combine].
    eapply Permutation_trans; [exact P|]. rewrite <- !app_assoc. cbn [app].
    apply Permutation_app_head. apply Permutation_sym, Permutation_middle.
Qed.

(* The machine's evaluation is the run of its code. *)
Theorem in_any_order_run : forall A code us (k : list rv -> exec A) d s,
  in_any_order code us k d s = chosen_run (length us) code us k d s.
Proof.
  intros A code us k d s. unfold in_any_order.
  transitivity (chosen_run (length us) code (map snd (indexed 0 us)) k d s); [|rewrite indexed_second; reflexivity].
  apply each_run; [apply indexed_length|].
  intros rs got t Lr P. rewrite indexed_first, app_nil_r in P.
  assert (N : NoDup (map fst got)).
  { apply (Permutation_NoDup (l := seq 0 (length us))); [|apply seq_NoDup].
    rewrite <- (combine_first _ _ (seq 0 (length us)) rs) at 1 by (rewrite length_seq; lia).
    apply Permutation_map, Permutation_sym, P. }
  cbv beta. rewrite <- Lr, (gathered_found got rs 0); [reflexivity|].
  intros j r E. apply found_in; [exact N|]. apply (Permutation_in _ (Permutation_sym P)).
  rewrite <- Lr. exact (combine_seq_in _ rs 0 j r E).
Qed.

Lemma chosen_arranged_run : forall A m code us, length us = m -> exists order, arranged A us order (chosen_run m code us).
Proof.
  intros A m. induction m as [|m IH]; intros code us L.
  - destruct us; [|discriminate]. exists []. exact (no_arguments A).
  - destruct (taken_out_some _ us (code mod S m)) as (u & rest & T); [rewrite L; apply Nat.mod_upper_bound; discriminate|].
    destruct (taken_out_split _ _ _ _ _ T) as (l & r & -> & -> & Ll).
    destruct (IH (code / S m) (l ++ r)) as [order P]; [rewrite length_app in L |- *; cbn [length] in L; lia|].
    exists (u :: order). rewrite chosen_step, T, <- Ll. exact (choose_argument A l u r order _ P).
Qed.

Lemma arranged_chosen_run : forall A us order run, arranged A us order run ->
  exists code, forall (k : list rv -> exec A) d s, chosen_run (length us) code us k d s = run k d s.
Proof.
  intros A us order run P. induction P as [|left u right rest run P IH].
  - exists 0. intros k d s. reflexivity.
  - destruct IH as [c C]. exists (length left + c * S (length (left ++ right))).
    assert (Ln : length (left ++ u :: right) = S (length (left ++ right))) by (rewrite !length_app; cbn [length]; lia).
    assert (Hm : (length left + c * S (length (left ++ right))) mod S (length (left ++ right)) = length left)
      by (rewrite Nat.Div0.mod_add; apply Nat.mod_small; rewrite length_app; lia).
    assert (Hd : (length left + c * S (length (left ++ right))) / S (length (left ++ right)) = c)
      by (rewrite Nat.div_add by lia; rewrite Nat.div_small by (rewrite length_app; lia); reflexivity).
    intros k d s. rewrite Ln, chosen_step, Hm, Hd, taken_out_middle. cbv beta iota.
    unfold chain. cbv beta. destruct (act u d s) as [[t q|t e| |]|]; try reflexivity. apply C.
Qed.

(* The order of every choice is an arranged run. *)
Theorem chosen_arranged : forall A code us,
  exists order run, arranged A us order run /\
    forall (k : list rv -> exec A) d s, in_any_order code us k d s = run k d s.
Proof.
  intros A code us. destruct (chosen_arranged_run A (length us) code us eq_refl) as [order P].
  exists order, (chosen_run (length us) code us). split; [exact P|]. intros k d s. apply in_any_order_run.
Qed.

(* Every arranged run is the order of some choice. *)
Theorem arranged_chosen : forall A us order run, arranged A us order run ->
  exists code, forall (k : list rv -> exec A) d s, in_any_order code us k d s = run k d s.
Proof.
  intros A us order run P. destruct (arranged_chosen_run A us order run P) as [code C].
  exists code. intros k d s. rewrite in_any_order_run. apply C.
Qed.

(* An arranged run passes on as many results as there are operands. *)
Lemma arranged_lengths : forall A us order run, arranged A us order run ->
  forall (k k' : list rv -> exec A) d, (forall rs t, length rs = length us -> k rs d t = k' rs d t) ->
  forall s, run k d s = run k' d s.
Proof.
  intros A us order run P. induction P as [|left u right rest run P IH]; intros k k' d Same s.
  - apply Same. reflexivity.
  - cbv beta. unfold chain. cbv beta. destruct (act u d s) as [[t q|t e| |]|]; try reflexivity.
    apply IH. intros rs w L. apply Same. rewrite put_result_length, L, !length_app. cbn [length]. lia.
Qed.

Lemma free_unspent : forall us, free false us = true <-> all_spent us = [].
Proof. intros us. unfold free. destruct (all_spent us); split; congruence. Qed.

(* The state the machine evaluates the operands of a group without moves in:
   one that may interfere moves the counter on first. *)
Definition begun (us : list operand) (s : state) : state :=
  if interfere us then State (memory s) (S (next s)) else s.

(* The state the operands of any call are evaluated in: where one of them is
   moved from the machine starts in the state of the call. *)
Definition started (us : list operand) (s : state) : state :=
  if free false us then begun us s else s.

(* A call that evaluates its operands in the order run and goes on with k. *)
Definition begun_run {A} (us : list operand) (run : evaluation A) (k : list rv -> exec A) : exec A :=
  fun d s => run k d (started us s).

Lemma started_state : forall us M n, exists n', started us (State M n) = State M n' /\ n <= n'.
Proof.
  intros us M n. unfold started, begun. destruct (free false us); [destruct (interfere us)|].
  - exists (S n). split; [reflexivity | apply Nat.le_succ_diag_r].
  - exists n. split; [reflexivity | apply le_n].
  - exists n. split; [reflexivity | apply le_n].
Qed.

Lemma started_memory : forall us s, memory (started us s) = memory s.
Proof.
  intros us s. unfold started, begun. destruct (free false us); [destruct (interfere us)|]; reflexivity.
Qed.

Lemma begun_ends : forall A us (run : evaluation A) k s o,
  ends (begun_run us run k) s o <-> ends (run k) (started us s) o.
Proof. intros A us run k s o. split; intros [n End]; exists n; exact End. Qed.

Lemma wp_begun : forall A us (run : evaluation A) k Q E s,
  wp (run k) Q E (started us s) -> wp (begun_run us run k) Q E s.
Proof.
  intros A us run k Q E s [o [End Post]]. exists o. split; [|exact Post].
  exact (proj2 (begun_ends A us run k s o) End).
Qed.

(* A contract of the order at every later counter is one of the call. *)
Lemma pure_begun : forall A us (run : evaluation A) k M n Q X,
  (forall j, n <= j -> pure (run k) M j Q X) -> pure (begun_run us run k) M n Q X.
Proof.
  intros A us run k M n Q X All. unfold pure. apply wp_begun.
  destruct (started_state us M n) as (j & -> & Le).
  eapply wp_pure; [exact (All j Le) | |]; intros m x Ge Good;
    exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le Ge) Good)).
Qed.

Theorem machine_arranged : forall A E us (k : list rv -> exec A) s, free false us = true ->
  exists order run, arranged A us order run /\
    forall d, among E false us k d s = run k d (State (memory s) (S (next s))).
Proof.
  intros A E us k s F. destruct (chosen_arranged A (turn E (next s)) us) as (order & run & P & C).
  exists order, run. split; [exact P|]. intros d. unfold among. rewrite F. cbv beta iota. apply C.
Qed.

(* The platform E, choosing as t does. *)
Definition turning (E : platform) (t : nat -> nat) : platform :=
  {| object_size := object_size E; object_alignment := object_alignment E; row_size := row_size E;
     row_alignment := row_alignment E; shared_size := shared_size E; shared_alignment := shared_alignment E;
     max_size := max_size E; text_limit := text_limit E; inline_text := inline_text E; spare := spare E;
     grown := grown E; buffer := buffer E; refuses := refuses E; turn := t;
     object_positive := object_positive E; object_aligned := object_aligned E; object_multiple := object_multiple E;
     row_positive := row_positive E; row_aligned := row_aligned E; row_holds := row_holds E;
     shared_positive := shared_positive E; shared_aligned := shared_aligned E; object_bounded := object_bounded E;
     max_size_bytes := max_size_bytes E; max_size_distance := max_size_distance E;
     max_size_largest := max_size_largest E; text_limit_bytes := text_limit_bytes E;
     inline_text_fits := inline_text_fits E; spare_natural := spare_natural E |}.

Theorem arranged_machine : forall A us order run, arranged A us order run -> free false us = true ->
  forall n, exists E, forall (k : list rv -> exec A) d M, among E false us k d (State M n) = run k d (State M (S n)).
Proof.
  intros A us order run P F n. destruct (arranged_chosen A us order run P) as [code C].
  exists (turning plain_platform (fun _ => code)). intros k d M. unfold among. rewrite F. cbv beta iota. apply C.
Qed.

(* The operands of a group without moves are an arranged run, from the state
   the machine begins them in. *)
Theorem operands_arranged : forall A E us (k : list rv -> exec A) s, all_spent us = [] ->
  exists order run, arranged A us order run /\ forall d, operands E false us k d s = run k d (begun us s).
Proof.
  intros A E us k s Free. unfold operands, begun. destruct (interfere us).
  - destruct (machine_arranged A E us (spread us k) s (proj2 (free_unspent us) Free)) as (order & run & P & C).
    exists order, run. split; [exact P|]. intros d. cbv beta iota. rewrite C.
    apply (arranged_lengths _ _ _ _ P). intros rs t L. rewrite (spread_applies _ _ _ _ (eq_sym L)). reflexivity.
  - exists us, (in_turn false us). split; [apply source_order | intros d; reflexivity].
Qed.
