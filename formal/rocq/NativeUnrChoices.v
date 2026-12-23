(* What a platform decides need not be decided before a run. Orders of operands
   and answers of the allocator may be chosen as the run comes to them, freely
   each time: some platform chooses all of them in advance, since every question
   is asked at a time of its own. So starts on all platforms leave out no run in
   which something else is chosen on the way. The same holds of the picks, the
   orders the platform is not asked for: some sequence names those of a run
   beforehand (NativeUnrMachine.runs_drawn), so that free_drawn has the three
   kinds of choice chosen on the way. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeUnrMachine.
Import ListNotations.
Local Open Scope nat_scope.

(* E with its ABI and its library, but other orders and another allocator. *)
Definition answering (E : platform) (t : nat -> nat) (r : nat -> nat -> request -> bool) : platform :=
  {| object_size := object_size E; object_alignment := object_alignment E; row_size := row_size E;
     row_alignment := row_alignment E; shared_size := shared_size E; shared_alignment := shared_alignment E;
     max_size := max_size E; text_limit := text_limit E; inline_text := inline_text E; spare := spare E;
     grown := grown E; buffer := buffer E; refuses := r; turn := t;
     object_positive := object_positive E; object_aligned := object_aligned E; object_multiple := object_multiple E;
     row_positive := row_positive E; row_aligned := row_aligned E; row_holds := row_holds E;
     shared_positive := shared_positive E; shared_aligned := shared_aligned E; object_bounded := object_bounded E;
     max_size_bytes := max_size_bytes E; max_size_distance := max_size_distance E;
     max_size_largest := max_size_largest E; text_limit_bytes := text_limit_bytes E;
     inline_text_fits := inline_text_fits E; spare_natural := spare_natural E |}.

Section Choices.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Local Abbreviation step_on := (fun t r => step (answering E t r) enter open).
Local Abbreviation runs_on := (fun t r => runs (answering E t r) enter open).

(* The time of a question. *)
Definition clock (x : config) : nat := match x with Running _ _ s | Unwound _ _ s => next s | Stopped _ => 0 end.
Definition ended (x : config) : Prop := match x with Stopped _ => True | _ => False end.

Lemma answers_local : forall t r t' r' ds n i, r' n = r n ->
  serve (answering E t' r') n i ds = serve (answering E t r) n i ds.
Proof.
  intros t r t' r' ds n i H. revert i. induction ds as [|d ds IH]; intros i; [reflexivity|]. cbn [serve].
  change (demand_of (answering E t' r') n d) with (demand_of (answering E t r) n d).
  destruct (demand_of (answering E t r) n d); [reflexivity | apply IH|]. rewrite IH.
  change (refuses (answering E t' r')) with r'. change (refuses (answering E t r)) with r. rewrite H. reflexivity.
Qed.
Lemma release_clock : forall a s t, release a s = Some t -> next t = next s.
Proof. intros a [[|[b c] M] n] t H; cbn in H; [discriminate|]. destruct (Nat.eqb a b); [injection H as <-; reflexivity | discriminate]. Qed.

(* A question moves the clock on by one; any other step leaves it, and is the
   same step on every platform. *)
Lemma clock_moves : forall t r pick x e y, step_on t r pick x = Some (e, y) ->
  ((ended y \/ clock y = clock x) /\ forall t' r', step_on t' r' pick x = Some (e, y)) \/
  (clock y = S (clock x) /\ ~ ended y /\
   forall t' r', t' (clock x) = t (clock x) -> r' (clock x) = r (clock x) -> step_on t' r' pick x = Some (e, y)).
Proof.
  intros t r pick x e y H. pose proof H as Same.
  Ltac unasked Same := left; split; [first [left; exact I | right; reflexivity] | intros t' r'; exact Same].
  destruct x as [c K s|e0 K s|o]; cbn [step] in H; [| |discriminate].
  - destruct c; cbn [perform] in H; try solve [injection H as <- <-; unasked Same].
    + destruct (fetch (memory s) p) as [[]|]; injection H as <- <-; unasked Same.
    + destruct (fetch (memory s) p); injection H as <- <-; unasked Same.
    + destruct (assign structural (memory s) p v); injection H as <- <-; unasked Same.
    + destruct (lookup (root p) (memory s)) as [c|]; [destruct (current p c)|]; injection H as <- <-; unasked Same.
    + destruct (lookup (root p) (memory s)) as [c|]; [destruct (current p c)|]; injection H as <- <-; unasked Same.
    + right. injection H as <- <-. split; [destruct (serve (answering E t r) (next s) 0 ds); reflexivity|].
      split; [destruct (serve (answering E t r) (next s) 0 ds); intros []|]. intros t' r' _ R.
      cbn [step perform]. rewrite (answers_local t r t' r' ds (next s) 0 R). reflexivity.
    + right. injection H as <- <-. split; [reflexivity|]. split; [intros []|]. intros t' r' _ _. reflexivity.
    + right. injection H as <- <-. split; [reflexivity|]. split; [intros []|]. intros t' r' T _.
      cbn [step perform clock] in *. change (turn (answering E t' r')) with t'. rewrite T. reflexivity.
    + destruct (heap_same (memory s) M); injection H as <- <-; unasked Same.
    + right. injection H as <- <-. split; [reflexivity|]. split; [intros []|]. intros t' r' _ _. reflexivity.
    + destruct K as [|[]]; try solve [injection H as <- <-; unasked Same].
      destruct (release a s) as [u|] eqn:R; injection H as <- <-; [|unasked Same].
      left. split; [right; exact (release_clock _ _ _ R) | intros t' r'; exact Same].
    + destruct K as [|[]]; injection H as <- <-; unasked Same.
    + destruct K as [|[]]; try solve [injection H as <- <-; unasked Same]. destruct leaving; injection H as <- <-; unasked Same.
    + destruct K as [|[]]; injection H as <- <-; unasked Same.
  - unfold unwind in H. destruct K as [|[a'|h| |last|e'|turns k|k] K]; try solve [injection H as <- <-; unasked Same].
    + destruct (release a' s) as [u|] eqn:R; injection H as <- <-; [|unasked Same].
      left. split; [right; exact (release_clock _ _ _ R) | intros t' r'; exact Same].
    + destruct (h e0); injection H as <- <-; unasked Same.
Qed.

(* A run asks from the time it starts on. *)
Lemma runs_later : forall t r x es z, runs_on t r x es z -> forall t' r',
  (forall n, clock x <= n -> t' n = t n /\ r' n = r n) -> runs_on t' r' x es z.
Proof.
  intros t r x es z R. induction R as [x|pick x e y es z S R IH]; intros t' r' Same; [constructor|].
  destruct (Same (clock x) (le_n _)) as [T A].
  destruct (clock_moves t r pick x e y S) as [[Still Any]|(On & Not & Asked)].
  - eapply Next; [exact (Any t' r')|]. destruct Still as [End|Still].
    + inversion R as [w|pick' w a v rs w' S']; subst; [constructor|]. destruct y; try contradiction. discriminate S'.
    + apply IH. intros n L. apply Same. lia.
  - eapply Next; [exact (Asked t' r' T A)|]. apply IH. intros n L. apply Same. lia.
Qed.

(* Each step of a free run may be one of another platform, and its pick any. *)
Inductive freely : config -> list event -> config -> Prop :=
| Free_end x : freely x [] x
| Free_step t r pick x e y es z : step_on t r pick x = Some (e, y) -> freely y es z -> freely x (e :: es) z.

Theorem free_covered : forall x es z, freely x es z -> exists t r, runs_on t r x es z.
Proof.
  intros x es z F. induction F as [x|t r pick x e y es z S F [t1 [r1 R]]]; [exists (turn E), (refuses E); constructor|].
  destruct (clock_moves t r pick x e y S) as [[_ Any]|(On & _ & Asked)].
  - exists t1, r1. eapply Next; [exact (Any t1 r1) | exact R].
  - exists (fun n => if Nat.eqb n (clock x) then t n else t1 n), (fun n => if Nat.eqb n (clock x) then r n else r1 n).
    eapply Next; [apply Asked; rewrite Nat.eqb_refl; reflexivity|].
    apply (runs_later t1 r1); [exact R|]. intros n L. destruct (Nat.eqb_spec n (clock x)) as [->|]; [lia | split; reflexivity].
Qed.
(* The three kinds of choice at once: a platform and a sequence of picks, of
   which the run is the one run. The sequence may be given up to where the run
   starts. *)
Theorem free_drawn : forall x es z, freely x es z -> forall n before,
  exists t r sigma, (forall i, i < n -> sigma i = before i) /\ drawn (answering E t r) enter open sigma n x es z.
Proof.
  intros x es z F n before. destruct (free_covered x es z F) as (t & r & R).
  destruct (runs_drawn _ _ _ _ _ _ R n before) as (sigma & Same & D). exists t, r, sigma. exact (conj Same D).
Qed.

(* Undefined behaviour is never met in silence. *)
Lemma undefined_step : forall pick x e, step E enter open pick x = Some (e, Stopped Undefined) -> exists op, e = Fault op.
Proof.
  intros pick [c K s|e0 K s|o] e H; cbn [step] in H; [| |discriminate].
  - destruct c; cbn [perform] in H;
      repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      unfold wrong in H; try discriminate H; injection H as <-; eexists; reflexivity.
  - unfold unwind in H. repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      unfold wrong in H; try discriminate H; injection H as <-; eexists; reflexivity.
Qed.
Theorem undefined_faults : forall x es, runs E enter open x es (Stopped Undefined) -> x <> Stopped Undefined ->
  exists before op, es = before ++ [Fault op].
Proof.
  intros x es R. remember (Stopped Undefined) as z eqn:Z. induction R as [x|pick x e y es z S R IH]; intros N; [contradiction|]. subst z.
  inversion R as [w|pick' w a v rs w' S' R']; subst.
  - destruct (undefined_step _ _ _ S) as [op ->]. now exists [], op.
  - destruct (IH eq_refl) as (before & op & E'); [intros ->; discriminate S'|]. rewrite E'. now exists (e :: before), op.
Qed.
End Choices.
