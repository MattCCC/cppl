(* A contract follows its argument even when another operand runs first.
   Record the original position, including through the accumulator used
   for an arbitrary evaluation order. The command predicate may inspect
   every choice and every exceptional exit of an individual operand. *)
From Stdlib Require Import List Arith Bool Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxOperands
  NativeCxxOrder NativeUnrTarget NativeUnrMachine.
From CppL Require NativeUnrLibrary NativeUnrProgram NativeUnrSource.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.

Section Positions.
Variable R : nat -> rv -> Prop.

Fixpoint positions i rs :=
  match rs with
  | [] => True
  | r :: rest => R i r /\ positions (S i) rest
  end.

Definition recorded (got : list (nat * rv)) :=
  forall i r, In (i,r) got -> R i r.

Lemma found_at : forall got i r, recorded got -> found i got = Some r -> R i r.
Proof.
  induction got as [|[j v] got IH]; intros i r All F; [discriminate|].
  cbn [found] in F. destruct (Nat.eqb_spec i j) as [->|].
  - injection F as <-. apply All. now left.
  - exact (IH _ _ (fun k x H => All k x (or_intror H)) F).
Qed.

Lemma gathered_at : forall m i got rs, recorded got -> gathered m i got = Some rs ->
  positions i rs.
Proof.
  induction m as [|m IH]; intros i got rs All Get; cbn [gathered] in Get.
  - injection Get as <-. exact I.
  - destruct (found i got) as [r|] eqn:F; [|discriminate].
    destruct (gathered _ _ _) as [xs|] eqn:G; [|discriminate].
    injection Get as <-. exact (conj (found_at _ _ _ All F) (IH _ _ _ All G)).
Qed.

Variable P : command -> Prop.

Definition delivers i (u : L.operand) :=
  forall k : rv -> command, (forall v, R i v -> P (k v)) -> P (L.act u k).
Definition checked_positions (us : list (nat * L.operand)) :=
  forall i u, In (i,u) us -> delivers i u.

Lemma turn_positions : forall A us i (k : list rv -> L.prog A) ret,
  checked_positions (indexed i us) ->
  (forall rs, List.length rs = List.length us -> positions i rs -> P (k rs ret)) -> P (L.in_turn us k ret).
Proof.
  intros A us. induction us as [|u us IH]; intros i k ret Check Done.
  - exact (Done [] eq_refl I).
  - cbn [L.in_turn]. apply (Check i u (or_introl eq_refl)). intros v Good.
    apply (IH (S i)); [exact (fun j a H => Check j a (or_intror H))|].
    intros vs Len Rest. exact (Done (v :: vs) (f_equal S Len) (conj Good Rest)).
Qed.

Lemma each_position : forall A us got (k : list (nat * rv) -> L.prog A) ret,
  checked_positions us -> recorded got ->
  (forall out, recorded out -> P (k out ret)) -> P (L.each us got k ret).
Proof.
  intros A us. induction us as [|[i u] us IH]; intros got k ret Check Prev Done.
  - exact (Done _ Prev).
  - cbn [L.each]. apply (Check i u (or_introl eq_refl)). intros v Good.
    apply IH; [exact (fun j a H => Check j a (or_intror H))| |exact Done].
    intros j a [E|H]; [injection E as <- <-; exact Good|exact (Prev _ _ H)].
Qed.

Lemma any_positions : forall A code us (k : list rv -> L.prog A) ret,
  P (Stuck Control) -> checked_positions (indexed 0 us) ->
  (forall rs, List.length rs = List.length us -> positions 0 rs -> P (k rs ret)) -> P (L.in_any_order code us k ret).
Proof.
  intros * Fail Check Done. unfold L.in_any_order.
  apply each_position; [|intros i v []|].
  - intros i u InU. apply Check.
    exact (Permutation_in _ (ordered_perm _ _ _ _ (indexed_length _ _ _)) InU).
  - intros out All. destruct (gathered _ _ _) as [rs|] eqn:G.
    + exact (Done _ (NativeUnrProgram.gathered_length _ _ _ _ G) (gathered_at _ _ _ _ All G)).
    + exact Fail.
Qed.

Theorem operand_positions : forall A braced us (k : list rv -> L.prog A) ret,
  P (Stuck Control) -> (forall f, (forall n, P (f n)) -> P (Choose f)) ->
  (forall f, (forall n, P (f n)) -> P (Arrange f)) ->
  checked_positions (indexed 0 us) ->
  (forall rs, List.length rs = List.length us -> positions 0 rs -> P (k rs ret)) -> P (L.operands braced us k ret).
Proof.
  intros * Fail Pick Perm Check Done. unfold L.operands.
  destruct (_ && _); [|exact (turn_positions _ _ _ _ _ Check Done)].
  destruct (existsb _ _).
  - destruct (Nat.leb _ _); [|exact (turn_positions _ _ _ _ _ Check Done)].
    apply Perm. intro. apply any_positions; assumption.
  - apply Pick. intro. apply any_positions; assumption.
Qed.
End Positions.

Lemma at_position : forall R rs i j r, positions R i rs ->
  nth_error rs j = Some r -> R (i + j) r.
Proof.
  intros R rs. induction rs as [|v rs IH]; intros i [|j] r H N; try discriminate.
  - injection N as <-. rewrite Nat.add_0_r. exact (proj1 H).
  - rewrite Nat.add_succ_r. exact (IH (S i) j r (proj2 H) N).
Qed.

(* If a call has as many operands as source expressions, no self
   argument of a recursive lambda could have been dropped. *)
Module Text := NativeUnrSource.

Lemma roles_bound : forall skip still one es,
  List.length (Text.roles_in skip still one es) <= List.length es.
Proof.
  intros skip still one es. induction es as [|e es IH]; [reflexivity|].
  cbn [Text.roles_in List.length]. destruct (skip e).
  - exact (Nat.le_trans _ _ _ IH (Nat.le_succ_diag_r _)).
  - exact (proj1 (Nat.succ_le_mono _ _) IH).
Qed.

Lemma roles_exact : forall skip still one es,
  List.length (Text.roles_in skip still one es) = List.length es ->
  Text.roles_in skip still one es = map (fun e => Text.operand_of e (still e) (one e)) es.
Proof.
  intros skip still one es. induction es as [|e es IH]; [reflexivity|].
  cbn [Text.roles_in List.length map]. destruct (skip e).
  - intro Eq. pose proof (roles_bound skip still one es) as Bound.
    rewrite Eq in Bound. exact (False_rect _ (Nat.nle_succ_diag_l _ Bound)).
  - intro Eq. injection Eq as E. now rewrite (IH E).
Qed.

Definition selected (pos : nat) (Q : rv -> Prop) i v := i = pos -> Q v.

Theorem source_position : forall A (P : command -> Prop) pos (Q : rv -> Prop)
   skip still one es (k : list rv -> L.prog A) ret,
  P (Stuck Control) -> (forall f, (forall n, P (f n)) -> P (Choose f)) ->
  (forall f, (forall n, P (f n)) -> P (Arrange f)) ->
  (forall e, In e es -> forall h, (forall v, P (h v)) -> P (one e h)) ->
  (forall e, nth_error es pos = Some e -> forall h, (forall v, Q v -> P (h v)) -> P (one e h)) ->
  (forall rs, List.length rs <= List.length es ->
    (List.length rs = List.length es -> forall v, nth_error rs pos = Some v -> Q v) ->
    P (k rs ret)) ->
  P (L.operands false (Text.roles_in skip still one es) k ret).
Proof.
  intros * Fail Pick Perm Others Here Done.
  set (us := Text.roles_in skip still one es).
  destruct (Nat.eq_dec (List.length us) (List.length es)) as [Same|Short].
  - pose proof (roles_exact _ _ _ _ Same) as Exact.
    apply (operand_positions (selected pos Q) P _ _ _ _ _ Fail Pick Perm).
    + intros i u Mem. apply indexed_in in Mem as [_ Index]. rewrite Nat.sub_0_r in Index.
      unfold us in Index. rewrite Exact, nth_error_map in Index.
      destruct (nth_error es i) as [e|] eqn:E; [|discriminate].
      injection Index as <-. intros h Next. destruct (Nat.eq_dec i pos) as [->|Other].
      * apply (Here e E h). intros v Good. apply Next. now intros _.
      * apply (Others e (nth_error_In _ _ E) h). intro. apply Next.
        intros Eq. contradiction.
    + intros rs Len All. apply Done; [rewrite Len, Same; reflexivity|].
      intros _ v At. exact (at_position _ _ _ _ _ All At eq_refl).
  - apply (operand_positions (fun _ _ => True) P _ _ _ _ _ Fail Pick Perm).
    + intros i u Mem h Next.
      apply indexed_in in Mem as [_ Index]. pose proof (nth_error_In _ _ Index) as Has.
      assert (Source : exists e, In e es /\ u = Text.operand_of e (still e) (one e)).
      { unfold us in Has. clear -Has. induction es as [|e es IH]; [contradiction|].
        cbn [Text.roles_in] in Has. destruct (skip e).
        - destruct (IH Has) as (x & InX & E). exists x. split; [now right|exact E].
        - destruct Has as [<-|Has]; [exists e; split; [now left|reflexivity]|].
          destruct (IH Has) as (x & InX & E). exists x. split; [now right|exact E]. }
      destruct Source as (e & InE & ->). apply (Others e InE h). intro. apply Next. exact I.
    + intros rs Len _. apply Done; [rewrite Len; apply roles_bound|].
      rewrite Len. intro Same. contradiction.
Qed.
