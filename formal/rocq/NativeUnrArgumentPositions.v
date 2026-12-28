(* A contract follows its argument even when another operand runs first.
   Record the original position, including through the accumulator used
   for an arbitrary evaluation order. The command predicate may inspect
   every choice and every exceptional exit of an individual operand. *)
From Stdlib Require Import List Arith Bool Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxOperands
  NativeCxxOrder NativeUnrTarget NativeUnrMachine.
From CppL Require NativeUnrLibrary NativeUnrProgram NativeUnrSource NativeUnrMarks.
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

(* When a direct call has parameter initialization inside its operands,
   retain the original index through both the conversion and the call.
   There may be fewer modes than operands in an unresolved signature. *)
Definition passing layout marks code modes i r (h : rv -> command) :=
  match modes with
  | Some ms =>
    match nth_error ms i with
    | Some m => NativeUnrSource.on_hand layout
        (match code with Some n => NativeUnrMarks.spanning marks n i | None => None end) m r h
    | None => h r
    end
  | None => h r
  end.

Lemma prepared_position : forall la marks code ms us i,
  let ws := NativeUnrSource.machine_prepared la marks code i ms us in
  List.length ws = List.length us /\
  forall d w, nth_error ws d = Some w ->
    exists u, nth_error us d = Some u /\
      forall k, L.act w k = L.act u (fun r =>
        match nth_error ms d with
        | Some m => NativeUnrSource.on_hand la
            (match code with Some n => NativeUnrMarks.spanning marks n (i+d) | None => None end) m r k
        | None => k r
        end).
Proof.
  intros la marks code ms. induction ms as [|m ms IH]; intros [|u us] i ws;
    unfold ws; cbn [NativeUnrSource.machine_prepared List.length].
  - split; [reflexivity|intros [] w; discriminate].
  - split; [reflexivity|]. intros d w At. exists w. split; [exact At|intros; destruct d; reflexivity].
  - split; [reflexivity|intros [] w; discriminate].
  - destruct (IH us (S i)) as [Len Each]. split; [now rewrite Len|].
    intros [|d] w At.
    + injection At as <-. exists u. split; [reflexivity|]. rewrite Nat.add_0_r. reflexivity.
    + destruct (Each d w At) as (v & Source & Act). exists v. split; [exact Source|].
      rewrite Nat.add_succ_r. exact Act.
Qed.

Theorem unit_positions : forall A layout marks code modes us (k : list rv -> L.prog A) ret,
  P (Stuck Control) -> (forall f, (forall n, P (f n)) -> P (Choose f)) ->
  (forall f, (forall n, P (f n)) -> P (Arrange f)) ->
  (forall i u, nth_error us i = Some u ->
    forall h, (forall v, R i v -> P (h v)) ->
    P (L.act u (fun r => passing layout marks code modes i r h))) ->
  (forall rs, List.length rs = List.length us -> positions 0 rs -> P (k rs ret)) ->
  P (NativeUnrSource.parameter_units layout marks code modes us k ret).
Proof.
  intros A la marks code [ms|] us k ret Fail ChooseAt ArrangeAt Each Done.
  2: { apply operand_positions; try assumption. intros i u At.
       apply indexed_in in At as [_ At]. rewrite Nat.sub_0_r in At. exact (Each _ _ At). }
  cbn [NativeUnrSource.parameter_units].
  pose proof (prepared_position la marks code ms us 0) as [Len Convert].
  set (ws := NativeUnrSource.machine_prepared la marks code 0 ms us) in *.
  assert (Check : checked_positions (indexed 0 ws)).
  { intros i w At. apply indexed_in in At as [_ At]. rewrite Nat.sub_0_r in At.
    destruct (Convert _ _ At) as (u & Source & Act). intros h Next. rewrite Act.
    apply (Each i u Source h Next). }
  rewrite <- Len in Done. destruct (L.interfere ws).
  - apply ChooseAt. intro. apply any_positions; assumption.
  - exact (turn_positions _ _ 0 _ _ Check Done).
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

Lemma kept_roles : forall skip still one es,
  List.length (Text.roles_in skip still one es) = List.length es ->
  filter (fun e => negb (skip e)) es = es.
Proof.
  intros skip still one es. induction es as [|e es IH]; [reflexivity|].
  cbn [Text.roles_in List.length filter]. destruct (skip e).
  - intro Eq. pose proof (roles_bound skip still one es) as Bound.
    rewrite Eq in Bound. exact (False_rect _ (Nat.nle_succ_diag_l _ Bound)).
  - intro Eq. injection Eq as E. cbn [negb]. now rewrite (IH E).
Qed.

Lemma roles_filter : forall skip still one es,
  Text.roles_in skip still one es =
  map (fun e => Text.operand_of e (still e) (one e)) (filter (fun e => negb (skip e)) es).
Proof.
  intros skip still one es. induction es as [|e es IH]; [reflexivity|].
  cbn [Text.roles_in filter]. destruct (skip e); cbn [negb map]; now rewrite IH.
Qed.

Theorem argument_position : forall la marks code modes A (P : command -> Prop) pos (Q : rv -> Prop)
   skip still one es (k : list rv -> L.prog A) ret,
  P (Stuck Control) -> (forall f, (forall n, P (f n)) -> P (Choose f)) ->
  (forall f, (forall n, P (f n)) -> P (Arrange f)) ->
  (List.length (Text.roles_in skip still one es) = List.length es ->
     forall r h, passing la marks code modes pos r h = h r) ->
  (forall i e, nth_error (filter (fun x => negb (skip x)) es) i = Some e ->
    forall h, (forall v, P (h v)) -> P (one e (fun r => passing la marks code modes i r h))) ->
  (forall e, nth_error es pos = Some e -> forall h, (forall v, Q v -> P (h v)) -> P (one e h)) ->
  (forall rs, List.length rs <= List.length es ->
    (List.length rs = List.length es -> forall v, nth_error rs pos = Some v -> Q v) ->
    P (k rs ret)) ->
  P (Text.parameter_units la marks code modes (Text.roles_in skip still one es) k ret).
Proof.
  intros * Fail Pick Perm Kept Others Here Done.
  set (us := Text.roles_in skip still one es).
  apply (unit_positions (fun i r => List.length us = List.length es -> selected pos Q i r)
    P _ la marks code modes us k ret Fail Pick Perm).
  - intros i u At h Next. unfold us in At. rewrite roles_filter,nth_error_map in At.
    destruct (nth_error _ i) as [e|] eqn:E; [|discriminate At]. injection At as <-.
    destruct (Nat.eq_dec (List.length us) (List.length es)) as [Same|Short].
    + destruct (Nat.eq_dec i pos) as [->|Other].
      * rewrite (kept_roles _ _ _ _ Same) in E. apply (Here e E).
        intros v Good. rewrite (Kept Same). apply Next. intros _ _. exact Good.
      * apply (Others i e E). intro. apply Next. intros _ Eq. contradiction.
    + apply (Others i e E). intro. apply Next. intro Eq. contradiction.
  - intros rs Len All. apply Done; [rewrite Len; apply roles_bound|].
    rewrite Len. intros Same v At. exact (at_position _ _ _ _ _ All At Same eq_refl).
Qed.

Theorem source_unit_position : forall la marks code modes A (P : command -> Prop) pos (Q : rv -> Prop)
   skip still one es (k : list rv -> L.prog A) ret,
  P (Stuck Control) -> (forall f, (forall n, P (f n)) -> P (Choose f)) ->
  (forall f, (forall n, P (f n)) -> P (Arrange f)) ->
  (forall i r h, (forall v, P (h v)) -> P (passing la marks code modes i r h)) ->
  (List.length (Text.roles_in skip still one es) = List.length es ->
     forall r h, passing la marks code modes pos r h = h r) ->
  (forall e, In e es -> forall h, (forall v, P (h v)) -> P (one e h)) ->
  (forall e, nth_error es pos = Some e -> forall h, (forall v, Q v -> P (h v)) -> P (one e h)) ->
  (forall rs, List.length rs <= List.length es ->
    (List.length rs = List.length es -> forall v, nth_error rs pos = Some v -> Q v) ->
    P (k rs ret)) ->
  P (Text.parameter_units la marks code modes (Text.roles_in skip still one es) k ret).
Proof.
  intros * Fail Pick Perm Pass Kept Others Here Done.
  apply (argument_position _ _ _ _ _ P pos Q _ _ _ _ _ _ Fail Pick Perm Kept); [|exact Here|exact Done].
  intros i e At h Next. apply nth_error_In,filter_In in At as [InArgs _].
  apply (Others _ InArgs). intro r. exact (Pass i r h Next).
Qed.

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
  intros * Fail Pick Perm.
  apply (source_unit_position (fun _ => None)
    (NativeUnrMarks.Marks BinNums.xH [] [] [] []) None None _ P pos Q
    skip still one es k ret Fail Pick Perm); [intros i r h Next; exact (Next r)|reflexivity].
Qed.
