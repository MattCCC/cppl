(* Container growth, iteration, loops and recursive calls. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxAllocationAgreement NativeCxxAllocationLibrary.
From CppL Require NativeCxxSortedMerge.
Import ListNotations.
Local Open Scope exec_scope.

Set Default Proof Using "Type".
Section Library.
Variables E F : platform.
Variable d : nat.
Variable layout : sym -> option (list (sym * rty * option value)).

Lemma agree_append : forall p row row', (forall t, agrees d (row t) (row' t)) -> agrees d (append E p row) (append F p row').
Proof. intros p row row' R. unfold append. pair_up; apply R. Qed.
Lemma agree_call_method : forall m r rs, agrees d (call_method E layout m r rs) (call_method F layout m r rs).
Proof.
  intros m r rs. unfold call_method. destruct m; destruct rs as [|a [|b [|c rs]]]; pair_up;
    try (apply agree_located; intros); try (apply agree_append; intros); pair_up.
Qed.
Hint Resolve agree_call_method : pairs.
Lemma agree_to_string : forall v, agrees d (to_string E v) (to_string F v).
Proof. intros. unfold to_string. pair_up. Qed.
Hint Resolve agree_to_string : pairs.
Lemma agree_make_unique : forall t r, agrees d (make_unique E layout t r) (make_unique F layout t r).
Proof. intros. unfold make_unique. pair_up. Qed.
Hint Resolve agree_make_unique : pairs.
Lemma agree_merged : forall less less' p q fuel i j xs ys, (forall a b, agrees d (less a b) (less' a b)) ->
  agrees d (merged fuel less p q i j xs ys) (merged fuel less' p q i j xs ys).
Proof.
  intros less less' p q fuel i j xs ys L. revert i j xs ys. induction fuel as [|fuel IH]; intros i j xs ys; cbn [merged]; [pair_up|].
  destruct xs as [|x xs]; [pair_up|]. destruct ys as [|y ys]; [pair_up|].
  do 2 (apply agree_chain; [apply same_execution | intros]). apply agree_chain; [apply L|].
  intros []; (apply agree_chain; [apply IH | pair_up]).
Qed.
Lemma agree_push_all : forall p xs, agrees d (push_all E p xs) (push_all F p xs).
Proof.
  intros p xs. induction xs as [|x xs IH]; cbn [push_all]; [pair_up|]. apply agree_chain; [apply agree_append; intros; pair_up | intros _; exact IH].
Qed.
Hint Resolve agree_push_all : pairs.
(* The test of a merge returns nothing but the state it was given, so two
   tests that both return agree, whatever their comparisons are. *)
Lemma agree_sorted_range : forall less less' p n, agrees d (sorted_range less p n) (sorted_range less' p n).
Proof.
  intros less less' p n s.
  destruct (sorted_range less p n d s) as [o|] eqn:A; [|right; left; exact I].
  destruct (sorted_range less' p n d s) as [o'|] eqn:B; [|right; right; exact I].
  destruct (NativeCxxSortedMerge.sorted_range_leaves _ _ _ _ _ _ A) as [->|[->| ->]]; [|right; left; exact I..].
  destruct (NativeCxxSortedMerge.sorted_range_leaves _ _ _ _ _ _ B) as [->|[->| ->]]; [left; reflexivity | right; right; exact I..].
Qed.
Hint Resolve agree_sorted_range : pairs.
Lemma agree_merge : forall less less' a b out, (forall a b, agrees d (less a b) (less' a b)) ->
  agrees d (merge E less a b out) (merge F less' a b out).
Proof. intros less less' a b out L. unfold merge. pair_up. apply agree_merged, L. Qed.

(* Control. *)
Lemma agree_diverge : forall A (m : exec A), agrees d diverge m.
Proof. intros A m s. right; left. exact I. Qed.
Lemma agree_then : forall m m' k k', agrees d m m' -> agrees d k k' -> agrees d (then_ m k) (then_ m' k').
Proof. intros m m' k k' H K. unfold then_. apply agree_chain; [exact H|]. pair_up. Qed.
Lemma agree_turns : forall turns turns' c c' b b' t t', turns <= turns' -> agrees d c c' -> agrees d b b' -> agrees d t t' ->
  agrees d (repeat_at turns c b t) (repeat_at turns' c' b' t').
Proof.
  induction turns as [|turns IH]; intros [|turns'] c c' b b' t t' L C B T; cbn [repeat_at]; try lia; try apply agree_diverge.
  apply agree_chain; [exact C|]. intros []; [|pair_up]. apply agree_chain; [exact B|].
  intros []; try solve [pair_up]; (apply agree_chain; [exact T | intros _; apply IH; auto; lia]).
Qed.
Lemma agree_repeat : forall c c' b b' t t', agrees d c c' -> agrees d b b' -> agrees d t t' -> agrees d (repeat c b t) (repeat c' b' t').
Proof. intros c c' b b' t t' C B T s. exact (agree_turns d d c c' b b' t t' (le_n d) C B T s). Qed.
Lemma agree_unrolled : forall (run run' : (list rv -> exec rv) -> list rv -> exec rv) n n' args, n <= n' ->
  (forall self self', (forall args, agrees d (self args) (self' args)) -> forall args, agrees d (run self args) (run' self' args)) ->
  agrees d (unrolled n run args) (unrolled n' run' args).
Proof.
  intros run run' n n' args L R. revert n' args L. induction n as [|n IH]; intros [|n'] args L; cbn [unrolled]; try lia; try apply agree_diverge.
  apply R. intros bs. apply IH. lia.
Qed.
Lemma agree_recursive : forall (run run' : (list rv -> exec rv) -> list rv -> exec rv) args,
  (forall self self', (forall args, agrees d (self args) (self' args)) -> forall args, agrees d (run self args) (run' self' args)) ->
  agrees d (recursive run args) (recursive run' args).
Proof. intros run run' args R s. exact (agree_unrolled run run' d d args (le_n d) R s). Qed.
Lemma agree_for_each : forall ps b b', (forall p, agrees d (b p) (b' p)) -> agrees d (for_each ps b) (for_each ps b').
Proof.
  intros ps b b' B. induction ps as [|p ps IH]; cbn [for_each]; [pair_up|]. apply agree_chain; [apply B|]. pair_up.
Qed.
Lemma agree_groups : forall gs gs', Forall2 (agrees d) gs gs' -> agrees d (run_groups gs) (run_groups gs').
Proof. intros gs gs' H. induction H; cbn [run_groups]; [pair_up|]. apply agree_chain; [assumption|]. pair_up. Qed.
Definition same_groups (gs gs' : list (list (option value) * exec control)) : Prop :=
  Forall2 (fun g g' => fst g = fst g' /\ agrees d (snd g) (snd g')) gs gs'.
Lemma same_bodies : forall gs gs', same_groups gs gs' -> Forall2 (agrees d) (map snd gs) (map snd gs').
Proof. intros gs gs' H. induction H as [|g g' gs gs' [_ H1] H2 IH]; cbn [map]; constructor; assumption. Qed.
Lemma agree_switch : forall v gs gs', same_groups gs gs' -> agrees d (switch v gs) (switch v gs').
Proof.
  intros v gs gs' H. unfold switch.
  assert (D : Forall2 (agrees d) (select_default gs) (select_default gs')).
  { induction H as [|[ls g] [ls' g'] gs gs' [E1 E2] H2 IH]; cbn [select_default fst snd] in *; [constructor|]. subst ls'.
    destruct (existsb _ ls); [constructor; [exact E2 | apply same_bodies, H2] | exact IH]. }
  assert (Sel : match select v gs, select v gs' with Some a, Some b => Forall2 (agrees d) a b | None, None => True | _, _ => False end).
  { clear D. induction H as [|[ls g] [ls' g'] gs gs' [E1 E2] H2 IH]; cbn [select fst snd] in *; [exact I|]. subst ls'.
    destruct (existsb _ ls); [constructor; [exact E2 | apply same_bodies, H2] | exact IH]. }
  destruct (select v gs), (select v gs'); try contradiction; apply agree_groups; assumption.
Qed.

End Library.

#[export] Hint Resolve agree_call_method agree_to_string agree_make_unique agree_push_all : pairs.
