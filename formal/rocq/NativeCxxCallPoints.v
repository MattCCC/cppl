(* The calls in the middle of a run.

   NativeCxxTokens says what a run leaves behind when it ends. The stores on
   which it calls a function on the way have no name in the evaluator. But a
   run is a function of the functions it calls, so a call it makes shows in
   what the run ends in when another answer is given there: `makes_call` below
   is that dependence.

   What is proved of it comes from two runs of one piece of code that call
   different functions. If these answer alike on every store of a set that no
   run leaves, the two runs end alike, and so no run makes a call on a store
   outside the set. One of the two may also halt, that is end without a store:
   nothing in the evaluator goes on after that, so a call of a function that
   halts halts the run. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxTokens.
From CppL Require NativeCxxSortedMerge.
Import ListNotations.
Local Open Scope exec_scope.

Section ImportedTokens.
Context {basis : token_basis}.

(* The ways to end without a store: deeper than the evaluator was told to
   follow, undefined, terminated. *)
Inductive halt : Type := HaltDeep | HaltUndefined | HaltTerminated.
Definition halted {A} (h : halt) : option (outcome state A) :=
  match h with HaltDeep => None | HaltUndefined => Some Undefined | HaltTerminated => Some Terminated end.

(* A set of stores that no run leaves: their tokens lie below the counter, and
   with a store it has every later one, in the sense of NativeCxxTokens, and
   the one with an object more. *)
Record kept_stores (G : state -> Prop) : Prop := {
  kept_under : forall s, G s -> state_under s;
  kept_on : forall s t, G s -> later s t -> G t;
  kept_cell : forall s v, G s -> value_under (next s) v -> G (State ((next s, Cell 0 v) :: memory s) (S (next s)))
}.
(* The largest one. *)
Lemma under_stores : kept_stores state_under.
Proof.
  constructor; [intros s H; exact H | intros s t _ (H & _); exact H|].
  intros s v H V a c L. cbn [memory next lookup] in *. destruct (Nat.eqb a (next s)).
  - injection L as <-. exact (under_mono _ _ _ (le_S _ _ (le_n _)) V).
  - exact (under_mono _ _ _ (le_S _ _ (le_n _)) (H a c L)).
Qed.

Section Runs.
Variable G : state -> Prop.
Hypothesis stores : kept_stores G.
Variables (here : Prop) (h : halt).

(* From every store of the set whose counter is at least n, m ends as m' does,
   or it halts in the given way, and then `here` holds: what is known of the
   place where the function it calls has halted. Of the two runs m is the one
   that is known to keep tokens; m' may do anything where m halts. *)
Definition runs_as {A} (n : nat) (m m' : exec A) : Prop :=
  forall d s, n <= next s -> G s -> m d s = m' d s \/ here /\ m d s = halted h.
(* Every form of the evaluator hands a halt on as it is. *)
Ltac halting := right; split; [assumption | destruct h; reflexivity].

Lemma runs_refl : forall A n (m : exec A), runs_as n m m.
Proof. intros A n m d s _ _. left. reflexivity. Qed.
Lemma runs_weaken : forall A n n' (m m' : exec A), n <= n' -> runs_as n m m' -> runs_as n' m m'.
Proof. intros A n n' m m' L R d s Ls Gs. apply R; [lia | exact Gs]. Qed.
Lemma later_counter : forall s t, later s t -> next s <= next t.
Proof. intros s t (_ & L & _). exact L. Qed.

Lemma runs_chain : forall A B n (U : nat -> A -> Prop) m m' (k k' : A -> exec B),
  keeps_from n U m -> runs_as n m m' -> (forall n' a, n <= n' -> U n' a -> runs_as n' (k a) (k' a)) ->
  runs_as n (chain m k) (chain m' k').
Proof.
  intros A B n U m m' k k' M R K d s L Gs. unfold chain. specialize (M d s).
  destruct (R d s L Gs) as [<- | [H ->]]; [|halting].
  destruct (m d s) as [[t a|t e| |]|]; try (left; reflexivity).
  destruct (M _ L (kept_under _ stores s Gs) eq_refl) as [Lt Ua]. pose proof (later_counter _ _ Lt) as Ls.
  apply (K (next t) a ltac:(lia) Ua); [apply le_n | exact (kept_on _ stores _ _ Gs Lt)].
Qed.
Lemma runs_catching : forall A n (P : nat -> A -> Prop) m m' f f', keeps_from n P m -> runs_as n m m' ->
  (forall e, match f e, f' e with Some k, Some k' => runs_as n k k' | None, None => True | _, _ => False end) ->
  runs_as n (catching m f) (catching m' f').
Proof.
  intros A n P m m' f f' M R K d s L Gs. unfold catching. specialize (M d s).
  destruct (R d s L Gs) as [<- | [H ->]]; [|halting].
  destruct (m d s) as [[t a|t e| |]|]; try (left; reflexivity).
  pose proof (M _ L (kept_under _ stores s Gs) eq_refl) as Lt. pose proof (later_counter _ _ Lt) as Ls.
  specialize (K e). destruct (f e) as [k|], (f' e) as [k'|]; try contradiction; [|left; reflexivity].
  apply K; [lia | exact (kept_on _ stores _ _ Gs Lt)].
Qed.
Lemma runs_quiet : forall A n (m m' : exec A), runs_as n m m' -> runs_as n (quiet m) (quiet m').
Proof.
  intros A n m m' R d s L Gs. unfold quiet. destruct (R d s L Gs) as [<- | [H ->]]; [left; reflexivity | halting].
Qed.
Lemma runs_cell : forall A n v (k k' : place -> exec A), value_under n v -> (forall p, runs_as n (k p) (k' p)) ->
  runs_as n (with_cell v k) (with_cell v k').
Proof.
  intros A n v k k' V K d s L Gs. unfold with_cell.
  destruct (K (at_cell (next s)) d (State ((next s, Cell 0 v) :: memory s) (S (next s)))) as [<- | [H ->]].
  - cbn [next]. lia.
  - apply (kept_cell _ stores); [exact Gs | exact (under_mono _ _ _ L V)].
  - left. reflexivity.
  - halting.
Qed.
Lemma runs_destroying : forall A n (P : nat -> A -> Prop) last last' m m', keeps_from n P m -> runs_as n last last' ->
  runs_as n m m' -> runs_as n (destroying last m) (destroying last' m').
Proof.
  intros A n P last last' m m' M D R d s L Gs. unfold destroying. specialize (M d s).
  destruct (R d s L Gs) as [<- | [H ->]]; [|halting].
  destruct (m d s) as [[t a|t e| |]|]; try (left; reflexivity).
  - destruct (M _ L (kept_under _ stores s Gs) eq_refl) as [Lt _]. pose proof (later_counter _ _ Lt) as Ls.
    destruct (D d t ltac:(lia) (kept_on _ stores _ _ Gs Lt)) as [<- | [H ->]]; [left; reflexivity | halting].
  - pose proof (M _ L (kept_under _ stores s Gs) eq_refl) as Lt. pose proof (later_counter _ _ Lt) as Ls.
    destruct (D d t ltac:(lia) (kept_on _ stores _ _ Gs Lt)) as [<- | [H ->]]; [left; reflexivity | halting].
Qed.

(* The parts of two runs of one shape. What does not call is one term on both
   sides, and what ran before is known to keep tokens. *)
Ltac bind_runs :=
  lazymatch goal with |- runs_as ?n (@chain ?A ?B ?m ?k) (@chain _ _ ?m' ?k') =>
    let U := pred_of A in
    apply (runs_chain A B n U m m' k k');
    [ | | let n' := fresh "n" in let a := fresh "a" in let L := fresh "L" in let H := fresh "H" in intros n' a L H; lift L ]
  end.
Ltac alike_step :=
  lazymatch goal with
  | |- forall _, _ => intro
  | |- runs_as _ ?m ?m => apply runs_refl
  | |- runs_as _ (chain _ _) (chain _ _) => bind_runs
  | |- runs_as _ (with_cell _ _) (with_cell _ _) => apply runs_cell
  | |- runs_as _ (let _ := _ in _) _ => cbv zeta
  | |- runs_as _ (match ?x with _ => _ end) (match ?x with _ => _ end) => destruct_x x
  | |- keeps_from _ _ _ => solve [keep]
  | |- value_under _ _ => solve [under_tac]
  end.
Ltac alike := repeat (cbv beta iota zeta; unpack; first [assumption | alike_step]).

Lemma runs_located : forall A n r (k k' : place -> exec A), rv_under n r -> (forall p, runs_as n (k p) (k' p)) ->
  runs_as n (located r k) (located r k').
Proof. intros A n r k k' H K. unfold located. destruct r as [v|p|p]; [apply runs_cell; [exact H | exact K] | apply K | apply K]. Qed.
Lemma runs_spanned : forall A n r (k k' : rv -> exec A), rv_under n r -> (forall q, rv_under n q -> runs_as n (k q) (k' q)) ->
  runs_as n (spanned r k) (spanned r k').
Proof.
  intros A n r k k' H K. unfold spanned. destruct r as [v|p|p]; try (apply K; exact H).
  destruct v; try (apply K; exact H). apply runs_cell; [exact H | intros p; apply K; exact I].
Qed.

Section Library.
Variable refuse : platform.
Variable layout : sym -> option (list (sym * rty * option value)).
Hypothesis free : layout_free layout.

Lemma runs_reference : forall A n t r (k k' : place -> exec A), rv_under n r -> (forall p, runs_as n (k p) (k' p)) ->
  runs_as n (bind_reference refuse layout t r k) (bind_reference refuse layout t r k').
Proof.
  intros A n t r k k' H K. unfold bind_reference.
  assert (Named : forall p, runs_as n
    match t with RAny => k p | _ => v <- peek p ; if has_type t v || match v with VMoved => true | _ => false end then k p else undefined end
    match t with RAny => k' p | _ => v <- peek p ; if has_type t v || match v with VMoved => true | _ => false end then k' p else undefined end).
  { intros p. assert (S : runs_as n
      (v <- peek p ; if has_type t v || match v with VMoved => true | _ => false end then k p else undefined)
      (v <- peek p ; if has_type t v || match v with VMoved => true | _ => false end then k' p else undefined)).
    { bind_runs; [apply keeps_peek | apply runs_refl |]. destruct (_ || _); [|apply runs_refl].
      apply (runs_weaken _ n); [assumption | apply K]. }
    destruct t; first [exact S | apply K]. }
  destruct r as [v|p|p]; [|apply Named | apply Named].
  bind_runs; [apply keeps_initialize; [exact free | exact H] | apply runs_refl |].
  apply runs_cell; [assumption|]. intros p. apply (runs_weaken _ n); [assumption | apply K].
Qed.
Lemma runs_visit : forall A n (f f' : place -> exec A) r, rv_under n r -> (forall n p, runs_as n (f p) (f' p)) ->
  runs_as n (visit f r) (visit f' r).
Proof. intros A n f f' r H K. unfold visit. apply runs_located; [exact H|]. alike. all: apply K. Qed.

(* Maps, over two orders that answer alike. *)
Definition order_runs (less less' : precedes) : Prop :=
  forall n a b, value_under n a -> value_under n b -> runs_as n (less a b) (less' a b).
Lemma runs_position : forall less less' key rows i n, order_keeps less -> order_runs less less' -> value_under n key ->
  rows_under n rows -> runs_as n (position less key rows i) (position less' key rows i).
Proof.
  intros less less' key rows. induction rows as [|[k v] rows IH]; intros i n O R K H; cbn [position]; [apply runs_refl|].
  apply Forall_cons_iff in H as [[Hk _] H]. cbn [fst] in Hk. change (rows_under n rows) in H.
  apply (runs_chain _ _ n anything); [apply O; assumption | apply R; assumption|]. intros n' b L _. lift L.
  destruct b; [apply IH; assumption|].
  apply (runs_chain _ _ n' anything); [apply O; assumption | apply R; assumption|]. intros n'' c _ _. apply runs_refl.
Qed.
Lemma runs_placed : forall B less less' key rows n (k : nat * bool -> exec B), order_keeps less -> order_runs less less' ->
  value_under n key -> rows_under n rows ->
  runs_as n (at_ <- position less key rows 0 ; k at_) (at_ <- position less' key rows 0 ; k at_).
Proof.
  intros B less less' key rows n k O R K H.
  apply (runs_chain _ _ n anything); [apply keeps_position; assumption | apply runs_position; assumption|].
  intros n' a _ _. apply runs_refl.
Qed.
Ltac through_map :=
  bind_runs; [apply keeps_as_map | apply runs_refl |];
  match goal with x : (option sym * rty * rty * list (value * value))%type |- _ => destruct x as [[[o k] w] rows] end;
  match goal with H : map_under _ _ |- _ => unfold map_under in H; cbn [snd] in H end.
Ltac converted :=
  bind_runs; [apply keeps_of_option; [apply mono_value | intros; eapply coerce_under; eassumption] | apply runs_refl |].
Lemma runs_map_emplace : forall n less less' p key row, order_keeps less -> order_runs less less' -> value_under n key ->
  runs_as n (map_emplace refuse layout less p key row) (map_emplace refuse layout less' p key row).
Proof. intros n less less' p key row O R K. unfold map_emplace. through_map. converted. apply runs_placed; assumption. Qed.
Lemma runs_map_subscript : forall n less less' p key, order_keeps less -> order_runs less less' -> value_under n key ->
  runs_as n (map_subscript refuse layout less p key) (map_subscript refuse layout less' p key).
Proof. intros n less less' p key O R K. unfold map_subscript. through_map. converted. apply runs_placed; assumption. Qed.
Lemma runs_map_find : forall n less less' p key, order_keeps less -> order_runs less less' -> value_under n key ->
  runs_as n (map_find layout less p key) (map_find layout less' p key).
Proof. intros n less less' p key O R K. unfold map_find. through_map. converted. apply runs_placed; assumption. Qed.
Lemma runs_map_erase : forall n less less' p key, order_keeps less -> order_runs less less' -> value_under n key ->
  runs_as n (map_erase layout less p key) (map_erase layout less' p key).
Proof.
  intros n less less' p key O R K. unfold map_erase. through_map.
  destruct key; first [apply runs_refl | converted; apply runs_placed; assumption].
Qed.

(* Maps ordered by a comparison of the program, searched as the platform
   names, over two comparisons that answer alike. *)
Definition order_runs_at (less less' : precedes_at) : Prop :=
  forall n a b, rv_under n a -> rv_under n b -> runs_as n (less a b) (less' a b).
Definition questions (ask ask' : row_question -> exec bool) (n : nat) : Prop :=
  forall q, keeps_from n anything (ask q) /\ runs_as n (ask q) (ask' q).
Lemma questions_weaken : forall ask ask' n n', n <= n' -> questions ask ask' n -> questions ask ask' n'.
Proof. intros ask ask' n n' L Q q. destruct (Q q) as [K R]. split; [exact (keeps_weaken _ _ _ _ _ L K) | exact (runs_weaken _ _ _ _ _ L R)]. Qed.
Lemma runs_directed : forall rows ask ask' fuel spare b n, questions ask ask' n ->
  runs_as n (directed refuse rows ask fuel spare b) (directed refuse rows ask' fuel spare b).
Proof.
  intros rows ask ask' fuel. induction fuel as [|fuel IH]; intros spare b n Q; cbn [directed]; [apply runs_refl|].
  destruct (inconsistent b); [apply runs_refl|].
  apply (runs_chain _ _ n anything); [apply keeps_consult | apply runs_refl|]. intros n' c L _. cbv zeta.
  apply (questions_weaken _ _ _ _ L) in Q.
  assert (Put : forall q spare', runs_as n' (a <- ask q ; directed refuse rows ask fuel spare' (learn q a b))
                                           (a <- ask' q ; directed refuse rows ask' fuel spare' (learn q a b))).
  { intros q spare'. apply (runs_chain _ _ n' anything); [apply Q | apply Q|]. intros n'' a L' _. apply IH.
    exact (questions_weaken _ _ _ _ L' Q). }
  destruct (question_of rows c) as [q|].
  - destruct (unanswered q b); [apply Put|]. destruct spare as [|less]; [|apply Put]. destruct (pinned b); [apply runs_refl | apply Put].
  - destruct (pinned b); [apply runs_refl | apply Put].
Qed.
Lemma runs_sought : forall rows ask ask' n, questions ask ask' n ->
  runs_as n (sought refuse rows ask) (sought refuse rows ask').
Proof. intros rows ask ask' n Q. unfold sought. destruct (Nat.eqb rows 0); [apply runs_refl | apply runs_directed, Q]. Qed.
Lemma runs_again : forall rows ask ask' b n, questions ask ask' n ->
  runs_as n (again refuse rows ask b) (again refuse rows ask' b).
Proof. intros rows ask ask' b n Q. unfold again. destruct (Nat.eqb rows 0); [apply runs_refl | apply runs_directed, Q]. Qed.
Lemma row_questions : forall less less' p key n, order_keeps_at less -> order_runs_at less less' -> rv_under n key ->
  questions (ask_row less p key) (ask_row less' p key) n.
Proof.
  intros less less' p key n O R K q. split; [apply keeps_ask_row; assumption|]. unfold ask_row.
  apply (runs_chain _ _ n anything); [apply keeps_part | apply runs_refl|]. intros n' r L _. apply (rv_mono _ _ _ L) in K.
  destruct q; apply R; first [exact K | exact I].
Qed.
Lemma runs_find_row : forall less less' p key rows n, order_keeps_at less -> order_runs_at less less' -> rv_under n key ->
  runs_as n (find_row refuse less p key rows) (find_row refuse less' p key rows).
Proof.
  intros less less' p key rows n O R K. unfold find_row. apply (runs_chain _ _ n anything).
  - apply keeps_sought. intros q. apply keeps_ask_row; assumption.
  - apply runs_sought, row_questions; assumption.
  - intros n' b _ _. apply runs_refl.
Qed.
Lemma runs_keyed : forall A n k a (body body' : rv -> place -> exec A), rv_under n a ->
  (forall r q, rv_under n r -> runs_as n (body r q) (body' r q)) -> runs_as n (keyed layout k a body) (keyed layout k a body').
Proof.
  intros A n k a body body' H B. unfold keyed. destruct a as [v|q|q].
  - cbn [rv_under] in H. converted. apply runs_cell; [assumption|]. intros q.
    apply (runs_weaken _ n); [assumption | exact (B (RMove q) q I)].
  - bind_runs; [apply keeps_load | apply runs_refl |]. destruct (has_type k a); [|apply runs_refl].
    apply (runs_weaken _ n); [assumption | exact (B (RLoc q) q I)].
  - bind_runs; [apply keeps_load | apply runs_refl |]. destruct (has_type k a); [|apply runs_refl].
    apply (runs_weaken _ n); [assumption | exact (B (RMove q) q I)].
Qed.
Lemma runs_compared_find : forall n less less' p a, order_keeps_at less -> order_runs_at less less' -> rv_under n a ->
  runs_as n (compared_find refuse layout less p a) (compared_find refuse layout less' p a).
Proof.
  intros n less less' p a O R H. unfold compared_find.
  apply (runs_chain _ _ n map_under); [apply keeps_as_map | apply runs_refl|]. intros n' [[[o k] w] rows] L _.
  apply runs_keyed; [exact (rv_mono _ _ _ L H)|]. intros _ q _.
  apply (runs_chain _ _ n' anything); [apply keeps_find_row; [exact O | exact I] | apply runs_find_row; [exact O | exact R | exact I]|].
  intros n'' at_ _ _. apply runs_refl.
Qed.
Lemma runs_compared_emplace : forall n less less' p a row, order_keeps_at less -> order_runs_at less less' -> rv_under n a ->
  keeps_from n value_under row ->
  runs_as n (compared_emplace refuse layout less p a row) (compared_emplace refuse layout less' p a row).
Proof.
  intros n less less' p a row O R H W. unfold compared_emplace.
  apply (runs_chain _ _ n map_under); [apply keeps_as_map | apply runs_refl|]. intros n' [[[o k] w] rows] L _.
  apply (keeps_weaken _ _ _ _ _ L) in W. apply runs_keyed; [exact (rv_mono _ _ _ L H)|]. intros key q Key.
  apply (runs_chain _ _ n' anything); [apply keeps_find_row; [exact O | exact I] | apply runs_find_row; [exact O | exact R | exact I]|].
  intros n'' at_ L' _. lift L'. destruct (snd at_); [apply runs_refl|].
  bind_runs; [apply keeps_acquire | apply runs_refl|].
  bind_runs; [apply keeps_obtain; assumption | apply runs_refl|]. converted.
  bind_runs; [assumption | apply runs_refl|]. converted.
  apply (runs_chain _ _ _ anything);
    [apply keeps_again; intros q'; apply keeps_ask_row; [exact O | under_tac] | apply runs_again, row_questions; [exact O | exact R | under_tac]|].
  intros m b _ _. apply runs_refl.
Qed.

Lemma runs_merged : forall less less' p q fuel i j xs ys n, (forall n a b, keeps_from n anything (less a b)) ->
  (forall n a b, runs_as n (less a b) (less' a b)) -> values_under n xs -> values_under n ys ->
  runs_as n (merged fuel less p q i j xs ys) (merged fuel less' p q i j xs ys).
Proof.
  intros less less' p q fuel. induction fuel as [|fuel IH]; intros i j xs ys n K R X Y; cbn [merged]; [apply runs_refl|].
  destruct xs as [|x xs]; [apply runs_refl|]. destruct ys as [|y ys]; [apply runs_refl|].
  do 2 (bind_runs; [apply keeps_part | apply runs_refl|]). bind_runs; [apply K | apply R|].
  pose proof X as X'. pose proof Y as Y'. apply Forall_cons_iff in X' as [_ X']. apply Forall_cons_iff in Y' as [_ Y'].
  destruct a1; (bind_runs; [apply keeps_merged; assumption | apply IH; assumption|]; apply runs_refl).
Qed.
(* The test of a merge. It keeps nothing of a comparison but its answer, and
   hands a halt of one on. *)
Lemma runs_not_before : forall n c c', runs_as n c c' -> runs_as n (not_before c) (not_before c').
Proof.
  intros n c c' R d s L Gs. unfold not_before. destruct (R d s L Gs) as [<- | [H ->]]; [left; reflexivity | halting].
Qed.
Lemma runs_before_none : forall less less' p j count i n, (forall n a b, runs_as n (less a b) (less' a b)) ->
  runs_as n (before_none less p j i count) (before_none less' p j i count).
Proof.
  intros less less' p j count. induction count as [|count IH]; intros i n R; cbn [before_none]; [apply runs_refl|].
  apply (runs_chain _ _ n anything); [apply keeps_as_found, NativeCxxSortedMerge.not_before_as_found | | intros n' _ _ _; apply IH, R].
  apply runs_not_before. unfold comes_before. do 2 (bind_runs; [apply keeps_part | apply runs_refl|]). apply R.
Qed.
Lemma runs_sorted_range : forall less less' p k n, (forall n a b, runs_as n (less a b) (less' a b)) ->
  runs_as n (sorted_range less p k) (sorted_range less' p k).
Proof.
  intros less less' p k. induction k as [|k IH]; intros n R; cbn [sorted_range]; [apply runs_refl|].
  apply (runs_chain _ _ n anything); [apply keeps_sorted_range | apply IH, R | intros n' _ _ _; apply runs_before_none, R].
Qed.
Lemma runs_merge : forall n less less' a b out, (forall n a b, keeps_from n anything (less a b)) ->
  (forall n a b, runs_as n (less a b) (less' a b)) -> runs_as n (merge refuse less a b out) (merge refuse less' a b out).
Proof.
  intros n less less' a b out K R. unfold merge. destruct a as [|p|]; try apply runs_refl. destruct b as [|q|]; try apply runs_refl.
  destruct out as [v|p'|p']; try apply runs_refl. destruct v as [| | | | | | | | | | | |[o|]| | | | | | | |]; try apply runs_refl.
  do 3 (bind_runs; [apply keeps_load | apply runs_refl|]).
  destruct a; try apply runs_refl. destruct a0; try apply runs_refl. destruct a1; try apply runs_refl.
  repeat match goal with H : value_under _ (VVec _ _) |- _ => apply under_vec in H end.
  do 2 (bind_runs; [apply keeps_sorted_range | apply runs_sorted_range; assumption|]).
  bind_runs; [apply keeps_merged; assumption | apply runs_merged; assumption|]. apply runs_refl.
Qed.
End Library.

(* ------------------------------------------------------------------------ *)
(* Control.                                                                  *)

Lemma runs_then : forall n m m' k k', keeps_from n control_under m -> runs_as n m m' -> runs_as n k k' ->
  runs_as n (then_ m k) (then_ m' k').
Proof.
  intros n m m' k k' M R K. unfold then_. bind_runs; [exact M | exact R|].
  destruct a; try apply runs_refl. exact (runs_weaken _ _ _ _ _ L K).
Qed.
Lemma runs_repeat_at : forall turns c c' b b' t t' n, keeps_from n anything c -> keeps_from n control_under b ->
  keeps_from n control_under t -> runs_as n c c' -> runs_as n b b' -> runs_as n t t' ->
  runs_as n (repeat_at turns c b t) (repeat_at turns c' b' t').
Proof.
  induction turns as [|turns IH]; intros c c' b b' t t' n C B T Rc Rb Rt; cbn [repeat_at]; [apply runs_refl|].
  apply (runs_chain _ _ n anything); [exact C | exact Rc|]. intros n1 go L1 _. destruct go; [|apply runs_refl].
  apply (runs_chain _ _ n1 control_under);
    [exact (keeps_weaken _ _ _ _ _ L1 B) | exact (runs_weaken _ _ _ _ _ L1 Rb)|]. intros n2 e L2 _.
  assert (Turn : runs_as n2 (_ <- t ; repeat_at turns c b t) (_ <- t' ; repeat_at turns c' b' t')).
  { apply (runs_chain _ _ n2 control_under);
      [apply (keeps_weaken _ n); [lia | exact T] | apply (runs_weaken _ n); [lia | exact Rt]|]. intros n3 x L3 _.
    apply (runs_weaken _ n); [lia|]. apply IH; assumption. }
  destruct e; first [exact Turn | apply runs_refl].
Qed.
Lemma runs_repeat : forall c c' b b' t t' n, keeps_from n anything c -> keeps_from n control_under b ->
  keeps_from n control_under t -> runs_as n c c' -> runs_as n b b' -> runs_as n t t' ->
  runs_as n (repeat c b t) (repeat c' b' t').
Proof. intros c c' b b' t t' n C B T Rc Rb Rt d s L Gs. exact (runs_repeat_at d c c' b b' t t' n C B T Rc Rb Rt d s L Gs). Qed.
Lemma runs_for_each : forall ps b b' n, (forall n p, keeps_from n control_under (b p)) -> (forall n p, runs_as n (b p) (b' p)) ->
  runs_as n (for_each ps b) (for_each ps b').
Proof.
  intros ps b b'. induction ps as [|p ps IH]; intros n B R; cbn [for_each]; [apply runs_refl|].
  apply (runs_chain _ _ n control_under); [apply B | apply R|]. intros n' c _ _.
  destruct c; first [apply runs_refl | apply IH; assumption].
Qed.
(* Two pieces of code that end a statement, as the parts of a switch or a
   sequence are paired. *)
Definition paired (n : nat) (m m' : exec control) : Prop := keeps_from n control_under m /\ runs_as n m m'.
Lemma paired_weaken : forall n n' m m', n <= n' -> paired n m m' -> paired n' m m'.
Proof. intros n n' m m' L [K R]. split; [exact (keeps_weaken _ _ _ _ _ L K) | exact (runs_weaken _ _ _ _ _ L R)]. Qed.
Lemma runs_groups : forall gs gs' n, Forall2 (paired n) gs gs' -> runs_as n (run_groups gs) (run_groups gs').
Proof.
  intros gs. induction gs as [|g gs IH]; intros gs' n H; inversion H as [|? g' ? gs2 [K R] H2]; subst; cbn [run_groups]; [apply runs_refl|].
  apply (runs_chain _ _ n control_under); [exact K | exact R|]. intros n' c L _. destruct c; try apply runs_refl.
  apply IH. eapply Forall2_impl; [|exact H2]. intros m m'. apply paired_weaken, L.
Qed.
Definition paired_groups (n : nat) (gs gs' : list (list (option value) * exec control)) : Prop :=
  Forall2 (fun g g' => fst g = fst g' /\ paired n (snd g) (snd g')) gs gs'.
Lemma paired_bodies : forall n gs gs', paired_groups n gs gs' -> Forall2 (paired n) (map snd gs) (map snd gs').
Proof. intros n gs gs' H. induction H as [|g g' gs gs' [_ H1] H2 IH]; cbn [map]; constructor; assumption. Qed.
Lemma runs_switch : forall n v gs gs', paired_groups n gs gs' -> runs_as n (switch v gs) (switch v gs').
Proof.
  intros n v gs gs' H. unfold switch.
  assert (D : Forall2 (paired n) (select_default gs) (select_default gs')).
  { induction H as [|[ls g] [ls' g'] gs gs' [E1 E2] H2 IH]; cbn [select_default fst snd] in *; [constructor|]. subst ls'.
    destruct (existsb _ ls); [constructor; [exact E2 | apply paired_bodies, H2] | exact IH]. }
  assert (Sel : match select v gs, select v gs' with Some a, Some b => Forall2 (paired n) a b | None, None => True | _, _ => False end).
  { clear D. induction H as [|[ls g] [ls' g'] gs gs' [E1 E2] H2 IH]; cbn [select fst snd] in *; [exact I|]. subst ls'.
    destruct (existsb _ ls); [constructor; [exact E2 | apply paired_bodies, H2] | exact IH]. }
  destruct (select v gs), (select v gs'); try contradiction; apply runs_groups; assumption.
Qed.

(* ------------------------------------------------------------------------ *)
(* Operands.                                                                 *)

(* Two operands that run alike and name the same objects to move from. *)
Record operand_runs (u u' : operand) : Prop := {
  runs_keep : operand_keeps u;
  runs_kind : kind u' = kind u;
  runs_spent : spent u' = spent u;
  runs_act : forall n, runs_as n (act u) (act u')
}.
Definition trial_runs (x x' : list (exec rv) * operand) : Prop :=
  fst x' = fst x /\ Forall (keeps_always rv_under) (fst x) /\ operand_runs (snd x) (snd x').

Lemma operands_keep : forall us us', Forall2 operand_runs us us' -> Forall operand_keeps us.
Proof. intros us us' H. induction H as [|u u' us us' H1 H2 IH]; constructor; [exact (runs_keep _ _ H1) | exact IH]. Qed.
Lemma runs_watched : forall n u u', operand_runs u u' -> runs_as n (watched u) (watched u').
Proof.
  intros n u u' [[K S] _ E R]. unfold watched. rewrite E.
  apply (runs_chain _ _ n anything); [apply keeps_store_now | apply runs_refl|]. intros n' M _ _.
  apply (runs_chain _ _ n' rv_under); [apply K | apply R|]. intros n'' r _ _. apply runs_refl.
Qed.
Lemma runs_alone : forall n ms u u', Forall (keeps_always rv_under) ms -> operand_runs u u' ->
  runs_as n (alone ms u) (alone ms u').
Proof.
  intros n ms u u' F H. pose proof (runs_keep _ _ H) as K. unfold alone.
  assert (W : forall m (k : rv -> exec unit), runs_as m (r <- watched u ; k r) (r <- watched u' ; k r)).
  { intros m k. apply (runs_chain _ _ m rv_under); [apply keeps_watched, K | apply runs_watched, H|]. intros m' r _ _. apply runs_refl. }
  destruct ms as [|x ms]; [apply W|].
  apply (runs_chain _ _ n anything); [apply keeps_places_named, F | apply runs_refl|]. intros n' ps _ _.
  apply (runs_chain _ _ n' anything); [apply keeps_take_away | apply runs_refl|]. intros n'' z _ _. apply W.
Qed.
Lemma runs_attempt : forall n ms u u', Forall (keeps_always rv_under) ms -> operand_runs u u' ->
  runs_as n (attempt ms u) (attempt ms u').
Proof.
  intros n ms u u' F H. pose proof (runs_alone n ms u u' F H) as W. unfold attempt. rewrite (runs_spent _ _ H).
  destruct ms as [|x ms]; [|exact W]. destruct (spent u); [|exact W].
  apply (runs_chain _ _ n rv_under); [apply (runs_keep _ _ H) | apply (runs_act _ _ H)|]. intros n' r _ _. apply runs_refl.
Qed.
Lemma runs_in_turn : forall A c us us' n (k k' : list rv -> exec A), Forall2 operand_runs us us' ->
  (forall n' rs, n <= n' -> rvs_under n' rs -> runs_as n' (k rs) (k' rs)) -> runs_as n (in_turn c us k) (in_turn c us' k').
Proof.
  intros A c us. induction us as [|u us IH]; intros us' n k k' H K; inversion H as [|? u' ? us2 H1 H2]; subst; cbn [in_turn].
  - apply K; [lia | constructor].
  - pose proof (runs_keep _ _ H1) as Ku. rewrite (runs_kind _ _ H1). apply (runs_chain _ _ n rv_under).
    + destruct c; [destruct (kind u)|]; first [apply Ku | apply keeps_watched, Ku].
    + destruct c; [destruct (kind u)|]; first [apply (runs_act _ _ H1) | apply runs_watched, H1].
    + intros n' r L R. apply IH; [exact H2|]. intros n'' rs L' Rs. apply K; [lia|].
      constructor; [eapply rv_mono; [|exact R]; lia | exact Rs].
Qed.
Lemma nth_error_pairs : forall X Y (R : X -> Y -> Prop) xs ys i, Forall2 R xs ys ->
  match nth_error xs i, nth_error ys i with Some x, Some y => R x y | None, None => True | _, _ => False end.
Proof.
  intros X Y R xs ys i H. revert i. induction H as [|x y xs ys H1 H2 IH]; intros [|i]; cbn [nth_error]; try exact I; [exact H1 | apply IH].
Qed.
Lemma runs_tried : forall A E us us' n (k k' : exec A), Forall2 trial_runs us us' -> runs_as n k k' ->
  runs_as n (tried E us k) (tried E us' k').
Proof.
  intros A E us us' n k k' F K d s L Gs. unfold tried. pose proof (nth_error_pairs _ _ _ _ _ (turn E (next s)) F) as N.
  destruct (nth_error us (turn E (next s))) as [[ms u]|], (nth_error us' (turn E (next s))) as [[ms' u']|]; try contradiction;
    [|exact (K d s L Gs)].
  destruct N as (Em & Fm & Hu). cbn [fst snd] in Em, Fm, Hu. subst ms'.
  destruct (runs_attempt n ms u u' Fm Hu d s L Gs) as [<- | [H ->]]; [|halting].
  destruct (attempt ms u d s) as [[t x|t e| |]|]; first [exact (K d s L Gs) | left; reflexivity].
Qed.
Lemma all_spent_alike : forall us us', Forall2 operand_runs us us' -> all_spent us' = all_spent us.
Proof. intros us us' H. induction H as [|u u' us us' H1 H2 IH]; cbn [all_spent]; [reflexivity | rewrite (runs_spent _ _ H1), IH; reflexivity]. Qed.
Lemma pairs_joined : forall X Y (R : X -> Y -> Prop) xs xs' ys ys', Forall2 R xs xs' -> Forall2 R ys ys' ->
  Forall2 R (joined xs ys) (joined xs' ys').
Proof. intros X Y R xs xs' ys ys' H K. induction H as [|x x' xs xs' H1 H2 IH]; cbn [joined]; [exact K | constructor; assumption]. Qed.
Lemma trials_alike : forall fixed us us' before acted, Forall2 operand_runs us us' -> Forall (keeps_always rv_under) before ->
  Forall2 trial_runs (trials_after fixed before acted us) (trials_after fixed before acted us').
Proof.
  intros fixed us us' before acted H. revert before acted. induction H as [|u u' us us' H1 H2 IH]; intros before acted B;
    cbn [trials_after]; [constructor|].
  rewrite (runs_kind _ _ H1), (runs_spent _ _ H1), (all_spent_alike _ _ H2). cbv zeta.
  pose proof (runs_keep _ _ H1) as [_ Su].
  assert (O : Forall (keeps_always rv_under) (joined before (if fixed then [] else all_spent us)))
    by (apply joined_forall; [exact B | destruct fixed; [constructor | apply all_spent_keeps, (operands_keep _ _ H2)]]).
  apply pairs_joined; [|apply IH, joined_forall; assumption].
  assert (One : forall l, Forall (keeps_always rv_under) l -> Forall2 trial_runs [(l, u)] [(l, u')]).
  { intros l Fl. constructor; [|constructor]. split; [reflexivity | split; [exact Fl | exact H1]]. }
  revert O. generalize (joined before (if fixed then [] else all_spent us)) as l. intros l O.
  destruct (kind u), l as [|x l]; try destruct acted; try destruct fixed;
    first [solve [constructor] | apply One; first [exact O | constructor]].
Qed.
Lemma runs_spread : forall A X (us us' : list X) n (k k' : list rv -> exec A) rs, List.length us = List.length us' ->
  (forall n' rs, n <= n' -> rvs_under n' rs -> runs_as n' (k rs) (k' rs)) -> rvs_under n rs ->
  runs_as n (spread us k rs) (spread us' k' rs).
Proof.
  intros A X us. induction us as [|u us IH]; intros [|u' us'] n k k' [|r rs] E K H; cbn [spread List.length] in *;
    try discriminate; try apply runs_refl.
  - apply K; [lia | exact H].
  - apply Forall_cons_iff in H as [H1 H2]. apply IH; [congruence | | exact H2]. intros n' qs L Q. apply K; [exact L|].
    constructor; [eapply rv_mono; [exact L | exact H1] | exact Q].
Qed.
Definition placed_runs (x x' : nat * operand) : Prop := fst x = fst x' /\ operand_runs (snd x) (snd x').
Lemma runs_each : forall A us us' got n (k k' : list (nat * rv) -> exec A), Forall2 placed_runs us us' -> got_under n got ->
  (forall n' got, n <= n' -> got_under n' got -> runs_as n' (k got) (k' got)) -> runs_as n (each us got k) (each us' got k').
Proof.
  intros A us us' got n k k' H. revert got n. induction H as [|[i u] [i' u'] us us' [E H1] H2 IH]; intros got n B K; cbn [each].
  - apply K; [lia | exact B].
  - cbn [fst snd] in E, H1. subst i'. apply (runs_chain _ _ n rv_under); [apply (runs_keep _ _ H1) | apply (runs_act _ _ H1)|].
    intros n' r L R. apply IH; [constructor; [exact R | exact (got_mono _ _ _ L B)]|]. intros n'' got' L' B'. apply K; [lia | exact B'].
Qed.
Lemma pairs_taken_out : forall X Y (R : X -> Y -> Prop) xs ys i, Forall2 R xs ys ->
  match taken_out i xs, taken_out i ys with
  | Some (x, xs), Some (y, ys) => R x y /\ Forall2 R xs ys | None, None => True | _, _ => False end.
Proof.
  intros X Y R xs ys i H. revert i. induction H as [|x y xs ys H1 H2 IH]; intros [|i]; cbn [taken_out]; try exact I;
    [split; assumption|]. specialize (IH i).
  destruct (taken_out i xs) as [[a l]|], (taken_out i ys) as [[b l']|]; try contradiction; [|exact I].
  destruct IH as [H3 H4]. split; [exact H3 | constructor; assumption].
Qed.
Lemma pairs_ordered : forall X Y (R : X -> Y -> Prop) m code xs ys, Forall2 R xs ys -> Forall2 R (ordered m code xs) (ordered m code ys).
Proof.
  intros X Y R m. induction m as [|m IH]; intros code xs ys H; cbn [ordered]; [constructor|].
  pose proof (pairs_taken_out _ _ _ _ _ (code mod S m) H) as T.
  destruct (taken_out _ xs) as [[a l]|], (taken_out _ ys) as [[b l']|]; try contradiction; [|constructor].
  destruct T as [T1 T2]. constructor; [exact T1 | apply IH, T2].
Qed.
Lemma pairs_indexed : forall us us' i, Forall2 operand_runs us us' -> Forall2 placed_runs (indexed i us) (indexed i us').
Proof.
  intros us us' i H. revert i. induction H as [|u u' us us' H1 H2 IH]; intros i; cbn [indexed]; constructor;
    [split; [reflexivity | exact H1] | apply IH].
Qed.
Lemma pairs_length : forall X Y (R : X -> Y -> Prop) xs ys, Forall2 R xs ys -> List.length xs = List.length ys.
Proof. intros X Y R xs ys H. induction H; cbn [List.length]; congruence. Qed.
Lemma runs_any_order : forall A code us us' n (k k' : list rv -> exec A), Forall2 operand_runs us us' ->
  (forall n' rs, n <= n' -> rvs_under n' rs -> runs_as n' (k rs) (k' rs)) ->
  runs_as n (in_any_order code us k) (in_any_order code us' k').
Proof.
  intros A code us us' n k k' H K. unfold in_any_order. rewrite <- (pairs_length _ _ _ _ _ H).
  apply runs_each; [apply pairs_ordered, pairs_indexed, H | constructor|].
  intros n' got L B. destruct (gathered _ _ got) as [rs|] eqn:E; [|apply runs_refl].
  apply K; [exact L | exact (gathered_under _ _ _ _ _ E B)].
Qed.
Lemma concerned_alike : forall us us', Forall2 operand_runs us us' -> concerned us' = concerned us.
Proof. intros us us' H. induction H as [|u u' us us' H1 H2 IH]; cbn [concerned]; [reflexivity | rewrite (runs_kind _ _ H1), IH; reflexivity]. Qed.
Lemma changing_alike : forall us us', Forall2 operand_runs us us' -> changing us' = changing us.
Proof.
  intros us us' H. induction H as [|u u' us us' H1 H2 IH]; cbn [changing]; [reflexivity | rewrite (runs_kind _ _ H1), (runs_spent _ _ H1), IH; reflexivity].
Qed.
Lemma interfere_alike : forall us us', Forall2 operand_runs us us' -> interfere us' = interfere us.
Proof. intros us us' H. unfold interfere. rewrite (concerned_alike _ _ H), (changing_alike _ _ H). reflexivity. Qed.
Lemma runs_among : forall A E fixed us us' n (k k' : list rv -> exec A), Forall2 operand_runs us us' ->
  (forall n' rs, n <= n' -> rvs_under n' rs -> runs_as n' (k rs) (k' rs)) ->
  runs_as n (among E fixed us k) (among E fixed us' k').
Proof.
  intros A E fixed us us' n k k' H K. unfold among, free. rewrite (all_spent_alike _ _ H).
  destruct (match fixed with true => false | false => match all_spent us with [] => true | _ :: _ => false end end).
  - intros d s L Gs. apply (runs_any_order A (turn E (next s)) us us' n k k' H K); [cbn [next]; lia|].
    exact (kept_on _ stores _ _ Gs (later_tick s (kept_under _ stores s Gs))).
  - cbv zeta. apply runs_tried; [apply trials_alike; [exact H | constructor] | apply runs_in_turn; [exact H | exact K]].
Qed.
Lemma runs_operands : forall A E fixed us us' n (k k' : list rv -> exec A), Forall2 operand_runs us us' ->
  (forall n' rs, n <= n' -> rvs_under n' rs -> runs_as n' (k rs) (k' rs)) ->
  runs_as n (operands E fixed us k) (operands E fixed us' k').
Proof.
  intros A E fixed us us' n k k' H K. unfold operands. rewrite (interfere_alike _ _ H).
  destruct (interfere us); [|apply runs_in_turn; assumption].
  apply runs_among; [exact H|]. intros n' rs L Rs. apply runs_spread; [exact (pairs_length _ _ _ _ _ H) | | exact Rs].
  intros n'' qs L' Q. apply K; [lia | exact Q].
Qed.
Lemma unsequenced_runs : forall u u', operand_runs u u' -> operand_runs (unsequenced u) (unsequenced u').
Proof.
  intros u u' H. pose proof H as [K E S R]. pose proof (unsequenced_keeps u K) as Ku. unfold unsequenced in *. rewrite E.
  destruct (kind u) eqn:Ek; [exact H | exact H|].
  constructor; [exact Ku | reflexivity | exact S | intros n; apply runs_watched, H].
Qed.
Lemma operator_runs : forall calls u u', operand_runs u u' ->
  operand_runs (operator_operand calls u) (operator_operand calls u').
Proof.
  intros [|] u u' H; [|apply unsequenced_runs, H]. pose proof H as [K E S R].
  constructor; [apply operator_keeps; exact K | exact E | exact S | intros n].
  cbn [operator_operand act]. apply (runs_chain _ _ n rv_under); [apply (proj1 K) | apply R | intros; apply runs_refl].
Qed.
End Runs.

(* ------------------------------------------------------------------------ *)
(* The calls a run makes.                                                    *)

Definition rv_same (a b : rv) : bool :=
  match a, b with
  | RVal v, RVal w => value_same v w
  | RLoc p, RLoc q | RMove p, RMove q => place_same p q
  | _, _ => false
  end.
Lemma rv_same_iff : forall a b, rv_same a b = true <-> a = b.
Proof.
  intros [v|p|p] [w|q|q]; cbn [rv_same]; try (split; congruence); rewrite ?value_same_iff, ?place_same_iff; split; congruence.
Qed.
Definition state_same (s t : state) : bool := Nat.eqb (next s) (next t) && heap_same (memory s) (memory t).
Lemma state_same_iff : forall s t, state_same s t = true <-> s = t.
Proof.
  intros [M n] [M' n']. unfold state_same. cbn [memory next]. rewrite andb_true_iff, Nat.eqb_eq, heap_same_iff.
  split; [intros [-> ->]; reflexivity | intros E; injection E; auto].
Qed.

Local Abbreviation callee := (positive -> list rv -> exec rv).

(* The call of the function i with the arguments bs, at the depth e on the
   store t, and the functions `call` with another answer to that one call. *)
Definition is_call (i : positive) (bs : list rv) (e : nat) (t : state) (j : positive) (args : list rv) (d : nat) (s : state) : bool :=
  Pos.eqb j i && list_same _ rv_same args bs && Nat.eqb d e && state_same s t.
Lemma is_call_iff : forall i bs e t j args d s, is_call i bs e t j args d s = true <-> j = i /\ args = bs /\ d = e /\ s = t.
Proof.
  intros. unfold is_call. rewrite !andb_true_iff, Pos.eqb_eq, (list_same_iff _ _ rv_same_iff), Nat.eqb_eq, state_same_iff. tauto.
Qed.
Definition answering (call : callee) (i : positive) (bs : list rv) (e : nat) (t : state)
    (answer : option (outcome state rv)) : callee := fun j args d s =>
  if is_call i bs e t j args d s then answer else call j args d s.

(* A run makes that call when what it ends in depends on the answer. The run
   is given as a function of the functions it calls, so this needs no trace of
   the evaluator, and it says nothing of the order of two calls. Every answer
   counts, the one of a function that halts as well: so a call shows also
   where the run goes on in the same way after every answer a function can
   return, and where the call ends the run, undefined, terminated, raising or
   too deep.

   What this would leave out is a call whose answer the outcome does not show,
   whatever it is. The evaluator has none, as each of its forms hands a halt on
   as it is (the lemmas above, one for each form): the run halts where the call
   does, in each of the three ways, and one of them at least is not what the
   run ends in now (call_made; made_call is the converse). This is read off the
   forms and is no theorem, as there is no trace to compare with. *)
Definition makes_call {A} (run : callee -> option (outcome state A)) (call : callee) (i : positive) (bs : list rv)
    (e : nat) (t : state) : Prop :=
  exists answer, run (answering call i bs e t answer) <> run call.

(* Code that does nothing with the functions it is given but call them: two
   runs of it go together as the answers do. *)
Definition only_calls {A} (G : state -> Prop) (n : nat) (run : callee -> exec A) : Prop :=
  forall here h call call', (forall i n args, rvs_under n args -> keeps_from n rv_under (call i args)) ->
  (forall i n args, rvs_under n args -> runs_as G here h n (call i args) (call' i args)) ->
  runs_as G here h n (run call) (run call').

Section Calls.
Variable G : state -> Prop.
Variable A : Type.
Variables (n : nat) (run : callee -> exec A).
Hypothesis code : only_calls G n run.
Variable call : callee.
Hypothesis calls : forall i n args, rvs_under n args -> keeps_from n rv_under (call i args).

(* A run cannot tell the functions it calls from others that answer the same
   on the stores of the set. *)
Theorem runs_alike : forall call' d s,
  (forall i args d s, G s -> rvs_under (next s) args -> call' i args d s = call i args d s) ->
  n <= next s -> G s -> run call' d s = run call d s.
Proof.
  intros call' d s Same L Gs. destruct (code False HaltDeep call call' calls) with (d := d) (s := s) as [E | [[] _]];
    [| exact L | exact Gs | symmetry; exact E].
  intros i m args R e t Lt Gt. left. symmetry. apply Same; [exact Gt | exact (rvs_mono _ _ _ Lt R)].
Qed.

(* Each call it makes is on a store of the set, with arguments whose tokens
   are below the counter there, and halts the run where it halts. *)
Theorem made_call : forall i bs e t d s, n <= next s -> G s -> makes_call (fun call => run call d s) call i bs e t ->
  (G t /\ rvs_under (next t) bs) /\ forall h, run (answering call i bs e t (halted h)) d s = halted h.
Proof.
  intros i bs e t d s L Gs [answer D].
  assert (Halting : forall h, (G t /\ rvs_under (next t) bs) /\ run (answering call i bs e t (halted h)) d s = halted h).
  { intros h.
    assert (Kh : forall j m args, rvs_under m args -> keeps_from m rv_under (answering call i bs e t (halted h) j args)).
    { intros j m args R d' s' o Lm S E. unfold answering in E. destruct (is_call _ _ _ _ _ _ _ _); [|exact (calls j m args R d' s' o Lm S E)].
      destruct h; [discriminate E | injection E as <-; exact I | injection E as <-; exact I]. }
    assert (Goes : forall call', (forall j args d s, is_call i bs e t j args d s = false -> call' j args d s = call j args d s) ->
      run (answering call i bs e t (halted h)) d s = run call' d s \/
      (G t /\ rvs_under (next t) bs) /\ run (answering call i bs e t (halted h)) d s = halted h).
    { intros call' Off. apply (code _ h _ call' Kh); [|exact L | exact Gs]. intros j m args R d' s' Lm Gs'. unfold answering.
      destruct (is_call i bs e t j args d' s') eqn:B; [right | left; symmetry; apply Off, B].
      apply is_call_iff in B as (_ & -> & _ & ->). split; [split; [exact Gs' | exact (rvs_mono _ _ _ Lm R)] | reflexivity]. }
    destruct (Goes (answering call i bs e t answer)) as [E1 | H]; [intros; unfold answering; rewrite H; reflexivity | | exact H].
    destruct (Goes call) as [E2 | H]; [reflexivity | | exact H]. exfalso. apply D. rewrite <- E1. exact E2. }
  split; [exact (proj1 (Halting HaltDeep)) | intros h; exact (proj2 (Halting h))].
Qed.
End Calls.
(* And a call that halts the run where it halts is one it makes. *)
Theorem call_made : forall A (run : callee -> option (outcome state A)) call i bs e t,
  (forall h, run (answering call i bs e t (halted h)) = halted h) -> makes_call run call i bs e t.
Proof.
  intros A run call i bs e t H. destruct (run call) as [o|] eqn:R.
  - exists (halted HaltDeep). rewrite H, R. discriminate.
  - exists (halted HaltUndefined). rewrite H, R. discriminate.
Qed.
End ImportedTokens.
