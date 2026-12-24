(* Two facts about every run of NativeCxxSemantics, whatever the program does:
   a run that ended at some depth ends the same way at every larger one, and
   every exception it lets out is `allowed`: for any predicate that allows what
   the platform answers to the needs of an operation and everything that is no
   failure to get storage, as long as the program throws no such failure. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic
  NativeCxxInduction.
Import ListNotations.
Local Open Scope exec_scope.

Create HintDb runs discriminated.
#[export] Hint Constants Opaque : runs.

Section Runs.
Variable refuse : platform.
Variable allowed : exception_kind -> Prop.
Hypothesis refusal : forall op i ds e, serve refuse op i ds = Some e -> allowed e.
Hypothesis others : forall e, storage_failure e = false -> allowed e.
Variables near far : nat.
Hypothesis nearer : near <= far.

(* Where m ended at the one depth, m' ends in the same way at the other. *)
Definition follows {A} (m m' : exec A) : Prop := forall s,
  match m near s with
  | None => True
  | Some (Raised t e) => m' far s = Some (Raised t e) /\ allowed e
  | Some o => m' far s = Some o
  end.

Lemma follows_ret : forall A (a : A), follows (ret a) (ret a).
Proof. intros A a s. reflexivity. Qed.
Lemma follows_undefined : forall A, follows (A := A) undefined undefined.
Proof. intros A s. reflexivity. Qed.
Lemma follows_diverge : forall A (m : exec A), follows diverge m.
Proof. intros A m s. exact I. Qed.
Lemma follows_raise : forall A e, allowed e -> follows (A := A) (raise e) (raise e).
Proof. intros A e H s. split; [reflexivity | exact H]. Qed.
Lemma follows_chain : forall A B (m m' : exec A) (k k' : A -> exec B),
  follows m m' -> (forall a, follows (k a) (k' a)) -> follows (chain m k) (chain m' k').
Proof.
  intros A B m m' k k' H K s. unfold chain. specialize (H s). destruct (m near s) as [[t a|t e| |]|]; [|destruct H as [-> H]| | |exact I].
  - rewrite H. apply K.
  - split; [reflexivity | exact H].
  - rewrite H. reflexivity.
  - rewrite H. reflexivity.
Qed.
Lemma follows_catching : forall A (m m' : exec A) h h',
  follows m m' -> (forall e, allowed e -> match h e, h' e with Some k, Some k' => follows k k' | None, None => True | _, _ => False end) ->
  follows (catching m h) (catching m' h').
Proof.
  intros A m m' h h' H K s. unfold catching. specialize (H s). destruct (m near s) as [[t a|t e| |]|]; [|destruct H as [-> H]| | |exact I].
  - rewrite H. reflexivity.
  - specialize (K e H). destruct (h e) as [k|], (h' e) as [k'|]; try contradiction; [apply K | split; [reflexivity | exact H]].
  - rewrite H. reflexivity.
  - rewrite H. reflexivity.
Qed.
Lemma follows_quiet : forall A (m m' : exec A), follows m m' -> follows (quiet m) (quiet m').
Proof.
  intros A m m' H s. unfold quiet. specialize (H s). destruct (m near s) as [[t a|t e| |]|]; [|destruct H as [-> H]| | |exact I];
    try rewrite H; reflexivity.
Qed.
Lemma follows_cell : forall A v (k k' : place -> exec A), (forall p, follows (k p) (k' p)) -> follows (with_cell v k) (with_cell v k').
Proof.
  intros A v k k' K s. unfold with_cell. specialize (K (at_cell (next s)) (State ((next s, Cell 0 v) :: memory s) (S (next s)))).
  destruct (k _ _ _) as [[t a|t e| |]|]; [|destruct K as [-> K]| | |exact I].
  - rewrite K. destruct (release (next s) t); reflexivity.
  - destruct (release (next s) t); [split; [reflexivity | exact K] | reflexivity].
  - rewrite K. reflexivity.
  - rewrite K. reflexivity.
Qed.
Lemma follows_destroying : forall A d d' (m m' : exec A), follows d d' -> follows m m' -> follows (destroying d m) (destroying d' m').
Proof.
  intros A d d' m m' D H s. unfold destroying. specialize (H s). destruct (m near s) as [[t a|t e| |]|]; [|destruct H as [-> H]| | |exact I].
  - rewrite H. specialize (D t). destruct (d near t) as [[u b|u f| |]|]; [|destruct D as [-> D]| | |exact I]; try rewrite D; reflexivity.
  - specialize (D t). destruct (d near t) as [[u b|u f| |]|]; [|destruct D as [-> D]| | |exact I]; try rewrite D;
      first [split; [reflexivity | exact H] | reflexivity].
  - rewrite H. reflexivity.
  - rewrite H. reflexivity.
Qed.

(* Operations on the store alone never throw. *)
Lemma follows_plain : forall A (m : exec A), (forall n s, match m n s with Some (Raised _ _) => False | _ => True end) -> (forall n n' s, m n s = m n' s) -> follows m m.
Proof.
  intros A m H C s. specialize (H near s). rewrite (C far near s).
  destruct (m near s) as [[t a|t e| |]|]; first [reflexivity | contradiction | exact I].
Qed.
Lemma follows_load : forall p, follows (load p) (load p).
Proof. intros p. apply follows_plain; [|reflexivity]. intros n s. unfold load. destruct (fetch (memory s) p) as [[]|]; exact I. Qed.
Lemma follows_peek : forall p, follows (peek p) (peek p).
Proof. intros p. apply follows_plain; [|reflexivity]. intros n s. unfold peek. destruct (fetch (memory s) p); exact I. Qed.
Lemma follows_store_now : follows store_now store_now.
Proof. intros s. reflexivity. Qed.
Lemma follows_store : forall b p v, follows (store b p v) (store b p v).
Proof. intros b p v. apply follows_plain; [|reflexivity]. intros n s. unfold store. destruct (assign b (memory s) p v); exact I. Qed.
Lemma follows_part : forall p i, follows (part p i) (part p i).
Proof. intros p i. apply follows_plain; [|reflexivity]. intros n s. unfold part. destruct (lookup (root p) (memory s)) as [c|]; [destruct (current p c)|]; exact I. Qed.
Lemma follows_anchor : forall p, follows (anchor p) (anchor p).
Proof. intros p. apply follows_plain; [|reflexivity]. intros n s. unfold anchor. destruct (lookup (root p) (memory s)) as [c|]; [destruct (current p c)|]; exact I. Qed.
Lemma follows_acquire : forall ds, follows (acquire refuse ds) (acquire refuse ds).
Proof.
  intros ds s. unfold acquire. destruct (serve refuse (next s) 0 ds) as [e|] eqn:R; [|reflexivity].
  split; [reflexivity | exact (refusal _ _ _ _ R)].
Qed.
Lemma follows_make_shared : follows (make_shared refuse) (make_shared refuse).
Proof. apply follows_chain; [apply follows_acquire|]. intros _. apply follows_plain; [|reflexivity]. intros n s. exact I. Qed.

Hint Resolve follows_ret follows_undefined follows_diverge follows_load follows_peek follows_store_now follows_store follows_part
  follows_anchor follows_acquire follows_make_shared : runs.

(* One step towards the parts of two runs of the same shape. *)
Ltac follow_step :=
  lazymatch goal with
  | |- forall _, _ => intro
  | |- follows (chain _ _) (chain _ _) => apply follows_chain
  | |- follows (with_cell _ _) (with_cell _ _) => apply follows_cell
  | |- follows (raise _) (raise _) => apply follows_raise; first [assumption | apply others; reflexivity]
  | |- follows (let _ := ?x in _) _ => cbv zeta
  | |- follows (match ?x with _ => _ end) (match ?x with _ => _ end) => destruct x
  | |- follows (?f ?x) (?f' ?x) => first [solve [eauto 3 with runs] | fail]
  | |- _ => solve [eauto 3 with runs]
  end.
Ltac follow := repeat (cbv beta iota zeta; first [assumption | solve [eauto 2 with runs] | follow_step]).

Lemma follows_of_option : forall A (o : option A), follows (of_option o) (of_option o).
Proof. intros A o. unfold of_option. follow. Qed.
Lemma follows_read : forall r, follows (read r) (read r).
Proof. intros r. unfold read. follow. Qed.
Lemma follows_spanned : forall A r (k k' : rv -> exec A), (forall r', follows (k r') (k' r')) -> follows (spanned r k) (spanned r k').
Proof. intros A r k k' K. unfold spanned. destruct r as [w|p|p]; try apply K. destruct w; try apply K. apply follows_cell. intros p. apply K. Qed.
Lemma follows_located : forall A r (k k' : place -> exec A), (forall p, follows (k p) (k' p)) -> follows (located r k) (located r k').
Proof. intros A r k k' K. unfold located. destruct r; [apply follows_cell; exact K | apply K | apply K]. Qed.
Hint Resolve follows_of_option follows_read : runs.
Lemma follows_copy : forall v, follows (copy refuse v) (copy refuse v).
Proof. intros v. unfold copy. follow. Qed.
Hint Resolve follows_copy : runs.
Lemma follows_obtain : forall r, follows (obtain refuse r) (obtain refuse r).
Proof. intros r. unfold obtain. follow. Qed.
Hint Resolve follows_obtain : runs.

Section Library.
Variable layout : sym -> option (list (sym * rty * option value)).

Lemma follows_initialize : forall t v, follows (initialize refuse layout t v) (initialize refuse layout t v).
Proof. intros t v. unfold initialize. follow. Qed.
Hint Resolve follows_initialize : runs.
Lemma follows_into : forall t r, follows (into refuse layout t r) (into refuse layout t r).
Proof. intros t r. unfold into. follow. Qed.
Hint Resolve follows_into : runs.
Lemma follows_reference : forall A t r (k k' : place -> exec A), (forall p, follows (k p) (k' p)) ->
  follows (bind_reference refuse layout t r k) (bind_reference refuse layout t r k').
Proof. intros A t r k k' K. unfold bind_reference. follow; apply K. Qed.
Lemma follows_store_converted : forall p v, follows (store_converted layout p v) (store_converted layout p v).
Proof. intros p v. unfold store_converted. follow. Qed.
Hint Resolve follows_store_converted : runs.
Lemma follows_assign_from : forall p r, follows (assign_from refuse layout p r) (assign_from refuse layout p r).
Proof. intros p r. unfold assign_from. follow. Qed.
Lemma follows_truthy : forall v, follows (truthy v) (truthy v).
Proof. intros v. unfold truthy. follow. Qed.
Lemma follows_integer : forall o, follows (integer o) (integer o).
Proof. intros o. unfold integer. follow. Qed.
Hint Resolve follows_assign_from follows_truthy follows_integer : runs.
Lemma follows_order_int : forall k x l y, follows (order_int k x l y) (order_int k x l y).
Proof. intros. unfold order_int. follow. Qed.
Lemma follows_same_pointer : forall a b, follows (same_pointer a b) (same_pointer a b).
Proof. intros. unfold same_pointer. follow. Qed.
Hint Resolve follows_same_pointer : runs.
Lemma follows_equality : forall x y, follows (equality x y) (equality x y).
Proof. intros x y. unfold equality. follow. Qed.
Hint Resolve follows_order_int follows_equality : runs.
Lemma follows_binary : forall o x y, follows (binary refuse o x y) (binary refuse o x y).
Proof. intros o x y. unfold binary. destruct o; follow. Qed.
Hint Resolve follows_binary : runs.
Lemma follows_compound : forall o p r, follows (compound refuse layout o p r) (compound refuse layout o p r).
Proof. intros. unfold compound. follow. Qed.
Lemma follows_prefix_unary : forall o v, follows (prefix_unary o v) (prefix_unary o v).
Proof. intros. unfold prefix_unary. follow. Qed.
Lemma follows_cast : forall t v, follows (cast t v) (cast t v).
Proof. intros. unfold cast. follow. Qed.
Lemma follows_pointee : forall r, follows (pointee r) (pointee r).
Proof. intros. unfold pointee. follow. Qed.
Lemma follows_subscript : forall r i, follows (subscript r i) (subscript r i).
Proof. intros. unfold subscript. follow. Qed.
Lemma follows_holds : forall t r, follows (holds t r) (holds t r).
Proof. intros. unfold holds. follow. Qed.
Lemma follows_get_if : forall t r, follows (get_if t r) (get_if t r).
Proof. intros. unfold get_if. follow. Qed.
Lemma follows_get_alternative : forall t r, follows (get_alternative t r) (get_alternative t r).
Proof. intros. unfold get_alternative. follow. Qed.
Lemma follows_visit : forall A (f f' : place -> exec A) r, (forall p, follows (f p) (f' p)) -> follows (visit f r) (visit f' r).
Proof. intros A f f' r F. unfold visit. apply follows_located. follow; apply F. Qed.
Hint Resolve follows_compound follows_prefix_unary follows_cast follows_pointee follows_subscript follows_holds follows_get_if
  follows_get_alternative : runs.

(* Maps, over two orders that follow one another. *)
Definition orders (less less' : precedes) : Prop := forall a b, follows (less a b) (less' a b).
Lemma orders_natural : orders natural_order natural_order.
Proof. intros a b. unfold natural_order. follow. Qed.
Lemma follows_position : forall less less' key rows i, orders less less' -> follows (position less key rows i) (position less' key rows i).
Proof.
  intros less less' key rows i O. revert i. induction rows as [|[k v] rows IH]; intros i; cbn [position]; [follow|].
  apply follows_chain; [apply O|]. intros []; [apply IH|]. apply follows_chain; [apply O|]. follow.
Qed.
Lemma follows_as_map : forall p, follows (as_map p) (as_map p).
Proof. intros. unfold as_map. follow. Qed.
Lemma follows_iterator : forall p i, follows (iterator p i) (iterator p i).
Proof. intros. unfold iterator. follow. Qed.
Hint Resolve follows_position follows_as_map follows_iterator orders_natural : runs.
Lemma follows_map_emplace : forall less less' p key row, orders less less' -> follows row row ->
  follows (map_emplace refuse layout less p key row) (map_emplace refuse layout less' p key row).
Proof. intros. unfold map_emplace. follow. Qed.
Lemma follows_map_subscript : forall less less' p key, orders less less' ->
  follows (map_subscript refuse layout less p key) (map_subscript refuse layout less' p key).
Proof. intros. unfold map_subscript. follow. Qed.
Lemma follows_map_find : forall less less' p key, orders less less' ->
  follows (map_find layout less p key) (map_find layout less' p key).
Proof. intros. unfold map_find. follow. Qed.
Lemma follows_map_erase : forall less less' p key, orders less less' ->
  follows (map_erase layout less p key) (map_erase layout less' p key).
Proof. intros. unfold map_erase. follow. Qed.
Hint Resolve follows_map_emplace follows_map_subscript follows_map_find follows_map_erase : runs.

(* Maps ordered by a comparison of the program, searched as the platform
   names, over two comparisons that follow one another. *)
Definition orders_at (less less' : precedes_at) : Prop := forall a b, follows (less a b) (less' a b).
Lemma follows_turn_digit : follows (turn_digit refuse) (turn_digit refuse).
Proof. intros s. reflexivity. Qed.
Lemma follows_consult : forall rows, follows (consult refuse rows) (consult refuse rows).
Proof.
  intros rows. unfold consult. generalize (code_width rows) 0. intros count.
  induction count as [|count IH]; intros said; cbn [turn_number]; [follow|].
  apply follows_chain; [apply follows_turn_digit|]. intros d. apply IH.
Qed.
Lemma follows_directed : forall rows ask ask' fuel spare b, (forall q, follows (ask q) (ask' q)) ->
  follows (directed refuse rows ask fuel spare b) (directed refuse rows ask' fuel spare b).
Proof.
  intros rows ask ask' fuel. induction fuel as [|fuel IH]; intros spare b A; cbn [directed]; [follow|].
  destruct (inconsistent b); [follow|]. apply follows_chain; [apply follows_consult|]. intros c. cbv zeta.
  assert (Put : forall q spare', follows (a <- ask q ; directed refuse rows ask fuel spare' (learn q a b))
                                         (a <- ask' q ; directed refuse rows ask' fuel spare' (learn q a b))).
  { intros q spare'. apply follows_chain; [apply A|]. intros a. apply IH, A. }
  destruct (question_of rows c) as [q|].
  - destruct (unanswered q b); [apply Put|]. destruct spare as [|less]; [|apply Put]. destruct (pinned b); [follow | apply Put].
  - destruct (pinned b); [follow | apply Put].
Qed.
Lemma follows_sought : forall rows ask ask', (forall q, follows (ask q) (ask' q)) ->
  follows (sought refuse rows ask) (sought refuse rows ask').
Proof. intros rows ask ask' A. unfold sought. destruct (Nat.eqb rows 0); [follow | apply follows_directed, A]. Qed.
Lemma follows_again : forall rows ask ask' b, (forall q, follows (ask q) (ask' q)) ->
  follows (again refuse rows ask b) (again refuse rows ask' b).
Proof. intros rows ask ask' b A. unfold again. destruct (Nat.eqb rows 0); [follow | apply follows_directed, A]. Qed.
Lemma follows_ask_row : forall less less' p key q, orders_at less less' -> follows (ask_row less p key q) (ask_row less' p key q).
Proof. intros less less' p key q O. unfold ask_row. apply follows_chain; [follow|]. intros r. destruct q; apply O. Qed.
Lemma follows_find_row : forall less less' p key rows, orders_at less less' ->
  follows (find_row refuse less p key rows) (find_row refuse less' p key rows).
Proof.
  intros less less' p key rows O. unfold find_row.
  apply follows_chain; [apply follows_sought; intros q; apply follows_ask_row, O | follow].
Qed.
Lemma follows_keyed : forall A k a (body body' : rv -> place -> exec A), (forall r q, follows (body r q) (body' r q)) ->
  follows (keyed layout k a body) (keyed layout k a body').
Proof. intros A k a body body' B. unfold keyed. destruct a as [v|q|q]; follow; apply B. Qed.
Lemma follows_compared_find : forall less less' p a, orders_at less less' ->
  follows (compared_find refuse layout less p a) (compared_find refuse layout less' p a).
Proof.
  intros less less' p a O. unfold compared_find. apply follows_chain; [follow|]. intros [[[o k] w] rows].
  apply follows_keyed. intros _ q. apply follows_chain; [apply follows_find_row, O | follow].
Qed.
Lemma follows_compared_emplace : forall less less' p a row row', orders_at less less' -> follows row row' ->
  follows (compared_emplace refuse layout less p a row) (compared_emplace refuse layout less' p a row').
Proof.
  intros less less' p a row row' O R. unfold compared_emplace. apply follows_chain; [follow|]. intros [[[o k] w] rows].
  apply follows_keyed. intros key q. apply follows_chain; [apply follows_find_row, O|]. intros at_.
  destruct (snd at_); [follow|].
  apply follows_chain; [follow|]. intros _. apply follows_chain; [follow|]. intros x. apply follows_chain; [follow|]. intros x'.
  apply follows_chain; [exact R|]. intros v. apply follows_chain; [follow|]. intros v'.
  apply follows_chain; [apply follows_again; intros q'; apply follows_ask_row, O | follow].
Qed.
Hint Resolve follows_compared_find follows_compared_emplace : runs.

Lemma follows_observe : forall m v, follows (observe m v) (observe m v).
Proof. intros m v. unfold observe. destruct m; follow. Qed.
Hint Resolve follows_observe : runs.
Lemma follows_append : forall p row row', (forall t, follows (row t) (row' t)) -> follows (append refuse p row) (append refuse p row').
Proof. intros p row row' R. unfold append. follow; apply R. Qed.
Lemma follows_call_method : forall m r rs, follows (call_method refuse layout m r rs) (call_method refuse layout m r rs).
Proof.
  intros m r rs. unfold call_method. destruct m; destruct rs as [|a [|b [|c rs]]]; follow;
    try (apply follows_located; intros); try (apply follows_append; intros); follow.
Qed.
Lemma follows_to_string : forall v, follows (to_string refuse v) (to_string refuse v).
Proof. intros. unfold to_string. follow. Qed.
Lemma follows_make_unique : forall t r, follows (make_unique refuse layout t r) (make_unique refuse layout t r).
Proof. intros. unfold make_unique. follow. Qed.
Lemma follows_ordering : forall f v, follows (ordering f v) (ordering f v).
Proof. intros. unfold ordering. follow. Qed.
Lemma follows_bit_width : forall v, follows (bit_width v) (bit_width v).
Proof. intros. unfold bit_width. follow. Qed.
Lemma follows_limit_max : forall t, follows (limit_max t) (limit_max t).
Proof. intros. unfold limit_max. follow. Qed.
Lemma follows_extremum : forall l x y, follows (extremum l x y) (extremum l x y).
Proof. intros. unfold extremum. follow. Qed.
Lemma follows_overflowing : forall o a b c, follows (overflowing o a b c) (overflowing o a b c).
Proof. intros. unfold overflowing. follow. Qed.
Lemma follows_swap : forall a b, follows (swap a b) (swap a b).
Proof. intros. unfold swap. follow. Qed.
Hint Resolve follows_call_method follows_to_string follows_make_unique follows_ordering follows_bit_width follows_limit_max
  follows_extremum follows_overflowing follows_swap : runs.
Lemma follows_merged : forall less less' p q fuel i j xs ys, (forall a b, follows (less a b) (less' a b)) ->
  follows (merged fuel less p q i j xs ys) (merged fuel less' p q i j xs ys).
Proof.
  intros less less' p q fuel i j xs ys L. revert i j xs ys. induction fuel as [|fuel IH]; intros i j xs ys; cbn [merged]; [follow|].
  destruct xs as [|x xs]; [follow|]. destruct ys as [|y ys]; [follow|].
  do 2 (apply follows_chain; [apply follows_part | intros]). apply follows_chain; [apply L|].
  intros []; (apply follows_chain; [apply IH | follow]).
Qed.
Lemma follows_push_all : forall p xs, follows (push_all refuse p xs) (push_all refuse p xs).
Proof.
  intros p xs. induction xs as [|x xs IH]; cbn [push_all]; [follow|]. apply follows_chain; [apply follows_append; intros; follow | intros _; exact IH].
Qed.
Hint Resolve follows_push_all : runs.
(* The test of a merge. A comparison that ended ends the same way deeper, so
   its verdict is the same, and the test lets no exception out. *)
Lemma follows_not_before : forall c c', follows c c' -> follows (not_before c) (not_before c').
Proof.
  intros c c' H s. unfold not_before. specialize (H s). destruct (c near s) as [[t [|]|t e| |]|]; cbv beta iota in *.
  - rewrite H. reflexivity.
  - rewrite H. reflexivity.
  - destruct H as [-> _]. destruct (storage_failure e); reflexivity.
  - rewrite H. reflexivity.
  - rewrite H. reflexivity.
  - exact I.
Qed.
Lemma follows_before_none : forall less less' p j count i, (forall a b, follows (less a b) (less' a b)) ->
  follows (before_none less p j i count) (before_none less' p j i count).
Proof.
  intros less less' p j count i L. revert i. induction count as [|count IH]; intros i; cbn [before_none]; [follow|].
  apply follows_chain; [|intros _; apply IH]. apply follows_not_before. unfold comes_before.
  do 2 (apply follows_chain; [apply follows_part | intros]). apply L.
Qed.
Lemma follows_sorted_range : forall less less' p n, (forall a b, follows (less a b) (less' a b)) ->
  follows (sorted_range less p n) (sorted_range less' p n).
Proof.
  intros less less' p n L. induction n as [|n IH]; cbn [sorted_range]; [follow|].
  apply follows_chain; [exact IH | intros _; apply follows_before_none, L].
Qed.
Lemma follows_merge : forall less less' a b out, (forall a b, follows (less a b) (less' a b)) ->
  follows (merge refuse less a b out) (merge refuse less' a b out).
Proof.
  intros less less' a b out L. unfold merge. follow; first [apply follows_sorted_range, L | apply follows_merged, L].
Qed.
Lemma follows_elements : forall r, follows (elements r) (elements r).
Proof. intros. unfold elements, span_places. follow. Qed.
Lemma follows_members_of : forall p, follows (members_of p) (members_of p).
Proof. intros. unfold members_of. follow. Qed.
Hint Resolve follows_elements follows_members_of : runs.

(* Control. *)
Lemma follows_then : forall m m' k k', follows m m' -> follows k k' -> follows (then_ m k) (then_ m' k').
Proof. intros m m' k k' H K. unfold then_. apply follows_chain; [exact H|]. follow. Qed.
Lemma follows_turns : forall turns turns' c c' b b' t t', turns <= turns' -> follows c c' -> follows b b' -> follows t t' ->
  follows (repeat_at turns c b t) (repeat_at turns' c' b' t').
Proof.
  induction turns as [|turns IH]; intros [|turns'] c c' b b' t t' L C B T; cbn [repeat_at]; try apply follows_diverge; [lia|].
  apply follows_chain; [exact C|]. intros []; [|follow]. apply follows_chain; [exact B|].
  intros []; try solve [follow]; (apply follows_chain; [exact T | intros _; apply IH; auto; lia]).
Qed.
Lemma follows_repeat : forall c c' b b' t t', follows c c' -> follows b b' -> follows t t' -> follows (repeat c b t) (repeat c' b' t').
Proof. intros c c' b b' t t' C B T s. exact (follows_turns near far c c' b b' t t' nearer C B T s). Qed.
Lemma follows_unrolled : forall (run run' : (list rv -> exec rv) -> list rv -> exec rv) n n' args, n <= n' ->
  (forall self self', (forall args, follows (self args) (self' args)) -> forall args, follows (run self args) (run' self' args)) ->
  follows (unrolled n run args) (unrolled n' run' args).
Proof.
  intros run run' n n' args L R. revert n' args L. induction n as [|n IH]; intros [|n'] args L; cbn [unrolled]; try apply follows_diverge; [lia|].
  apply R. intros bs. apply IH. lia.
Qed.
Lemma follows_recursive : forall (run run' : (list rv -> exec rv) -> list rv -> exec rv) args,
  (forall self self', (forall args, follows (self args) (self' args)) -> forall args, follows (run self args) (run' self' args)) ->
  follows (recursive run args) (recursive run' args).
Proof. intros run run' args R s. exact (follows_unrolled run run' near far args nearer R s). Qed.
Lemma follows_for_each : forall ps b b', (forall p, follows (b p) (b' p)) -> follows (for_each ps b) (for_each ps b').
Proof.
  intros ps b b' B. induction ps as [|p ps IH]; cbn [for_each]; [follow|]. apply follows_chain; [apply B|]. follow.
Qed.
Lemma follows_groups : forall gs gs', Forall2 follows gs gs' -> follows (run_groups gs) (run_groups gs').
Proof. intros gs gs' H. induction H; cbn [run_groups]; [follow|]. apply follows_chain; [assumption|]. follow. Qed.
Definition same_groups (gs gs' : list (list (option value) * exec control)) : Prop :=
  Forall2 (fun g g' => fst g = fst g' /\ follows (snd g) (snd g')) gs gs'.
Lemma same_bodies : forall gs gs', same_groups gs gs' -> Forall2 follows (map snd gs) (map snd gs').
Proof. intros gs gs' H. induction H as [|g g' gs gs' [_ H1] H2 IH]; cbn [map]; constructor; assumption. Qed.
Lemma follows_switch : forall v gs gs', same_groups gs gs' -> follows (switch v gs) (switch v gs').
Proof.
  intros v gs gs' H. unfold switch.
  assert (D : Forall2 follows (select_default gs) (select_default gs')).
  { induction H as [|[ls g] [ls' g'] gs gs' [E1 E2] H2 IH]; cbn [select_default fst snd] in *; [constructor|]. subst ls'.
    destruct (existsb _ ls); [constructor; [exact E2 | apply same_bodies, H2] | exact IH]. }
  assert (Sel : match select v gs, select v gs' with Some a, Some b => Forall2 follows a b | None, None => True | _, _ => False end).
  { clear D. induction H as [|[ls g] [ls' g'] gs gs' [E1 E2] H2 IH]; cbn [select fst snd] in *; [exact I|]. subst ls'.
    destruct (existsb _ ls); [constructor; [exact E2 | apply same_bodies, H2] | exact IH]. }
  destruct (select v gs), (select v gs'); try contradiction; apply follows_groups; assumption.
Qed.

End Library.
End Runs.

(* One step towards the parts of two runs of the same shape. *)
Ltac follow_step :=
  lazymatch goal with
  | |- forall _, _ => intro
  | |- follows _ _ _ (chain _ _) (chain _ _) => apply follows_chain
  | |- follows _ _ _ (with_cell _ _) (with_cell _ _) => apply follows_cell
  | |- follows _ _ _ (raise _) (raise _) => apply follows_raise; first [assumption | match goal with O : forall e, storage_failure e = false -> _ |- _ => apply O; reflexivity end]
  | |- follows _ _ _ (let _ := ?x in _) _ => cbv zeta
  | |- follows _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) => destruct x
  | |- follows _ _ _ (?f ?x) (?f' ?x) => first [solve [eauto 3 with runs] | fail]
  | |- _ => solve [eauto 3 with runs]
  end.
Ltac follow := repeat (cbv beta iota zeta; first [assumption | solve [eauto 2 with runs] | follow_step]).
#[export] Hint Resolve follows_ret follows_undefined follows_diverge follows_load follows_peek follows_store follows_part
  follows_anchor follows_acquire follows_make_shared follows_of_option follows_read follows_copy follows_obtain
  follows_initialize follows_into follows_store_converted follows_assign_from follows_truthy follows_integer follows_order_int
  follows_equality follows_binary follows_compound follows_prefix_unary follows_cast follows_pointee follows_subscript
  follows_holds follows_get_if follows_get_alternative follows_position follows_as_map follows_iterator orders_natural
  follows_map_emplace follows_map_subscript follows_map_find follows_map_erase follows_compared_find follows_compared_emplace
  follows_observe follows_call_method
  follows_to_string follows_make_unique follows_ordering follows_bit_width follows_limit_max follows_extremum
  follows_overflowing follows_swap follows_elements follows_members_of : runs.

(* A function that is passed to itself ends when its body does, on a self that
   is the function. The body has to answer alike however deep its calls go. *)
Definition uniform (body : (list rv -> exec rv) -> list rv -> exec rv) : Prop := forall near far, near <= far ->
  forall self self', (forall args, follows (fun _ => True) near far (self args) (self' args)) ->
  forall args, follows (fun _ => True) near far (body self args) (body self' args).
Lemma wp_recursive : forall body args Q E s, uniform body -> wp (body (recursive body) args) Q E s -> wp (recursive body args) Q E s.
Proof.
  intros body args Q E s U [o [[n R] H]]. exists o. split; [|exact H]. exists (S n). intros [|d] L; [lia|]. unfold recursive. cbn [unrolled].
  assert (N : d <= S d) by lia.
  pose proof (U d (S d) N (recursive body) (unrolled d body)
    (fun bs u => follows_unrolled (fun _ => True) d (S d) N body body d d bs (le_n d) (U d (S d) N) u) args s) as F.
  rewrite (R d ltac:(lia)) in F. destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.
