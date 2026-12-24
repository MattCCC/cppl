(* A change of storage decisions can interrupt a library operation.
   At equal depth, executions which proceed agree on the entire heap,
   the operation clock and the result, including after a recursive call. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxAllocationAgreement.
Import ListNotations.
Local Open Scope exec_scope.

Create HintDb pairs discriminated.
#[export] Hint Constants Opaque : pairs.
#[export] Hint Extern 0 (agrees _ ?m ?m) => apply same_execution : pairs.
#[export] Hint Resolve agree_acquire : pairs.

Ltac pair_step :=
  lazymatch goal with
  | |- forall _, _ => intro
  | |- agrees _ (chain _ _) (chain _ _) => apply agree_chain
  | |- agrees _ (with_cell _ _) (with_cell _ _) => apply agree_cell
  | |- agrees _ (match ?x with _ => _ end) (match ?x with _ => _ end) => destruct x
  | |- _ => solve [eauto 3 with pairs]
  end.
Ltac pair_up := repeat (cbv beta iota zeta; first [assumption | solve [eauto 2 with pairs] | pair_step]).

Set Default Proof Using "Type".
Section Library.
Variables E F : platform.
Variable d : nat.
Variable layout : sym -> option (list (sym * rty * option value)).

Lemma agree_make_shared : agrees d (make_shared E) (make_shared F).
Proof. unfold make_shared. apply agree_chain; [apply agree_acquire|]. intros _. apply same_execution. Qed.
Hint Resolve agree_make_shared : pairs.

Lemma agree_spanned : forall A r (k k' : rv -> exec A), (forall r', agrees d (k r') (k' r')) -> agrees d (spanned r k) (spanned r k').
Proof. intros A r k k' K. unfold spanned. destruct r as [w|p|p]; try apply K. destruct w; try apply K. apply agree_cell. intros p. apply K. Qed.
Lemma agree_located : forall A r (k k' : place -> exec A), (forall p, agrees d (k p) (k' p)) -> agrees d (located r k) (located r k').
Proof. intros A r k k' K. unfold located. destruct r; [apply agree_cell; exact K | apply K | apply K]. Qed.
Lemma agree_copy : forall v, agrees d (copy E v) (copy F v).
Proof. intros v. unfold copy. pair_up. Qed.
Hint Resolve agree_copy : pairs.
Lemma agree_obtain : forall r, agrees d (obtain E r) (obtain F r).
Proof. intros r. unfold obtain. pair_up. Qed.
Hint Resolve agree_obtain : pairs.
Lemma agree_initialize : forall t v, agrees d (initialize E layout t v) (initialize F layout t v).
Proof. intros t v. unfold initialize. pair_up. Qed.
Hint Resolve agree_initialize : pairs.
Lemma agree_into : forall t r, agrees d (into E layout t r) (into F layout t r).
Proof. intros t r. unfold into. pair_up. Qed.
Hint Resolve agree_into : pairs.
Lemma agree_reference : forall A t r (k k' : place -> exec A), (forall p, agrees d (k p) (k' p)) ->
  agrees d (bind_reference E layout t r k) (bind_reference F layout t r k').
Proof. intros A t r k k' K. unfold bind_reference. pair_up; apply K. Qed.
Lemma agree_assign_from : forall p r, agrees d (assign_from E layout p r) (assign_from F layout p r).
Proof. intros p r. unfold assign_from. pair_up. Qed.
Hint Resolve agree_assign_from : pairs.
Lemma agree_binary : forall o x y, agrees d (binary E o x y) (binary F o x y).
Proof. intros o x y. unfold binary. destruct o; pair_up. Qed.
Hint Resolve agree_binary : pairs.
Lemma agree_compound : forall o p r, agrees d (compound E layout o p r) (compound F layout o p r).
Proof. intros. unfold compound. pair_up. Qed.
Hint Resolve agree_compound : pairs.
Lemma agree_visit : forall A (f f' : place -> exec A) r, (forall p, agrees d (f p) (f' p)) -> agrees d (visit f r) (visit f' r).
Proof. intros A f f' r V. unfold visit. apply agree_located. pair_up; apply V. Qed.
Definition orders (less less' : precedes) : Prop := forall a b, agrees d (less a b) (less' a b).
Lemma orders_natural : orders natural_order natural_order.
Proof. intros a b. apply same_execution. Qed.
Hint Resolve orders_natural : pairs.

Lemma agree_position : forall less less' key rows i, orders less less' -> agrees d (position less key rows i) (position less' key rows i).
Proof.
  intros less less' key rows i O. revert i. induction rows as [|[k v] rows IH]; intros i; cbn [position]; [pair_up|].
  apply agree_chain; [apply O|]. intros []; [apply IH|]. apply agree_chain; [apply O|]. pair_up.
Qed.
Hint Resolve agree_position : pairs.
Lemma agree_map_emplace : forall less less' p key row, orders less less' ->
  agrees d (map_emplace E layout less p key row) (map_emplace F layout less' p key row).
Proof. intros. unfold map_emplace. pair_up. Qed.
Hint Resolve agree_map_emplace : pairs.
Lemma agree_map_subscript : forall less less' p key, orders less less' ->
  agrees d (map_subscript E layout less p key) (map_subscript F layout less' p key).
Proof. intros. unfold map_subscript. pair_up. Qed.
Hint Resolve agree_map_subscript : pairs.
Lemma agree_map_find : forall less less' p key, orders less less' ->
  agrees d (map_find layout less p key) (map_find layout less' p key).
Proof. intros. unfold map_find. pair_up. Qed.
Hint Resolve agree_map_find : pairs.
Lemma agree_map_erase : forall less less' p key, orders less less' ->
  agrees d (map_erase layout less p key) (map_erase layout less' p key).
Proof. intros. unfold map_erase. pair_up. Qed.
Hint Resolve agree_map_erase : pairs.

(* The search of a map that a class of the program orders reads which
   comparison comes next from the platform, so two platforms agree on it when
   they name the same turns; their storage decisions may differ. *)
Section Search.
Hypothesis turns : forall n, turn F n = turn E n.
Definition orders_at (less less' : precedes_at) : Prop := forall a b, agrees d (less a b) (less' a b).
Lemma agree_turn_digit : agrees d (turn_digit E) (turn_digit F).
Proof using turns. intros s. left. unfold turn_digit. rewrite turns. reflexivity. Qed.
Lemma agree_consult : forall rows, agrees d (consult E rows) (consult F rows).
Proof using turns.
  intros rows. unfold consult. generalize (code_width rows) 0. intros count.
  induction count as [|count IH]; intros said; cbn [turn_number]; [apply same_execution|].
  apply agree_chain; [apply agree_turn_digit|]. intros c. apply IH.
Qed.
Lemma agree_directed : forall rows ask ask' fuel spare b, (forall q, agrees d (ask q) (ask' q)) ->
  agrees d (directed E rows ask fuel spare b) (directed F rows ask' fuel spare b).
Proof using turns.
  intros rows ask ask' fuel. induction fuel as [|fuel IH]; intros spare b A; cbn [directed]; [apply same_execution|].
  destruct (inconsistent b); [apply same_execution|]. apply agree_chain; [apply agree_consult|]. intros c. cbv zeta.
  assert (Put : forall q spare', agrees d (a <- ask q ; directed E rows ask fuel spare' (learn q a b))
                                          (a <- ask' q ; directed F rows ask' fuel spare' (learn q a b))).
  { intros q spare'. apply agree_chain; [apply A|]. intros a. apply IH, A. }
  destruct (question_of rows c) as [q|].
  - destruct (unanswered q b); [apply Put|]. destruct spare as [|fewer]; [|apply Put].
    destruct (pinned b); [apply same_execution | apply Put].
  - destruct (pinned b); [apply same_execution | apply Put].
Qed.
Lemma agree_sought : forall rows ask ask', (forall q, agrees d (ask q) (ask' q)) ->
  agrees d (sought E rows ask) (sought F rows ask').
Proof using turns. intros rows ask ask' A. unfold sought. destruct (Nat.eqb rows 0); [apply same_execution | apply agree_directed, A]. Qed.
Lemma agree_again : forall rows ask ask' b, (forall q, agrees d (ask q) (ask' q)) ->
  agrees d (again E rows ask b) (again F rows ask' b).
Proof using turns. intros rows ask ask' b A. unfold again. destruct (Nat.eqb rows 0); [apply same_execution | apply agree_directed, A]. Qed.
Lemma agree_ask_row : forall less less' p key q, orders_at less less' -> agrees d (ask_row less p key q) (ask_row less' p key q).
Proof. intros less less' p key q O. unfold ask_row. apply agree_chain; [apply same_execution|]. intros r. destruct q; apply O. Qed.
Lemma agree_find_row : forall less less' p key rows, orders_at less less' ->
  agrees d (find_row E less p key rows) (find_row F less' p key rows).
Proof using turns.
  intros less less' p key rows O. unfold find_row.
  apply agree_chain; [apply agree_sought; intros q; apply agree_ask_row, O | intros b; apply same_execution].
Qed.
Lemma agree_keyed : forall A k a (body body' : rv -> place -> exec A), (forall r q, agrees d (body r q) (body' r q)) ->
  agrees d (keyed layout k a body) (keyed layout k a body').
Proof.
  intros A k a body body' B. unfold keyed. destruct a as [v|q|q].
  - apply agree_chain; [apply same_execution|]. intros v'. apply agree_cell. intros q. apply B.
  - apply agree_chain; [apply same_execution|]. intros v. destruct (has_type k v); [apply B | apply same_execution].
  - apply agree_chain; [apply same_execution|]. intros v. destruct (has_type k v); [apply B | apply same_execution].
Qed.
Lemma agree_compared_find : forall less less' p a, orders_at less less' ->
  agrees d (compared_find E layout less p a) (compared_find F layout less' p a).
Proof using turns.
  intros less less' p a O. unfold compared_find. apply agree_chain; [apply same_execution|]. intros [[[o k] w] rows].
  apply agree_keyed. intros _ q. apply agree_chain; [apply agree_find_row, O | intros at_; apply same_execution].
Qed.
Lemma agree_compared_emplace : forall less less' p a row row', orders_at less less' -> agrees d row row' ->
  agrees d (compared_emplace E layout less p a row) (compared_emplace F layout less' p a row').
Proof using turns.
  intros less less' p a row row' O R. unfold compared_emplace. apply agree_chain; [apply same_execution|]. intros [[[o k] w] rows].
  apply agree_keyed. intros key q. apply agree_chain; [apply agree_find_row, O|]. intros at_.
  destruct (snd at_); [apply same_execution|].
  apply agree_chain; [apply agree_acquire|]. intros _. apply agree_chain; [apply agree_obtain|]. intros x.
  apply agree_chain; [apply same_execution|]. intros x'.
  apply agree_chain; [exact R|]. intros v. apply agree_chain; [apply same_execution|]. intros v'.
  apply agree_chain; [apply agree_again; intros q'; apply agree_ask_row, O | intros b; apply same_execution].
Qed.
End Search.

End Library.

#[export] Hint Resolve agree_make_shared agree_copy agree_obtain
  agree_initialize agree_into agree_assign_from agree_binary agree_compound orders_natural
  agree_position agree_map_emplace agree_map_subscript agree_map_find agree_map_erase : pairs.
