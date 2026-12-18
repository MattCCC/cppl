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

End Library.

#[export] Hint Resolve agree_make_shared agree_copy agree_obtain
  agree_initialize agree_into agree_assign_from agree_binary agree_compound orders_natural
  agree_position agree_map_emplace agree_map_subscript agree_map_find agree_map_erase : pairs.
