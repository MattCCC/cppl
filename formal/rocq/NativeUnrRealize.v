(* The evaluator's outcome is reached by the machine. A computation of the
   evaluator is realized by a program when, wherever the computation returns, the
   machine comes from the program to what follows it, with the same value and
   the same store, and wherever it throws, the machine is unwinding that
   exception in that store. It comes there whatever is picked on the way
   (NativeUnrMachine.leads): the evaluator has one order for a group the
   machine takes in any, and its outcome is that of them all. The machine is
   started in any frame and with any continuation, so the statement composes;
   nothing is said where the evaluator found no meaning or did not look far
   enough.

   An exception for want of storage has its cause on the way: the platform
   refused a request made there. *)
From Stdlib Require Import String List ZArith Ascii Bool Arith Lia DecimalString DecimalZ.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeUnrMachine.
From CppL Require NativeUnrLibrary NativeCxxSortedMerge.
Module L := NativeUnrLibrary.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Create HintDb realizing discriminated.
#[export] Hint Constants Opaque : realizing.

Lemma caused_within : forall E e before es after, caused E es e -> caused E (before ++ es ++ after) e.
Proof.
  intros E e before es after (op & i & ds & I & S). exists op, i, ds. split; [|exact S].
  apply in_or_app. right. apply in_or_app. left. exact I.
Qed.

Section Realize.
(* The platform the machine asks, and the evaluator's: it answers alike but for
   the order of operands. *)
Variables platform_ evaluator : platform.
Hypothesis alike : forall op i ds, serve evaluator op i ds = serve platform_ op i ds.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Variable near : nat.
Local Abbreviation leads := (leads platform_ enter open).
Local Abbreviation comes := (comes platform_ enter open).

Definition paid (e : exception_kind) (es : list event) : Prop := storage_failure e = true -> caused platform_ es e.
Lemma paid_lasting : forall e, lasting (paid e).
Proof. intros e before es after P S. apply caused_within, P, S. Qed.

Definition reaches {A} (o : option (outcome state A)) (p : L.prog A) (s : state) : Prop :=
  match o with
  | Some (Returned t a) => forall k K, comes (Running (p k) K s) (Running (k a) K t)
  | Some (Raised t e) => forall k K, leads (paid e) (Running (p k) K s) (Unwound e K t)
  | _ => True
  end.
Definition realizes {A} (m : exec A) (p : L.prog A) : Prop := forall s, reaches (m near s) p s.

(* One operation, the same whatever is picked. *)
Ltac forth := eapply comes_step; [intros ?; reflexivity|].
Ltac forth_paid := eapply leads_step; [apply paid_lasting | intros ?; reflexivity|].
Ltac lastly := eapply comes_one; intros ?; reflexivity.

Lemma realizes_ret : forall A (a : A), realizes (ret a) (L.done a).
Proof. intros A a s k K. apply Arrived. exact I. Qed.
Lemma realizes_undefined : forall A (p : L.prog A), realizes undefined p.
Proof. intros A p s. exact I. Qed.
Lemma realizes_diverge : forall A (p : L.prog A), realizes diverge p.
Proof. intros A p s. exact I. Qed.
Lemma realizes_throw : forall A e, storage_failure e = false -> realizes (A := A) (raise e) (L.throw e).
Proof.
  intros A e H s k K. eapply leads_one; [intros pick; reflexivity | intros S; congruence].
Qed.
Lemma realizes_sequel : forall A B (m : exec A) (p : L.prog A) (f : A -> exec B) (q : A -> L.prog B),
  realizes m p -> (forall a, realizes (f a) (q a)) -> realizes (chain m f) (L.sequel p q).
Proof.
  intros A B m p f q M F s. unfold chain. specialize (M s). destruct (m near s) as [[t a|t e| |]|]; try exact I.
  - specialize (F a t). destruct (f a near t) as [[u b|u e| |]|]; try exact I; intros k K.
    + exact (comes_trans _ _ _ _ _ _ (M (fun x => q x k) K) (F k K)).
    + exact (leads_before _ _ _ _ _ _ _ (paid_lasting e) (M (fun x => q x k) K) (F k K)).
  - intros k K. exact (M (fun x => q x k) K).
Qed.
Lemma realizes_catching : forall A (m : exec A) p h h', realizes m p ->
  (forall e, match h e, h' e with Some k, Some q => realizes k q | None, None => True | _, _ => False end) ->
  realizes (catching m h) (L.catching p h').
Proof.
  intros A m p h h' M H s. unfold catching. specialize (M s). destruct (m near s) as [[t a|t e| |]|]; try exact I.
  - intros k K. forth.
    eapply comes_trans; [exact (M (fun a => Leave (k a)) (Handler (fun e => match h' e with Some c => Some (c k) | None => None end) :: K))|].
    lastly.
  - specialize (H e). destruct (h e) as [c|] eqn:Eh; destruct (h' e) as [q|] eqn:Eh'; try contradiction.
    + specialize (H t). destruct (c near t) as [[u b|u f| |]|]; try exact I; intros k K;
        specialize (M (fun a => Leave (k a)) (Handler (fun e => match h' e with Some c => Some (c k) | None => None end) :: K)).
      * forth. eapply comes_trans; [exact (leads_comes _ _ _ _ _ _ M)|].
        eapply comes_step; [intros pick; cbn [step unwind]; rewrite Eh'; reflexivity | exact (H k K)].
      * forth_paid. eapply leads_before; [apply paid_lasting | exact (leads_comes _ _ _ _ _ _ M) |].
        eapply leads_step; [apply paid_lasting | intros pick; cbn [step unwind]; rewrite Eh'; reflexivity | exact (H k K)].
    + intros k K. forth_paid.
      eapply leads_behind; [apply paid_lasting
        | exact (M (fun a => Leave (k a)) (Handler (fun e => match h' e with Some c => Some (c k) | None => None end) :: K)) |].
      eapply comes_one. intros pick. cbn [step unwind]. rewrite Eh'. reflexivity.
Qed.
Lemma realizes_quiet : forall A (m : exec A) p, realizes m p -> realizes (quiet m) (L.quiet p).
Proof.
  intros A m p M s. unfold quiet. specialize (M s). destruct (m near s) as [[t a|t e| |]|]; try exact I.
  intros k K. forth. eapply comes_trans; [exact (M (fun a => Leave (k a)) (Noexcept :: K))|]. lastly.
Qed.
Lemma realizes_cell : forall A v (m : place -> exec A) p, (forall q, realizes (m q) (p q)) ->
  realizes (with_cell v m) (L.with_cell v p).
Proof.
  intros A v m p M s. unfold with_cell. specialize (M (at_cell (next s)) (born v s)). unfold born in M.
  destruct (m _ _ _) as [[t a|t e| |]|]; try exact I.
  - destruct (release (next s) t) as [t'|] eqn:R; [|exact I]. intros k K. forth.
    eapply comes_trans; [exact (M (fun a => Leave (k a)) (Automatic (next s) :: K))|].
    eapply comes_one. intros pick. cbn [step perform]. rewrite R. reflexivity.
  - destruct (release (next s) t) as [t'|] eqn:R; [|exact I]. intros k K. forth_paid.
    eapply leads_behind; [apply paid_lasting | exact (M (fun a => Leave (k a)) (Automatic (next s) :: K)) |].
    eapply comes_one. intros pick. cbn [step unwind]. rewrite R. reflexivity.
Qed.
Lemma realizes_destroying : forall A d q (m : exec A) p, realizes d q -> realizes m p -> realizes (destroying d m) (L.destroying q p).
Proof.
  intros A d q m p D M s. unfold destroying. specialize (M s). destruct (m near s) as [[t a|t e| |]|]; try exact I.
  - pose proof (realizes_quiet _ _ _ D t) as Q. unfold quiet in Q. destruct (d near t) as [[u []|u f| |]|]; try exact I.
    intros k K. forth.
    eapply comes_trans; [exact (M (fun a => Leave (L.quiet q (fun _ => k a))) (Destructor (q (fun _ => Cleaned)) :: K))|].
    forth. exact (Q (fun _ => k a) K).
  - specialize (D t). destruct (d near t) as [[u []|u f| |]|]; try exact I.
    intros k K. forth_paid.
    eapply leads_behind; [apply paid_lasting
      | exact (M (fun a => Leave (L.quiet q (fun _ => k a))) (Destructor (q (fun _ => Cleaned)) :: K)) |].
    forth. eapply comes_trans; [exact (D (fun _ => Cleaned) (Unwinding e :: K))|]. lastly.
Qed.

(* One operation on the store. *)
Ltac one := let k := fresh in let K := fresh in intros k K; eapply comes_one; intros ?; cbn [step perform].
Lemma realizes_load : forall p, realizes (load p) (L.load p).
Proof.
  intros p s. unfold load, reaches. destruct (fetch (memory s) p) as [v|] eqn:F; [|exact I].
  destruct v; try exact I; one; unfold L.load; cbn [perform]; rewrite F; reflexivity.
Qed.
Lemma realizes_peek : forall p, realizes (peek p) (L.peek p).
Proof.
  intros p s. unfold peek, reaches. destruct (fetch (memory s) p) as [v|] eqn:F; [|exact I]. one.
  unfold L.peek. cbn [perform]. rewrite F. reflexivity.
Qed.
Lemma realizes_store : forall b p v, realizes (store b p v) (L.store b p v).
Proof.
  intros b p v s. unfold store, reaches. destruct (assign b (memory s) p v) as [M|] eqn:F; [|exact I]. one.
  unfold L.store. cbn [perform]. rewrite F. reflexivity.
Qed.
Lemma realizes_part : forall p i, realizes (part p i) (L.part p i).
Proof.
  intros p i s. unfold part, reaches. destruct (lookup (root p) (memory s)) as [c|] eqn:F; [|exact I].
  destruct (current p c) eqn:C; [|exact I]. one. unfold L.part. cbn [perform]. rewrite F, C. reflexivity.
Qed.
Lemma realizes_anchor : forall p, realizes (anchor p) (L.anchor p).
Proof.
  intros p s. unfold anchor, reaches. destruct (lookup (root p) (memory s)) as [c|] eqn:F; [|exact I].
  destruct (current p c) eqn:C; [|exact I]. one. unfold L.anchor. cbn [perform]. rewrite F, C. reflexivity.
Qed.
Lemma realizes_acquire : forall ds, realizes (acquire evaluator ds) (L.acquire ds).
Proof.
  intros ds s. unfold acquire, reaches. rewrite alike. destruct (serve platform_ (next s) 0 ds) as [e|] eqn:F.
  - intros k K. eapply leads_one.
    + intros pick. unfold L.acquire. cbn [step perform]. rewrite F. reflexivity.
    + intros _. exists (next s), 0, ds. split; [left; reflexivity | exact F].
  - one. unfold L.acquire. cbn [perform]. rewrite F. reflexivity.
Qed.
Lemma realizes_make_shared : realizes (make_shared evaluator) L.make_shared.
Proof.
  apply realizes_sequel; [apply realizes_acquire|]. intros _ s k K. lastly.
Qed.

Hint Resolve realizes_ret realizes_undefined realizes_diverge realizes_load realizes_peek realizes_store realizes_part
  realizes_anchor realizes_acquire realizes_make_shared : realizing.

(* One step into two texts of the same shape. *)
Ltac realize_step :=
  lazymatch goal with
  | |- forall _, _ => intro
  | |- realizes undefined _ => apply realizes_undefined
  | |- realizes (chain _ _) (L.sequel _ _) => apply realizes_sequel
  | |- realizes (with_cell _ _) (L.with_cell _ _) => apply realizes_cell
  | |- realizes (raise _) (L.throw _) => apply realizes_throw; reflexivity
  | |- realizes (let _ := ?x in _) _ => cbv zeta
  | |- realizes (match ?x with _ => _ end) (match ?x with _ => _ end) => destruct x
  | |- _ => solve [eauto 3 with realizing]
  end.
Ltac realize := repeat (cbv beta iota zeta; first [assumption | solve [eauto 2 with realizing] | realize_step]).

Lemma realizes_given : forall A op (o : option A), realizes (of_option o) (L.given op o).
Proof. intros A op o. unfold of_option, L.given. realize. Qed.
Lemma realizes_read : forall r, realizes (read r) (L.read r).
Proof. intros r. unfold read, L.read. realize. Qed.
Lemma realizes_spanned : forall A r (k : rv -> exec A) k', (forall q, realizes (k q) (k' q)) -> realizes (spanned r k) (L.spanned r k').
Proof.
  intros A r k k' K. unfold spanned, L.spanned. destruct r as [w|p|p]; try apply K. destruct w; try apply K.
  apply realizes_cell. intros p. apply K.
Qed.
Lemma realizes_located : forall A r (k : place -> exec A) k', (forall p, realizes (k p) (k' p)) -> realizes (located r k) (L.located r k').
Proof. intros A r k k' K. unfold located, L.located. destruct r; [apply realizes_cell; exact K | apply K | apply K]. Qed.
Hint Resolve realizes_given realizes_read : realizing.
Lemma realizes_copy : forall v, realizes (copy evaluator v) (L.copy v).
Proof. intros v. unfold copy, L.copy. realize. Qed.
Hint Resolve realizes_copy : realizing.
Lemma realizes_obtain : forall r, realizes (obtain evaluator r) (L.obtain r).
Proof. intros r. unfold obtain, L.obtain. realize. Qed.
Hint Resolve realizes_obtain : realizing.

Section Library.
Variable layout : sym -> option (list (sym * rty * option value)).

Lemma realizes_initialize : forall t v, realizes (initialize evaluator layout t v) (L.initialize layout t v).
Proof. intros t v. unfold initialize, L.initialize. realize. Qed.
Hint Resolve realizes_initialize : realizing.
Lemma realizes_into : forall t r, realizes (into evaluator layout t r) (L.into layout t r).
Proof. intros t r. unfold into, L.into. realize. Qed.
Hint Resolve realizes_into : realizing.
Lemma realizes_reference : forall A t r (k : place -> exec A) k', (forall p, realizes (k p) (k' p)) ->
  realizes (bind_reference evaluator layout t r k) (L.bind_reference layout t r k').
Proof. intros A t r k k' K. unfold bind_reference, L.bind_reference. realize; apply K. Qed.
Lemma realizes_store_converted : forall p v, realizes (store_converted layout p v) (L.store_converted layout p v).
Proof. intros p v. unfold store_converted, L.store_converted. realize. Qed.
Hint Resolve realizes_store_converted : realizing.
Lemma realizes_assign_from : forall p r, realizes (assign_from evaluator layout p r) (L.assign_from layout p r).
Proof. intros p r. unfold assign_from, L.assign_from. realize. Qed.
Lemma realizes_truthy : forall v, realizes (truthy v) (L.truthy v).
Proof. intros v. unfold truthy, L.truthy. realize. Qed.
Lemma realizes_integer : forall o, realizes (integer o) (L.integer o).
Proof. intros [[k z]|]; [apply realizes_ret|apply realizes_undefined]. Qed.
Hint Resolve realizes_assign_from realizes_truthy realizes_integer : realizing.
Lemma realizes_order_int : forall k x l y, realizes (order_int k x l y) (L.order_int k x l y).
Proof. intros. unfold order_int, L.order_int. realize. Qed.
Lemma realizes_same_pointer : forall a b, realizes (same_pointer a b) (L.same_pointer a b).
Proof. intros. unfold same_pointer, L.same_pointer. realize. Qed.
Hint Resolve realizes_same_pointer : realizing.
Lemma realizes_equality : forall x y, realizes (equality x y) (L.equality x y).
Proof. intros x y. unfold equality, L.equality. realize. Qed.
Hint Resolve realizes_order_int realizes_equality : realizing.
Lemma realizes_binary : forall o x y, realizes (binary evaluator o x y) (L.binary o x y).
Proof.
  intros o x y. unfold binary, L.binary. destruct o; realize.
  all: destruct x; try apply realizes_undefined.
  all: destruct y; try apply realizes_undefined; try apply realizes_integer; realize.
  all: try (apply realizes_sequel; realize).
  all: match goal with |- realizes (if ?b then _ else _) _ =>
    destruct b; first [apply realizes_ret|apply realizes_undefined] end.
Qed.
Hint Resolve realizes_binary : realizing.
Lemma realizes_compound : forall o p r, realizes (compound evaluator layout o p r) (L.compound layout o p r).
Proof. intros. unfold compound, L.compound. realize. Qed.
Lemma realizes_prefix_unary : forall o v, realizes (prefix_unary o v) (L.prefix_unary o v).
Proof. intros. unfold prefix_unary, L.prefix_unary. realize. Qed.
Lemma realizes_cast : forall t v, realizes (cast t v) (L.cast t v).
Proof. intros. unfold cast, L.cast. realize. Qed.
Lemma realizes_pointee : forall r, realizes (pointee r) (L.pointee r).
Proof. intros. unfold pointee, L.pointee. realize. Qed.
Lemma realizes_subscript : forall r i, realizes (subscript r i) (L.subscript r i).
Proof. intros. unfold subscript, L.subscript. realize. Qed.
Lemma realizes_holds : forall t r, realizes (holds t r) (L.holds t r).
Proof. intros. unfold holds, L.holds. realize. Qed.
Lemma realizes_get_if : forall t r, realizes (get_if t r) (L.get_if t r).
Proof. intros. unfold get_if, L.get_if. realize. Qed.
Lemma realizes_get_alternative : forall t r, realizes (get_alternative t r) (L.get_alternative t r).
Proof. intros. unfold get_alternative, L.get_alternative. realize. Qed.
Hint Resolve realizes_compound realizes_prefix_unary realizes_cast realizes_pointee realizes_subscript realizes_holds
  realizes_get_if realizes_get_alternative : realizing.

(* Maps, over orders that are realized. *)
Definition orders (less : precedes) (less' : L.precedes) : Prop := forall a b, realizes (less a b) (less' a b).
Lemma orders_natural : orders natural_order L.natural_order.
Proof. intros a b. unfold natural_order, L.natural_order. realize. Qed.
Lemma realizes_position : forall less less' key rows i, orders less less' -> realizes (position less key rows i) (L.position less' key rows i).
Proof.
  intros less less' key rows i O. revert i. induction rows as [|[k v] rows IH]; intros i; cbn [position L.position]; [realize|].
  apply realizes_sequel; [apply O|]. intros []; [apply IH|]. apply realizes_sequel; [apply O|]. realize.
Qed.
Lemma realizes_as_map : forall p, realizes (as_map p) (L.as_map p).
Proof. intros. unfold as_map, L.as_map. realize. Qed.
Lemma realizes_iterator : forall p i, realizes (iterator p i) (L.iterator p i).
Proof. intros. unfold iterator, L.iterator. realize. Qed.
Hint Resolve realizes_position realizes_as_map realizes_iterator orders_natural : realizing.
Lemma realizes_map_emplace : forall less less' p key row row', orders less less' -> realizes row row' ->
  realizes (map_emplace evaluator layout less p key row) (L.map_emplace layout less' p key row').
Proof. intros. unfold map_emplace, L.map_emplace. realize. Qed.
Lemma realizes_map_subscript : forall less less' p key, orders less less' ->
  realizes (map_subscript evaluator layout less p key) (L.map_subscript layout less' p key).
Proof. intros. unfold map_subscript, L.map_subscript. realize. Qed.
Lemma realizes_map_find : forall less less' p key, orders less less' -> realizes (map_find layout less p key) (L.map_find layout less' p key).
Proof. intros. unfold map_find, L.map_find. realize. Qed.
Lemma realizes_map_erase : forall less less' p key, orders less less' -> realizes (map_erase layout less p key) (L.map_erase layout less' p key).
Proof. intros. unfold map_erase, L.map_erase. realize. Qed.
Hint Resolve realizes_map_emplace realizes_map_subscript realizes_map_find realizes_map_erase : realizing.

(* Maps that a function of the program orders. A search reads a number of the
   platform by whether it is odd, so the evaluator's platform and the
   machine's name the same comparisons where their numbers are odd at the
   same counters. *)
Section Search.
Hypothesis digits_alike : forall n, Nat.modulo (turn evaluator n) 2 = Nat.modulo (turn platform_ n) 2.

Definition orders_at (less : precedes_at) (less' : L.precedes_at) : Prop := forall a b, realizes (less a b) (less' a b).
Lemma realizes_turn_digit : realizes (turn_digit evaluator) L.turn_digit.
Proof. intros s. unfold reaches, turn_digit. intros k K. rewrite digits_alike. lastly. Qed.
Lemma realizes_turn_number : forall count said, realizes (turn_number evaluator count said) (L.turn_number count said).
Proof.
  induction count as [|count IH]; intros said; cbn [turn_number L.turn_number]; [apply realizes_ret|].
  apply realizes_sequel; [apply realizes_turn_digit | intros d; apply IH].
Qed.
Lemma realizes_consult : forall rows, realizes (consult evaluator rows) (L.consult rows).
Proof. intros rows. unfold consult, L.consult. apply realizes_turn_number. Qed.
Lemma realizes_directed : forall rows ask ask', (forall q, realizes (ask q) (ask' q)) ->
  forall fuel spare b, realizes (directed evaluator rows ask fuel spare b) (L.directed rows ask' fuel spare b).
Proof.
  intros rows ask ask' A. induction fuel as [|fuel IH]; intros spare b; cbn [directed L.directed]; [apply realizes_undefined|].
  destruct (inconsistent b); [apply realizes_undefined|].
  apply realizes_sequel; [apply realizes_consult|]. intros c. cbv zeta.
  assert (Put : forall q more, realizes (chain (ask q) (fun a => directed evaluator rows ask fuel more (learn q a b)))
                                        (L.sequel (ask' q) (fun a => L.directed rows ask' fuel more (learn q a b)))).
  { intros q more. apply realizes_sequel; [apply A | intros a; apply IH]. }
  assert (Rest : forall more,
    realizes (if pinned b then ret b else chain (ask (fallback b)) (fun a => directed evaluator rows ask fuel more (learn (fallback b) a b)))
             (if pinned b then L.done b
              else L.sequel (ask' (fallback b)) (fun a => L.directed rows ask' fuel more (learn (fallback b) a b)))).
  { intros more. destruct (pinned b); [apply realizes_ret | apply Put]. }
  destruct (question_of rows c) as [q|]; [|apply Rest].
  destruct (unanswered q b); [apply Put|]. destruct spare as [|less]; [apply Rest | apply Put].
Qed.
Lemma realizes_sought : forall rows ask ask', (forall q, realizes (ask q) (ask' q)) ->
  realizes (sought evaluator rows ask) (L.sought rows ask').
Proof.
  intros rows ask ask' A. unfold sought, L.sought. destruct (Nat.eqb rows 0); [apply realizes_ret | apply realizes_directed, A].
Qed.
Lemma realizes_again : forall rows ask ask' b, (forall q, realizes (ask q) (ask' q)) ->
  realizes (again evaluator rows ask b) (L.again rows ask' b).
Proof.
  intros rows ask ask' b A. unfold again, L.again. destruct (Nat.eqb rows 0); [apply realizes_ret | apply realizes_directed, A].
Qed.
Lemma realizes_ask_row : forall less less' p key q, orders_at less less' ->
  realizes (ask_row less p key q) (L.ask_row less' p key q).
Proof.
  intros less less' p key q O. unfold ask_row, L.ask_row. apply realizes_sequel; [apply realizes_part|].
  intros r. destruct q; apply O.
Qed.
Lemma realizes_find_row : forall less less' p key rows, orders_at less less' ->
  realizes (find_row evaluator less p key rows) (L.find_row less' p key rows).
Proof.
  intros less less' p key rows O. unfold find_row, L.find_row.
  apply realizes_sequel; [apply realizes_sought; intros q; apply realizes_ask_row, O | intros b; apply realizes_ret].
Qed.
Lemma realizes_keyed : forall A k a (body : rv -> place -> exec A) (body' : rv -> place -> L.prog A),
  (forall key q, realizes (body key q) (body' key q)) -> realizes (keyed layout k a body) (L.keyed layout k a body').
Proof.
  intros A k a body body' B. unfold keyed, L.keyed. destruct a as [v|q|q].
  - apply realizes_sequel; [apply realizes_given|]. intros w. apply realizes_cell. intros q. apply B.
  - apply realizes_sequel; [apply realizes_load|]. intros v. destruct (has_type k v); [apply B | apply realizes_undefined].
  - apply realizes_sequel; [apply realizes_load|]. intros v. destruct (has_type k v); [apply B | apply realizes_undefined].
Qed.
Lemma realizes_compared_find : forall less less' p a, orders_at less less' ->
  realizes (compared_find evaluator layout less p a) (L.compared_find layout less' p a).
Proof.
  intros less less' p a O. unfold compared_find, L.compared_find.
  apply realizes_sequel; [apply realizes_as_map|]. intros [[[o k] w] rows]. cbv beta iota zeta.
  apply realizes_keyed. intros key q.
  apply realizes_sequel; [apply realizes_find_row, O|]. intros at_.
  apply realizes_sequel; [apply realizes_iterator|]. intros it. apply realizes_ret.
Qed.
Lemma realizes_compared_emplace : forall less less' p a row row', orders_at less less' -> realizes row row' ->
  realizes (compared_emplace evaluator layout less p a row) (L.compared_emplace layout less' p a row').
Proof.
  intros less less' p a row row' O R. unfold compared_emplace, L.compared_emplace.
  apply realizes_sequel; [apply realizes_as_map|]. intros [[[o k] w] rows]. cbv beta iota zeta.
  apply realizes_keyed. intros key q.
  apply realizes_sequel; [apply realizes_find_row, O|]. intros at_.
  destruct (snd at_).
  - apply realizes_sequel; [apply realizes_iterator|]. intros it. apply realizes_ret.
  - apply realizes_sequel; [apply realizes_acquire|]. intros _.
    apply realizes_sequel; [apply realizes_obtain|]. intros x.
    apply realizes_sequel; [apply realizes_given|]. intros x'.
    apply realizes_sequel; [exact R|]. intros v.
    apply realizes_sequel; [apply realizes_given|]. intros v'.
    apply realizes_sequel; [apply realizes_again; intros q'; apply realizes_ask_row, O|]. intros _.
    apply realizes_sequel; [apply realizes_store|]. intros _.
    apply realizes_sequel; [apply realizes_iterator|]. intros it. apply realizes_ret.
Qed.
End Search.

Lemma realizes_observe : forall m v, realizes (observe m v) (L.observe m v).
Proof. intros m v. unfold observe, L.observe. destruct m; realize. Qed.
Hint Resolve realizes_observe : realizing.
Lemma realizes_append : forall p row row', (forall t, realizes (row t) (row' t)) -> realizes (append evaluator p row) (L.append p row').
Proof. intros p row row' R. unfold append, L.append. realize; apply R. Qed.
Lemma realizes_call_method : forall m r rs, realizes (call_method evaluator layout m r rs) (L.call_method layout m r rs).
Proof.
  intros m r rs. unfold call_method, L.call_method. destruct m; destruct rs as [|a [|b [|c rs]]]; realize;
    try (apply realizes_located; intros); try (apply realizes_append; intros); realize.
Qed.
Lemma realizes_to_string : forall v, realizes (to_string evaluator v) (L.to_string v).
Proof. intros. unfold to_string, L.to_string. realize. Qed.
Lemma realizes_store_now : realizes store_now Remember.
Proof. intros s k K. lastly. Qed.
Hint Resolve realizes_store_now : realizing.
Lemma realizes_make_unique : forall t r, realizes (make_unique evaluator layout t r) (L.make_unique layout t r).
Proof. intros. unfold make_unique, L.make_unique. realize. Qed.
Lemma realizes_ordering : forall f v, realizes (ordering f v) (L.ordering f v).
Proof. intros. unfold ordering, L.ordering. realize. Qed.
Lemma realizes_bit_width : forall v, realizes (bit_width v) (L.bit_width v).
Proof. intros. unfold bit_width, L.bit_width. realize. Qed.
Lemma realizes_limit_max : forall t, realizes (limit_max t) (L.limit_max t).
Proof. intros. unfold limit_max, L.limit_max. realize. Qed.
Lemma realizes_extremum : forall l x y, realizes (extremum l x y) (L.extremum l x y).
Proof. intros. unfold extremum, L.extremum. realize. Qed.
Lemma realizes_overflowing : forall o a b c, realizes (overflowing o a b c) (L.overflowing o a b c).
Proof. intros. unfold overflowing, L.overflowing. realize. Qed.
Lemma realizes_swap : forall a b, realizes (swap a b) (L.swap a b).
Proof. intros. unfold swap, L.swap. realize. Qed.
Hint Resolve realizes_call_method realizes_to_string realizes_make_unique realizes_ordering realizes_bit_width realizes_limit_max
  realizes_extremum realizes_overflowing realizes_swap : realizing.
Lemma realizes_merged : forall less less' p q fuel i j xs ys, (forall a b, realizes (less a b) (less' a b)) ->
  realizes (merged fuel less p q i j xs ys) (L.merged fuel less' p q i j xs ys).
Proof.
  intros less less' p q fuel i j xs ys H. revert i j xs ys. induction fuel as [|fuel IH]; intros i j xs ys; cbn [merged L.merged]; [realize|].
  destruct xs as [|x xs]; [realize|]. destruct ys as [|y ys]; [realize|].
  do 2 (apply realizes_sequel; [apply realizes_part | intros]). apply realizes_sequel; [apply H|].
  intros []; (apply realizes_sequel; [apply IH | realize]).
Qed.
Lemma realizes_push_all : forall p xs, realizes (push_all evaluator p xs) (L.push_all p xs).
Proof.
  intros p xs. induction xs as [|x xs IH]; cbn [push_all L.push_all]; [realize|].
  apply realizes_sequel; [apply realizes_append; intros; realize | intros _; exact IH].
Qed.
Hint Resolve realizes_push_all : realizing.
(* A test that the evaluator runs and discards is no step of the machine: it
   ends in the state it started from, or the evaluator has no meaning. *)
Lemma realizes_tested : forall A (t : exec unit) (m : exec A) p,
  NativeCxxSortedMerge.as_found t -> realizes m p -> realizes (t ;; m) p.
Proof.
  intros A t m p T M s. destruct (NativeCxxSortedMerge.after_test _ t m near s T) as [[_ E]|[[_ E]|[[_ E]|[_ E]]]]; rewrite E;
    [apply M | exact I | exact I | exact I].
Qed.
(* The check reads no oracle. Every run of the pair comparison in the
   snapshot must end, and must return false or report a storage refusal
   caused by one of its own requests. The comparison's final store, picks
   and events are private to the check. *)
Definition permissible (es : list event) (o : outcome state rv) :=
  match o with
  | Returned _ r => r = RVal (VBool false)
  | Raised _ e => storage_failure e = true /\ caused platform_ es e
  | _ => False
  end.
(* A comparator can itself run a merge. Every inspection on such a run
   must pass too, by a strictly smaller derivation. *)
Inductive passes : state -> command -> Prop :=
| Pass s c :
    Acc (fun y x => exists pick e, step platform_ enter open pick x = Some (e, y)) (Running c [] s) ->
    (forall es o, runs platform_ enter open (Running c [] s) es (Stopped o) -> permissible es o) ->
    (forall es k ask K t i j probe, runs platform_ enter open (Running c [] s) es (Running (Inspect k ask) K t) ->
       ask i j = Some probe -> passes t probe) ->
    passes s c.
Definition checked (x : config) : Prop :=
  match x with
  | Running (Inspect _ ask) _ s => forall i j, match ask i j with Some c => passes s c | None => True end
  | _ => True
  end.
Theorem checked_range : forall less p n k K s,
  checked (Running (L.inspect_range less p n k) K s) <->
  forall i j, i <= j -> j < n -> passes s (L.pair_test less p j i (fun b => Return (RVal (VBool b)))).
Proof.
  intros less p n k K s. cbn [checked L.inspect_range]. split; intros H i j.
  - intros I J. specialize (H i j). rewrite (proj2 (Nat.leb_le _ _) I), (proj2 (Nat.ltb_lt _ _) J) in H. exact H.
  - destruct (Nat.leb i j && Nat.ltb j n) eqn:B; [|exact I].
    apply andb_true_iff in B as [I J]. apply H; [apply Nat.leb_le|apply Nat.ltb_lt]; assumption.
Qed.
Lemma realizes_inspection : forall less less' p n, realizes (sorted_range less p n) (L.inspect_range less' p n).
Proof.
  intros less less' p n s. destruct (sorted_range less p n near s) as [o|] eqn:H; [|exact I].
  destruct (NativeCxxSortedMerge.sorted_range_leaves _ _ _ _ _ _ H) as [->|U].
  - intros k K. lastly.
  - destruct U as [->| ->]; exact I.
Qed.
Lemma realizes_merge : forall less less' a b out, (forall a b, realizes (less a b) (less' a b)) ->
  realizes (merge evaluator less a b out) (L.merge less' a b out).
Proof.
  intros less less' a b out H. unfold merge, L.merge.
  repeat (cbv beta iota zeta; lazymatch goal with
    | |- realizes (chain (sorted_range _ _ _) _) _ => fail
    | |- _ => first [assumption | solve [eauto 2 with realizing] | realize_step]
    end).
  do 2 (apply realizes_sequel; [apply realizes_inspection|intros []]). realize. apply realizes_merged, H.
Qed.
(* What the test says of the machine, for a host whose merge is to fault
   where the requirement does not hold. The machine's comparison says no: from
   the store s it comes to what follows it with `false`, or to the unwinding
   of a failure to get storage that it paid for, whatever waits. *)
Definition says_no (c : L.prog bool) (s : state) : Prop :=
  (exists t, forall k K, comes (Running (c k) K s) (Running (k false) K t)) \/
  (exists t e, storage_failure e = true /\ forall k K, leads (paid e) (Running (c k) K s) (Unwound e K t)).
(* Every pair i <= j of the vector a range names is tested so: element j
   against element i, where they are. *)
Definition pairs_tested (less : place -> place -> L.prog bool) (r : rv) (s : state) : Prop :=
  match r with
  | RLoc p => forall t xs c i j, fetch (memory s) p = Some (VVec t xs) -> lookup (root p) (memory s) = Some c ->
      i <= j -> j < List.length xs ->
      says_no (less (extend (generation c) p (PIdx j)) (extend (generation c) p (PIdx i))) s
  | _ => True
  end.
Lemma passed_pairs_tested : forall less less' r s, (forall x y, realizes (less x y) (less' x y)) ->
  NativeCxxSortedMerge.range_passes less r near s -> pairs_tested less' r s.
Proof.
  intros less less' r s R P. destruct r as [|p|]; try exact I. intros t xs c i j F Lc Lij Lj.
  pose proof (NativeCxxSortedMerge.passed_pair less p near s t xs c i j F Lc
    (proj1 (NativeCxxSortedMerge.sorted_range_all_pairs less p _ near s) (P _ _ F) i j Lij Lj)) as T.
  specialize (R (extend (generation c) p (PIdx j)) (extend (generation c) p (PIdx i)) s).
  destruct (less _ _ near s) as [[u [|]|u e| |]|]; cbv beta iota in T, R; try contradiction.
  - left. exists u. exact R.
  - right. exists u, e. split; [exact T | exact R].
Qed.
(* A merge of the evaluator that returned or threw: every pair of both ranges
   is tested by the machine's comparison, in the store of the call. *)
Theorem merge_pairs_tested : forall less less' a b out s o,
  (forall x y, realizes (less x y) (less' x y)) ->
  merge evaluator less a b out near s = Some o ->
  match o with Returned _ _ | Raised _ _ => True | _ => False end ->
  pairs_tested less' a s /\ pairs_tested less' b s.
Proof.
  intros less less' a b out s o R M O.
  destruct (NativeCxxSortedMerge.merge_requires _ _ _ _ _ _ _ _ M) as [Pa Pb]; [destruct o; try contradiction; discriminate..|].
  split; eapply passed_pairs_tested; eassumption.
Qed.
Lemma realizes_elements : forall r, realizes (elements r) (L.elements r).
Proof. intros. unfold elements, L.elements, span_places, L.span_places. realize. Qed.
Lemma realizes_members_of : forall p, realizes (members_of p) (L.members_of p).
Proof. intros. unfold members_of, L.members_of. realize. Qed.
Hint Resolve realizes_elements realizes_members_of : realizing.

(* Control. A loop of any number of turns is one Loop. *)
Lemma realizes_then : forall m m' k k', realizes m m' -> realizes k k' -> realizes (then_ m k) (L.then_ m' k').
Proof. intros m m' k k' M K. unfold then_, L.then_. apply realizes_sequel; [exact M|]. realize. Qed.
Lemma realizes_repeat : forall c c' b b' t t', realizes c c' -> realizes b b' -> realizes t t' -> realizes (repeat c b t) (L.repeat c' b' t').
Proof.
  intros c c' b b' t t' C B T s. unfold repeat, L.repeat, reaches.
  set (turn := c' _). pose (last := fun o => match o with
    | Some (Returned u x) => forall k K, comes (Running turn (Turns turn k :: K) s) (Running (k x) K u)
    | Some (Raised u e) => forall k K, leads (paid e) (Running turn (Turns turn k :: K) s) (Unwound e K u)
    | _ => True end).
  enough (H : last (repeat_at near c b t near s)).
  { unfold last in H. destruct (repeat_at _ _ _ _ _ _) as [[u x|u e| |]|]; try exact I; intros k K.
    - forth. exact (H k K).
    - forth_paid. exact (H k K). }
  unfold last. clear last. generalize near at 1 as turns. intros turns. revert s.
  induction turns as [|turns IH]; intros s; cbn [repeat_at]; [exact I|]. unfold chain at 1.
  specialize (C s). destruct (c near s) as [[s1 go|s1 e| |]|]; try exact I.
  2: { intros k K. unfold turn at 1. eapply leads_behind; [apply paid_lasting
         | exact (C (fun go : bool => if go then b' (fun c => match c with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end)
         else Turn (Some CNext)) (Turns turn k :: K)) |].
       lastly. }
  destruct go.
  2: { intros k K. unfold turn at 1. eapply comes_trans; [exact (C (fun go : bool => if go then b' (fun c => match c with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end)
         else Turn (Some CNext)) (Turns turn k :: K))|].
       lastly. }
  unfold chain at 1. specialize (B s1).
  assert (First : forall k K, comes (Running turn (Turns turn k :: K) s)
    (Running (b' (fun c => match c with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end)) (Turns turn k :: K) s1)).
  { intros k K. unfold turn at 1. exact (C (fun go : bool => if go then b' (fun c => match c with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end)
         else Turn (Some CNext)) (Turns turn k :: K)). }
  destruct (b near s1) as [[s2 x|s2 e| |]|]; try exact I.
  2: { intros k K. eapply leads_before; [apply paid_lasting | exact (First k K) |].
       eapply leads_behind; [apply paid_lasting | exact (B (fun c => match c with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end) (Turns turn k :: K)) |].
       lastly. }
  assert (Second : forall k K, comes (Running turn (Turns turn k :: K) s)
    (Running match x with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end (Turns turn k :: K) s2)).
  { intros k K. eapply comes_trans; [exact (First k K)|].
    exact (B (fun c => match c with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end) (Turns turn k :: K)). }
  assert (Again : forall o, o = match t near s2 with
      | Some (Returned v _) => repeat_at turns c b t near v
      | Some (Raised v e) => Some (Raised v e) | Some Undefined => Some Undefined | Some Terminated => Some Terminated | None => None end ->
    (forall k K, comes (Running turn (Turns turn k :: K) s) (Running (t' (fun _ => Turn None)) (Turns turn k :: K) s2)) ->
    match o with
    | Some (Returned u x) => forall k K, comes (Running turn (Turns turn k :: K) s) (Running (k x) K u)
    | Some (Raised u e) => forall k K, leads (paid e) (Running turn (Turns turn k :: K) s) (Unwound e K u)
    | _ => True end).
  { intros o -> Third. specialize (T s2). destruct (t near s2) as [[s3 y|s3 e| |]|]; try exact I.
    - specialize (IH s3). destruct (repeat_at turns c b t near s3) as [[u z|u e| |]|]; try exact I; intros k K.
      + eapply comes_trans; [exact (Third k K)|]. eapply comes_trans; [exact (T (fun _ => Turn None) (Turns turn k :: K))|].
        forth. exact (IH k K).
      + eapply leads_before; [apply paid_lasting | exact (Third k K) |].
        eapply leads_before; [apply paid_lasting | exact (T (fun _ => Turn None) (Turns turn k :: K)) |].
        forth_paid. exact (IH k K).
    - intros k K. eapply leads_before; [apply paid_lasting | exact (Third k K) |].
      eapply leads_behind; [apply paid_lasting | exact (T (fun _ => Turn None) (Turns turn k :: K)) |]. lastly. }
  destruct x as [| | |r].
  - exact (Again _ eq_refl Second).
  - intros k K. eapply comes_trans; [exact (Second k K)|]. lastly.
  - exact (Again _ eq_refl Second).
  - intros k K. eapply comes_trans; [exact (Second k K)|]. lastly.
Qed.
Lemma realizes_for_each : forall ps b b', (forall p, realizes (b p) (b' p)) -> realizes (for_each ps b) (L.for_each ps b').
Proof.
  intros ps b b' B. induction ps as [|p ps IH]; cbn [for_each L.for_each]; [realize|]. apply realizes_sequel; [apply B|]. realize.
Qed.
Lemma realizes_groups : forall gs gs', Forall2 realizes gs gs' -> realizes (run_groups gs) (L.run_groups gs').
Proof. intros gs gs' H. induction H; cbn [run_groups L.run_groups]; [realize|]. apply realizes_sequel; [assumption|]. realize. Qed.
Definition same_groups (gs : list (list (option value) * exec control)) (gs' : list (list (option value) * L.prog control)) : Prop :=
  Forall2 (fun g g' => fst g = fst g' /\ realizes (snd g) (snd g')) gs gs'.
Lemma same_bodies : forall gs gs', same_groups gs gs' -> Forall2 realizes (map snd gs) (map snd gs').
Proof. intros gs gs' H. induction H as [|g g' gs gs' [_ H1] H2 IH]; cbn [map]; constructor; assumption. Qed.
Lemma realizes_switch : forall v gs gs', same_groups gs gs' -> realizes (switch v gs) (L.switch v gs').
Proof.
  intros v gs gs' H. unfold switch, L.switch.
  assert (D : Forall2 realizes (select_default gs) (L.select_default gs')).
  { induction H as [|[ls g] [ls' g'] gs gs' [E1 E2] H2 IH]; cbn [select_default L.select_default fst snd] in *; [constructor|]. subst ls'.
    destruct (existsb _ ls); [constructor; [exact E2 | apply same_bodies, H2] | exact IH]. }
  assert (Sel : match select v gs, L.select v gs' with Some a, Some b => Forall2 realizes a b | None, None => True | _, _ => False end).
  { clear D. induction H as [|[ls g] [ls' g'] gs gs' [E1 E2] H2 IH]; cbn [select L.select fst snd] in *; [exact I|]. subst ls'.
    destruct (existsb _ ls); [constructor; [exact E2 | apply same_bodies, H2] | exact IH]. }
  destruct (select v gs), (L.select v gs'); try contradiction; apply realizes_groups; assumption.
Qed.
End Library.
End Realize.

(* The same for the parts of a program (NativeUnrProgram). *)
Ltac realize_step :=
  lazymatch goal with
  | |- forall _, _ => intro
  | |- realizes _ _ _ _ undefined _ => apply realizes_undefined
  | |- realizes _ _ _ _ (chain _ _) (L.sequel _ _) => apply realizes_sequel
  | |- realizes _ _ _ _ (with_cell _ _) (L.with_cell _ _) => apply realizes_cell
  | |- realizes _ _ _ _ (raise _) (L.throw _) => apply realizes_throw; reflexivity
  | |- realizes _ _ _ _ (let _ := ?x in _) _ => cbv zeta
  | |- realizes _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) => destruct x
  | |- _ => solve [eauto 3 with realizing]
  end.
Ltac realize := repeat (cbv beta iota zeta; first [assumption | solve [eauto 2 with realizing] | realize_step]).
#[export] Hint Resolve realizes_ret realizes_undefined realizes_diverge realizes_load realizes_peek realizes_store realizes_part
  realizes_anchor realizes_acquire realizes_make_shared realizes_given realizes_read realizes_copy realizes_obtain
  realizes_initialize realizes_into realizes_store_converted realizes_assign_from realizes_truthy realizes_integer
  realizes_order_int realizes_same_pointer realizes_equality realizes_binary realizes_compound realizes_prefix_unary
  realizes_cast realizes_pointee realizes_subscript realizes_holds realizes_get_if realizes_get_alternative orders_natural
  realizes_position realizes_as_map realizes_iterator realizes_map_emplace realizes_map_subscript realizes_map_find
  realizes_map_erase realizes_observe realizes_call_method realizes_to_string realizes_make_unique realizes_ordering
  realizes_bit_width realizes_limit_max realizes_extremum realizes_overflowing realizes_swap realizes_push_all
  realizes_elements realizes_members_of : realizing.
