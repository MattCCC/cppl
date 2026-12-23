(* The evaluator's outcome is reached by the machine. A computation of the
   evaluator is realized by a program when, wherever the computation returns, the
   machine comes from the program to what follows it, with the same value and
   the same store, and wherever it throws, the machine is unwinding that
   exception in that store. The machine is started in any frame and with any
   continuation, so the statement composes; nothing is said where the evaluator
   found no meaning or did not look far enough.

   An exception for want of storage has its cause on the way: the platform
   refused a request made there. *)
From Stdlib Require Import String List ZArith Ascii Bool Arith Lia DecimalString DecimalZ.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeUnrMachine.
From CppL Require NativeUnrLibrary.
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
Local Abbreviation steps := (runs platform_ enter open).

Definition paid (e : exception_kind) (es : list event) : Prop := storage_failure e = true -> caused platform_ es e.
Lemma paid_within : forall e before es after, paid e es -> paid e (before ++ es ++ after).
Proof. intros e before es after P S. apply caused_within, P, S. Qed.
Lemma paid_later : forall e before es, paid e es -> paid e (before ++ es).
Proof. intros e before es P. rewrite <- (app_nil_r es). apply paid_within, P. Qed.
Lemma paid_before : forall e es after, paid e es -> paid e (es ++ after).
Proof. intros e es after P. exact (paid_within e [] es after P). Qed.

Definition reaches {A} (o : option (outcome state A)) (p : L.prog A) (s : state) : Prop :=
  match o with
  | Some (Returned t a) => forall k K, exists es, steps (Running (p k) K s) es (Running (k a) K t)
  | Some (Raised t e) => forall k K, exists es, steps (Running (p k) K s) es (Unwound e K t) /\ paid e es
  | _ => True
  end.
Definition realizes {A} (m : exec A) (p : L.prog A) : Prop := forall s, reaches (m near s) p s.

Lemma realizes_ret : forall A (a : A), realizes (ret a) (L.done a).
Proof. intros A a s k K. exists []. constructor. Qed.
Lemma realizes_undefined : forall A (p : L.prog A), realizes undefined p.
Proof. intros A p s. exact I. Qed.
Lemma realizes_diverge : forall A (p : L.prog A), realizes diverge p.
Proof. intros A p s. exact I. Qed.
Lemma realizes_throw : forall A e, storage_failure e = false -> realizes (A := A) (raise e) (L.throw e).
Proof.
  intros A e H s k K. exists [NativeUnrTarget.Action Throw]. split; [apply runs_one; reflexivity | intros S; congruence].
Qed.
Lemma realizes_sequel : forall A B (m : exec A) (p : L.prog A) (f : A -> exec B) (q : A -> L.prog B),
  realizes m p -> (forall a, realizes (f a) (q a)) -> realizes (chain m f) (L.sequel p q).
Proof.
  intros A B m p f q M F s. unfold chain. specialize (M s). destruct (m near s) as [[t a|t e| |]|]; try exact I.
  - specialize (F a t). destruct (f a near t) as [[u b|u e| |]|]; try exact I; intros k K;
      destruct (M (fun x => q x k) K) as [es R].
    + destruct (F k K) as [fs S]. exists (es ++ fs). exact (runs_trans _ _ _ _ _ _ _ _ R S).
    + destruct (F k K) as [fs [S P]]. exists (es ++ fs). split; [exact (runs_trans _ _ _ _ _ _ _ _ R S) | apply paid_later, P].
  - intros k K. exact (M (fun x => q x k) K).
Qed.
Lemma realizes_catching : forall A (m : exec A) p h h', realizes m p ->
  (forall e, match h e, h' e with Some k, Some q => realizes k q | None, None => True | _, _ => False end) ->
  realizes (catching m h) (L.catching p h').
Proof.
  intros A m p h h' M H s. unfold catching. specialize (M s). destruct (m near s) as [[t a|t e| |]|]; try exact I.
  - intros k K. destruct (M (fun a => Leave (k a)) (Handler (fun e => match h' e with Some c => Some (c k) | None => None end) :: K)) as [es R].
    exists (NativeUnrTarget.Action Control :: (es ++ [NativeUnrTarget.Action Control])). eapply Next; [reflexivity|].
    eapply runs_last; [exact R | reflexivity].
  - specialize (H e). destruct (h e) as [c|] eqn:Eh; destruct (h' e) as [q|] eqn:Eh'; try contradiction.
    + specialize (H t). destruct (c near t) as [[u b|u f| |]|]; try exact I; intros k K;
        destruct (M (fun a => Leave (k a)) (Handler (fun e => match h' e with Some c => Some (c k) | None => None end) :: K)) as [es [R P]].
      * destruct (H k K) as [fs S].
        exists (NativeUnrTarget.Action Control :: (es ++ [if storage_failure e then CatchStorage else NativeUnrTarget.Action Control]) ++ fs).
        eapply Next; [reflexivity|]. eapply runs_trans; [|exact S]. eapply runs_last; [exact R|]. cbn [step unwind]. rewrite Eh'. reflexivity.
      * destruct (H k K) as [fs [S Q]].
        exists (NativeUnrTarget.Action Control :: (es ++ [if storage_failure e then CatchStorage else NativeUnrTarget.Action Control]) ++ fs).
        split; [|exact (paid_later _ (_ :: _) _ Q)].
        eapply Next; [reflexivity|]. eapply runs_trans; [|exact S]. eapply runs_last; [exact R|]. cbn [step unwind]. rewrite Eh'. reflexivity.
    + intros k K. destruct (M (fun a => Leave (k a)) (Handler (fun e => match h' e with Some c => Some (c k) | None => None end) :: K)) as [es [R P]].
      exists (NativeUnrTarget.Action Control :: (es ++ [NativeUnrTarget.Action Unwind])). split; [|exact (paid_within _ [_] _ _ P)].
      eapply Next; [reflexivity|]. eapply runs_last; [exact R|]. cbn [step unwind]. rewrite Eh'. reflexivity.
Qed.
Lemma realizes_quiet : forall A (m : exec A) p, realizes m p -> realizes (quiet m) (L.quiet p).
Proof.
  intros A m p M s. unfold quiet. specialize (M s). destruct (m near s) as [[t a|t e| |]|]; try exact I.
  intros k K. destruct (M (fun a => Leave (k a)) (Noexcept :: K)) as [es R].
  exists (NativeUnrTarget.Action Control :: (es ++ [NativeUnrTarget.Action Control])). eapply Next; [reflexivity|].
  eapply runs_last; [exact R | reflexivity].
Qed.
Lemma realizes_cell : forall A v (m : place -> exec A) p, (forall q, realizes (m q) (p q)) ->
  realizes (with_cell v m) (L.with_cell v p).
Proof.
  intros A v m p M s. unfold with_cell. specialize (M (at_cell (next s)) (born v s)). unfold born in M.
  destruct (m _ _ _) as [[t a|t e| |]|]; try exact I.
  - destruct (release (next s) t) as [t'|] eqn:R; [|exact I]. intros k K.
    destruct (M (fun a => Leave (k a)) (Automatic (next s) :: K)) as [es S].
    exists (BeginCell v :: (es ++ [EndCell (next s)])). eapply Next; [reflexivity|]. eapply runs_last; [exact S|].
    cbn [step perform]. rewrite R. reflexivity.
  - destruct (release (next s) t) as [t'|] eqn:R; [|exact I]. intros k K.
    destruct (M (fun a => Leave (k a)) (Automatic (next s) :: K)) as [es [S P]].
    exists (BeginCell v :: (es ++ [EndCell (next s)])). split; [|exact (paid_within _ [_] _ _ P)].
    eapply Next; [reflexivity|]. eapply runs_last; [exact S|]. cbn [step unwind]. rewrite R. reflexivity.
Qed.
Lemma realizes_destroying : forall A d q (m : exec A) p, realizes d q -> realizes m p -> realizes (destroying d m) (L.destroying q p).
Proof.
  intros A d q m p D M s. unfold destroying. specialize (M s). destruct (m near s) as [[t a|t e| |]|]; try exact I.
  - pose proof (realizes_quiet _ _ _ D t) as Q. unfold quiet in Q. destruct (d near t) as [[u []|u f| |]|]; try exact I.
    intros k K. destruct (M (fun a => Leave (L.quiet q (fun _ => k a))) (Destructor (q (fun _ => Cleaned)) :: K)) as [es R].
    destruct (Q (fun _ => k a) K) as [fs S].
    exists (NativeUnrTarget.Action Control :: ((es ++ [NativeUnrTarget.Action Control]) ++ fs)). eapply Next; [reflexivity|].
    eapply runs_trans; [|exact S]. eapply runs_last; [exact R | reflexivity].
  - specialize (D t). destruct (d near t) as [[u []|u f| |]|]; try exact I.
    intros k K. destruct (M (fun a => Leave (L.quiet q (fun _ => k a))) (Destructor (q (fun _ => Cleaned)) :: K)) as [es [R P]].
    destruct (D (fun _ => Cleaned) (Unwinding e :: K)) as [fs S].
    exists (NativeUnrTarget.Action Control :: ((es ++ [NativeUnrTarget.Action Destroy]) ++ (fs ++ [NativeUnrTarget.Action Destroy]))).
    split; [|rewrite <- app_assoc; exact (paid_within _ [_] _ _ P)].
    eapply Next; [reflexivity|]. eapply runs_trans; [eapply runs_last; [exact R | reflexivity]|].
    eapply runs_last; [exact S | reflexivity].
Qed.

(* One operation on the store. *)
Ltac one := let k := fresh in let K := fresh in intros k K; eexists; apply runs_one; cbn [step perform].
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
  - intros k K. exists [RequestAt (next s) 0 ds]. split.
    + apply runs_one. unfold L.acquire. cbn [step perform]. rewrite F. reflexivity.
    + intros _. exists (next s), 0, ds. split; [left; reflexivity | exact F].
  - one. unfold L.acquire. cbn [perform]. rewrite F. reflexivity.
Qed.
Lemma realizes_make_shared : realizes (make_shared evaluator) L.make_shared.
Proof.
  apply realizes_sequel; [apply realizes_acquire|]. intros _ s k K. eexists. apply runs_one. reflexivity.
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
Proof. intros o. unfold integer, L.integer. realize. Qed.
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
Proof. intros o x y. unfold binary, L.binary. destruct o; realize. Qed.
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
Lemma realizes_merge : forall less less' a b out, (forall a b, realizes (less a b) (less' a b)) ->
  realizes (merge evaluator less a b out) (L.merge less' a b out).
Proof. intros less less' a b out H. unfold merge, L.merge. realize. apply realizes_merged, H. Qed.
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
    | Some (Returned u x) => forall k K, exists es, steps (Running turn (Turns turn k :: K) s) es (Running (k x) K u)
    | Some (Raised u e) => forall k K, exists es, steps (Running turn (Turns turn k :: K) s) es (Unwound e K u) /\ paid e es
    | _ => True end).
  enough (H : last (repeat_at near c b t near s)).
  { unfold last in H. destruct (repeat_at _ _ _ _ _ _) as [[u x|u e| |]|]; try exact I; intros k K; destruct (H k K) as [es R].
    - exists (NativeUnrTarget.Action Control :: es). eapply Next; [reflexivity | exact R].
    - destruct R as [R P]. exists (NativeUnrTarget.Action Control :: es). split; [eapply Next; [reflexivity | exact R] | exact (paid_later _ [_] _ P)]. }
  unfold last. clear last. generalize near at 1 as turns. intros turns. revert s.
  induction turns as [|turns IH]; intros s; cbn [repeat_at]; [exact I|]. unfold chain at 1.
  specialize (C s). destruct (c near s) as [[s1 go|s1 e| |]|]; try exact I.
  2: { intros k K. unfold turn at 1. destruct (C (fun go : bool => if go then b' (fun c => match c with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end)
         else Turn (Some CNext)) (Turns turn k :: K)) as [es [R P]].
       exists (es ++ [NativeUnrTarget.Action Unwind]). split; [eapply runs_last; [exact R | reflexivity] | apply paid_before, P]. }
  destruct go.
  2: { intros k K. unfold turn at 1. destruct (C (fun go : bool => if go then b' (fun c => match c with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end)
         else Turn (Some CNext)) (Turns turn k :: K)) as [es R].
       exists (es ++ [NativeUnrTarget.Action Control]). eapply runs_last; [exact R | reflexivity]. }
  unfold chain at 1. specialize (B s1).
  assert (First : forall k K, exists es, steps (Running turn (Turns turn k :: K) s) es
    (Running (b' (fun c => match c with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end)) (Turns turn k :: K) s1)).
  { intros k K. unfold turn at 1. exact (C (fun go : bool => if go then b' (fun c => match c with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end)
         else Turn (Some CNext)) (Turns turn k :: K)). }
  destruct (b near s1) as [[s2 x|s2 e| |]|]; try exact I.
  2: { intros k K. destruct (First k K) as [es R].
       destruct (B (fun c => match c with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end) (Turns turn k :: K)) as [fs [S P]].
       exists (es ++ fs ++ [NativeUnrTarget.Action Unwind]). split; [|apply paid_within, P].
       eapply runs_trans; [exact R|]. eapply runs_last; [exact S | reflexivity]. }
  assert (Second : forall k K, exists es, steps (Running turn (Turns turn k :: K) s) es
    (Running match x with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end (Turns turn k :: K) s2)).
  { intros k K. destruct (First k K) as [es R].
    destruct (B (fun c => match c with
         | CBreak => Turn (Some CNext) | CReturn r => Turn (Some (CReturn r)) | CNext | CContinue => t' (fun _ => Turn None) end) (Turns turn k :: K)) as [fs S].
    exists (es ++ fs). exact (runs_trans _ _ _ _ _ _ _ _ R S). }
  assert (Again : forall o, o = match t near s2 with
      | Some (Returned v _) => repeat_at turns c b t near v
      | Some (Raised v e) => Some (Raised v e) | Some Undefined => Some Undefined | Some Terminated => Some Terminated | None => None end ->
    (forall k K, exists es, steps (Running turn (Turns turn k :: K) s) es (Running (t' (fun _ => Turn None)) (Turns turn k :: K) s2)) ->
    match o with
    | Some (Returned u x) => forall k K, exists es, steps (Running turn (Turns turn k :: K) s) es (Running (k x) K u)
    | Some (Raised u e) => forall k K, exists es, steps (Running turn (Turns turn k :: K) s) es (Unwound e K u) /\ paid e es
    | _ => True end).
  { intros o -> Third. specialize (T s2). destruct (t near s2) as [[s3 y|s3 e| |]|]; try exact I.
    - specialize (IH s3). destruct (repeat_at turns c b t near s3) as [[u z|u e| |]|]; try exact I; intros k K;
        destruct (Third k K) as [es R]; destruct (T (fun _ => Turn None) (Turns turn k :: K)) as [fs S]; destruct (IH k K) as [gs U].
      + exists ((es ++ (fs ++ [NativeUnrTarget.Action Control])) ++ gs). eapply runs_trans; [|exact U]. eapply runs_trans; [exact R|].
        eapply runs_last; [exact S | reflexivity].
      + destruct U as [U P]. exists ((es ++ (fs ++ [NativeUnrTarget.Action Control])) ++ gs). split; [|apply paid_later, P].
        eapply runs_trans; [|exact U]. eapply runs_trans; [exact R|]. eapply runs_last; [exact S | reflexivity].
    - intros k K. destruct (Third k K) as [es R]. destruct (T (fun _ => Turn None) (Turns turn k :: K)) as [fs [S P]].
      exists (es ++ fs ++ [NativeUnrTarget.Action Unwind]). split; [|apply paid_within, P].
      eapply runs_trans; [exact R|]. eapply runs_last; [exact S | reflexivity]. }
  destruct x as [| | |r].
  - exact (Again _ eq_refl Second).
  - intros k K. destruct (Second k K) as [es R]. exists (es ++ [NativeUnrTarget.Action Control]). eapply runs_last; [exact R | reflexivity].
  - exact (Again _ eq_refl Second).
  - intros k K. destruct (Second k K) as [es R]. exists (es ++ [NativeUnrTarget.Action Control]). eapply runs_last; [exact R | reflexivity].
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
