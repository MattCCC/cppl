(* The heap evaluator at different depths: an outcome reached at one depth is
   the outcome at every larger one, so a heap function ends when its body does. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxInduction NativeCxxDepth NativeCxxProgramDepth NativeCxxHeap.
Import ListNotations.
Local Open Scope exec_scope.

Section HeapRuns.

Variable refuse : platform.
Variable allowed : exception_kind -> Prop.
Hypothesis refusal : forall op i ds e, serve refuse op i ds = Some e -> allowed e.
Hypothesis others : forall e, storage_failure e = false -> allowed e.
Hypothesis throwing : forall e, allowed e.
Variables near far : nat.
Hypothesis nearer : near <= far.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable inst : list (string * rty).
Variable width : Z.
Variable less : precedes.
Hypothesis ordered : forall a b, follows allowed near far (less a b) (less a b).
Variables call call' : positive -> list rv -> exec rv.
Hypothesis calls : forall i args, follows allowed near far (call i args) (call' i args).

Local Hint Resolve ordered calls : runs.

Lemma follows_new_cell : forall v, follows allowed near far (new_cell v) (new_cell v).
Proof. intros v. apply follows_plain; [|reflexivity]. intros n s. exact I. Qed.
Lemma follows_free_cell : forall a, follows allowed near far (free_cell a) (free_cell a).
Proof. intros a. apply follows_plain; [|reflexivity]. intros n s. unfold free_cell. destruct (remove_cell a (memory s)); exact I. Qed.
Lemma follows_terminate : forall A, follows allowed near far (A := A) terminate terminate.
Proof. intros A. apply follows_plain; [|reflexivity]. intros n s. exact I. Qed.
Local Hint Resolve follows_new_cell follows_free_cell follows_terminate : runs.

Lemma follows_delete_at : forall m m' v, m <= m' -> follows allowed near far (delete m v) (delete m' v).
Proof.
  induction m as [|m IH]; intros m' v L.
  - destruct m' as [|m']; cbn [delete]; destruct (node_of v) as [a|]; first [apply follows_diverge | apply follows_ret].
  - destruct m' as [|m']; [lia|]. cbn [delete]. destruct (node_of v) as [a|]; [|apply follows_ret].
    apply follows_chain; [apply follows_load|]. intros w. destruct w; try apply follows_undefined.
    apply follows_chain; [|intros _; apply follows_free_cell]. induction (rev fields) as [|[f x] fs IHf]; [apply follows_ret|].
    apply follows_chain; [apply IH; lia | intros _; exact IHf].
Qed.
Lemma follows_deleting : forall v, follows allowed near far (deleting v) (deleting v).
Proof. intros v s. exact (follows_delete_at near far v nearer s). Qed.
Local Hint Resolve follows_deleting : runs.
Lemma follows_unwinding : forall A d d' (m m' : exec A), follows allowed near far d d' -> follows allowed near far m m' ->
  follows allowed near far (unwinding d m) (unwinding d' m').
Proof.
  intros A d d' m m' D H s. unfold unwinding. specialize (H s). destruct (m near s) as [[t a|t e| |]|]; [|destruct H as [-> H]| | |exact I].
  - rewrite H. reflexivity.
  - specialize (D t). destruct (d near t) as [[u b|u f| |]|]; [|destruct D as [-> D]| | |exact I]; try rewrite D;
      first [split; [reflexivity | exact H] | reflexivity].
  - rewrite H. reflexivity.
  - rewrite H. reflexivity.
Qed.



Lemma follows_storage : forall t n, follows allowed near far (storage refuse width t n) (storage refuse width t n).
Proof. intros t n. unfold storage. follow. Qed.
Lemma follows_deallocate : forall p n, follows allowed near far (deallocate p n) (deallocate p n).
Proof. intros p n. unfold deallocate, block_length. follow. Qed.
Lemma follows_offset : forall p z, follows allowed near far (offset p z) (offset p z).
Proof. intros p z. unfold offset, block_length. follow. Qed.
Lemma follows_pointed : forall p, follows allowed near far (pointed p) (pointed p).
Proof. intros p. unfold pointed, block_length. follow. Qed.
Local Hint Resolve follows_storage follows_deallocate follows_offset follows_pointed : runs.
Lemma follows_construct_at : forall p r, follows allowed near far (construct_at layout refuse p r) (construct_at layout refuse p r).
Proof. intros p r. unfold construct_at. follow. Qed.
Lemma follows_destroy_at : forall p, follows allowed near far (destroy_at p) (destroy_at p).
Proof. intros p. unfold destroy_at. follow. Qed.
Lemma follows_hobtain : forall r, follows allowed near far (hobtain refuse r) (hobtain refuse r).
Proof. intros r. unfold hobtain. follow. Qed.
Local Hint Resolve follows_construct_at follows_destroy_at follows_hobtain : runs.
Lemma follows_hinto : forall t r, follows allowed near far (hinto layout refuse t r) (hinto layout refuse t r).
Proof. intros t r. unfold hinto. follow. Qed.
Lemma follows_htruth : forall r, follows allowed near far (htruth r) (htruth r).
Proof. intros r. unfold htruth. follow. Qed.
Lemma follows_local : forall A v (k k' : place -> exec A), (forall p, follows allowed near far (k p) (k' p)) ->
  follows allowed near far (local v k) (local v k').
Proof.
  intros A v k k' K. unfold local. destruct v; try (apply follows_cell; exact K).
  apply follows_cell. intros p. apply follows_destroying; [follow | apply K].
Qed.
Lemma follows_hassign : forall p r, follows allowed near far (hassign layout refuse p r) (hassign layout refuse p r).
Proof. intros p r. unfold hassign. follow. Qed.
Lemma follows_same_pointer_heap : forall a b, follows allowed near far (same_pointer a b) (same_pointer a b).
Proof. intros a b. unfold same_pointer. follow. Qed.
Local Hint Resolve follows_same_pointer_heap : runs.
Lemma follows_combine : forall o x y, follows allowed near far (combine refuse o x y) (combine refuse o x y).
Proof. intros o x y. unfold combine. follow. Qed.
Lemma follows_select : forall f r, follows allowed near far (select N f r) (select N f r).
Proof. intros f r. unfold select. follow. Qed.
Lemma follows_name : forall sc env x, follows allowed near far (name N sc env x) (name N sc env x).
Proof. intros sc env x. unfold name. follow. Qed.
Local Hint Resolve follows_hinto follows_htruth follows_hassign follows_combine follows_select follows_name : runs.
Lemma follows_dereference_heap : forall r,
  follows allowed near far (dereference_heap r) (dereference_heap r).
Proof. intros r. unfold dereference_heap. follow. Qed.
Lemma follows_make_node : forall sc targs i rs,
  follows allowed near far (make_node N refuse inst call sc targs i rs) (make_node N refuse inst call' sc targs i rs).
Proof. intros sc targs i rs. unfold make_node. follow. Qed.
Lemma follows_hallocator : forall sc u m rs,
  follows allowed near far (hallocator N refuse inst width sc u m rs) (hallocator N refuse inst width sc u m rs).
Proof. intros sc u m rs. unfold hallocator. follow. Qed.
Lemma follows_hmethod : forall m r rs,
  follows allowed near far (hmethod m r rs) (hmethod m r rs).
Proof. intros m r rs. unfold hmethod. follow. Qed.
Local Hint Resolve follows_dereference_heap follows_make_node follows_hallocator follows_hmethod : runs.
Lemma follows_hcall_named : forall sc f ts rs,
  follows allowed near far (hcall_named N layout refuse inst sc f ts rs) (hcall_named N layout refuse inst sc f ts rs).
Proof. intros sc f ts rs. unfold hcall_named. follow. Qed.
Lemma follows_call_member_heap : forall c i o rs, follows allowed near far (call_member call c i o rs) (call_member call' c i o rs).
Proof. intros c i o rs. unfold call_member. follow. Qed.
Lemma follows_span_of : forall p n, follows allowed near far (span_of p n) (span_of p n).
Proof. intros p n. unfold span_of, block_length. follow. Qed.
Local Hint Resolve follows_hcall_named follows_call_member_heap follows_span_of : runs.

Definition heap_evaluates (e : expr) : Prop := forall sc env,
  follows allowed near far (heval N layout refuse inst width less call sc env e)
    (heval N layout refuse inst width less call' sc env e).

Lemma heap_arguments : forall sc env es, Forall heap_evaluates es ->
  follows allowed near far
    ((fix args (es : list expr) : exec (list rv) :=
      match es with
      | [] => ret []
      | EExpand (ECall (EId _ _) [EId x _]) :: es =>
          match assoc x env with Some (HPack rs) => rest <- args es ; ret (rs ++ rest)%list | _ => undefined end
      | e :: es => r <- heval N layout refuse inst width less call sc env e ; rest <- args es ; ret (r :: rest)
      end) es)
    ((fix args (es : list expr) : exec (list rv) :=
      match es with
      | [] => ret []
      | EExpand (ECall (EId _ _) [EId x _]) :: es =>
          match assoc x env with Some (HPack rs) => rest <- args es ; ret (rs ++ rest)%list | _ => undefined end
      | e :: es => r <- heval N layout refuse inst width less call' sc env e ; rest <- args es ; ret (r :: rest)
      end) es).
Proof.
  intros sc env es H. induction H as [|e es He Hs IH]; [apply follows_ret|].
  assert (Step : follows allowed near far
    (r <- heval N layout refuse inst width less call sc env e ;
     rest <- (fix args (es : list expr) : exec (list rv) :=
      match es with
      | [] => ret []
      | EExpand (ECall (EId _ _) [EId x _]) :: es =>
          match assoc x env with Some (HPack rs) => rest <- args es ; ret (rs ++ rest)%list | _ => undefined end
      | e :: es => r <- heval N layout refuse inst width less call sc env e ; rest <- args es ; ret (r :: rest)
      end) es ; ret (r :: rest))
    (r <- heval N layout refuse inst width less call' sc env e ;
     rest <- (fix args (es : list expr) : exec (list rv) :=
      match es with
      | [] => ret []
      | EExpand (ECall (EId _ _) [EId x _]) :: es =>
          match assoc x env with Some (HPack rs) => rest <- args es ; ret (rs ++ rest)%list | _ => undefined end
      | e :: es => r <- heval N layout refuse inst width less call' sc env e ; rest <- args es ; ret (r :: rest)
      end) es ; ret (r :: rest))).
  { apply follows_chain; [apply He|]. intros r. apply follows_chain; [exact IH | intros rest; apply follows_ret]. }
  destruct e; try exact Step. destruct e; try exact Step. destruct e; try exact Step.
  destruct l as [|a l]; try exact Step. destruct a; try exact Step. destruct l; [|exact Step].
  destruct (assoc s0 env) as [[]|]; try apply follows_undefined. apply follows_chain; [exact IH | intros rest; apply follows_ret].
Qed.

Ltac heap_pieces := repeat (cbv beta iota zeta; first [assumption | solve [eauto 3 with runs] | follow_step]).

(* The callee of a member call is evaluated on its own. *)
Definition heap_expression (e : expr) : Prop :=
  heap_evaluates e /\ match e with EMember a _ | EMethod a _ _ _ => heap_evaluates a | ECall _ es => Forall heap_evaluates es | _ => True end.

Ltac sub_eval := lazymatch goal with
  | H : heap_expression ?a |- follows _ _ _ (heval _ _ _ _ _ _ _ _ _ ?a) _ => apply (proj1 H)
  | H : forall x, In x _ -> heap_expression x |- follows _ _ _ (heval _ _ _ _ _ _ _ _ _ ?a) _ =>
      apply (proj1 (H a ltac:(cbn [In]; tauto)))
  end.
Ltac heap_step := first [assumption | sub_eval | apply follows_undefined | apply follows_ret | apply follows_take_arm | follow_step].
Ltac heap_cheap := repeat (cbv beta iota zeta; heap_step).

Lemma heap_expressions : forall es, Forall heap_expression es -> Forall heap_evaluates es.
Proof. intros es H. induction H; constructor; [apply H | assumption]. Qed.

Theorem heap_evaluation_follows : forall e, heap_evaluates e.
Proof.
  enough (H : (forall e, heap_expression e) /\ (forall s : stmt, True) /\ (forall i : init, True) /\ (forall c : condition, True))
    by (intros e; exact (proj1 (proj1 H e))).
  apply syntax_induction; intros; try exact I;
    (split; [unfold heap_evaluates; intros sc env; cbn [heval] | first [exact I | exact (proj1 H) | exact (heap_expressions _ H0)]]).
  (* EInt EBool EStr EChr ENull EThis EId EMember EArrow EIndex *)
  1-10: heap_cheap.
  (* ECall *)
  1: { pose proof (heap_expressions _ H0) as He. rewrite Forall_forall in H0. destruct f; try apply follows_undefined.
    + destruct (String.eqb s "std::move"); [heap_cheap|]. destruct (String.eqb s "std::forward"); [heap_cheap|].
      destruct (String.eqb s "std::make_unique").
      { destruct es as [|e [|]]; try apply follows_undefined; destruct e as [| | | | | | | | | |g qs| | | | | | | | | | | |]; try apply follows_undefined;
          destruct g; try apply follows_undefined.
        pose proof (proj2 (H0 _ (or_introl eq_refl))) as Hq. cbn beta iota in Hq.
        apply follows_chain; [apply heap_arguments; exact Hq|]. intros rs. apply follows_chain; [apply follows_make_node | intros v; apply follows_ret]. }
      apply follows_chain; [apply heap_arguments; exact He | intros rs; apply follows_hcall_named].
    + assert (Hf : heap_evaluates f) by exact (proj2 H).
      assert (M : follows allowed near far
        (r <- heval N layout refuse inst width less call sc env f ;
         rs <- (fix args (es : list expr) : exec (list rv) :=
            match es with
            | [] => ret []
            | EExpand (ECall (EId _ _) [EId x _]) :: es =>
                match assoc x env with Some (HPack rs) => rest <- args es ; ret (rs ++ rest)%list | _ => undefined end
            | e :: es => r <- heval N layout refuse inst width less call sc env e ; rest <- args es ; ret (r :: rest)
            end) es ; hmethod s r rs)
        (r <- heval N layout refuse inst width less call' sc env f ;
         rs <- (fix args (es : list expr) : exec (list rv) :=
            match es with
            | [] => ret []
            | EExpand (ECall (EId _ _) [EId x _]) :: es =>
                match assoc x env with Some (HPack rs) => rest <- args es ; ret (rs ++ rest)%list | _ => undefined end
            | e :: es => r <- heval N layout refuse inst width less call' sc env e ; rest <- args es ; ret (r :: rest)
            end) es ; hmethod s r rs)).
      { apply follows_chain; [apply Hf|]. intros r. apply follows_chain; [apply heap_arguments; exact He | intros rs; apply follows_hmethod]. }
      clear H. destruct f; try exact M.
      destruct (assoc s0 env); [exact M|]. destruct (allocator_of _) as [u|]; [|exact M].
      apply follows_chain; [apply heap_arguments; exact He | intros rs; apply follows_hallocator].
    + destruct l; try apply follows_undefined. heap_cheap.
    + apply follows_chain; [apply heap_arguments; exact He | intros rs; apply calls].
    + apply follows_chain; [apply (proj2 H)|]. intros r. apply follows_chain; [destruct through; heap_cheap|]. intros o.
      apply follows_chain; [apply heap_arguments; exact He | intros rs; apply follows_call_member_heap]. }
  (* Braced initializer lists preserve element evaluation order. *)
  2: { apply follows_chain; [|intros ?; apply follows_ret].
       induction H as [|e es He Hs IH]; [apply follows_ret|].
       apply follows_chain; [apply (proj1 He)|]. intros r. apply follows_chain; [apply follows_hobtain|].
       intros v. apply follows_chain; [exact IH|]. intros vs. apply follows_ret. }
  (* The rest. *)
  all: try apply follows_undefined.
  all: try (apply follows_chain; [apply (proj1 H)|]; intros r; apply follows_chain; [apply follows_htruth|];
            intros []; apply follows_take_arm; [apply (proj1 H0) | apply (proj1 H1)]; fail).
  all: heap_cheap.
Qed.
Local Hint Resolve heap_evaluation_follows : runs.
Ltac heap_pieces ::= repeat (cbv beta iota zeta; first [assumption | apply follows_ret | apply follows_undefined | exact (heap_evaluation_follows _ _ _) | apply follows_hobtain | apply follows_take_arm
  | apply follows_deleting | apply follows_unwinding | follow_step]).

Lemma follows_hinit : forall sc env t i,
  follows allowed near far (hinit N layout refuse inst width less call sc env t i)
    (hinit N layout refuse inst width less call' sc env t i).
Proof. intros sc env t i. unfold hinit. destruct i as [|e|[|e [|]]|[|e [|]]]; repeat (cbv beta iota zeta; first [apply follows_ret | apply follows_undefined | apply follows_chain; [exact (heap_evaluation_follows _ _ _) | intros ?] | follow_step]). Qed.
Local Hint Resolve follows_hinit : runs.

Definition heap_continues {A} (k k' : henv -> exec A) : Prop := forall env, follows allowed near far (k env) (k' env).
Definition heap_executes (s : stmt) : Prop := forall sc kind current env k k', heap_continues k k' ->
  (forall x, current = Some x -> allowed x) ->
  follows allowed near far (hstmt N layout refuse inst width less call sc kind current env s k)
    (hstmt N layout refuse inst width less call' sc kind current env s k').

Lemma heap_values : forall sc env es,
  follows allowed near far
    ((fix values (es : list expr) : exec (list value) := match es with
      | [] => ret []
      | e :: es => r <- heval N layout refuse inst width less call sc env e ; v <- hobtain refuse r ;
                   vs <- values es ; ret (v :: vs) end) es)
    ((fix values (es : list expr) : exec (list value) := match es with
      | [] => ret []
      | e :: es => r <- heval N layout refuse inst width less call' sc env e ; v <- hobtain refuse r ;
                   vs <- values es ; ret (v :: vs) end) es).
Proof. intros sc env es. induction es as [|e es IH]; heap_pieces. Qed.
Local Hint Resolve heap_values : runs.

Lemma allowed_any : forall e, allowed e.
Proof. exact throwing. Qed.

Lemma follows_helement : forall sc env t xs k k', heap_continues k k' -> forall p,
  follows allowed near far (helement N layout refuse inst sc env t xs k p)
    (helement N layout refuse inst sc env t xs k' p).
Proof.
  intros sc env t xs k k' K p. unfold helement.
  destruct xs as [|x [|y ys]].
  2: { destruct (htyped _ _ _ _); [|apply follows_undefined]. destruct (is_reference t); [apply K|].
       apply follows_chain; [apply follows_hinto|]. intros v. apply follows_local. intros q. apply K. }
  all: destruct (is_reference t);
    try (apply follows_chain; [apply follows_hobtain|]; intros v; apply follows_local; intros q);
    (apply follows_chain; [apply follows_members_of|]; intros ps;
     destruct (bind_all _ _ _); [apply K|apply follows_undefined]).
Qed.

Lemma follows_hrange : forall sc env e b b',
  (forall p, follows allowed near far (b p) (b' p)) ->
  follows allowed near far (hrange N layout refuse inst width less call sc env e b)
    (hrange N layout refuse inst width less call' sc env e b').
Proof.
  intros sc env e b b' B. unfold hrange.
  assert (O : forall r, follows allowed near far (ps <- elements r ; for_each ps b) (ps <- elements r ; for_each ps b'))
    by (intros r; apply follows_chain; [apply follows_elements | intros ps; apply follows_for_each, B]).
  match goal with
  | |- follows _ _ _ (on_reversed _ _ ?f) (on_reversed _ _ ?g) =>
      assert (F : follows allowed near far f g)
  end.
  { apply follows_chain; [exact (heap_evaluation_follows e sc env)|]. intros [v|p|p]; [destruct v|..]; cbv beta iota;
      first [apply O | apply follows_local; intros ?; apply O]. }
  destruct e as [| | | | | | | | | |f es| | | | | | | | | | | |]; try exact F. destruct f; try exact F.
  destruct es as [|a [|a' rest]]; try exact F. cbn [on_reversed].
  destruct (String.eqb _ "std::views::reverse"%string); [|exact F].
  apply follows_chain; [exact (heap_evaluation_follows a sc env)|]. intros r.
  apply follows_chain; [apply follows_elements|]. intros ps. apply follows_for_each, B.
Qed.

Theorem heap_execution_follows : forall s, heap_executes s.
Proof.
  enough (H : (forall e : expr, True) /\ (forall s, heap_executes s) /\ (forall i : init, True) /\ (forall c : condition, True))
    by exact (proj1 (proj2 H)).
  apply syntax_induction; intros; try exact I; unfold heap_executes in *; intros sc kind current env kk kk' K Cur; cbn [hstmt].
  all: try match goal with |- follows _ _ _ (if is_reference ?t then _ else _) _ => destruct (is_reference t); [apply follows_undefined|] end.
  all: try solve [heap_pieces].
  all: first
  [ solve [apply follows_then; [|apply K]; apply follows_hrange, follows_helement; intros env';
      apply H0; [intros ?; apply follows_ret | exact Cur]]
  | solve [apply H; [|exact Cur]; intros env'; apply H0; assumption]
  | solve [apply follows_then; [apply H; [intros e; apply follows_ret | exact Cur] | apply K]]
  | solve [destruct (htyped _ _ _ _); [|apply follows_undefined]; apply follows_chain; [apply follows_hinit|];
      intros ?; apply follows_local; intros ?; apply K]
  | solve [destruct c; try apply follows_undefined; apply follows_then; [|apply K]; apply H; [|exact Cur]; intros env';
      apply follows_chain; [exact (heap_evaluation_follows _ _ _)|]; intros ?; apply follows_chain; [apply follows_htruth|];
      intros []; [apply H1 | apply H2]; (try exact Cur); intros ?; apply follows_ret]
  | solve [destruct c as [e|t x e]; (apply follows_then; [|apply K]); apply (follows_repeat allowed near far nearer);
      first [ apply follows_ret
            | apply follows_chain; [exact (heap_evaluation_follows _ _ _) | intros ?; apply follows_htruth]
            | apply H0; [intros ?; apply follows_ret | exact Cur]
            | destruct (htyped _ _ _ _); [|apply follows_undefined]; apply follows_chain; [exact (heap_evaluation_follows _ _ _)|]; intros ?;
              apply follows_chain; [apply follows_hinto|]; intros ?; apply follows_local; intros ?;
              apply follows_chain; [apply follows_htruth|]; intros []; [apply H0; [intros ?; apply follows_ret | exact Cur] | apply follows_ret]]]
  | solve [apply follows_then; [|apply K]; apply H; [|exact Cur]; intros env'; apply (follows_repeat allowed near far nearer);
      first [ apply follows_chain; [exact (heap_evaluation_follows _ _ _) | intros ?; apply follows_htruth]
            | apply H2; [intros ?; apply follows_ret | exact Cur]
            | apply follows_chain; [exact (heap_evaluation_follows _ _ _) | intros _; apply follows_ret]]]
  | solve [apply follows_then; [|apply K]; apply follows_catching; [apply H; [intros ?; apply follows_ret | exact Cur]|];
      intros x Ax; induction H0 as [|[t h] hs Hh Hs IH]; [exact I|]; cbn [fst snd] in *;
      destruct (catches t x); [apply Hh; [intros ?; apply follows_ret | intros y E; injection E as <-; exact Ax] | exact IH]]
  | solve [destruct c as [e|t x e]; (apply follows_then; [|apply K]); apply (follows_repeat allowed near far nearer);
      first [ apply follows_ret
            | apply follows_chain; [exact (heap_evaluation_follows _ _ _) | intros ?; apply follows_htruth]
            | first [apply H | apply H0 | apply H1]; [intros ?; apply follows_ret | exact Cur]
            | destruct (htyped _ _ _ _); [|apply follows_undefined]; apply follows_chain; [exact (heap_evaluation_follows _ _ _)|]; intros ?;
              apply follows_chain; [apply follows_hinto|]; intros ?; apply follows_local; intros ?;
              apply follows_chain; [apply follows_htruth|]; intros [];
              [first [apply H | apply H0 | apply H1]; [intros ?; apply follows_ret | exact Cur] | apply follows_ret]]]
  | solve [destruct o as [e|]; [|destruct current; [apply follows_raise, allowed_any | apply follows_undefined]];
      destruct e; try apply follows_undefined;
      lazymatch goal with |- follows _ _ _ (match ?c with _ => _ end) _ => destruct c; try apply follows_undefined end;
      lazymatch goal with |- follows _ _ _ (match ?l with _ => _ end) _ => destruct l; [apply follows_raise, allowed_any | apply follows_undefined] end] ].
Qed.

Lemma follows_hstmt : forall s sc kind current env (k k' : henv -> exec control), heap_continues k k' ->
  (forall x, current = Some x -> allowed x) ->
  follows allowed near far (hstmt N layout refuse inst width less call sc kind current env s k)
    (hstmt N layout refuse inst width less call' sc kind current env s k').
Proof. intros s. exact (heap_execution_follows s). Qed.

Lemma follows_hargs : forall sc env es,
  follows allowed near far (hargs N layout refuse inst width less call sc env es)
    (hargs N layout refuse inst width less call' sc env es).
Proof.
  intros sc env es. induction es as [|e es IH]; cbn [hargs]; [apply follows_ret|].
  assert (Step : follows allowed near far
    (r <- heval N layout refuse inst width less call sc env e ;
     rest <- hargs N layout refuse inst width less call sc env es ; ret (r :: rest))
    (r <- heval N layout refuse inst width less call' sc env e ;
     rest <- hargs N layout refuse inst width less call' sc env es ; ret (r :: rest))).
  { apply follows_chain; [exact (heap_evaluation_follows _ _ _)|]. intros r. apply follows_chain; [exact IH | intros rest; apply follows_ret]. }
  destruct e; try exact Step. destruct e; try exact Step. destruct e; try exact Step.
  destruct l as [|a l]; try exact Step. destruct a; try exact Step. destruct l; [|exact Step].
  destruct (assoc s0 env) as [[]|]; try apply follows_undefined. apply follows_chain; [exact IH | intros rest; apply follows_ret].
Qed.
Local Hint Resolve follows_hargs : runs.
Lemma follows_hconstruct : forall t rs, follows allowed near far (hconstruct layout refuse t rs) (hconstruct layout refuse t rs).
Proof. intros t rs. unfold hconstruct. heap_pieces. Qed.
Local Hint Resolve follows_hconstruct : runs.
Lemma follows_hinit_member : forall sc env t i,
  follows allowed near far (hinit_member N layout refuse inst width less call sc env t i)
    (hinit_member N layout refuse inst width less call' sc env t i).
Proof.
  intros sc env t i. unfold hinit_member.
  destruct (piecewise i) as [[xs ys]|]; [destruct t|]; heap_pieces.
Qed.
Local Hint Resolve follows_hinit_member : runs.
Lemma follows_hinit_members : forall A sc env this inits fields (k k' : exec A), follows allowed near far k k' ->
  follows allowed near far (hinit_members N layout refuse inst width less call sc env this inits fields k)
    (hinit_members N layout refuse inst width less call' sc env this inits fields k').
Proof.
  intros A sc env this inits fields k k' K. induction fields as [|f fields IH]; cbn [hinit_members]; [exact K|].
  destruct (intern N (fld_name f)); [|apply follows_undefined]. destruct (htyped _ _ _ _); [|apply follows_undefined].
  apply follows_chain; [heap_pieces|]. intros v. apply follows_chain; [heap_pieces|]. intros _.
  apply follows_unwinding; [heap_pieces | exact IH].
Qed.

Lemma follows_hbind : forall A sc f ps args env (k k' : henv -> exec A), heap_continues k k' ->
  follows allowed near far (hbind N layout refuse inst sc f ps args env k) (hbind N layout refuse inst sc f ps args env k').
Proof.
  intros A sc f ps. induction ps as [|p ps IH]; intros args env k k' K; cbn [hbind].
  - destruct args; [apply K | apply follows_undefined].
  - destruct (is_pack p); [apply K|]. destruct args as [|a args]; [apply follows_undefined|].
    unfold hdeclare. destruct (par_type p); try (destruct a; heap_pieces; fail);
      try (destruct (htyped _ _ _ _); [|apply follows_undefined]; apply follows_chain; [apply follows_hinto|];
           intros v; apply follows_local; intros q; apply IH; exact K).
    all: first [ solve [destruct a; [apply follows_cell; intros q|..]; apply IH; exact K]
               | solve [destruct a; [apply follows_cell; intros q| destruct (forwarding _ _); [|apply follows_undefined] |]; apply IH; exact K] ].
Qed.

Theorem follows_hrun : forall f args,
  follows allowed near far (hrun N layout refuse inst width less call f args)
    (hrun N layout refuse inst width less call' f args).
Proof.
  intros f args. unfold hrun. cbv zeta. destruct (fn_body f) as [body|]; [|apply follows_undefined].
  destruct (hkind _ _ _) as [kind|]; [|apply follows_undefined].
  destruct (fn_noexcept f); try apply follows_quiet.
  all: destruct (String.eqb (fn_name f) _).
  all: try (destruct (intern N (fn_class f)); [|apply follows_undefined]; apply follows_cell; intros this; apply follows_hbind; intros env;
      apply follows_hinit_members;
      apply follows_chain; [apply follows_hstmt; [intros ?; apply follows_ret | intros x E; discriminate]|]; intros c; heap_pieces; fail).
  all: destruct (String.eqb (fn_class f) "" || fn_static f); [|destruct args as [|this args]; [apply follows_undefined | apply follows_located; intros p]].
  all: apply follows_hbind; intros env.
  all: apply follows_chain; [apply follows_hstmt; [intros ?; apply follows_ret | intros x E; discriminate]|]; intros c.
  all: heap_pieces.
Qed.

End HeapRuns.

Section HeapDepths.

Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable refuse : platform.
Variable inst : list (string * rty).
Variable width : Z.
Variable less : precedes.
Hypothesis steady_less : forall near far, near <= far -> forall a b, follows (fun _ => True) near far (less a b) (less a b).
Variable functions : list (positive * func).

Lemma heap_at_follows : forall near far, near <= far -> forall m m' i args, m <= m' ->
  follows (fun _ => True) near far (heap_at N layout refuse inst width less functions m i args)
    (heap_at N layout refuse inst width less functions m' i args).
Proof.
  intros near far L m. induction m as [|m IH]; intros [|m'] i args M; cbn [heap_at]; try apply follows_diverge; [lia|].
  destruct (table_lookup i functions) as [f|]; [|apply follows_undefined].
  apply (follows_hrun refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) (fun _ => I) near far L N layout inst width less (steady_less near far L)).
  intros j bs. apply IH. lia.
Qed.
Theorem heap_deeper : forall i args s d d' o, d <= d' ->
  heap_run N layout refuse inst width less functions i args d s = Some o ->
  heap_run N layout refuse inst width less functions i args d' s = Some o.
Proof.
  intros i args s d d' o L H. pose proof (heap_at_follows d d' L d d' i args L s) as F. unfold heap_run in H |- *. rewrite H in F.
  destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.
(* A heap function ends as its body does. *)
Theorem heap_ends : forall i f args s o, table_lookup i functions = Some f ->
  ends (hrun N layout refuse inst width less (heap_run N layout refuse inst width less functions) f args) s o ->
  ends (heap_run N layout refuse inst width less functions i args) s o.
Proof.
  intros i f args s o T [n R]. exists (S n). intros [|d] L; [lia|]. unfold heap_run. cbn [heap_at]. rewrite T.
  assert (Nd : d <= S d) by lia.
  pose proof (follows_hrun refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) (fun _ => I) d (S d) Nd N layout inst width less
    (steady_less d (S d) Nd) (heap_run N layout refuse inst width less functions)
    (heap_at N layout refuse inst width less functions d)
    (fun j bs u => heap_at_follows d (S d) Nd d d j bs (le_n d) u) f args s) as F.
  rewrite (R d ltac:(lia)) in F. destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.
Lemma wp_heap_enter : forall i f args Q E s, table_lookup i functions = Some f ->
  wp (hrun N layout refuse inst width less (heap_run N layout refuse inst width less functions) f args) Q E s ->
  wp (heap_run N layout refuse inst width less functions i args) Q E s.
Proof.
  intros i f args Q E s T [o [H K]]. exists o. split; [exact (heap_ends i f args s o T H) | exact K].
Qed.

End HeapDepths.
