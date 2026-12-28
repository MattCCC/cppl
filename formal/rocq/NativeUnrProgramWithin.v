(* The parts of a program that NativeUnrProgram realizes before it goes over
   the syntax, with a bound on the nesting of the calls: what the evaluator does
   with the functions of the program (comparisons, conversions, members), its
   names, and its groups of operands. NativeUnrTextWithin goes over the syntax.

   c bounds a call of a function (`calls`): the call itself and all below it.
   What a part of the evaluator calls besides is one of three things, and each
   says what it needs:
   - a member of a marked class, entered by its number. It may order the keys
     of a map by a function, so it takes S c (realizes_marked_method); the
     constructor, the destructor and the conversion to a std::span call nothing
     and take 1 (realizes_nothing, realizes_declare_handed);
   - a lambda that has a name. The names say how deep each nests: linked b env ls
     is NativeUnrProgram.linked where a lambda named x is realized within b x.
     What binds names further on keeps b, and a larger b will do as well
     (linked_more);
   - nothing else. The frames of a scope, a handler or a group are no calls.

   What the compiler answers about names, and how an operand rests, does not
   depend on a bound and is taken from NativeUnrProgram through linked_plain
   and same_plain. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxInduction NativeCxxEquations NativeCxxDepth
  NativeCxxProgramDepth NativeUnrMachine NativeUnrRealize NativeUnrProgram NativeUnrNesting NativeUnrWithin NativeUnrOrderWithin.
From CppL Require NativeUnrLibrary NativeUnrMarks NativeUnrSource NativeUnrOrder.
Module Base := NativeUnrProgram.
Module Marks := NativeUnrMarks.
Module Order := NativeUnrOrder.
Import ListNotations NativeUnrNesting.Walk.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Section Program.
(* As in NativeUnrProgram. *)
Variables platform_ evaluator : platform.
Hypothesis alike : forall op i ds, serve evaluator op i ds = serve platform_ op i ds.
Variable most : nat.
Hypothesis two : 2 <= most.
Hypothesis skips : forall n, most <= turn evaluator n.
Hypothesis ordered_alike : forall X m (xs : list X) n, m <= most ->
  ordered m (turn evaluator n) xs = ordered m (turn platform_ n) xs.
Variable enter : positive -> list rv -> command.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable T : tables.
Variable Mk : Marks.marks.
Local Abbreviation open := (Text.lambda_body N global layout T Mk).
Variable near : nat.
Local Abbreviation realizes_in := (NativeUnrWithin.realizes_in platform_ enter open near).

Variable call : positive -> list rv -> exec rv.
(* A call of a function nests at most c calls, its own among them. *)
Variable c : nat.
Hypothesis calls : forall i code args, realizes_in c (call i args) (Text.call (Marks.variant (Marks.mk_limit Mk) i code) args).
Hypothesis marked : forall i mk args, Marks.mark_at Mk i = Some mk ->
  enter i args = Text.member_program layout T Mk i mk args Return.
Hypothesis tabled : forall i u args, Marks.table_at Mk i = Some u ->
  enter i args = Text.table_program layout T Mk i u args Return.

(* Names: a lambda of env named x nests at most b x calls, its own among them. *)
Definition matched (b : nat) (x : binding) (l : link) : Prop :=
  match x, l with
  | BObj t p, LObj u q | BRef t p, LRef u q => t = u /\ p = q
  | BType t, LType u => t = u
  | BTypeOf p, LTypeOf q => p = q
  | BFun g, LFun f => forall args, realizes_in b (g args) (Text.apply f args)
  | _, _ => False
  end.
Definition linked (b : string -> nat) (env : environment) (ls : links) : Prop :=
  Forall2 (fun x y => fst x = fst y /\ matched (b (fst x)) (snd x) (snd y)) env ls.

Lemma linked_more : forall b b' env ls, (forall x, b x <= b' x) -> linked b env ls -> linked b' env ls.
Proof.
  intros b b' env ls Le H. induction H as [|[x v] [y l] env ls [E B] H IH]; constructor; [|exact IH]. split; [exact E|].
  cbn [fst snd] in *. destruct v, l; cbn [matched] in *; try exact B. intros args. exact (realizes_more _ _ _ _ _ _ _ _ _ (Le x) (B args)).
Qed.
(* The names as NativeUnrProgram has them. *)
Lemma linked_plain : forall b env ls, linked b env ls -> Base.linked platform_ enter N global layout T Mk near env ls.
Proof.
  intros b env ls H. induction H as [|[x v] [y l] env ls [E B] H IH]; constructor; [|exact IH]. split; [exact E|].
  cbn [snd] in *. destruct v, l; cbn [matched Base.matched] in *; try exact B. intros args. exact (realizes_bounded _ _ _ _ _ _ _ _ (B args)).
Qed.
Lemma linked_assoc : forall b env ls, linked b env ls -> forall x,
  match assoc x env, assoc x ls with Some v, Some l => matched (b x) v l | None, None => True | _, _ => False end.
Proof.
  intros b env ls H x. induction H as [|[y v] [y' l] env ls [E B] H IH]; cbn [assoc fst snd] in *; [exact I|].
  subst y'. destruct (String.eqb _ _) eqn:Q; [|exact IH]. apply String.eqb_eq in Q. subst. exact B.
Qed.
Lemma linked_cons : forall b x v l env ls, matched (b x) v l -> linked b env ls -> linked b ((x, v) :: env) ((x, l) :: ls).
Proof. intros. constructor; [split; [reflexivity | assumption] | assumption]. Qed.
Ltac look_up H :=
  let A := fresh "A" in
  lazymatch type of H with linked ?b ?env ?ls =>
    match goal with |- context [assoc ?x ls] =>
      pose proof (linked_assoc _ _ _ H x) as A;
      destruct (assoc x env) as [[]|]; destruct (assoc x ls) as [[]|]; cbn [matched] in A;
      try contradiction; try (destruct A); subst
    end
  end.
Lemma linked_this : forall b env ls, linked b env ls -> Text.this_place ls = this_place env.
Proof. intros b env ls H. exact (Base.linked_this _ _ _ _ _ _ _ _ _ _ (linked_plain _ _ _ H)). Qed.

Section Width.
Variable w : nat.
Local Abbreviation realizes := (NativeUnrWithin.realizes_in platform_ enter open near w).
Local Abbreviation orders := (NativeUnrWithin.orders platform_ enter open near w).
Local Abbreviation orders_at := (NativeUnrWithin.orders_at platform_ enter open near w).
Definition continues {A} (b : string -> nat) (k : environment -> exec A) (k' : links -> L.prog A) : Prop :=
  forall env ls, linked b env ls -> realizes (k env) (k' ls).

(* A look at an object, ahead of what is realized whatever is seen; what a call
   returns as a value, ahead of what takes the value; a program that does
   nothing, ahead of one that is realized; a destructor that does nothing. *)
Lemma realizes_behind_look : forall A p (f : value -> exec A) (q : L.prog A), (forall v, realizes (f v) q) ->
  realizes (chain (peek p) f) (L.sequel (L.anchor p) (fun _ => q)).
Proof.
  intros A p f q F s. unfold chain, peek. destruct (fetch (memory s) p) as [v|] eqn:G; [|exact I].
  pose proof (realizes_anchor platform_ enter open near w p s) as Q. unfold anchor in Q. unfold fetch in G.
  destruct (lookup (root p) (memory s)) as [o|]; [|discriminate G]. destruct (current p o); [|discriminate G].
  specialize (F v s). destruct (f v near s) as [[t a|t e| |]|]; try exact I; intros k K.
  - eapply stays_trans; [exact (Q (fun _ => q k) K) | exact (F k K)].
  - eapply within_before; [apply paid_lasting | exact (Q (fun _ => q k) K) | exact (F k K)].
Qed.
Lemma realizes_sequel_value : forall B (m : exec value) (p : L.prog rv) (f : value -> exec B) (q : rv -> L.prog B),
  realizes (v <- m ; ret (RVal v)) p -> (forall v, realizes (f v) (q (RVal v))) -> realizes (chain m f) (L.sequel p q).
Proof.
  intros B m p f q P F s. specialize (P s). unfold chain in *. destruct (m near s) as [[t a|t e| |]|]; try exact I.
  - specialize (F a t). destruct (f a near t) as [[u b|u e| |]|]; try exact I; intros k K.
    + eapply stays_trans; [exact (P (fun x => q x k) K) | exact (F k K)].
    + eapply within_before; [apply paid_lasting | exact (P (fun x => q x k) K) | exact (F k K)].
  - intros k K. exact (P (fun x => q x k) K).
Qed.
Lemma realizes_ahead : forall A B (a : A) (q : L.prog A) (m : exec B) (p : L.prog B), realizes (ret a) q -> realizes m p ->
  realizes m (L.sequel q (fun _ => p)).
Proof.
  intros A B a q m p Q P. change m with (chain (ret a) (fun _ : A => m)). apply realizes_sequel; [exact Q | intros _; exact P].
Qed.
Lemma realizes_undestroyed : forall A (q : L.prog unit) (m : exec A) p, realizes (ret tt) q -> realizes m p ->
  realizes m (L.destroying q p).
Proof.
  intros A q m p Q P. pose proof (realizes_destroying platform_ enter open near w A (ret tt) q m p Q P) as H.
  intros s. specialize (H s). rewrite destroying_nothing in H. exact H.
Qed.
(* The constructor and the destructor of a marked class: one call. *)
Lemma realizes_nothing : 1 <= w -> forall i mk p, Marks.mark_at Mk i = Some mk ->
  Marks.mark_role mk = Marks.Constructs \/ Marks.mark_role mk = Marks.Destroys ->
  realizes (ret (RVal VUnit)) (Text.call i [RLoc p]).
Proof.
  intros Room i mk p At Ro. eapply realizes_more; [exact Room|].
  apply (realizes_invoke _ _ _ _ 0 _ i [RLoc p] (L.done (RVal VUnit))); [apply realizes_ret|].
  rewrite (marked i mk [RLoc p] At). unfold Text.member_program. destruct Ro as [-> | ->]; reflexivity.
Qed.
Lemma realizes_field_access : forall b f r, realizes (field_access b f r) (Text.field_access b f r).
Proof. intros b f r. unfold field_access, Text.field_access. realize. Qed.

(* What the evaluator does with the functions of the program. *)
Section Called.
Hypothesis room : c <= w.
Lemma calls_plain : forall i args, realizes (call i args) (Text.call i args).
Proof. intros i args. exact (realizes_more _ _ _ _ _ _ _ _ _ room (calls i 0%N args)). Qed.
Hint Resolve calls_plain realizes_field_access : nested.
Lemma realizes_call_member : forall k i o args, realizes (call_member call k i o args) (Text.call_member k i o args).
Proof. intros k i o args. unfold call_member, Text.call_member. realize. Qed.
Lemma realizes_truth : forall us r, realizes (truth call us r) (Text.truth us r).
Proof. intros us r. unfold truth, Text.truth. realize. Qed.
Lemma realizes_dereference : forall us r, realizes (dereference call us r) (Text.dereference us r).
Proof. intros us r. unfold dereference, Text.dereference. realize. Qed.
Lemma realizes_arrow : forall us r, realizes (arrow call us r) (Text.arrow us r).
Proof. intros us r. unfold arrow, Text.arrow. realize. Qed.
Hint Resolve realizes_call_member realizes_truth realizes_dereference realizes_arrow : nested.
Lemma realizes_map_order : forall us o, orders (map_order call us o) (Text.map_order us o).
Proof. intros us o a b. unfold map_order, Text.map_order. destruct o; [realize | apply orders_natural]. Qed.
Lemma realizes_with_order : forall A us p (k : precedes -> exec A) (k' : L.precedes -> L.prog A),
  (forall less less', orders less less' -> realizes (k less) (k' less')) -> realizes (with_order call us p k) (Text.with_order us p k').
Proof.
  intros A us p k k' K. unfold with_order, Text.with_order. apply realizes_sequel; [realize|]. intros m. apply K, realizes_map_order.
Qed.
(* A map that a class of the program orders. *)
Lemma realizes_map_compare : forall us k, orders_at (map_compare call us k) (Text.map_compare us k).
Proof. intros us k a b. unfold map_compare, Text.map_compare. realize. Qed.
Lemma realizes_by_order : forall A us p (k : precedes_at -> exec A) (k' : L.precedes_at -> L.prog A)
    (m : precedes -> exec A) (m' : L.precedes -> L.prog A),
  (forall less less', orders_at less less' -> realizes (k less) (k' less')) ->
  (forall less less', orders less less' -> realizes (m less) (m' less')) ->
  realizes (by_order call us p k m) (Text.by_order us p k' m').
Proof.
  intros A us p k k' m m' K M. unfold by_order, Text.by_order. apply realizes_sequel; [realize|]. intros x.
  destruct (fst (fst (fst x))) as [k0|]; [apply K, realizes_map_compare | apply M, realizes_map_order].
Qed.
Lemma digits_alike : forall n, Nat.modulo (turn evaluator n) 2 = Nat.modulo (turn platform_ n) 2.
Proof. exact (Base.bits_alike platform_ evaluator most two ordered_alike). Qed.
Lemma realizes_index_any : forall us r i, realizes (index_any layout evaluator call us r i) (Text.index_any layout us r i).
Proof.
  intros us r i. unfold index_any, Text.index_any. realize;
    first [apply realizes_with_order; intros; eauto with nested
    |apply realizes_compared_emplace; first [exact digits_alike | exact alike | apply realizes_map_compare | realize]].
Qed.
Lemma realizes_compared_method : forall less less' m p args, orders_at less less' ->
  realizes (compared_method layout evaluator less m p args) (Text.compared_method layout less' m p args).
Proof.
  intros less less' m p args O. unfold compared_method, Text.compared_method.
  destruct args as [|a [|b [|x [|d args]]]]; try apply realizes_undefined.
  - destruct (String.eqb m "find"); [apply realizes_compared_find; first [exact digits_alike | exact O]|].
    destruct (String.eqb m "erase"); [|apply realizes_undefined].
    apply realizes_sequel; [realize|]. intros x.
    destruct (iterator_argument x); [apply realizes_map_erase, orders_natural|].
    apply realizes_sequel; [apply realizes_compared_find; first [exact digits_alike | exact O]|].
    intros it. destruct (map_iter_position it) as [[q n]|]; [|apply realizes_undefined].
    apply realizes_sequel; [realize|]. intros z. destruct (Nat.eqb n (List.length (snd z))); [realize|].
    apply realizes_sequel; [apply realizes_map_erase, orders_natural|realize].
  - apply realizes_compared_emplace; first [exact digits_alike | exact alike | exact O | realize].
  - apply realizes_compared_emplace; first [exact digits_alike | exact alike | exact O | realize].
Qed.
Lemma realizes_map_method : forall us m r args, realizes (map_method layout evaluator call us m r args) (Text.map_method layout us m r args).
Proof.
  intros us m r args. unfold map_method, Text.map_method. apply realizes_located. intros p. apply realizes_by_order.
  - intros less less' O. apply realizes_compared_method, O.
  - intros less less' O.
    destruct args as [|a [|b [|x [|d args]]]]; realize; apply realizes_map_emplace; auto; realize.
Qed.
Hint Resolve realizes_index_any realizes_map_method : nested.
Lemma realizes_library_method : forall us m r args,
  realizes (library_method layout evaluator call us m r args) (Text.library_method layout us m r args).
Proof. intros us m r args. unfold library_method, Text.library_method. realize. Qed.

(* An object of a class with a destructor, or of a marked class: the machine
   calls the constructor and the destructor of that one, and they do nothing. *)
Lemma realizes_with_object : forall A cl t v (k : place -> exec A) k', (cl <> None -> 1 <= w) -> (forall p, realizes (k p) (k' p)) ->
  realizes (with_object T call t v k) (Text.with_object T Mk cl t v k').
Proof.
  intros A cl t v k k' One K. unfold with_object, Text.with_object. apply realizes_cell. intros p. cbv zeta.
  assert (Ctor : forall (m : exec A) q, realizes m q ->
    realizes m (match Text.constructor_of Mk cl with Some i => L.sequel (Text.call i [RLoc p]) (fun _ => q) | None => q end)).
  { intros m q Q. destruct (Text.constructor_of Mk cl) as [i|] eqn:C; [|exact Q]. unfold Text.constructor_of in C.
    destruct cl as [cl|]; [|discriminate C]. apply Marks.chosen_found in C as (mk & At & _ & Ro).
    exact (realizes_ahead _ _ (RVal VUnit) _ _ _ (realizes_nothing (One ltac:(discriminate)) i mk p At (or_introl Ro)) Q). }
  apply Ctor. destruct (destructor T t) as [i|]; [apply realizes_destroying; [realize | apply K]|].
  destruct (Text.destructor_of Mk cl) as [i|] eqn:D; [|apply K]. unfold Text.destructor_of in D.
  destruct cl as [cl|]; [|discriminate D]. apply Marks.chosen_found in D as (mk & At & _ & Ro).
  apply realizes_undestroyed; [|apply K].
  apply (realizes_ahead _ _ (RVal VUnit)); [exact (realizes_nothing (One ltac:(discriminate)) i mk p At (or_intror Ro)) | apply realizes_ret].
Qed.
End Called.
End Width.

(* A member of a marked class, called by its number: the operation of the
   library that the evaluator runs in place, one call deeper. *)
Lemma realizes_marked_method : forall w, S c <= w -> forall k m r args,
  realizes_in w (library_method layout evaluator call (functors T) m r args) (Text.marked_method layout T Mk k m r args).
Proof.
  intros w Room k m r args. unfold Text.marked_method.
  destruct (Marks.chosen Mk k (Marks.Method m) (Text.forms args)) as [i|] eqn:C; [|apply realizes_library_method; lia].
  destruct (Marks.chosen_found _ _ _ _ _ C) as (mk & At & Cl & Ro). eapply realizes_more; [exact Room|].
  apply (realizes_invoke _ _ _ _ c _ i (r :: args) (Text.library_method layout (functors T) m r args)); [apply realizes_library_method; lia|].
  rewrite (marked i mk (r :: args) At). unfold Text.member_program. rewrite Ro, Cl, C, Pos.eqb_refl. reflexivity.
Qed.
Lemma realizes_marked_index : forall w, S c <= w -> forall k r i,
  realizes_in w (index_any layout evaluator call (functors T) r i) (Text.marked_index layout T Mk k r i).
Proof.
  intros w Room k r i. unfold Text.marked_index.
  destruct (Marks.chosen Mk k Marks.Index (Text.forms [i])) as [f|] eqn:C; [|apply realizes_index_any; lia].
  destruct (Marks.chosen_found _ _ _ _ _ C) as (mk & At & _ & Ro). eapply realizes_more; [exact Room|].
  apply (realizes_invoke _ _ _ _ c _ f [r; i] (Text.index_any layout (functors T) r i)); [apply realizes_index_any; lia|].
  rewrite (marked f mk [r; i] At). unfold Text.member_program. rewrite Ro. reflexivity.
Qed.

(* A member of the table is one call deeper too, where the text names a table
   or an iterator of one (`here`), and only there. *)
Lemma realizes_table_call : forall w here, (here = true -> S c <= w) -> forall u r args m p, realizes_in c m p -> realizes_in w m p ->
  (forall i, Marks.table_entry Mk u (Text.forms args) = Some i -> Text.table_program layout T Mk i u (r :: args) = p) ->
  realizes_in w m (Text.table_call Mk here u r args p).
Proof.
  intros w here Room u r args m p R Rw E. unfold Text.table_call. destruct here; [|exact Rw].
  destruct (Marks.table_entry Mk u (Text.forms args)) as [i|] eqn:F; [|exact Rw]. eapply realizes_more; [exact (Room eq_refl)|].
  apply (realizes_invoke _ _ _ _ c m i (r :: args) p R).
  rewrite (tabled i u _ (Marks.table_entry_found _ _ _ _ F)), (E i eq_refl). reflexivity.
Qed.
Lemma realizes_table_method : forall w here, c <= w -> (here = true -> S c <= w) -> forall m r args,
  realizes_in w (library_method layout evaluator call (functors T) m r args) (Text.table_method layout T Mk here m r args).
Proof.
  intros w here Low Room m r args. apply (realizes_table_call w here Room); [apply realizes_library_method; lia.. |]. intros i F.
  unfold Text.table_program. rewrite F, Pos.eqb_refl. reflexivity.
Qed.
Lemma realizes_table_index : forall w here, c <= w -> (here = true -> S c <= w) -> forall r i,
  realizes_in w (index_any layout evaluator call (functors T) r i)
    (Text.table_call Mk here Marks.Subscripts r [i] (Text.index_any layout (functors T) r i)).
Proof. intros w here Low Room r i. apply (realizes_table_call w here Room); [apply realizes_index_any; lia.. | reflexivity]. Qed.
Lemma realizes_table_arrow : forall w here, c <= w -> (here = true -> S c <= w) -> forall r,
  realizes_in w (arrow call (arrows T) r) (Text.table_call Mk here Marks.Follows r [] (Text.arrow (arrows T) r)).
Proof. intros w here Low Room r. apply (realizes_table_call w here Room); [apply realizes_arrow; lia.. | reflexivity]. Qed.
(* The move constructor calls nothing. *)
Lemma realizes_leaving : forall w sc x p, (Marks.given_here Mk sc x = true -> 1 <= w) -> realizes_in w (load p) (Text.leaving Mk sc x p).
Proof.
  intros w sc x p Room. unfold Text.leaving. destruct (Marks.given_here Mk sc x); [|eauto with nested].
  destruct (Marks.table_entry Mk Marks.Gives [true]) as [i|] eqn:F; [|eauto with nested].
  assert (E : forall d s, load p d s = (a <- (v <- load p ; ret (RVal v)) ; read a) d s)
    by (intros d s; unfold chain; destruct (load p d s) as [[t v|t e| |]|]; reflexivity).
  intros s. rewrite E. revert s. refine (realizes_sequel _ _ _ _ _ _ _ _ _ _ _ _ _); [|intros a; eauto with nested].
  eapply realizes_more; [exact (Room eq_refl)|].
  apply (realizes_invoke _ _ _ _ 0 _ i [RMove p] (L.sequel (L.load p) (fun v => L.done (RVal v)))); [realize|].
  rewrite (tabled i _ _ (Marks.table_entry_found _ _ _ _ F)). reflexivity.
Qed.
Lemma realizes_turns_over : forall w, 1 <= w -> forall star step (body : place -> exec control) body',
  Marks.table_at Mk star = Some Marks.Reads -> Marks.table_at Mk step = Some Marks.Advances -> (forall p, realizes_in w (body p) (body' p)) ->
  forall rows it last, realizes_in w (turned rows it last body) (Text.turns_over star step rows it last body').
Proof.
  intros w Room star step body body' Star Step B rows. induction rows as [|rows IH]; intros it last; cbn [turned Text.turns_over];
    (destruct (Text.same_spot it last); [apply realizes_ret|]); [apply realizes_undefined|].
  destruct it as [v|p|p]; [|apply realizes_undefined | apply realizes_undefined].
  destruct v as [| | | | | | | | | | | | | | |q n| | | | |]; try apply realizes_undefined.
  match goal with |- NativeUnrWithin.realizes_in _ _ _ _ _ (chain (body ?r) ?rest) _ =>
    change (chain (body r) rest) with (chain (ret (RLoc r)) (fun x => chain (match x with RLoc q => body q | _ => undefined end) rest)) end.
  apply realizes_sequel.
  { eapply realizes_more; [exact Room|].
    apply (realizes_invoke _ _ _ _ 0 _ star [RVal (VIter q n)] (L.done (RLoc (Text.row_at q n)))); [apply realizes_ret|]. rewrite (tabled _ _ _ Star). reflexivity. }
  intros x. apply realizes_sequel; [destruct x; [apply realizes_undefined | apply B | apply realizes_undefined]|].
  intros z. destruct z; try apply realizes_ret;
    (change (turned rows (RVal (VIter q (S n))) last body) with (chain (ret (RVal (VIter q (S n)))) (fun it => turned rows it last body));
     apply realizes_sequel; [|intros it; apply IH]; eapply realizes_more; [exact Room|];
     apply (realizes_invoke _ _ _ _ 0 _ step [RVal (VIter q n)] (L.done (RVal (VIter q (S n))))); [apply realizes_ret|]; rewrite (tabled _ _ _ Step); reflexivity).
Qed.
Lemma realizes_range_from : forall w sc e, (Marks.table_here Mk sc e = true -> S c <= w) -> forall r (body : place -> exec control) body',
  (forall p, realizes_in w (body p) (body' p)) -> realizes_in w (range_over r body) (Text.range_over r body') ->
  realizes_in w (range_over r body) (Text.range_from Mk sc e r body').
Proof.
  intros w sc e Room r body body' B Old. unfold Text.range_from. destruct (Marks.table_here Mk sc e); [|exact Old]. specialize (Room eq_refl).
  destruct (Marks.table_entry Mk (Marks.Calls "begin") []) as [first|] eqn:First; [|exact Old].
  destruct (Marks.table_entry Mk (Marks.Calls "end") []) as [past|] eqn:Past; [|exact Old].
  destruct (Marks.table_entry Mk Marks.Reads []) as [star|] eqn:Star; [|exact Old].
  destruct (Marks.table_entry Mk Marks.Advances []) as [step|] eqn:Step; [|exact Old]. destruct r as [v|p|p]; [exact Old | | exact Old].
  assert (At : forall m i, Marks.table_entry Mk (Marks.Calls m) [] = Some i ->
    realizes_in w (library_method layout evaluator call (functors T) m (RLoc p) []) (Text.call i [RLoc p])).
  { intros m i F. eapply realizes_more; [exact Room|].
    apply (realizes_invoke _ _ _ _ c _ i [RLoc p] (Text.library_method layout (functors T) m (RLoc p) [])); [apply realizes_library_method; lia|].
    rewrite (tabled i _ _ (Marks.table_entry_found _ _ _ _ F)). unfold Text.table_program. cbn [Text.forms map]. rewrite F, Pos.eqb_refl. reflexivity. }
  intros s. rewrite (range_by_iterator layout evaluator call (functors T) p body near s). revert s.
  refine (realizes_sequel _ _ _ _ _ _ _ _ _ _ _ _ _); [eauto with nested|]. intros v. destruct v; try exact Old.
  apply realizes_sequel; [exact (At _ _ First)|]. intros it. apply realizes_sequel; [exact (At _ _ Past)|]. intros last.
  apply realizes_turns_over; [lia | exact (Marks.table_entry_found _ _ _ _ Star) | exact (Marks.table_entry_found _ _ _ _ Step) | exact B].
Qed.

(* What calls no function of the program but through its parts. *)
Section Parts.
Variable w : nat.
Local Abbreviation realizes := (NativeUnrWithin.realizes_in platform_ enter open near w).
Local Abbreviation continues := (continues w).
Hint Resolve realizes_field_access : nested.

Lemma realizes_visit : forall fs fs' r, Forall2 (fun f f' => forall p, realizes (f p) (f' p)) fs fs' ->
  realizes (visit_instances fs r) (Text.visit_instances fs' r).
Proof.
  intros fs fs' r F. unfold visit_instances, Text.visit_instances. apply realizes_located. intros p.
  apply realizes_sequel; [realize|]. intros v. destruct v; try apply realizes_undefined.
  assert (G : match nth_error fs i, nth_error fs' i with Some f, Some f' => forall p, realizes (f p) (f' p) | None, None => True | _, _ => False end).
  { clear -F. revert i. induction F as [|f f' fs fs' H F IH]; intros [|i]; cbn [nth_error]; [exact I | exact I | exact H | apply IH]. }
  destruct (nth_error fs i), (nth_error fs' i); try contradiction; [|apply realizes_undefined]. apply realizes_sequel; [realize|]. intros q. apply G.
Qed.
Lemma realizes_obtained : forall args,
  let all := fix go rs := match rs with [] => ret [] | r :: rs => v <- obtain evaluator r ; vs <- go rs ; ret (v :: vs) end in
  let all' := fix go rs := match rs with
    | [] => L.done [] | r :: rs => L.sequel (L.obtain r) (fun v => L.sequel (go rs) (fun vs => L.done (v :: vs))) end in
  realizes (all args) (all' args).
Proof.
  intros args all all'. induction args as [|r args IH]; [apply realizes_ret|]. cbn. apply realizes_sequel; [eauto with nested|].
  intros v. apply realizes_sequel; [exact IH | realize].
Qed.
Lemma realizes_construct : forall t b args, realizes (construct layout evaluator t b args) (Text.construct layout t b args).
Proof.
  intros t b args. unfold construct, Text.construct. destruct args as [|x [|y args]]; [realize | realize |].
  apply realizes_sequel; [exact (realizes_obtained (x :: y :: args)) | eauto with nested].
Qed.
Lemma realizes_constructed : forall t b args, realizes (constructed layout evaluator T t b args) (Text.constructed layout T t b args).
Proof. intros t b args. unfold constructed, Text.constructed. destruct (aggregate T t _); [apply realizes_construct | realize]. Qed.
Lemma realizes_library_function : forall f ts args,
  realizes (library_function layout evaluator f ts args) (Text.library_function layout f ts args).
Proof.
  intros f ts args. unfold library_function, Text.library_function. destruct args as [|a [|b [|x [|d args]]]]; cbv zeta; realize.
Qed.
Lemma realizes_finish : forall k r, realizes (finish layout evaluator k r) (Text.finish layout k r).
Proof. intros k r. unfold finish, Text.finish. realize. Qed.
Lemma realizes_returned : forall k x, realizes (returned k x) (Text.returned k x).
Proof. intros k x. unfold returned, Text.returned. realize. Qed.
Lemma realizes_take_arm : forall rule copy m p, realizes m p -> realizes (take_arm evaluator rule copy m) (Text.take_arm rule copy p).
Proof. intros rule copy m p M. unfold take_arm, Text.take_arm. realize. Qed.

(* Declarations: a reference bound to a marked object is one step and no call
   (NativeUnrProgram.realizes_unseen). *)
Lemma realizes_unseen : forall A t r p (k : place -> exec A) q, t <> RAny -> r = RLoc p \/ r = RMove p -> realizes (k p) q ->
  realizes (bind_reference evaluator layout t r k) (L.sequel (L.anchor p) (fun _ => q)).
Proof.
  intros A t r p k q Ty R K. unfold bind_reference.
  assert (B : realizes (v <- peek p ; if has_type t v || match v with VMoved => true | _ => false end then k p else undefined)
                (L.sequel (L.anchor p) (fun _ => q))).
  { apply realizes_behind_look. intros v. destruct (_ || _); [exact K | apply realizes_undefined]. }
  destruct R as [-> | ->]; destruct t; first [exact B | contradiction Ty; reflexivity].
Qed.
Lemma realizes_present : forall A t r (k : place -> exec A) k', (forall p, realizes (k p) (k' p)) ->
  realizes (bind_reference evaluator layout t r k) (Text.bind_present layout t r k').
Proof.
  intros A t r k k' K. destruct r as [v|p|p]; [apply (realizes_reference platform_ evaluator alike); exact K | |]; unfold Text.bind_present;
    destruct t; first [apply K | apply realizes_unseen; [discriminate | first [left; reflexivity | right; reflexivity] | apply K]].
Qed.
Lemma realizes_declare : forall A b sc t x r env ls (k : environment -> exec A) k', linked b env ls -> continues b k k' ->
  realizes (declare N layout evaluator sc t x r env k) (Text.declare N layout Mk sc t x r ls k').
Proof.
  intros A b sc t x r env ls k k' H K. unfold declare, Text.declare. destruct (resolved N sc t) as [u|]; [|realize].
  destruct (is_reference t).
  - assert (R : forall p, realizes (k ((x, BRef u p) :: env)) (k' ((x, LRef u p) :: ls)))
      by (intros p; apply K, linked_cons; [split; reflexivity | exact H]).
    cbv zeta. destruct (Marks.named_class (Marks.mk_classes Mk) t);
      [apply realizes_present | apply (realizes_reference platform_ evaluator alike)]; exact R.
  - cbv zeta.
    assert (B : forall r0, realizes
      (chain (into evaluator layout u r0) (fun v => with_cell v (fun p => k ((x, BObj u p) :: env))))
      (L.sequel (L.into layout u r0) (fun v => L.with_cell v (fun p => k' ((x, LObj u p) :: ls))))).
    { intros r0. apply realizes_sequel; [realize|]. intros v. apply realizes_cell. intros p. apply K, linked_cons; [split; reflexivity | exact H]. }
    destruct u; try apply B. apply realizes_spanned. exact B.
Qed.
Lemma realizes_bind_names : forall A b xs ps env ls (k : environment -> exec A) k', linked b env ls -> continues b k k' ->
  realizes (bind_names xs ps env k) (Text.bind_names xs ps ls k').
Proof.
  intros A b xs. induction xs as [|x xs IH]; intros [|p ps] env ls k k' H K; cbn [bind_names Text.bind_names]; [apply K, H | realize | realize |].
  apply IH; [apply linked_cons; [split; reflexivity | exact H] | exact K].
Qed.
Lemma realizes_declare_names : forall A b sc t xs r env ls (k : environment -> exec A) k', linked b env ls -> continues b k k' ->
  realizes (declare_names layout evaluator sc t xs r env k) (Text.declare_names layout sc t xs r ls k').
Proof.
  intros A b sc t xs r env ls k k' H K. unfold declare_names, Text.declare_names. cbv zeta.
  assert (Pa : forall p, realizes (ps <- members_of p ; bind_names xs ps env k) (L.sequel (L.members_of p) (fun ps => Text.bind_names xs ps ls k'))).
  { intros p. apply realizes_sequel; [realize|]. intros ps. eapply realizes_bind_names; eassumption. }
  destruct (is_reference t); [apply (realizes_reference platform_ evaluator alike); exact Pa|].
  apply realizes_sequel; [realize|]. intros v. apply realizes_cell, Pa.
Qed.
Lemma realizes_variable : forall b sc env ls x, linked b env ls ->
  realizes (variable_named N global T sc env x) (Text.variable_named N global T sc ls x).
Proof.
  intros b sc env ls x H. unfold variable_named, Text.variable_named. rewrite (linked_this _ _ _ H). look_up H; realize.
Qed.
Lemma realizes_bind_params : forall A b sc ps args env ls (k : environment -> exec A) k', linked b env ls -> continues b k k' ->
  realizes (bind_params N layout evaluator sc ps args env k) (Text.bind_params N layout Mk sc ps args ls k').
Proof.
  intros A b sc ps. induction ps as [|p ps IH]; intros [|a args] env ls k k' H K; cbn [bind_params Text.bind_params];
    [apply K, H | realize | realize |].
  eapply realizes_declare; [exact H|]. intros e e' He. apply IH; assumption.
Qed.
(* A parameter that takes a std::span and is handed a marked object: the
   conversion is a call, and calls nothing. *)
Lemma realizes_declare_handed : 1 <= w -> forall A b sc o t x r env ls (k : environment -> exec A) k', linked b env ls -> continues b k k' ->
  (forall i, o = Some i -> exists mk, Marks.mark_at Mk i = Some mk /\ Marks.mark_role mk = Marks.Spans) ->
  realizes (declare N layout evaluator sc t x r env k) (Text.declare_handed N layout Mk sc o t x r ls k').
Proof.
  intros One A b sc o t x r env ls k k' H K Sp.
  assert (D : forall r, realizes (declare N layout evaluator sc t x r env k) (Text.declare N layout Mk sc t x r ls k'))
    by (intros r0; eapply realizes_declare; eassumption).
  unfold Text.declare_handed. destruct o as [i|]; [|exact (D r)]. destruct r as [v|p|p]; [exact (D (RVal v)) | | exact (D (RMove p))].
  destruct (resolved N sc t) as [u|] eqn:Ru; [|exact (D (RLoc p))].
  destruct u; lazymatch goal with |- context [Text.call] => idtac | _ => exact (D (RLoc p)) end.
  destruct (is_reference t) eqn:Rf; [exact (D (RLoc p))|]. clear D.
  destruct (Sp i eq_refl) as (mk & At & Ro). unfold declare. rewrite Ru, Rf. cbv beta iota zeta. unfold spanned.
  apply realizes_sequel_value.
  - eapply realizes_more; [exact One|].
    apply (realizes_invoke _ _ _ _ 0 _ i [RLoc p] (L.sequel (L.into layout RSpan (RLoc p)) (fun v => L.done (RVal v)))).
    + apply realizes_sequel; [realize | intros v; apply realizes_ret].
    + rewrite (marked i mk [RLoc p] At). unfold Text.member_program. rewrite Ro. reflexivity.
  - intros v. apply realizes_cell. intros q. apply K, linked_cons; [split; reflexivity | exact H].
Qed.
Lemma realizes_bind_entry : 1 <= w -> forall A b sc code ps j args env ls (k : environment -> exec A) k', linked b env ls -> continues b k k' ->
  realizes (bind_params N layout evaluator sc ps args env k) (Text.bind_entry N layout Mk sc code j ps args ls k').
Proof.
  intros One A b sc code ps. induction ps as [|p ps IH]; intros j [|a args] env ls k k' H K; cbn [bind_params Text.bind_entry];
    [apply K, H | realize | realize |].
  eapply (realizes_declare_handed One); [exact H | | intros i E; exact (Marks.spanning_found _ _ _ _ E)].
  intros e e' He. apply IH; assumption.
Qed.
Lemma realizes_type_arguments : forall A b sc ts env ls (k : list (option rty) -> exec A) k', linked b env ls ->
  (forall us, realizes (k us) (k' us)) -> realizes (type_arguments N sc env ts k) (Text.type_arguments N sc ls ts k').
Proof.
  intros A b sc ts. induction ts as [|t ts IH]; intros env ls k k' H K; cbn [type_arguments Text.type_arguments]; [apply K|].
  assert (D : forall o, realizes (type_arguments N sc env ts (fun us => k (o :: us))) (Text.type_arguments N sc ls ts (fun us => k' (o :: us)))).
  { intros o. apply IH; [exact H | intros us; apply K]. }
  destruct t as [n [|a l]| | | | | | | | ]; try apply D. look_up H; try apply D.
  apply realizes_sequel; [realize|]. intros v. apply D.
Qed.

(* Operands. *)
Definition same_operand (u : operand) (v : L.operand) : Prop :=
  kind u = L.kind v /\ realizes (act u) (L.act v) /\ Forall silent (spent u)
  /\ L.spends v = match spent u with [] => false | _ => true end /\ L.settled v.
Definition same_operands : list operand -> list L.operand -> Prop := Forall2 same_operand.
Lemma same_plain : forall us vs, same_operands us vs -> Base.same_operands platform_ enter N global layout T Mk near us vs.
Proof.
  intros us vs S. induction S as [|u v us vs (E & M & X & Y & St) S IH]; constructor; [|exact IH].
  repeat split; [exact E | exact (realizes_bounded _ _ _ _ _ _ _ _ M) | exact X | exact Y | exact St].
Qed.
Lemma realizes_watched : forall u v, same_operand u v -> realizes (watched u) (L.act v).
Proof.
  intros u v (_ & M & X & _) s. specialize (M s). unfold watched, chain, store_now.
  destruct (act u near s) as [[t a|t e| |]|]; try exact I; [|exact M].
  pose proof (silent_places _ X near t) as P. destruct (places_named (spent u) near t) as [[t' ps|t' e| |]|]; try contradiction; try exact I.
  subst t'. unfold steady. destruct (without ps (memory s)); [|exact I]. destruct (without ps (memory t)); [|exact I].
  destruct (heap_same _ _); [exact M | exact I].
Qed.
(* The operand of a built-in operator: the store is compared where the
   evaluator compares it. *)
Lemma realizes_unsequenced : forall u v, same_operand u v -> spent u = [] -> same_operand (unsequenced u) (L.unsequenced v).
Proof.
  clear two. intros u v S Z. pose proof S as (E & M & X & Y & _). unfold unsequenced, L.unsequenced. rewrite <- E. destruct (kind u) eqn:Ku; try exact S.
  split; [reflexivity|]. split; [|split; [exact X | split; [exact Y | intros D; cbn [L.rests] in D; discriminate D]]]. cbn [act L.act]. rewrite E in Ku. intros s.
  unfold watched, chain, store_now. rewrite Z. cbn [places_named]. unfold ret at 1, steady. cbn [without].
  specialize (M s). destruct (act u near s) as [[t a|t e| |]|]; try exact I.
  - destruct (heap_same (memory t) (memory s)) eqn:H; [|exact I]. intros k K.
    eapply stays_step; [fits_room | intros pick; reflexivity |].
    eapply stays_trans; [exact (M (fun r => Unchanged (memory s) (k r)) K)|].
    eapply stays_one; [fits_room | intros pick; cbn [step perform]; rewrite H; reflexivity].
  - intros k K. eapply within_step; [apply paid_lasting | fits_room | intros pick; reflexivity | exact (M (fun r => Unchanged (memory s) (k r)) K)].
Qed.
Lemma realizes_operator : forall calls u v, same_operand u v -> spent u = [] ->
  same_operand (operator_operand calls u) (L.operator_operand calls v).
Proof.
  clear two. intros [|] u v S Z; [|exact (realizes_unsequenced _ _ S Z)].
  pose proof S as (E & M & X & Y & _). split; [exact E|].
  split; [|split; [exact X | split; [exact Y | intros D; discriminate D]]].
  cbn [operator_operand L.operator_operand act L.act].
  apply realizes_sequel; [exact M|]. intro r. apply realizes_sequel; [apply realizes_read | intros; apply realizes_ret].
Qed.
(* The operands as the evaluator takes them in a group, and those that rest. *)
Lemma same_acting : forall o us vs, same_operands us vs -> Forall2 (fun u v => realizes (Order.acting o u) (L.act v)) us vs.
Proof.
  intros o us vs S. induction S as [|u v us vs U S IH]; constructor; [|exact IH]. unfold Order.acting.
  destruct o; [destruct (kind u)|]; first [exact (realizes_watched _ _ U) | exact (proj1 (proj2 U))].
Qed.
Lemma realizes_in_turn : forall A o us vs, same_operands us vs -> forall (k : list rv -> exec A) k',
  (forall rs, List.length us = List.length rs -> realizes (k rs) (k' rs)) -> realizes (in_turn o us k) (L.in_turn vs k').
Proof.
  intros A o us vs S. induction S as [|u v us vs U S IH]; intros k k' K; cbn [in_turn L.in_turn]; [apply K; reflexivity|].
  apply realizes_sequel; [destruct o; [destruct (kind u)|]; first [exact (realizes_watched _ _ U) | exact (proj1 (proj2 U))]|].
  intros r. apply IH. intros rs H. apply K. cbn [List.length]. f_equal. exact H.
Qed.
Definition same_placed (a : nat * operand) (b : nat * L.operand) : Prop := fst a = fst b /\ same_operand (snd a) (snd b).
Lemma realizes_each : forall A p q, Forall2 same_placed p q -> forall got (k : list (nat * rv) -> exec A) k',
  (forall got, realizes (k got) (k' got)) -> realizes (each p got k) (L.each q got k').
Proof.
  intros A p q F. induction F as [|[i u] [j v] p q [E U] F IH]; intros got k k' K; cbn [each L.each]; [apply K|].
  cbn [fst snd] in E, U. subst j. apply realizes_sequel; [exact (proj1 (proj2 U)) | intros r; apply IH, K].
Qed.
Lemma same_indexed : forall us vs i, same_operands us vs -> Forall2 same_placed (indexed i us) (indexed i vs).
Proof.
  intros us vs i S. revert i. induction S as [|u v us vs U S IH]; intros i; cbn [indexed]; constructor; [split; [reflexivity | exact U] | apply IH].
Qed.
Lemma realizes_operands : forall A b us vs, same_operands us vs -> List.length us <= most -> forall (k : list rv -> exec A) k',
  (forall rs, realizes (k rs) (k' rs)) -> realizes (operands evaluator b us k) (L.operands b vs k').
Proof.
  intros A b us vs S Few k k' K. pose proof (same_plain _ _ S) as Pl. unfold operands, L.operands.
  rewrite <- (same_interfere _ _ _ _ _ _ _ _ _ _ Pl). destruct (same_concerned _ _ _ _ _ _ _ _ _ _ Pl) as (_ & _ & Z).
  assert (Sp : forall rs, List.length us = List.length rs -> realizes (spread us k rs) (k' rs)).
  { intros rs H. rewrite (spread_over _ _ _ _ H). apply K. }
  destruct (interfere us) eqn:Int; cbn [andb]; [|apply realizes_in_turn; [exact S | intros rs _; apply K]].
  unfold among. destruct (free b us) eqn:F.
  - assert (Fr : b = false /\ existsb L.spends vs = false).
    { unfold free in F. destruct b; [discriminate|]. destruct (all_spent us); [|discriminate]. split; [reflexivity | exact (proj1 Z eq_refl)]. }
    destruct Fr as [-> Fr]. cbn [negb]. rewrite Fr. intros s.
    assert (R : realizes (in_any_order (turn evaluator (next s)) us (spread us k)) (L.in_any_order (turn platform_ (next s)) vs k')).
    { unfold in_any_order, L.in_any_order. rewrite <- (Forall2_length S), (ordered_alike _ _ _ _ Few).
      apply realizes_each; [apply same_ordered, same_indexed, S|]. intros got.
      destruct (gathered (List.length us) 0 got) as [rs|] eqn:G; [|apply realizes_undefined]. apply Sp. symmetry. exact (gathered_length _ _ _ _ G). }
    specialize (R (State (memory s) (Datatypes.S (next s)))).
    destruct (in_any_order _ us _ near _) as [[t a|t e| |]|]; try exact I; intros q K0.
    + eapply stays_step; [fits_room | intros pick; reflexivity | exact (R q K0)].
    + eapply within_step; [apply paid_lasting | fits_room | intros pick; reflexivity | exact (R q K0)].
  - assert (NoTrial : forall s, nth_error (trials b us) (turn evaluator (next s)) = None).
    { intros s. apply nth_error_None. pose proof (few_trials _ two b us [] false). pose proof (skips (next s)). unfold trials. lia. }
    destruct b; cbn [negb].
    + intros s. unfold tried. rewrite NoTrial. exact (realizes_in_turn _ _ _ _ S _ _ Sp s).
    + assert (Sv : existsb L.spends vs = true).
      { unfold free in F. destruct (existsb L.spends vs); [reflexivity|]. rewrite (proj2 Z eq_refl) in F. discriminate. }
      rewrite Sv. destruct (Nat.leb (L.working vs) 1) eqn:W.
      * intros s. unfold tried. rewrite NoTrial.
        refine (realizes_arrange _ _ _ _ _ _ _ (fun n => L.in_any_order n vs k') _ s). intros n.
        apply realizes_any_order; [apply same_acting, S | exact (same_settled _ _ _ _ _ _ _ _ _ _ Pl) | apply Nat.leb_le, W | | exact Sp].
        intros ->. inversion S; subst. discriminate Int.
      * intros s. unfold tried. rewrite NoTrial. exact (realizes_in_turn _ _ _ _ S _ _ Sp s).
Qed.

Lemma span_value : forall o r,
  (forall i, o = Some i -> 1 <= w /\ exists mk, Marks.mark_at Mk i = Some mk /\ Marks.mark_role mk = Marks.Spans) ->
  realizes (if temporary_view r then ret r else NativeCxxUnits.settle evaluator layout (NativeCxxUnits.ByValue RSpan) r)
       (Text.on_hand layout o (NativeCxxUnits.ByValue RSpan) r).
Proof.
  intros o r Sp.
  assert (D : forall r, realizes (NativeCxxUnits.settle evaluator layout (NativeCxxUnits.ByValue RSpan) r)
           (L.sequel (L.into layout RSpan r) (fun v => L.done (RVal v)))).
  { intros r0. apply realizes_sequel; [apply realizes_into; exact alike|intros v; apply realizes_ret]. }
  cbn [Text.on_hand]. destruct (temporary_view r); [apply realizes_ret|].
  destruct o as [i|]; [|apply D]. destruct r as [v|p|p]; [apply D| |apply D].
  destruct (Sp i eq_refl) as (One & mk & At & Ro).
  eapply realizes_more; [exact One|].
  apply (realizes_invoke _ _ _ _ 0 _ i [RLoc p]
      (L.sequel (L.into layout RSpan (RLoc p)) (fun v => L.done (RVal v)))).
  - apply realizes_sequel; [apply realizes_into; exact alike|intros v; apply realizes_ret].
  - rewrite (marked i mk [RLoc p] At). unfold Text.member_program. rewrite Ro. reflexivity.
Qed.

Lemma same_plain_unit : forall u v o m, same_operand u v ->
  m <> NativeCxxUnits.ByValue RSpan ->
  same_operand (NativeCxxUnits.unit_of evaluator layout u m) (Text.machine_unit layout o v m).
Proof.
  intros u v o m (K & R & X & S & _) Z. unfold same_operand.
  cbn [NativeCxxUnits.unit_of NativeCxxUnits.unit_kind Text.machine_unit kind L.kind act L.act spent L.spends].
  split; [destruct m; cbn [NativeCxxUnits.unit_kind]; rewrite K; reflexivity|]. split.
  - apply realizes_sequel; [exact R|]. intros r. destruct m as [|t]; cbn [NativeCxxUnits.settle]; [apply realizes_ret|].
    assert (O : Text.on_hand layout o (NativeCxxUnits.ByValue t) r =
      L.sequel (L.into layout t r) (fun v => L.done (RVal v))) by (destruct t; try reflexivity; contradiction).
    rewrite O. apply realizes_sequel; [apply realizes_into; exact alike|]. intros x. apply realizes_ret.
  - split; [exact X|]. split; [exact S|]. intros F. discriminate F.
Qed.

Lemma same_unit : forall u v o m, same_operand u v ->
  (forall i, o = Some i -> 1 <= w /\ exists mk, Marks.mark_at Mk i = Some mk /\ Marks.mark_role mk = Marks.Spans) ->
  same_operand (value_unit evaluator layout u m) (Text.machine_unit layout o v m).
Proof.
  intros u v o m H Sp.
  assert (D : m = NativeCxxUnits.ByValue RSpan \/ m <> NativeCxxUnits.ByValue RSpan)
    by (destruct m as [|[]]; (right; discriminate) || (left; reflexivity)).
  destruct D as [->|D].
  - destruct H as (K & R & X & S & _). unfold same_operand.
    split; [exact (f_equal (fun r => NativeCxxUnits.parameter_role r (NativeCxxUnits.ByValue RSpan)) K)|].
    split.
    + apply realizes_sequel; [exact R|]. intros r. apply span_value, Sp.
    + split; [exact X|]. split; [exact S|]. intros F. discriminate F.
  - assert (O : value_unit evaluator layout u m = NativeCxxUnits.unit_of evaluator layout u m)
      by (destruct m as [|[]]; try reflexivity; contradiction).
    rewrite O. apply same_plain_unit; assumption.
Qed.

Lemma same_prepared : forall code j ms us vs, (forall n, code = Some n -> 1 <= w) -> same_operands us vs ->
  same_operands (prepared (value_unit evaluator layout) ms us) (Text.machine_prepared layout Mk code j ms vs).
Proof.
  intros code j ms us vs B S. revert j ms.
  induction S as [|u v us vs P S IH]; intros j [|m ms]; cbn [prepared Text.machine_prepared]; constructor;
    first [exact P | exact S | apply IH | idtac].
  apply same_unit; [exact P|]. destruct code; intros i X; [split; [apply (B _ eq_refl) |exact (Marks.spanning_found _ _ _ _ X)]|discriminate].
Qed.

Theorem corresponding_units : forall A code modes us vs, (forall n, code = Some n -> 1 <= w) -> same_operands us vs -> List.length us <= most ->
  forall (k : list rv -> exec A) k', (forall rs, realizes (k rs) (k' rs)) ->
  realizes (argument_units evaluator layout modes us k) (Text.parameter_units layout Mk code modes vs k').
Proof.
  intros A code [ms|] us vs B S Few k k' K; cbn [Text.parameter_units].
  2: { cbn [argument_units]. apply realizes_operands; assumption. }
  rewrite argument_units_order. cbv zeta.
  pose proof (same_prepared code 0 ms _ _ B S) as P.
  assert (F : List.length (prepared (value_unit evaluator layout) ms us) <= most) by (rewrite prepared_length; exact Few).
  clear S Few. generalize dependent (Text.machine_prepared layout Mk code 0 ms vs).
  generalize dependent (prepared (value_unit evaluator layout) ms us).
  clear us vs. intros us F vs S.
  pose proof (same_plain _ _ S) as Pl.
  rewrite <- (same_interfere _ _ _ _ _ _ _ _ _ _ Pl).
  destruct (interfere us); [|eapply realizes_in_turn; [exact S|intros rs _; apply K]].
  intros s.
  assert (R : realizes (in_any_order (turn evaluator (next s)) us (spread us k))
                   (L.in_any_order (turn platform_ (next s)) vs k')).
  { unfold in_any_order, L.in_any_order. rewrite <- (Forall2_length S), (ordered_alike _ _ _ _ F).
    eapply realizes_each; [apply same_ordered, same_indexed, S|]. intros got.
    destruct (gathered (List.length us) 0 got) as [rs|] eqn:G; [|apply realizes_undefined].
    rewrite (spread_over _ _ _ _ (eq_sym (gathered_length _ _ _ _ G))). apply K. }
  specialize (R (State (memory s) (Datatypes.S (next s)))).
  destruct (in_any_order _ us _ near _) as [[t a|t e| |]|]; try exact I; intros q K0.
  - eapply stays_step; [fits_room|intros pick; reflexivity | exact (R q K0)].
  - eapply within_step; [apply paid_lasting | fits_room | intros pick; reflexivity | exact (R q K0)].
Qed.
Lemma realizes_argument_list : forall (ev : expr -> exec rv) (ev' : expr -> L.prog rv) es, Forall (fun e => realizes (ev e) (ev' e)) es ->
  realizes (argument_list evaluator ev es) (Text.argument_list ev' es).
Proof.
  intros ev ev' es F. induction F as [|e es He F IH]; cbn [argument_list Text.argument_list]; [apply realizes_ret|].
  apply realizes_sequel; [exact He|]. intros r. apply realizes_sequel; [eauto with nested|]. intros v. apply realizes_sequel; [exact IH | realize].
Qed.
End Parts.
End Program.
