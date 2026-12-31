(* The evaluator's outcome is reached by the machine, for whole programs.
   NativeCxxSemantics gives a function its outcome by recursion on the text and
   on a depth; NativeUnrMachine performs the text one operation after the other
   and knows of no depth. Where the evaluator ends at some depth, the machine
   ends in the same way: a theorem about an outcome of the evaluator is one
   about the run of the machine. The proof is an induction over the syntax, as
   in NativeCxxProgramDepth.  Prepared direct calls take their argument units
   in the platform's order, including copies, moves and conversions. Other
   operands follow realizes_operands and NativeUnrOrder.

   The evaluator knows of no marked class (NativeUnrMarks): where the text
   calls a member of one, the evaluator runs the operation of the library in
   place. The machine enters that operation by the member's number (`marked`),
   so the call is realized as any call is (realizes_invoke): by the member that
   the arguments choose (realizes_marked_method, realizes_marked_index), by the
   constructor and the destructor, which do nothing (realizes_with_object), and
   by the conversion that an entry of a function calls where it binds a
   parameter (realizes_declare_handed); every entry of a function realizes the
   function (`calls`). Where a reference is bound to a marked object the
   evaluator looks at the object and compares its type; the machine asks that
   the object is there and does not look at its value (realizes_unseen). *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxInduction NativeCxxEquations NativeCxxDepth
  NativeCxxProgramDepth NativeUnrMachine NativeUnrRealize.
From CppL Require NativeCxxUnitRules.
From CppL Require NativeUnrLibrary NativeUnrMarks NativeUnrSource NativeUnrOrder.
Module Marks := NativeUnrMarks.
Module Text := NativeUnrSource.
Module Order := NativeUnrOrder.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* The texts the two agree on. An operand of a built-in operator names nothing
   to be moved from: the machine allows none of them a change of the store. An
   exception is not thrown again, and one for want of storage not thrown by the
   program. No group has more operands than the evaluator's platform allows for
   (skips and ordered_alike below). *)
Definition keeps (e : expr) : bool := match moved_names e with [] => true | _ => false end.
Section Plain.
Variable most : nat.
Definition short {A} (es : list A) : bool := Nat.leb (List.length es) most.
Fixpoint plain_expr (e : expr) : bool :=
  match e with
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a | EMethod a _ _ _ => plain_expr a
  | EIndex a b | EAssign a b | EOpAssign _ a b => plain_expr a && plain_expr b
  | EBin o a b => plain_expr a && plain_expr b
      && match o with BLogAnd | BLogOr | BShl | BShr => true | _ => keeps a && keeps b end
  | ECall f es => plain_expr f && forallb plain_expr es && short es
  | EBraced _ es => forallb plain_expr es && short es
  | EList es => forallb plain_expr es
  | ECond c a b => plain_expr c && plain_expr a && plain_expr b
  | ELambda _ _ _ b => plain_stmt b
  | _ => true
  end
with plain_stmt (s : stmt) : bool :=
  match s with
  | SSeq a b => plain_stmt a && plain_stmt b
  | SBlock a => plain_stmt a
  | SExpr e => plain_expr e
  | SDecl _ _ i => plain_init i
  | SBind _ _ e => plain_expr e
  | SReturn (Some e) => plain_expr e
  | SReturnList es => forallb plain_expr es
  | SIf _ f c a b => plain_stmt f && plain_condition c && plain_stmt a && plain_stmt b
  | SWhile c a => plain_condition c && plain_stmt a
  | SFor f c e a => plain_stmt f && plain_expr c && plain_expr e && plain_stmt a
  | SForRange _ _ e a => plain_expr e && plain_stmt a
  | SSwitch e gs => plain_expr e && forallb (fun g => plain_stmt (snd g)) gs
  | SThrow None => false
  | SThrow (Some (EBraced (TyName c _) [])) => negb (storage_failure (exception_named c))
  | STry a hs => plain_stmt a && forallb (fun h => plain_stmt (snd h)) hs
  | _ => true
  end
with plain_init (i : init) : bool :=
  match i with
  | INone => true | IEq e => plain_expr e
  | IParen es | IBrace es => forallb plain_expr es && short es end
with plain_condition (c : condition) : bool :=
  match c with CExpr e => plain_expr e | CDecl _ _ e => plain_expr e end.
Definition plain_default (o : option expr) : bool := match o with Some e => plain_expr e | None => true end.
Definition plain_function (N : names) (f : func) : bool :=
  match fn_body f with Some b => plain_stmt b | None => true end && forallb plain_default (fn_defaults f)
  && forallb (fun i => plain_init (snd i)) (fn_inits f)
  && forallb (fun x => plain_init (fld_init x)) (fields_of_class N (fn_class f)).
End Plain.

(* What observes an object to be moved from: it gives its place or has no
   meaning, and never throws or changes the store. *)
Definition silent {A} (m : exec A) : Prop := forall d s, match m d s with
  | Some (Returned t _) => t = s | Some Undefined | None => True | _ => False end.
Lemma silent_chain : forall A B (m : exec A) (f : A -> exec B), silent m -> (forall a, silent (f a)) -> silent (chain m f).
Proof.
  intros A B m f M F d s. unfold chain. specialize (M d s). destruct (m d s) as [[t a|t e| |]|]; try contradiction; try exact I.
  subst t. apply F.
Qed.
Ltac hush := intros ? ?; first [reflexivity | exact I].
Lemma silent_load : forall p, silent (load p).
Proof. intros p d s. unfold load. destruct (fetch _ p) as [[]|]; first [reflexivity | exact I]. Qed.
Lemma silent_peek : forall p, silent (peek p).
Proof. intros p d s. unfold peek. destruct (fetch _ p); first [reflexivity | exact I]. Qed.
Lemma silent_part : forall p i, silent (part p i).
Proof.
  intros p i d s. unfold part. destruct (lookup _ _) as [c|]; [|exact I]. destruct (current p c); first [reflexivity | exact I].
Qed.
Lemma silent_read : forall r, silent (read r).
Proof. intros [v|p|p]; [hush | apply silent_load | apply silent_load]. Qed.
Ltac hush_parts := repeat match goal with
  | |- silent (chain _ _) => apply silent_chain
  | |- silent (part _ _) => apply silent_part
  | |- silent (load _) => apply silent_load
  | |- silent (peek _) => apply silent_peek
  | |- silent (read _) => apply silent_read
  | |- forall _, _ => intro
  | |- silent (match ?x with _ => _ end) => destruct x
  | |- silent _ => hush
  end.
Lemma silent_pointee : forall r, silent (pointee r).
Proof. intros r. unfold pointee. hush_parts. Qed.
Lemma silent_subscript : forall r i, silent (subscript r i).
Proof. intros r i. unfold subscript, of_option. hush_parts. Qed.
Lemma silent_field : forall b f r, silent (field_access b f r).
Proof. intros b f r. unfold field_access. cbv zeta. hush_parts. Qed.
Lemma silent_name : forall N global T sc env x, silent (variable_named N global T sc env x).
Proof.
  intros N global T sc env x. unfold variable_named. destruct (assoc x env) as [[]|]; try solve [hush].
  destruct (existsb _ _); [|hush_parts]. destruct (this_place env), (intern N x); try solve [hush]. apply silent_field.
Qed.
Lemma silent_object : forall N global T sc env e, silent (object_named N global T sc env e).
Proof.
  intros N global T sc env. fix IH 1. intros e. destruct e; cbn [object_named]; try solve [hush].
  - apply silent_name.
  - apply silent_chain; [apply IH|]. intros r. destruct (intern N _); [apply silent_field | hush].
  - destruct e2; try solve [hush]. apply silent_chain; [apply IH|]. intros r. apply silent_chain; [unfold of_option; hush_parts|].
    intros i. apply silent_subscript.
  - destruct u; try solve [hush]. apply silent_chain; [apply IH|]. intros r. apply silent_chain; [apply silent_pointee | hush_parts].
Qed.
Lemma silent_places : forall ms, Forall silent ms -> silent (places_named ms).
Proof.
  intros ms H. induction H as [|m ms M H IH]; [hush|]. cbn [places_named]. apply silent_chain; [exact M|].
  intros [v|p|p]; [hush | |]; (apply silent_chain; [exact IH | hush_parts]).
Qed.

(* A loop over a table by its iterator, as Text.range_from runs it, on the side
   of the evaluator: begin() and end() give the two iterators, and every turn
   takes the row at which the first stands. It is the evaluator's own loop,
   which goes through the rows in order (range_by_iterator). *)
Fixpoint turned (rows : nat) (it last : rv) (body : place -> exec control) : exec control :=
  if Text.same_spot it last then ret CNext else
  match rows, it with
  | S rows, RVal (VIter q n) =>
      c <- body (Text.row_at q n) ;
      match c with
      | CBreak => ret CNext
      | CReturn r => ret (CReturn r)
      | CNext | CContinue => turned rows (RVal (VIter q (S n))) last body
      end
  | _, _ => undefined
  end.
Lemma turned_rows : forall q body rows n d s,
  turned rows (RVal (VIter q n)) (RVal (VIter q (n + rows))) body d s = for_each (map (Text.row_at q) (seq n rows)) body d s.
Proof.
  intros q body rows. induction rows as [|rows IH]; intros n d s; cbn [turned Text.same_spot seq map for_each].
  - rewrite Nat.add_0_r, Nat.eqb_refl. reflexivity.
  - replace (Nat.eqb n (n + S rows)) with false by (symmetry; apply Nat.eqb_neq; lia).
    unfold chain. destruct (body (Text.row_at q n) d s) as [[t c|t e| |]|]; try reflexivity.
    destruct c; try reflexivity; replace (n + S rows) with (S n + rows) by lia; apply IH.
Qed.
Lemma range_by_iterator : forall layout E call us p body d s,
  range_over (RLoc p) body d s =
  (v <- load p ;
   match v with
   | VMap _ _ _ rows =>
       it <- library_method layout E call us "begin" (RLoc p) [] ; last <- library_method layout E call us "end" (RLoc p) [] ;
       turned (List.length rows) it last body
   | _ => range_over (RLoc p) body
   end) d s.
Proof.
  intros layout E call us p body d s. unfold chain at 1. pose proof (silent_load p d s) as Q.
  destruct (load p d s) as [[t v|t e| |]|] eqn:L; try contradiction;
    try (cbn [range_over]; unfold elements, chain; rewrite L; reflexivity). subst t.
  destruct v as [| | | | | | | | | | |o k w rows| | | | | | | | |]; try reflexivity.
  destruct (lookup (root p) (memory s)) as [c|] eqn:Lc; [|unfold load, fetch in L; rewrite Lc in L; discriminate L].
  destruct (current p c) eqn:Cu; [|unfold load, fetch in L; rewrite Lc, Cu in L; discriminate L].
  set (q := Place (root p) (Some match version p with Some g => g | None => generation c end) (path p)).
  assert (A : anchor p d s = Some (Returned s q)) by (unfold anchor; rewrite Lc, Cu; reflexivity).
  assert (First : library_method layout E call us "begin" (RLoc p) [] d s = Some (Returned s (RVal (VIter q 0)))).
  { change ((v <- load p ; match v with VVec _ _ | VMap _ _ _ _ => it <- iterator p 0 ; ret (RVal it) | _ => undefined end) d s
      = Some (Returned s (RVal (VIter q 0)))). unfold iterator, chain. rewrite L, A. reflexivity. }
  assert (Last : library_method layout E call us "end" (RLoc p) [] d s = Some (Returned s (RVal (VIter q (List.length rows))))).
  { change ((v <- load p ; match v with
      | VVec _ _ | VMap _ _ _ _ => n <- of_option (size_of v) ; it <- iterator p n ; ret (RVal it) | _ => undefined end) d s
      = Some (Returned s (RVal (VIter q (List.length rows))))). unfold iterator, chain. rewrite L. cbn [size_of of_option ret]. rewrite A. reflexivity. }
  assert (Rows : elements (RLoc p) d s = Some (Returned s (map (Text.row_at q) (seq 0 (List.length rows))))).
  { unfold elements, chain. rewrite L. unfold part. rewrite Lc, Cu. unfold ret. do 2 f_equal. apply map_ext. intros i.
    unfold Text.row_at, extend. cbn [root version path is_dynamic]. destruct (version p); reflexivity. }
  cbn [range_over]. unfold chain. rewrite Rows, First, Last. symmetry. exact (turned_rows q body (List.length rows) 0 d s).
Qed.

Section Program.
Variables platform_ evaluator : platform.
Hypothesis alike : forall op i ds, serve evaluator op i ds = serve platform_ op i ds.
Variable most : nat.
(* The evaluator tries no operand on its own, and takes the operands of a group
   in the machine's order. *)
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
Local Abbreviation realizes := (realizes platform_ enter open near).
Local Abbreviation orders := (orders platform_ enter open near).
Local Abbreviation orders_at := (orders_at platform_ enter open near).

(* A call runs its body in a frame of its own. *)
Lemma realizes_entered : forall (m : exec rv) (p : L.prog rv) (c : (rv -> command) -> command), realizes m p ->
  (forall pick k K s, step platform_ enter open pick (Running (c k) K s)
     = Some (NativeUnrTarget.Action Control, Running (p Return) (Caller k :: K) s)) ->
  realizes m c.
Proof.
  intros m p c M E s. specialize (M s). destruct (m near s) as [[t a|t e| |]|]; try exact I; intros k K.
  - eapply comes_step; [intros pick; apply E|]. eapply comes_trans; [exact (M Return (Caller k :: K))|].
    eapply comes_one. intros pick. reflexivity.
  - eapply leads_step; [apply paid_lasting | intros pick; apply E|].
    eapply leads_behind; [apply paid_lasting | exact (M Return (Caller k :: K)) |]. eapply comes_one. intros pick. reflexivity.
Qed.
Lemma realizes_apply : forall m f args, realizes m (Text.lambda_program N global layout T Mk f args) -> realizes m (Text.apply f args).
Proof. intros m f args M. eapply realizes_entered; [exact M | reflexivity]. Qed.
Lemma realizes_invoke : forall m i args p, realizes m p -> enter i args = p Return -> realizes m (Text.call i args).
Proof.
  intros m i args p M E. eapply realizes_entered; [exact M|]. intros pick k K s. cbn [step perform Text.call]. rewrite E. reflexivity.
Qed.

Variable call : positive -> list rv -> exec rv.
(* A function is realized by each of its entries (Marks.variant): the code of
   an entry only says where the function calls a conversion that the evaluator
   runs in place. *)
Hypothesis calls : forall i code args, realizes (call i args) (Text.call (Marks.variant (Marks.mk_limit Mk) i code) args).
Lemma calls_plain : forall i args, realizes (call i args) (Text.call i args).
Proof. intros i args. exact (calls i 0%N args). Qed.
Hint Resolve calls_plain : realizing.
(* The number of a member of a marked class enters the operation of the
   library. *)
Hypothesis marked : forall i mk args, Marks.mark_at Mk i = Some mk ->
  enter i args = Text.member_program layout T Mk i mk args Return.
(* So does the number of a member of the table or of its iterator. *)
Hypothesis tabled : forall i u args, Marks.table_at Mk i = Some u ->
  enter i args = Text.table_program layout T Mk i u args Return.

(* A look at an object, ahead of what is realized whatever is seen: where the
   evaluator sees one, the object is there, and that is all an Anchor asks. *)
Lemma realizes_behind_look : forall A p (f : value -> exec A) (q : L.prog A), (forall v, realizes (f v) q) ->
  realizes (chain (peek p) f) (L.sequel (L.anchor p) (fun _ => q)).
Proof.
  intros A p f q F s. unfold chain, peek. destruct (fetch (memory s) p) as [v|] eqn:G; [|exact I].
  pose proof (realizes_anchor platform_ enter open near p s) as Q. unfold anchor in Q. unfold fetch in G.
  destruct (lookup (root p) (memory s)) as [c|]; [|discriminate G]. destruct (current p c); [|discriminate G].
  specialize (F v s). destruct (f v near s) as [[t a|t e| |]|]; try exact I; intros k K.
  - eapply comes_trans; [exact (Q (fun _ => q k) K) | exact (F k K)].
  - eapply leads_before; [apply paid_lasting | exact (Q (fun _ => q k) K) | exact (F k K)].
Qed.
(* What a call returns as a value, ahead of what takes the value. *)
Lemma realizes_sequel_value : forall B (m : exec value) (p : L.prog rv) (f : value -> exec B) (q : rv -> L.prog B),
  realizes (v <- m ; ret (RVal v)) p -> (forall v, realizes (f v) (q (RVal v))) -> realizes (chain m f) (L.sequel p q).
Proof.
  intros B m p f q P F s. specialize (P s). unfold chain in *. destruct (m near s) as [[t a|t e| |]|]; try exact I.
  - specialize (F a t). destruct (f a near t) as [[u b|u e| |]|]; try exact I; intros k K.
    + eapply comes_trans; [exact (P (fun x => q x k) K) | exact (F k K)].
    + eapply leads_before; [apply paid_lasting | exact (P (fun x => q x k) K) | exact (F k K)].
  - intros k K. exact (P (fun x => q x k) K).
Qed.
(* A program that does nothing, ahead of one that is realized. *)
Lemma realizes_ahead : forall A B (a : A) (q : L.prog A) (m : exec B) (p : L.prog B), realizes (ret a) q -> realizes m p ->
  realizes m (L.sequel q (fun _ => p)).
Proof.
  intros A B a q m p Q P. change m with (chain (ret a) (fun _ : A => m)). apply realizes_sequel; [exact Q | intros _; exact P].
Qed.
(* A destructor that does nothing. *)
Lemma destroying_nothing : forall A (m : exec A) d s, destroying (ret tt) m d s = m d s.
Proof. intros A m d s. unfold destroying, ret. destruct (m d s) as [[t a|t e| |]|]; reflexivity. Qed.
Lemma realizes_undestroyed : forall A (q : L.prog unit) (m : exec A) p, realizes (ret tt) q -> realizes m p ->
  realizes m (L.destroying q p).
Proof.
  intros A q m p Q P. pose proof (realizes_destroying platform_ enter open near A (ret tt) q m p Q P) as H.
  intros s. specialize (H s). rewrite destroying_nothing in H. exact H.
Qed.
(* The constructor and the destructor of a marked class. *)
Lemma realizes_nothing : forall i mk p, Marks.mark_at Mk i = Some mk ->
  Marks.mark_role mk = Marks.Constructs \/ Marks.mark_role mk = Marks.Destroys ->
  realizes (ret (RVal VUnit)) (Text.call i [RLoc p]).
Proof.
  intros i mk p At Ro. apply (realizes_invoke _ i [RLoc p] (L.done (RVal VUnit))); [apply realizes_ret|].
  rewrite (marked i mk [RLoc p] At). unfold Text.member_program. destruct Ro as [-> | ->]; reflexivity.
Qed.

Lemma realizes_call_member : forall c i o args, realizes (call_member call c i o args) (Text.call_member c i o args).
Proof. intros c i o args. unfold call_member, Text.call_member. realize. Qed.
Lemma realizes_truth : forall us r, realizes (truth call us r) (Text.truth us r).
Proof. intros us r. unfold truth, Text.truth. realize. Qed.
Lemma realizes_dereference : forall us r, realizes (dereference call us r) (Text.dereference us r).
Proof. intros us r. unfold dereference, Text.dereference. realize. Qed.
Lemma realizes_arrow : forall us r, realizes (arrow call us r) (Text.arrow us r).
Proof. intros us r. unfold arrow, Text.arrow. realize. Qed.
Lemma realizes_field_access : forall b f r, realizes (field_access b f r) (Text.field_access b f r).
Proof. intros b f r. unfold field_access, Text.field_access. realize. Qed.
Hint Resolve realizes_call_member realizes_truth realizes_dereference realizes_arrow realizes_field_access : realizing.
Lemma realizes_map_order : forall us o, orders (map_order call us o) (Text.map_order us o).
Proof. intros us o a b. unfold map_order, Text.map_order. destruct o; [realize | apply orders_natural]. Qed.
Lemma realizes_with_order : forall A us p (k : precedes -> exec A) (k' : L.precedes -> L.prog A),
  (forall less less', orders less less' -> realizes (k less) (k' less')) -> realizes (with_order call us p k) (Text.with_order us p k').
Proof.
  intros A us p k k' K. unfold with_order, Text.with_order. apply realizes_sequel; [realize|]. intros m. apply K, realizes_map_order.
Qed.
(* A map that a class of the program orders. Its search reads a number of the
   platform by whether it is odd, and the evaluator's platform orders two
   operands as the machine's does: their numbers are odd at the same
   counters. *)
Lemma bits_alike : forall n, Nat.modulo (turn evaluator n) 2 = Nat.modulo (turn platform_ n) 2.
Proof.
  intros n. pose proof (ordered_alike nat 2 [0; 1] n two) as H. cbn [ordered] in H.
  pose proof (Nat.mod_upper_bound (turn evaluator n) 2 ltac:(lia)) as A.
  pose proof (Nat.mod_upper_bound (turn platform_ n) 2 ltac:(lia)) as B.
  revert H A B. generalize (Nat.modulo (turn evaluator n) 2) (Nat.modulo (turn platform_ n) 2).
  intros [|[|a]] [|[|b]] H A B; try lia; try reflexivity; cbn [taken_out] in H; discriminate H.
Qed.
Lemma realizes_map_compare : forall us c, orders_at (map_compare call us c) (Text.map_compare us c).
Proof. intros us c a b. unfold map_compare, Text.map_compare. realize. Qed.
Lemma realizes_by_order : forall A us p (k : precedes_at -> exec A) (k' : L.precedes_at -> L.prog A)
    (m : precedes -> exec A) (m' : L.precedes -> L.prog A),
  (forall less less', orders_at less less' -> realizes (k less) (k' less')) ->
  (forall less less', orders less less' -> realizes (m less) (m' less')) ->
  realizes (by_order call us p k m) (Text.by_order us p k' m').
Proof.
  intros A us p k k' m m' K M. unfold by_order, Text.by_order. apply realizes_sequel; [realize|]. intros x.
  destruct (fst (fst (fst x))) as [c|]; [apply K, realizes_map_compare | apply M, realizes_map_order].
Qed.
Lemma realizes_index_any : forall us r i, realizes (index_any layout evaluator call us r i) (Text.index_any layout us r i).
Proof.
  intros us r i. unfold index_any, Text.index_any. realize;
    first [apply realizes_with_order; intros; eauto with realizing
    |apply realizes_compared_emplace; first [exact bits_alike | exact alike | apply realizes_map_compare | realize]].
Qed.
Lemma realizes_compared_method : forall less less' m p args, orders_at less less' ->
  realizes (compared_method layout evaluator less m p args) (Text.compared_method layout less' m p args).
Proof.
  intros less less' m p args O. unfold compared_method, Text.compared_method.
  destruct args as [|a [|b [|c [|d args]]]]; try apply realizes_undefined.
  - destruct (String.eqb m "find"); [apply realizes_compared_find; first [exact bits_alike | exact O]|].
    destruct (String.eqb m "erase"); [|apply realizes_undefined].
    apply realizes_sequel; [realize|]. intros x.
    destruct (iterator_argument x); [apply realizes_map_erase, orders_natural|].
    apply realizes_sequel; [apply realizes_compared_find; first [exact bits_alike | exact O]|].
    intros it. destruct (map_iter_position it) as [[q n]|]; [|apply realizes_undefined].
    apply realizes_sequel; [realize|]. intros z. destruct (Nat.eqb n (List.length (snd z))); [realize|].
    apply realizes_sequel; [apply realizes_map_erase, orders_natural|realize].
  - apply realizes_compared_emplace; first [exact bits_alike | exact alike | exact O | realize].
  - apply realizes_compared_emplace; first [exact bits_alike | exact alike | exact O | realize].
Qed.
Lemma realizes_map_method : forall us m r args, realizes (map_method layout evaluator call us m r args) (Text.map_method layout us m r args).
Proof.
  intros us m r args. unfold map_method, Text.map_method. apply realizes_located. intros p. apply realizes_by_order.
  - intros less less' O. apply realizes_compared_method, O.
  - intros less less' O.
    destruct args as [|a [|b [|c [|d args]]]]; realize; apply realizes_map_emplace; auto; realize.
Qed.
Hint Resolve realizes_index_any realizes_map_method : realizing.
Lemma realizes_library_method : forall us m r args,
  realizes (library_method layout evaluator call us m r args) (Text.library_method layout us m r args).
Proof. intros us m r args. unfold library_method, Text.library_method. realize. Qed.
Hint Resolve realizes_library_method : realizing.
(* A member of a marked class, called by its number: the member that the
   arguments choose runs the operation the evaluator runs in place. *)
Lemma realizes_marked_method : forall c m r args,
  realizes (library_method layout evaluator call (functors T) m r args) (Text.marked_method layout T Mk c m r args).
Proof.
  intros c m r args. unfold Text.marked_method.
  destruct (Marks.chosen Mk c (Marks.Method m) (Text.forms args)) as [i|] eqn:C; [|apply realizes_library_method].
  destruct (Marks.chosen_found _ _ _ _ _ C) as (mk & At & Cl & Ro).
  apply (realizes_invoke _ i (r :: args) (Text.library_method layout (functors T) m r args)); [apply realizes_library_method|].
  rewrite (marked i mk (r :: args) At). unfold Text.member_program. rewrite Ro, Cl, C, Pos.eqb_refl. reflexivity.
Qed.
Lemma realizes_marked_index : forall c r i,
  realizes (index_any layout evaluator call (functors T) r i) (Text.marked_index layout T Mk c r i).
Proof.
  intros c r i. unfold Text.marked_index.
  destruct (Marks.chosen Mk c Marks.Index (Text.forms [i])) as [f|] eqn:C; [|apply realizes_index_any].
  destruct (Marks.chosen_found _ _ _ _ _ C) as (mk & At & _ & Ro).
  apply (realizes_invoke _ f [r; i] (Text.index_any layout (functors T) r i)); [apply realizes_index_any|].
  rewrite (marked f mk [r; i] At). unfold Text.member_program. rewrite Ro. reflexivity.
Qed.
Hint Resolve realizes_marked_method realizes_marked_index : realizing.

(* The members of the table, where the text names a table or an iterator of one
   (Marks.table_marks): each runs what the evaluator runs in place. *)
Lemma realizes_table_call : forall here u r args m p, realizes m p ->
  (forall i, Marks.table_entry Mk u (Text.forms args) = Some i -> Text.table_program layout T Mk i u (r :: args) = p) ->
  realizes m (Text.table_call Mk here u r args p).
Proof.
  intros here u r args m p R E. unfold Text.table_call. destruct here; [|exact R].
  destruct (Marks.table_entry Mk u (Text.forms args)) as [i|] eqn:F; [|exact R].
  apply (realizes_invoke m i (r :: args) p R). rewrite (tabled i u _ (Marks.table_entry_found _ _ _ _ F)), (E i eq_refl). reflexivity.
Qed.
Lemma realizes_table_method : forall here m r args,
  realizes (library_method layout evaluator call (functors T) m r args) (Text.table_method layout T Mk here m r args).
Proof.
  intros here m r args. apply realizes_table_call; [apply realizes_library_method|]. intros i F.
  unfold Text.table_program. rewrite F, Pos.eqb_refl. reflexivity.
Qed.
Lemma realizes_table_index : forall here r i,
  realizes (index_any layout evaluator call (functors T) r i)
    (Text.table_call Mk here Marks.Subscripts r [i] (Text.index_any layout (functors T) r i)).
Proof. intros here r i. apply realizes_table_call; [apply realizes_index_any | reflexivity]. Qed.
Lemma realizes_table_arrow : forall here r,
  realizes (arrow call (arrows T) r) (Text.table_call Mk here Marks.Follows r [] (Text.arrow (arrows T) r)).
Proof. intros here r. apply realizes_table_call; [apply realizes_arrow | reflexivity]. Qed.
Lemma realizes_leaving : forall sc x p, realizes (load p) (Text.leaving Mk sc x p).
Proof.
  intros sc x p. unfold Text.leaving. destruct (Marks.given_here Mk sc x); [|eauto with realizing].
  destruct (Marks.table_entry Mk Marks.Gives [true]) as [i|] eqn:F; [|eauto with realizing].
  assert (E : forall d s, load p d s = (a <- (v <- load p ; ret (RVal v)) ; read a) d s)
    by (intros d s; unfold chain; destruct (load p d s) as [[t v|t e| |]|]; reflexivity).
  intros s. rewrite E. revert s. refine (realizes_sequel _ _ _ _ _ _ _ _ _ _ _ _); [|intros a; eauto with realizing].
  apply (realizes_invoke _ i [RMove p] (L.sequel (L.load p) (fun v => L.done (RVal v)))); [realize|].
  rewrite (tabled i _ _ (Marks.table_entry_found _ _ _ _ F)). reflexivity.
Qed.
Hint Resolve realizes_table_method realizes_table_index realizes_table_arrow realizes_leaving : realizing.
Lemma realizes_turns : forall star step (body : place -> exec control) body',
  Marks.table_at Mk star = Some Marks.Reads -> Marks.table_at Mk step = Some Marks.Advances -> (forall p, realizes (body p) (body' p)) ->
  forall rows it last, realizes (turned rows it last body) (Text.turns_over star step rows it last body').
Proof.
  intros star step body body' Star Step B rows. induction rows as [|rows IH]; intros it last; cbn [turned Text.turns_over];
    (destruct (Text.same_spot it last); [apply realizes_ret|]); [apply realizes_undefined|].
  destruct it as [v|p|p]; [|apply realizes_undefined | apply realizes_undefined].
  destruct v as [| | | | | | | | | | | | | | |q n| | | | |]; try apply realizes_undefined.
  match goal with |- NativeUnrRealize.realizes _ _ _ _ (chain (body ?r) ?rest) _ =>
    change (chain (body r) rest) with (chain (ret (RLoc r)) (fun x => chain (match x with RLoc q => body q | _ => undefined end) rest)) end.
  apply realizes_sequel.
  { apply (realizes_invoke _ star [RVal (VIter q n)] (L.done (RLoc (Text.row_at q n)))); [apply realizes_ret|]. rewrite (tabled _ _ _ Star). reflexivity. }
  intros x. apply realizes_sequel; [destruct x; [apply realizes_undefined | apply B | apply realizes_undefined]|].
  intros c. destruct c; try apply realizes_ret;
    (change (turned rows (RVal (VIter q (S n))) last body) with (chain (ret (RVal (VIter q (S n)))) (fun it => turned rows it last body));
     apply realizes_sequel; [|intros it; apply IH];
     apply (realizes_invoke _ step [RVal (VIter q n)] (L.done (RVal (VIter q (S n))))); [apply realizes_ret|]; rewrite (tabled _ _ _ Step); reflexivity).
Qed.
Lemma realizes_range_from : forall sc e r (body : place -> exec control) body', (forall p, realizes (body p) (body' p)) ->
  realizes (range_over r body) (Text.range_over r body') -> realizes (range_over r body) (Text.range_from Mk sc e r body').
Proof.
  intros sc e r body body' B Old. unfold Text.range_from. destruct (Marks.table_here Mk sc e); [|exact Old].
  destruct (Marks.table_entry Mk (Marks.Calls "begin") []) as [first|] eqn:First; [|exact Old].
  destruct (Marks.table_entry Mk (Marks.Calls "end") []) as [past|] eqn:Past; [|exact Old].
  destruct (Marks.table_entry Mk Marks.Reads []) as [star|] eqn:Star; [|exact Old].
  destruct (Marks.table_entry Mk Marks.Advances []) as [step|] eqn:Step; [|exact Old]. destruct r as [v|p|p]; [exact Old | | exact Old].
  assert (At : forall m i, Marks.table_entry Mk (Marks.Calls m) [] = Some i ->
    realizes (library_method layout evaluator call (functors T) m (RLoc p) []) (Text.call i [RLoc p])).
  { intros m i F. apply (realizes_invoke _ i [RLoc p] (Text.library_method layout (functors T) m (RLoc p) [])); [apply realizes_library_method|].
    rewrite (tabled i _ _ (Marks.table_entry_found _ _ _ _ F)). unfold Text.table_program. cbn [Text.forms map]. rewrite F, Pos.eqb_refl. reflexivity. }
  intros s. rewrite (range_by_iterator layout evaluator call (functors T) p body near s). revert s.
  refine (realizes_sequel _ _ _ _ _ _ _ _ _ _ _ _); [eauto with realizing|]. intros v. destruct v; try exact Old.
  apply realizes_sequel; [exact (At _ _ First)|]. intros it. apply realizes_sequel; [exact (At _ _ Past)|]. intros last.
  apply realizes_turns; [exact (Marks.table_entry_found _ _ _ _ Star) | exact (Marks.table_entry_found _ _ _ _ Step) | exact B].
Qed.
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
  intros args all all'. induction args as [|r args IH]; [apply realizes_ret|]. cbn. apply realizes_sequel; [eauto with realizing|].
  intros v. apply realizes_sequel; [exact IH | realize].
Qed.
Lemma realizes_construct : forall t b args, realizes (construct layout evaluator t b args) (Text.construct layout t b args).
Proof.
  intros t b args. unfold construct, Text.construct. destruct args as [|x [|y args]]; [realize | realize |].
  apply realizes_sequel; [exact (realizes_obtained (x :: y :: args)) | eauto with realizing].
Qed.
Lemma realizes_constructed : forall t b args, realizes (constructed layout evaluator T t b args) (Text.constructed layout T t b args).
Proof. intros t b args. unfold constructed, Text.constructed. destruct (aggregate T t _); [apply realizes_construct | realize]. Qed.
Lemma realizes_library_function : forall f ts args,
  realizes (library_function layout evaluator f ts args) (Text.library_function layout f ts args).
Proof.
  intros f ts args. unfold library_function, Text.library_function. destruct args as [|a [|b [|c [|d args]]]]; cbv zeta; realize.
Qed.
Lemma realizes_finish : forall k r, realizes (finish layout evaluator k r) (Text.finish layout k r).
Proof. intros k r. unfold finish, Text.finish. realize. Qed.
Lemma realizes_returned : forall k c, realizes (returned k c) (Text.returned k c).
Proof. intros k c. unfold returned, Text.returned. realize. Qed.
Hint Resolve realizes_construct realizes_constructed realizes_library_function realizes_finish realizes_returned : realizing.
Lemma realizes_take_arm : forall rule copy m p, realizes m p -> realizes (take_arm evaluator rule copy m) (Text.take_arm rule copy p).
Proof. intros rule copy m p M. unfold take_arm, Text.take_arm. realize. Qed.

(* Names: a lambda of the evaluator is a function, one of the machine a text
   whose run that function describes. *)
Definition matched (b : binding) (l : link) : Prop :=
  match b, l with
  | BObj t p, LObj u q | BRef t p, LRef u q => t = u /\ p = q
  | BType t, LType u => t = u
  | BTypeOf p, LTypeOf q => p = q
  | BFun g, LFun f => forall args, realizes (g args) (Text.apply f args)
  | _, _ => False
  end.
Definition linked (env : environment) (ls : links) : Prop :=
  Forall2 (fun x y => fst x = fst y /\ matched (snd x) (snd y)) env ls.
Definition continues {A} (k : environment -> exec A) (k' : links -> L.prog A) : Prop := forall env ls, linked env ls -> realizes (k env) (k' ls).

Lemma linked_assoc : forall env ls, linked env ls -> forall x,
  match assoc x env, assoc x ls with Some b, Some l => matched b l | None, None => True | _, _ => False end.
Proof.
  intros env ls H x. induction H as [|[y b] [y' l] env ls [E B] H IH]; cbn [assoc fst snd] in *; [exact I|].
  subst y'. destruct (String.eqb _ _); [exact B | exact IH].
Qed.
Lemma linked_cons : forall x b l env ls, matched b l -> linked env ls -> linked ((x, b) :: env) ((x, l) :: ls).
Proof. intros. constructor; [split; [reflexivity | assumption] | assumption]. Qed.
Ltac look_up H :=
  let A := fresh "A" in
  lazymatch type of H with linked ?env ?ls =>
    match goal with |- context [assoc ?x ls] =>
      pose proof (linked_assoc _ _ H x) as A;
      destruct (assoc x env) as [[]|]; destruct (assoc x ls) as [[]|]; cbn [matched] in A;
      try contradiction; try (destruct A); subst
    end
  end.

(* The compiler's questions have the same answers in both. *)
Lemma linked_declared : forall env ls, linked env ls -> same_names (fun _ => True) 0 0 (Text.declared ls) env.
Proof.
  intros env ls H. induction H as [|[x b] [y l] env ls [E B] H IH]; [constructor|]. cbn [fst snd] in E, B. subst y.
  constructor; [|exact IH]. split; [reflexivity|]. cbn [snd]. destruct b, l; cbn [matched] in B; try contradiction;
    cbn [Text.typed same_binding]; try (destruct B; subst; reflexivity); try (subst; reflexivity). intros args. apply follows_diverge.
Qed.
Lemma linked_this : forall env ls, linked env ls -> Text.this_place ls = this_place env.
Proof. intros env ls H. unfold Text.this_place, this_place. look_up H; reflexivity. Qed.
Lemma linked_drops : forall env ls e, linked env ls -> Text.drops_self ls e = drops_self env e.
Proof. intros env ls e H. unfold Text.drops_self, drops_self. destruct e; try reflexivity. look_up H; reflexivity. Qed.
Lemma linked_local_type : forall sc env ls t, linked env ls -> local_type N sc (Text.declared ls) t = local_type N sc env t.
Proof. intros sc env ls t H. exact (same_local_type _ _ _ N sc _ _ t (linked_declared _ _ H)). Qed.
Lemma linked_arm_type : forall sc env ls a b, linked env ls ->
  arm_type N global T sc (Text.declared ls) a b = arm_type N global T sc env a b.
Proof. intros sc env ls a b H. exact (same_arm_type _ _ _ N global T a b sc _ _ (linked_declared _ _ H)). Qed.
Lemma linked_category : forall sc env ls e, linked env ls ->
  static_category N global T sc (Text.declared ls) e = static_category N global T sc env e.
Proof. intros sc env ls e H. exact (same_static_category _ _ _ N global T e sc _ _ (linked_declared _ _ H)). Qed.
Lemma linked_declared_type : forall sc env ls t i, linked env ls ->
  declared_type N global T sc (Text.declared ls) t i = declared_type N global T sc env t i.
Proof. intros sc env ls t i H. exact (same_declared_type _ _ _ N global T sc _ _ t i (linked_declared _ _ H)). Qed.

(* A reference bound to a marked object: the machine asks that the object is
   there and goes on, without a look at its value. The evaluator looks at the
   object and compares its type, so it has no meaning where the object is gone
   and none where the value is of another type; the machine leaves the
   comparison out, because the type of a marked object is the one C++ gives the
   name (kernel_types_plain, kernel_uniform in NativeUnrMarksSurvey). *)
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
Lemma realizes_declare : forall A sc t x r env ls (k : environment -> exec A) k', linked env ls -> continues k k' ->
  realizes (declare N layout evaluator sc t x r env k) (Text.declare N layout Mk sc t x r ls k').
Proof.
  intros A sc t x r env ls k k' H K. unfold declare, Text.declare. destruct (resolved N sc t) as [u|]; [|realize].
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
Lemma realizes_bind_names : forall A xs ps env ls (k : environment -> exec A) k', linked env ls -> continues k k' ->
  realizes (bind_names xs ps env k) (Text.bind_names xs ps ls k').
Proof.
  intros A xs. induction xs as [|x xs IH]; intros [|p ps] env ls k k' H K; cbn [bind_names Text.bind_names]; [apply K, H | realize | realize |].
  apply IH; [apply linked_cons; [split; reflexivity | exact H] | exact K].
Qed.
Lemma realizes_declare_names : forall A sc t xs r env ls (k : environment -> exec A) k', linked env ls -> continues k k' ->
  realizes (declare_names layout evaluator sc t xs r env k) (Text.declare_names layout sc t xs r ls k').
Proof.
  intros A sc t xs r env ls k k' H K. unfold declare_names, Text.declare_names. cbv zeta.
  assert (Pa : forall p, realizes (ps <- members_of p ; bind_names xs ps env k) (L.sequel (L.members_of p) (fun ps => Text.bind_names xs ps ls k'))).
  { intros p. apply realizes_sequel; [realize|]. intros ps. apply realizes_bind_names; assumption. }
  destruct (is_reference t); [apply (realizes_reference platform_ evaluator alike); exact Pa|].
  apply realizes_sequel; [realize|]. intros v. apply realizes_cell, Pa.
Qed.
(* An object of a marked class: the evaluator neither constructs nor destroys
   it, and the constructor and the destructor the machine calls do nothing. *)
Lemma realizes_with_object : forall A c t v (k : place -> exec A) k', (forall p, realizes (k p) (k' p)) ->
  realizes (with_object T call t v k) (Text.with_object T Mk c t v k').
Proof.
  intros A c t v k k' K. unfold with_object, Text.with_object. apply realizes_cell. intros p. cbv zeta.
  assert (Ctor : forall (m : exec A) q, realizes m q ->
    realizes m (match Text.constructor_of Mk c with Some i => L.sequel (Text.call i [RLoc p]) (fun _ => q) | None => q end)).
  { intros m q Q. destruct (Text.constructor_of Mk c) as [i|] eqn:C; [|exact Q]. unfold Text.constructor_of in C.
    destruct c as [c|]; [|discriminate C]. apply Marks.chosen_found in C as (mk & At & _ & Ro).
    exact (realizes_ahead _ _ (RVal VUnit) _ _ _ (realizes_nothing i mk p At (or_introl Ro)) Q). }
  apply Ctor. destruct (destructor T t) as [i|]; [apply realizes_destroying; [realize | apply K]|].
  destruct (Text.destructor_of Mk c) as [i|] eqn:D; [|apply K]. unfold Text.destructor_of in D.
  destruct c as [c|]; [|discriminate D]. apply Marks.chosen_found in D as (mk & At & _ & Ro).
  apply realizes_undestroyed; [|apply K].
  apply (realizes_ahead _ _ (RVal VUnit)); [exact (realizes_nothing i mk p At (or_intror Ro)) | apply realizes_ret].
Qed.
Lemma realizes_variable : forall sc env ls x, linked env ls ->
  realizes (variable_named N global T sc env x) (Text.variable_named N global T sc ls x).
Proof.
  intros sc env ls x H. unfold variable_named, Text.variable_named. rewrite (linked_this _ _ H). look_up H; realize.
Qed.
Lemma realizes_bind_params : forall A sc ps args env ls (k : environment -> exec A) k', linked env ls -> continues k k' ->
  realizes (bind_params N layout evaluator sc ps args env k) (Text.bind_params N layout Mk sc ps args ls k').
Proof.
  intros A sc ps. induction ps as [|p ps IH]; intros [|a args] env ls k k' H K; cbn [bind_params Text.bind_params];
    [apply K, H | realize | realize |].
  apply realizes_declare; [exact H|]. intros e e' He. apply IH; assumption.
Qed.
(* A parameter that takes a std::span and is handed a marked object: the
   evaluator converts the object where it binds the parameter, the machine
   calls the conversion there, and the conversion is the evaluator's. *)
Lemma realizes_declare_handed : forall A sc c t x r env ls (k : environment -> exec A) k', linked env ls -> continues k k' ->
  (forall i, c = Some i -> exists mk, Marks.mark_at Mk i = Some mk /\ Marks.mark_role mk = Marks.Spans) ->
  realizes (declare N layout evaluator sc t x r env k) (Text.declare_handed N layout Mk sc c t x r ls k').
Proof.
  intros A sc c t x r env ls k k' H K Sp.
  assert (D : forall r, realizes (declare N layout evaluator sc t x r env k) (Text.declare N layout Mk sc t x r ls k'))
    by (intros r0; apply realizes_declare; assumption).
  unfold Text.declare_handed. destruct c as [i|]; [|exact (D r)]. destruct r as [v|p|p]; [exact (D (RVal v)) | | exact (D (RMove p))].
  destruct (resolved N sc t) as [u|] eqn:Ru; [|exact (D (RLoc p))].
  destruct u; lazymatch goal with |- context [Text.call] => idtac | _ => exact (D (RLoc p)) end.
  destruct (is_reference t) eqn:Rf; [exact (D (RLoc p))|]. clear D.
  destruct (Sp i eq_refl) as (mk & At & Ro). unfold declare. rewrite Ru, Rf. cbv beta iota zeta. unfold spanned.
  apply realizes_sequel_value.
  - apply (realizes_invoke _ i [RLoc p] (L.sequel (L.into layout RSpan (RLoc p)) (fun v => L.done (RVal v)))).
    + apply realizes_sequel; [realize | intros v; apply realizes_ret].
    + rewrite (marked i mk [RLoc p] At). unfold Text.member_program. rewrite Ro. reflexivity.
  - intros v. apply realizes_cell. intros q. apply K, linked_cons; [split; reflexivity | exact H].
Qed.
Lemma realizes_bind_entry : forall A sc code ps j args env ls (k : environment -> exec A) k', linked env ls -> continues k k' ->
  realizes (bind_params N layout evaluator sc ps args env k) (Text.bind_entry N layout Mk sc code j ps args ls k').
Proof.
  intros A sc code ps. induction ps as [|p ps IH]; intros j [|a args] env ls k k' H K; cbn [bind_params Text.bind_entry];
    [apply K, H | realize | realize |].
  apply realizes_declare_handed; [exact H | | intros i E; exact (Marks.spanning_found _ _ _ _ E)].
  intros e e' He. apply IH; assumption.
Qed.
Lemma realizes_type_arguments : forall A sc ts env ls (k : list (option rty) -> exec A) k', linked env ls ->
  (forall us, realizes (k us) (k' us)) -> realizes (type_arguments N sc env ts k) (Text.type_arguments N sc ls ts k').
Proof.
  intros A sc ts. induction ts as [|t ts IH]; intros env ls k k' H K; cbn [type_arguments Text.type_arguments]; [apply K|].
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

Lemma same_concerned : forall us vs, same_operands us vs ->
  concerned us = L.concerned vs /\ changing us = existsb L.acts vs /\ (all_spent us = [] <-> existsb L.spends vs = false).
Proof.
  intros us vs S. induction S as [|u v us vs (E & _ & _ & X & _) S (IH1 & IH2 & IH3)]; [repeat split; reflexivity|].
  cbn [concerned L.concerned changing existsb all_spent]. unfold L.acts at 1. rewrite <- E, IH1, IH2, X.
  split; [reflexivity|]. split; [destruct (kind u), (spent u); reflexivity|].
  destruct (spent u); cbn [joined orb]; [exact IH3 | split; discriminate].
Qed.
Lemma same_interfere : forall us vs, same_operands us vs -> interfere us = L.interfere vs.
Proof. intros us vs S. unfold interfere, L.interfere. destruct (same_concerned _ _ S) as (-> & -> & _). reflexivity. Qed.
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
  intros u v S Z. pose proof S as (E & M & X & Y & _). unfold unsequenced, L.unsequenced. rewrite <- E. destruct (kind u) eqn:Ku; try exact S.
  split; [reflexivity|]. split; [|split; [exact X | split; [exact Y | intros D; cbn [L.rests] in D; discriminate D]]]. cbn [act L.act]. rewrite E in Ku. intros s.
  unfold watched, chain, store_now. rewrite Z. cbn [places_named]. unfold ret at 1, steady. cbn [without].
  specialize (M s). destruct (act u near s) as [[t a|t e| |]|]; try exact I.
  - destruct (heap_same (memory t) (memory s)) eqn:H; [|exact I]. intros k K.
    eapply comes_step; [intros pick; reflexivity|]. eapply comes_trans; [exact (M (fun r => Unchanged (memory s) (k r)) K)|].
    eapply comes_one. intros pick. cbn [step perform]. rewrite H. reflexivity.
  - intros k K. eapply leads_step; [apply paid_lasting | intros pick; reflexivity | exact (M (fun r => Unchanged (memory s) (k r)) K)].
Qed.
Lemma realizes_operator : forall calls u v, same_operand u v -> spent u = [] ->
  same_operand (operator_operand calls u) (L.operator_operand calls v).
Proof.
  intros [|] u v S Z; [|exact (realizes_unsequenced _ _ S Z)].
  pose proof S as (E & M & X & Y & _). split; [exact E|].
  split; [|split; [exact X | split; [exact Y | intros D; discriminate D]]].
  cbn [operator_operand L.operator_operand act L.act].
  apply realizes_sequel; [exact M|]. intro r. apply realizes_sequel; [apply realizes_read | intros; apply realizes_ret].
Qed.
(* The operands as the evaluator takes them in a group, and those that rest. *)
Lemma same_acting : forall c us vs, same_operands us vs -> Forall2 (fun u v => realizes (Order.acting c u) (L.act v)) us vs.
Proof.
  intros c us vs S. induction S as [|u v us vs U S IH]; constructor; [|exact IH]. unfold Order.acting.
  destruct c; [destruct (kind u)|]; first [exact (realizes_watched _ _ U) | exact (proj1 (proj2 U))].
Qed.
Lemma same_settled : forall us vs, same_operands us vs -> Forall L.settled vs.
Proof. intros us vs S. induction S as [|u v us vs U S IH]; constructor; [exact (proj2 (proj2 (proj2 (proj2 U)))) | exact IH]. Qed.
Lemma realizes_in_turn : forall A c us vs, same_operands us vs -> forall (k : list rv -> exec A) k',
  (forall rs, List.length us = List.length rs -> realizes (k rs) (k' rs)) -> realizes (in_turn c us k) (L.in_turn vs k').
Proof.
  intros A c us vs S. induction S as [|u v us vs U S IH]; intros k k' K; cbn [in_turn L.in_turn]; [apply K; reflexivity|].
  apply realizes_sequel; [destruct c; [destruct (kind u)|]; first [exact (realizes_watched _ _ U) | exact (proj1 (proj2 U))]|].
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
Lemma same_taken_out : forall X Y (R : X -> Y -> Prop) xs ys, Forall2 R xs ys -> forall i,
  match taken_out i xs, taken_out i ys with
  | Some (x, xs'), Some (y, ys') => R x y /\ Forall2 R xs' ys' | None, None => True | _, _ => False end.
Proof.
  intros X Y R xs ys F. induction F as [|x y xs ys H F IH]; intros [|i]; cbn [taken_out]; try exact I; [split; assumption|].
  specialize (IH i). destruct (taken_out i xs) as [[a l]|], (taken_out i ys) as [[b l']|]; try contradiction; [|exact I].
  destruct IH as [Hab Hl]. split; [exact Hab | constructor; assumption].
Qed.
Lemma same_ordered : forall X Y (R : X -> Y -> Prop) m code xs ys, Forall2 R xs ys -> Forall2 R (ordered m code xs) (ordered m code ys).
Proof.
  intros X Y R m. induction m as [|m IH]; intros code xs ys F; cbn [ordered]; [constructor|].
  pose proof (same_taken_out X Y R xs ys F (code mod S m)) as Tk.
  destruct (taken_out _ xs) as [[a l]|], (taken_out _ ys) as [[b l']|]; try contradiction; [|constructor].
  destruct Tk as [Hab Hl]. constructor; [exact Hab | apply IH, Hl].
Qed.
Lemma gathered_length : forall m i got rs, gathered m i got = Some rs -> List.length rs = m.
Proof.
  intros m. induction m as [|m IH]; intros i got rs; cbn [gathered]; [intros H; injection H as <-; reflexivity|].
  destruct (found i got); [|discriminate]. destruct (gathered m (S i) got) as [qs|] eqn:G; [|discriminate].
  intros H. injection H as <-. cbn [List.length]. f_equal. exact (IH _ _ _ G).
Qed.
Lemma spread_over : forall A (us : list operand) (k : list rv -> exec A) rs, List.length us = List.length rs -> spread us k rs = k rs.
Proof.
  intros A us. induction us as [|u us IH]; intros k [|r rs] H; try discriminate; [reflexivity|]. cbn [spread].
  apply (IH (fun rs => k (r :: rs))). injection H as H. exact H.
Qed.
Lemma few_trials : forall o us b a, List.length (trials_after o b a us) <= List.length us.
Proof.
  intros o us. induction us as [|u us IH]; intros b a; cbn [trials_after List.length]; [lia|]. cbv zeta.
  assert (J : forall X (xs ys : list X), List.length (joined xs ys) = List.length xs + List.length ys)
    by (intros X xs ys; induction xs as [|x xs IHx]; cbn [joined List.length]; [reflexivity | rewrite IHx; reflexivity]).
  rewrite J. specialize (IH (joined b (spent u)) (match kind u with Action => true | _ => a end)).
  assert (O : forall l : list (list (exec rv) * operand), List.length l <= 1 -> List.length l + List.length (trials_after o (joined b (spent u))
    (match kind u with Action => true | _ => a end) us) <= S (List.length us)) by (intros; lia).
  apply O. clear IH O. destruct (joined b (if o then [] else all_spent us)); destruct (kind u); destruct a, o; cbn [List.length]; lia.
Qed.
Lemma realizes_operands : forall A b us vs, same_operands us vs -> List.length us <= most -> forall (k : list rv -> exec A) k',
  (forall rs, realizes (k rs) (k' rs)) -> realizes (operands evaluator b us k) (L.operands b vs k').
Proof.
  intros A b us vs S Few k k' K. unfold operands, L.operands. rewrite <- (same_interfere _ _ S). destruct (same_concerned _ _ S) as (_ & _ & Z).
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
    destruct (in_any_order _ us _ near _) as [[t a|t e| |]|]; try exact I; intros c K0.
    + eapply comes_step; [intros pick; reflexivity | exact (R c K0)].
    + eapply leads_step; [apply paid_lasting | intros pick; reflexivity | exact (R c K0)].
  - assert (NoTrial : forall s, nth_error (trials b us) (turn evaluator (next s)) = None).
    { intros s. apply nth_error_None. pose proof (few_trials b us [] false). pose proof (skips (next s)). unfold trials. lia. }
    destruct b; cbn [negb].
    + intros s. unfold tried. rewrite NoTrial. exact (realizes_in_turn _ _ _ _ S _ _ Sp s).
    + assert (Sv : existsb L.spends vs = true).
      { unfold free in F. destruct (existsb L.spends vs); [reflexivity|]. rewrite (proj2 Z eq_refl) in F. discriminate. }
      rewrite Sv. destruct (Nat.leb (L.working vs) 1) eqn:W.
      * (* A moved operand, and at most one that may do something: the
           evaluator's order as written against every order of the machine. *)
        intros s. unfold tried. rewrite NoTrial.
        refine (Order.realizes_arrange _ _ _ _ _ _ (fun n => L.in_any_order n vs k') _ s). intros n.
        apply Order.realizes_any_order; [apply same_acting, S | exact (same_settled _ _ S) | apply Nat.leb_le, W | | exact Sp].
        intros ->. inversion S; subst. discriminate Int.
      * intros s. unfold tried. rewrite NoTrial. exact (realizes_in_turn _ _ _ _ S _ _ Sp s).
Qed.

Lemma span_value : forall o r,
  (forall i, o = Some i -> exists mk, Marks.mark_at Mk i = Some mk /\ Marks.mark_role mk = Marks.Spans) ->
  realizes (if temporary_view r then ret r else NativeCxxUnits.settle evaluator layout (NativeCxxUnits.ByValue RSpan) r)
       (Text.on_hand layout o (NativeCxxUnits.ByValue RSpan) r).
Proof.
  intros o r Sp.
  assert (D : forall r, realizes (NativeCxxUnits.settle evaluator layout (NativeCxxUnits.ByValue RSpan) r)
           (L.sequel (L.into layout RSpan r) (fun v => L.done (RVal v)))).
  { intros r0. apply realizes_sequel; [apply realizes_into; exact alike|intros v; apply realizes_ret]. }
  cbn [Text.on_hand]. destruct (temporary_view r); [apply realizes_ret|].
  destruct o as [i|]; [|apply D]. destruct r as [v|p|p]; [apply D| |apply D].
  destruct (Sp i eq_refl) as (mk & At & Ro).
  apply (realizes_invoke _ i [RLoc p]
      (L.sequel (L.into layout RSpan (RLoc p)) (fun v => L.done (RVal v)))).
  - apply D.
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
  (forall i, o = Some i -> exists mk, Marks.mark_at Mk i = Some mk /\ Marks.mark_role mk = Marks.Spans) ->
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

Lemma same_prepared : forall code j ms us vs, same_operands us vs ->
  same_operands (prepared (value_unit evaluator layout) ms us) (Text.machine_prepared layout Mk code j ms vs).
Proof.
  intros code j ms us vs S. revert j ms.
  induction S as [|u v us vs P S IH]; intros j [|m ms]; cbn [prepared Text.machine_prepared]; constructor;
    first [exact P | exact S | apply IH | idtac].
  apply same_unit; [exact P|]. destruct code; intros i X; [exact (Marks.spanning_found _ _ _ _ X)|discriminate].
Qed.

Theorem corresponding_units : forall A code modes us vs, same_operands us vs -> List.length us <= most ->
  forall (k : list rv -> exec A) k', (forall rs, realizes (k rs) (k' rs)) ->
  realizes (argument_units evaluator layout modes us k) (Text.parameter_units layout Mk code modes vs k').
Proof.
  intros A code [ms|] us vs S Few k k' K; cbn [Text.parameter_units].
  2: { cbn [argument_units]. apply realizes_operands; assumption. }
  rewrite argument_units_order. cbv zeta.
  pose proof (same_prepared code 0 ms _ _ S) as P.
  assert (F : List.length (prepared (value_unit evaluator layout) ms us) <= most) by (rewrite prepared_length; exact Few).
  clear S Few. generalize dependent (Text.machine_prepared layout Mk code 0 ms vs).
  generalize dependent (prepared (value_unit evaluator layout) ms us).
  clear us vs. intros us F vs S.
  rewrite <- (same_interfere _ _ S).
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
  - eapply comes_step; [intros pick; reflexivity | exact (R q K0)].
  - eapply leads_step; [apply paid_lasting | intros pick; reflexivity | exact (R q K0)].
Qed.

Lemma realizes_argument_list : forall (ev : expr -> exec rv) (ev' : expr -> L.prog rv) es, Forall (fun e => realizes (ev e) (ev' e)) es ->
  realizes (argument_list evaluator ev es) (Text.argument_list ev' es).
Proof.
  intros ev ev' es F. induction F as [|e es He F IH]; cbn [argument_list Text.argument_list]; [apply realizes_ret|].
  apply realizes_sequel; [exact He|]. intros r. apply realizes_sequel; [eauto with realizing|]. intros v. apply realizes_sequel; [exact IH | realize].
Qed.

Local Abbreviation eval := (eval N global layout evaluator T call).
Local Abbreviation exec_stmt := (exec_stmt N global layout evaluator T call).
Local Abbreviation init_value := (init_value N global layout evaluator T call).
Local Abbreviation test := (test N global layout evaluator T call).
Local Abbreviation closure := (closure N global layout evaluator T call).
Local Abbreviation eval' := (Text.eval N global layout T Mk).
Local Abbreviation exec_stmt' := (Text.exec_stmt N global layout T Mk).
Local Abbreviation init_value' := (Text.init_value N global layout T Mk).
Local Abbreviation test' := (Text.test N global layout T Mk).

Definition evaluates (e : expr) : Prop := plain_expr most e = true -> forall sc env ls, linked env ls ->
  realizes (eval sc env e) (eval' sc ls e).
Definition executes (s : stmt) : Prop := plain_stmt most s = true -> forall sc kind current env ls k k',
  linked env ls -> continues k k' -> realizes (exec_stmt sc kind current env s k) (exec_stmt' sc kind current ls s k').
Definition initializes (i : init) : Prop := plain_init most i = true -> forall sc env ls t, linked env ls ->
  realizes (init_value sc env t i) (init_value' sc ls t i).
Definition tests (c : condition) : Prop := plain_condition most c = true -> forall sc env ls k k', linked env ls ->
  (forall env ls b, linked env ls -> realizes (k env b) (k' ls b)) -> realizes (test sc env c k) (test' sc ls c k').
Definition body_of (e : expr) : Prop := match e with ELambda _ _ _ b => executes b | _ => True end.
Definition expression (e : expr) : Prop :=
  evaluates e /\ body_of e /\ match e with EMember a _ | EArrow a _ | EMethod a _ _ _ => evaluates a | ECall _ es => Forall evaluates es | _ => True end.
Definition initializer (i : init) : Prop :=
  initializes i /\ match i with IEq e => expression e | IParen es => Forall evaluates es | _ => True end.
Definition condition_ (c : condition) : Prop := tests c /\ match c with CExpr e => evaluates e | _ => True end.

Ltac split_plain :=
  repeat match goal with
  | H : _ && _ = true |- _ => let A := fresh "C" in let B := fresh "C" in apply andb_prop in H as [A B]
  end.

Lemma all_evaluate : forall es sc env ls, Forall evaluates es -> forallb (plain_expr most) es = true -> linked env ls ->
  Forall (fun e => realizes (eval sc env e) (eval' sc ls e)) es.
Proof.
  intros es sc env ls F. induction F as [|e es He F IH]; intros C SE; [constructor|]. cbn [forallb] in C. split_plain.
  constructor; [apply He; assumption | apply IH; assumption].
Qed.
(* The machine's operand rests where NativeUnrSource finds it to
   (NativeUnrOrder.rests_settled). *)
Lemma operand_realized : forall e sc env ls m, realizes m (eval' sc ls e) ->
  same_operand (operand_of N global T sc env e m) (Text.operand_of e (Text.rests N global layout T sc ls e) (eval' sc ls e)).
Proof.
  intros e sc env ls m M. split; [reflexivity|]. split; [exact M|]. cbn [operand_of spent Text.operand_of L.spends]. split; [|split].
  - apply Forall_forall. intros x H. apply in_map_iff in H as [y [<- _]]. apply silent_object.
  - destruct (moved_names e); reflexivity.
  - exact (Order.rests_settled N global layout T Mk sc ls e).
Qed.
Lemma roles_realized : forall es sc env ls, Forall evaluates es -> forallb (plain_expr most) es = true -> linked env ls ->
  same_operands (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval sc env e)) es)
    (Text.roles_in (Text.drops_self ls) (Text.rests N global layout T sc ls) (eval' sc ls) es).
Proof.
  intros es sc env ls F. induction F as [|e es He F IH]; intros C SE; [constructor|]. cbn [forallb] in C. split_plain.
  cbn [roles_in Text.roles_in]. rewrite (linked_drops _ _ e SE). destruct (drops_self env e); [apply IH; assumption|].
  constructor; [apply operand_realized, He; assumption | apply IH; assumption].
Qed.
Lemma initial_roles_realized : forall es sc env ls, Forall evaluates es -> forallb (plain_expr most) es = true -> linked env ls ->
  same_operands (initial_roles (fun e => operand_of N global T sc env e (eval sc env e)) es)
    (Text.roles_in (fun _ => false) (Text.rests N global layout T sc ls) (eval' sc ls) es).
Proof.
  intros es sc env ls F. induction F as [|e es He F IH]; intros C SE; [constructor|]. cbn [forallb] in C. split_plain.
  cbn [initial_roles Text.roles_in]. constructor; [apply operand_realized, He; assumption | apply IH; assumption].
Qed.
Lemma roles_short : forall skip one (es : list expr), short most es = true -> List.length (roles_in skip one es) <= most.
Proof.
  intros skip one es H. apply Nat.leb_le in H. eapply Nat.le_trans; [|exact H]. clear H.
  induction es as [|e es IH]; cbn [roles_in List.length]; [lia|]. destruct (skip e); cbn [List.length]; lia.
Qed.
Lemma initial_roles_short : forall one (es : list expr), short most es = true -> List.length (initial_roles one es) <= most.
Proof.
  intros one es H. apply Nat.leb_le in H. eapply Nat.le_trans; [|exact H]. clear H.
  induction es as [|e es IH]; cbn [initial_roles List.length]; lia.
Qed.
Lemma all_expressions : forall es, Forall expression es -> Forall evaluates es.
Proof. intros es F. eapply Forall_impl; [|exact F]. intros e H. apply H. Qed.

Lemma realizes_inner : forall sc kind current env ls s, executes s -> plain_stmt most s = true -> linked env ls ->
  realizes (exec_stmt sc kind current env s (fun _ => ret CNext)) (exec_stmt' sc kind current ls s (fun _ => L.done CNext)).
Proof. intros sc kind current env ls s S C SE. apply S; [exact C | exact SE | intros ? ? ?; apply realizes_ret]. Qed.
Lemma realizes_body : forall sc kind b env ls, executes b -> plain_stmt most b = true -> linked env ls ->
  realizes (c <- exec_stmt sc kind None env b (fun _ => ret CNext) ; returned kind c) (Text.body_in N global layout T Mk sc kind b ls).
Proof. intros sc kind b env ls B C SE. unfold Text.body_in. apply realizes_sequel; [apply realizes_inner; assumption | eauto with realizing]. Qed.
Lemma realizes_closure : forall b sc kind ps args env ls, executes b -> plain_stmt most b = true -> linked env ls ->
  realizes (closure sc kind ps b env args) (Text.apply (Lambda false sc kind ps b ls) args).
Proof.
  intros b sc kind ps args env ls B C SE. apply realizes_apply. apply realizes_bind_params; [exact SE|]. intros e e' He.
  apply realizes_body; assumption.
Qed.
(* A lambda that is passed to itself: one call less is left at every turn. *)
Lemma realizes_recursive : forall b sc kind ps args env ls, executes b -> plain_stmt most b = true -> linked env ls ->
  realizes (recursive (fun self => closure sc kind ps b (("self"%string, BFun self) :: env)) args)
    (Text.apply (Lambda true sc kind ps b ls) args).
Proof.
  intros b sc kind ps args env ls B C SE.
  enough (H : forall n args, realizes (unrolled n (fun self => closure sc kind ps b (("self"%string, BFun self) :: env)) args)
    (Text.apply (Lambda true sc kind ps b ls) args)) by exact (H near args).
  clear args. induction n as [|n IH]; intros args; cbn [unrolled]; [apply realizes_diverge|].
  apply realizes_apply. apply realizes_bind_params; [apply linked_cons; [exact IH | exact SE]|]. intros e e' He.
  apply realizes_body; assumption.
Qed.

Ltac no_rule := try lazymatch goal with |- NativeUnrRealize.realizes _ _ _ _ undefined _ => apply realizes_undefined end.
Ltac piece :=
  match goal with
  | IH : evaluates ?e |- NativeUnrRealize.realizes _ _ _ _ (NativeCxxSemantics.eval _ _ _ _ _ _ ?sc ?env ?e) _ => apply IH; assumption
  | IH : expression ?e |- NativeUnrRealize.realizes _ _ _ _ (NativeCxxSemantics.eval _ _ _ _ _ _ ?sc ?env ?e) _ => apply (proj1 IH); assumption
  | |- NativeUnrRealize.realizes _ _ _ _ (take_arm _ _ _ _) _ => apply realizes_take_arm
  | |- NativeUnrRealize.realizes _ _ _ _ (then_ _ _) _ => apply realizes_then
  | |- NativeUnrRealize.realizes _ _ _ _ (repeat _ _ _) _ => apply realizes_repeat
  end.
Ltac pieces := repeat (cbv beta iota zeta; first [assumption | solve [eauto 2 with realizing] | piece | realize_step]).
Ltac begin_expression :=
  let C := fresh "C" in let SE := fresh "SE" in intros C sc env ls SE; cbn [plain_expr] in C; split_plain.
Ltac begin_statement :=
  let C := fresh "C" in let SE := fresh "SE" in let K := fresh "K" in
  intros C sc kind current env ls k k' SE K; cbn [plain_stmt plain_init plain_expr plain_condition] in C; split_plain.

Lemma visit_realized : forall es sc env ls, Forall expression es -> forallb (plain_expr most) es = true -> linked env ls ->
  realizes (visit_call N global layout evaluator T call sc env es) (match es with
    | a :: fs => L.sequel (eval' sc ls a) (fun x => Text.visit_instances (map (Text.instance N sc ls) fs) x)
    | [] => L.fault Library end).
Proof.
  intros es sc env ls He C SE. unfold visit_call. destruct es as [|a fs]; no_rule.
  apply Forall_cons_iff in He as [Ha He]. cbn [forallb] in C. split_plain. apply realizes_sequel; [apply Ha; assumption|]. intros x.
  apply realizes_visit. clear Ha C0. revert C1. induction He as [|f fs Hf He IH]; intros C; [constructor|].
  cbn [forallb] in C. split_plain. specialize (IH C1).
  destruct f as [| | | | | | | | | | | | | | | | | | | |cs ps r b| |]; cbn [instances map]; (constructor; [|exact IH]);
    try (intros ?; apply realizes_undefined).
  destruct Hf as [_ [Hb _]]. cbn [body_of] in Hb. cbn [plain_expr] in C0. cbn [Text.instance]. unfold Text.lambda_result.
  change (match r with Some t => kind_of N sc t | None => Some (ByValue RAny) end) with (result_of N sc r).
  destruct (result_of N sc r) as [rk|]; intros p; [|apply realizes_undefined].
  apply realizes_closure; assumption.
Qed.
Lemma merge_realized : forall es sc env ls, Forall expression es -> forallb (plain_expr most) es = true -> linked env ls ->
  realizes (merge_call N global layout evaluator T call sc env es) (match es with
    | [a; b; o; ELambda _ ps _ body] =>
        L.sequel (eval' sc ls a) (fun x => L.sequel (eval' sc ls b) (fun y => L.sequel (eval' sc ls o) (fun z =>
          L.merge (fun p q => L.sequel (Text.apply (Lambda false sc (ByValue (RInt KBool)) ps body ls) [RLoc p; RLoc q])
            (fun r => Text.truth (casts T) r)) x y z)))
    | _ => L.fault Library end).
Proof.
  intros es sc env ls He C SE. unfold merge_call. destruct es as [|a [|b [|o [|[] [|e es]]]]]; no_rule.
  apply Forall_cons_iff in He as [Ha He]. apply Forall_cons_iff in He as [Hb He]. apply Forall_cons_iff in He as [Ho He].
  apply Forall_inv in He. destruct He as [_ [Hl _]]. cbn [body_of] in Hl. cbn [forallb plain_expr] in C. split_plain.
  apply realizes_sequel; [apply (proj1 Ha); assumption|]. intros x. apply realizes_sequel; [apply (proj1 Hb); assumption|]. intros y.
  apply realizes_sequel; [apply (proj1 Ho); assumption|]. intros z.
  apply (realizes_merge platform_ evaluator alike). intros p q. apply realizes_sequel; [apply realizes_closure; assumption | eauto with realizing].
Qed.
Lemma call_realized : forall f es, expression f -> Forall expression es -> evaluates (ECall f es).
Proof.
  intros f es [Hf [_ Ff]] He. begin_expression.
  assert (Args : forall (k : list rv -> exec rv) k', (forall rs, realizes (k rs) (k' rs)) ->
    realizes (operands evaluator false (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval sc env e)) es) k)
      (L.operands false (Text.roles_in (Text.drops_self ls) (Text.rests N global layout T sc ls) (eval' sc ls) es) k')).
  { intros k k' K. apply realizes_operands; [exact (roles_realized es sc env ls (all_expressions _ He) C2 SE) | apply roles_short; assumption | exact K]. }
  assert (Units : forall code modes, forall (k : list rv -> exec rv) k', (forall rs, realizes (k rs) (k' rs)) ->
    realizes (argument_units evaluator layout modes (roles_in (drops_self env) (fun e => operand_of N global T sc env e (eval sc env e)) es) k)
      (Text.parameter_units layout Mk code modes (Text.roles_in (Text.drops_self ls) (Text.rests N global layout T sc ls) (eval' sc ls) es) k')).
  { intros code modes k k' K. apply corresponding_units; [exact (roles_realized es sc env ls (all_expressions _ He) C2 SE) | apply roles_short; assumption | exact K]. }
  assert (Kept : filter (fun e => negb (Text.drops_self ls e)) es =
                 filter (fun e => negb (drops_self env e)) es)
    by (apply filter_ext_in; intros e _; rewrite (linked_drops _ _ e SE); reflexivity).
  destruct f as [| | | | | |x targs|o m|o m| | | | | | | | | | | | |i|o through c i]; try exact (realizes_undefined _ _ _ _ _ _).
  - rewrite eval_call. cbn [Text.eval]. look_up SE; no_rule; [apply Args; assumption|].
    destruct (String.eqb x "std::visit"); [apply visit_realized; assumption|].
    destruct (String.eqb x "std::ranges::merge"); [apply merge_realized; assumption|].
    destruct (is_library x && negb (String.eqb x "std::string")).
    { apply realizes_type_arguments; [exact SE|]. intros us. apply Args. eauto with realizing. }
    destruct (resolved N sc (TyName x targs)); no_rule. apply Args; intros rs; pieces.
  - rewrite eval_method. cbn [Text.eval]. apply realizes_sequel; [apply Ff; assumption|]. intros r.
    destruct (Text.object_class Mk sc ls o); apply Args; eauto with realizing.
  - rewrite eval_arrow_method. apply realizes_sequel; [apply Ff; assumption|].
    intros r. apply realizes_sequel; [eauto with realizing|]. intros q. apply Args. eauto with realizing.
  - rewrite eval_function, <- Kept. apply (Units (Text.conversion_code Mk sc ls i es) (modes_for (param_kinds T) i (filter (fun e => negb (Text.drops_self ls e)) es))).
    intros rs. apply calls.
  - rewrite eval_member_function, <- Kept. apply realizes_sequel; [apply Ff; assumption|]. intros r.
    destruct through; [apply realizes_sequel; [eauto with realizing|]; intros q|];
      apply (Units None (modes_for (param_kinds T) i (filter (fun e => negb (Text.drops_self ls e)) es))); eauto with realizing.
Qed.

Lemma declaration_realized : forall t x i, initializer i -> executes (SDecl t x i).
Proof.
  intros t x i [Hi Ii]. begin_statement. rewrite exec_declaration.
  assert (Plain : realizes (plain_declaration N global layout evaluator T call sc env k t x i)
    (if is_reference t then match i with
       | IEq e => L.sequel (eval' sc ls e) (fun r => Text.declare N layout Mk sc t x r ls k') | _ => L.fault Construct end
     else match local_type N sc (Text.declared ls) t with
       | None => L.fault Construct
       | Some u => L.sequel (init_value' sc ls u i) (fun v =>
           Text.with_object T Mk (Text.constructed_class Mk t i) u v
             (fun p => k' ((x, LObj (declared_type N global T sc (Text.declared ls) u i) p) :: ls))) end)).
  { unfold plain_declaration. destruct (is_reference t).
    - destruct i; no_rule. cbn [plain_init] in C. apply realizes_sequel; [apply (proj1 Ii); assumption|].
      intros r. apply realizes_declare; assumption.
    - rewrite (linked_local_type sc _ _ t SE). destruct (local_type N sc env t) as [u|]; [|apply realizes_undefined].
      apply realizes_sequel; [apply Hi; assumption|]. intros v. apply realizes_with_object. intros p. apply K.
      rewrite (linked_declared_type sc _ _ u i SE). apply linked_cons; [split; reflexivity | exact SE]. }
  destruct i as [|e|es|es]; [exact Plain | | exact Plain | exact Plain].
  destruct e as [| | | | | | | | | | | | | | | | | | | |cs ps r body| |]; try exact Plain. clear Plain.
  destruct Ii as [_ [Hb _]]. cbn [body_of] in Hb. cbn [plain_init plain_expr] in C.
  unfold lambda_declaration. cbn [Text.exec_stmt]. unfold Text.lambda_result.
  change (match r with Some t => kind_of N sc t | None => Some (ByValue RAny) end) with (result_of N sc r).
  destruct (result_of N sc r) as [rk|]; [|apply realizes_undefined].
  assert (Run : forall ps, linked ((x, BFun (closure sc rk ps body env)) :: env) ((x, LFun (Lambda false sc rk ps body ls)) :: ls)).
  { intros qs. apply linked_cons; [|exact SE]. intros args. apply realizes_closure; assumption. }
  destruct ps as [|[u y] qs]; [apply K, Run|]. destruct (String.eqb y "self"); [|apply K, Run].
  apply K, linked_cons; [|exact SE]. intros args. apply realizes_recursive; assumption.
Qed.

Lemma range_realized : forall t xs e a, expression e -> executes a -> executes (SForRange t xs e a).
Proof.
  intros t xs e a [He [_ Ie]] Ha. begin_statement. rewrite exec_range. apply realizes_then; [|apply K, SE].
  set (body := element_body N global layout evaluator T call sc env kind current t xs a).
  set (body' := fun p => match xs with
    | [x] => Text.declare N layout Mk sc t x (RLoc p) ls (fun ls => exec_stmt' sc kind current ls a (fun _ => L.done CNext))
    | _ => Text.declare_names layout sc t xs (RLoc p) ls (fun ls => exec_stmt' sc kind current ls a (fun _ => L.done CNext)) end).
  assert (B : forall p, realizes (body p) (body' p)).
  { assert (Ka : continues (fun env => exec_stmt sc kind current env a (fun _ => ret CNext)) (fun ls => exec_stmt' sc kind current ls a (fun _ => L.done CNext)))
      by (intros ? ? ?; apply realizes_inner; assumption).
    intros p. unfold body, body', element_body. destruct xs as [|x [|y xs]]; [| apply realizes_declare; assumption |]; apply realizes_declare_names; assumption. }
  assert (O : forall r, realizes (ps <- elements r ; for_each ps body) (L.sequel (L.elements r) (fun ps => L.for_each ps body')))
    by (intros r; apply realizes_sequel; [eauto with realizing | intros ps; apply realizes_for_each, B]).
  assert (Forwards : realizes (forwards N global layout evaluator T call sc env e body) (L.sequel (eval' sc ls e) (fun r => Text.range_from Mk sc e r body'))).
  { apply realizes_sequel; [apply He; assumption|]. intros r. apply (realizes_range_from sc e r body body' B). unfold range_over, Text.range_over.
    destruct r as [v|p|p]; [destruct v|..]; cbv beta iota zeta;
      lazymatch goal with |- NativeUnrRealize.realizes _ _ _ _ (with_cell _ _) _ => apply realizes_cell; intros ? | _ => idtac end; apply O. }
  destruct e as [| | | | | | | | | |f es| | | | | | | | | | | |]; try exact Forwards. destruct f; try exact Forwards.
  destruct es as [|e [|e' es]]; try exact Forwards. cbn [on_reversed]. destruct (String.eqb _ "std::views::reverse"); [|exact Forwards].
  apply Forall_inv in Ie. cbn [plain_expr forallb] in C0. split_plain.
  apply realizes_sequel; [apply Ie; assumption|]. intros r. apply realizes_sequel; [eauto with realizing|]. intros ps. apply realizes_for_each, B.
Qed.
Lemma switch_realized : forall e gs, expression e -> Forall (fun g => executes (snd g)) gs -> executes (SSwitch e gs).
Proof.
  intros e gs [He _] Hg. begin_statement. rewrite exec_switch.
  apply realizes_sequel; [apply He; assumption|]. intros r. apply realizes_sequel; [eauto with realizing|]. intros v.
  apply realizes_then; [|apply K, SE]. apply realizes_switch. clear C0. unfold same_groups.
  induction Hg as [|[ls0 a] gs Ha Hg IH]; [constructor|]. cbn [forallb snd switch_groups Text.switch_groups] in *. split_plain.
  constructor; [|apply IH; assumption]. split; [reflexivity|]. apply realizes_inner; assumption.
Qed.
Lemma try_realized : forall a hs, executes a -> Forall (fun h => executes (snd h)) hs -> executes (STry a hs).
Proof.
  intros a hs Ha Hh. begin_statement. rewrite exec_try. apply realizes_then; [|apply K, SE].
  apply realizes_catching; [apply realizes_inner; assumption|]. intros ex. clear C0.
  induction Hh as [|[t h] hs Hs Hh IH]; [exact I|]. cbn [forallb snd handler Text.handler] in *. split_plain.
  destruct (catches t ex); [|apply IH; assumption]. apply realizes_inner; assumption.
Qed.
Lemma return_realized : forall o, held expression o -> executes (SReturn o).
Proof.
  intros [e|] H; begin_statement; [|apply realizes_ret]. destruct H as [He _]. rewrite exec_return.
  assert (Plain : realizes (r <- eval sc env e ; finish layout evaluator kind r) (L.sequel (eval' sc ls e) (fun r => Text.finish layout kind r)))
    by (apply realizes_sequel; [apply He; assumption | eauto with realizing]).
  destruct e; try exact Plain. destruct kind; [|exact Plain]. cbn [Text.exec_stmt]. look_up SE; try exact Plain.
  apply realizes_sequel; [eauto with realizing|]. intros v. apply realizes_sequel; [eauto with realizing | realize].
Qed.
Lemma throw_realized : forall o, executes (SThrow o).
Proof.
  intros [e|]; begin_statement; [|discriminate].
  destruct e as [| | | | | | | | | | |c es| | | | | | | | | | |]; try exact (realizes_undefined _ _ _ _ _ _).
  destruct c; try exact (realizes_undefined _ _ _ _ _ _). destruct es; [|exact (realizes_undefined _ _ _ _ _ _)].
  apply realizes_throw. cbn [plain_stmt] in C. apply negb_true_iff in C. exact C.
Qed.
Lemma using_realized : forall x t, executes (SUsing x t).
Proof.
  intros x t. begin_statement.
  change (realizes
    (match declared_like t with Some y => match assoc y env with Some (BObj _ p) | Some (BRef _ p) => k ((x, BTypeOf p) :: env) | _ => undefined end
     | None => match resolved N sc t with Some u => k ((x, BType u) :: env) | None => undefined end end)
    (match declared_like t with Some y => match assoc y ls with Some (LObj _ p) | Some (LRef _ p) => k' ((x, LTypeOf p) :: ls) | _ => L.fault Control end
     | None => match resolved N sc t with Some u => k' ((x, LType u) :: ls) | None => L.fault Control end end)).
  destruct (declared_like t) as [y|]; [look_up SE; no_rule | destruct (resolved N sc t); no_rule]; apply K, linked_cons;
    first [reflexivity | exact SE].
Qed.
Lemma conditional_realized : forall c a b, expression c -> expression a -> expression b -> evaluates (ECond c a b).
Proof.
  intros c a b [Hc _] [Ha _] [Hb _]. begin_expression. rewrite eval_conditional. cbn [Text.eval]. cbv zeta.
  rewrite !(linked_arm_type sc _ _ _ _ SE), !(linked_category sc _ _ _ SE).
  apply realizes_sequel; [apply Hc; assumption|]. intros r. apply realizes_sequel; [eauto with realizing|].
  intros []; apply realizes_take_arm; [apply Ha | apply Hb]; assumption.
Qed.
Lemma binary_realized : forall o a b, expression a -> expression b -> evaluates (EBin o a b).
Proof.
  intros o a b Ha Hb. begin_expression. rewrite eval_binary. cbv zeta.
  assert (Sa : same_operand (operand_of N global T sc env a (eval sc env a)) (Text.operand_of a (Text.rests N global layout T sc ls a) (eval' sc ls a)))
    by (apply operand_realized, (proj1 Ha); assumption).
  assert (Sb : same_operand (operand_of N global T sc env b (eval sc env b)) (Text.operand_of b (Text.rests N global layout T sc ls b) (eval' sc ls b)))
    by (apply operand_realized, (proj1 Hb); assumption).
  assert (Free : forall e, keeps e = true -> spent (operand_of N global T sc env e (eval sc env e)) = [])
    by (intros e H; unfold keeps in H; cbn [operand_of spent]; destruct (moved_names e); [reflexivity | discriminate]).
  assert (In : realizes (r <- eval sc env a ; x <- read r ; r <- eval sc env b ; y <- read r ; v <- binary evaluator o x y ; ret (RVal v))
    (L.sequel (eval' sc ls a) (fun r => L.sequel (L.read r) (fun x => L.sequel (eval' sc ls b) (fun r => L.sequel (L.read r) (fun y =>
       L.sequel (L.binary o x y) (fun v => L.done (RVal v)))))))) by pieces.
  assert (Un : match o with BLogAnd | BLogOr | BShl | BShr => true | _ => keeps a && keeps b end = true ->
    match o with BLogAnd | BLogOr | BShl | BShr => True | _ =>
    realizes (if interfere [operand_of N global T sc env a (eval sc env a); operand_of N global T sc env b (eval sc env b)]
        then operands evaluator false (map (operator_operand (calls_only T env a b)) [operand_of N global T sc env a (eval sc env a); operand_of N global T sc env b (eval sc env b)])
          (fun rs => match rs with [r; q] => x <- read r ; y <- read q ; v <- binary evaluator o x y ; ret (RVal v) | _ => undefined end)
        else r <- eval sc env a ; x <- read r ; r <- eval sc env b ; y <- read r ; v <- binary evaluator o x y ; ret (RVal v))
      (if L.interfere [Text.operand_of a (Text.rests N global layout T sc ls a) (eval' sc ls a); Text.operand_of b (Text.rests N global layout T sc ls b) (eval' sc ls b)]
        then L.operands false (map (L.operator_operand (calls_only T (Text.declared ls) a b)) [Text.operand_of a (Text.rests N global layout T sc ls a) (eval' sc ls a); Text.operand_of b (Text.rests N global layout T sc ls b) (eval' sc ls b)])
          (fun rs => match rs with
             | [r; q] => L.sequel (L.read r) (fun x => L.sequel (L.read q) (fun y => L.sequel (L.binary o x y) (fun v => L.done (RVal v))))
             | _ => L.fault Control end)
        else L.sequel (eval' sc ls a) (fun r => L.sequel (L.read r) (fun x => L.sequel (eval' sc ls b) (fun r => L.sequel (L.read r) (fun y =>
          L.sequel (L.binary o x y) (fun v => L.done (RVal v))))))) end).
  { assert (Mode : calls_only T (Text.declared ls) a b = calls_only T env a b).
    { eapply same_operator_mode. exact (linked_declared _ _ SE). }
    rewrite Mode. intros H. assert (Both : same_operands [operand_of N global T sc env a (eval sc env a); operand_of N global T sc env b (eval sc env b)]
        [Text.operand_of a (Text.rests N global layout T sc ls a) (eval' sc ls a); Text.operand_of b (Text.rests N global layout T sc ls b) (eval' sc ls b)]) by (constructor; [exact Sa | constructor; [exact Sb | constructor]]).
    destruct o; try exact I; apply andb_prop in H as [Ka Kb]; rewrite <- (same_interfere _ _ Both); (destruct (interfere _); [|exact In]);
      (apply realizes_operands; [constructor; [apply realizes_operator; [exact Sa | exact (Free a Ka)] |
         constructor; [apply realizes_operator; [exact Sb | exact (Free b Kb)] | constructor]] | cbn [map List.length]; exact two | realize]). }
  destruct o; try exact (Un ltac:(assumption)); cbn [Text.eval]; pieces.
Qed.

(* A part's clauses that its own form does not need. *)
Ltac simple_form := split; [begin_expression | split; [exact I | exact I]].
Lemma syntax_realized : (forall e, expression e) /\ (forall s, executes s) /\ (forall i, initializer i) /\ (forall c, condition_ c).
Proof.
  apply syntax_induction.
  - intros z s. simple_form. apply realizes_sequel; [eauto with realizing | realize].
  - intros b. simple_form. apply realizes_ret.
  - intros s. simple_form. apply realizes_sequel; [apply (realizes_acquire platform_ evaluator alike) | intros _; apply realizes_ret].
  - intros z. simple_form. apply realizes_ret.
  - simple_form. apply realizes_ret.
  - simple_form. cbn [Text.eval]. rewrite (linked_this _ _ SE).
    change (realizes (match this_place env with Some p => ret (RVal (VPtr (Some p))) | None => undefined end)
      (match this_place env with Some p => L.done (RVal (VPtr (Some p))) | None => L.fault Access end)). realize.
  - intros x ts. simple_form. rewrite eval_name. cbn [Text.eval].
    destruct (String.eqb x "std::is_same_v"); [|apply realizes_variable; exact SE].
    destruct ts as [|[a [|u us]| | | | | | | | ] [|b [|c ts]]]; no_rule. look_up SE; no_rule. destruct (resolved N sc b); no_rule. realize.
  - intros a f [Ha _]. split; [begin_expression; rewrite eval_member; cbn [Text.eval]; pieces | split; [exact I | exact Ha]].
  - intros a f [Ha _]. split; [begin_expression; rewrite eval_arrow; cbn [Text.eval]; pieces | split; [exact I | exact Ha]].
  - intros a b Ha Hb. simple_form. rewrite eval_index. cbn [Text.eval].
    apply realizes_sequel; [apply (proj1 Ha); assumption|]. intros r. apply realizes_sequel; [apply (proj1 Hb); assumption|]. intros j.
    destruct (Text.object_class Mk sc ls a); eauto with realizing.
  - intros f es Hf He. split; [exact (call_realized f es Hf He) | split; [exact I | exact (all_expressions es He)]].
  - intros t es He. simple_form. rewrite eval_braced. cbn [Text.eval]. destruct (resolved N sc t); [|apply realizes_undefined].
    apply realizes_operands; [exact (roles_realized es sc env ls (all_expressions _ He) C0 SE) | apply roles_short; assumption | intros rs; pieces].
  - intros es He. simple_form. rewrite eval_list. cbn [Text.eval]. apply realizes_sequel; [|realize].
    apply realizes_argument_list. exact (all_evaluate _ sc env ls (all_expressions _ He) C SE).
  - intros o a Ha. simple_form. rewrite eval_unary. destruct o; cbn [Text.eval]; pieces.
  - intros o a b Ha Hb. split; [exact (binary_realized o a b Ha Hb) | split; exact I].
  - intros a b Ha Hb. simple_form. rewrite eval_assign. cbn [Text.eval]. pieces.
  - intros o a b Ha Hb. simple_form. rewrite eval_compound. cbn [Text.eval]. pieces.
  - intros c a b Hc Ha Hb. split; [exact (conditional_realized c a b Hc Ha Hb) | split; exact I].
  - intros t a Ha. simple_form. rewrite eval_cast. cbn [Text.eval]. pieces.
  - intros a Ha. simple_form. apply realizes_undefined.
  - intros cs ps r b Hb. split; [begin_expression; apply realizes_undefined | split; [exact Hb | exact I]].
  - intros i. simple_form. apply realizes_undefined.
  - intros a t c i [Ha _]. split; [begin_expression; apply realizes_undefined | split; [exact I | exact Ha]].
  - begin_statement. apply K, SE.
  - intros a b Ha Hb. begin_statement. apply Ha; [assumption | assumption |]. intros e e' He. apply Hb; assumption.
  - intros a Ha. begin_statement. apply realizes_then; [apply realizes_inner; assumption | apply K, SE].
  - intros e He. begin_statement. apply realizes_sequel; [apply He; assumption | intros _; apply K, SE].
  - exact declaration_realized.
  - intros t xs e He. begin_statement. apply realizes_sequel; [apply He; assumption | intros r; apply realizes_declare_names; assumption].
  - exact using_realized.
  - begin_statement. apply K, SE.
  - exact return_realized.
  - intros es He. begin_statement. rewrite exec_return_list. cbn [Text.exec_stmt]. destruct kind; [|apply realizes_undefined].
    apply realizes_sequel; [|realize]. apply realizes_argument_list. exact (all_evaluate _ sc env ls (all_expressions _ He) C SE).
  - intros b f c s s' Hf [Hc _] Hs Hs'. begin_statement. rewrite exec_if. apply realizes_then; [|apply K, SE].
    apply Hf; [assumption | assumption |]. intros e e' He. apply Hc; [assumption | exact He |].
    intros i i' [] Hi; apply realizes_inner; assumption.
  - intros [e|t x e] s [Hc Ic] Hs; begin_statement.
    + rewrite exec_while. apply realizes_then; [|apply K, SE]. apply realizes_repeat;
        [apply realizes_sequel; [apply Ic; assumption | eauto with realizing] | apply realizes_inner; assumption | apply realizes_ret].
    + rewrite exec_while_declaring. apply realizes_then; [|apply K, SE]. apply realizes_repeat; [apply realizes_ret | | apply realizes_ret].
      apply Hc; [assumption | exact SE |]. intros i i' [] Hi; [apply realizes_inner; assumption | apply realizes_ret].
  - intros f c e s Hf [Hc _] [He _] Hs. begin_statement. rewrite exec_for. apply realizes_then; [|apply K, SE].
    apply Hf; [assumption | assumption |]. intros i i' Hi. apply realizes_repeat.
    + apply realizes_sequel; [apply Hc; assumption | eauto with realizing].
    + apply realizes_inner; assumption.
    + apply realizes_sequel; [apply He; assumption | intros _; apply realizes_ret].
  - exact range_realized.
  - exact switch_realized.
  - begin_statement. apply realizes_ret.
  - begin_statement. apply realizes_ret.
  - intros o _. exact (throw_realized o).
  - exact try_realized.
  - split; [|exact I]. intros C sc env ls t SE.
    change (realizes (if aggregate T t 0 then of_option (fresh layout 8 t) else undefined)
      (if aggregate T t 0 then L.given Construct (fresh layout 8 t) else L.fault Construct)).
    destruct (aggregate T t 0); realize.
  - intros e He. split; [|exact He]. intros C sc env ls t SE. apply realizes_sequel; [apply He; assumption | eauto with realizing].
  - intros es He. split; [|exact (all_expressions es He)]. intros C sc env ls t SE. cbn [plain_init] in C. split_plain.
    apply (realizes_operands value); [exact (initial_roles_realized es sc env ls (all_expressions _ He) C0 SE) | apply initial_roles_short; assumption | eauto with realizing].
  - intros es He. split; [|exact I]. intros C sc env ls t SE. cbn [plain_init] in C. split_plain.
    apply (realizes_operands value); [exact (initial_roles_realized es sc env ls (all_expressions _ He) C0 SE) | apply initial_roles_short; assumption | eauto with realizing].
  - intros e [He _]. split; [|exact He]. intros C sc env ls k k' SE K.
    apply realizes_sequel; [apply He; assumption|]. intros r. apply realizes_sequel; [eauto with realizing | intros b; apply K, SE].
  - intros t x e [He _]. split; [|exact I]. intros C sc env ls k k' SE K.
    rewrite test_declaration. apply realizes_sequel; [apply He; assumption|]. intros r. apply realizes_declare; [exact SE|]. intros i i' Hi.
    pose proof Hi as Hj. destruct Hj as [|[y b] [y' b'] i i' [E B] Hj]; [apply realizes_undefined|]. cbn [fst snd] in E, B. subst y'.
    destruct b, b'; cbn [matched] in B; try contradiction; try apply realizes_undefined; destruct B as [_ <-];
      (apply realizes_sequel; [eauto with realizing | intros b; apply K, Hi]).
Qed.

(* Whole functions. *)
Lemma evaluation_realized : forall e sc env ls, plain_expr most e = true -> linked env ls -> realizes (eval sc env e) (eval' sc ls e).
Proof. intros e sc env ls C SE. exact (proj1 (proj1 syntax_realized e) C sc env ls SE). Qed.
Lemma initialization_realized : forall i sc env ls t, plain_init most i = true -> linked env ls ->
  realizes (init_value sc env t i) (init_value' sc ls t i).
Proof. intros i sc env ls t C SE. exact (proj1 (proj1 (proj2 (proj2 syntax_realized)) i) C sc env ls t SE). Qed.
Lemma execution_realized : forall s, executes s.
Proof. exact (proj1 (proj2 syntax_realized)). Qed.

Lemma realizes_complete : forall A sc f args (k : list rv -> exec A) k', forallb (plain_default most) (fn_defaults f) = true ->
  (forall rs, realizes (k rs) (k' rs)) ->
  realizes (complete N global layout evaluator T call sc f args k) (Text.complete N global layout T Mk sc f args k').
Proof.
  intros A sc f args k k' C. unfold complete, Text.complete. revert args k k'.
  induction (fn_defaults f) as [|d ds IH]; intros [|a args] k k' K.
  - apply K.
  - apply realizes_undefined.
  - cbn [forallb] in C. split_plain. destruct d as [e|]; [|apply realizes_undefined].
    apply realizes_sequel; [apply evaluation_realized; [assumption | constructor]|]. intros r.
    apply (IH ltac:(assumption) [] (fun rs => k (r :: rs)) (fun rs => k' (r :: rs))). intros rs. apply K.
  - cbn [forallb] in C. split_plain. destruct d; apply (IH ltac:(assumption) args (fun rs => k (a :: rs)) (fun rs => k' (a :: rs))); intros rs; apply K.
Qed.
Lemma plain_member : forall inits x i, forallb (fun i => plain_init most (snd i)) inits = true -> assoc x inits = Some i -> plain_init most i = true.
Proof.
  intros inits x i C. induction inits as [|[y j] inits IH]; cbn [assoc forallb snd] in *; [discriminate|]. split_plain.
  destruct (String.eqb _ _); intros E; [injection E as <-; assumption | apply IH; assumption].
Qed.
Lemma realizes_init_members : forall sc env ls this inits fields, linked env ls ->
  forallb (fun i => plain_init most (snd i)) inits = true -> forallb (fun x => plain_init most (fld_init x)) fields = true ->
  realizes (init_members N global layout evaluator T call sc env this inits fields) (Text.init_members N global layout T Mk sc ls this inits fields).
Proof.
  intros sc env ls this inits fields SE Ci. induction fields as [|f fields IH]; intros Cf; cbn [init_members Text.init_members]; [apply realizes_ret|].
  cbn [forallb] in Cf. split_plain.
  destruct (intern N (fld_name f)); [|apply realizes_undefined]. destruct (resolved N sc (fld_type f)); [|apply realizes_undefined].
  apply realizes_sequel; [|intros v; apply realizes_sequel; [eauto with realizing | intros _; apply IH; assumption]].
  destruct (assoc (fld_name f) inits) as [i|] eqn:A; [|apply initialization_realized; [assumption | constructor]].
  pose proof (plain_member _ _ _ Ci A) as P. destruct (is_reference (fld_type f)); [|apply initialization_realized; [exact P | exact SE]].
  destruct i as [| |es|]; try apply realizes_undefined. destruct es as [|e [|e' es]]; try apply realizes_undefined.
  cbn [plain_init forallb] in P. split_plain. apply realizes_sequel; [apply evaluation_realized; assumption | realize].
Qed.

(* Every entry of a function is the function: the code of an entry names the
   parameters at which a conversion is called (realizes_bind_entry). *)
Theorem realizes_run_function : forall code f args, plain_function most N f = true ->
  realizes (run_function N global layout evaluator T call f args) (Text.run_function N global layout T Mk code f args).
Proof.
  intros code f args C. unfold plain_function in C. split_plain. unfold run_function, Text.run_function. cbv zeta.
  destruct (fn_body f) as [body|].
  2: { destruct (fn_noexcept f); try apply realizes_quiet;
       repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; realize. }
  destruct (kind_of N (scope_of f) (fn_return f)) as [kind|]; [|apply realizes_undefined].
  assert (Run : forall env ls args, linked env ls -> realizes
    (complete N global layout evaluator T call (scope_of f) f args (fun args => bind_params N layout evaluator (scope_of f) (fn_params f) args env (fun env =>
       c <- exec_stmt (scope_of f) kind None env body (fun _ => ret CNext) ; returned kind c)))
    (Text.complete N global layout T Mk (scope_of f) f args (fun args => Text.bind_entry N layout Mk (scope_of f) code 0 (fn_params f) args ls
       (Text.body_in N global layout T Mk (scope_of f) kind body)))).
  { intros env ls bs SE. apply realizes_complete; [assumption|]. intros rs. apply realizes_bind_entry; [exact SE|]. intros e e' He.
    apply realizes_body; [apply execution_realized | assumption | exact He]. }
  assert (This : forall p, linked [("this"%string, BRef RAny p)] [("this"%string, LRef RAny p)]) by (intros p; apply linked_cons; [split; reflexivity | constructor]).
  assert (All : forall (m : exec rv) p, realizes m p -> realizes (if fn_noexcept f then quiet m else m) (if fn_noexcept f then L.quiet p else p))
    by (intros m p M; destruct (fn_noexcept f); [apply realizes_quiet, M | exact M]).
  apply All. destruct (_ || _); [apply Run; constructor|]. destruct (String.eqb (fn_name f) _).
  - destruct (intern N (fn_class f)); [|apply realizes_undefined]. apply realizes_complete; [assumption|]. intros rs. apply realizes_cell. intros this.
    apply realizes_bind_params; [apply This|]. intros e e' He. apply realizes_sequel; [apply realizes_init_members; assumption|]. intros _.
    apply realizes_sequel; [apply realizes_inner; [apply execution_realized | assumption | exact He]|]. intros c.
    apply realizes_sequel; [eauto with realizing | realize].
  - destruct args as [|this args]; [apply realizes_undefined|]. apply realizes_located. intros p. apply Run, This.
Qed.

End Program.

(* The pure-literal shortcut agrees with preparation, including the cell
   introduced by declaration, for every integer kind and every continuation. *)
Theorem machine_literal_unit : forall N global layout T Mk sc env z suf k code still,
  let e := EInt z suf in
  let a := Text.operand_of e still (Text.eval N global layout T Mk sc env e) in
  L.act (Text.machine_unit layout code a (NativeCxxUnits.ByValue (RInt k))) =
    match literal_value z suf with
    | None => L.fault Integer
    | Some _ => L.done (RVal (VInt k (convert k z)))
    end.
Proof.
  intros N global layout T Mk sc env z suf k code still e a.
  unfold a, e. cbn [Text.machine_unit L.act Text.operand_of Text.eval].
  destruct (literal_value z suf) as [v|] eqn:V; [|reflexivity].
  destruct (argument_integer _ _ _ V) as [l ->]. reflexivity.
Qed.

Theorem machine_literal_declaration : forall N layout Mk A sc code t x env k z suf u v,
  resolved N sc t = Some (RInt u) -> is_reference t = false ->
  literal_value z suf = Some v ->
  @Text.declare_handed N layout Mk A sc code t x (RVal v) env k =
    @Text.declare_handed N layout Mk A sc code t x (RVal (VInt u (convert u z))) env k.
Proof.
  intros * R F V. destruct (argument_integer _ _ _ V) as [l ->].
  assert (I : forall j z, L.into layout (RInt u) (RVal (VInt j z)) = L.done (VInt u (convert u z)))
    by (intros; reflexivity).
  destruct code; cbn [Text.declare_handed]; unfold Text.declare;
    rewrite R, F, !I, NativeCxxUnits.convert_idem; reflexivity.
Qed.

(* A completed value, including the temporary for a list supplied to a
   reference, is installed at entry without a second copy, move or conversion.
   The continuation can observe the cell and the single Begin that opened it. *)
Lemma parameter_ready : forall layout u v, NativeCxxUnitRules.settled layout u v ->
  L.initialize layout u v = L.done v /\ L.into layout u (RVal v) = L.done v.
Proof.
  intros layout u v [N C].
  assert (I : L.initialize layout u v = L.given Construct (coerce layout conversion_depth u v)).
  { destruct u; destruct v; try reflexivity; exfalso; eapply N; reflexivity. }
  assert (J : L.into layout u (RVal v) = L.initialize layout u v) by (destruct u; reflexivity).
  rewrite J, I, C. split; reflexivity.
Qed.

Theorem completed_parameter : forall N layout E Mk A sc code t u x r v d s s' env ls k k',
  resolved N sc t = Some u ->
  NativeCxxUnits.settle E layout (NativeCxxUnits.ByValue u) r d s = Some (Returned s' (RVal v)) ->
  (forall n a, @declare N layout E A sc t x (RVal v) env k n a =
     with_cell v (fun p => k ((x, if is_reference t then BRef u p else BObj u p) :: env)) n a) /\
  @Text.declare_handed N layout Mk A sc code t x (RVal v) ls k' =
    L.with_cell v (fun p => k' ((x, if is_reference t then LRef u p else LObj u p) :: ls)).
Proof.
  intros N layout E Mk A sc code t u x r v d s s' env ls k k' T Done.
  unfold NativeCxxUnits.settle, chain in Done.
  destruct (into E layout u r d s) as [[a w|a ex| |]|] eqn:R; try discriminate Done.
  unfold ret in Done. injection Done as _ V. subst w.
  pose proof (NativeCxxUnitRules.into_settled _ _ _ _ _ _ _ _ R) as Ok.
  destruct (parameter_ready _ _ _ Ok) as [Init Into].
  assert (D : @Text.declare_handed N layout Mk A sc code t x (RVal v) ls k' =
              @Text.declare N layout Mk A sc t x (RVal v) ls k') by (destruct code; reflexivity).
  rewrite D. unfold declare, Text.declare. rewrite T. destruct (is_reference t).
  - split.
    + intros n b. cbn [bind_reference]. unfold chain. rewrite (NativeCxxUnitRules.settled_initialize _ _ _ _ Ok). reflexivity.
    + destruct (Marks.named_class (Marks.mk_classes Mk) t);
        cbn [Text.bind_present L.bind_reference]; rewrite Init; reflexivity.
  - assert (H : u = RSpan -> forall j : rv -> exec A, spanned (RVal v) j = j (RVal v)).
    { intros -> j. destruct v; try reflexivity. destruct Ok as [_ C]. discriminate C. }
    assert (Lh : u = RSpan -> forall j : rv -> L.prog A, L.spanned (RVal v) j = j (RVal v)).
    { intros -> j. destruct v; try reflexivity. destruct Ok as [_ C]. discriminate C. }
    split.
    + intros n b.
      assert (I : into E layout u (RVal v) n b = Some (Returned b v)).
      { rewrite NativeCxxUnitRules.into_value. exact (NativeCxxUnitRules.settled_initialize _ _ _ _ Ok n b). }
      destruct u; try (unfold chain; rewrite I; reflexivity).
      rewrite (H eq_refl). unfold chain. rewrite I. reflexivity.
    + destruct u; try (rewrite Into; reflexivity).
      rewrite (Lh eq_refl), Into. reflexivity.
Qed.
