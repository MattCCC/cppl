(* The integer reference outputs in types.cpp and the stores issued by
   compound assignment cannot overwrite a pointer. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeKernelProgram
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferOrigins NativeUnrBufferDirect NativeUnrBufferDestinations.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource NativeCxxOperands.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).

Definition assignments_of f :=
  filter (fun e => match e with EAssign _ _ => true | _ => false end) (function_expressions f).

Definition division op := EBin op (EId "low_numerator" []) (EId "low_denominator" []).
Definition prefix_bits := EBin BShl (EId "rest" []) (EInt 1 SufNone).
Definition next_bit := EBin BAnd (EBin BShr (EId "numerator" []) (EId "bit" [])) (EInt 1 SufNone).
Definition division_writes :=
  [EAssign (EId "quotient" []) (division BDiv); EAssign (EId "rest" []) (division BRem);
   EAssign (EId "quotient" []) (EInt 0 SufNone); EAssign (EId "rest" []) (EInt 0 SufNone);
   EAssign (EId "rest" []) (EBin BOr prefix_bits next_bit)].

Lemma outputs : forall f, kernel_function 497 = Some f -> assignments_of f = division_writes.
Proof.
  intros f Found. assert (C : option_map assignments_of (kernel_function 497) = Some division_writes)
    by (vm_compute; reflexivity).
  rewrite Found in C. now injection C.
Qed.

Theorem by_reference : forall i f x b t, kernel_function i = Some f ->
  In (EAssign (EId x []) b) (function_expressions f) ->
  In (x,t) (function_binders f) -> is_reference t = true ->
  only_outputs i x /\ In (EAssign (EId x []) b) division_writes.
Proof.
  intros * Found Site Binder Ref.
  pose proof (binder_ref _ _ _ _ (simple_site _ _ _ _ Found Site) _ Binder Ref) as Name.
  split; [exact Name|]. destruct Name as [-> _]. rewrite <- (outputs _ Found).
  apply filter_In. now split.
Qed.

(* These are all possible results of binary, including string addition
   and three-way comparison. Neither the old nor the adapted value can
   be a pointer when this conversion succeeds. *)
Definition binary_value v := match v with VInt _ _ | VStr _ | VOrder _ => True | _ => False end.
Lemma nonpointer : forall layout old v w, binary_value v -> adapt layout old v = Some w ->
  forall q, old <> VPtr q /\ w <> VPtr q.
Proof.
  intros layout old v w Good Put q. destruct v; try contradiction Good.
  all: split; [intro Eq; subst old; discriminate|].
  all: intro Eq; subst w; destruct old; cbn [adapt] in Put; try discriminate.
  all: generalize dependent conversion_depth; intros [|fuel] Put; try discriminate.
  all: try match type of Put with
    | coerce _ _ (if ?b then _ else _) _ = _ => destruct b; discriminate
    end.
  all: cbn [coerce] in Put; match type of Put with
    | option_map _ ?o = _ => destruct o; discriminate
    end.
Qed.

(* Inspect the numeric portion of the expression up to its own store.
   A Peek must observe the old value immediately before that store.
   The continuation is left completely unrestricted. *)
Definition converted p ret old c :=
  exists x w, binary_value x /\ adapt kernel_layout old x = Some w /\
    c = Write (negb (is_scalar w)) p w ret.

Fixpoint before_store (p : place) (ret c : command) {struct c} : Prop :=
  match c with
  | Load _ h => forall v, before_store p ret (h v)
  | Peek a h => forall old, before_store p ret (h old) \/ (a = p /\ converted p ret old (h old))
  | Choose h | Arrange h => forall n, before_store p ret (h n)
  | Remember h => forall M, before_store p ret (h M)
  | Unchanged _ next | Acquire _ next => before_store p ret next
  | Stuck _ => True
  | _ => False
  end.

Definition issued p ret M c := exists old, fetch M p = Some old /\ converted p ret old c.

Lemma prepare_next : forall i sigma c K s r e tau d J u p ret,
  stepping i r (sigma,Running c K s) = Some (e,(tau,Running d J u)) ->
  before_store p ret c -> J = K /\ memory u = memory s /\
    (before_store p ret d \/ issued p ret (memory u) d).
Proof.
  intros * Step Before. unfold stepping,pace in Step.
  cbn [NativeUnrMachine.step fst snd] in Step.
  destruct c; cbn [before_store] in Before; try contradiction Before; cbn [perform] in Step.
  - destruct (fetch _ _) as [v|]; [|discriminate]. destruct v; try discriminate.
    all: injection Step as <- <- <- <- <-; exact (conj eq_refl (conj eq_refl (or_introl (Before _)))).
  - destruct (fetch _ _) as [v|] eqn:Read; [|discriminate]. injection Step as <- <- <- <- <-.
    split; [reflexivity|]. split; [reflexivity|].
    destruct (Before v) as [Ready|[Eq Conv]]; [now left|right].
    subst p. exists v. exact (conj Read Conv).
  - destruct (serve _ _ _ _); [discriminate|]. injection Step as <- <- <- <- <-.
    exact (conj eq_refl (conj eq_refl (or_introl Before))).
  - injection Step as <- <- <- <- <-. exact (conj eq_refl (conj eq_refl (or_introl (Before _)))).
  - injection Step as <- <- <- <- <-. exact (conj eq_refl (conj eq_refl (or_introl (Before _)))).
  - injection Step as <- <- <- <- <-. exact (conj eq_refl (conj eq_refl (or_introl (Before _)))).
  - destruct (NativeCxxOperands.heap_same _ _); [|discriminate]. injection Step as <- <- <- <- <-.
    exact (conj eq_refl (conj eq_refl (or_introl Before))).
  - discriminate.
Qed.

Theorem write_output : forall p ret M b dest w next,
  before_store p ret (Write b dest w next) \/ issued p ret M (Write b dest w next) ->
  dest = p /\ next = ret /\ (forall q, w <> VPtr q) /\
  (forall g q, lookup (root dest) M <> Some (Cell g (VPtr q))).
Proof.
  intros * [No|(old & Read & x & y & Kind & Adapt & Eq)]; [exact (False_rect _ No)|].
  injection Eq as _ D E F. subst dest w next. split; [reflexivity|]. split; [reflexivity|].
  split; [intro q; exact (proj2 (nonpointer _ _ _ _ Kind Adapt q))|].
  intros g q Look. unfold fetch in Read. rewrite Look in Read.
  destruct (current _ _); [|discriminate].
  destruct (NativeCxxValue.path p) as [|st tail]; [|destruct st; discriminate].
  injection Read as <-. exact (proj1 (nonpointer _ _ _ _ Kind Adapt q) eq_refl).
Qed.

(* Exclude the edge into a pointer overwrite, even if the alleged
   destination were an interior projection or its generation nonzero. *)
Theorem excludes_pointer : forall i G sigma c K s H tau J u p ret a g q b dest w next,
  before_store p ret c ->
  advances i (G,(sigma,Running c K s)) (H,(tau,Running (Write b dest w next) J u)) ->
  root dest = a -> lookup a (memory u) = Some (Cell g (VPtr q)) -> False.
Proof.
  intros * Before [_ (r & e & Edge)] <- Look.
  destruct (prepare_next _ _ _ _ _ _ _ _ _ _ _ _ _ Edge Before) as [_ [_ Got]].
  exact (proj2 (proj2 (proj2 (write_output _ _ _ _ _ _ _ Got))) g q Look).
Qed.

Lemma converted_store : forall p k x, binary_value x ->
  before_store p (k (RLoc p)) (L.store_converted kernel_layout p x (fun _ => k (RLoc p))).
Proof.
  intros * Kind. unfold L.store_converted,L.sequel,L.peek. intro old.
  unfold L.given. destruct (adapt _ _ _) as [w|] eqn:Ok; [right|left; exact I].
  split; [reflexivity|]. exists x,w. now repeat split.
Qed.

Lemma before_read : forall p ret r k,
  (forall v, before_store p ret (k v)) -> before_store p ret (L.read r k).
Proof. intros p ret [] k Next; [apply Next|exact Next|exact Next]. Qed.

Lemma integer_result : forall p ret o k,
  (forall v, binary_value v -> before_store p ret (k v)) -> before_store p ret (L.integer o k).
Proof. intros p ret [[t z]|] k Next; [apply Next|]; exact I. Qed.

Lemma equality_result : forall p ret x y k,
  (forall b, before_store p ret (k b)) -> before_store p ret (L.equality x y k).
Proof.
  intros * Next. unfold L.equality,L.same_pointer.
  repeat lazymatch goal with
    | |- before_store _ _ (L.given _ ?o _) => destruct o; [apply Next|exact I]
    | |- before_store _ _ (L.sequel _ _ _) => unfold L.sequel,L.peek,L.done; cbn [before_store]; intros; left; intros; left
    | |- before_store _ _ (L.done _ _) => apply Next
    | |- before_store _ _ (L.fault _ _) => exact I
    | |- before_store _ _ (match ?v with _ => _ end _) => destruct v
    | |- before_store _ _ (k _) => apply Next
    end.
Qed.

Lemma binary_result : forall p ret op x y k,
  (forall v, binary_value v -> before_store p ret (k v)) -> before_store p ret (L.binary op x y k).
Proof.
  intros * Next. destruct op; cbn [L.binary].
  all: repeat lazymatch goal with
    | |- before_store _ _ (L.fault _ _) => exact I
    | |- before_store _ _ (L.done _ _) => apply Next; exact I
    | |- before_store _ _ (L.integer _ _) => apply integer_result; exact Next
    | |- before_store _ _ (L.order_int _ _ _ _ _) => unfold L.order_int
    | |- before_store _ _ (L.sequel (L.acquire _) _ _) => apply Next; exact I
    | |- before_store _ _ (L.sequel (L.equality _ _) _ _) =>
        unfold L.sequel; apply equality_result; intro; apply Next; exact I
    | |- before_store _ _ (match ?v with _ => _ end _) => destruct v
    end.
Qed.

(* This includes the increment and decrement expansions and does not
   require a separate enumeration of the used compound operators. *)
Theorem compound : forall op p r k,
  before_store p (k (RLoc p)) (L.compound kernel_layout op p r k).
Proof.
  intros *. unfold L.compound,L.sequel. apply before_read. intros y x.
  apply binary_result. intros z Kind. apply converted_store. exact Kind.
Qed.

Definition compound_rhs e p r k :=
  match e with
  | EOpAssign op _ _ => L.compound kernel_layout op p r k
  | EUn UPreInc _ => L.compound kernel_layout BAdd p (RVal (VInt (KI 32) 1)) k
  | EUn UPreDec _ => L.compound kernel_layout BSub p (RVal (VInt (KI 32) 1)) k
  | _ => Stuck Access
  end.

Theorem after_operand : forall sc env e a x slot p k,
  destination e = Some a -> named_slot a = Some (x,slot) -> binding_at env x p ->
  (forall b, e <> EAssign a b) ->
  let q := selected p slot in
  (forall r, before_store q (k (RLoc q)) (compound_rhs e q r k)) /\
  evaluate sc env e k =
    match e with
    | EOpAssign _ _ b => evaluate sc env b (fun r => compound_rhs e q r k)
    | _ => compound_rhs e q (RVal VUnit) k
    end.
Proof.
  intros * Dest Name Binding NotAssign q. rewrite (eval_assignment _ _ _ _ _ _ _ Dest Name Binding).
  destruct e; try discriminate Dest.
  - destruct u; try discriminate Dest; split; [intro; apply compound|reflexivity|intro; apply compound|reflexivity].
  - injection Dest as ->. exfalso. apply (NotAssign e2). reflexivity.
  - split; [intro; apply compound|reflexivity].
Qed.

Lemma variable_read : forall p ret sc env x k,
  (forall r, before_store p ret (k r)) ->
  before_store p ret (Text.variable_named kernel_names kernel_global kernel_tables sc env x k).
Proof.
  intros * Next. unfold Text.variable_named.
  destruct (assoc x env) as [l|]; [destruct l; first [apply Next|exact I]|].
  destruct (existsb _ _).
  - destruct (Text.this_place env), (intern kernel_names x); try exact I.
    destruct (member_of _ _); [|apply Next]. intro v. left. destruct v; apply Next.
  - destruct (enumerator _ _ _); [apply Next|].
    destruct (scoped_lookup _ _ _); [apply Next|exact I].
Qed.

Definition computed p ret (m : L.prog rv) :=
  forall k, (forall x, binary_value x -> before_store p ret (k (RVal x))) ->
    before_store p ret (m k).

Definition ordered_binary sc env op a b : L.prog rv := fun k =>
  evaluate sc env a (fun u => L.read u (fun x =>
    evaluate sc env b (fun v => L.read v (fun y =>
      L.binary op x y (fun z => k (RVal z)))))).

Lemma names : forall p ret sc env op x y,
  String.eqb x "std::is_same_v" = false -> String.eqb y "std::is_same_v" = false ->
  computed p ret (ordered_binary sc env op (EId x []) (EId y [])).
Proof.
  intros * X Y k Next. unfold ordered_binary. cbn [Text.eval]. rewrite X,Y.
  apply variable_read. intro u. apply before_read. intro a.
  apply variable_read. intro v. apply before_read. intro b.
  apply binary_result. exact Next.
Qed.

Lemma prefix_result : forall p ret sc env, computed p ret (evaluate sc env prefix_bits).
Proof.
  intros * k Next.
  change (before_store p ret (Text.variable_named kernel_names kernel_global kernel_tables sc env "rest"
    (fun u => L.read u (fun x => L.binary BShl x (VInt (KI 32) 1) (fun z => k (RVal z)))))).
  apply variable_read. intro u. apply before_read. intro v.
  apply binary_result. exact Next.
Qed.

Lemma next_result : forall p ret sc env, computed p ret (evaluate sc env next_bit).
Proof.
  intros * k Next.
  change (before_store p ret (ordered_binary sc env BShr (EId "numerator" []) (EId "bit" [])
    (fun u => L.read u (fun x => L.binary BAnd x (VInt (KI 32) 1) (fun z => k (RVal z)))))).
  apply (names p ret sc env BShr "numerator" "bit" eq_refl eq_refl). intros v _.
  apply binary_result. exact Next.
Qed.

Lemma assign_result : forall p k v, binary_value v ->
  before_store p (k (RLoc p)) (L.assign_from kernel_layout p (RVal v) k).
Proof. intros * Good. destruct v; try contradiction Good; apply converted_store; exact I. Qed.

Definition protected_operand sc env e := L.Operand NativeCxxOperands.Action false false
  (fun h => Remember (fun M => evaluate sc env e (fun v => Unchanged M (h v)))).
Definition joined args : L.prog rv :=
  match args with
  | [u;v] => fun k => L.read u (fun x => L.read v (fun y => L.binary BOr x y (fun z => k (RVal z))))
  | _ => L.fault Control
  end.

(* Both halves of | are actions. The source asks for the order and
   checks for unsequenced changes around each one. *)
Lemma joined_result : forall p ret sc env,
  computed p ret (evaluate sc env (EBin BOr prefix_bits next_bit)).
Proof.
  intros * k Next.
  change (before_store p ret (Choose (fun n => L.in_any_order n
    [protected_operand sc env prefix_bits;protected_operand sc env next_bit] joined k))).
  intro n. assert (Order : n mod 2 = 0 \/ n mod 2 = 1).
  { pose proof (Nat.mod_upper_bound n 2 ltac:(discriminate)) as Bound. lia. }
  unfold L.in_any_order. cbn [List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out]; rewrite Nat.mod_1_r.
  - intro M. apply (prefix_result p ret sc env). intros a _ N.
    apply (next_result p ret sc env). intros b _. apply binary_result. exact Next.
  - intro M. apply (next_result p ret sc env). intros b _ N.
    apply (prefix_result p ret sc env). intros a _. apply binary_result. exact Next.
Qed.

Lemma rhs_result : forall p ret sc env x b, In (EAssign (EId x []) b) division_writes ->
  computed p ret (evaluate sc env b).
Proof.
  intros * [A|[A|[A|[A|[A|[]]]]]]; injection A as <- <-.
  - exact (names p ret sc env BDiv "low_numerator" "low_denominator" eq_refl eq_refl).
  - exact (names p ret sc env BRem "low_numerator" "low_denominator" eq_refl eq_refl).
  - intros k Next. exact (Next (VInt (KI 32) 0) I).
  - intros k Next. exact (Next (VInt (KI 32) 0) I).
  - apply joined_result.
Qed.

Theorem reference_store : forall i f x b t env p k, kernel_function i = Some f ->
  In (EAssign (EId x []) b) (function_expressions f) ->
  In (x,t) (function_binders f) -> is_reference t = true ->
  binding_at env x p ->
  before_store p (k (RLoc p)) (evaluate (scope_of f) env (EAssign (EId x []) b) k).
Proof.
  intros * Found Site Binder Ref Bound.
  destruct (by_reference _ _ _ _ _ Found Site Binder Ref) as [[_ Name] Rhs].
  assert (Slot : named_slot (EId x []) = Some (x,None)) by (destruct Name as [->| ->]; reflexivity).
  rewrite (eval_assignment _ _ (EAssign (EId x []) b) _ _ _ _ eq_refl Slot Bound).
  unfold assignment_at,L.sequel. apply (rhs_result p _ _ _ _ _ Rhs).
  intros v Kind. exact (assign_result p k _ Kind).
Qed.

(* Consume the whole-address result of NativeUnrBufferDestinations.
   Only non-reference binders remain outside the numeric argument. *)
Theorem direct_cases : forall i f a b env p, kernel_function i = Some f ->
  In (EAssign a b) (function_expressions f) -> direct_address f i env a p -> O.whole p ->
  exists x, a = EId x [] /\ binding_at env x p /\
    ((forall t, In (x,t) (function_binders f) -> is_reference t = false) \/
     (only_outputs i x /\ forall k, before_store p (k (RLoc p))
       (evaluate (scope_of f) env (EAssign a b) k))).
Proof.
  intros * Found Site Address Whole. destruct (Address Whole) as (x & -> & Bound & Names).
  exists x. split; [reflexivity|]. split; [exact Bound|].
  destruct (existsb (fun pair => String.eqb x (fst pair) && is_reference (snd pair))
    (function_binders f)) eqn:Has.
  - right. apply existsb_exists in Has. destruct Has as ([y t] & InB & Both).
    cbn [fst snd] in Both. apply andb_prop in Both as [Equal Ref].
    apply String.eqb_eq in Equal. subst y. split; [exact (Names _ InB Ref)|].
    intro k. exact (reference_store _ _ _ _ _ _ _ _ Found Site InB Ref Bound).
  - left. intros t InB. destruct (is_reference t) eqn:Ref; [|reflexivity]. exfalso.
    apply Bool.not_true_iff_false in Has. apply Has. apply existsb_exists.
    exists (x,t). split; [exact InB|]. cbn [fst snd]. now rewrite String.eqb_refl,Ref.
Qed.
