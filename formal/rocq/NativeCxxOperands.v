(* Operands whose order of evaluation C++ leaves open ([intro.execution]/10,
   [expr.call]/8): the arguments of a call and the operands of most operators
   are evaluated one after the other, in an order the implementation chooses
   anew every time. What a program computes may depend on it, and so may what
   it throws: the operand that throws first is any of them.

   Where no operand is moved from, the machine evaluates them one after the
   other in the order the platform chooses: any of them first, then any of
   those left (in_any_order). Every order is the choice of some platform
   (NativeCxxOrder.each_order_chosen), so a statement about all platforms is one
   about all orders. What an argument does to the store stays, and the ones
   evaluated after it find it ([expr.call]/8). The operands of a built-in
   operator are unsequenced ([intro.execution]/10). An operand that acts must
   leave the store as it found it, except where operator_operand separates
   the effects of function executions ([intro.execution]/12).

   Where an operand is moved from, and in a braced list, whose order is fixed,
   the machine evaluates from left to right, and the platform may have any
   other operand tried before: alone, from the store the expression starts in.
   If it throws, the expression throws what it threw. If it returns, the
   evaluation goes on as if it had not been tried.

   On normal return, watched compares the store before and after evaluation,
   ignoring the objects named in std::move and std::forward. A trial removes
   the objects spent by the other operands before evaluating this one.
   An exception interrupts the trial and carries its own state.

   The rules in NativeCxxOrder prove properties of both. Coverage of every
   order of a group with a moved operand remains a separate obligation. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine.
Import ListNotations.
Local Open Scope exec_scope.

(* ------------------------------------------------------------------------ *)
(* Whether two stores are the same.                                          *)

Section Same.
Variables (A : Type) (same : A -> A -> bool).
Fixpoint list_same (xs ys : list A) : bool :=
  match xs, ys with [], [] => true | x :: xs, y :: ys => same x y && list_same xs ys | _, _ => false end.
Definition option_same (x y : option A) : bool := match x, y with Some x, Some y => same x y | None, None => true | _, _ => false end.
Hypothesis same_iff : forall x y, same x y = true <-> x = y.
Lemma list_same_iff : forall xs ys, list_same xs ys = true <-> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys]; cbn [list_same]; try (split; congruence).
  rewrite andb_true_iff, same_iff, IH. split; [intros [-> ->]; reflexivity | intros H; injection H; auto].
Qed.
Lemma option_same_iff : forall x y, option_same x y = true <-> x = y.
Proof. intros [x|] [y|]; cbn [option_same]; try (split; congruence). rewrite same_iff. split; congruence. Qed.
End Same.

Definition kind_same (a b : ikind) : bool := ikind_eqb a b.
Lemma kind_same_iff : forall a b, kind_same a b = true <-> a = b.
Proof.
  intros [| |x|x|] [| |y|y|]; unfold kind_same; cbn [ikind_eqb]; try (split; congruence);
    rewrite Z.eqb_eq; split; congruence.
Qed.
Definition step_same (a b : step) : bool :=
  match a, b with
  | PField f, PField g => Pos.eqb f g
  | PAlt i, PAlt j | PIdx i, PIdx j | PRow i, PRow j => Nat.eqb i j
  | PSome, PSome | PError, PError | POwn, POwn | PNull, PNull => true
  | _, _ => false
  end.
Lemma step_same_iff : forall a b, step_same a b = true <-> a = b.
Proof.
  intros [] []; cbn [step_same]; try (split; congruence); rewrite ?Pos.eqb_eq, ?Nat.eqb_eq; split; congruence.
Qed.
Definition place_same (a b : place) : bool :=
  Nat.eqb (root a) (root b) && option_same _ Nat.eqb (version a) (version b) && list_same _ step_same (path a) (path b).
Lemma place_same_iff : forall a b, place_same a b = true <-> a = b.
Proof.
  intros [r v p] [r' v' p']. unfold place_same. cbn [root version path].
  rewrite !andb_true_iff, Nat.eqb_eq, (option_same_iff _ _ Nat.eqb_eq), (list_same_iff _ _ step_same_iff).
  split; [intros [[-> ->] ->]; reflexivity | intros H; injection H; auto].
Qed.

Fixpoint type_same (a b : rty) : bool :=
  match a, b with
  | RInt k, RInt l => kind_same k l
  | REnum x, REnum y | RClass x, RClass y => Pos.eqb x y
  | RStr, RStr | RPtr, RPtr | RSpan, RSpan | RShared, RShared | ROrder, ROrder | RUnit, RUnit | RAny, RAny => true
  | RPair a c, RPair b d | RExp a c, RExp b d => type_same a b && type_same c d
  | RVec a, RVec b | ROpt a, ROpt b | RUniq a, RUniq b => type_same a b
  | RMap o a c, RMap q b d => option_same _ Pos.eqb o q && (type_same a b && type_same c d)
  | RVariant xs, RVariant ys => list_same _ type_same xs ys
  | _, _ => false
  end.
Lemma type_same_iff : forall a b, type_same a b = true <-> a = b.
Proof.
  fix self 1. intros [k|e| |c|a c|a|a|a c|ts|o a c| | |a| | | |] [k'|e'| |c'|a' c'|a'|a'|a' c'|ts'|o' a' c'| | |a'| | | |];
    cbn [type_same]; try (split; congruence);
    rewrite ?andb_true_iff, ?kind_same_iff, ?Pos.eqb_eq, ?(option_same_iff _ _ Pos.eqb_eq), ?self; try (split; [intuition congruence | intros H; injection H; auto]).
  assert (L : list_same _ type_same ts ts' = true <-> ts = ts').
  { revert ts'. induction ts as [|t ts IH]; intros [|t' ts']; cbn [list_same]; try (split; congruence).
    rewrite andb_true_iff, self, IH. split; [intros [-> ->]; reflexivity | intros H; injection H; auto]. }
  rewrite L. split; congruence.
Qed.

Fixpoint value_same (a b : value) : bool :=
  match a, b with
  | VInt k x, VInt l y => kind_same k l && Z.eqb x y
  | VEnum e x, VEnum f y => Pos.eqb e f && Z.eqb x y
  | VStr s, VStr t => String.eqb s t
  | VObj c fs, VObj d gs => Pos.eqb c d &&
      (fix fields (fs gs : list (sym * value)) : bool := match fs, gs with
       | [], [] => true | (f, v) :: fs, (g, w) :: gs => Pos.eqb f g && (value_same v w && fields fs gs) | _, _ => false end) fs gs
  | VVec t xs, VVec u ys => type_same t u && list_same _ value_same xs ys
  | VOpt t x, VOpt u y => type_same t u && option_same _ value_same x y
  | VExp t e g v, VExp u f h w => type_same t u && type_same e f && Bool.eqb g h && value_same v w
  | VUnexpected v, VUnexpected w => value_same v w
  | VAlt i v, VAlt j w => Nat.eqb i j && value_same v w
  | VUniq x, VUniq y => option_same _ value_same x y
  | VShared x, VShared y => option_same _ Nat.eqb x y
  | VMap o k v rs, VMap q l w ss => option_same _ Pos.eqb o q && type_same k l && type_same v w &&
      (fix rows (rs ss : list (value * value)) : bool := match rs, ss with
       | [], [] => true | (a, b) :: rs, (c, d) :: ss => value_same a c && (value_same b d && rows rs ss) | _, _ => false end) rs ss
  | VPtr x, VPtr y => option_same _ place_same x y
  | VRef p, VRef q => place_same p q
  | VSpan p f c, VSpan q g d => place_same p q && Nat.eqb f g && Nat.eqb c d
  | VIter p i, VIter q j => place_same p q && Nat.eqb i j
  | VOrder c, VOrder d => match c, d with Lt, Lt | Eq, Eq | Gt, Gt => true | _, _ => false end
  | VInit xs, VInit ys => list_same _ value_same xs ys
  | VUnit, VUnit | VMoved, VMoved => true
  | VUninit k, VUninit l => kind_same k l
  | _, _ => false
  end.
Lemma value_same_iff : forall a b, value_same a b = true <-> a = b.
Proof.
  fix self 1.
  assert (L : forall xs ys, list_same _ value_same xs ys = true <-> xs = ys).
  { induction xs as [|x xs IH]; intros [|y ys]; cbn [list_same]; try (split; congruence).
    rewrite andb_true_iff, self, IH. split; [intros [-> ->]; reflexivity | intros H; injection H; auto]. }
  assert (O : forall x y, option_same _ value_same x y = true <-> x = y).
  { intros [x|] [y|]; cbn [option_same]; try (split; congruence). rewrite self. split; congruence. }
  assert (F : forall fs gs, (fix fields (fs gs : list (sym * value)) : bool := match fs, gs with
       | [], [] => true | (f, v) :: fs, (g, w) :: gs => Pos.eqb f g && (value_same v w && fields fs gs) | _, _ => false end) fs gs = true <-> fs = gs).
  { induction fs as [|[f v] fs IH]; intros [|[g w] gs]; try (split; congruence).
    rewrite !andb_true_iff, Pos.eqb_eq, self, IH. split; [intros [-> [-> ->]]; reflexivity | intros H; injection H; auto]. }
  assert (R : forall rs ss, (fix rows (rs ss : list (value * value)) : bool := match rs, ss with
       | [], [] => true | (a, b) :: rs, (c, d) :: ss => value_same a c && (value_same b d && rows rs ss) | _, _ => false end) rs ss = true <-> rs = ss).
  { induction rs as [|[a b] rs IH]; intros [|[c d] ss]; try (split; congruence).
    rewrite !andb_true_iff, !self, IH. split; [intros [-> [-> ->]]; reflexivity | intros H; injection H; auto]. }
  intros a b. destruct a, b; cbn [value_same]; try (split; congruence);
    rewrite ?andb_true_iff, ?kind_same_iff, ?type_same_iff, ?Pos.eqb_eq, ?Z.eqb_eq, ?Nat.eqb_eq, ?String.eqb_eq, ?Bool.eqb_true_iff,
      ?place_same_iff, ?(option_same_iff _ _ Nat.eqb_eq), ?(option_same_iff _ _ Pos.eqb_eq), ?(option_same_iff _ _ place_same_iff),
      ?L, ?O, ?self;
    try (rewrite F); try (rewrite R); try (split; [intuition congruence | intros H; injection H; intuition auto]).
  destruct c, c0; split; congruence.
Qed.

Definition cell_same (a b : nat * cell) : bool :=
  Nat.eqb (fst a) (fst b) && Nat.eqb (generation (snd a)) (generation (snd b)) && value_same (contents (snd a)) (contents (snd b)).
Lemma cell_same_iff : forall a b, cell_same a b = true <-> a = b.
Proof.
  intros [a [g v]] [b [h w]]. unfold cell_same. cbn [fst snd generation contents].
  rewrite !andb_true_iff, !Nat.eqb_eq, value_same_iff. split; [intros [[-> ->] ->]; reflexivity | intros H; injection H; auto].
Qed.
Definition heap_same : list (nat * cell) -> list (nat * cell) -> bool := list_same _ cell_same.
Theorem heap_same_iff : forall M N, heap_same M N = true <-> M = N.
Proof. exact (list_same_iff _ _ cell_same_iff). Qed.

(* ------------------------------------------------------------------------ *)
(* Trying an operand.                                                       *)

(* What an operand is to the others: nothing, where it has to do with no object,
   one that only names an object, or one that may do anything. *)
Inductive role : Type := Constant | Name | Action.
(* An operand, with the names of the objects it may move from. *)
Record operand : Type := Operand { kind : role ; act : exec rv ; spent : list (exec rv) }.

(* An object none of whose parts was moved from. *)
Definition whole_value (v : value) : bool := match copying v with CopyMoved => false | _ => true end.
Definition whole_at (M : list (nat * cell)) (p : place) : bool :=
  match fetch M p with Some v => whole_value v | None => false end.
(* What an operand gave does not stand for an object that is moved from. *)
Definition readable (M : list (nat * cell)) (r : rv) : bool :=
  match r with
  | RLoc p | RMove p | RVal (VSpan p _ _) | RVal (VRef p) => whole_at M p
  | RVal v => whole_value v
  end.

Fixpoint places_named (ms : list (exec rv)) : exec (list place) :=
  match ms with
  | [] => ret []
  | m :: ms => r <- m ; match r with RLoc p | RMove p => ps <- places_named ms ; ret (p :: ps) | RVal _ => undefined end
  end%list.
(* The store without the objects at ps. *)
Fixpoint without (ps : list place) (M : list (nat * cell)) : option (list (nat * cell)) :=
  match ps with
  | [] => Some M
  | p :: ps => match assign false M p VMoved with Some N => without ps N | None => None end
  end%list.
Definition take_away (ps : list place) : exec unit := fun _ s =>
  Some match without ps (memory s) with Some N => Returned (State N (next s)) tt | None => Undefined end.
(* Every object but those at ps is as it was in M. *)
Definition steady (ps : list place) (M : list (nat * cell)) : exec unit := fun _ s =>
  Some match without ps M, without ps (memory s) with
       | Some N, Some N' => if heap_same N' N then Returned s tt else Undefined
       | _, _ => Undefined
       end.
Definition read_whole (r : rv) : exec unit := fun _ s =>
  Some (if readable (memory s) r then Returned s tt else Undefined).

(* An operand, checked to change no more than what it spends. *)
Definition watched (u : operand) : exec rv :=
  M <- store_now ; r <- act u ; ps <- places_named (spent u) ; steady ps M ;; ret r.
(* Operand u on its own, after what the others spend is gone. *)
Definition alone (ms : list (exec rv)) (u : operand) : exec unit :=
  match ms with
  | [] => _ <- watched u ; ret tt
  | _ => ps <- places_named ms ; take_away ps ;; r <- watched u ; read_whole r
  end%list.
(* An observable effect, such as a log append in an argument, is not
   undefined behaviour. A trial without moves runs the action in isolation.
   The proof rule still establishes [alone] with its store check. *)
Definition attempt (ms : list (exec rv)) (u : operand) : exec unit :=
  match ms, spent u with
  | [], [] => _ <- act u ; ret tt
  | _, _ => alone ms u
  end.
(* The operands from left to right; what acts is checked where they have to do
   with one another. *)
Fixpoint in_turn {A} (checked : bool) (us : list operand) (k : list rv -> exec A) : exec A :=
  match us with
  | [] => k []
  | u :: us => r <- match checked, kind u with true, Action => watched u | _, _ => act u end ;
      in_turn checked us (fun rs => k (r :: rs))
  end%list.
(* The evaluation k, or first one of the operands us alone. *)
Definition tried {A} (E : platform) (us : list (list (exec rv) * operand)) (k : exec A) : exec A := fun d s =>
  match nth_error us (turn E (next s)) with
  | Some (ms, m) =>
      match attempt ms m d s with
      | Some (Returned _ _) => k d s
      | Some (Raised t e) => Some (Raised t e)
      | Some Undefined => Some Undefined
      | Some Terminated => Some Terminated
      | None => None
      end
  | None => k d s
  end.

(* These lists are computed while a proof follows an expression, without the
   lists of the expression itself: they have their own functions. *)
Fixpoint joined {A} (xs ys : list A) : list A := match xs with [] => ys | x :: xs => x :: joined xs ys end%list.
Fixpoint all_spent (us : list operand) : list (exec rv) :=
  match us with [] => [] | u :: us => joined (spent u) (all_spent us) end%list.
(* The operands to try, with what the others spend, or only those before where
   the order is fixed. One that names an object is tried beside those that spend
   some, one that acts in any case, but for the first that acts: it is the first
   from left to right as well. *)
Fixpoint trials_after (fixed : bool) (before : list (exec rv)) (acted : bool) (us : list operand) : list (list (exec rv) * operand) :=
  match us with
  | [] => []
  | u :: us =>
      let others := joined before (if fixed then [] else all_spent us) in
      joined
        match kind u, others with
        | Constant, _ | Name, [] => []
        | Action, [] => if acted then if fixed then [] else [([], u)] else []
        | _, _ => [(others, u)]
        end
        (trials_after fixed (joined before (spent u)) (match kind u with Action => true | _ => acted end) us)
  end%list.
(* The elements of a braced list are initialized in order ([dcl.init.list]/4). *)
Definition trials (fixed : bool) (us : list operand) : list (list (exec rv) * operand) := trials_after fixed [] false us.
(* Two operands that may have to do with one another: one acts or spends, and
   there is another that is not a constant. *)
Fixpoint concerned (us : list operand) : nat :=
  match us with [] => O | u :: us => match kind u with Constant => concerned us | _ => S (concerned us) end end%list.
Fixpoint changing (us : list operand) : bool :=
  match us with [] => false | u :: us => match kind u, spent u with Action, _ | _, _ :: _ => true | _, [] => changing us end end%list.
Definition interfere (us : list operand) : bool := match concerned us with S (S _) => changing us | _ => false end.

(* A function of as many results as there are operands, applied to each. *)
Fixpoint spread {A X} (us : list X) (k : list rv -> exec A) (rs : list rv) : exec A :=
  match us, rs with
  | [], [] => k []
  | _ :: us, r :: rs => spread us (fun rs => k (r :: rs)%list) rs
  | _, _ => undefined
  end.
(* An operand of a built-in operator: one that acts is checked to leave the
   store as it found it. *)
Definition unsequenced (u : operand) : operand :=
  match kind u with Action => Operand Action (watched u) (spent u) | _ => u end.
(* A function execution is indeterminately sequenced with other evaluations
   outside it ([intro.execution]/12). When all effects are in functions, keep
   their stores. Fetch an operand's value in its chosen turn, before a later
   call can change the object it designates. Otherwise retain the check for
   unsequenced changes in the caller ([intro.execution]/10). *)
Definition operator_operand (calls : bool) (u : operand) : operand :=
  if calls then Operand (kind u) (r <- act u ; v <- read r ; ret (RVal v)) (spent u)
  else unsequenced u.
(* The i-th of xs, and the others in their order. *)
Fixpoint taken_out {X} (i : nat) (xs : list X) : option (X * list X) :=
  match xs with
  | [] => None
  | x :: xs =>
      match i with
      | O => Some (x, xs)
      | S i => match taken_out i xs with Some (y, ys) => Some (y, x :: ys) | None => None end
      end
  end%list.
(* An order of the m elements of xs: the code names one of them, and what is
   left of the code an order of the others. *)
Fixpoint ordered {X} (m code : nat) (xs : list X) : list X :=
  match m with
  | O => []
  | S m' =>
      match taken_out (code mod m) xs with
      | Some (x, rest) => x :: ordered m' (code / m) rest
      | None => []
      end
  end%list.
Fixpoint indexed {X} (i : nat) (xs : list X) : list (nat * X) :=
  match xs with [] => [] | x :: xs => (i, x) :: indexed (S i) xs end%list.
(* The operands in the order given, each result kept with its position. *)
Fixpoint each {A} (us : list (nat * operand)) (got : list (nat * rv)) (k : list (nat * rv) -> exec A) : exec A :=
  match us with
  | [] => k got
  | (i, u) :: us => r <- act u ; each us ((i, r) :: got) k
  end%list.
Fixpoint found (i : nat) (got : list (nat * rv)) : option rv :=
  match got with [] => None | (j, r) :: got => if Nat.eqb i j then Some r else found i got end%list.
(* The results at the m positions from i on. *)
Fixpoint gathered (m i : nat) (got : list (nat * rv)) : option (list rv) :=
  match m with
  | O => Some []
  | S m => match found i got, gathered m (S i) got with Some r, Some rs => Some (r :: rs) | _, _ => None end
  end%list.
Definition in_any_order {A} (code : nat) (us : list operand) (k : list rv -> exec A) : exec A :=
  each (ordered (List.length us) code (indexed 0 us)) []
    (fun got => match gathered (List.length us) 0 got with Some rs => k rs | None => undefined end).
(* The order is open where the list is not braced and nothing is moved from. *)
Definition free (fixed : bool) (us : list operand) : bool :=
  match fixed, all_spent us with false, [] => true | _, _ => false end%list.
(* Every group asks the platform at a counter of its own: a group inside its
   first operand starts one later. *)
Definition among {A} (E : platform) (fixed : bool) (us : list operand) (k : list rv -> exec A) : exec A :=
  if free fixed us
  then fun d s => in_any_order (turn E (next s)) us k d (State (memory s) (S (next s)))
  else
    let moves := match all_spent us with [] => false | _ => true end in
    tried E (trials fixed us) (in_turn moves us k).
Definition operands {A} (E : platform) (fixed : bool) (us : list operand) (k : list rv -> exec A) : exec A :=
  if interfere us then among E fixed us (spread us k) else in_turn false us k.
