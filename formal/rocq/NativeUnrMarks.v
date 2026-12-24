(* Where the text of a program meets a class whose own text a host runs.

   NativeUnrMachine keeps an object of such a class as a value of its library
   and runs the operations of the library on it. A host that runs the class's
   own text has to see where an object of the class begins, where it ends and
   where a member of it is called: NativeUnrSource makes each of these a call
   of the machine, by the number the member has among the functions of the
   program, and what that number enters is the operation of the library. What
   is read off the text for that is collected here, once for a program:

   - the members of the marked classes, each with what it is to the library
     (`role`) and which of its parameters are rvalue references;
   - the names a function declares of a marked class, as objects or as
     references, by the scope of the function;
   - the functions that take a std::span by value, for which a marked object
     handed over is converted by the callee (`variant`, `spanning`).

   A second class is one more name in `marked_classes`; a member the library
   has no operation for is one more `role`. *)
From Stdlib Require Import List String Bool Arith PArith NArith Lia.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxSemantics.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* What a member of a marked class is to the library. *)
Inductive role : Type :=
| Constructs            (* the default constructor: the cell has just begun *)
| Destroys              (* the destructor: the cell is about to end *)
| Method (m : string)   (* a member function, by its name *)
| Index                 (* operator[] *)
| Spans.                (* the conversion to a std::span over the elements *)
Definition role_eqb (a b : role) : bool :=
  match a, b with
  | Constructs, Constructs | Destroys, Destroys | Index, Index | Spans, Spans => true
  | Method m, Method n => String.eqb m n
  | _, _ => false
  end.
Lemma role_eqb_eq : forall a b, role_eqb a b = true -> a = b.
Proof.
  intros [| |m| |] [| |n| |] H; try discriminate H; try reflexivity. apply String.eqb_eq in H. now subst.
Qed.

Record mark := Mark {
  mark_class : string;
  mark_role : role;
  mark_takes : list bool        (* of each parameter: it is an rvalue reference *)
}.
Record marks := Marks {
  mk_limit : positive;                            (* above the number of every function *)
  mk_classes : list string;                       (* the marked classes *)
  mk_members : list (positive * mark);          (* their members, by number *)
  mk_objects : list (scope * string * string);    (* scope, name, class *)
  mk_spans : list (positive * list bool)          (* of each parameter of a function: a std::span by value *)
}.

Definition mark_at (M : marks) (i : positive) : option mark := table_lookup i (mk_members M).
(* The two questions NativeUnrOpaque asks of a number. *)
Definition mark_begins (M : marks) (i : positive) : bool :=
  match mark_at M i with Some mb => role_eqb (mark_role mb) Constructs | None => false end.
Definition mark_member (M : marks) (i : positive) : bool :=
  match mark_at M i with Some mb => negb (role_eqb (mark_role mb) Constructs) | None => false end.

(* ------------------------------------------------------------------------ *)
(* Which member a call names.                                                *)

(* An rvalue reference binds no lvalue ([dcl.init.ref]/5.2), and where it binds
   it is the better of two references ([over.ics.rank]/3.2.3). `forms` says of
   each argument that it is an rvalue; the result counts the rvalues bound to
   rvalue references. *)
Fixpoint binds (takes forms : list bool) : option nat :=
  match takes, forms with
  | [], [] => Some 0
  | t :: takes, f :: forms =>
      match binds takes forms with
      | Some n => if t then (if f then Some (S n) else None) else Some n
      | None => None
      end
  | _, _ => None
  end.
Definition candidate (c : string) (r : role) (forms : list bool) (x : positive * mark) : option (positive * nat) :=
  if String.eqb (mark_class (snd x)) c && role_eqb (mark_role (snd x)) r then
    match binds (mark_takes (snd x)) forms with Some n => Some (fst x, n) | None => None end
  else None.
Definition better (c : string) (r : role) (forms : list bool) (acc : option (positive * nat)) (x : positive * mark)
    : option (positive * nat) :=
  match candidate c r forms x, acc with
  | Some (i, n), Some (_, m) => if Nat.ltb m n then Some (i, n) else acc
  | Some y, None => Some y
  | None, _ => acc
  end.
(* The member of the class c in this role that the arguments choose: the first
   of those that bind the most rvalues to rvalue references. *)
Definition chosen (M : marks) (c : string) (r : role) (forms : list bool) : option positive :=
  match fold_left (better c r forms) (mk_members M) None with
  | Some (i, _) =>
      match mark_at M i with
      | Some mb => if String.eqb (mark_class mb) c && role_eqb (mark_role mb) r then Some i else None
      | None => None
      end
  | None => None
  end.
Lemma chosen_found : forall M c r forms i, chosen M c r forms = Some i ->
  exists mb, mark_at M i = Some mb /\ mark_class mb = c /\ mark_role mb = r.
Proof.
  intros M c r forms i H. unfold chosen in H. destruct (fold_left _ _ _) as [[j n]|]; [|discriminate H].
  destruct (mark_at M j) as [mb|] eqn:E; [|discriminate H].
  destruct (String.eqb (mark_class mb) c && role_eqb (mark_role mb) r) eqn:B; [|discriminate H]. injection H as <-.
  apply andb_prop in B as [C R]. exists mb. split; [exact E|]. split; [now apply String.eqb_eq | now apply role_eqb_eq].
Qed.
(* Of `const T&` and `T&&` an lvalue takes the first and an rvalue the second,
   in whichever order the class declares the two. *)
Lemma chosen_by_category : forall c m i j members, i <> j ->
  members = [(i, Mark c (Method m) [false]); (j, Mark c (Method m) [true])] \/
  members = [(j, Mark c (Method m) [true]); (i, Mark c (Method m) [false])] ->
  chosen (Marks 1 [c] members [] []) c (Method m) [false] = Some i /\
  chosen (Marks 1 [c] members [] []) c (Method m) [true] = Some j.
Proof.
  intros c m i j members D Or.
  assert (Eij : Pos.eqb i j = false) by (apply Pos.eqb_neq; exact D).
  assert (Eji : Pos.eqb j i = false) by (apply Pos.eqb_neq; intros E; apply D; symmetry; exact E).
  destruct Or as [-> | ->]; unfold chosen, mark_at, better, candidate;
    once (repeat (cbn [mk_members fold_left fst snd mark_class mark_role mark_takes binds role_eqb table_lookup Nat.ltb Nat.leb andb];
                  rewrite ?String.eqb_refl, ?Pos.eqb_refl, ?Eij, ?Eji)); split; reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The names of the objects.                                                 *)

(* The marked class a type names: of an object or of a reference to one. *)
Fixpoint named_class (cs : list string) (t : cty) : option string :=
  match t with
  | TyName n _ => if member_of n cs then Some n else None
  | TyConst t | TyRef t | TyRRef t => named_class cs t
  | _ => None
  end.
Fixpoint strings_eqb (a b : list string) : bool :=
  match a, b with
  | [], [] => true
  | x :: a, y :: b => String.eqb x y && strings_eqb a b
  | _, _ => false
  end.
Definition scope_eqb (a b : scope) : bool :=
  strings_eqb (sc_enclosing a) (sc_enclosing b) && String.eqb (sc_class a) (sc_class b)
  && String.eqb (sc_file a) (sc_file b) && strings_eqb (sc_templates a) (sc_templates b).
Fixpoint declared_in (sc : scope) (x : string) (l : list (scope * string * string)) : option string :=
  match l with
  | [] => None
  | (s, y, c) :: l => if String.eqb x y && scope_eqb sc s then Some c else declared_in sc x l
  end.
(* The marked class of which a function of this scope declares the name x. *)
Definition declared_class (M : marks) (sc : scope) (x : string) : option string := declared_in sc x (mk_objects M).

(* Every name a text binds to an object, with the type it is declared of; a
   name bound to a part of an object has none. A lambda is read with the
   function it stands in: it runs in the same scope. *)
Fixpoint expr_binders (e : expr) {struct e} : list (string * cty) :=
  let all := fix all (es : list expr) : list (string * cty) :=
    match es with [] => [] | e :: es => expr_binders e ++ all es end in
  match e with
  | EMember a _ | EArrow a _ | EUn _ a | ECast _ a | EExpand a | EMethod a _ _ _ => expr_binders a
  | EIndex a b | EBin _ a b | EAssign a b | EOpAssign _ a b => expr_binders a ++ expr_binders b
  | ECall f es => expr_binders f ++ all es
  | EBraced _ es | EList es => all es
  | ECond c a b => expr_binders c ++ expr_binders a ++ expr_binders b
  | ELambda _ ps _ body => map (fun p => (par_name p, par_type p)) ps ++ stmt_binders body
  | _ => []
  end
with stmt_binders (s : stmt) {struct s} : list (string * cty) :=
  let all := fix all (es : list expr) : list (string * cty) :=
    match es with [] => [] | e :: es => expr_binders e ++ all es end in
  let of_init (i : init) : list (string * cty) :=
    match i with INone => [] | IEq e => expr_binders e | IParen es | IBrace es => all es end in
  let of_condition (c : condition) : list (string * cty) :=
    match c with CExpr e => expr_binders e | CDecl t x e => (x, t) :: expr_binders e end in
  match s with
  | SSeq a b => stmt_binders a ++ stmt_binders b
  | SBlock a => stmt_binders a
  | SExpr e => expr_binders e
  | SDecl t x i => (x, t) :: of_init i
  | SBind _ xs e => map (fun x => (x, TyAuto)) xs ++ expr_binders e
  | SReturn (Some e) | SThrow (Some e) => expr_binders e
  | SReturnList es => all es
  | SIf _ first c a b => stmt_binders first ++ of_condition c ++ stmt_binders a ++ stmt_binders b
  | SWhile c a => of_condition c ++ stmt_binders a
  | SFor first c e a => stmt_binders first ++ expr_binders c ++ expr_binders e ++ stmt_binders a
  | SForRange t xs e a =>
      match xs with [x] => [(x, t)] | _ => map (fun x => (x, TyAuto)) xs end ++ expr_binders e ++ stmt_binders a
  | SSwitch e groups =>
      expr_binders e ++ (fix cases (gs : list (list label * stmt)) : list (string * cty) :=
        match gs with [] => [] | (_, a) :: gs => stmt_binders a ++ cases gs end) groups
  | STry a handlers =>
      stmt_binders a ++ (fix catches (hs : list (option cty * stmt)) : list (string * cty) :=
        match hs with [] => [] | (_, a) :: hs => stmt_binders a ++ catches hs end) handlers
  | _ => []
  end.
Definition init_binders (i : init) : list (string * cty) :=
  match i with
  | INone => []
  | IEq e => expr_binders e
  | IParen es | IBrace es => flat_map expr_binders es
  end.
Definition function_binders (f : func) : list (string * cty) :=
  map (fun p => (par_name p, par_type p)) (fn_params f)
  ++ flat_map (fun d => match d with Some e => expr_binders e | None => [] end) (fn_defaults f)
  ++ flat_map (fun i => init_binders (snd i)) (fn_inits f)
  ++ match fn_body f with Some body => stmt_binders body | None => [] end.

(* ------------------------------------------------------------------------ *)
(* The marks of a program.                                                   *)

Fixpoint after_prefix (p s : string) : option string :=
  match p, s with
  | EmptyString, _ => Some s
  | String a p, String b s => if Ascii.eqb a b then after_prefix p s else None
  | _, _ => None
  end.
(* A constructor that takes an argument, an assignment and a static member have
   no role: nothing of the library is called by them. *)
Definition function_role (f : func) : option role :=
  let named n := String.eqb (fn_name f) (fn_class f ++ "::" ++ n) in
  if fn_static f then None
  else if named "defaulted constructor" || named "constructor" then
    match fn_params f with [] => Some Constructs | _ => None end
  else if named "~" then Some Destroys
  else if named "operator=" then None
  else if named "operator[]" then Some Index
  else if named "operator std::span" then Some Spans
  else match after_prefix (fn_class f ++ "::") (fn_name f) with Some m => Some (Method m) | None => None end.
Definition takes_rvalue (p : param) : bool := match par_type p with TyRRef _ => true | _ => false end.
Definition program_members (cs : list string) (fs : list (positive * func)) : list (positive * mark) :=
  flat_map (fun x =>
    if member_of (fn_class (snd x)) cs then
      match function_role (snd x) with
      | Some r => [(fst x, Mark (fn_class (snd x)) r (map takes_rvalue (fn_params (snd x))))]
      | None => []
      end
    else []) fs.
Definition function_objects (cs : list string) (f : func) : list (scope * string * string) :=
  flat_map (fun b => match named_class cs (snd b) with Some c => [(scope_of f, fst b, c)] | None => [] end)
    (function_binders f).
Definition program_objects (cs : list string) (fs : list (positive * func)) : list (scope * string * string) :=
  flat_map (fun x => if member_of (fn_class (snd x)) cs then [] else function_objects cs (snd x)) fs.
Fixpoint is_span (t : cty) : bool :=
  match t with TyName n _ => String.eqb n "std::span" | TyConst t => is_span t | _ => false end.
Definition program_spans (fs : list (positive * func)) : list (positive * list bool) :=
  flat_map (fun x =>
    let bs := map (fun p => is_span (par_type p)) (fn_params (snd x)) in
    if existsb (fun b => b) bs then [(fst x, bs)] else []) fs.
Definition marks_of (cs : list string) (fs : list (positive * func)) : marks :=
  Marks (Pos.succ (fold_left (fun m x => Pos.max m (fst x)) fs 1%positive)) cs
    (program_members cs fs) (program_objects cs fs) (program_spans fs).

(* The table of the names is exact where every name a function binds has in it
   the class its own type names. *)
Definition same_class (a b : option string) : bool :=
  match a, b with
  | Some x, Some y => String.eqb x y
  | None, None => true
  | _, _ => false
  end.
Definition uniform (M : marks) (fs : list (positive * func)) : bool :=
  forallb (fun x => member_of (fn_class (snd x)) (mk_classes M) ||
    forallb (fun b => same_class (declared_class M (scope_of (snd x)) (fst b)) (named_class (mk_classes M) (snd b)))
      (function_binders (snd x))) fs.

(* The classes marked today. *)
Definition marked_classes : list string := ["FrameBuffer"].
Definition program_marks (fs : list (positive * func)) : marks := marks_of marked_classes fs.

(* ------------------------------------------------------------------------ *)
(* The entries of a function.                                                *)

(* A function that takes a std::span by value converts what it is handed
   before it binds the parameter. Handed a marked object, the conversion is a
   member of the object's class and so a call; the caller says so by the number
   it enters: i + limit * code, where the digit of the code at a position names
   the conversion that position needs, and no digit is none. The multiples of
   the limit are the number of no function. *)
Definition variant (n i : positive) (code : N) : positive :=
  match code with N0 => i | Npos c => (i + n * c)%positive end.
Definition entry_of (n e : positive) : positive * N :=
  match (Npos e mod Npos n)%N with
  | Npos r => (r, (Npos e / Npos n)%N)
  | N0 => (n, (Npos e / Npos n)%N)
  end.
Lemma entry_variant : forall n i code, (i < n)%positive -> entry_of n (variant n i code) = (i, code).
Proof.
  intros n i code L. unfold entry_of.
  assert (E : Npos (variant n i code) = (Npos n * code + Npos i)%N) by (destruct code; cbn; lia).
  assert (R : (Npos i < Npos n)%N) by lia.
  rewrite <- (N.mod_unique _ _ _ _ R E), <- (N.div_unique _ _ _ _ R E). reflexivity.
Qed.

(* The limit is read off the program, one above its highest number: every
   function and every member lies below it, and an entry other than the first
   is the number of no member. A program that grows moves the limit with it. *)
Lemma lookup_in : forall A i (l : list (positive * A)) a, table_lookup i l = Some a -> In (i, a) l.
Proof.
  intros A i l a. induction l as [|[j b] l IH]; cbn [table_lookup]; intros H; [discriminate H|].
  destruct (Pos.eqb_spec i j) as [->|]; [injection H as ->; left; reflexivity | right; exact (IH H)].
Qed.
Lemma highest_above : forall A (l : list (positive * A)) a, (a <= fold_left (fun m x => Pos.max m (fst x)) l a)%positive.
Proof. intros A l. induction l as [|x l IH]; intros a; cbn [fold_left]; [lia|]. specialize (IH (Pos.max a (fst x))). lia. Qed.
Lemma highest_in : forall A (l : list (positive * A)) a x, In x l ->
  (fst x <= fold_left (fun m x => Pos.max m (fst x)) l a)%positive.
Proof.
  intros A l. induction l as [|y l IH]; intros a x H; [destruct H|]. cbn [fold_left]. destruct H as [->|H]; [|exact (IH _ _ H)].
  pose proof (highest_above A l (Pos.max a (fst x))). lia.
Qed.
Lemma function_below : forall cs fs i f, table_lookup i fs = Some f -> (i < mk_limit (marks_of cs fs))%positive.
Proof.
  intros cs fs i f H. apply lookup_in in H. pose proof (highest_in _ fs 1%positive _ H) as L. cbn [fst] in L.
  unfold marks_of. cbn [mk_limit]. lia.
Qed.
Lemma member_listed : forall cs fs i mk, In (i, mk) (program_members cs fs) -> exists f, In (i, f) fs.
Proof.
  intros cs fs i mk H. unfold program_members in H. apply in_flat_map in H as [[j f] [In0 H]]. cbn [fst snd] in H.
  destruct (member_of (fn_class f) cs); [|destruct H]. destruct (function_role f); [|destruct H].
  destruct H as [E|[]]. injection E as -> _. exists f. exact In0.
Qed.
Lemma member_below : forall cs fs i mk, mark_at (marks_of cs fs) i = Some mk -> (i < mk_limit (marks_of cs fs))%positive.
Proof.
  intros cs fs i mk H. unfold mark_at, marks_of in H. cbn [mk_members] in H. apply lookup_in in H.
  destruct (member_listed _ _ _ _ H) as [f In0]. pose proof (highest_in _ fs 1%positive _ In0) as L. cbn [fst] in L.
  unfold marks_of. cbn [mk_limit]. lia.
Qed.
Lemma variant_unmarked : forall cs fs i c,
  mark_at (marks_of cs fs) (variant (mk_limit (marks_of cs fs)) i (Npos c)) = None.
Proof.
  intros cs fs i c. destruct (mark_at _ _) as [mk|] eqn:E; [|reflexivity]. apply member_below in E. cbn [variant] in E. nia.
Qed.
Lemma variant_no_function : forall cs fs i c, table_lookup (variant (mk_limit (marks_of cs fs)) i (Npos c)) fs = None.
Proof.
  intros cs fs i c. destruct (table_lookup _ fs) as [f|] eqn:E; [|reflexivity]. apply (function_below cs) in E.
  cbn [variant] in E. nia.
Qed.

(* The conversions to a span, in the order of the members; the digit of a class
   is the place of its conversion, counted from one. *)
Definition spanners (M : marks) : list (positive * string) :=
  flat_map (fun x => match mark_role (snd x) with Spans => [(fst x, mark_class (snd x))] | _ => [] end) (mk_members M).
Definition base (M : marks) : N := N.of_nat (S (List.length (spanners M))).
Fixpoint digit_in (c : string) (l : list (positive * string)) (d : nat) : nat :=
  match l with
  | [] => 0
  | (_, c') :: l => if String.eqb c c' then S d else digit_in c l (S d)
  end.
Definition digit_of (M : marks) (c : string) : nat := digit_in c (spanners M) 0.
Fixpoint encode (b : N) (ds : list nat) : N :=
  match ds with [] => 0%N | d :: ds => (N.of_nat d + b * encode b ds)%N end.
Fixpoint digit (b : N) (code : N) (j : nat) : nat :=
  match j with O => N.to_nat (code mod b) | S j => digit b (code / b) j end.
(* The conversion the code names at the position j. *)
Definition spanning (M : marks) (code : N) (j : nat) : option positive :=
  match digit (base M) code j with
  | O => None
  | S d =>
      match nth_error (spanners M) d with
      | Some (i, _) =>
          match mark_at M i with
          | Some mb => match mark_role mb with Spans => Some i | _ => None end
          | None => None
          end
      | None => None
      end
  end.
Lemma spanning_found : forall M code j i, spanning M code j = Some i ->
  exists mb, mark_at M i = Some mb /\ mark_role mb = Spans.
Proof.
  intros M code j i H. unfold spanning in H. destruct (digit _ _ _) as [|d]; [discriminate H|].
  destruct (nth_error _ _) as [[k c]|]; [|discriminate H]. destruct (mark_at M k) as [mb|] eqn:E; [|discriminate H].
  destruct (mark_role mb) eqn:R; try discriminate H. injection H as <-. exists mb. split; [exact E | exact R].
Qed.
Lemma spanning_none : forall M j, spanning M 0 j = None.
Proof.
  intros M j. unfold spanning. assert (D : digit (base M) 0 j = 0); [|rewrite D; reflexivity].
  induction j as [|j IH]; cbn [digit]; [rewrite N.Div0.mod_0_l; reflexivity | rewrite N.Div0.div_0_l; exact IH].
Qed.
(* The positions of a function that take a span. *)
Definition spans_of (M : marks) (i : positive) : list bool :=
  match table_lookup i (mk_spans M) with Some bs => bs | None => [] end.
