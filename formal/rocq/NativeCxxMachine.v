(* The machine of the C++ subset: a computation reads and changes the store
   and ends in one of the outcomes of NativeExecution, or in nothing when it
   went deeper than the evaluator was told to follow it, which is no C++
   outcome at all. The depth bounds the calls within calls and the turns of a
   loop; an outcome reached at one depth is the same at every larger one
   (NativeCxxDepth).

   An operation that needs storage states its needs, and the platform `refuse`
   answers: with the request it makes of the allocator, whether the allocator
   refuses that, and whether a length is more than the library allows
   (NativeCxxPlatform). One function so quantifies over every platform and over
   every pattern of allocation failure. The library operations are the ones the
   kernel uses, each stated on the value of its container; NativeCxxSemantics
   says which source expression is which operation. *)
From Stdlib Require Import ZArith List String Ascii Bool Arith Lia DecimalString DecimalZ.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform.
Import ListNotations.

Definition exec (A : Type) : Type := nat -> state -> option (outcome state A).

Definition ret {A} (a : A) : exec A := fun _ s => Some (Returned s a).
Definition undefined {A} : exec A := fun _ _ => Some Undefined.
Definition diverge {A} : exec A := fun _ _ => None.
Definition raise {A} (e : exception_kind) : exec A := fun _ s => Some (Raised s e).
Definition chain {A B} (m : exec A) (f : A -> exec B) : exec B := fun d s =>
  match m d s with
  | Some (Returned t a) => f a d t
  | Some (Raised t e) => Some (Raised t e)
  | Some Undefined => Some Undefined
  | Some Terminated => Some Terminated
  | None => None
  end.
Declare Scope exec_scope.
Delimit Scope exec_scope with exec.
Notation "x <- m ; k" := (chain m (fun x => k)) (at level 61, m at next level, right associativity) : exec_scope.
Notation "m ;; k" := (chain m (fun _ => k)) (at level 61, right associativity) : exec_scope.
Local Open Scope exec_scope.

Definition of_option {A} (o : option A) : exec A :=
  match o with Some a => ret a | None => undefined end.
Definition catching {A} (m : exec A) (h : exception_kind -> option (exec A)) : exec A := fun d s =>
  match m d s with
  | Some (Raised t e) => match h e with Some k => k d t | None => Some (Raised t e) end
  | r => r
  end.
Definition quiet {A} (m : exec A) : exec A := fun d s =>
  match m d s with Some (Raised _ _) => Some Terminated | r => r end.

(* An object for the time of k. Its cell is the newest again at the end, both
   when k returns and when it throws. *)
Definition release (a : nat) (s : state) : option state :=
  match memory s with
  | (b, _) :: m => if Nat.eqb a b then Some (State m (next s)) else None
  | [] => None
  end.
Definition with_cell {A} (v : value) (k : place -> exec A) : exec A := fun d s =>
  let a := next s in
  match k (at_cell a) d (State ((a, Cell 0 v) :: memory s) (S a)) with
  | Some (Returned t x) => match release a t with Some t' => Some (Returned t' x) | None => Some Undefined end
  | Some (Raised t e) => match release a t with Some t' => Some (Raised t' e) | None => Some Undefined end
  | r => r
  end.
(* The same with a user-written destructor, which runs on both ways out. *)
Definition destroying {A} (last : exec unit) (m : exec A) : exec A := fun d s =>
  match m d s with
  | Some (Returned t x) =>
      match last d t with
      | Some (Returned u _) => Some (Returned u x)
      | Some (Raised _ _) => Some Terminated
      | Some Undefined => Some Undefined
      | Some Terminated => Some Terminated
      | None => None
      end
  | Some (Raised t e) =>
      match last d t with
      | Some (Returned u _) => Some (Raised u e)
      | Some (Raised _ _) => Some Terminated
      | Some Undefined => Some Undefined
      | Some Terminated => Some Terminated
      | None => None
      end
  | r => r
  end.

Inductive rv : Type :=
| RVal (v : value)      (* a prvalue *)
| RLoc (p : place)      (* an lvalue *)
| RMove (p : place).    (* an xvalue *)

Definition VBool (b : bool) : value := VInt KBool (Z.b2z b).
Definition VSize (n : nat) : value := VInt (KU 64) (Z.of_nat n).

(* The type of an object as its value tells it. An object owned by a unique_ptr
   is of a class everywhere in the kernel, whose value names it. *)
Definition object_type (v : value) : rty :=
  match v with
  | VInt k _ | VUninit k => RInt k
  | VEnum e _ => REnum e
  | VStr _ => RStr
  | VObj c _ => RClass c
  | VVec t _ => RVec t
  | VOpt t _ => ROpt t
  | VExp t e _ _ => RExp t e
  | VMap o k w _ => RMap o k w
  | VShared _ => RShared
  | _ => RAny
  end.

(* What a copy of the value asks for, in the order in which it is made: a vector
   its array and then what its elements ask for, a Box its object and then what
   that asks for. The copy goes no further than a Box without an object. *)
Definition and_then {A} (a b : list A * bool) : list A * bool := if snd a then (fst a ++ fst b, snd b)%list else a.
Fixpoint copy_demands (v : value) : list need * bool :=
  let all := fix all (vs : list value) := match vs with
    | [] => ([], true) | v :: vs => and_then (copy_demands v) (all vs) end in
  let fields := fix fields (fs : list (sym * value)) := match fs with
    | [] => ([], true) | (_, v) :: fs => and_then (copy_demands v) (fields fs) end in
  let rows k w := fix rows (rs : list (value * value)) := match rs with
    | [] => ([], true)
    | (a, b) :: rs => and_then ([Row k w], true) (and_then (copy_demands a) (and_then (copy_demands b) (rows rs))) end in
  match v with
  | VStr s => ([Text (String.length s)], true)
  | VObj _ fs => fields fs
  | VVec t vs => and_then ([Elements t (List.length vs)], true) (all vs)
  | VInit vs => all vs
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v => copy_demands v
  | VUniq None => ([], false)
  | VUniq (Some v) => and_then ([Object (object_type v)], true) (copy_demands v)
  | VMap _ k w rs => rows k w rs
  | VMoved | VUninit _ => ([], false)
  | _ => ([], true)
  end.
Definition copy_needs (v : value) : list need := fst (copy_demands v).

(* The comparisons of a search in a map that a function of the program
   orders. Which rows a member compares the key with is not the program's to
   say: ordered_table.hpp walks a tree whose shape its history gave it, and the
   standard leaves the comparisons of std::map open. The search below issues
   the comparisons the platform names; NativeCxxDirected proves that on sorted
   rows it ends at the row the scan of the rows ends at.

   One comparison: is row j before the key, or the key before row j. *)
Inductive row_question : Type := RowFirst (j : nat) | KeyFirst (j : nat).
Definition row_of (q : row_question) : nat := match q with RowFirst j | KeyFirst j => j end.

(* What the answers say of a key and sorted rows: how many rows are before
   the key, and up to which row the key is not before the row. The second
   number is the first, or one more when a row is equivalent to the key. *)
Record bounds : Type := Bounds { before_min : nat; before_max : nat; upto_min : nat; upto_max : nat }.

(* What each interval says of the other. *)
Definition tighten (b : bounds) : bounds :=
  let lo := Nat.max (upto_min b) (before_min b) in
  let hi := Nat.min (upto_max b) (S (before_max b)) in
  Bounds (Nat.max (before_min b) (Nat.pred lo)) (Nat.min (before_max b) hi) lo hi.
Definition learn (q : row_question) (answer : bool) (b : bounds) : bounds :=
  tighten match q, answer with
          | RowFirst j, true => Bounds (Nat.max (before_min b) (S j)) (before_max b) (upto_min b) (upto_max b)
          | RowFirst j, false => Bounds (before_min b) (Nat.min (before_max b) j) (upto_min b) (upto_max b)
          | KeyFirst j, true => Bounds (before_min b) (before_max b) (upto_min b) (Nat.min (upto_max b) j)
          | KeyFirst j, false => Bounds (before_min b) (before_max b) (Nat.max (upto_min b) (S j)) (upto_max b)
          end.
(* The answer is not determined yet. *)
Definition unanswered (q : row_question) (b : bounds) : bool :=
  match q with
  | RowFirst j => andb (Nat.leb (before_min b) j) (Nat.ltb j (before_max b))
  | KeyFirst j => andb (Nat.leb (upto_min b) j) (Nat.ltb j (upto_max b))
  end.
(* The answers have decided the row. *)
Definition pinned (b : bounds) : bool :=
  andb (Nat.eqb (before_min b) (before_max b)) (Nat.eqb (upto_min b) (upto_max b)).
(* No sorted rows give these answers. *)
Definition inconsistent (b : bounds) : bool :=
  orb (Nat.ltb (before_max b) (before_min b)) (Nat.ltb (upto_max b) (upto_min b)).
(* The row, and whether the key is there. *)
Definition seated (b : bounds) : nat * bool := (before_min b, Nat.ltb (before_min b) (upto_min b)).
Definition bounds_gap (b : bounds) : nat := (before_max b - before_min b) + (upto_max b - upto_min b).
(* A question that is unanswered while the row is not decided. *)
Definition fallback (b : bounds) : row_question :=
  if Nat.ltb (before_min b) (before_max b) then RowFirst (before_min b) else KeyFirst (upto_min b).
(* The question a number of the platform names among n rows, and the number
   of a question. 0 names none. *)
Definition question_of (n c : nat) : option row_question :=
  match c with
  | 0 => None
  | S c => Some (if Nat.even c then RowFirst (Nat.div2 c mod n) else KeyFirst (Nat.div2 c mod n))
  end.
Definition code_of (q : row_question) : nat := match q with RowFirst j => S (2 * j) | KeyFirst j => S (S (2 * j)) end.
(* How many questions a search hears although their answer is determined. *)
Definition slack (rows : nat) : nat := 2 * rows + 4.
(* How many binary digits spell the number of any question among n rows, and
   of none: the numbers up to 2 * n. *)
Definition code_width (rows : nat) : nat := S (Nat.log2 (2 * rows)).

Section Machine.

Variable refuse : platform.

(* One operation of the library that needs storage. *)
Definition acquire (ds : list need) : exec unit := fun _ s =>
  let t := State (memory s) (S (next s)) in
  match serve refuse (next s) 0 ds with Some e => Some (Raised t e) | None => Some (Returned t tt) end.

(* Reading an object that is gone, uninitialized or moved from is undefined. *)
Definition load (p : place) : exec value := fun _ s =>
  match fetch (memory s) p with
  | Some VMoved | Some (VUninit _) | None => Some Undefined
  | Some v => Some (Returned s v)
  end.
Definition peek (p : place) : exec value := fun _ s =>
  match fetch (memory s) p with Some v => Some (Returned s v) | None => Some Undefined end.
(* The store as it is. *)
Definition store_now : exec (list (nat * cell)) := fun _ s => Some (Returned s (memory s)).
Definition store (structural : bool) (p : place) (v : value) : exec unit := fun _ s =>
  match assign structural (memory s) p v with
  | Some m => Some (Returned (State m (next s)) tt)
  | None => Some Undefined
  end.
Definition part (p : place) (st : step) : exec place := fun _ s =>
  match lookup (root p) (memory s) with
  | Some c => if current p c then Some (Returned s (extend (generation c) p st)) else Some Undefined
  | None => Some Undefined
  end.

(* The place as it is now: a structural change of the object ends it. *)
Definition anchor (p : place) : exec place := fun _ s =>
  match lookup (root p) (memory s) with
  | Some c => if current p c
              then Some (Returned s (Place (root p) (Some match version p with Some g => g | None => generation c end) (path p)))
              else Some Undefined
  | None => Some Undefined
  end.

Definition read (r : rv) : exec value :=
  match r with RVal v => ret v | RLoc p | RMove p => load p end.
(* The object itself, for an operation that reads it in place. *)
Definition located {A} (r : rv) (k : place -> exec A) : exec A :=
  match r with RVal v => with_cell v k | RLoc p | RMove p => k p end.

(* What a move leaves behind. The standard library implementations leave a
   vector, string and map empty; a moved-from unique_ptr and shared_ptr is
   null by the standard; an optional, expected or variant keeps its state with
   a moved-from value; a pair is moved memberwise. An object of a class may
   have a move constructor of its own, so what it leaves is not known here and
   the program may not read it. *)
Fixpoint moved_from (v : value) : value :=
  let fields := fix fields (fs : list (sym * value)) : list (sym * value) :=
    match fs with [] => [] | (f, x) :: fs => (f, moved_from x) :: fields fs end in
  match v with
  | VVec t _ => VVec t []
  | VStr _ => VStr ""
  | VMap o k w _ => VMap o k w []
  | VShared _ => VShared None
  | VUniq _ => VUniq None
  | VOpt t o => VOpt t (option_map moved_from o)
  | VExp t e g x => VExp t e g (moved_from x)
  | VUnexpected x => VUnexpected (moved_from x)
  | VAlt i x => VAlt i (moved_from x)
  | VObj c fs => if Pos.eqb c s_pair then VObj c (fields fs) else VMoved
  | _ => if is_scalar v then v else VMoved
  end.
Definition copy (v : value) : exec value :=
  match copying v with
  | CopyOk => if owns_storage v then acquire (copy_needs v) ;; ret v else ret v
  | CopyEmptyBox => acquire (copy_needs v) ;; raise InvalidBoxFailure
  | CopyMoved => undefined
  end.
(* Initialization from an expression: a prvalue becomes the object, an lvalue
   is copied, an xvalue is moved from. A place below a moved-from object reads
   as nothing, so its neighbours keep their version. *)
Definition obtain (r : rv) : exec value :=
  match r with
  | RVal v => ret v
  | RLoc p => v <- load p ; copy v
  | RMove p => v <- load p ; if is_scalar v then ret v else store false p (moved_from v) ;; ret v
  end.

(* A span parameter may view a temporary vector until the call returns. *)
Definition spanned {A} (r : rv) (k : rv -> exec A) : exec A :=
  match r with RVal (VVec _ _ as w) => with_cell w (fun q => k (RLoc q)) | _ => k r end.

(* Types of values, by the outermost constructor. *)
Definition has_type (t : rty) (v : value) : bool :=
  match t, v with
  | RAny, _ => true
  | RInt k, VInt l _ => ikind_eqb k l
  | RInt k, VUninit l => ikind_eqb k l
  | REnum e, VEnum f _ => Pos.eqb e f
  | RStr, VStr _ => true
  | RClass c, VObj d _ => Pos.eqb c d
  | RPair _ _, VObj d _ => Pos.eqb s_pair d
  | RVec _, VVec _ _ => true
  | ROpt _, VOpt _ _ => true
  | RExp _ _, VExp _ _ _ _ => true
  | RVariant _, VAlt _ _ => true
  | RMap _ _ _, VMap _ _ _ _ => true
  | RPtr, VPtr _ => true
  | RSpan, VSpan _ _ _ => true
  | RUniq _, VUniq _ => true
  | RShared, VShared _ => true
  | ROrder, VOrder _ => true
  | RUnit, VUnit => true
  | _, _ => false
  end.

Fixpoint alternative (i : nat) (ts : list rty) (v : value) : option (nat * rty) :=
  match ts with
  | [] => None
  | t :: ts => if has_type t v then Some (i, t) else alternative (S i) ts v
  end.

(* The members of each class with their types and default initializers. *)
Variable layout : sym -> option (list (sym * rty * option value)).

(* The value of T{}. *)
Fixpoint blank (fuel : nat) (t : rty) : option value :=
  match fuel with
  | O => None
  | S fuel =>
      let fields := fix fields (fs : list (sym * rty * option value)) := match fs with
        | [] => Some []
        | (f, u, d) :: fs =>
            match match d with Some v => Some v | None => blank fuel u end, fields fs with
            | Some v, Some vs => Some ((f, v) :: vs)
            | _, _ => None
            end end in
      match t with
      | RInt k => Some (VInt k 0)
      | REnum e => Some (VEnum e 0)
      | RStr => Some (VStr "")
      | RClass c => match layout c with Some fs => option_map (VObj c) (fields fs) | None => None end
      | RPair a b => match blank fuel a, blank fuel b with Some x, Some y => Some (VPair x y) | _, _ => None end
      | RVec u => Some (VVec u [])
      | ROpt u => Some (VOpt u None)
      | RExp u e => option_map (VExp u e true) (blank fuel u)
      | RVariant (u :: _) => option_map (VAlt 0) (blank fuel u)
      | RMap o k v => Some (VMap o k v [])
      | RPtr => Some (VPtr None)
      | RUniq _ => Some (VUniq None)
      | RShared => Some (VShared None)
      | RUnit => Some VUnit
      | _ => None
      end
  end.
(* The object `T x;` creates: integers without an initializer have no value. *)
Fixpoint fresh (fuel : nat) (t : rty) : option value :=
  match fuel with
  | O => None
  | S fuel =>
      let fields := fix fields (fs : list (sym * rty * option value)) := match fs with
        | [] => Some []
        | (f, u, d) :: fs =>
            match match d with Some v => Some v | None => fresh fuel u end, fields fs with
            | Some v, Some vs => Some ((f, v) :: vs)
            | _, _ => None
            end end in
      match t with
      | RInt k => Some (VUninit k)
      | RClass c => match layout c with Some fs => option_map (VObj c) (fields fs) | None => None end
      | _ => blank (S fuel) t
      end
  end.

(* Conversion of an initializer to the type it initializes. *)
Fixpoint coerce (fuel : nat) (t : rty) (v : value) : option value :=
  match fuel with
  | O => None
  | S fuel =>
      let all := fix all (u : rty) (vs : list value) := match vs with
        | [] => Some []
        | v :: vs => match coerce fuel u v, all u vs with Some x, Some xs => Some (x :: xs) | _, _ => None end end in
      let fields := fix fields (fs : list (sym * rty * option value)) (vs : list value) := match fs, vs with
        | [], [] => Some []
        | (f, u, _) :: fs, v :: vs =>
            match coerce fuel u v, fields fs vs with Some x, Some xs => Some ((f, x) :: xs) | _, _ => None end
        | (f, u, d) :: fs, [] =>
            match match d with Some v => Some v | None => blank 8 u end, fields fs [] with
            | Some x, Some xs => Some ((f, x) :: xs)
            | _, _ => None
            end
        | [], _ :: _ => None end in
      match t, v with
      | RAny, VInit _ => None
      | RAny, _ => Some v
      | RInt k, VInt _ z => Some (VInt k (convert k z))
      | RInt k, VInit [VInt l z] => if in_kind k z then Some (VInt k z) else None
      | RVec u, VInit vs => option_map (VVec u) (all u vs)
      | ROpt u, VOpt _ o => Some (VOpt u o)
      | ROpt u, VInit [] => Some (VOpt u None)
      | ROpt u, VInit [w] => option_map (fun x => VOpt u (Some x)) (coerce fuel u w)
      | ROpt u, _ => option_map (fun x => VOpt u (Some x)) (coerce fuel u v)
      | RExp u e, VExp u' e' g w => if g then Some (VExp u e g w) else Some (VExp u e g w)
      | RExp u e, VUnexpected w => option_map (VExp u e false) (coerce fuel e w)
      | RExp u e, VInit [] => blank (S (S fuel)) t
      | RExp u e, VInit [w] => option_map (VExp u e true) (coerce fuel u w)
      | RExp u e, _ => option_map (VExp u e true) (coerce fuel u v)
      | RVariant _, VAlt _ _ => Some v
      | RVariant ts, _ => option_map (fun r => VAlt (fst r) v) (alternative 0 ts v)
      | RClass c, VInit vs =>
          match vs with
          | [w] => if has_type t w then Some w
                   else match layout c with Some fs => option_map (VObj c) (fields fs vs) | None => None end
          | _ => match layout c with Some fs => option_map (VObj c) (fields fs vs) | None => None end
          end
      | RPair a b, VInit [x; y] =>
          match coerce fuel a x, coerce fuel b y with Some x, Some y => Some (VPair x y) | _, _ => None end
      | RMap o k w, VInit [] => Some (VMap o k w [])
      | RStr, VInit [VStr s] => Some (VStr s)
      | _, VInit [w] => if has_type t w then Some w else None
      | _, _ => if has_type t v then Some v else None
      end
  end.
Definition conversion_depth : nat := 12.

(* A conversion that reads the store: a range, and a span over a vector. *)
Fixpoint reversed (s acc : string) : string :=
  match s with EmptyString => acc | String c s => reversed s (String c acc) end.
Definition initialize (t : rty) (v : value) : exec value :=
  match t, v with
  | RStr, VInit [VIter p O; VIter _ _] =>
      w <- load p ;
      match w with VStr s => acquire [Text (String.length s)] ;; ret (VStr (reversed s "")) | _ => undefined end
  | RVec u, VInit [VIter p O; VIter _ _] =>
      w <- load p ;
      match w with
      | VMap _ _ _ rows => copy (VVec u (map (fun r => VPair (fst r) (snd r)) rows))
      | VVec _ xs => copy (VVec u xs)
      | _ => undefined
      end
  (* The elements of a braced list are copied out of it. *)
  | RVec u, VInit (_ :: _) => w <- of_option (coerce conversion_depth t v) ; copy w
  | _, _ => of_option (coerce conversion_depth t v)
  end.
(* Copy or move the argument into an object of the type. *)
Definition into (t : rty) (r : rv) : exec value :=
  match t, r with
  | RSpan, RLoc p | RSpan, RMove p =>
      v <- load p ;
      match v with
      | VVec _ xs => q <- part p (PIdx 0) ;
          ret (VSpan (Place (root p) (version q) (path p)) 0 (List.length xs))
      | VSpan _ _ _ => ret v
      | _ => undefined
      end
  | _, _ => v <- obtain r ; initialize t v
  end.

(* Binding a reference. The referenced object must have the declared type:
   a conversion would bind a temporary instead, and no place is given. *)
Definition bind_reference {A} (t : rty) (r : rv) (k : place -> exec A) : exec A :=
  match r with
  | RVal v => w <- initialize t v ; with_cell w k
  | RLoc p | RMove p =>
      match t with
      | RAny => k p
      | _ => v <- peek p ; if has_type t v || match v with VMoved => true | _ => false end then k p else undefined
      end
  end.

Definition adapt (old new : value) : option value :=
  match old, new with
  | VInt k _, VInt _ z | VUninit k, VInt _ z => Some (VInt k (convert k z))
  | VOpt t _, _ => coerce conversion_depth (ROpt t) new
  | VExp t e _ _, _ => coerce conversion_depth (RExp t e) new
  | VVec t _, _ => coerce conversion_depth (RVec t) new
  | VMap o k v _, VMap _ _ _ _ => Some new
  | VObj c _, _ => coerce conversion_depth (if Pos.eqb c s_pair then RPair RAny RAny else RClass c) new
  | VStr _, VStr _ | VPtr _, VPtr _ | VSpan _ _ _, VSpan _ _ _ | VIter _ _, VIter _ _ => Some new
  | VEnum e _, VEnum f _ => if Pos.eqb e f then Some new else None
  | VShared _, VShared _ | VAlt _ _, VAlt _ _ | VOrder _, VOrder _ => Some new
  | VMoved, (VObj _ _ | VStr _ | VVec _ _ | VOpt _ _ | VMap _ _ _ _ | VAlt _ _) => Some new
  | _, _ => None
  end.
Definition store_converted (p : place) (v : value) : exec unit :=
  old <- peek p ; w <- of_option (adapt old v) ; store (negb (is_scalar w)) p w.

(* A freshly constructed unique_ptr can replace an owner, as in the
   copy assignment of Box. Keep the value category until this decision.
   The copy of a Box payload made by obtain on an lvalue is no licence
   to copy the unique_ptr itself. *)
Definition owner_temporary (r : rv) : bool :=
  match r with RVal (VUniq _) => true | _ => false end.
Definition assign_from (p : place) (r : rv) : exec rv :=
  v <- obtain r ;
  (if owner_temporary r then
     old <- peek p ;
     if has_type (RUniq RAny) old then store true p v
     else w <- of_option (adapt old v) ; store (negb (is_scalar w)) p w
   else store_converted p v) ;; ret (RLoc p).

Definition truthy (v : value) : exec bool :=
  match v with
  | VInt KLiteral _ => undefined
  | VInt _ z => ret (negb (Z.eqb z 0))
  | VPtr p => ret match p with Some _ => true | None => false end
  | VOpt _ o => ret match o with Some _ => true | None => false end
  | VExp _ _ g _ => ret g
  | VUniq o => ret match o with Some _ => true | None => false end
  | _ => undefined
  end.

Definition integer (o : option (ikind * Z)) : exec value :=
  match o with Some (k, z) => ret (VInt k z) | None => undefined end.

Definition order_int (k : ikind) (x : Z) (l : ikind) (y : Z) : exec value :=
  match both k l with
  | Some c => ret (VOrder (Z.compare (convert c x) (convert c y)))
  | None => undefined
  end.
(* Two pointers, each to an object that is there. One to an object that is gone
   has no value to compare: its storage may be another object's by now. *)
Definition same_pointer (a b : option place) : exec bool :=
  match a, b with
  | Some p, Some q => _ <- peek p ; _ <- peek q ; ret (same_place p q)
  | None, None => ret true
  | _, _ => ret false
  end.
Definition equality (x y : value) : exec bool :=
  match x, y with
  | VInt k a, VInt l b =>
      match arith BEq k a l b with Some (_, z) => ret (Z.eqb z 1) | None => undefined end
  | VPtr a, VPtr b => same_pointer a b
  | VIter p i, VIter q j => _ <- peek p ; _ <- peek q ; if same_place p q then ret (Nat.eqb i j) else undefined
  | VOpt _ (Some a), VOpt _ (Some b) => of_option (same_value a b)
  | VOpt _ a, VOpt _ b => ret match a, b with None, None => true | _, _ => false end
  | VOpt _ o, _ => match o with Some a => of_option (same_value a y) | None => ret false end
  | _, _ => of_option (same_value x y)
  end.

Definition binary (op : binop) (x y : value) : exec value :=
  match op with
  | BEq => b <- equality x y ; ret (VBool b)
  | BNe => b <- equality x y ; ret (VBool (negb b))
  | BSpaceship =>
      match x, y with
      | VInt k a, VInt l b => order_int k a l b
      | VStr a, VStr b => ret (VOrder (String.compare a b))
      | VEnum e a, VEnum f b => if Pos.eqb e f then ret (VOrder (Z.compare a b)) else undefined
      | _, _ => undefined
      end
  | _ =>
      match x, y with
      | VInt k a, VInt l b => integer (arith op k a l b)
      | VStr a, VStr b => match op with
        | BAdd => acquire [MoreText (String.length a) (String.length (a ++ b))] ;; ret (VStr (a ++ b))
        | _ => undefined end
      (* [expr.rel]/6: enumerators of one enumeration compare by value. *)
      | VEnum e a, VEnum f b =>
          if Pos.eqb e f then match op with
            | BLt => ret (VBool (a <? b)%Z) | BLe => ret (VBool (a <=? b)%Z)
            | BGt => ret (VBool (b <? a)%Z) | BGe => ret (VBool (b <=? a)%Z)
            | _ => undefined end
          else undefined
      | _, _ => undefined
      end
  end.

Definition compound (op : binop) (p : place) (r : rv) : exec rv :=
  y <- read r ; x <- load p ; z <- binary op x y ; store_converted p z ;; ret (RLoc p).

Definition prefix_unary (op : unop) (v : value) : exec value :=
  match op, v with
  | UNeg, VInt k z => integer (negate k z)
  | UCompl, VInt k z => integer (complement k z)
  | UNot, _ => b <- truthy v ; ret (VBool (negb b))
  | _, _ => undefined
  end.

(* static_cast. An enumeration converts from and to integers. *)
Definition cast (t : rty) (v : value) : exec value :=
  match t, v with
  | RInt k, VInt KLiteral _ => undefined
  | RInt k, VInt _ z | RInt k, VEnum _ z => ret (VInt k (convert k z))
  | _, _ => undefined
  end.

(* Dereferencing what is stored at p, or a prvalue pointer. *)
Definition pointee (r : rv) : exec place :=
  v <- read r ;
  match v, r with
  | VPtr (Some q), _ => ret q
  | VOpt _ (Some _), (RLoc p | RMove p) | VExp _ _ true _, (RLoc p | RMove p) => part p PSome
  | VUniq (Some _), (RLoc p | RMove p) => part p POwn
  | VIter p i, _ =>
      w <- load p ;
      match w with
      | VVec _ xs => if Nat.ltb i (List.length xs) then part p (PIdx i) else undefined
      | VMap _ _ _ _ => part p (PRow i)
      | _ => undefined
      end
  | _, _ => undefined
  end.

Definition index_value (v : value) : option nat :=
  match v with VInt (KI _ | KU _) z => if Z.leb 0 z then Some (Z.to_nat z) else None | _ => None end.
Definition subscript (r : rv) (i : value) : exec rv :=
  n <- of_option (index_value i) ;
  match r with
  | RVal (VSpan p f c) => if Nat.ltb n c then q <- part p (PIdx (f + n)) ; ret (RLoc q) else undefined
  | RVal (VStr s) => match String.get n s with
                     | Some c => ret (RVal (VInt KChar (Z.of_N (N_of_ascii c)))) | None => undefined end
  | RVal _ => undefined
  | RLoc p | RMove p =>
      v <- load p ;
      match v with
      | VVec _ xs => if Nat.ltb n (List.length xs) then q <- part p (PIdx n) ; ret (RLoc q) else undefined
      | VSpan q f c => if Nat.ltb n c then q <- part q (PIdx (f + n)) ; ret (RLoc q) else undefined
      | VStr s => match String.get n s with
                  | Some c => ret (RVal (VInt KChar (Z.of_N (N_of_ascii c)))) | None => undefined end
      | _ => undefined
      end
  end.

(* Library functions over a variant. *)
Definition holds (t : rty) (r : rv) : exec bool :=
  v <- read r ; match v with VAlt _ w => ret (has_type t w) | _ => undefined end.
Definition get_if (t : rty) (r : rv) : exec rv :=
  v <- read r ;
  match v with
  | VPtr (Some p) =>
      w <- load p ;
      match w with
      | VAlt i u => if has_type t u then q <- part p (PAlt i) ; ret (RVal (VPtr (Some q)))
                    else ret (RVal (VPtr None))
      | _ => undefined
      end
  | VPtr None => ret (RVal (VPtr None))
  | _ => undefined
  end.
Definition get_alternative (t : rty) (r : rv) : exec rv :=
  v <- read r ;
  match v with
  | VAlt i u =>
      if has_type t u then
        match r with
        | RVal _ => ret (RVal u)
        | RLoc p => q <- part p (PAlt i) ; ret (RLoc q)
        | RMove p => q <- part p (PAlt i) ; ret (RMove q)
        end
      else raise BadVariantAccess
  | _ => undefined
  end.
Definition visit {A} (f : place -> exec A) (r : rv) : exec A :=
  located r (fun p =>
    v <- load p ; match v with VAlt i _ => q <- part p (PAlt i) ; f q | _ => undefined end).

(* Maps. The order is < on integers or a comparison the program supplies. *)
Definition precedes := value -> value -> exec bool.
Definition natural_order : precedes := fun a b =>
  match a, b with VInt k x, VInt l y => if ikind_eqb k l then ret (Z.ltb x y) else undefined | _, _ => undefined end.
Fixpoint position (less : precedes) (key : value) (rows : list (value * value)) (i : nat)
    : exec (nat * bool) :=
  match rows with
  | [] => ret (i, false)
  | (k, _) :: rows =>
      before <- less k key ;
      if before then position less key rows (S i)
      else after <- less key k ; ret (i, negb after)
  end.
Definition insert_at {A} (i : nat) (a : A) (l : list A) : list A := firstn i l ++ a :: skipn i l.
Definition remove_at {A} (i : nat) (l : list A) : list A := firstn i l ++ skipn (S i) l.

Definition as_map (p : place) : exec (option sym * rty * rty * list (value * value)) :=
  v <- load p ; match v with VMap o k w rows => ret (o, k, w, rows) | _ => undefined end.
(* An iterator is a position in the container as it is. Any insertion or erasure
   ends all of them, so that none can come to mean another element; the standard
   keeps those of a map valid, and a program that relies on it has no run here. *)
Definition iterator (p : place) (i : nat) : exec value := q <- anchor p ; ret (VIter q i).
(* Insert when the key is absent; the iterator and whether it inserted. *)
Definition map_emplace (less : precedes) (p : place) (key : value) (row : exec value) : exec rv :=
  m <- as_map p ;
  let '(o, k, w, rows) := m in
  key <- of_option (coerce conversion_depth k key) ;
  at_ <- position less key rows 0 ;
  if snd at_ then it <- iterator p (fst at_) ; ret (RVal (VPair it (VBool false)))
  else
    v <- row ; v <- of_option (coerce conversion_depth w v) ;
    acquire [Row k w] ;; store true p (VMap o k w (insert_at (fst at_) (key, v) rows)) ;;
    it <- iterator p (fst at_) ; ret (RVal (VPair it (VBool true))).
Definition map_subscript (less : precedes) (p : place) (key : value) : exec rv :=
  m <- as_map p ;
  let '(o, k, w, rows) := m in
  key <- of_option (coerce conversion_depth k key) ;
  at_ <- position less key rows 0 ;
  (if snd at_ then ret tt
   else v <- of_option (blank 8 w) ;
        acquire [Row k w] ;; store true p (VMap o k w (insert_at (fst at_) (key, v) rows))) ;;
  q <- part p (PRow (fst at_)) ; ret (RLoc (member q s_second)).
Definition map_find (less : precedes) (p : place) (key : value) : exec rv :=
  m <- as_map p ;
  let '(_, k, _, rows) := m in
  key <- of_option (coerce conversion_depth k key) ;
  at_ <- position less key rows 0 ;
  it <- iterator p (if snd at_ then fst at_ else List.length rows) ; ret (RVal it).
Definition map_erase (less : precedes) (p : place) (x : value) : exec rv :=
  m <- as_map p ;
  let '(o, k, w, rows) := m in
  match x with
  | VIter q i =>
      _ <- load q ;
      if same_place p q && Nat.ltb i (List.length rows)
      then store true p (VMap o k w (remove_at i rows)) ;; ret (RVal VUnit) else undefined
  | _ =>
      key <- of_option (coerce conversion_depth k x) ;
      at_ <- position less key rows 0 ;
      if snd at_ then store true p (VMap o k w (remove_at (fst at_) rows)) ;; ret (RVal (VSize 1))
      else ret (RVal (VSize 0))
  end.

(* A map that a function of the program orders. The function gets the two
   keys where they are: the key of a row in the map, and the key the caller
   gave. The search asks the platform which comparison to issue. *)
Definition precedes_at := rv -> rv -> exec bool.

(* The platform names a question in binary. What it gives at a counter is one
   digit, its parity: the numbers of a platform that are one order of two
   operands (NativeCxxOperands.ordered) are one digit. *)
Definition turn_digit : exec nat := fun _ s =>
  Some (Returned (State (memory s) (S (next s))) (Nat.modulo (turn refuse (next s)) 2)).
Fixpoint turn_number (count said : nat) : exec nat :=
  match count with 0 => ret said | S count => d <- turn_digit ; turn_number count (2 * said + d) end.
(* The number the platform gives a search among `rows` rows, from its first
   digit to its last. *)
Definition consult (rows : nat) : exec nat := turn_number (code_width rows) 0.
(* The search among `rows` rows, where `ask` runs a comparison. It keeps what
   the answers say as `bounds`, returns only when they have decided the row,
   asks a question of its own when the platform names none that is
   unanswered, and hears at most `spare` questions whose answer is determined.
   Answers that no sorted rows give make it undefined. `fuel` is what the
   bounds and those questions can use up. *)
Fixpoint directed (rows : nat) (ask : row_question -> exec bool) (fuel spare : nat) (b : bounds) : exec bounds :=
  match fuel with
  | 0 => undefined
  | S fuel =>
      if inconsistent b then undefined
      else
        c <- consult rows ;
        let put q spare := (a <- ask q ; directed rows ask fuel spare (learn q a b)) in
        let rest spare := if pinned b then ret b else put (fallback b) spare in
        match question_of rows c with
        | Some q => if unanswered q b then put q spare
                    else match spare with S less => put q less | 0 => rest 0 end
        | None => rest spare
        end
  end.
(* A search from nothing known. A map without rows compares nothing. *)
Definition sought (rows : nat) (ask : row_question -> exec bool) : exec bounds :=
  if Nat.eqb rows 0 then ret (Bounds 0 0 0 0)
  else directed rows ask (2 * rows + slack rows + 1) (slack rows) (Bounds 0 rows 0 rows).
(* Comparisons after the row is decided: libstdc++ compares again once it has
   taken the storage of a new row. *)
Definition again (rows : nat) (ask : row_question -> exec bool) (b : bounds) : exec bounds :=
  if Nat.eqb rows 0 then ret b else directed rows ask (S (slack rows)) (slack rows) b.

(* A comparison of `key` with a row of the map at p. *)
Definition ask_row (less : precedes_at) (p : place) (key : rv) (q : row_question) : exec bool :=
  r <- part p (PRow (row_of q)) ;
  match q with
  | RowFirst _ => less (RLoc (member r s_first)) key
  | KeyFirst _ => less key (RLoc (member r s_first))
  end.
(* The row of the key, and whether the key is there. *)
Definition find_row (less : precedes_at) (p : place) (key : rv) (rows : nat) : exec (nat * bool) :=
  b <- sought rows (ask_row less p key) ; ret (seated b).
(* The key of an operation, where the comparison reads it: the object of the
   caller, or for a prvalue a temporary that lasts as long as the operation
   and that the new row is moved from. A key of another type has no run. *)
Definition keyed {A} (k : rty) (a : rv) (body : rv -> place -> exec A) : exec A :=
  match a with
  | RVal v => v <- of_option (coerce conversion_depth k v) ; with_cell v (fun q => body (RMove q) q)
  | RLoc q | RMove q => v <- load q ; if has_type k v then body a q else undefined
  end.
(* find: nothing is copied. *)
Definition compared_find (less : precedes_at) (p : place) (a : rv) : exec rv :=
  m <- as_map p ;
  let '(_, k, _, rows) := m in
  keyed k a (fun _ q =>
    at_ <- find_row less p (RLoc q) (List.length rows) ;
    it <- iterator p (if snd at_ then fst at_ else List.length rows) ; ret (RVal it)).
(* try_emplace, in the order of ordered_table.hpp: the search; where the key
   is there, nothing is taken from the arguments; where it is not, the storage
   of the row, the key from its argument, the mapped value (`row`), the
   comparisons a library repeats, and then the row is in the map. A failure
   on the way leaves the map as it was. *)
Definition compared_emplace (less : precedes_at) (p : place) (a : rv) (row : exec value) : exec rv :=
  m <- as_map p ;
  let '(o, k, w, rows) := m in
  keyed k a (fun key q =>
    at_ <- find_row less p (RLoc q) (List.length rows) ;
    if snd at_ then it <- iterator p (fst at_) ; ret (RVal (VPair it (VBool false)))
    else
      acquire [Row k w] ;;
      x <- obtain key ; x <- of_option (coerce conversion_depth k x) ;
      v <- row ; v <- of_option (coerce conversion_depth w v) ;
      _ <- again (List.length rows) (ask_row less p (RVal x)) (Bounds (fst at_) (fst at_) (fst at_) (fst at_)) ;
      store true p (VMap o k w (insert_at (fst at_) (x, v) rows)) ;;
      it <- iterator p (fst at_) ; ret (RVal (VPair it (VBool true)))).

Inductive method : Type :=
| MSize | MEmpty | MPushBack | MEmplaceBack | MClear | MReserve | MPopBack | MFront
| MBegin | MEnd | MRBegin | MREnd | MHasValue | MError | MGet | MIndex | MReset.

Definition size_of (v : value) : option nat :=
  match v with
  | VVec _ xs => Some (List.length xs)
  | VMap _ _ _ rows => Some (List.length rows)
  | VSpan _ _ n => Some n
  | VStr s => Some (String.length s)
  | _ => None
  end.

(* Members that only read the object. *)
Definition observe (m : method) (v : value) : exec value :=
  match m, v with
  | MSize, _ => n <- of_option (size_of v) ; ret (VSize n)
  | MEmpty, _ => n <- of_option (size_of v) ; ret (VBool (Nat.eqb n 0))
  | MHasValue, VOpt _ o => ret (VBool match o with Some _ => true | None => false end)
  | MHasValue, VExp _ _ g _ => ret (VBool g)
  | MIndex, VAlt i _ => ret (VSize i)
  | _, _ => undefined
  end.

(* A new element at the end. The storage for it comes first and the old elements
   are moved last, so that a failure of either the allocation or the element
   leaves the vector as it was ([vector.modifiers]/2). *)
Definition append (p : place) (row : rty -> exec value) : exec rv :=
  v <- load p ;
  match v with
  | VVec t xs =>
      acquire [Append t (S (List.length xs))] ;; x <- row t ;
      store true p (VVec t (xs ++ [x])) ;; ret (RVal VUnit)
  | VStr s => x <- row (RInt KChar) ;
      match x with
      | VInt KChar z =>
          acquire [MoreText (String.length s) (S (String.length s))] ;;
          store true p (VStr (s ++ String (ascii_of_N (Z.to_N (z mod 256))) "")) ;; ret (RVal VUnit)
      | _ => undefined
      end
  | _ => undefined
  end.

Definition call_method (m : method) (obj : rv) (args : list rv) : exec rv :=
  match m, args with
  | (MSize | MEmpty | MHasValue | MIndex), [] => v <- read obj ; w <- observe m v ; ret (RVal w)
  | MPushBack, [a] => located obj (fun p => append p (fun t => into t a))
  | MEmplaceBack, [a] => located obj (fun p => append p (fun t => into t a))
  | MEmplaceBack, [a; b] =>
      located obj (fun p => append p (fun t => x <- obtain a ; y <- obtain b ; initialize t (VInit [x; y])))
  | MClear, [] =>
      located obj (fun p => v <- load p ;
        match v with
        | VVec t _ => store true p (VVec t []) ;; ret (RVal VUnit)
        | VMap o k w _ => store true p (VMap o k w []) ;; ret (RVal VUnit)
        | _ => undefined
        end)
  | MReserve, [a] =>
      k <- read a ; located obj (fun p => v <- load p ;
        match k, v with
        | VInt l z, VVec t xs =>
            acquire [Reserve t (List.length xs) (convert (KU 64) z)] ;; store true p v ;; ret (RVal VUnit)
        | _, _ => undefined
        end)
  | MPopBack, [] =>
      located obj (fun p => v <- load p ;
        match v with
        | VVec t (x :: xs) => store true p (VVec t (removelast (x :: xs))) ;; ret (RVal VUnit)
        | _ => undefined
        end)
  | MFront, [] => subscript obj (VSize 0)
  | (MBegin | MEnd | MRBegin | MREnd), [] =>
      match obj with
      | RVal _ => undefined
      | RLoc p | RMove p =>
          v <- load p ;
          match m, v with
          | MBegin, (VVec _ _ | VMap _ _ _ _) => it <- iterator p 0 ; ret (RVal it)
          | MEnd, (VVec _ _ | VMap _ _ _ _) => n <- of_option (size_of v) ; it <- iterator p n ; ret (RVal it)
          | MRBegin, VStr _ => it <- iterator p 0 ; ret (RVal it)
          | MREnd, VStr s => it <- iterator p (String.length s) ; ret (RVal it)
          | _, _ => undefined
          end
      end
  | MError, [] =>
      v <- read obj ;
      match v, obj with
      | VExp _ _ false e, RVal _ => ret (RVal e)
      | VExp _ _ false _, (RLoc p | RMove p) => q <- part p PError ; ret (RLoc q)
      | _, _ => undefined
      end
  | MGet, [] =>
      v <- read obj ;
      match v, obj with
      | VUniq None, _ => ret (RVal (VPtr None))
      | VUniq (Some _), (RLoc p | RMove p) => q <- part p POwn ; ret (RVal (VPtr (Some q)))
      | _, _ => undefined
      end
  | MReset, [] => located obj (fun p => v <- peek p ;
      match v with VShared _ => store false p (VShared None) ;; ret (RVal VUnit) | _ => undefined end)
  | _, _ => undefined
  end.

(* Free functions. *)
Definition to_string (v : value) : exec value :=
  match v with
  | VInt (KI _ | KU _) z =>
      let s := NilZero.string_of_int (Z.to_int z) in acquire [Text (String.length s)] ;; ret (VStr s)
  | _ => undefined
  end.
(* The type of the object an argument is. *)
Definition type_at (M : list (nat * cell)) (r : rv) : rty :=
  match r with
  | RVal v => object_type v
  | RLoc p | RMove p => match fetch M p with Some v => object_type v | None => RAny end
  end.
(* std::make_unique<T>(x) asks for the storage of one T and then makes the
   object from x ([expr.new]: the allocation comes before the initialization).
   A type parameter of a class template has no name here; it is the type of x,
   and the object x says which that is. The look at x takes nothing: where the
   storage is refused, x holds what it held. It is defined in every store:
   where nothing lies at x, or what was moved from, the type stays without a
   name and the initialization is undefined. *)
Definition make_unique (t : rty) (r : rv) : exec value :=
  u <- match t with RAny => M <- store_now ; ret (type_at M r) | _ => ret t end ;
  acquire [Object u] ;; v <- into t r ; ret (VUniq (Some v)).
(* A shared_ptr is only an identity here; the counter makes it new. *)
Definition make_shared : exec value :=
  acquire [Shared] ;; fun _ s => Some (Returned (State (memory s) (S (next s))) (VShared (Some (next s)))).
Definition ordering (f : comparison -> bool) (v : value) : exec value :=
  match v with VOrder c => ret (VBool (f c)) | _ => undefined end.
Definition bit_width (v : value) : exec value :=
  match v with
  | VInt (KU _) z => ret (VInt (KI 32) (if Z.eqb z 0 then 0 else Z.log2 z + 1)%Z)
  | _ => undefined
  end.
Definition limit_max (t : rty) : exec value :=
  match t with
  | RInt (KU b) => ret (VInt (KU b) (2 ^ b - 1)%Z)
  | RInt (KI b) => ret (VInt (KI b) (2 ^ (b - 1) - 1)%Z)
  | _ => undefined
  end.
Definition extremum (larger : bool) (x y : value) : exec value :=
  match x, y with
  | VInt k a, VInt l b =>
      if ikind_eqb k l then ret (VInt k (if larger then Z.max a b else Z.min a b)) else undefined
  | _, _ => undefined
  end.
(* __builtin_*_overflow: the exact result, wrapped into the output object. *)
Definition overflowing (op : binop) (a b out : value) : exec value :=
  match a, b, out with
  | VInt _ x, VInt _ y, VPtr (Some p) =>
      old <- peek p ;
      match old with
      | VInt k _ | VUninit k =>
          let z := match op with BAdd => x + y | BSub => x - y | _ => x * y end%Z in
          store false p (VInt k (convert k z)) ;; ret (VBool (negb (in_kind k z)))
      | _ => undefined
      end
  | _, _, _ => undefined
  end.
(* Storage the objects own is exchanged with them, so a place in it would come
   to mean another object: it ends. The two objects may lie in one cell. *)
Definition swap (a b : rv) : exec rv :=
  match a, b with
  | RLoc p, RLoc q =>
      x <- load p ; y <- load q ;
      store (negb (is_scalar y) && negb (Nat.eqb (root p) (root q))) p y ;;
      store (negb (is_scalar x)) q x ;; ret (RVal VUnit)
  | _, _ => undefined
  end.
(* std::ranges::merge requires both ranges to be sorted by the comparison it
   is given ([alg.merge]/2): for every element and every one at or after it,
   comp(the later, the earlier) is false ([alg.sorting.general]/5). The
   algorithm does not make these comparisons, so each is run from the store as
   it is and only its answer is kept: the store and the counter stay as they
   were. It has to say no. One that finds no storage says nothing of its pair,
   and one that ends without a store ends the merge as it did, which is how
   every form here hands that on. *)
Definition not_before (c : exec bool) : exec unit := fun d s =>
  match c d s with
  | Some (Returned _ false) => Some (Returned s tt)
  | Some (Raised _ e) => if storage_failure e then Some (Returned s tt) else Some Undefined
  | Some (Returned _ true) | Some Undefined => Some Undefined
  | Some Terminated => Some Terminated
  | None => None
  end.
(* Whether element j of the vector at p comes before element i. *)
Definition comes_before (less : place -> place -> exec bool) (p : place) (j i : nat) : exec bool :=
  b <- part p (PIdx j) ; a <- part p (PIdx i) ; less b a.
(* Element j is before none of the `count` elements from i on. *)
Fixpoint before_none (less : place -> place -> exec bool) (p : place) (j i count : nat) : exec unit :=
  match count with
  | O => ret tt
  | S count => not_before (comes_before less p j i) ;; before_none less p j (S i) count
  end.
(* The first n elements are sorted: every pair of them, an element with itself
   included, whatever the comparison is. *)
Fixpoint sorted_range (less : place -> place -> exec bool) (p : place) (n : nat) : exec unit :=
  match n with
  | O => ret tt
  | S n => sorted_range less p n ;; before_none less p n 0 (S n)
  end.
(* std::ranges::merge into a back_inserter: the first range wins ties. *)
Fixpoint merged (fuel : nat) (less : place -> place -> exec bool) (p q : place) (i j : nat)
    (xs ys : list value) : exec (list value) :=
  match fuel with
  | O => undefined
  | S fuel =>
      match xs, ys with
      | [], _ => ret ys
      | _, [] => ret xs
      | x :: xs', y :: ys' =>
          a <- part p (PIdx i) ; b <- part q (PIdx j) ;
          c <- less b a ;
          if c then r <- merged fuel less p q i (S j) xs ys' ; ret (y :: r)
          else r <- merged fuel less p q (S i) j xs' ys ; ret (x :: r)
      end
  end.
(* One push_back for every element. *)
Fixpoint push_all (p : place) (xs : list value) : exec unit :=
  match xs with
  | [] => ret tt
  | x :: xs => append p (fun _ => copy x) ;; push_all p xs
  end.
Definition merge (less : place -> place -> exec bool) (a b out : rv) : exec rv :=
  match a, b, out with
  | RLoc p, RLoc q, RVal (VPtr (Some o)) =>
      x <- load p ; y <- load q ; z <- load o ;
      match x, y, z with
      | VVec _ xs, VVec _ ys, VVec t zs =>
          sorted_range less p (List.length xs) ;; sorted_range less q (List.length ys) ;;
          r <- merged (S (List.length xs + List.length ys)) less p q 0 0 xs ys ;
          push_all o r ;; ret (RVal VUnit)
      | _, _, _ => undefined
      end
  | _, _, _ => undefined
  end.

(* Statements end normally or leave: by break, continue or return. *)
Inductive control : Type := CNext | CBreak | CContinue | CReturn (r : rv).

Fixpoint repeat_at (turns : nat) (condition : exec bool) (body step : exec control) : exec control :=
  match turns with
  | O => diverge
  | S turns =>
      go <- condition ;
      if go then
        c <- body ;
        match c with
        | CBreak => ret CNext
        | CReturn r => ret (CReturn r)
        | CNext | CContinue => _ <- step ; repeat_at turns condition body step
        end
      else ret CNext
  end.
Definition repeat (condition : exec bool) (body step : exec control) : exec control := fun d =>
  repeat_at d condition body step d.
Fixpoint for_each (ps : list place) (body : place -> exec control) : exec control :=
  match ps with
  | [] => ret CNext
  | p :: ps =>
      c <- body p ;
      match c with
      | CBreak => ret CNext
      | CReturn r => ret (CReturn r)
      | CNext | CContinue => for_each ps body
      end
  end.
(* A null span has no backing object to consult. A span over storage
   still needs its live generation, even for an empty window. *)
Definition span_places (p : place) (f n : nat) : exec (list place) :=
  match path p with
  | PNull :: _ =>
      match p, f, n with
      | Place 0 None [PNull], 0, 0 => ret []
      | _, _, _ => undefined
      end
  | _ => q <- part p (PIdx 0) ;
      ret (map (fun i => Place (root p) (version q) (path p ++ [PIdx i])) (seq f n))
  end.

(* The elements of a range, as places, in order. *)
Definition elements (r : rv) : exec (list place) :=
  match r with
  | RVal (VSpan p f n) => span_places p f n
  | RVal _ => undefined
  | RLoc p | RMove p =>
      v <- load p ; q <- part p (PIdx 0) ;
      match v with
      | VVec _ xs => ret (map (fun i => Place (root p) (version q) (path p ++ [PIdx i])) (seq 0 (List.length xs)))
      | VMap _ _ _ rows => ret (map (fun i => Place (root p) (version q) (path p ++ [PRow i])) (seq 0 (List.length rows)))
      | VSpan o f n => span_places o f n
      | _ => undefined
      end
  end.
(* Names bound by `auto [a, b]` are the members in order. *)
Definition members_of (p : place) : exec (list place) :=
  v <- load p ; match v with VObj _ fs => ret (map (fun f => member p (fst f)) fs) | _ => undefined end.

Definition then_ (m : exec control) (k : exec control) : exec control :=
  c <- m ; match c with CNext => k | _ => ret c end.
Fixpoint run_groups (groups : list (exec control)) : exec control :=
  match groups with
  | [] => ret CNext
  | g :: gs => c <- g ; match c with CNext => run_groups gs | CBreak => ret CNext | _ => ret c end
  end.
(* Enter at the first group whose label matches, else at default. *)
Fixpoint select (v : value) (groups : list (list (option value) * exec control))
    : option (list (exec control)) :=
  match groups with
  | [] => None
  | (ls, g) :: gs =>
      if existsb (fun l => match l with
           | Some w => match same_value v w with Some true => true | _ => false end | None => false end) ls
      then Some (g :: map snd gs) else select v gs
  end.
Fixpoint select_default (groups : list (list (option value) * exec control)) : list (exec control) :=
  match groups with
  | [] => []
  | (ls, g) :: gs =>
      if existsb (fun l => match l with None => true | Some _ => false end) ls
      then g :: map snd gs else select_default gs
  end.
Definition switch (v : value) (groups : list (list (option value) * exec control)) : exec control :=
  match select v groups with Some gs => run_groups gs | None => run_groups (select_default groups) end.

End Machine.
