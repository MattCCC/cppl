(* The operations of the standard library the kernel uses, as programs of
   NativeUnrMachine: which cells each reads and writes, what it asks of the
   allocator and in which order, and where it has no meaning. The values are
   computed by the functions NativeCxxMachine gives for them; what those leave
   undefined is a Fault here, named after the rule it breaks. *)
From Stdlib Require Import ZArith List String Ascii Bool Arith DecimalString DecimalZ.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeUnrTarget NativeUnrMachine.
Import ListNotations.
Local Open Scope list_scope.

(* A program is given what to do with its result. *)
Definition prog (A : Type) : Type := (A -> command) -> command.
Definition done {A} (a : A) : prog A := fun k => k a.
Definition sequel {A B} (m : prog A) (f : A -> prog B) : prog B := fun k => m (fun a => f a k).
Definition fault {A} (op : operation) : prog A := fun _ => Stuck op.
Definition throw {A} (e : exception_kind) : prog A := fun _ => Raise e.

Declare Scope prog_scope.
Delimit Scope prog_scope with prog.
Notation "x <- m ; k" := (sequel m (fun x => k)) (at level 61, m at next level, right associativity) : prog_scope.
Notation "m ;; k" := (sequel m (fun _ => k)) (at level 61, right associativity) : prog_scope.
Local Open Scope prog_scope.

Definition given {A} (op : operation) (o : option A) : prog A := match o with Some a => done a | None => fault op end.
Definition acquire (ds : list need) : prog unit := fun k => Acquire ds (k tt).
Definition issue : prog nat := Issue.
Definition choose : prog nat := Choose.
Definition load (p : place) : prog value := Load p.
Definition peek (p : place) : prog value := Peek p.
Definition store (structural : bool) (p : place) (v : value) : prog unit := fun k => Write structural p v (k tt).
Definition part (p : place) (st : NativeCxxValue.step) : prog place := Part p st.
Definition anchor (p : place) : prog place := Anchor p.

(* Scopes. A handler and the code after its block share what follows. *)
Definition with_cell {A} (v : value) (m : place -> prog A) : prog A := fun k =>
  Begin v (fun p => m p (fun a => Leave (k a))).
Definition catching {A} (m : prog A) (h : exception_kind -> option (prog A)) : prog A := fun k =>
  Enter (Handler (fun e => match h e with Some c => Some (c k) | None => None end)) (m (fun a => Leave (k a))).
Definition quiet {A} (m : prog A) : prog A := fun k => Enter Noexcept (m (fun a => Leave (k a))).
Definition destroying {A} (last : prog unit) (m : prog A) : prog A := fun k =>
  Enter (Destructor (last (fun _ => Cleaned))) (m (fun a => Leave (quiet last (fun _ => k a)))).

Definition read (r : rv) : prog value :=
  match r with RVal v => done v | RLoc p | RMove p => load p end.
Definition located {A} (r : rv) (k : place -> prog A) : prog A :=
  match r with RVal v => with_cell v k | RLoc p | RMove p => k p end.

(* Copies, moves and initialization. *)
Definition copy (v : value) : prog value :=
  match copying v with
  | CopyOk => if owns_storage v then acquire (copy_needs v) ;; done v else done v
  | CopyEmptyBox => acquire (copy_needs v) ;; throw InvalidBoxFailure
  | CopyMoved => fault Access
  end.
Definition obtain (r : rv) : prog value :=
  match r with
  | RVal v => done v
  | RLoc p => v <- load p ; copy v
  | RMove p => v <- load p ; if is_scalar v then done v else store false p (moved_from v) ;; done v
  end.
Definition spanned {A} (r : rv) (k : rv -> prog A) : prog A :=
  match r with RVal (VVec _ _ as w) => with_cell w (fun q => k (RLoc q)) | _ => k r end.

Section Layout.
Variable layout : sym -> option (list (sym * rty * option value)).

Definition initialize (t : rty) (v : value) : prog value :=
  match t, v with
  | RStr, VInit [VIter p O; VIter _ _] =>
      w <- load p ;
      match w with
      | VStr s => acquire [Text (String.length s)] ;; done (VStr (reversed s ""))
      | _ => fault Library end
  | RVec u, VInit [VIter p O; VIter _ _] =>
      w <- load p ;
      match w with
      | VMap _ _ _ rows => copy (VVec u (map (fun r => VPair (fst r) (snd r)) rows))
      | VVec _ xs => copy (VVec u xs)
      | _ => fault Library
      end
  | RVec u, VInit (_ :: _) => w <- given Construct (coerce layout conversion_depth t v) ; copy w
  | _, _ => given Construct (coerce layout conversion_depth t v)
  end.
Definition into (t : rty) (r : rv) : prog value :=
  match t, r with
  | RSpan, RLoc p | RSpan, RMove p =>
      v <- load p ;
      match v with
      | VVec _ xs => q <- part p (PIdx 0) ;
          done (VSpan (Place (root p) (version q) (NativeCxxValue.path p)) 0 (List.length xs))
      | VSpan _ _ _ => done v
      | _ => fault Construct
      end
  | _, _ => v <- obtain r ; initialize t v
  end.
Definition bind_reference {A} (t : rty) (r : rv) (k : place -> prog A) : prog A :=
  match r with
  | RVal v => w <- initialize t v ; with_cell w k
  | RLoc p | RMove p =>
      match t with
      | RAny => k p
      | _ => v <- peek p ;
          if has_type t v || match v with VMoved => true | _ => false end then k p else fault Construct
      end
  end.
Definition store_converted (p : place) (v : value) : prog unit :=
  old <- peek p ; w <- given Construct (adapt layout old v) ; store (negb (is_scalar w)) p w.
Definition assign_from (p : place) (r : rv) : prog rv :=
  v <- obtain r ;
  (if owner_temporary r then
     old <- peek p ;
     if has_type (RUniq RAny) old then store true p v
     else w <- given Construct (adapt layout old v) ; store (negb (is_scalar w)) p w
   else store_converted p v) ;; done (RLoc p).

(* Operators. *)
Definition truthy (v : value) : prog bool :=
  match v with
  | VInt KLiteral _ => fault Integer
  | VInt _ z => done (negb (Z.eqb z 0))
  | VPtr p => done match p with Some _ => true | None => false end
  | VOpt _ o => done match o with Some _ => true | None => false end
  | VExp _ _ g _ => done g
  | VUniq o => done match o with Some _ => true | None => false end
  | _ => fault Construct
  end.
Definition integer (o : option (ikind * Z)) : prog value :=
  fun h => match o with Some (k, z) => h (VInt k z) | None => Stuck Integer end.
Definition order_int (k : ikind) (x : Z) (l : ikind) (y : Z) : prog value :=
  match both k l with
  | Some c => done (VOrder (Z.compare (convert c x) (convert c y)))
  | None => fault Integer
  end.
Definition same_pointer (a b : option place) : prog bool :=
  match a, b with
  | Some p, Some q => _ <- peek p ; _ <- peek q ; done (same_place p q)
  | None, None => done true
  | _, _ => done false
  end.
Definition equality (x y : value) : prog bool :=
  match x, y with
  | VInt k a, VInt l b =>
      match arith BEq k a l b with Some (_, z) => done (Z.eqb z 1) | None => fault Integer end
  | VPtr a, VPtr b => same_pointer a b
  | VIter p i, VIter q j =>
      _ <- peek p ; _ <- peek q ; if same_place p q then done (Nat.eqb i j) else fault Library
  | VOpt _ (Some a), VOpt _ (Some b) => given Library (same_value a b)
  | VOpt _ a, VOpt _ b => done match a, b with None, None => true | _, _ => false end
  | VOpt _ o, _ => match o with Some a => given Library (same_value a y) | None => done false end
  | _, _ => given Library (same_value x y)
  end.
Definition binary (op : binop) (x y : value) : prog value :=
  match op with
  | BEq => b <- equality x y ; done (VBool b)
  | BNe => b <- equality x y ; done (VBool (negb b))
  | BSpaceship =>
      match x, y with
      | VInt k a, VInt l b => order_int k a l b
      | VStr a, VStr b => done (VOrder (String.compare a b))
      | VEnum e a, VEnum f b => if Pos.eqb e f then done (VOrder (Z.compare a b)) else fault Integer
      | _, _ => fault Integer
      end
  | _ => fun h =>
      match x, y with
      | VInt k a, VInt l b => integer (arith op k a l b) h
      | VStr a, VStr b => (match op with
        | BAdd => acquire [MoreText (String.length a) (String.length (a ++ b))] ;; done (VStr (a ++ b))
        | _ => fault Library end) h
      | VEnum e a, VEnum f b =>
          (if Pos.eqb e f then match op with
            | BLt => done (VBool (a <? b)%Z) | BLe => done (VBool (a <=? b)%Z)
            | BGt => done (VBool (b <? a)%Z) | BGe => done (VBool (b <=? a)%Z)
            | _ => fault Integer end
          else fault Integer) h
      | _, _ => Stuck Integer
      end
  end.
Definition compound (op : binop) (p : place) (r : rv) : prog rv :=
  y <- read r ; x <- load p ; z <- binary op x y ; store_converted p z ;; done (RLoc p).
Definition prefix_unary (op : unop) (v : value) : prog value :=
  match op, v with
  | UNeg, VInt k z => integer (negate k z)
  | UCompl, VInt k z => integer (complement k z)
  | UNot, _ => b <- truthy v ; done (VBool (negb b))
  | _, _ => fault Integer
  end.
Definition cast (t : rty) (v : value) : prog value :=
  match t, v with
  | RInt k, VInt KLiteral _ => fault Integer
  | RInt k, VInt _ z | RInt k, VEnum _ z => done (VInt k (convert k z))
  | _, _ => fault Integer
  end.

(* Parts of an object. *)
Definition pointee (r : rv) : prog place :=
  v <- read r ;
  match v, r with
  | VPtr (Some q), _ => done q
  | VOpt _ (Some _), (RLoc p | RMove p) | VExp _ _ true _, (RLoc p | RMove p) => part p PSome
  | VUniq (Some _), (RLoc p | RMove p) => part p POwn
  | VIter p i, _ =>
      w <- load p ;
      match w with
      | VVec _ xs => if Nat.ltb i (List.length xs) then part p (PIdx i) else fault Access
      | VMap _ _ _ _ => part p (PRow i)
      | _ => fault Access
      end
  | _, _ => fault Access
  end.
Definition subscript (r : rv) (i : value) : prog rv :=
  n <- given Library (index_value i) ;
  match r with
  | RVal (VSpan p f c) => if Nat.ltb n c then q <- part p (PIdx (f + n)) ; done (RLoc q) else fault Access
  | RVal (VStr s) => match String.get n s with
                     | Some c => done (RVal (VInt KChar (Z.of_N (N_of_ascii c)))) | None => fault Access end
  | RVal _ => fault Access
  | RLoc p | RMove p =>
      v <- load p ;
      match v with
      | VVec _ xs => if Nat.ltb n (List.length xs) then q <- part p (PIdx n) ; done (RLoc q) else fault Access
      | VSpan q f c => if Nat.ltb n c then q <- part q (PIdx (f + n)) ; done (RLoc q) else fault Access
      | VStr s => match String.get n s with
                  | Some c => done (RVal (VInt KChar (Z.of_N (N_of_ascii c)))) | None => fault Access end
      | _ => fault Access
      end
  end.

(* Variants. *)
Definition holds (t : rty) (r : rv) : prog bool :=
  v <- read r ; match v with VAlt _ w => done (has_type t w) | _ => fault Library end.
Definition get_if (t : rty) (r : rv) : prog rv :=
  v <- read r ;
  match v with
  | VPtr (Some p) =>
      w <- load p ;
      match w with
      | VAlt i u => if has_type t u then q <- part p (PAlt i) ; done (RVal (VPtr (Some q)))
                    else done (RVal (VPtr None))
      | _ => fault Library
      end
  | VPtr None => done (RVal (VPtr None))
  | _ => fault Library
  end.
Definition get_alternative (t : rty) (r : rv) : prog rv :=
  v <- read r ;
  match v with
  | VAlt i u =>
      if has_type t u then
        match r with
        | RVal _ => done (RVal u)
        | RLoc p => q <- part p (PAlt i) ; done (RLoc q)
        | RMove p => q <- part p (PAlt i) ; done (RMove q)
        end
      else throw BadVariantAccess
  | _ => fault Library
  end.

(* Maps, with the order of their keys. *)
Definition precedes := value -> value -> prog bool.
Definition natural_order : precedes := fun a b =>
  match a, b with
  | VInt k x, VInt l y => if ikind_eqb k l then done (Z.ltb x y) else fault Library
  | _, _ => fault Library end.
Fixpoint position (less : precedes) (key : value) (rows : list (value * value)) (i : nat) : prog (nat * bool) :=
  match rows with
  | [] => done (i, false)
  | (k, _) :: rows =>
      before <- less k key ;
      if before then position less key rows (S i)
      else after <- less key k ; done (i, negb after)
  end.
Definition as_map (p : place) : prog (option sym * rty * rty * list (value * value)) :=
  v <- load p ; match v with VMap o k w rows => done (o, k, w, rows) | _ => fault Library end.
Definition iterator (p : place) (i : nat) : prog value := q <- anchor p ; done (VIter q i).
Definition map_emplace (less : precedes) (p : place) (key : value) (row : prog value) : prog rv :=
  m <- as_map p ;
  let '(o, k, w, rows) := m in
  key <- given Construct (coerce layout conversion_depth k key) ;
  at_ <- position less key rows 0 ;
  if snd at_ then it <- iterator p (fst at_) ; done (RVal (VPair it (VBool false)))
  else
    v <- row ; v <- given Construct (coerce layout conversion_depth w v) ;
    acquire [Row k w] ;; store true p (VMap o k w (insert_at (fst at_) (key, v) rows)) ;;
    it <- iterator p (fst at_) ; done (RVal (VPair it (VBool true))).
Definition map_subscript (less : precedes) (p : place) (key : value) : prog rv :=
  m <- as_map p ;
  let '(o, k, w, rows) := m in
  key <- given Construct (coerce layout conversion_depth k key) ;
  at_ <- position less key rows 0 ;
  (if snd at_ then done tt
   else v <- given Construct (blank layout 8 w) ;
        acquire [Row k w] ;; store true p (VMap o k w (insert_at (fst at_) (key, v) rows))) ;;
  q <- part p (PRow (fst at_)) ; done (RLoc (member q s_second)).
Definition map_find (less : precedes) (p : place) (key : value) : prog rv :=
  m <- as_map p ;
  let '(_, k, _, rows) := m in
  key <- given Construct (coerce layout conversion_depth k key) ;
  at_ <- position less key rows 0 ;
  it <- iterator p (if snd at_ then fst at_ else List.length rows) ; done (RVal it).
Definition map_erase (less : precedes) (p : place) (x : value) : prog rv :=
  m <- as_map p ;
  let '(o, k, w, rows) := m in
  match x with
  | VIter q i =>
      _ <- load q ;
      if same_place p q && Nat.ltb i (List.length rows)
      then store true p (VMap o k w (remove_at i rows)) ;; done (RVal VUnit) else fault Library
  | _ =>
      key <- given Construct (coerce layout conversion_depth k x) ;
      at_ <- position less key rows 0 ;
      if snd at_ then store true p (VMap o k w (remove_at (fst at_) rows)) ;; done (RVal (VSize 1))
      else done (RVal (VSize 0))
  end.

(* A map that a function of the program orders (NativeCxxMachine.directed).
   The function gets the two keys where they are, and the platform is asked
   which comparison to issue: a digit of its number at each Choose. *)
Definition precedes_at := rv -> rv -> prog bool.
Definition turn_digit : prog nat := c <- choose ; done (Nat.modulo c 2).
Fixpoint turn_number (count said : nat) : prog nat :=
  match count with 0 => done said | S count => d <- turn_digit ; turn_number count (2 * said + d) end.
Definition consult (rows : nat) : prog nat := turn_number (code_width rows) 0.
Fixpoint directed (rows : nat) (ask : row_question -> prog bool) (fuel spare : nat) (b : bounds) : prog bounds :=
  match fuel with
  | 0 => fault Library
  | S fuel =>
      if inconsistent b then fault Library
      else
        c <- consult rows ;
        let put q spare := (a <- ask q ; directed rows ask fuel spare (learn q a b)) in
        let rest spare := if pinned b then done b else put (fallback b) spare in
        match question_of rows c with
        | Some q => if unanswered q b then put q spare
                    else match spare with S less => put q less | 0 => rest 0 end
        | None => rest spare
        end
  end.
Definition sought (rows : nat) (ask : row_question -> prog bool) : prog bounds :=
  if Nat.eqb rows 0 then done (Bounds 0 0 0 0)
  else directed rows ask (2 * rows + slack rows + 1) (slack rows) (Bounds 0 rows 0 rows).
Definition again (rows : nat) (ask : row_question -> prog bool) (b : bounds) : prog bounds :=
  if Nat.eqb rows 0 then done b else directed rows ask (S (slack rows)) (slack rows) b.
Definition ask_row (less : precedes_at) (p : place) (key : rv) (q : row_question) : prog bool :=
  r <- part p (PRow (row_of q)) ;
  match q with
  | RowFirst _ => less (RLoc (member r s_first)) key
  | KeyFirst _ => less key (RLoc (member r s_first))
  end.
Definition find_row (less : precedes_at) (p : place) (key : rv) (rows : nat) : prog (nat * bool) :=
  b <- sought rows (ask_row less p key) ; done (seated b).
(* The key of an operation, where the comparison reads it. *)
Definition keyed {A} (k : rty) (a : rv) (body : rv -> place -> prog A) : prog A :=
  match a with
  | RVal v => v <- given Construct (coerce layout conversion_depth k v) ; with_cell v (fun q => body (RMove q) q)
  | RLoc q | RMove q => v <- load q ; if has_type k v then body a q else fault Library
  end.
(* find: nothing is copied. *)
Definition compared_find (less : precedes_at) (p : place) (a : rv) : prog rv :=
  m <- as_map p ;
  let '(_, k, _, rows) := m in
  keyed k a (fun _ q =>
    at_ <- find_row less p (RLoc q) (List.length rows) ;
    it <- iterator p (if snd at_ then fst at_ else List.length rows) ; done (RVal it)).
(* try_emplace, in the order of ordered_table.hpp: the search; where the key
   is there, nothing is taken from the arguments; where it is not, the storage
   of the row, the key from its argument, the mapped value (`row`), the
   comparisons a library repeats, and then the row is in the map. *)
Definition compared_emplace (less : precedes_at) (p : place) (a : rv) (row : prog value) : prog rv :=
  m <- as_map p ;
  let '(o, k, w, rows) := m in
  keyed k a (fun key q =>
    at_ <- find_row less p (RLoc q) (List.length rows) ;
    if snd at_ then it <- iterator p (fst at_) ; done (RVal (VPair it (VBool false)))
    else
      acquire [Row k w] ;;
      x <- obtain key ; x <- given Construct (coerce layout conversion_depth k x) ;
      v <- row ; v <- given Construct (coerce layout conversion_depth w v) ;
      _ <- again (List.length rows) (ask_row less p (RVal x)) (Bounds (fst at_) (fst at_) (fst at_) (fst at_)) ;
      store true p (VMap o k w (insert_at (fst at_) (x, v) rows)) ;;
      it <- iterator p (fst at_) ; done (RVal (VPair it (VBool true)))).

(* Members of the containers. *)
Definition observe (m : method) (v : value) : prog value :=
  match m, v with
  | MSize, _ => n <- given Library (size_of v) ; done (VSize n)
  | MEmpty, _ => n <- given Library (size_of v) ; done (VBool (Nat.eqb n 0))
  | MHasValue, VOpt _ o => done (VBool match o with Some _ => true | None => false end)
  | MHasValue, VExp _ _ g _ => done (VBool g)
  | MIndex, VAlt i _ => done (VSize i)
  | _, _ => fault Library
  end.
Definition append (p : place) (row : rty -> prog value) : prog rv :=
  v <- load p ;
  match v with
  | VVec t xs =>
      acquire [Append t (S (List.length xs))] ;; x <- row t ;
      store true p (VVec t (xs ++ [x])) ;; done (RVal VUnit)
  | VStr s => x <- row (RInt KChar) ;
      match x with
      | VInt KChar z =>
          acquire [MoreText (String.length s) (S (String.length s))] ;;
          store true p (VStr (s ++ String (ascii_of_N (Z.to_N (z mod 256))) "")) ;; done (RVal VUnit)
      | _ => fault Library
      end
  | _ => fault Library
  end.
Definition call_method (m : method) (obj : rv) (args : list rv) : prog rv :=
  match m, args with
  | (MSize | MEmpty | MHasValue | MIndex), [] => v <- read obj ; w <- observe m v ; done (RVal w)
  | MPushBack, [a] => located obj (fun p => append p (fun t => into t a))
  | MEmplaceBack, [a] => located obj (fun p => append p (fun t => into t a))
  | MEmplaceBack, [a; b] =>
      located obj (fun p => append p (fun t => x <- obtain a ; y <- obtain b ; initialize t (VInit [x; y])))
  | MClear, [] =>
      located obj (fun p => v <- load p ;
        match v with
        | VVec t _ => store true p (VVec t []) ;; done (RVal VUnit)
        | VMap o k w _ => store true p (VMap o k w []) ;; done (RVal VUnit)
        | _ => fault Library
        end)
  | MReserve, [a] =>
      k <- read a ; located obj (fun p => v <- load p ;
        match k, v with
        | VInt l z, VVec t xs =>
            acquire [Reserve t (List.length xs) (convert (KU 64) z)] ;; store true p v ;; done (RVal VUnit)
        | _, _ => fault Library
        end)
  | MPopBack, [] =>
      located obj (fun p => v <- load p ;
        match v with
        | VVec t (x :: xs) => store true p (VVec t (removelast (x :: xs))) ;; done (RVal VUnit)
        | _ => fault Library
        end)
  | MFront, [] => subscript obj (VSize 0)
  | (MBegin | MEnd | MRBegin | MREnd), [] =>
      match obj with
      | RVal _ => fault Library
      | RLoc p | RMove p =>
          v <- load p ;
          match m, v with
          | MBegin, (VVec _ _ | VMap _ _ _ _) => it <- iterator p 0 ; done (RVal it)
          | MEnd, (VVec _ _ | VMap _ _ _ _) => n <- given Library (size_of v) ; it <- iterator p n ; done (RVal it)
          | MRBegin, VStr _ => it <- iterator p 0 ; done (RVal it)
          | MREnd, VStr s => it <- iterator p (String.length s) ; done (RVal it)
          | _, _ => fault Library
          end
      end
  | MError, [] =>
      v <- read obj ;
      match v, obj with
      | VExp _ _ false e, RVal _ => done (RVal e)
      | VExp _ _ false _, (RLoc p | RMove p) => q <- part p PError ; done (RLoc q)
      | _, _ => fault Library
      end
  | MGet, [] =>
      v <- read obj ;
      match v, obj with
      | VUniq None, _ => done (RVal (VPtr None))
      | VUniq (Some _), (RLoc p | RMove p) => q <- part p POwn ; done (RVal (VPtr (Some q)))
      | _, _ => fault Library
      end
  | MReset, [] => located obj (fun p => v <- peek p ;
      match v with VShared _ => store false p (VShared None) ;; done (RVal VUnit) | _ => fault Library end)
  | _, _ => fault Library
  end.

(* Free functions. *)
Definition to_string (v : value) : prog value :=
  match v with
  | VInt (KI _ | KU _) z =>
      let s := NilZero.string_of_int (Z.to_int z) in acquire [Text (String.length s)] ;; done (VStr s)
  | _ => fault Library
  end.
(* Where T has no name the object x says its type: a look at the store before
   the storage is asked for, which takes nothing (NativeCxxMachine.make_unique). *)
Definition make_unique (t : rty) (r : rv) : prog value :=
  u <- match t with RAny => M <- Remember ; done (type_at M r) | _ => done t end ;
  acquire [Object u] ;; v <- into t r ; done (VUniq (Some v)).
Definition make_shared : prog value := acquire [Shared] ;; n <- issue ; done (VShared (Some n)).
Definition ordering (f : comparison -> bool) (v : value) : prog value :=
  match v with VOrder c => done (VBool (f c)) | _ => fault Library end.
Definition bit_width (v : value) : prog value :=
  match v with
  | VInt (KU _) z => done (VInt (KI 32) (if Z.eqb z 0 then 0 else Z.log2 z + 1)%Z)
  | _ => fault Library
  end.
Definition limit_max (t : rty) : prog value :=
  match t with
  | RInt (KU b) => done (VInt (KU b) (2 ^ b - 1)%Z)
  | RInt (KI b) => done (VInt (KI b) (2 ^ (b - 1) - 1)%Z)
  | _ => fault Library
  end.
Definition extremum (larger : bool) (x y : value) : prog value :=
  match x, y with
  | VInt k a, VInt l b =>
      if ikind_eqb k l then done (VInt k (if larger then Z.max a b else Z.min a b)) else fault Library
  | _, _ => fault Library
  end.
Definition overflowing (op : binop) (a b out : value) : prog value :=
  match a, b, out with
  | VInt _ x, VInt _ y, VPtr (Some p) =>
      old <- peek p ;
      match old with
      | VInt k _ | VUninit k =>
          let z := match op with BAdd => x + y | BSub => x - y | _ => x * y end%Z in
          store false p (VInt k (convert k z)) ;; done (VBool (negb (in_kind k z)))
      | _ => fault Library
      end
  | _, _, _ => fault Library
  end.
Definition swap (a b : rv) : prog rv :=
  match a, b with
  | RLoc p, RLoc q =>
      x <- load p ; y <- load q ;
      store (negb (is_scalar y) && negb (Nat.eqb (root p) (root q))) p y ;;
      store (negb (is_scalar x)) q x ;; done (RVal VUnit)
  | _, _ => fault Library
  end.
(* The two ranges have as many elements as the count allows for. *)
Fixpoint merged (count : nat) (less : place -> place -> prog bool) (p q : place) (i j : nat)
    (xs ys : list value) : prog (list value) :=
  match count with
  | O => fault Library
  | S count =>
      match xs, ys with
      | [], _ => done ys
      | _, [] => done xs
      | x :: xs', y :: ys' =>
          a <- part p (PIdx i) ; b <- part q (PIdx j) ;
          c <- less b a ;
          if c then r <- merged count less p q i (S j) xs ys' ; done (y :: r)
          else r <- merged count less p q (S i) j xs' ys ; done (x :: r)
      end
  end.
Fixpoint push_all (p : place) (xs : list value) : prog unit :=
  match xs with
  | [] => done tt
  | x :: xs => append p (fun _ => copy x) ;; push_all p xs
  end.
(* [alg.merge] requires the later element not to precede the earlier one.
   The probe runs the actual comparison, including the projections, on a
   private copy of the state at this point. *)
Definition pair_test (less : place -> place -> prog bool) (p : place) (j i : nat) : prog bool :=
  b <- part p (PIdx j) ; a <- part p (PIdx i) ; less b a.
Definition inspect_range (less : place -> place -> prog bool) (p : place) (n : nat) : prog unit :=
  fun k => Inspect (fun _ => k tt) (fun i j =>
    if Nat.leb i j && Nat.ltb j n then Some (pair_test less p j i (fun b => Return (RVal (VBool b)))) else None).
Definition merge (less : place -> place -> prog bool) (a b out : rv) : prog rv :=
  match a, b, out with
  | RLoc p, RLoc q, RVal (VPtr (Some o)) =>
      x <- load p ; y <- load q ; z <- load o ;
      match x, y, z with
      | VVec _ xs, VVec _ ys, VVec t zs =>
          inspect_range less p (List.length xs) ;; inspect_range less q (List.length ys) ;;
          r <- merged (S (List.length xs + List.length ys)) less p q 0 0 xs ys ;
          push_all o r ;; done (RVal VUnit)
      | _, _, _ => fault Library
      end
  | _, _, _ => fault Library
  end.

(* Statements. A loop is stepped until its turn ends with a way to leave. *)
Definition repeat (condition : prog bool) (body last : prog control) : prog control := fun k =>
  Loop (condition (fun go =>
    if go then body (fun c => match c with
      | CBreak => Turn (Some CNext)
      | CReturn r => Turn (Some (CReturn r))
      | CNext | CContinue => last (fun _ => Turn None) end)
    else Turn (Some CNext))) k.
Fixpoint for_each (ps : list place) (body : place -> prog control) : prog control :=
  match ps with
  | [] => done CNext
  | p :: ps =>
      c <- body p ;
      match c with
      | CBreak => done CNext
      | CReturn r => done (CReturn r)
      | CNext | CContinue => for_each ps body
      end
  end.
Definition span_places (p : place) (f n : nat) : prog (list place) :=
  match NativeCxxValue.path p with
  | PNull :: _ =>
      match p, f, n with
      | Place 0 None [PNull], 0, 0 => done []
      | _, _, _ => fault Access
      end
  | _ => q <- part p (PIdx 0) ;
      done (map (fun i => Place (root p) (version q) (NativeCxxValue.path p ++ [PIdx i])) (seq f n))
  end.
Definition elements (r : rv) : prog (list place) :=
  match r with
  | RVal (VSpan p f n) => span_places p f n
  | RVal _ => fault Library
  | RLoc p | RMove p =>
      v <- load p ; q <- part p (PIdx 0) ;
      match v with
      | VVec _ xs => done (map (fun i => Place (root p) (version q) (NativeCxxValue.path p ++ [PIdx i])) (seq 0 (List.length xs)))
      | VMap _ _ _ rows => done (map (fun i => Place (root p) (version q) (NativeCxxValue.path p ++ [PRow i])) (seq 0 (List.length rows)))
      | VSpan o f n => span_places o f n
      | _ => fault Library
      end
  end.
Definition members_of (p : place) : prog (list place) :=
  v <- load p ; match v with VObj _ fs => done (map (fun f => member p (fst f)) fs) | _ => fault Library end.
Definition then_ (m : prog control) (k : prog control) : prog control :=
  c <- m ; match c with CNext => k | _ => done c end.
Fixpoint run_groups (groups : list (prog control)) : prog control :=
  match groups with
  | [] => done CNext
  | g :: gs => c <- g ; match c with CNext => run_groups gs | CBreak => done CNext | _ => done c end
  end.
Fixpoint select (v : value) (groups : list (list (option value) * prog control)) : option (list (prog control)) :=
  match groups with
  | [] => None
  | (ls, g) :: gs =>
      if existsb (fun l => match l with
           | Some w => match same_value v w with Some true => true | _ => false end | None => false end) ls
      then Some (g :: map snd gs) else select v gs
  end.
Fixpoint select_default (groups : list (list (option value) * prog control)) : list (prog control) :=
  match groups with
  | [] => []
  | (ls, g) :: gs =>
      if existsb (fun l => match l with None => true | Some _ => false end) ls
      then g :: map snd gs else select_default gs
  end.
Definition switch (v : value) (groups : list (list (option value) * prog control)) : prog control :=
  match select v groups with Some gs => run_groups gs | None => run_groups (select_default groups) end.
End Layout.

(* Operands. An operand is a constant, the name of an object or an action, and
   it may name an object to be moved from. One that rests is said to do
   nothing: to hand on, in no step, a value that no store decides. An operand
   of which that is true is settled; NativeUnrSource says it of the forms it
   is true of (NativeUnrOrder.rests_settled). *)
Record operand := Operand { kind : role; spends : bool; rests : bool; act : prog rv }.
Definition settled (u : operand) : Prop := rests u = true -> exists r, forall k : rv -> command, act u k = k r.
(* The operands that may do something. *)
Fixpoint working (us : list operand) : nat :=
  match us with [] => O | u :: us => if rests u then working us else S (working us) end.
Fixpoint concerned (us : list operand) : nat :=
  match us with [] => O | u :: us => match kind u with Constant => concerned us | _ => S (concerned us) end end.
Definition acts (u : operand) : bool := match kind u with NativeCxxOperands.Action => true | _ => spends u end.
(* Two operands have to do with one another when one acts or spends. *)
Definition interfere (us : list operand) : bool := match concerned us with S (S _) => existsb acts us | _ => false end.
Fixpoint in_turn {A} (us : list operand) (k : list rv -> prog A) : prog A :=
  match us with [] => k [] | u :: us => r <- act u ; in_turn us (fun rs => k (r :: rs)) end.
Fixpoint each {A} (us : list (nat * operand)) (got : list (nat * rv)) (k : list (nat * rv) -> prog A) : prog A :=
  match us with [] => k got | (i, u) :: us => r <- act u ; each us ((i, r) :: got) k end.
Definition in_any_order {A} (choice : nat) (us : list operand) (k : list rv -> prog A) : prog A :=
  each (ordered (List.length us) choice (indexed 0 us)) []
    (fun got => match gathered (List.length us) 0 got with Some rs => k rs | None => fault Control end).
(* The order of a braced list is fixed ([dcl.init.list]/4). Of another group
   the platform names the order where no operand is moved from. Where one is,
   the evaluator asks nobody and goes from left to right, and here the order is
   that of the pick (Arrange) if at most one operand may do something: every
   order then gives what the order as written gives (NativeUnrOrder). A group
   with a moved operand beside two that may do something is run as written, the
   one order of it the evaluator has an outcome for: that this is the outcome
   of its other orders is not proven. *)
Definition operands {A} (braced : bool) (us : list operand) (k : list rv -> prog A) : prog A :=
  if interfere us && negb braced then
    if existsb spends us then
      if Nat.leb (working us) 1 then fun c => Arrange (fun n => in_any_order n us k c) else in_turn us k
    else n <- choose ; in_any_order n us k
  else in_turn us k.
(* The conservative check for unsequenced changes in the caller. *)
Definition unsequenced (u : operand) : operand :=
  match kind u with
  | NativeCxxOperands.Action =>
      Operand (kind u) (spends u) false (fun k => Remember (fun M => act u (fun r => Unchanged M (k r))))
  | _ => u end.
(* Mirror NativeCxxOperands.operator_operand. A name read in its turn may
   depend on a preceding call, so do not mark it as resting. *)
Definition operator_operand (calls : bool) (u : operand) : operand :=
  if calls then Operand (kind u) (spends u) false (r <- act u ; v <- read r ; done (RVal v))
  else unsequenced u.
