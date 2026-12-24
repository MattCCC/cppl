(* The constructs ordered_table.hpp is written in, as programs of
   NativeUnrTableMachine: which objects each reads and writes, what it asks of
   the platform, and where it has no meaning. Each follows the definition
   NativeCxxHeap gives for the same construct (named in the comments), with
   the first undefined operation a Fault named after the rule it breaks; the
   values are computed by the functions of NativeCxxMachine, the ones
   NativeUnrLibrary uses for the library map, so that a key and a mapped value
   are converted here exactly as there.

   Deliberately narrower than NativeCxxHeap, never wider: a pointer is only
   ever to a node or into one, there is no pointer arithmetic, and a string or
   vector made from a pair of iterators has no rule (`initialize`).

   Values that hold a table. The rows of a table lie in its nodes, so a value
   of client code that holds a table (a class with a table for a member, in a
   row of another table or in a cell) holds, where the library map has the
   rows, the owner of the root: `planted o k w root`, a map with the one row
   (root, unit). Every map inside a value of this machine is planted; the
   types stay where NativeUnrLibrary has them. Three operations on values
   follow from it and differ from NativeCxxMachine only at a map:
   - `vacated` is `moved_from`, which leaves a table without a root;
   - `copy` is `copy`: the same needs in the same order, asked one after the
     other (`duplicate`), and for a table the text of its copy constructor,
     whose nodes are the `Row` needs. The requests of one copy are those of
     one operation (`TOpen`), as the one `Acquire` of the library is; inside a
     copy in progress (`batch`) they go on in it;
   - the end of a value is `TDelete`.
   Where a later part of a copy fails, the parts already copied are not ended
   here: their nodes stay in storage. A release has no event and no request
   depends on it, so nothing a client can see differs. *)
From Stdlib Require Import ZArith List String Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeUnrTarget NativeUnrBufferMachine
  NativeUnrTableMachine.
Import ListNotations.
Local Open Scope list_scope.

(* A program is given what to do with its result. *)
Definition tprog (A : Type) : Type := (A -> tcommand) -> tcommand.
Definition done {A} (a : A) : tprog A := fun k => k a.
Definition sequel {A B} (m : tprog A) (f : A -> tprog B) : tprog B := fun k => m (fun a => f a k).
Definition fault {A} (op : NativeUnrTarget.operation) : tprog A := fun _ => TStuck op.
Definition throw {A} (e : exception_kind) : tprog A := fun _ => TRaise e.
Definition abort {A} : tprog A := fun _ => TAbort.

Declare Scope tprog_scope.
Delimit Scope tprog_scope with tprog.
Notation "x <- m ; k" := (sequel m (fun x => k)) (at level 61, m at next level, right associativity) : tprog_scope.
Notation "m ;; k" := (sequel m (fun _ => k)) (at level 61, right associativity) : tprog_scope.
Local Open Scope tprog_scope.

Definition given {A} (op : NativeUnrTarget.operation) (o : option A) : tprog A :=
  match o with Some a => done a | None => fault op end.
Definition load (l : spot) : tprog value := TLoad l.
Definition peek (l : spot) : tprog value := TPeek l.
Definition store (structural : bool) (l : spot) (v : value) : tprog unit := fun k => TWrite structural l v (k tt).
(* Storage, asked at the client's clock or as the next requests of the copy in progress. *)
Definition acquire (batch : bool) (ds : list need) : tprog unit := fun k =>
  if batch then TRequestIn ds (k tt) else TRequest ds (k tt).
Definition house (v : value) : tprog nat := TPlace v.
Definition delete (v : value) : tprog unit := fun k => TDelete v (k tt).
Definition call (batch : bool) (T : instance) (i : positive) (args : list hrv) : tprog hrv := TCall batch T i args.

(* Scopes. *)
Definition with_auto {A} (v : value) (m : spot -> tprog A) : tprog A := fun k =>
  TBegin v (fun p => m (Auto p) (fun a => TLeave (k a))).
Definition quiet {A} (m : tprog A) : tprog A := fun k => TEnter TNoexcept (m (fun a => TLeave (k a))).
(* NativeCxxHeap.unwinding: what `last` ends is ended where m throws ([except.ctor]). *)
Definition unwinding {A} (last : tprog unit) (m : tprog A) : tprog A := fun k =>
  TEnter (TCleanup (last (fun _ => TResume))) (m (fun a => TLeave (k a))).
(* NativeCxxMachine.destroying: `last` runs on both ways out. *)
Definition destroying {A} (last : tprog unit) (m : tprog A) : tprog A := fun k =>
  TEnter (TCleanup (last (fun _ => TResume))) (m (fun a => TLeave (last (fun _ => k a)))).
(* NativeCxxHeap.local: an object of the function; one that owns a node deletes it at the end of its scope. *)
Definition local {A} (v : value) (m : spot -> tprog A) : tprog A :=
  match v with
  | VUniq _ => with_auto v (fun l => destroying (w <- peek l ; delete w) (m l))
  | _ => with_auto v m
  end.
Definition located {A} (r : hrv) (m : spot -> tprog A) : tprog A :=
  match r with HVal v => with_auto v m | HLoc l | HMove l => m l end.

Definition read (r : hrv) : tprog value :=
  match r with HVal v => done v | HLoc l | HMove l => load l end.

(* Places. *)
Fixpoint spot_place (l : spot) : place := match l with Auto p | Slot p | Raw p => p | Seen l => spot_place l end.
Fixpoint member_spot (l : spot) (s : sym) : spot :=
  match l with
  | Auto p => Auto (member p s) | Slot p => Slot (member p s) | Raw p => Raw (member p s)
  | Seen l => Seen (member_spot l s)
  end.
Definition members_of (l : spot) : tprog (list spot) :=
  v <- load l ; match v with VObj _ fs => done (map (fun f => member_spot l (fst f)) fs) | _ => fault Access end.

(* ------------------------------------------------------------------------ *)
(* Values that hold a table. *)
Definition planted (o : option sym) (k w : rty) (root : value) : value := VMap o k w [(root, VUnit)].

(* NativeCxxMachine.moved_from. *)
Fixpoint vacated (v : value) : value :=
  let fields := fix fields (fs : list (sym * value)) : list (sym * value) :=
    match fs with [] => [] | (f, x) :: fs => (f, vacated x) :: fields fs end in
  match v with
  | VVec t _ => VVec t []
  | VStr _ => VStr ""
  | VMap o k w _ => planted o k w (VUniq None)
  | VShared _ => VShared None
  | VUniq _ => VUniq None
  | VOpt t o => VOpt t (option_map vacated o)
  | VExp t e g x => VExp t e g (vacated x)
  | VUnexpected x => VUnexpected (vacated x)
  | VAlt i x => VAlt i (vacated x)
  | VObj c fs => if Pos.eqb c s_pair then VObj c (fields fs) else VMoved
  | _ => if is_scalar v then v else VMoved
  end.

(* NativeCxxValue.copying and owns_storage of what a value shows, as far as
   the value itself tells: the rows of a table are in its nodes. *)
Fixpoint duplicable (v : value) : copy_result :=
  let all := fix all (vs : list value) := match vs with
    | [] => CopyOk
    | v :: vs => match duplicable v with CopyOk => all vs | r => r end end in
  let fields := fix fields (fs : list (sym * value)) := match fs with
    | [] => CopyOk
    | (_, v) :: fs => match duplicable v with CopyOk => fields fs | r => r end end in
  match v with
  | VObj _ fs => fields fs
  | VVec _ vs | VInit vs => all vs
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v => duplicable v
  | VUniq None => CopyEmptyBox
  | VUniq (Some (VPtr _)) => CopyMoved
  | VUniq (Some v) => duplicable v
  | VMoved | VUninit _ => CopyMoved
  | _ => CopyOk
  end.
Fixpoint stores (v : value) : bool :=
  let all := fix all (vs : list value) := match vs with
    | [] => false | v :: vs => stores v || all vs end in
  let fields := fix fields (fs : list (sym * value)) := match fs with
    | [] => false | (_, v) :: fs => stores v || fields fs end in
  match v with
  | VObj _ fs => fields fs
  | VVec _ vs => match vs with [] => false | _ => true end
  | VInit vs => all vs
  | VStr s => match s with EmptyString => false | _ => true end
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v => stores v
  | VUniq _ => true
  | VMap _ _ _ [(VUniq None, _)] => false
  | VMap _ _ _ _ => true
  | _ => false
  end.

(* What the library has to know of the class to copy a table: an object of
   it, and the number of its copy constructor. *)
Record shape := Shape { table_class : sym; root_field : sym; copy_constructor : positive }.

Section Copies.
Variable F : shape.

(* The copy of a value inside a copy in progress: what NativeCxxMachine.
   copy_demands lists, asked in its order; a table is copied by the text. *)
Fixpoint duplicate (v : value) : tprog value :=
  let all := fix all (vs : list value) : tprog (list value) := match vs with
    | [] => done []
    | v :: vs => x <- duplicate v ; xs <- all vs ; done (x :: xs) end in
  let fields := fix fields (fs : list (sym * value)) : tprog (list (sym * value)) := match fs with
    | [] => done []
    | (f, v) :: fs => x <- duplicate v ; xs <- fields fs ; done ((f, x) :: xs) end in
  match v with
  | VStr s => acquire true [Text (String.length s)] ;; done v
  | VObj c fs => gs <- fields fs ; done (VObj c gs)
  | VVec t vs => acquire true [Elements t (List.length vs)] ;; xs <- all vs ; done (VVec t xs)
  | VInit vs => xs <- all vs ; done (VInit xs)
  | VOpt t (Some v) => x <- duplicate v ; done (VOpt t (Some x))
  | VExp t e g v => x <- duplicate v ; done (VExp t e g x)
  | VUnexpected v => x <- duplicate v ; done (VUnexpected x)
  | VAlt i v => x <- duplicate v ; done (VAlt i x)
  | VUniq None => throw InvalidBoxFailure
  | VUniq (Some (VPtr _)) => fault Access
  | VUniq (Some v) => acquire true [Object (object_type v)] ;; x <- duplicate v ; done (VUniq (Some x))
  | VMap o k w [(root, VUnit)] =>
      with_auto (VObj (table_class F) [(root_field F, root)]) (fun l =>
        r <- call true (Instance k w o) (copy_constructor F) [HLoc l] ; x <- read r ;
        match x with
        | VObj _ [(_, fresh)] => done (planted o k w fresh)
        | _ => fault Construct
        end)
  | VMap _ _ _ _ => fault Construct
  | VMoved | VUninit _ => fault Access
  | _ => done v
  end.

(* NativeCxxMachine.copy. *)
Definition copy (batch : bool) (v : value) : tprog value :=
  if batch then duplicate v
  else match duplicable v with
       | CopyOk => if stores v then fun k => TOpen (duplicate v k) else done v
       | CopyEmptyBox => fun k => TOpen (duplicate v k)
       | CopyMoved => fault Access
       end.
(* NativeCxxMachine.obtain: a prvalue becomes the object, an lvalue is copied,
   an xvalue is moved from. *)
Definition obtain (batch : bool) (r : hrv) : tprog value :=
  match r with
  | HVal v => done v
  | HLoc l => v <- load l ; copy batch v
  | HMove l => v <- load l ; if is_scalar v then done v else store false l (vacated v) ;; done v
  end.
(* NativeCxxHeap.hobtain: moving a unique_ptr leaves it empty, and a value
   that holds one has no copy. *)
Definition obtain_own (batch : bool) (r : hrv) : tprog value :=
  match r with
  | HVal v => done v
  | HLoc l => v <- load l ; if holds_unique_ptr v then fault Construct else copy batch v
  | HMove l => v <- load l ;
      match v with
      | VUniq _ => store false l (VUniq None) ;; done v
      | _ => if is_scalar v then done v else store false l (vacated v) ;; done v
      end
  end.

Section Layout.
Variable layout : sym -> option (list (sym * rty * option value)).

(* NativeCxxMachine.initialize, without the string or vector made from a pair
   of iterators. *)
Definition initialize (batch : bool) (t : rty) (v : value) : tprog value :=
  match t, v with
  | RStr, VInit [VIter _ O; VIter _ _] | RVec _, VInit [VIter _ O; VIter _ _] => fault Construct
  | RVec u, VInit (_ :: _) => w <- given Construct (coerce layout conversion_depth t v) ; copy batch w
  | _, _ => given Construct (coerce layout conversion_depth t v)
  end.
(* NativeCxxMachine.into: a member of a pair from an expression. A std::span is none. *)
Definition into (batch : bool) (t : rty) (r : hrv) : tprog value :=
  match t, r with
  | RSpan, (HLoc _ | HMove _) => fault Construct
  | _, _ => v <- obtain batch r ; initialize batch t v
  end.
(* NativeCxxHeap.hinto: an object of a member function from an expression. *)
Definition into_own (batch : bool) (t : rty) (r : hrv) : tprog value :=
  v <- obtain_own batch r ; initialize batch t v.

Definition store_converted (l : spot) (v : value) : tprog unit :=
  old <- peek l ; w <- given Construct (adapt layout old v) ; store (negb (is_scalar w)) l w.
(* NativeCxxHeap.hassign: to a unique_ptr it is reset(source.release()). *)
Definition assign_to (batch : bool) (l : spot) (r : hrv) : tprog hrv :=
  v <- obtain_own batch r ; old <- peek l ;
  match old with
  | VUniq _ => store false l v ;; delete old ;; done (HLoc l)
  | _ => store_converted l v ;; done (HLoc l)
  end.

(* Operators. *)
Definition truthy (v : value) : tprog bool :=
  match v with
  | VInt KLiteral _ => fault Integer
  | VInt _ z => done (negb (Z.eqb z 0))
  | VPtr p => done match p with Some _ => true | None => false end
  | VOpt _ o => done match o with Some _ => true | None => false end
  | VExp _ _ g _ => done g
  | VUniq o => done match o with Some _ => true | None => false end
  | _ => fault Construct
  end.
Definition truth (r : hrv) : tprog bool := v <- read r ; truthy v.
Definition integer (o : option (ikind * Z)) : tprog value :=
  match o with Some (k, z) => done (VInt k z) | None => fault Integer end.
(* Two pointers to nodes are compared with a look at what they point to. *)
Definition same_pointer (a b : option place) : tprog bool :=
  match a, b with
  | Some p, Some q => _ <- peek (Slot p) ; _ <- peek (Slot q) ; done (same_place p q)
  | None, None => done true
  | _, _ => done false
  end.
Definition equality (x y : value) : tprog bool :=
  match x, y with
  | VInt k a, VInt l b =>
      match arith BEq k a l b with Some (_, z) => done (Z.eqb z 1) | None => fault Integer end
  | VPtr a, VPtr b => same_pointer a b
  | _, _ => fault Library
  end.
Definition binary (op : binop) (x y : value) : tprog value :=
  match op with
  | BEq => b <- equality x y ; done (VBool b)
  | BNe => b <- equality x y ; done (VBool (negb b))
  | BSpaceship | BLogAnd | BLogOr => fault Integer
  | _ => match x, y with
         | VInt k a, VInt l b => integer (arith op k a l b)
         | _, _ => fault Integer
         end
  end.
(* NativeCxxHeap.combine: the defaulted comparison of two iterators compares their pointers. *)
Definition combine (op : binop) (x y : value) : tprog value :=
  match op with
  | BEq | BNe => match pointer_members x y with Some (p, q) => binary op p q | None => binary op x y end
  | _ => binary op x y
  end.
(* NativeCxxMachine.prefix_unary. *)
Definition unary (op : unop) (v : value) : tprog value :=
  match op, v with
  | UNeg, VInt k z => integer (negate k z)
  | UCompl, VInt k z => integer (complement k z)
  | UNot, _ => b <- truthy v ; done (VBool (negb b))
  | _, _ => fault Integer
  end.
Definition compound (op : binop) (l : spot) (r : hrv) : tprog hrv :=
  y <- read r ; x <- load l ; z <- binary op x y ; store_converted l z ;; done (HLoc l).
Definition cast (t : rty) (v : value) : tprog value :=
  match t, v with
  | RInt k, VInt KLiteral _ => fault Integer
  | RInt k, VInt _ z | RInt k, VEnum _ z => done (VInt k (convert k z))
  | _, _ => fault Integer
  end.

(* What [expr.cond] does to the arm it takes: NativeCxxSemantics.take_arm. *)
Definition take_arm (batch : bool) (rule : arm_rule) (copy : arm_copy) (m : tprog hrv) : tprog hrv :=
  let settle (r : hrv) :=
    match copy, r with
    | CopyNone, _ | CopyUnknown, HVal _ => done r
    | CopyValue, _ => v <- obtain batch r ; done (HVal v)
    | CopyUnknown, _ => fault Construct
    end in
  match rule with
  | ArmSame => match copy with CopyNone => m | _ => r <- m ; settle r end
  | ArmValue v => done (HVal v)
  | ArmConvert k c =>
      r <- m ; v <- read r ;
      match v with VInt l z => if ikind_eqb k l then done (HVal (VInt c (convert c z))) else fault Integer | _ => fault Integer end
  | ArmUnknown =>
      r <- m ; v <- match r with HVal v => done v | HLoc l | HMove l => peek l end ;
      match v with VInt _ _ | VEnum _ _ | VUninit _ => fault Integer | _ => settle r end
  | ArmRefused => fault Construct
  end.
End Layout.
End Copies.

(* Pointers: NativeCxxHeap.pointed, dereference_heap, hmethod "get" and
   std::addressof. A pointer is to a node or into one. *)
Definition pointed (v : value) : tprog place :=
  match v with
  | VPtr (Some q) | VUniq (Some (VPtr (Some q))) => done q
  | _ => fault Access
  end.
Definition dereference (r : hrv) : tprog hrv :=
  v <- read r ; match v with VObj _ _ => fault Access | _ => q <- pointed v ; done (HLoc (Slot q)) end.
Definition get (r : hrv) : tprog hrv :=
  v <- read r ;
  match v with
  | VUniq None => done (HVal (VPtr None))
  | VUniq (Some (VPtr q)) => done (HVal (VPtr q))
  | _ => fault Library
  end.
(* The arguments a pack stands for, before the arguments that follow it. *)
Definition splice (rs rest : list hrv) : list hrv := rs ++ rest.
(* The class an object is of, compared with the class a member function belongs to. *)
Definition same_class (c d : sym) : bool := Pos.eqb c d.
Definition address (r : hrv) : tprog hrv :=
  match r with HLoc (Slot p) => done (HVal (VPtr (Some p))) | _ => fault Access end.

(* Less{}(a, b). std::less on integers is NativeUnrLibrary.natural_order; an
   order of the program is asked. *)
Definition natural_less (x y : value) : tprog bool :=
  match x, y with
  | VInt k a, VInt l b => if ikind_eqb k l then done (Z.ltb a b) else fault Library
  | _, _ => fault Library
  end.
Definition order (T : instance) (a b : hrv) : tprog bool :=
  match i_order T with
  | None => x <- read a ; y <- read b ; natural_less x y
  | Some c => TAsk c a b
  end.
(* std::make_unique<Node>(args...): NativeCxxHeap.make_node. What it asks is
   the platform's node of a row of this instance; then the constructor, then
   the object in a cell of its own. *)
Definition make_node (batch : bool) (T : instance) (i : positive) (rs : list hrv) : tprog value :=
  acquire batch [Row (i_key T) (i_value T)] ;; r <- call batch T i rs ; v <- read r ; a <- house v ; done (owner a).

(* Statements. A loop is stepped until its turn ends with a way to leave. *)
Definition repeat (condition : tprog bool) (body last : tprog hcontrol) : tprog hcontrol := fun k =>
  TLoop (condition (fun go =>
    if go then body (fun c => match c with
      | HBreak => TTurn (Some HNext)
      | HReturn r => TTurn (Some (HReturn r))
      | HNext | HContinue => last (fun _ => TTurn None) end)
    else TTurn (Some HNext))) k.
Definition then_ (m : tprog hcontrol) (k : tprog hcontrol) : tprog hcontrol :=
  c <- m ; match c with HNext => k | _ => done c end.
