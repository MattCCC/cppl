(* Copying, moving, assigning and comparing an object as C++ says it, as
   programs of NativeUnrTableMachine: member by member in the order of
   declaration ([class.copy.ctor], [class.copy.assign], [class.eq]), the types
   of the library as the standard states them, and a special member that a
   class writes itself by a call of its text (NativeUnrSpecialSource). They
   replace the one step in which NativeCxxMachine copies, moves and compares a
   whole value, and `duplicate` and `vacated` of NativeUnrTableLibrary.

   A Box. The object it owns is a cell of `blocks`, and its std::unique_ptr is
   NativeCxxHeap.owner of that cell, as a node of a table is. A cell begins
   when the storage is granted (`vacant`) and is given back when the object
   ends or its construction throws. The array of a vector and the characters of
   a string have no cell, here as in every machine of the tree: they belong to
   the value, and that the library gives them back is the standard's word.

   Recursion. Each program follows the value it has read down to the next Box
   and there calls the function the class writes, which the machine enters when
   it gets there. So an object of any depth is copied, and no program carries
   a bound.

   What was made before an exception ends in reverse order ([except.ctor]):
   every part is under a cleanup while the parts after it are made. *)
From Stdlib Require Import ZArith List String Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxHeap NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require Import NativeUnrTableLibrary.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

(* The special members a class writes itself, by their numbers in the function
   table. None: the class defaults the member or does not declare it, and the
   implicit one is run. *)
Record written := Written {
  w_copy : option positive; w_move : option positive;
  w_copy_assign : option positive; w_move_assign : option positive;
  w_equal : option positive }.
Definition writes_nothing : written := Written None None None None None.
(* Box<T>: the machine's types do not keep T. Its one use, std::make_unique<T>(x),
   takes it from the object x, which is a T: the kernel has no derived class. *)
Definition of_any : instance := Instance RAny RAny None.

Fixpoint part_spot (l : spot) (st : step) : spot :=
  let part p := Place (root p) (version p) (NativeCxxValue.path p ++ [st]) in
  match l with
  | Auto p => Auto (part p) | Slot p => Slot (part p) | Raw p => Raw (part p)
  | Seen l => Seen (part_spot l st)
  end.
(* Two references name one object if they name the same place of the same store. *)
Fixpoint same_spot (a b : spot) {struct a} : bool :=
  match a with
  | Seen a => same_spot a b
  | _ => (fix with_ b := match b with
      | Seen b => with_ b
      | _ => match a, b with
             | Auto p, Auto q | Slot p, Slot q | Raw p, Raw q => same_place p q
             | _, _ => false end
      end) b
  end.
(* The storage without an object in it is given back. *)
Definition unhouse (a : nat) : tprog unit := fun k => TDrop a (k tt).
(* An object of a function: it ends with its scope on both ways out. *)
Definition scoped {A} (v : value) (m : spot -> tprog A) : tprog A :=
  with_auto v (fun l => destroying (w <- peek l ; delete w) (m l)).

(* The std::unique_ptr of the root of the table that lies at l: a table in a
   value is the map whose one row holds it (NativeUnrTableLibrary.planted). *)
Definition root_spot (l : spot) : spot := part_spot (part_spot l (PRow 0)) (PField s_first).

Section Members.
Variable W : sym -> written.
Variable F : shape.                                          (* of a table: NativeUnrTableLibrary *)
Variable table_assignment : positive.                        (* the move assignment OrderedTable writes *)
Variable layout : sym -> option (list (sym * rty * option value)).

(* ------------------------------------------------------------------------ *)
(* Copy construction, inside a copy in progress. v is the object that was read;
   what a Box in it owns is read where it lies. *)
Fixpoint clone (v : value) : tprog value :=
  let all := fix all (vs : list value) : tprog (list value) := match vs with
    | [] => done []
    | v :: vs => x <- clone v ; xs <- unwinding (delete x) (all vs) ; done (x :: xs) end in
  let fields := fix fields (fs : list (sym * value)) : tprog (list (sym * value)) := match fs with
    | [] => done []
    | (f, v) :: fs => x <- clone v ; xs <- unwinding (delete x) (fields fs) ; done ((f, x) :: xs) end in
  match v with
  | VStr s => acquire true [Text (String.length s)] ;; done v
  | VObj c fs =>
      match w_copy (W c) with
      | Some i => r <- call true of_any i [HVal v] ; read r
      | None => gs <- fields fs ; done (VObj c gs)
      end
  (* The array, then the elements in order ([uninitialized.copy]). *)
  | VVec t vs => acquire true [Elements t (List.length vs)] ;; xs <- all vs ; done (VVec t xs)
  | VInit vs => xs <- all vs ; done (VInit xs)
  | VOpt t (Some v) => x <- clone v ; done (VOpt t (Some x))
  | VExp t e g v => x <- clone v ; done (VExp t e g x)
  | VUnexpected v => x <- clone v ; done (VUnexpected x)
  | VAlt i v => x <- clone v ; done (VAlt i x)
  | VMap o k w [(root, VUnit)] =>
      with_auto (VObj (table_class F) [(root_field F, root)]) (fun l =>
        r <- call true (Instance k w o) (copy_constructor F) [HLoc l] ; x <- read r ;
        match x with VObj _ [(_, fresh)] => done (planted o k w fresh) | _ => fault Construct end)
  | VMap _ _ _ _ => fault Construct
  | VUniq _ => fault Construct                     (* no std::unique_ptr has a copy *)
  | VMoved | VUninit _ => fault Access
  | _ => done v
  end.
(* A copy asked at the client's clock is one operation; one inside a copy goes
   on in it. What owns no storage holds no Box, and its copy asks for nothing
   and is the same value (NativeUnrTableLibrary.copy). *)
Definition copy (batch : bool) (v : value) : tprog value :=
  if batch then clone v
  else if stores v then fun k => TOpen (clone v k)
  else match duplicable v with CopyOk => done v | _ => fault Access end.

(* ------------------------------------------------------------------------ *)
(* Move construction from the object v that lies at l: every part is looked at
   where it lies, so a source that has ended is a Fault. Nothing is asked and
   nothing thrown. Of a string, a vector and a table the storage changes hands
   and the source is left empty, as libstdc++ leaves it. *)
Fixpoint take (l : spot) (v : value) {struct v} : tprog value :=
  let fields := fix fields (fs : list (sym * value)) : tprog (list (sym * value)) := match fs with
    | [] => done []
    | (f, x) :: fs => y <- take (member_spot l f) x ; ys <- fields fs ; done ((f, y) :: ys) end in
  _ <- peek l ;
  match v with
  | VObj c fs =>
      match w_move (W c) with
      | Some i => r <- call true of_any i [HMove l] ; read r
      | None => ys <- fields fs ; done (VObj c ys)
      end
  | VOpt t (Some x) => y <- take (part_spot l PSome) x ; done (VOpt t (Some y))
  | VExp t e g x => y <- take (part_spot l (if g then PSome else PError)) x ; done (VExp t e g y)
  | VAlt i x => y <- take (part_spot l (PAlt i)) x ; done (VAlt i y)
  | VVec t _ => store false l (VVec t []) ;; done v
  | VStr _ => store false l (VStr EmptyString) ;; done v
  | VShared _ => store false l (VShared None) ;; done v
  | VUniq _ => store false l (VUniq None) ;; done v
  | VMap o k w _ => store false l (planted o k w (VUniq None)) ;; done v
  (* An unexpected carries an error just as expected does, but the
     expression has no public path to its member. Give the member an
     automatic location while its own move runs. It returns to the
     wrapper in its moved-from state, without ending it in between. *)
  | VUnexpected x =>
      pair <- with_auto x (fun p => y <- take p x ; z <- peek p ; done (y, z)) ;
      store false l (VUnexpected (snd pair)) ;; done (VUnexpected (fst pair))
  | VInit _ => fault Construct
  | VMoved | VUninit _ => fault Access
  | _ => done v
  end.
(* A new object from an expression. *)
Definition obtain (batch : bool) (r : hrv) : tprog value :=
  match r with
  | HVal v => done v
  | HLoc l => v <- load l ; copy batch v
  | HMove l => v <- load l ; take l v
  end.

(* std::make_unique<T>(r) ([unique.ptr.create], [expr.new]): storage for one T,
   then T from r in it; the storage is given back if that throws. *)
Definition make_unique (batch : bool) (r : hrv) : tprog value :=
  x <- match r with HVal v => done v | HLoc l | HMove l => load l end ;
  acquire batch [Object (object_type x)] ;;
  a <- house vacant ;
  y <- unwinding (unhouse a) (obtain batch r) ;
  store false (Slot (at_cell a)) y ;; done (owner a).

(* ------------------------------------------------------------------------ *)
(* Move assignment to the object `old` at l from the object v at m. What the
   target owns may hold the source: a part of the source that ended with the
   old value is a Fault when it is looked at. *)
Fixpoint give (l : spot) (old : value) (m : spot) (v : value) {struct v} : tprog unit :=
  let fields := fix fields (olds fs : list (sym * value)) {struct fs} : tprog unit := match fs, olds with
    | [], [] => done tt
    | (g, x) :: fs, (f, o) :: olds =>
        if Pos.eqb f g then give (member_spot l f) o (member_spot m g) x ;; fields olds fs else fault Construct
    | _, _ => fault Construct end in
  (* The old value ends, then the new one is made in its place
     ([variant.assign], [optional.assign], [expected.object.assign]). *)
  let replaced := delete old ;; w <- take m v ; store true l w in
  (* The storage changes hands and the old one, looked at after the source
     gave its own away, ends after that ([unique.ptr.single.asgn]). *)
  let handed := w <- take m v ; o <- peek l ; store true l w ;; delete o in
  (* What a vector or a string assigned to itself holds is not specified ([lib.types.movedfrom]). *)
  let swapped := if same_spot l m then fault Library else handed in
  _ <- peek m ;
  match old, v with
  | VObj c olds, VObj d fs =>
      if Pos.eqb c d then
        match w_move_assign (W c) with
        | Some i => _ <- call true of_any i [HLoc l; HMove m] ; done tt
        | None => fields olds fs
        end
      else fault Construct
  | VOpt _ (Some o), VOpt _ (Some x) => give (part_spot l PSome) o (part_spot m PSome) x
  | VOpt _ _, VOpt _ _ => replaced
  | VAlt i o, VAlt j x =>
      if Nat.eqb i j then give (part_spot l (PAlt i)) o (part_spot m (PAlt i)) x else replaced
  | VExp _ _ g o, VExp _ _ g' x =>
      if Bool.eqb g g' then give (part_spot l (if g then PSome else PError)) o (part_spot m (if g then PSome else PError)) x
      else replaced
  | VVec _ _, VVec _ _ | VStr _, VStr _ => swapped
  | VUniq _, VUniq _ | VShared _, VShared _ => handed
  (* The text of the table, on the two tables where they lie. *)
  | VMap o k z _, VMap _ _ _ _ => _ <- call true (Instance k z o) table_assignment [HLoc l; HMove m] ; done tt
  | _, _ => w <- given Construct (if is_scalar v then adapt layout old v else None) ; store false l w
  end.
(* An assignment in the text of a special member. The only lvalues such a text
   assigns from are a std::shared_ptr and a flag, whose copies ask for nothing;
   a new object is one of the function until it was moved from. *)
Definition assign_to (l : spot) (r : hrv) : tprog hrv :=
  match r with
  | HMove m => old <- peek l ; v <- load m ; give l old m v ;; done (HLoc l)
  | HVal v => scoped v (fun m => old <- peek l ; give l old m v ;; done (HLoc l))
  | HLoc m =>
      old <- peek l ; v <- load m ;
      match old, v with
      | VShared _, VShared _ | VInt KBool _, VInt KBool _ => store false l v ;; done (HLoc l)
      | _, _ => fault Construct
      end
  end.

(* ------------------------------------------------------------------------ *)
(* x == y: member by member until two differ, alternatives by their index and
   then their values, two vectors by their lengths and then their elements in
   order ([class.eq], [variant.relops], [optional.relops], [sequence.reqmts]). *)
Fixpoint compare (x y : value) {struct x} : tprog bool :=
  let all := fix all (xs ys : list value) : tprog bool := match xs, ys with
    | [], [] => done true
    | x :: xs, y :: ys => b <- compare x y ; if b then all xs ys else done false
    | _, _ => done false end in
  let fields := fix fields (xs ys : list (sym * value)) : tprog bool := match xs, ys with
    | [], [] => done true
    | (f, x) :: xs, (g, y) :: ys =>
        if Pos.eqb f g then b <- compare x y ; if b then fields xs ys else done false else fault Construct
    | _, _ => fault Construct end in
  match x, y with
  | VInt k a, VInt l b => if ikind_eqb k l then done (Z.eqb a b) else fault Integer
  | VEnum e a, VEnum f b => if Pos.eqb e f then done (Z.eqb a b) else fault Integer
  | VStr s, VStr t => done (String.eqb s t)
  | VObj c xs, VObj d ys =>
      if Pos.eqb c d then
        match w_equal (W c) with
        | Some i => r <- call true of_any i [HVal x; HVal y] ; truth r
        | None => fields xs ys
        end
      else fault Construct
  | VVec _ xs, VVec _ ys => if Nat.eqb (List.length xs) (List.length ys) then all xs ys else done false
  | VOpt _ None, VOpt _ None => done true
  | VOpt _ (Some x), VOpt _ (Some y) => compare x y
  | VOpt _ _, VOpt _ _ => done false
  | VAlt i x, VAlt j y => if Nat.eqb i j then compare x y else done false
  | VShared a, VShared b =>
      done match a, b with Some i, Some j => Nat.eqb i j | None, None => true | _, _ => false end
  | VPtr None, VPtr None => done true
  | VOrder a, VOrder b => done match a, b with Eq, Eq | Lt, Lt | Gt, Gt => true | _, _ => false end
  | VUnit, VUnit => done true
  | _, _ => fault Construct
  end.
End Members.
