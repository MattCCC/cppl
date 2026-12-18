(* Values, places and the store of the C++ subset of NativeCxxSyntax.

   An object is a value held in a cell. A place names an object or a part of
   one: the address of its cell and the steps down to the part. Addresses are
   never reused, so a place whose cell is gone reads as nothing, and a place
   that goes through a vector element, an optional, an alternative or an owned
   pointee also remembers the version of the cell it was made in: every
   structural change of the cell moves the version on, so a stale reference or
   iterator reads as nothing too. Reading nothing is undefined behavior in
   NativeCxxSemantics, which refuses more programs than C++ does, never fewer.

   Field, class and enumeration names are interned as numbers. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
Import ListNotations.

Definition sym := positive.

(* Integer types: bool, char, and signed or unsigned of a width. A literal
   operand of ?: whose other branch decides the type has no type of its own. *)
Inductive ikind : Type := KBool | KChar | KI (bits : Z) | KU (bits : Z) | KLiteral.

Definition ikind_eqb (a b : ikind) : bool :=
  match a, b with
  | KBool, KBool => true | KChar, KChar => true | KLiteral, KLiteral => true
  | KI x, KI y => Z.eqb x y | KU x, KU y => Z.eqb x y
  | _, _ => false
  end.

Inductive step : Type :=
| PField (f : sym)        (* a data member *)
| PAlt (i : nat)          (* the alternative a variant holds *)
| PIdx (i : nat)          (* an element of a vector or array *)
| PSome                   (* the value in an optional or expected *)
| PError                    (* the error in an expected *)
| POwn                    (* the object a unique_ptr owns *)
| PRow (i : nat)          (* an entry of a map *)
| PNull.                  (* no backing object, never a valid projection *)

(* Types after aliases and scopes are resolved. A template parameter, auto and
   everything else deduced from a value is RAny. *)
#[warnings="-register-all"]
Inductive rty : Type :=
| RInt (k : ikind) | REnum (e : sym) | RStr | RClass (c : sym) | RPair (a b : rty)
| RVec (t : rty) | ROpt (t : rty) | RExp (t e : rty) | RVariant (ts : list rty)
| RMap (order : option sym) (k v : rty)
| RPtr | RSpan | RUniq (t : rty) | RShared | ROrder | RUnit | RAny.

Record place := Place { root : nat; version : option nat; path : list step }.

#[warnings="-register-all"]
Inductive value : Type :=
| VInt (k : ikind) (z : Z)
| VEnum (e : sym) (z : Z)
| VStr (s : string)
| VObj (c : sym) (fields : list (sym * value))
| VVec (t : rty) (xs : list value)
| VOpt (t : rty) (o : option value)
| VExp (t e : rty) (good : bool) (v : value)   (* std::expected *)
| VUnexpected (v : value)
| VAlt (i : nat) (v : value)             (* std::variant *)
| VUniq (o : option value)               (* std::unique_ptr *)
| VShared (o : option nat)               (* std::shared_ptr to a tag; identity only *)
| VMap (order : option sym) (k v : rty) (rows : list (value * value))
| VPtr (p : option place)
| VRef (p : place)                       (* a reference member *)
| VSpan (p : place) (first count : nat)
| VIter (p : place) (i : nat)            (* into the container at p *)
| VOrder (c : comparison)                (* std::strong_ordering *)
| VInit (xs : list value)                (* a braced list not yet given a type *)
| VUnit
| VMoved                                  (* a moved-from object *)
| VUninit (k : ikind).                    (* an integer without a value *)

(* std::pair and the entries of a map. *)
Definition s_pair : sym := 1%positive.
Definition s_first : sym := 2%positive.
Definition s_second : sym := 3%positive.
Definition VPair (a b : value) : value := VObj s_pair [(s_first, a); (s_second, b)].

Fixpoint field_get (f : sym) (fs : list (sym * value)) : option value :=
  match fs with
  | [] => None
  | (g, v) :: fs => if Pos.eqb f g then Some v else field_get f fs
  end.
Fixpoint field_set (f : sym) (w : value) (fs : list (sym * value)) : option (list (sym * value)) :=
  match fs with
  | [] => None
  | (g, v) :: fs => if Pos.eqb f g then Some ((g, w) :: fs)
                    else option_map (cons (g, v)) (field_set f w fs)
  end.
Fixpoint list_set {A} (i : nat) (a : A) (l : list A) : option (list A) :=
  match i, l with
  | O, _ :: l => Some (a :: l)
  | S i, x :: l => option_map (cons x) (list_set i a l)
  | _, [] => None
  end.

Definition step_get (st : step) (v : value) : option value :=
  match st, v with
  | PField f, VObj _ fs => field_get f fs
  | PAlt i, VAlt j w => if Nat.eqb i j then Some w else None
  | PIdx i, VVec _ xs => nth_error xs i
  | PSome, VOpt _ (Some w) => Some w
  | PSome, VExp _ _ true w => Some w
  | PError, VExp _ _ false w => Some w
  | POwn, VUniq (Some w) => Some w
  | PRow i, VMap _ _ _ rows => option_map (fun r => VPair (fst r) (snd r)) (nth_error rows i)
  | _, _ => None
  end.
Definition step_set (st : step) (w v : value) : option value :=
  match st, v with
  | PField f, VObj c fs => option_map (VObj c) (field_set f w fs)
  | PAlt i, VAlt j _ => if Nat.eqb i j then Some (VAlt j w) else None
  | PIdx i, VVec t xs => option_map (VVec t) (list_set i w xs)
  | PSome, VOpt t (Some _) => Some (VOpt t (Some w))
  | PSome, VExp t e true _ => Some (VExp t e true w)
  | PError, VExp t e false _ => Some (VExp t e false w)
  | POwn, VUniq (Some _) => Some (VUniq (Some w))
  | PRow i, VMap o k v rows =>
      match w with
      | VObj _ [(_, a); (_, b)] => option_map (VMap o k v) (list_set i (a, b) rows)
      | _ => None
      end
  | _, _ => None
  end.

Fixpoint path_get (p : list step) (v : value) : option value :=
  match p with
  | [] => Some v
  | st :: p => match step_get st v with Some w => path_get p w | None => None end
  end.
Fixpoint path_set (p : list step) (w v : value) : option value :=
  match p with
  | [] => Some w
  | st :: p =>
      match step_get st v with
      | Some u => match path_set p w u with Some u' => step_set st u' v | None => None end
      | None => None
      end
  end.

Record cell := Cell { generation : nat; contents : value }.
(* The newest cell is first. *)
Record state := State { memory : list (nat * cell); next : nat }.

Fixpoint lookup (a : nat) (m : list (nat * cell)) : option cell :=
  match m with
  | [] => None
  | (b, c) :: m => if Nat.eqb a b then Some c else lookup a m
  end.
Fixpoint update (a : nat) (c : cell) (m : list (nat * cell)) : list (nat * cell) :=
  match m with
  | [] => []
  | (b, d) :: m => if Nat.eqb a b then (b, c) :: m else (b, d) :: update a c m
  end.

Definition current (p : place) (c : cell) : bool :=
  match version p with None => true | Some g => Nat.eqb g (generation c) end.

Definition fetch (m : list (nat * cell)) (p : place) : option value :=
  match lookup (root p) m with
  | Some c => if current p c then path_get (path p) (contents c) else None
  | None => None
  end.

(* A structural change moves the version on; overwriting a scalar does not. *)
Definition assign (structural : bool) (m : list (nat * cell)) (p : place) (w : value)
    : option (list (nat * cell)) :=
  match lookup (root p) m with
  | Some c =>
      if current p c then
        match path_set (path p) w (contents c) with
        | Some v => Some (update (root p) (Cell (if structural then S (generation c) else generation c) v) m)
        | None => None
        end
      else None
  | None => None
  end.

Definition is_dynamic (st : step) : bool := match st with PField _ => false | _ => true end.
Definition at_cell (a : nat) : place := Place a None [].
(* An empty span constructed from nullptr has no storage identity.
   The marker cannot be followed by step_get or written by step_set. *)
Definition null_origin := Place 0 None [PNull].
Definition null_span := VSpan null_origin 0 0.
(* p.st, made when the cell of p has generation g. *)
Definition extend (g : nat) (p : place) (st : step) : place :=
  Place (root p)
    (if is_dynamic st then match version p with None => Some g | v => v end else version p)
    (path p ++ [st]).
Definition member (p : place) (f : sym) : place := Place (root p) (version p) (path p ++ [PField f]).

Definition is_scalar (v : value) : bool :=
  match v with
  | VInt _ _ | VEnum _ _ | VPtr _ | VRef _ | VSpan _ _ _ | VIter _ _ | VOrder _ | VUnit => true
  | _ => false
  end.

(* What copying a value does, memberwise. An owned pointee is copied by Box,
   which throws when it has none; a moved-from object has no value here. *)
Inductive copy_result := CopyOk | CopyEmptyBox | CopyMoved.
Fixpoint copying (v : value) : copy_result :=
  let all := fix all (vs : list value) := match vs with
    | [] => CopyOk
    | v :: vs => match copying v with CopyOk => all vs | r => r end end in
  let fields := fix fields (fs : list (sym * value)) := match fs with
    | [] => CopyOk
    | (_, v) :: fs => match copying v with CopyOk => fields fs | r => r end end in
  let rows := fix rows (rs : list (value * value)) := match rs with
    | [] => CopyOk
    | (a, b) :: rs => match copying a with
        | CopyOk => match copying b with CopyOk => rows rs | r => r end | r => r end end in
  match v with
  | VObj _ fs => fields fs
  | VVec _ vs | VInit vs => all vs
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v => copying v
  | VUniq None => CopyEmptyBox
  | VUniq (Some (VPtr _)) => CopyMoved     (* a std::unique_ptr to a node has no copy *)
  | VUniq (Some v) => copying v
  | VMap _ _ _ rs => rows rs
  | VMoved | VUninit _ => CopyMoved
  | _ => CopyOk
  end.

(* Whether copying or building this value reaches the allocator. *)
Fixpoint owns_storage (v : value) : bool :=
  let all := fix all (vs : list value) := match vs with
    | [] => false | v :: vs => owns_storage v || all vs end in
  let fields := fix fields (fs : list (sym * value)) := match fs with
    | [] => false | (_, v) :: fs => owns_storage v || fields fs end in
  match v with
  | VObj _ fs => fields fs
  | VVec _ vs => match vs with [] => false | _ => true end
  | VInit vs => all vs
  | VStr s => match s with EmptyString => false | _ => true end
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v => owns_storage v
  | VUniq _ => true
  | VMap _ _ _ rs => match rs with [] => false | _ => true end
  | _ => false
  end.

(* The same object: places that differ only in the generation they were taken in are the same. *)
Definition same_place (p q : place) : bool :=
  Nat.eqb (root p) (root q) &&
  (fix go (a b : list step) := match a, b with
     | [], [] => true
     | x :: a, y :: b => match x, y with
         | PField f, PField g => Pos.eqb f g
         | PAlt i, PAlt j | PIdx i, PIdx j | PRow i, PRow j => Nat.eqb i j
         | PSome, PSome | PError, PError | POwn, POwn | PNull, PNull => true
         | _, _ => false
         end && go a b
     | _, _ => false
     end) (path p) (path q).

(* Defaulted operator==: memberwise, alternatives by index then value, owned
   pointees by value. Pointers to objects are compared with a look at the store
   (NativeCxxMachine.same_pointer). None: the comparison throws or is not defined. *)
Fixpoint same_value (a b : value) : option bool :=
  let all := fix all (xs ys : list value) := match xs, ys with
    | [], [] => Some true
    | x :: xs, y :: ys => match same_value x y with Some true => all xs ys | r => r end
    | _, _ => Some false end in
  let fields := fix fields (xs ys : list (sym * value)) := match xs, ys with
    | [], [] => Some true
    | (f, x) :: xs, (g, y) :: ys =>
        if Pos.eqb f g then match same_value x y with Some true => fields xs ys | r => r end else None
    | _, _ => None end in
  match a, b with
  | VInt k x, VInt l y => if ikind_eqb k l then Some (Z.eqb x y) else None
  | VEnum e x, VEnum f y => if Pos.eqb e f then Some (Z.eqb x y) else None
  | VStr s, VStr t => Some (String.eqb s t)
  | VObj c xs, VObj d ys => if Pos.eqb c d then fields xs ys else None
  | VVec _ xs, VVec _ ys => if Nat.eqb (List.length xs) (List.length ys) then all xs ys else Some false
  | VOpt _ None, VOpt _ None => Some true
  | VOpt _ (Some x), VOpt _ (Some y) => same_value x y
  | VOpt _ _, VOpt _ _ => Some false
  | VAlt i x, VAlt j y => if Nat.eqb i j then same_value x y else Some false
  | VUniq (Some x), VUniq (Some y) => same_value x y
  | VShared x, VShared y =>
      Some match x, y with Some i, Some j => Nat.eqb i j | None, None => true | _, _ => false end
  | VPtr x, VPtr y =>
      match x, y with None, None => Some true | _, _ => None end
  | VOrder x, VOrder y =>
      Some match x, y with Eq, Eq | Lt, Lt | Gt, Gt => true | _, _ => false end
  | VUnit, VUnit => Some true
  | _, _ => None
  end.
