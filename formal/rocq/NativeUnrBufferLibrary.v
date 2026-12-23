(* The constructs frame_buffer.hpp is written in, as programs of
   NativeUnrBufferMachine: which objects each reads and writes, what it asks of
   an allocator, and where it has no meaning. Each follows the definition
   NativeCxxHeap gives for the same construct (named in the comments), with
   the first undefined operation a Fault named after the rule it breaks; the
   values are computed by the functions of NativeCxxMachine, the ones
   NativeUnrLibrary uses for the library sequence, so that an element is
   copied, moved and converted here exactly as there.

   Deliberately narrower than NativeCxxHeap, never wider: a pointer is only
   ever into storage, a std::unique_ptr or a std::span as an object of a member
   function has no rule, and an element of a string or vector type made from a
   pair of iterators has none (`initialize`): no buffer of the kernel has such
   elements. A Fault where NativeCxxHeap has a meaning is a restriction of this
   machine and is listed in NativeUnrBufferContracts as a premise wherever a
   run could meet it. *)
From Stdlib Require Import ZArith List String Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeUnrTarget NativeUnrBufferMachine.
Import ListNotations.
Local Open Scope list_scope.

(* A program is given what to do with its result. *)
Definition bprog (A : Type) : Type := (A -> bcommand) -> bcommand.
Definition done {A} (a : A) : bprog A := fun k => k a.
Definition sequel {A B} (m : bprog A) (f : A -> bprog B) : bprog B := fun k => m (fun a => f a k).
Definition fault {A} (op : NativeUnrTarget.operation) : bprog A := fun _ => BStuck op.
Definition throw {A} (e : exception_kind) : bprog A := fun _ => BRaise e.

Declare Scope bprog_scope.
Delimit Scope bprog_scope with bprog.
Notation "x <- m ; k" := (sequel m (fun x => k)) (at level 61, m at next level, right associativity) : bprog_scope.
Notation "m ;; k" := (sequel m (fun _ => k)) (at level 61, right associativity) : bprog_scope.
Local Open Scope bprog_scope.

Definition given {A} (op : NativeUnrTarget.operation) (o : option A) : bprog A :=
  match o with Some a => done a | None => fault op end.
Definition load (l : spot) : bprog value := BLoad l.
Definition peek (l : spot) : bprog value := BPeek l.
Definition store (structural : bool) (l : spot) (v : value) : bprog unit := fun k => BWrite structural l v (k tt).
Definition acquire (ds : list need) : bprog unit := fun k => BAcquire ds (k tt).
Definition start (p : place) : bprog unit := fun k => BStart p (k tt).
Definition call (t : rty) (i : positive) (args : list hrv) : bprog hrv := BCall t i args.

(* Scopes. A handler and the code after its block share what follows. *)
Definition with_auto {A} (v : value) (m : spot -> bprog A) : bprog A := fun k =>
  BBegin v (fun p => m (Auto p) (fun a => BLeave (k a))).
Definition catching {A} (m : bprog A) (h : exception_kind -> option (bprog A)) : bprog A := fun k =>
  BEnter (BHandler (fun e => match h e with Some c => Some (c k) | None => None end)) (m (fun a => BLeave (k a))).
Definition quiet {A} (m : bprog A) : bprog A := fun k => BEnter BNoexcept (m (fun a => BLeave (k a))).

Definition read (r : hrv) : bprog value :=
  match r with HVal v => done v | HLoc l | HMove l => load l end.

(* Copies and moves: NativeCxxMachine.copy and obtain. *)
Definition copy (v : value) : bprog value :=
  match copying v with
  | CopyOk => if owns_storage v then acquire (copy_needs v) ;; done v else done v
  | CopyEmptyBox => acquire (copy_needs v) ;; throw InvalidBoxFailure
  | CopyMoved => fault Access
  end.
Definition obtain (r : hrv) : bprog value :=
  match r with
  | HVal v => done v
  | HLoc l => v <- load l ; copy v
  | HMove l => v <- load l ; if is_scalar v then done v else store false l (moved_from v) ;; done v
  end.
(* NativeCxxHeap.hobtain: an object of a member function is no std::unique_ptr
   here, and one that holds a std::unique_ptr to a node has no copy. *)
Definition obtain_own (r : hrv) : bprog value :=
  match r with
  | HVal v => done v
  | HLoc l => v <- load l ; if holds_unique_ptr v then fault Construct else copy v
  | HMove l => v <- load l ;
      match v with
      | VUniq _ => fault Construct
      | _ => if is_scalar v then done v else store false l (moved_from v) ;; done v
      end
  end.

Section Layout.
Variable layout : sym -> option (list (sym * rty * option value)).

(* NativeCxxMachine.initialize, without the string or vector made from a pair
   of iterators. *)
Definition initialize (t : rty) (v : value) : bprog value :=
  match t, v with
  | RStr, VInit [VIter _ O; VIter _ _] | RVec _, VInit [VIter _ O; VIter _ _] => fault Construct
  | RVec u, VInit (_ :: _) => w <- given Construct (coerce layout conversion_depth t v) ; copy w
  | _, _ => given Construct (coerce layout conversion_depth t v)
  end.
(* An element of type t from an expression: NativeCxxMachine.into, which
   std::construct_at uses. A std::span is not an element. *)
Definition into (t : rty) (r : hrv) : bprog value :=
  match t, r with
  | RSpan, (HLoc _ | HMove _) => fault Construct
  | _, _ => v <- obtain r ; initialize t v
  end.
(* An object of a member function from an expression: NativeCxxHeap.hinto. *)
Definition into_own (t : rty) (r : hrv) : bprog value := v <- obtain_own r ; initialize t v.

Definition store_converted (l : spot) (v : value) : bprog unit :=
  old <- peek l ; w <- given Construct (adapt layout old v) ; store (negb (is_scalar w)) l w.
(* NativeCxxHeap.hassign. *)
Definition assign_to (l : spot) (r : hrv) : bprog hrv :=
  v <- obtain_own r ; old <- peek l ;
  match old with
  | VUniq _ => fault Construct
  | _ => store_converted l v ;; done (HLoc l)
  end.

(* Operators. *)
Definition truthy (v : value) : bprog bool :=
  match v with
  | VInt KLiteral _ => fault Integer
  | VInt _ z => done (negb (Z.eqb z 0))
  | VPtr p => done match p with Some _ => true | None => false end
  | _ => fault Construct
  end.
Definition truth (r : hrv) : bprog bool := v <- read r ; truthy v.
Definition integer (o : option (ikind * Z)) : bprog value :=
  match o with Some (k, z) => done (VInt k z) | None => fault Integer end.
(* Two pointers into storage are compared with a look at what they point to. *)
Definition same_pointer (a b : option place) : bprog bool :=
  match a, b with
  | Some p, Some q => _ <- peek (Slot p) ; _ <- peek (Slot q) ; done (same_place p q)
  | None, None => done true
  | _, _ => done false
  end.
Definition equality (x y : value) : bprog bool :=
  match x, y with
  | VInt k a, VInt l b =>
      match arith BEq k a l b with Some (_, z) => done (Z.eqb z 1) | None => fault Integer end
  | VPtr a, VPtr b => same_pointer a b
  | _, _ => fault Library
  end.
Definition binary (op : binop) (x y : value) : bprog value :=
  match op with
  | BEq => b <- equality x y ; done (VBool b)
  | BNe => b <- equality x y ; done (VBool (negb b))
  | BSpaceship | BLogAnd | BLogOr => fault Integer
  | _ => match x, y with
         | VInt k a, VInt l b => integer (arith op k a l b)
         | _, _ => fault Integer
         end
  end.

(* Storage: NativeCxxHeap.block_length, storage, deallocate, offset, pointed,
   construct_at, destroy_at and span_of. *)
Definition block_length (a : nat) : bprog nat :=
  v <- peek (Slot (at_cell a)) ; match v with VVec _ xs => done (List.length xs) | _ => fault Access end.
Definition storage (t : rty) (n : value) : bprog value :=
  match n with VInt (KU 64) z => BClaim t z | _ => fault Allocate end.
Definition deallocate (p n : value) : bprog unit :=
  match n with VInt (KU 64) z => fun k => BFree p z (k tt) | _ => fault Release end.
(* p + z, within the storage or one past its end. *)
Definition offset (p : value) (z : Z) : bprog value :=
  match p with
  | VPtr None => if Z.eqb z 0 then done p else fault Access
  | VPtr (Some (Place a None [PIdx i])) =>
      n <- block_length a ;
      let j := (Z.of_nat i + z)%Z in
      if (0 <=? j)%Z && (j <=? Z.of_nat n)%Z then done (VPtr (Some (slot a (Z.to_nat j)))) else fault Access
  | _ => fault Access
  end.
(* The slot a pointer points to. *)
Definition pointed (p : value) : bprog place :=
  match p with
  | VPtr (Some (Place a None [PIdx i])) => n <- block_length a ; if Nat.ltb i n then done (slot a i) else fault Access
  | _ => fault Access
  end.
Definition combine (op : binop) (x y : value) : bprog value :=
  match op, x, y with
  | BAdd, VPtr _, VInt _ z => offset x z
  | _, _, _ => binary op x y
  end.
Definition compound (op : binop) (l : spot) (r : hrv) : bprog hrv :=
  y <- read r ; x <- load l ; z <- binary op x y ; store_converted l z ;; done (HLoc l).
Definition cast (t : rty) (v : value) : bprog value :=
  match t, v with
  | RInt k, VInt KLiteral _ => fault Integer
  | RInt k, VInt _ z | RInt k, VEnum _ z => done (VInt k (convert k z))
  | _, _ => fault Integer
  end.
Definition limit_max (t : rty) : bprog value :=
  match t with
  | RInt (KU b) => done (VInt (KU b) (2 ^ b - 1)%Z)
  | RInt (KI b) => done (VInt (KI b) (2 ^ (b - 1) - 1)%Z)
  | _ => fault Library
  end.
Definition cmp_less (x y : value) : bprog value :=
  match x, y with VInt _ x, VInt _ y => done (VBool (x <? y)%Z) | _, _ => fault Library end.
(* p[i]: the element i places after the one p points to. *)
Definition element (r j : hrv) : bprog hrv :=
  p <- read r ; n <- read j ;
  k <- given Access (index_value n) ; p <- offset p (Z.of_nat k) ; q <- pointed p ; done (HLoc (Slot q)).
(* std::construct_at(p, r): an element of the storage's type, in a vacant slot. *)
Definition construct_at (p : value) (r : hrv) : bprog value :=
  q <- pointed p ;
  b <- peek (Slot (at_cell (root q))) ;
  match b with
  | VVec t _ => x <- into t r ; old <- peek (Slot q) ;
                if is_vacant old then store false (Slot q) x ;; done p else fault Construct
  | _ => fault Construct
  end.
Definition destroy_at (p : value) : bprog unit :=
  q <- pointed p ; old <- peek (Slot q) ; if is_vacant old then fault Destroy else store false (Slot q) vacant.
Definition span_of (p n : value) : bprog value :=
  match p, n with
  | VPtr (Some (Place a None [PIdx i])), VInt _ z =>
      m <- block_length a ;
      if (0 <=? z)%Z && (Z.of_nat i + z <=? Z.of_nat m)%Z then done (VSpan (at_cell a) i (Z.to_nat z)) else fault Access
  | VPtr None, VInt _ Z0 => done null_span
  | _, _ => fault Access
  end.

(* What [expr.cond] does to the arm it takes: NativeCxxSemantics.take_arm. *)
Definition take_arm (rule : arm_rule) (copy : arm_copy) (m : bprog hrv) : bprog hrv :=
  let settle (r : hrv) :=
    match copy, r with
    | CopyNone, _ | CopyUnknown, HVal _ => done r
    | CopyValue, _ => v <- obtain r ; done (HVal v)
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

(* Statements. A loop is stepped until its turn ends with a way to leave. *)
Definition repeat (condition : bprog bool) (body last : bprog hcontrol) : bprog hcontrol := fun k =>
  BLoop (condition (fun go =>
    if go then body (fun c => match c with
      | HBreak => BTurn (Some HNext)
      | HReturn r => BTurn (Some (HReturn r))
      | HNext | HContinue => last (fun _ => BTurn None) end)
    else BTurn (Some HNext))) k.
Definition then_ (m : bprog hcontrol) (k : bprog hcontrol) : bprog hcontrol :=
  c <- m ; match c with HNext => k | _ => done c end.
