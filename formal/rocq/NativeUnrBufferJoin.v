(* Where the kernel's text meets the text of FrameBuffer: which calls are
   calls of a member function on a buffer the host holds, what the host runs
   for one, and what the kernel must not do for the host to follow it.

   Place under the M7 theorem. NativeUnrBufferHost is a machine with two
   parameters, `join` and `member`. They are fixed here for the kernel, from
   its marks (NativeUnrMarks.mark_at of NativeUnrRun.kernel_marks): a member
   is known by the role its mark gives it and the text the host runs is the
   function whose number was called. No number of a function and no count of
   the members stands here, so a kernel with other numbers has its own join.

   `join own i args`, with `own` the cells that hold a buffer now:
   - the constructor on the whole place of a cell that holds none is a member
     call, and on anything else nothing the class gives client code;
   - another member on the whole place of a cell that holds one is a member
     call where `deed_of` names what it does to the sequence of the library,
     and nothing the class gives client code otherwise (a member the class
     keeps to itself, a wrong number or category of the arguments, an object
     given up, the whole buffer itself as the object to push);
   - every other call is client code's: any function that is no member, also
     one that is handed a buffer, and a member on a cell that holds none or on
     a part of an object.
   The conversion of a buffer to a std::span at a parameter is a call of the
   `Spans` member in the body of the callee, and so a member call as well.

   `member` is the call itself: the text, the room of the buffer, and what
   client code gets. A result that points into the storage is handed over as
   the place client code knows (NativeUnrBufferAgreement.handed).
   - The constructor finds the cell with the empty sequence, as `Begin` made
     it. When its text returns, the header it returned is put into the cell
     and the cell holds a buffer.
   - The destructor gives the storage back. When its text returns the cell
     holds a buffer no more and is left with the sequence client code saw,
     because the machine of source_host keeps it to the end of the cell.
     Nothing of the kernel reads the cell between the two: that is a read of
     the whole place of a cell an object was made in, which `strays` has
     (NativeUnrOpaque.clean_sane); were one to come, both machines would see
     the same sequence.

   `strays` is what the kernel must not do. It speaks of the machine of
   source_host. That machine reads the cell of a buffer whole when it runs the
   library operation of a member call, and a client function that is handed
   the buffer and reads it does the very same step, so no function of the
   configuration tells the two apart. What does is the ghost of
   NativeUnrOpaque: which cells were made objects of the class, and which cell
   each running call was granted. `led i G d` says that a run of the call i,
   whatever the platform says and whatever is picked, comes to d with the
   ghost G; the ghost is computed along it by NativeUnrOpaque.after. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelFrameBuffer NativeUnrTarget NativeUnrBufferMachine
  NativeUnrBufferLibrary NativeUnrBufferSource NativeUnrBufferLogic NativeUnrBufferContracts NativeUnrBufferAgreement
  NativeUnrBufferClient NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrMachine NativeUnrBufferHost NativeUnrHost
  NativeUnrKernelMembers.
From CppL Require NativeUnrMarks NativeUnrRun NativeUnrOpaque.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Module Marks := NativeUnrMarks.
Module O := NativeUnrOpaque.

Local Abbreviation F := kernel_anatomy.
Local Abbreviation L := kernel_layout.
Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.

(* ------------------------------------------------------------------------ *)
(* What a member does to the sequence of the library.                        *)
Inductive deed : Type :=
| DDestroy | DSpan | DSize | DClear | DPop
| DIndex (j : rv)        (* the element at j *)
| DReserve (n : rv)
| DCopy (p : place)      (* push_back(const T&), of the object at p *)
| DMove (v : value).     (* push_back(T&&), of a temporary *)
Definition deed_of (mk : Marks.mark) (rest : list rv) : option deed :=
  match Marks.mark_role mk, rest with
  | Marks.Destroys, [] => Some DDestroy
  | Marks.Spans, [] => Some DSpan
  | Marks.Index, [j] => Some (DIndex j)
  | Marks.Method m, [] =>
      if String.eqb m "size" then Some DSize
      else if String.eqb m "clear" then Some DClear
      else if String.eqb m "pop_back" then Some DPop else None
  | Marks.Method m, [x] =>
      if String.eqb m "reserve" then Some (DReserve x)
      else if String.eqb m "push_back" then
        match Marks.mark_takes mk, x with
        | [false], RLoc p => Some (DCopy p)
        | [true], RVal v => Some (DMove v)
        | _, _ => None
        end
      else None
  | _, _ => None
  end.
Definition fair (own : nat -> bool) (d : deed) : bool := match d with DCopy p => negb (whole own p) | _ => true end.

Definition join (own : nat -> bool) (i : positive) (args : list rv) : joined :=
  match Marks.mark_at kernel_marks i with
  | None => JOutside
  | Some mk =>
      match Marks.mark_role mk with
      | Marks.Constructs =>
          match args with
          | [RLoc p] => if O.wholeb p && negb (own (root p)) then JMember else JLacking
          | _ => JLacking
          end
      | _ =>
          match args with
          | RLoc p :: rest =>
              if whole own p then
                match deed_of mk rest with Some d => if fair own d then JMember else JLacking | None => JLacking end
              else JOutside
          | RMove p :: _ => if whole own p then JLacking else JOutside
          | _ => JOutside
          end
      end
  end.

(* ------------------------------------------------------------------------ *)
(* The call.                                                                 *)

(* What the host makes of an argument: a reference is the spot the place
   resolves to. Where there is none the machine of source_host cannot read the
   object either, and the spot is of a cell that is not there. *)
Definition spot_at (own : nat -> bool) (h : hstore) (p : place) : spot :=
  match resolve F own h p with Some l => l | None => Raw (at_cell (next (client h))) end.
Definition read_at (own : nat -> bool) (h : hstore) (r : rv) : option value :=
  match r with
  | RVal v => Some v
  | RLoc p | RMove p => match resolve F own h p with Some l => spot_fetch h l | None => None end
  end.
(* An index or a count is converted to std::size_t where the call is made
   (NativeUnrBufferAgreement.count_of). Where it is no integer the machine of
   source_host has no meaning for the call, and any number does. *)
Definition count_at (own : nat -> bool) (h : hstore) (n : rv) : nat :=
  match read_at own h n with Some (VInt _ z) => count_of z | _ => 0 end.
(* A temporary is converted to the element before the call. Where it does not
   convert, an element without members stands for it: the text looks at it
   only once it has storage, and there the machine of source_host has no
   meaning for the call. *)
Definition made_of (t : rty) (v : value) : value :=
  match coerce L conversion_depth t v with
  | Some w => w | None => match t with RClass c => VObj c [] | _ => v end end.
(* The capacity a header has beyond its size. *)
Definition room_of (v : value) : nat :=
  match v with
  | VObj _ fs => match field_get (capacity_field F) fs, field_get (size_field F) fs with
                 | Some (VInt _ c), Some (VInt _ n) => Z.to_nat (c - n) | _, _ => 0 end
  | _ => 0
  end.

Definition text_of (i : positive) (d : deed) (own : nat -> bool) (h : hstore) (a : nat) (t : rty) : bprog hrv :=
  match d with
  | DDestroy => member_call F i false false false (at_cell a) []
  | DSpan | DSize => member_call F i true false false (at_cell a) []
  | DClear | DPop => member_call F i true false true (at_cell a) []
  | DIndex j => member_call F i true false false (at_cell a) [HVal (VSize (count_at own h j))]
  | DReserve n => member_call F i true true true (at_cell a) [HVal (VSize (count_at own h n))]
  | DCopy p => member_call F i true true true (at_cell a) [HLoc (spot_at own h p)]
  | DMove v => member_call F i true true true (at_cell a) [HVal (made_of t v)]
  end.

(* A client cell gets another content, and a cell holds a buffer no more. *)
Definition replaced (a : nat) (v : value) (h : hstore) : hstore :=
  HStore (State (put a v (memory (client h))) (next (client h))) (autos h) (blocks h) (operation h) (asked h).
Definition without (own : nat -> bool) (a x : nat) : bool := negb (Nat.eqb x a) && own x.

Definition nothing : joint := Joint (BStuck Control) 0 (fun _ _ => None).
Definition member (E : platform) (own : nat -> bool) (h : hstore) (i : positive) (args : list rv) : joint :=
  match Marks.mark_at kernel_marks i, args with
  | Some mk, RLoc p :: rest =>
      let a := root p in
      match lookup a (memory (client h)) with
      | Some (Cell g v) =>
          match Marks.mark_role mk with
          | Marks.Constructs =>
              match v with
              | VVec t _ =>
                  Joint (member_body kernel_names E kernel_functions kernel_ops t i [] BReturn) 0
                    (fun h' r => match r with HVal w => Some (RVal VUnit, also own a, replaced a w h') | _ => None end)
              | _ => nothing
              end
          | _ =>
              match deed_of mk rest, header_parts F v with
              | Some d, Some (t, data, n) =>
                  Joint (text_of i d own h a t BReturn) (room_of v)
                    match d with
                    | DDestroy => fun h' _ =>
                        Some (RVal VUnit, without own a, replaced a (shown F (memory (blocks h)) v) h')
                    | _ => fun h' r => option_map (fun x => (x, own, h')) (handed a g data n r)
                    end
              | _, _ => nothing
              end
          end
      | None => nothing
      end
  | _, _ => nothing
  end.

(* ------------------------------------------------------------------------ *)
(* What the kernel must not do.                                              *)

(* The ghost along a run. The modes of results play no part here. *)
Definition ghosted (G : O.ghost) (x : config) : O.ghost :=
  O.after (Marks.mark_begins kernel_marks) (Marks.mark_member kernel_marks) (fun _ => O.Shared) (fun _ => O.Shared) G x.
Inductive led (i : invocation) : O.ghost -> drawing -> Prop :=
| LedFirst sigma : led i (O.Ghost (next (store_at i)) [] [(None, O.Shared)]) (begun i sigma)
| LedNext G d a e d' : led i G d -> stepping i a d = Some (e, d') -> led i (ghosted G (snd d)) d'.

(* The whole place of a cell an object of the class was made in. *)
Definition object_place (G : O.ghost) (p : place) : Prop := O.whole p /\ In (root p) (O.objects G).
(* Where an object of the class may be made: a cell that holds an empty
   sequence of a class, whose name no other cell of the store has, and which
   no running call was granted before it held an object. *)
Definition startable (G : O.ghost) (p : place) (s : state) : Prop :=
  (exists g c, lookup (root p) (memory s) = Some (Cell g (VVec (RClass c) []))) /\
  once (root p) (memory s) /\ ~ In (Some (root p)) (map fst (O.grants G)).
(* The count a reserve is given, where it is an integer. *)
Definition asks_for (s : state) (n : rv) (z : Z) : Prop :=
  exists k, match n with RVal v => v = VInt k z | RLoc p | RMove p => fetch (memory s) p = Some (VInt k z) end.

(* E is the platform of the call. The clauses:
   1. what NativeUnrOpaque.astray names. The whole place of a cell an object
      of the class was made in is read, or anything in it written, by code
      that was not granted it; or the constructor is called on anything but
      the whole place of a cell no object was made in;
   2. the constructor is called where no object may be made (`startable`);
   3. push_back is given an object to move from that is no temporary;
   4. push_back is given the whole place of an object of the class to copy;
   5. reserve is asked for a count, of elements of a type t, for which no
      class of the kernel with a member of type t may have a sequence that
      long (`roomy`).
   Clauses 3 to 5 are asked on an object of the class only. *)
Inductive wayward (E : platform) (G : O.ghost) : config -> Prop :=
| WayAstray x : O.astray (Marks.mark_begins kernel_marks) G x -> wayward E G x
| WayStarted i p k K s : Marks.mark_begins kernel_marks i = true -> ~ startable G p s ->
    wayward E G (Running (Invoke i [RLoc p] k) K s)
| WayMoved i mk p q k K s : Marks.mark_at kernel_marks i = Some mk -> Marks.mark_role mk = Marks.Method "push_back" ->
    object_place G p -> wayward E G (Running (Invoke i [RLoc p; RMove q] k) K s)
| WayPushed i mk p q k K s : Marks.mark_at kernel_marks i = Some mk -> Marks.mark_role mk = Marks.Method "push_back" ->
    object_place G p -> object_place G q -> wayward E G (Running (Invoke i [RLoc p; RLoc q] k) K s)
| WayReserved i mk p n k K s t xs z : Marks.mark_at kernel_marks i = Some mk ->
    Marks.mark_role mk = Marks.Method "reserve" -> object_place G p ->
    fetch (memory s) p = Some (VVec t xs) -> asks_for s n z -> roomy E t (convert (KU 64) z) = false ->
    wayward E G (Running (Invoke i [RLoc p; n] k) K s).

(* A configuration of the machine of source_host that strays: a call that a
   caller may make, on a platform that is fit, comes to it with a ghost under
   which it is wayward. *)
Definition strays (d : drawing) : Prop :=
  exists i G, owed i /\ fit (environment i) /\ led i G d /\ wayward (environment i) G (snd d).
