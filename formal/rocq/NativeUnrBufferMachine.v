(* A small-step machine for the member functions of FrameBuffer, run from their
   text below the level at which NativeUnrLibrary treats a buffer as a sequence.

   Place under the M7 theorem. NativeUnrHost.source_host runs the text of the
   kernel, but a FrameBuffer there is a `VVec` and its operations are those of
   NativeUnrLibrary.call_method (trust rows library-primitives, frame-length).
   This machine runs kernel/include/cppl/kernel/frame_buffer.hpp itself: the
   object is the header its class declares, its elements lie in storage that
   std::allocator hands out, and each operation of a member function is one
   transition. NativeUnrBufferSource turns the parsed functions into commands
   of this machine and NativeUnrBufferContracts states what their runs do.

   The store has three parts, each with its own names.
   - `client`: the cells client code names, with its clock. A buffer keeps its
     place there and holds its header. No object of a member function takes a
     name or a tick of this clock, so every client cell has the name it has in
     the run of source_host; the clock moves only where the library sequence
     moves it: once for a member call that may ask the allocator (BStart) and
     once for each copy that asks for storage (BAcquire).
   - `autos`: the automatic objects of the member functions in progress
     (parameters, locals, temporaries), a stack.
   - `blocks`: storage from the allocator, a cell of slots each; a slot is
     `vacant` or holds an element, and a pointer into storage is the place of
     a slot there.
   A question a member function asks its allocator is asked at `operation`,
   the client clock at which the member call began, as its `asked`-th request:
   that is how NativeCxxPlatform.serve and `refuses` index requests.

   The first operation without a meaning is a Fault, as in NativeUnrMachine.
   Beyond what that machine refuses: an object in storage that is gone (use
   after free), freeing storage that is gone (double free), reading a vacant
   slot, constructing over a live slot, destroying a vacant one, freeing
   storage that still holds an object or with another length than it was
   asked with, and a pointer outside its storage. These are the rules of
   NativeCxxHeap, the big-step reading of the same text, which is stricter
   than C++ and never laxer; this machine refuses whatever that one does. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeap NativeUnrTarget.
Import ListNotations.
Local Open Scope list_scope.

Record hstore := HStore {
  client : state;        (* what client code names, and its clock *)
  autos : state;         (* automatic objects of member functions, newest first *)
  blocks : state;        (* storage from the allocator *)
  operation : nat;       (* the client clock at which the member call in progress began *)
  asked : nat }.         (* how often it has asked its allocator *)

(* Where an object of a member function lies. A pointer value always names
   storage, and `this` and an argument name what the caller resolved them to
   when the call began, as a reference does.

   `Seen l` is l, named by client code: the caller marks so the spot of an
   argument it passes by reference and the buffer itself where the library
   sequence reads or writes it as a whole. The mark changes nothing a member
   function does. It is what tells an access the library sequence makes too
   (a copy reads its source, a move writes it, the operation reads and
   replaces the sequence) from the accesses of the member function's own
   text, which the library sequence does not have: `noted` below. *)
Inductive spot : Type :=
| Auto (p : place)       (* an automatic object of a member function *)
| Slot (p : place)       (* in storage *)
| Raw (p : place)        (* in a client cell, as it lies there *)
| Seen (l : spot).
Inductive hrv : Type := HVal (v : value) | HLoc (l : spot) | HMove (l : spot).
Inductive hcontrol : Type := HNext | HBreak | HContinue | HReturn (r : hrv).

Fixpoint spot_fetch (h : hstore) (l : spot) : option value :=
  match l with
  | Auto p => fetch (memory (autos h)) p
  | Slot p => fetch (memory (blocks h)) p
  | Raw p => fetch (memory (client h)) p
  | Seen l => spot_fetch h l
  end.
Fixpoint spot_assign (b : bool) (h : hstore) (l : spot) (v : value) : option hstore :=
  match l with
  | Auto p => match assign b (memory (autos h)) p v with
      | Some M => Some (HStore (client h) (State M (next (autos h))) (blocks h) (operation h) (asked h)) | None => None end
  | Slot p => match assign b (memory (blocks h)) p v with
      | Some M => Some (HStore (client h) (autos h) (State M (next (blocks h))) (operation h) (asked h)) | None => None end
  | Raw p => match assign b (memory (client h)) p v with
      | Some M => Some (HStore (State M (next (client h))) (autos h) (blocks h) (operation h) (asked h)) | None => None end
  | Seen l => spot_assign b h l v
  end.
(* A change of a client cell is what client code can observe of a write. *)
Fixpoint written (b : bool) (l : spot) (v : value) : event :=
  match l with Raw p => ChangeCell b p v | Seen l => written b l v | _ => Action Access end.
Definition is_seen (l : spot) : bool := match l with Seen _ => true | _ => false end.

(* The client's clock moves; a member call that may ask the allocator begins. *)
Definition ticked (h : hstore) : hstore :=
  HStore (State (memory (client h)) (S (next (client h)))) (autos h) (blocks h) (operation h) (asked h).
Definition started (h : hstore) : hstore :=
  HStore (State (memory (client h)) (S (next (client h)))) (autos h) (blocks h) (next (client h)) 0.
(* An automatic object begins and ends. *)
Definition pushed (v : value) (h : hstore) : hstore :=
  HStore (client h) (State ((next (autos h), Cell 0 v) :: memory (autos h)) (S (next (autos h)))) (blocks h)
    (operation h) (asked h).
Definition popped (a : nat) (h : hstore) : option hstore :=
  match release a (autos h) with
  | Some t => Some (HStore (client h) t (blocks h) (operation h) (asked h))
  | None => None
  end.
(* allocator<T>::allocate(n) was granted: n vacant slots under a new name. *)
Definition claimed (t : rty) (n : Z) (h : hstore) : hstore :=
  HStore (client h) (autos h)
    (State ((next (blocks h), Cell 0 (VVec t (List.repeat vacant (Z.to_nat n)))) :: memory (blocks h)) (S (next (blocks h))))
    (operation h) (S (asked h)).
Definition refused (h : hstore) : hstore :=
  HStore (client h) (autos h) (blocks h) (operation h) (S (asked h)).
(* allocator<T>::deallocate(p, n): p is what allocate(n) gave and no object is
   left in the storage. *)
Definition freed (p : value) (n : Z) (h : hstore) : option hstore :=
  match p with
  | VPtr (Some (Place a None [PIdx O])) =>
      match lookup a (memory (blocks h)) with
      | Some (Cell _ (VVec _ xs)) =>
          if Z.eqb (Z.of_nat (List.length xs)) n && forallb is_vacant xs then
            match remove_cell a (memory (blocks h)) with
            | Some M => Some (HStore (client h) (autos h) (State M (next (blocks h))) (operation h) (asked h))
            | None => None
            end
          else None
      | _ => None
      end
  | _ => None
  end.

(* The first operation of a command and what follows its result. *)
Inductive bcommand : Type :=
(* Objects. *)
| BLoad (l : spot) (k : value -> bcommand)                 (* an object with a value *)
| BPeek (l : spot) (k : value -> bcommand)                 (* whatever lies there *)
| BWrite (structural : bool) (l : spot) (v : value) (k : bcommand)
(* std::allocator<T>. *)
| BClaim (t : rty) (count : Z) (k : value -> bcommand)     (* allocate(count) *)
| BFree (p : value) (count : Z) (k : bcommand)             (* deallocate(p, count) *)
(* The library's question for a copy, at the client's clock. A member call on
   the buffer at p that may ask its allocator begins: its questions are named
   by the client's clock as it is now, which moves on. *)
| BAcquire (ds : list need) (k : bcommand)
| BStart (p : place) (k : bcommand)
(* Scopes. *)
| BBegin (v : value) (k : place -> bcommand)
| BEnter (f : bframe) (k : bcommand)
| BLeave (k : bcommand)
| BLoop (turn : bcommand) (k : hcontrol -> bcommand)
| BTurn (leaving : option hcontrol)
(* A member function of the instance for element type t. *)
| BCall (t : rty) (i : positive) (args : list hrv) (k : hrv -> bcommand)
| BReturn (r : hrv)
| BRaise (e : exception_kind)
| BStuck (op : NativeUnrTarget.operation)
with bframe : Type :=
| BAutomatic (a : nat)
| BHandler (h : exception_kind -> option bcommand)
| BNoexcept
| BTurns (turn : bcommand) (k : hcontrol -> bcommand)
| BCaller (k : hrv -> bcommand).

Inductive bconfig : Type :=
| BRunning (c : bcommand) (K : list bframe) (h : hstore)
| BUnwound (e : exception_kind) (K : list bframe) (h : hstore)
| BStopped (o : outcome hstore hrv).

Definition wrong (op : NativeUnrTarget.operation) : event * bconfig := (Fault op, BStopped Undefined).

(* What a step leaves on record: the questions it asks with their answers, and
   the accesses through a spot client code named. The record of a run is what
   the library sequence that stands for the buffer has to match: its questions
   answer P's, and its accesses are these. *)
Inductive note : Type :=
| Looked (l : spot) (v : value)                 (* a read of an object with a value *)
| Peeked (l : spot) (v : value)                 (* a read of whatever lies there *)
| Wrote (structural : bool) (l : spot) (v : value)
| Began (p : place)                             (* a member call that may ask begins *)
| Claimed (op i : nat) (ds : list need) (answer : option exception_kind)   (* the member function asks its allocator *)
| Acquired (op : nat) (ds : list need) (answer : option exception_kind).   (* the library asks for a copy *)
(* The questions among the events of a run and in its record. *)
Definition question (e : event) : list (nat * nat * list need) :=
  match e with RequestAt op i ds => [(op, i, ds)] | _ => [] end.
Definition asking (n : note) : list (nat * nat * list need) :=
  match n with Claimed op i ds _ => [(op, i, ds)] | Acquired op ds _ => [(op, 0, ds)] | _ => [] end.

Section Steps.
Variable E : platform.
(* The body of a member function of an instance, on arguments. *)
Variable enter : rty -> positive -> list hrv -> bcommand.

Definition unwind (e : exception_kind) (K : list bframe) (h : hstore) : event * bconfig :=
  match K with
  | [] => (Action Unwind, BStopped (Raised h e))
  | BAutomatic a :: K => match popped a h with
                         | Some h' => (Action Destroy, BUnwound e K h') | None => wrong Destroy end
  | BHandler f :: K => match f e with
                       | Some c => (if storage_failure e then CatchStorage else Action Control, BRunning c K h)
                       | None => (Action Unwind, BUnwound e K h) end
  | BNoexcept :: _ => (Action Unwind, BStopped Terminated)
  | BTurns _ _ :: K | BCaller _ :: K => (Action Unwind, BUnwound e K h)
  end.

Definition perform (c : bcommand) (K : list bframe) (h : hstore) : event * bconfig :=
  match c with
  | BLoad l k => match spot_fetch h l with
      | Some v => if proper v then (Action Access, BRunning (k v) K h) else wrong Access
      | None => wrong Access end
  | BPeek l k => match spot_fetch h l with
      | Some v => (Action Access, BRunning (k v) K h) | None => wrong Access end
  | BWrite b l v k => match spot_assign b h l v with
      | Some h' => (written b l v, BRunning k K h') | None => wrong Access end
  (* sizeof(T) is the platform's; the storage has a new name of its own. *)
  | BClaim t n k =>
      let ds := [Slots t (object_size E t) n] in
      (RequestAt (operation h) (asked h) ds,
       match serve E (operation h) (asked h) ds with
       | Some e => BUnwound e K (refused h)
       | None => BRunning (k (VPtr (Some (slot (next (blocks h)) 0)))) K (claimed t n h)
       end)
  | BFree p n k => match freed p n h with
      | Some h' => (Action Release, BRunning k K h') | None => wrong Release end
  | BAcquire ds k => (RequestAt (next (client h)) 0 ds,
      match serve E (next (client h)) 0 ds with
      | Some e => BUnwound e K (ticked h) | None => BRunning k K (ticked h) end)
  | BStart _ k => (Tick, BRunning k K (started h))
  | BBegin v k => (Action Construct,
      BRunning (k (at_cell (next (autos h)))) (BAutomatic (next (autos h)) :: K) (pushed v h))
  | BEnter f k => (Action Control, BRunning k (f :: K) h)
  | BLeave k => match K with
      | BAutomatic a :: K => match popped a h with
                             | Some h' => (Action Destroy, BRunning k K h') | None => wrong Destroy end
      | (BHandler _ | BNoexcept) :: K => (Action Control, BRunning k K h)
      | _ => wrong Control end
  | BLoop turn k => (Action Control, BRunning turn (BTurns turn k :: K) h)
  | BTurn leaving => match K with
      | BTurns turn k :: K => (Action Control, match leaving with
          | None => BRunning turn (BTurns turn k :: K) h | Some c => BRunning (k c) K h end)
      | _ => wrong Control end
  | BCall t i args k => (Action Control, BRunning (enter t i args) (BCaller k :: K) h)
  | BReturn r => match K with
      | [] => (Action Control, BStopped (Returned h r))
      | BCaller k :: K => (Action Control, BRunning (k r) K h)
      | _ => wrong Control end
  | BRaise e => (Action Throw, BUnwound e K h)
  | BStuck op => wrong op
  end.

Definition bstep (x : bconfig) : option (event * bconfig) :=
  match x with
  | BRunning c K h => Some (perform c K h)
  | BUnwound e K h => Some (unwind e K h)
  | BStopped _ => None
  end.

Lemma written_no_fault : forall b l v op, written b l v <> Fault op.
Proof. intros b l v op. induction l; cbn [written]; try discriminate. exact IHl. Qed.
Lemma written_quiet : forall b l v, question (written b l v) = [].
Proof. intros b l v. induction l; cbn [written question]; auto. Qed.

(* Every configuration but an ending one has a next operation. *)
Theorem bprogress : forall x, (exists o, x = BStopped o) \/ exists e y, bstep x = Some (e, y).
Proof.
  intros [c K h|e K h|o]; [right | right | left; now exists o]; cbn [bstep].
  - destruct (perform c K h) as [e y]. eauto.
  - destruct (unwind e K h) as [a y]. eauto.
Qed.

(* An operation without a meaning ends the run there and then. *)
Theorem bfault_stops : forall x op y, bstep x = Some (Fault op, y) -> y = BStopped Undefined.
Proof.
  intros [c K h|e K h|o] op y H; cbn [bstep] in H; [|  |discriminate].
  - destruct c; cbn [perform] in H;
      repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      unfold wrong in H; try discriminate H; injection H as; try congruence.
    exfalso. eapply written_no_fault. eassumption.
  - unfold unwind in H.
    repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      unfold wrong in H; try discriminate H; injection H as; congruence.
Qed.

(* The record of the step a configuration is about to make. *)
Definition noted (x : bconfig) : list note :=
  match x with
  | BRunning (BLoad l _) _ h =>
      if is_seen l then match spot_fetch h l with Some v => [Looked l v] | None => [] end else []
  | BRunning (BPeek l _) _ h =>
      if is_seen l then match spot_fetch h l with Some v => [Peeked l v] | None => [] end else []
  | BRunning (BWrite b l v _) _ _ => if is_seen l then [Wrote b l v] else []
  | BRunning (BStart p _) _ _ => [Began p]
  | BRunning (BClaim t n _) _ h =>
      let ds := [Slots t (object_size E t) n] in [Claimed (operation h) (asked h) ds (serve E (operation h) (asked h) ds)]
  | BRunning (BAcquire ds _) _ h => [Acquired (next (client h)) ds (serve E (next (client h)) 0 ds)]
  | _ => []
  end.

(* A run, with its events and its record. *)
Inductive bruns : bconfig -> list event -> list note -> bconfig -> Prop :=
| BRest x : bruns x [] [] x
| BNext x e y es ns z : bstep x = Some (e, y) -> bruns y es ns z -> bruns x (e :: es) (noted x ++ ns) z.

Lemma bruns_one : forall x e y, bstep x = Some (e, y) -> bruns x [e] (noted x) y.
Proof. intros x e y H. rewrite <- (app_nil_r (noted x)). eapply BNext; [exact H | constructor]. Qed.
Lemma bruns_trans : forall x es ns y fs ms z, bruns x es ns y -> bruns y fs ms z -> bruns x (es ++ fs) (ns ++ ms) z.
Proof.
  intros x es ns y fs ms z H G. induction H; [exact G|]. cbn [app]. rewrite <- app_assoc. eapply BNext; eauto.
Qed.

(* A run that has not ended in undefined behaviour met none on its way. *)
Theorem bruns_defined : forall x es ns y, bruns x es ns y -> y <> BStopped Undefined -> Forall defined es.
Proof.
  intros x es ns y H N. induction H as [|x e y es ns z S R IH]; [constructor|]. constructor; [|exact (IH N)].
  destruct e; try exact I. pose proof (bfault_stops _ _ _ S) as ->.
  inversion R; subst; [contradiction N; reflexivity | discriminate].
Qed.

(* One run, of which every other is a beginning. *)
Theorem bruns_split : forall x es ns z, bruns x es ns z -> bstep z = None -> forall fs ms y, bruns x fs ms y ->
  exists rest more, es = fs ++ rest /\ ns = ms ++ more /\ bruns y rest more z.
Proof.
  intros x es ns z H N fs ms y G. revert es ns H.
  induction G as [x|x e y fs ms u S G IH]; intros es ns H; [exists es, ns; repeat split; exact H|].
  inversion H as [w|w a v rs qs w' S' H']; subst; [congruence|].
  rewrite S in S'. injection S' as <- <-. destruct (IH rs qs H') as (rest & more & -> & -> & R).
  exists rest, more. split; [reflexivity|]. split; [apply app_assoc | exact R].
Qed.

(* The questions among the events are the questions on record, in order, and
   each is on record with the answer the platform gives. *)
Lemma step_question : forall x e y, bstep x = Some (e, y) -> question e = flat_map asking (noted x).
Proof.
  intros [c K h|a K h|o] e y H; cbn [bstep] in H; [| |discriminate].
  - destruct c; cbn [perform] in H; cbn [noted];
      repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      unfold wrong in H; injection H as <- _; rewrite ?written_quiet;
      repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      reflexivity.
  - unfold unwind in H. cbn [noted].
    repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      unfold wrong in H; injection H as <- _; reflexivity.
Qed.
Theorem bruns_questions : forall x es ns y, bruns x es ns y -> flat_map question es = flat_map asking ns.
Proof.
  intros x es ns y H. induction H as [|x e y es ns z S _ IH]; [reflexivity|].
  cbn [flat_map]. rewrite flat_map_app, (step_question _ _ _ S), IH. reflexivity.
Qed.
Definition answered (n : note) : Prop :=
  match n with
  | Claimed op i ds a => a = serve E op i ds
  | Acquired op ds a => a = serve E op 0 ds
  | _ => True
  end.
Theorem bruns_answered : forall x es ns y, bruns x es ns y -> Forall answered ns.
Proof.
  intros x es ns y H. induction H as [|x e y es ns z _ _ IH]; [constructor|]. apply Forall_app. split; [|exact IH].
  destruct x as [c K h|a K h|o]; cbn [noted]; [|constructor|constructor].
  destruct c; cbn [noted]; repeat match goal with |- context [match ?b with _ => _ end] => destruct b end;
    repeat constructor.
Qed.
End Steps.

(* ------------------------------------------------------------------------ *)
(* What client code sees of a store: every header and its storage as the
   sequence of the live elements, and nothing of the member functions' own
   objects. The header is recognized by its class and names its element type
   in its allocator, whose value is the empty sequence of that type: a
   std::allocator<T> has no state but its type. *)
Record anatomy := Anatomy {
  frame_class : sym; allocator_field : sym; data_field : sym; size_field : sym; capacity_field : sym }.

Definition allocator_value (t : rty) : value := VVec t [].
Definition header (F : anatomy) (t : rty) (data : option nat) (size cap : nat) : value :=
  VObj (frame_class F)
    [(allocator_field F, allocator_value t); (data_field F, VPtr (option_map (fun b => slot b 0) data));
     (size_field F, VSize size); (capacity_field F, VSize cap)].
(* The element type, the storage and the size a header names. *)
Definition header_parts (F : anatomy) (v : value) : option (rty * option nat * nat) :=
  match v with
  | VObj c fs =>
      if Pos.eqb c (frame_class F) then
        match field_get (allocator_field F) fs, field_get (data_field F) fs, field_get (size_field F) fs with
        | Some (VVec t []), Some (VPtr None), Some (VInt (KU 64) n) => Some (t, None, Z.to_nat n)
        | Some (VVec t []), Some (VPtr (Some (Place b None [PIdx O]))), Some (VInt (KU 64) n) => Some (t, Some b, Z.to_nat n)
        | _, _, _ => None
        end
      else None
  | _ => None
  end.
Definition sequence_of (F : anatomy) (B : list (nat * cell)) (v : value) : option value :=
  match header_parts F v with
  | Some (t, None, _) => Some (VVec t [])
  | Some (t, Some b, n) =>
      match lookup b B with Some (Cell _ (VVec _ ys)) => Some (VVec t (firstn n ys)) | _ => None end
  | None => None
  end.
Fixpoint view_value (F : anatomy) (B : list (nat * cell)) (v : value) {struct v} : value :=
  let all := fix all (vs : list value) : list value :=
    match vs with [] => [] | v :: vs => view_value F B v :: all vs end in
  let fields := fix fields (fs : list (sym * value)) : list (sym * value) :=
    match fs with [] => [] | (f, v) :: fs => (f, view_value F B v) :: fields fs end in
  let rows := fix rows (rs : list (value * value)) : list (value * value) :=
    match rs with [] => [] | (a, b) :: rs => (view_value F B a, view_value F B b) :: rows rs end in
  match v with
  | VObj c fs => match sequence_of F B v with Some w => w | None => VObj c (fields fs) end
  | VVec t vs => VVec t (all vs)
  | VOpt t (Some w) => VOpt t (Some (view_value F B w))
  | VExp t e g w => VExp t e g (view_value F B w)
  | VUnexpected w => VUnexpected (view_value F B w)
  | VAlt i w => VAlt i (view_value F B w)
  | VUniq (Some w) => VUniq (Some (view_value F B w))
  | VMap o k w rs => VMap o k w (rows rs)
  | VInit vs => VInit (all vs)
  | _ => v
  end.
Definition view (F : anatomy) (h : hstore) : state :=
  State (map (fun x => (fst x, Cell (generation (snd x)) (view_value F (memory (blocks h)) (contents (snd x)))))
           (memory (client h)))
        (next (client h)).

(* Where a place that client code names lies: in its cell, or in a live slot of
   the storage of a buffer it goes through. A reference client code holds into
   a buffer is such a place; it is resolved when it is used. *)
Fixpoint crossing (F : anatomy) (v : value) (steps : list step) : option (option (nat * nat * list step)) :=
  match steps with
  | [] => Some None
  | st :: rest =>
      match st, header_parts F v with
      | PIdx i, Some (_, Some b, n) => if Nat.ltb i n then Some (Some (b, i, rest)) else None
      | PIdx _, Some (_, None, _) => None
      | _, _ => match step_get st v with Some w => crossing F w rest | None => None end
      end
  end.
Definition resolve (F : anatomy) (h : hstore) (p : place) : option spot :=
  match lookup (root p) (memory (client h)) with
  | Some c =>
      if current p c then
        match crossing F (contents c) (NativeCxxValue.path p) with
        | Some None => Some (Raw p)
        | Some (Some (b, i, rest)) => Some (Slot (Place b None (PIdx i :: rest)))
        | None => None
        end
      else None
  | None => None
  end.
