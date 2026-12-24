(* A small-step machine for the member functions of detail::OrderedTable, run
   from their text below the level at which NativeUnrLibrary treats a table as
   a list of rows.

   Place under the M7 theorem. NativeUnrHost.source_host runs the text of the
   kernel, but an OrderedTable there is a `VMap` and its operations are those
   of NativeUnrLibrary (trust row library-primitives, OrderedTable). This
   machine runs kernel/include/cppl/kernel/ordered_table.hpp itself: the object
   is the `root_` its class declares, each row is a node the text makes with
   std::make_unique, and each operation of a member function is one transition.
   NativeUnrTableSource turns the parsed functions into commands of this
   machine.

   The store is NativeUnrBufferMachine.hstore, with the same three parts and
   the same reason for keeping their names apart: `client` (what client code
   names, and its clock), `autos` (the automatic objects of the member
   functions in progress) and `blocks` (storage from operator new). A node is
   a cell of `blocks` that holds the node object as NativeKernelOrderedTable
   writes it (`node`), a `Node*` is `VPtr (Some (at_cell a))` and a
   std::unique_ptr<Node> is NativeCxxHeap.owner a, so that
   NativeKernelOrderedTable.nodes_in over `memory (blocks h)` is the tree.

   What this machine has that the machine of FrameBuffer has not.
   - Storage for a node. A table asks `[Row k w]`, the platform's node of a
     row, in one of two ways, because the library map of source_host does.
     `TRequest` asks at the client's clock as the first request there and
     moves the clock: that is `acquire` of an emplace, so the request of the
     text is the request of the library, on the same platform. A copy of a
     value is one `Acquire` of all its needs: `TOpen` names the clock at which
     the copy begins and moves it, and `TRequestIn` asks the next requests of
     that operation and leaves the clock. `TPlace` then begins the object in a
     cell of its own and `TDrop` gives the cell back.
   - The order. `Less{}` of std::less is the comparison of two integers and
     takes no step of client code. An order of the program is client code:
     at `TAsk` this machine has no step. A host runs the function of the
     program on the two places and resumes the text with its answer, or
     unwinds it with what the function threw.
   - The end of what a value owns. `TDelete v` ends every node that the value
     v owns: the members of the node in reverse, then its cell, as
     NativeCxxHeap.delete does, and the same for what the row of the node
     holds. It is one transition for each owner and each object, so a tree of
     any height is ended without a bound on a depth. A table inside a value
     is the map whose one row holds the owner of its root
     (NativeUnrTableLibrary.planted), so the tables in the rows of a table
     end with it.
   - A scope that owns. `TCleanup c` is the frame of a local std::unique_ptr
     or of a member of an object under construction: an exception that passes
     it runs c, which ends with `TResume`, and goes on. An exception out of c
     ends the run as std::terminate does. `TAbort` is std::terminate itself,
     which a failed assert calls.

   The first operation without a meaning is a Fault, as in NativeUnrMachine
   and by the rules of NativeCxxHeap, the big-step reading of the same text:
   an object in storage that is gone, giving back storage that is gone, a
   read of a member that has no value. This machine refuses whatever that
   reading refuses.

   One premise on the values of client code is read off `TDelete`: a
   std::unique_ptr whose pointee is a pointer to the first object of a cell
   is the owner of a node. NativeCxxValue.copying makes the same reading (such
   a value has no copy), and the kernel has no Box of a pointer. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeap NativeUnrTarget NativeUnrBufferMachine.
Import ListNotations.
Local Open Scope list_scope.

(* An instance of the class template: the types of key and value, and the
   class of the order when it is not std::less. *)
Record instance := Instance { i_key : rty; i_value : rty; i_order : option sym }.
Definition natural (T : instance) : bool := match i_order T with None => true | Some _ => false end.

(* An object begins in storage of its own; the storage is given back. *)
Definition placed (v : value) (h : hstore) : hstore :=
  HStore (client h) (autos h) (State ((next (blocks h), Cell 0 v) :: memory (blocks h)) (S (next (blocks h))))
    (operation h) (asked h).
Definition dropped (a : nat) (h : hstore) : option hstore :=
  match remove_cell a (memory (blocks h)) with
  | Some M => Some (HStore (client h) (autos h) (State M (next (blocks h))) (operation h) (asked h))
  | None => None
  end.
(* The operation in progress has asked n more times. *)
Definition more (n : nat) (h : hstore) : hstore :=
  HStore (client h) (autos h) (blocks h) (operation h) (asked h + n).

Inductive tcommand : Type :=
| TLoad (l : spot) (k : value -> tcommand)                 (* an object with a value *)
| TPeek (l : spot) (k : value -> tcommand)                 (* whatever lies there *)
| TWrite (structural : bool) (l : spot) (v : value) (k : tcommand)
| TRequest (ds : list need) (k : tcommand)                 (* asked at the client's clock, which moves *)
| TOpen (k : tcommand)                                     (* a copy begins at the client's clock, which moves *)
| TRequestIn (ds : list need) (k : tcommand)               (* the next requests of the copy in progress *)
| TPlace (v : value) (k : nat -> tcommand)                 (* an object begins in storage of its own *)
| TDrop (a : nat) (k : tcommand)                           (* its storage is given back *)
| TDelete (v : value) (k : tcommand)                       (* what v owns ends *)
| TBegin (v : value) (k : place -> tcommand)               (* an automatic object begins *)
| TEnter (f : tframe) (k : tcommand)
| TLeave (k : tcommand)
| TLoop (turn : tcommand) (k : hcontrol -> tcommand)
| TTurn (leaving : option hcontrol)                        (* a turn of the innermost loop ends *)
| TCall (batch : bool) (T : instance) (i : positive) (args : list hrv) (k : hrv -> tcommand)
| TReturn (r : hrv)
| TRaise (e : exception_kind)
| TAsk (o : sym) (a b : hrv) (k : bool -> tcommand)        (* Less{}(a, b) of an order of the program *)
| TResume                                                  (* a cleanup is over *)
| TAbort                                                   (* std::terminate *)
| TStuck (op : NativeUnrTarget.operation)
with tframe : Type :=
| TAutomatic (a : nat)
| TNoexcept
| TTurns (turn : tcommand) (k : hcontrol -> tcommand)
| TCaller (k : hrv -> tcommand)
| TCleanup (c : tcommand)                                  (* runs when an exception passes *)
| TPending (e : exception_kind).                           (* the exception a cleanup interrupts *)

Inductive tconfig : Type :=
| TRunning (c : tcommand) (K : list tframe) (h : hstore)
| TUnwound (e : exception_kind) (K : list tframe) (h : hstore)
| TStopped (o : outcome hstore hrv).

Definition twrong (op : NativeUnrTarget.operation) : event * tconfig := (Fault op, TStopped Undefined).

(* What the values own ends, in the order given. *)
Fixpoint delete_all (vs : list value) (k : tcommand) : tcommand :=
  match vs with [] => k | v :: vs => TDelete v (delete_all vs k) end.
(* The members of an object and the entries of a map, last first. *)
Definition parts (fs : list (sym * value)) : list value := rev (map snd fs).
Definition entries (rows : list (value * value)) : list value := rev (flat_map (fun r => [fst r; snd r]) rows).

Section Steps.
Variable E : platform.
(* The body of a member function of an instance, on arguments; `batch` says
   that a copy is in progress, whose operation its requests belong to. *)
Variable enter : bool -> instance -> positive -> list hrv -> tcommand.

(* How many requests of an operation a list of needs makes: `serve` numbers
   the ones that reach the allocator. *)
Fixpoint asks (op : nat) (ds : list need) : nat :=
  match ds with
  | [] => 0
  | d :: ds => match demand_of E op d with Ask _ => S (asks op ds) | _ => asks op ds end
  end.

Definition tunwind (e : exception_kind) (K : list tframe) (h : hstore) : event * tconfig :=
  match K with
  | [] => (Action Unwind, TStopped (Raised h e))
  | TAutomatic a :: K => match popped a h with
                         | Some h' => (Action Destroy, TUnwound e K h') | None => twrong Destroy end
  | TNoexcept :: _ | TPending _ :: _ => (Action Unwind, TStopped Terminated)
  | TTurns _ _ :: K | TCaller _ :: K => (Action Unwind, TUnwound e K h)
  | TCleanup c :: K => (Action Unwind, TRunning c (TPending e :: K) h)
  end.

Definition tperform (c : tcommand) (K : list tframe) (h : hstore) : option (event * tconfig) :=
  match c with
  | TLoad l k => Some match spot_fetch h l with
      | Some v => if proper v then (Action Access, TRunning (k v) K h) else twrong Access
      | None => twrong Access end
  | TPeek l k => Some match spot_fetch h l with
      | Some v => (Action Access, TRunning (k v) K h) | None => twrong Access end
  | TWrite b l v k => Some match spot_assign b h l v with
      | Some h' => (written b l v, TRunning k K h') | None => twrong Access end
  | TRequest ds k => Some (RequestAt (next (client h)) 0 ds,
      match serve E (next (client h)) 0 ds with
      | Some e => TUnwound e K (ticked h) | None => TRunning k K (ticked h) end)
  | TOpen k => Some (RequestAt (next (client h)) 0 [], TRunning k K (started h))
  | TRequestIn ds k => Some (RequestAt (operation h) (asked h) ds,
      match serve E (operation h) (asked h) ds with
      | Some e => TUnwound e K (more (asks (operation h) ds) h)
      | None => TRunning k K (more (asks (operation h) ds) h) end)
  | TPlace v k => Some (Action Construct, TRunning (k (next (blocks h))) K (placed v h))
  | TDrop a k => Some match dropped a h with
      | Some h' => (Action Release, TRunning k K h') | None => twrong Release end
  | TDelete v k => Some match v with
      | VUniq None => (Action Destroy, TRunning k K h)
      | VUniq (Some (VPtr (Some (Place a None [])))) =>
          match lookup a (memory (blocks h)) with
          | Some (Cell _ (VObj _ fs)) => (Action Destroy, TRunning (delete_all (parts fs) (TDrop a k)) K h)
          | _ => twrong Destroy
          end
      | VUniq (Some w) => (Action Destroy, TRunning (TDelete w k) K h)
      | VObj _ fs => (Action Destroy, TRunning (delete_all (parts fs) k) K h)
      | VVec _ xs => (Action Destroy, TRunning (delete_all (rev xs) k) K h)
      | VMap _ _ _ rows => (Action Destroy, TRunning (delete_all (entries rows) k) K h)
      | VOpt _ (Some w) | VExp _ _ _ w | VUnexpected w | VAlt _ w => (Action Destroy, TRunning (TDelete w k) K h)
      | _ => (Action Destroy, TRunning k K h)
      end
  | TBegin v k => Some (Action Construct,
      TRunning (k (at_cell (next (autos h)))) (TAutomatic (next (autos h)) :: K) (pushed v h))
  | TEnter f k => Some (Action Control, TRunning k (f :: K) h)
  | TLeave k => Some match K with
      | TAutomatic a :: K => match popped a h with
                             | Some h' => (Action Destroy, TRunning k K h') | None => twrong Destroy end
      | (TNoexcept | TCleanup _) :: K => (Action Control, TRunning k K h)
      | _ => twrong Control end
  | TLoop turn k => Some (Action Control, TRunning turn (TTurns turn k :: K) h)
  | TTurn leaving => Some match K with
      | TTurns turn k :: K => (Action Control, match leaving with
          | None => TRunning turn (TTurns turn k :: K) h | Some c => TRunning (k c) K h end)
      | _ => twrong Control end
  | TCall b T i args k => Some (Action Control, TRunning (enter b T i args) (TCaller k :: K) h)
  | TReturn r => Some match K with
      | [] => (Action Control, TStopped (Returned h r))
      | TCaller k :: K => (Action Control, TRunning (k r) K h)
      | _ => twrong Control end
  | TRaise e => Some (Action Throw, TUnwound e K h)
  | TAsk _ _ _ _ => None
  | TResume => Some match K with
      | TPending e :: K => (Action Unwind, TUnwound e K h)
      | _ => twrong Control end
  | TAbort => Some (Action Control, TStopped Terminated)
  | TStuck op => Some (twrong op)
  end.

Definition tstep (x : tconfig) : option (event * tconfig) :=
  match x with
  | TRunning c K h => tperform c K h
  | TUnwound e K h => Some (tunwind e K h)
  | TStopped _ => None
  end.

(* Where the text waits for client code. *)
Definition asking (x : tconfig) : Prop := exists o a b k K h, x = TRunning (TAsk o a b k) K h.

(* The machine stops only with an outcome or at a question to the order. *)
Theorem tprogress : forall x, (exists o, x = TStopped o) \/ asking x \/ exists e y, tstep x = Some (e, y).
Proof.
  intros [c K h|e K h|o].
  - cbn [tstep]. destruct (tperform c K h) as [[e y]|] eqn:P; [right; right; eauto|].
    destruct c; try (cbn in P; discriminate). right; left. unfold asking. repeat eexists.
  - right; right. cbn [tstep]. destruct (tunwind e K h) as [a y]. eauto.
  - left. eexists; reflexivity.
Qed.

(* A Fault is the last step, and it ends the run as undefined. *)
Theorem tfault_stops : forall x op y, tstep x = Some (Fault op, y) -> y = TStopped Undefined.
Proof.
  intros [c K h|e K h|o] op y H; cbn in H; [|unfold tunwind in H|discriminate].
  - destruct c; cbn in H; try discriminate;
      repeat match goal with
      | H : Some _ = Some _ |- _ => inversion H; clear H; subst
      | H : context [match ?t with _ => _ end] |- _ => destruct t eqn:?
      | H : (_, _) = (_, _) |- _ => inversion H; clear H; subst
      | H : twrong _ = (_, _) |- _ => unfold twrong in H
      | H : written _ _ _ = Fault _ |- _ => exfalso; exact (written_no_fault _ _ _ _ H)
      end; try reflexivity; try discriminate.
  - repeat match goal with
      | H : Some _ = Some _ |- _ => inversion H; clear H; subst
      | H : context [match ?t with _ => _ end] |- _ => destruct t eqn:?
      | H : (_, _) = (_, _) |- _ => inversion H; clear H; subst
      | H : twrong _ = (_, _) |- _ => unfold twrong in H
      end; try reflexivity; try discriminate.
Qed.

(* The record of the step a configuration is about to make: its requests with
   the answers of the platform, and its accesses through a spot client code
   named (NativeUnrBufferMachine.note). The copy that `TOpen` begins is on
   record as a request of nothing at its clock. *)
Definition tnoted (x : tconfig) : list note :=
  match x with
  | TRunning (TLoad l _) _ h =>
      if is_seen l then match spot_fetch h l with Some v => [Looked l v] | None => [] end else []
  | TRunning (TPeek l _) _ h =>
      if is_seen l then match spot_fetch h l with Some v => [Peeked l v] | None => [] end else []
  | TRunning (TWrite b l v _) _ _ => if is_seen l then [Wrote b l v] else []
  | TRunning (TRequest ds _) _ h => [Acquired (next (client h)) ds (serve E (next (client h)) 0 ds)]
  | TRunning (TOpen _) _ h => [Acquired (next (client h)) [] None]
  | TRunning (TRequestIn ds _) _ h => [Claimed (operation h) (asked h) ds (serve E (operation h) (asked h) ds)]
  | _ => []
  end.

(* A run, with its events and its record. *)
Inductive truns : tconfig -> list event -> list note -> tconfig -> Prop :=
| TRest x : truns x [] [] x
| TNext x e y es ns z : tstep x = Some (e, y) -> truns y es ns z -> truns x (e :: es) (tnoted x ++ ns) z.

Lemma truns_trans : forall x es ns y fs ms z, truns x es ns y -> truns y fs ms z -> truns x (es ++ fs) (ns ++ ms) z.
Proof.
  intros x es ns y fs ms z H G. induction H; [exact G|]. cbn [app]. rewrite <- app_assoc. eapply TNext; eauto.
Qed.

(* A run that has not ended in undefined behaviour met none on its way. *)
Theorem truns_defined : forall x es ns y, truns x es ns y -> y <> TStopped Undefined -> Forall defined es.
Proof.
  intros x es ns y H N. induction H as [|x e y es ns z S R IH]; [constructor|]. constructor; [|exact (IH N)].
  destruct e; try exact I. pose proof (tfault_stops _ _ _ S) as ->.
  inversion R; subst; [contradiction N; reflexivity | discriminate].
Qed.

(* One run, of which every other is a beginning: the machine is a function. *)
Theorem truns_split : forall x es ns z, truns x es ns z -> tstep z = None -> forall fs ms y, truns x fs ms y ->
  exists rest more, es = fs ++ rest /\ ns = ms ++ more /\ truns y rest more z.
Proof.
  intros x es ns z H N fs ms y G. revert es ns H.
  induction G as [x|x e y fs ms u S G IH]; intros es ns H; [exists es, ns; repeat split; exact H|].
  inversion H as [w|w a v rs qs w' S' H']; subst; [congruence|].
  rewrite S in S'. injection S' as <- <-. destruct (IH rs qs H') as (rest & more & -> & -> & R).
  exists rest, more. split; [reflexivity|]. split; [apply app_assoc | exact R].
Qed.

(* The questions among the events are the questions on record, in order, and
   each is on record with the answer the platform gives. *)
Lemma tstep_question : forall x e y, tstep x = Some (e, y) ->
  question e = flat_map NativeUnrBufferMachine.asking (tnoted x).
Proof.
  intros [c K h|a K h|o] e y H; cbn [tstep] in H; [| |discriminate].
  - destruct c; cbn [tperform] in H; cbn [tnoted]; try discriminate;
      repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      unfold twrong in H; injection H as <- _; rewrite ?written_quiet;
      repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      reflexivity.
  - unfold tunwind in H. cbn [tnoted].
    repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      unfold twrong in H; injection H as <- _; reflexivity.
Qed.
Theorem truns_questions : forall x es ns y, truns x es ns y ->
  flat_map question es = flat_map NativeUnrBufferMachine.asking ns.
Proof.
  intros x es ns y H. induction H as [|x e y es ns z S _ IH]; [reflexivity|].
  cbn [flat_map]. rewrite flat_map_app, (tstep_question _ _ _ S), IH. reflexivity.
Qed.
Definition tanswered (n : note) : Prop :=
  match n with
  | Claimed op i ds a => a = serve E op i ds
  | Acquired op ds a => a = serve E op 0 ds
  | _ => True
  end.
Theorem truns_answered : forall x es ns y, truns x es ns y -> Forall tanswered ns.
Proof.
  intros x es ns y H. induction H as [|x e y es ns z _ _ IH]; [constructor|]. apply Forall_app. split; [|exact IH].
  destruct x as [c K h|a K h|o]; cbn [tnoted]; [|constructor|constructor].
  destruct c; cbn [tnoted]; repeat match goal with |- context [match ?b with _ => _ end] => destruct b end;
    repeat constructor.
Qed.
End Steps.
