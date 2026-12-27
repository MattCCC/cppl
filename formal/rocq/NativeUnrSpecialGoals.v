(* What the programs of NativeUnrSpecialLibrary and the special members read by
   NativeUnrSpecialSource do, as statements, and what an object in cells has to
   do with the value the abstract machine keeps for it. A statement is a Prop
   `name_goal`, and the theorem `name_goal_holds`, in the module of its
   program, is its proof: a statement without that theorem claims nothing.

   `stands` relates the value v of NativeCxxMachine to the object w that lies in
   the storage M and owns the cells A. In v a Box holds the value of its object,
   in w the address of the cell where that object lies. A moved-from object
   (VMoved) is some object that owns nothing (`hollow`). A run of the abstract
   machine can do no more with one than assign to it, end it, move the object
   it is a part of and bind a reference to it, and to read it is undefined
   there, so the relation says nothing else of it.

   One request of the abstract machine, a list of needs at one clock, is a row
   of requests here, one for each need (`in_turn`), up to the first that is
   refused; `serve_in_turn` says that the row ends as the list does, and
   `library_copy` what the abstract copy does in the same words. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLogic NativeKernelOrderedTable
  NativeKernelOrderedTableHeights NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require NativeUnrBufferLogic NativeUnrBufferContracts.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

(* ------------------------------------------------------------------------ *)
(* Objects in cells. *)

Definition is_object (v : value) : Prop := match v with VObj _ _ => True | _ => False end.
(* NativeKernelCapabilityMembers.acceptance_object and emptied. *)
Definition acceptance_members (p : value) (r : option nat) (b : bool) : list (sym * value) :=
  [(F_proposition_, p); (F_revision, VShared r); (F_valid, VBool b)].
Definition emptied : value := VObj C_Acceptance (acceptance_members (enc_of_prop Syntax.PFalse) None false).
(* A Proposition holds one alternative, and where that is Falsity it is the one
   object of that class: Acceptance::invalidate assigns Proposition{Falsity{}}. *)
Definition proposition (p : value) : Prop := exists i x, p = VObj C_Proposition [(F_node, VAlt i x)] /\
  forall y, enc_of_prop Syntax.PFalse = VObj C_Proposition [(F_node, VAlt i y)] -> x = y.
(* An object has each member once, and one of a class whose text names its
   members has those members. *)
Definition declared (c : sym) (gs : list (sym * value)) : Prop :=
  NoDup (map fst gs) /\
  (c = C_Acceptance -> exists p r b, gs = acceptance_members p r b /\ proposition p) /\
  (c = C_Context -> exists ds r, gs = [(F_definitions, VVec (RClass C_Definition) ds); (F_revision, VShared r)]).

(* An object that owns nothing. *)
Fixpoint hollow (w : value) : Prop :=
  let all := fix all (ws : list value) : Prop := match ws with [] => True | w :: ws => hollow w /\ all ws end in
  let fields := fix fields (gs : list (sym * value)) : Prop := match gs with
    | [] => True | (_, w) :: gs => hollow w /\ fields gs end in
  match w with
  | VObj c gs => if Pos.eqb c C_Box then gs = [(F_own, VUniq None)] else declared c gs /\ fields gs
  | VVec _ ws => all ws
  | VOpt _ (Some w) | VExp _ _ _ w | VUnexpected w | VAlt _ w => hollow w
  | VMap o k z _ => w = planted o k z (VUniq None)
  | VUniq _ | VMoved | VUninit _ | VInit _ => False
  | _ => True
  end.

Section Relation.
(* Which place here is a place of the abstract machine is for the host to say: a
   place inside a Box is one in the cell of its object. *)
Variable points : place -> place -> Prop.
Variable M : heap.

(* The cells in the order in which a copy makes them: an object, then what it
   owns, member by member. *)
Fixpoint stands (v w : value) (A : list nat) {struct v} : Prop :=
  let all := fix all (vs ws : list value) (A : list nat) : Prop := match vs, ws with
    | [], [] => A = []
    | v :: vs, w :: ws => exists B C, A = B ++ C /\ stands v w B /\ all vs ws C
    | _, _ => False end in
  let fields := fix fields (fs gs : list (sym * value)) (A : list nat) : Prop := match fs, gs with
    | [], [] => A = []
    | (f, v) :: fs, (g, w) :: gs => f = g /\ exists B C, A = B ++ C /\ stands v w B /\ fields fs gs C
    | _, _ => False end in
  let entries := fix entries (rs xs : list (value * value)) (A : list nat) : Prop := match rs, xs with
    | [], [] => A = []
    | (a, b) :: rs, (x, y) :: xs => exists B C D, A = B ++ C ++ D /\ stands a x B /\ stands b y C /\ entries rs xs D
    | _, _ => False end in
  match v, w with
  | VMoved, _ => hollow w /\ A = []
  | VObj c fs, VObj d gs => c = d /\
      if Pos.eqb c C_Box then
        match fs with
        | [(f, VUniq None)] => f = F_own /\ gs = [(F_own, VUniq None)] /\ A = []
        | [(f, VUniq (Some x))] => f = F_own /\ is_object x /\ exists a g y B,
            gs = [(F_own, owner a)] /\ A = a :: B /\ lookup a M = Some (Cell g y) /\ stands x y B
        | _ => False
        end
      else declared c gs /\ fields fs gs A
  | VUniq _, _ => False                                (* only a Box has one *)
  | VVec t vs, VVec u ws => t = u /\ all vs ws A
  | VOpt t None, VOpt u None => t = u /\ A = []
  | VOpt t (Some v), VOpt u (Some w) => t = u /\ stands v w A
  | VExp t e b v, VExp u f c w => t = u /\ e = f /\ b = c /\ stands v w A
  | VUnexpected v, VUnexpected w => stands v w A
  | VAlt i v, VAlt j w => i = j /\ stands v w A
  | VMap o k z rs, _ => exists t B, w = planted o k z (owner_of t) /\ nodes_in M None t /\ heights_ok t /\
      avl_balanced (NativeKernelOrderedTableHeights.shape t) /\ (depth t < 2 ^ 31)%Z /\ A = preorder t ++ B /\ entries rs (rows t) B
  | VPtr (Some p), VPtr (Some q) => points p q /\ A = []
  | VRef p, VRef q => points p q /\ A = []
  | VSpan p i n, VSpan q j m => points p q /\ i = j /\ n = m /\ A = []
  | VIter p i, VIter q j => points p q /\ i = j /\ A = []
  | VPtr None, _ | VInt _ _, _ | VEnum _ _, _ | VStr _, _ | VShared _, _ | VOrder _, _ | VUnit, _ | VUninit _, _ => w = v /\ A = []
  | _, _ => False
  end.
End Relation.

(* The tables a copy goes through hold integers: the one the kernel copies is
   Expression::terms of linear.cpp, from std::uint32_t to Wide. A table whose
   rows ask for storage is copied by its text in the order of the tree, and
   copy_demands lists it in the order of the keys. *)
Definition integral (t : rty) (v : value) : Prop := (exists k z, v = VInt k z) /\ settled kernel_layout t v.
Fixpoint plain_tables (v : value) : Prop :=
  let all := fix all (vs : list value) : Prop := match vs with [] => True | v :: vs => plain_tables v /\ all vs end in
  let fields := fix fields (fs : list (sym * value)) : Prop := match fs with
    | [] => True | (_, v) :: fs => plain_tables v /\ fields fs end in
  match v with
  | VObj _ fs => fields fs
  | VVec _ vs => all vs
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v | VUniq (Some v) => plain_tables v
  | VMap _ k z rs => k <> RSpan /\ z <> RSpan /\ Forall (fun r => integral k (fst r) /\ integral z (snd r)) rs
  | _ => True
  end.

(* ------------------------------------------------------------------------ *)
(* Requests. *)

Fixpoint in_turn (E : platform) (op q : nat) (ds : list need) : list note :=
  match ds with
  | [] => []
  | d :: ds => Claimed op q [d] (serve E op q [d]) ::
      match serve E op q [d] with Some _ => [] | None => in_turn E op (q + asks E op [d]) ds end
  end.
Definition answer (ns : list note) : option exception_kind :=
  match rev ns with Claimed _ _ _ a :: _ => a | _ => None end.
Lemma serve_cons : forall E op q d ds, serve E op q (d :: ds) =
  match serve E op q [d] with Some e => Some e | None => serve E op (q + asks E op [d]) ds end.
Proof.
  intros E op q d ds. cbn [serve asks]. destruct (demand_of E op d) as [| |r]; try reflexivity.
  - rewrite Nat.add_0_r. reflexivity.
  - destruct (difference_max <? bytes r)%Z; [reflexivity|]. destruct (refuses E op q r); [reflexivity|].
    rewrite Nat.add_1_r. reflexivity.
Qed.
(* The row of requests ends as the one request of the abstract machine does. *)
Theorem serve_in_turn : forall E op ds q, answer (in_turn E op q ds) = serve E op q ds.
Proof.
  intros E op ds. induction ds as [|d ds IH]; intros q; [reflexivity|]. rewrite serve_cons. cbn [in_turn].
  destruct (serve E op q [d]) as [e|] eqn:S; [reflexivity|]. rewrite <- IH. unfold answer. cbn [rev].
  destruct (in_turn E op (q + asks E op [d]) ds) as [|n ns] eqn:T; [reflexivity|].
  destruct (rev (n :: ns)) as [|x xs] eqn:R; [|reflexivity].
  apply (f_equal (@List.length note)) in R. rewrite length_rev in R. discriminate.
Qed.
(* Where all is granted every need has been asked for, in its order. *)
Theorem in_turn_whole : forall E op ds q, serve E op q ds = None ->
  flat_map (fun n => match n with Claimed _ _ d _ => d | _ => [] end) (in_turn E op q ds) = ds.
Proof.
  intros E op ds. induction ds as [|d ds IH]; intros q S; [reflexivity|]. rewrite serve_cons in S. cbn [in_turn flat_map].
  destruct (serve E op q [d]); [discriminate|]. cbn [app]. rewrite (IH _ S). reflexivity.
Qed.

(* The record of a copy at the client's clock c, where NativeUnrBufferContracts.
   copy_notes has the one request of the library, and its ending. *)
Definition spelled (E : platform) (c : nat) (v : value) : list note :=
  if NativeUnrBufferContracts.copy_asks v then Acquired c [] None :: in_turn E c 0 (copy_needs v) else [].
Definition gives (E : platform) (c : nat) (v w : value) : ending value :=
  match NativeUnrBufferContracts.copy_gives E c v w with
  | NativeUnrBufferLogic.Normal x => Normal x | NativeUnrBufferLogic.Thrown e => Thrown e end.
Theorem library_copy : forall E v d s, copying v <> CopyMoved -> NativeCxxMachine.copy E v d s =
  let t := State (memory s) (NativeUnrBufferContracts.copy_clock (next s) v) in
  Some match gives E (next s) v v with Normal w => Returned t w | Thrown e => Raised t e end.
Proof.
  intros E v d [M c] C. unfold NativeCxxMachine.copy, gives, NativeUnrBufferContracts.copy_gives,
    NativeUnrBufferContracts.copy_clock, NativeUnrBufferContracts.copy_asks. cbn [memory next].
  destruct (copying v); [destruct (owns_storage v) | | contradiction]; try reflexivity;
    unfold chain, NativeCxxMachine.acquire; cbn [next memory]; destruct (serve E c 0 (copy_needs v)); reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* Stores. *)

(* What a program leaves of everything but the storage and the client's clock. *)
Definition rested (h h' : hstore) : Prop :=
  memory (client h') = memory (client h) /\ memory (autos h') = memory (autos h) /\ next (autos h) <= next (autos h').
(* n new cells on the storage as it was. *)
Definition enlarged (n : nat) (h h' : hstore) : Prop :=
  next (blocks h') = next (blocks h) + n /\ exists N, map fst N = rev (seq (next (blocks h)) n) /\
  memory (blocks h') = N ++ memory (blocks h).
(* The storage as it was; the names of what was given back are used up. *)
Definition restored (h h' : hstore) : Prop :=
  memory (blocks h') = memory (blocks h) /\ next (blocks h) <= next (blocks h').
Definition without (X : list nat) (h : hstore) : hstore :=
  HStore (client h) (autos h)
    (State (filter (fun c => negb (existsb (Nat.eqb (fst c)) X)) (memory (blocks h))) (next (blocks h)))
    (operation h) (asked h).
(* The version of the cell of l has moved on by n. *)
Definition moved_on (n a : nat) (M : heap) : heap :=
  match lookup a M with Some (Cell g x) => update a (Cell (n + g) x) M | None => M end.
Fixpoint revised (n : nat) (l : spot) (h : hstore) : hstore :=
  let on (s : state) (p : place) := State (moved_on n (root p) (memory s)) (next s) in
  match l with
  | Auto p => HStore (client h) (on (autos h) p) (blocks h) (operation h) (asked h)
  | Slot p => HStore (client h) (autos h) (on (blocks h) p) (operation h) (asked h)
  | Raw p => HStore (on (client h) p) (autos h) (blocks h) (operation h) (asked h)
  | Seen l => revised n l h
  end.
(* h with w for the object at l. *)
Definition put_at (l : spot) (w : value) (h h' : hstore) : Prop :=
  exists h1 n, spot_assign false h l w = Some h1 /\ h' = revised n l h1.
(* A reference to an object that no member function named from outside: not on
   record, older than the automatic objects to come, and without a version, for
   a structural write in the object ends the places that carry one. *)
Definition settled_at (h : hstore) (l : spot) (w : value) : Prop :=
  spot_fetch h l = Some w /\ is_seen l = false /\ outer (next (autos h)) l /\ version (spot_place l) = None.
(* The object at l is in none of the cells X; neither of two objects is in the other. *)
Fixpoint aside (l : spot) (X : list nat) : Prop :=
  match l with Slot p => ~ In (root p) X | Seen l => aside l X | _ => True end.
Definition untouched (l m : spot) : Prop :=
  forall b h u h', spot_assign b h l u = Some h' -> spot_fetch h' m = spot_fetch h m.
Definition apart (l m : spot) : Prop := untouched l m /\ untouched m l.

(* ------------------------------------------------------------------------ *)
(* Copies. *)

(* Inside a copy in progress. On every ending the source is as it was, for the
   storage that was there is. *)
Definition clone_goal : Prop := forall points (E : platform) h v w A,
  stands points (memory (blocks h)) v w A -> numbered h -> copying v <> CopyMoved -> plain_tables v ->
  twp E kernel_special (kclone w) h (fun ns h' x =>
    ns = in_turn E (operation h) (asked h) (copy_needs v) /\
    rested h h' /\ next (client h') = next (client h) /\ operation h' = operation h /\
    match x, serve E (operation h) (asked h) (copy_needs v) with
    | Normal w', None => copying v = CopyOk /\ asked h' = asked h + asks E (operation h) (copy_needs v) /\
        enlarged (List.length A) h h' /\
        stands points (memory (blocks h')) v w' (seq (next (blocks h)) (List.length A))
    | Thrown e, Some e' => e = e' /\ restored h h'
    | Thrown e, None => copying v = CopyEmptyBox /\ e = InvalidBoxFailure /\ restored h h'
    | Normal _, Some _ => False
    end).
(* The object at l read and copied at the client's clock, in the shape of
   NativeUnrBufferContracts.argument_copy: the same reading of the source, the
   clock and the ending of the library's one step. *)
Definition copy_goal : Prop := forall points (E : platform) h l v w A,
  let c := next (client h) in
  spot_fetch h l = Some w -> stands points (memory (blocks h)) v w A -> numbered h ->
  copying v <> CopyMoved -> plain_tables v ->
  twp E kernel_special (x <- load l ; kcopy false x) h (fun ns h' x =>
    ns = looked l w ++ spelled E c v /\ rested h h' /\ next (client h') = NativeUnrBufferContracts.copy_clock c v /\
    exists w', x = gives E c v w' /\
      match x with
      | Normal _ => enlarged (List.length A) h h' /\
          stands points (memory (blocks h')) v w' (seq (next (blocks h)) (List.length A))
      | Thrown _ => restored h h'
      end).

(* ------------------------------------------------------------------------ *)
(* Moves. *)

(* What a move leaves of w: a null std::unique_ptr by the standard, an empty
   vector, string and table by libstdc++, and of the two classes that write
   their moves what their text leaves. *)
Fixpoint left_by (w : value) : value :=
  match w with
  | VObj c fs =>
      if Pos.eqb c C_Acceptance then emptied else if Pos.eqb c C_Context then enc_context [] None
      else VObj c (map (fun f => (fst f, left_by (snd f))) fs)
  | VVec t _ => VVec t []
  | VStr _ => VStr ""
  | VMap o k z _ => planted o k z (VUniq None)
  | VShared _ => VShared None
  | VUniq _ => VUniq None
  | VOpt t (Some w) => VOpt t (Some (left_by w))
  | VExp t e b w => VExp t e b (left_by w)
  | VUnexpected w => VUnexpected (left_by w)
  | VAlt i w => VAlt i (left_by w)
  | _ => w
  end.
(* An object that can be read, with a value in each of its integers. The
   error carried by an unexpected moves with the expression. *)
Fixpoint movable (v : value) : bool :=
  match v with
  | VUninit _ | VInit _ => false
  | VObj _ fs => forallb (fun f => movable (snd f)) fs
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v => movable v
  | _ => true
  end.
(* The object at l moved into a new one. A part of v may have been moved from. *)
Definition take_goal : Prop := forall points (E : platform) h l v w A,
  settled_at h l w -> stands points (memory (blocks h)) v w A -> movable v = true ->
  twp E kernel_special (ktake l w) h (fun ns h' x =>
    ns = [] /\ x = Normal w /\ exists h1, put_at l (left_by w) h h1 /\ aged h1 h').
(* What is left stands for what the abstract machine leaves, in any storage. *)
Definition left_goal : Prop := forall points M v w A, stands points M v w A -> movable v = true ->
  forall N, stands points N (moved_from v) (left_by w) [].

(* Two objects of one type, as far as their values tell it. *)
Fixpoint alike (o w : value) {struct w} : Prop :=
  let fields := fix fields (os ws : list (sym * value)) {struct ws} : Prop := match os, ws with
    | [], [] => True
    | (f, o) :: os, (g, w) :: ws => f = g /\ alike o w /\ fields os ws
    | _, _ => False end in
  match o, w with
  | VObj c os, VObj d ws => c = d /\ fields os ws
  | VOpt t (Some o), VOpt u (Some w) => t = u /\ alike o w
  | VOpt _ _, VOpt _ _ => True
  | VAlt i o, VAlt j w => if Nat.eqb i j then alike o w else True
  | VExp t e b o, VExp u f c w => if Bool.eqb b c then t = u /\ e = f /\ alike o w else True
  | VVec _ _, VVec _ _ | VStr _, VStr _ | VUniq _, VUniq _ | VShared _, VShared _ => True
  (* The text of a table moves the root and nothing that says what the table is of. *)
  | VMap a k z _, VMap b l y _ => a = b /\ k = l /\ z = y
  | _, _ => is_scalar w = true /\ adapt kernel_layout o w = Some w
  end.
(* Move assignment to the object o at l from the object v at m: what o owned is
   given back. The source is in nothing the target owns: C++ would read it after
   its end, where the abstract machine has it still. *)
Definition give_goal : Prop := forall points (E : platform) h l m o wo B v w A,
  settled_at h l wo -> settled_at h m w -> apart l m -> aside l B -> aside m B ->
  stands points (memory (blocks h)) o wo B -> stands points (memory (blocks h)) v w A ->
  NoDup B -> numbered h -> movable v = true -> alike wo w ->
  twp E kernel_special (kgive l wo m w) h (fun ns h' x =>
    ns = [] /\ x = Normal tt /\
    exists h1 h2, put_at m (left_by w) h h1 /\ put_at l w h1 h2 /\ aged (without B h2) h').
(* Assignment of a prvalue. *)
Definition settle_goal : Prop := forall points (E : platform) h l o wo B v w A,
  settled_at h l wo -> aside l B ->
  stands points (memory (blocks h)) o wo B -> stands points (memory (blocks h)) v w A ->
  NoDup B -> numbered h -> movable v = true -> alike wo w ->
  twp E kernel_special (kassign l (HVal w)) h (fun ns h' x =>
    ns = [] /\ x = Normal (HLoc l) /\ exists h1, put_at l w h h1 /\ aged (without B h1) h').

(* ------------------------------------------------------------------------ *)
(* The end of an object: the cells it owns are given back, and nothing else. *)
Definition end_goal : Prop := forall points (E : platform) h v w A k K (R : list note -> tconfig -> Prop),
  stands points (memory (blocks h)) v w A -> NoDup A -> numbered h ->
  reach E kernel_special (TRunning k K (without A h)) R ->
  reach E kernel_special (TRunning (TDelete w k) K h) R.

(* ------------------------------------------------------------------------ *)
(* Comparison. *)

(* What a == b does: Some (Some r), it returns r; Some None, it comes to a Box
   without an object before two members differ, and throws; None, the abstract
   machine has no rule for it. *)
Fixpoint compared (a b : value) {struct a} : option (option bool) :=
  let all := fix all (xs ys : list value) : option (option bool) := match xs, ys with
    | [], [] => Some (Some true)
    | x :: xs, y :: ys => match compared x y with Some (Some true) => all xs ys | r => r end
    | _, _ => Some (Some false) end in
  let fields := fix fields (xs ys : list (sym * value)) : option (option bool) := match xs, ys with
    | [], [] => Some (Some true)
    | (f, x) :: xs, (g, y) :: ys =>
        if Pos.eqb f g then match compared x y with Some (Some true) => fields xs ys | r => r end else None
    | _, _ => None end in
  match a, b with
  | VObj c xs, VObj d ys => if Pos.eqb c d then fields xs ys else None
  | VVec _ xs, VVec _ ys => if Nat.eqb (List.length xs) (List.length ys) then all xs ys else Some (Some false)
  | VOpt _ (Some x), VOpt _ (Some y) => compared x y
  | VAlt i x, VAlt j y => if Nat.eqb i j then compared x y else Some (Some false)
  | VUniq (Some x), VUniq (Some y) => compared x y
  | VUniq _, VUniq _ => Some None
  | _, _ => option_map Some (same_value a b)
  end.
(* The whole-value comparison of the abstract machine is this one without the reason of a failure. *)
Definition compared_goal : Prop := forall a b,
  same_value a b = match compared a b with Some (Some r) => Some r | _ => None end.
Definition compare_goal : Prop := forall points (E : platform) h a b x y A B,
  stands points (memory (blocks h)) a x A -> stands points (memory (blocks h)) b y B -> compared a b <> None ->
  twp E kernel_special (kcompare x y) h (fun ns h' r =>
    ns = [] /\ aged h h' /\ r = match compared a b with Some (Some e) => Normal e | _ => Thrown InvalidBoxFailure end).

(* ------------------------------------------------------------------------ *)
(* The functions of the three classes by their names. *)
Abbreviation of_box name nth := ltac:(function_number "kernel/include/cppl/kernel/box.hpp" name nth) (only parsing).
Definition member_run (batch : bool) (i : positive) (args : list hrv) : tprog hrv := special_body batch of_any i args.

(* get, operator*, operator-> and get_if of the Box at l, whose pointer is p. *)
Definition access_goal : Prop := forall (E : platform) h batch l p,
  settled_at h l (VObj C_Box [(F_own, VUniq p)]) ->
  p = None \/ (exists a, VUniq p = owner a /\ exists g c fs, lookup a (memory (blocks h)) = Some (Cell g (VObj c fs))) ->
  let object := match p with Some (VPtr (Some q)) => Some q | _ => None end in
  let ends i (r : ending hrv) := twp E kernel_special (member_run batch i [HLoc l]) h (fun ns h' x => ns = [] /\ aged h h' /\ x = r) in
  let reference := match object with Some q => Normal (HLoc (Slot q)) | None => Thrown InvalidBoxFailure end in
  ends (of_box "Box::get" 0) reference /\ ends (of_box "Box::operator*" 0) reference /\
  ends (of_box "Box::operator->" 0)
    match object with Some q => Normal (HVal (VPtr (Some q))) | None => Thrown InvalidBoxFailure end /\
  ends (of_box "Box::get_if" 0) (Normal (HVal (VPtr object))).

(* Box(T) of a prvalue: storage for one object of the type of the argument, which
   the parameter gives back where it is refused. *)
Definition box_goal : Prop := forall points (E : platform) h v w A,
  let c := next (client h) in let d := Object (object_type v) in
  is_object v -> stands points (memory (blocks h)) v w A -> movable v = true -> NoDup A -> numbered h ->
  twp E kernel_special (member_run false (of_box "Box::constructor" 0) [HVal w]) h (fun ns h' x =>
    ns = [Acquired c [d] (serve E c 0 [d])] /\ rested h h' /\ next (client h') = S c /\
    match x, serve E c 0 [d] with
    | Normal r, None => exists b, r = HVal b /\ enlarged 1 h h' /\
        stands points (memory (blocks h')) (box v) b (next (blocks h) :: A)
    | Thrown e, Some e' => e = e' /\ memory (blocks h') = memory (blocks (without A h))
    | _, _ => False
    end).

(* The copy assignments that a class writes. Box asks for the storage of the
   object and then copies it, two operations as the abstract run of the same
   text makes them; Acceptance and Context make one copy. Each builds before it
   replaces, so an exception leaves both objects as they were. *)
Definition assigned (points : place -> place -> Prop) (h : hstore) (l : spot) (B : list nat) (n : nat) (v : value)
    (h' : hstore) (x : ending hrv) : Prop :=
  match x with
  | Normal r => r = HLoc l /\ exists w' h1 h2, enlarged n h h1 /\ rested h h1 /\ put_at l w' h1 h2 /\
      rested h2 h' /\ blocks h' = blocks (without B h2) /\
      stands points (memory (blocks h')) v w' (seq (next (blocks h)) n)
  | Thrown _ => restored h h' /\ rested h h'
  end.
Definition ends_as (x : ending hrv) (g : ending value) : Prop :=
  match g with Thrown e => x = Thrown e | Normal _ => exists r, x = Normal r end.
Definition box_assign_goal : Prop := forall points (E : platform) h l m o wo B v w A,
  let c := next (client h) in
  settled_at h l wo -> settled_at h m w -> same_spot l m = false -> aside l B ->
  stands points (memory (blocks h)) o wo B -> stands points (memory (blocks h)) (VObj C_Box v) w A -> alike wo w ->
  NoDup B -> numbered h -> copying (VObj C_Box v) <> CopyMoved -> plain_tables (VObj C_Box v) ->
  twp E kernel_special (member_run false (of_box "Box::operator=" 0) [HLoc l; HLoc m]) h (fun ns h' x =>
    assigned points h l B (List.length A) (VObj C_Box v) h' x /\
    match v with
    | [(_, VUniq (Some u))] =>
        let first := serve E c 0 [Object (object_type u)] in
        ns = Acquired c [Object (object_type u)] first :: match first with None => spelled E (S c) u | Some _ => [] end /\
        match first with
        | Some e => x = Thrown e /\ next (client h') = S c
        | None => ends_as x (gives E (S c) u u) /\ next (client h') = NativeUnrBufferContracts.copy_clock (S c) u
        end
    | _ => ns = [] /\ x = Thrown InvalidBoxFailure /\ next (client h') = c
    end).
Definition capability_assign_goal : Prop := forall points (E : platform) h l m d i o wo B v w A,
  let c := next (client h) in
  d = C_Acceptance \/ d = C_Context -> w_copy_assign (kernel_written d) = Some i ->
  settled_at h l wo -> settled_at h m w -> apart l m -> aside l B -> aside m B ->
  stands points (memory (blocks h)) o wo B -> stands points (memory (blocks h)) (VObj d v) w A -> alike wo w ->
  NoDup B -> numbered h -> copying (VObj d v) <> CopyMoved -> plain_tables (VObj d v) ->
  twp E kernel_special (member_run false i [HLoc l; HLoc m]) h (fun ns h' x =>
    ns = spelled E c (VObj d v) /\ next (client h') = NativeUnrBufferContracts.copy_clock c (VObj d v) /\
    assigned points h l B (List.length A) (VObj d v) h' x /\ ends_as x (gives E c (VObj d v) w)).
(* A written assignment of an object to itself: nothing is asked and nothing changes. *)
Definition self_goal : Prop := forall (E : platform) h batch l c gs i r,
  settled_at h l (VObj c gs) ->
  (w_copy_assign (kernel_written c) = Some i /\ r = HLoc l) \/ (w_move_assign (kernel_written c) = Some i /\ r = HMove l) ->
  twp E kernel_special (member_run batch i [HLoc l; r]) h (fun ns h' x => ns = [] /\ aged h h' /\ x = Normal (HLoc l)).
