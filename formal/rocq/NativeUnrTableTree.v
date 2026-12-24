(* The tree of an OrderedTable in the store of the table machine, and what its
   member functions that only read do.

   The tree is NativeKernelOrderedTable.tree and the predicate
   `nodes_in (memory (blocks h)) parent t` of the heap corpus, read in the
   storage of the store: a node is a cell of `blocks`, its parent pointer and
   the owners of its two subtrees name cells there. Nothing new is defined for
   it, so the pure facts of the corpus (search, leftmost, node_row, the
   rotations and rebalance, hdetach) are used as they are.

   Where the objects lie. The text runs on a table and on an iterator that
   are OBJECTS IN CELLS OF `blocks`: the table is `VObj s_table [(s_root,
   owner_of t)]` in a cell cq, an iterator `VObj s_iterator [(s_position,
   VPtr ...)]` in a cell ci. A host puts them there for the time of a call
   (NativeUnrTableLibrary.planted says how a table lies in a value). So an
   `Owner&` is always a member of an object in a cell of `blocks` (the table
   or a node), which is the form the heap corpus states its contracts in
   (NativeKernelOrderedTableRotate.holder); automatic cells hold only the
   parameters and locals of the functions themselves.

   The record of a search (`descent`): the comparisons the three members that
   search make are the same, `Less{}(key, n->row.first)` and then
   `Less{}(n->row.first, key)`, down from the root. `descent key t ms i f`
   says that ms is such a record in t, ending at rank i, on the node f or off
   the tree; `refused` is the record of a search whose comparison threw.
   Nothing is assumed of the answers: an order of the program answers what it
   answers, and the record says which way the search then went.

   Place under the M7 theorem: the contracts of empty, end, the constructor of
   an iterator, `*` and `->` (NativeUnrTableCode 132, 134, 121, 123, 124), for
   every platform; the base on which the contracts of the members that search
   (NativeUnrTableRead) and of those that change the tree (NativeUnrTableGoals)
   are stated; and what a host needs to follow the map operations of
   NativeUnrLibrary step by step. No premise is made here about the order, the
   keys or the client. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic.
From CppL Require NativeUnrBufferLogic.
Import ListNotations.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* Stores. *)

(* A spot whose object is none of the automatic objects named from n on. *)
Fixpoint outer (n : nat) (l : spot) : Prop :=
  match l with Auto p => root p < n | Seen l => outer n l | _ => True end.
Lemma fetch_outer_pushed : forall C A B op q n n' m c l, outer n l -> n <= m ->
  spot_fetch (HStore C (State ((m, c) :: A) n') B op q) l = spot_fetch (HStore C (State A n) B op q) l.
Proof.
  intros C A B op q n n' m c l. induction l as [p|p|p|l IH]; intros O Le;
    cbn [spot_fetch autos blocks client memory outer] in *; try reflexivity; [|exact (IH O Le)].
  unfold fetch. rewrite lookup_cons_ne by lia. reflexivity.
Qed.
Lemma fetch_outer_aged : forall C A B op q n n' l,
  spot_fetch (HStore C (State A n') B op q) l = spot_fetch (HStore C (State A n) B op q) l.
Proof. intros C A B op q n n' l. induction l as [p|p|p|l IH]; cbn [spot_fetch autos blocks client memory]; auto. Qed.

(* What a member function leaves that neither asks nor writes outside its
   own objects: the names of its automatic objects are used up. *)
Definition aged (h h' : hstore) : Prop :=
  client h' = client h /\ blocks h' = blocks h /\ operation h' = operation h /\ asked h' = asked h /\
  memory (autos h') = memory (autos h) /\ next (autos h) <= next (autos h').
Lemma aged_refl : forall h, aged h h.
Proof. intros h. repeat split; auto. Qed.
Lemma aged_store : forall C A n B op q n', n <= n' -> aged (HStore C (State A n) B op q) (HStore C (State A n') B op q).
Proof. intros. repeat split; auto. Qed.
Lemma aged_inv : forall C A n B op q h', aged (HStore C (State A n) B op q) h' ->
  exists n', n <= n' /\ h' = HStore C (State A n') B op q.
Proof.
  intros C A n B op q [C' [A' n'] B' op' q'] (Hc & Hb & Ho & Hq & Hm & Hn). cbn in *. subst.
  exists n'. split; [exact Hn | reflexivity].
Qed.

Lemma update_cons_eq : forall a c d M, update a c ((a, d) :: M) = (a, c) :: M.
Proof. intros. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma update_cons_ne : forall a b c d M, a <> b -> update a c ((b, d) :: M) = (b, d) :: update a c M.
Proof. intros a b c d M N. cbn. destruct (Nat.eqb_spec a b); [contradiction | reflexivity]. Qed.

Lemma proper_owner_of : forall t, proper (owner_of t) = true.
Proof. intros [|l a k v h r]; reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* What the operations of the text are on the values of a tree. *)
Section Ops.
Variable E : platform.
Variable enter : bool -> instance -> positive -> list hrv -> tcommand.
Variable F : shape.
Variable L : sym -> option (list (sym * rty * option value)).
Variable batch : bool.

Lemma truth_loc : forall l (k : bool -> tcommand), truth (HLoc l) k = TLoad l (fun v => truthy v k).
Proof. reflexivity. Qed.
Lemma truth_val : forall v (k : bool -> tcommand), truth (HVal v) k = truthy v k.
Proof. reflexivity. Qed.
Lemma truthy_owner : forall o (k : bool -> tcommand),
  truthy (VUniq o) k = k match o with Some _ => true | None => false end.
Proof. reflexivity. Qed.
Lemma truthy_owner_of : forall t (k : bool -> tcommand),
  truthy (owner_of t) k = k match t with Leaf => false | Branch _ _ _ _ _ _ => true end.
Proof. intros [|l a kk v h r] k; reflexivity. Qed.
Lemma truthy_pointer : forall p (k : bool -> tcommand),
  truthy (VPtr p) k = k match p with Some _ => true | None => false end.
Proof. reflexivity. Qed.
Lemma truthy_flag : forall z (k : bool -> tcommand), truthy (VInt KBool z) k = k (negb (Z.eqb z 0)).
Proof. reflexivity. Qed.
Lemma into_own_flag : forall c z (k : value -> tcommand),
  into_own F L batch (RInt KBool) (HVal (VInt c z)) k = k (VInt KBool (convert KBool z)).
Proof. reflexivity. Qed.
Lemma into_own_pointer : forall p (k : value -> tcommand), into_own F L batch RPtr (HVal (VPtr p)) k = k (VPtr p).
Proof. reflexivity. Qed.
Lemma into_own_iterator : forall fs (k : value -> tcommand),
  into_own F L batch (RClass 26%positive) (HVal (VObj 26%positive fs)) k = k (VObj 26%positive fs).
Proof. reflexivity. Qed.
Lemma local_pointer : forall A p (m : spot -> tprog A) (k : A -> tcommand),
  local (VPtr p) m k = TBegin (VPtr p) (fun q => m (Auto q) (fun a => TLeave (k a))).
Proof. reflexivity. Qed.

(* A pointer read from an object: copied, or moved out of a local that ends. *)
Lemma reach_into_pointer_loc : forall l p k K h (R : list note -> tconfig -> Prop), spot_fetch h l = Some (VPtr p) ->
  reach E enter (TRunning (k (VPtr p)) K h) (fun ns => R (looked l (VPtr p) ++ ns)) ->
  reach E enter (TRunning (into_own F L batch RPtr (HLoc l) k) K h) R.
Proof.
  intros l p k K h R Fe H. cbv beta iota delta [into_own sequel obtain_own load].
  eapply reach_load; [exact Fe | reflexivity |]. destruct batch; exact H.
Qed.
Lemma reach_into_pointer_move : forall l p k K h (R : list note -> tconfig -> Prop), spot_fetch h l = Some (VPtr p) ->
  reach E enter (TRunning (k (VPtr p)) K h) (fun ns => R (looked l (VPtr p) ++ ns)) ->
  reach E enter (TRunning (into_own F L batch RPtr (HMove l) k) K h) R.
Proof.
  intros l p k K h R Fe H. cbv beta iota delta [into_own sequel obtain_own load].
  eapply reach_load; [exact Fe | reflexivity |]. exact H.
Qed.
(* A pointer assigned to a pointer. *)
Lemma reach_assign_pointer : forall l p q k K h h' (R : list note -> tconfig -> Prop),
  spot_fetch h l = Some (VPtr p) -> spot_assign false h l (VPtr q) = Some h' ->
  reach E enter (TRunning (k (HLoc l)) K h')
    (fun ns => R (peeked l (VPtr p) ++ peeked l (VPtr p) ++ wrote false l (VPtr q) ++ ns)) ->
  reach E enter (TRunning (assign_to F L batch l (HVal (VPtr q)) k) K h) R.
Proof.
  intros l p q k K h h' R Fe As H.
  cbv beta iota delta [assign_to sequel obtain_own done peek].
  eapply reach_peek; [exact Fe|].
  cbv beta iota delta [store_converted sequel peek].
  eapply reach_peek; [exact Fe|].
  cbv beta iota delta [adapt given done store sequel is_scalar negb].
  eapply reach_write; [exact As|]. exact H.
Qed.
End Ops.

(* ------------------------------------------------------------------------ *)
(* Tactics: one step of the machine at a time, on stores written out. *)
Ltac tidy := cbv beta iota zeta delta [lands same_class s_table s_node s_iterator s_root s_row s_left s_right
    s_parent s_height s_position];
  cbn [looked peeked wrote is_seen app option_map noting map Pos.eqb].
Ltac stores := cbv beta iota delta [pushed ticked started placed more];
  cbn [autos next memory client blocks operation asked].
Ltac fetch_path := first
  [ eassumption
  | apply NativeUnrBufferLogic.fetch_auto_top
  | apply NativeUnrBufferLogic.fetch_auto_next; [lia | fetch_path]
  | eapply fetch_cell; eassumption
  | eapply fetch_member; [fetch_path | reflexivity] ].
Ltac fetches := cbn [spot_fetch member_spot client autos blocks memory]; fetch_path.
Ltac proper_value := first [reflexivity | apply proper_owner_of].
Ltac lookups := first [ eassumption | apply lookup_cons_eq | (rewrite lookup_cons_ne by lia; lookups) ].
Ltac updates := repeat first [rewrite update_cons_eq | rewrite update_cons_ne by lia].
Ltac assigns := cbn [spot_assign member_spot client autos blocks memory next];
  first [ rewrite assign_cell_here; reflexivity
        | erewrite assign_field by first [lookups | reflexivity]; reflexivity ].
Ltac go1 :=
  lazymatch goal with
  | |- reach _ _ (TRunning ?c ?K _) _ =>
      lazymatch c with
      | TEnter _ _ => apply reach_enter
      | TLeave _ => lazymatch K with
                    | TNoexcept :: _ => apply reach_leave_noexcept
                    | TCleanup _ :: _ => apply reach_leave_cleanup
                    | TAutomatic _ :: _ => eapply reach_leave_auto; [apply NativeUnrBufferLogic.popped_top|]
                    end
      | TBegin _ _ => apply reach_begin; stores
      | TLoop _ _ => apply reach_loop
      | TTurn None => apply reach_turn_again
      | TTurn (Some _) => apply reach_turn_leave
      | TReturn _ => apply reach_return
      | TRaise _ => apply reach_raise
      | TLoad _ _ => eapply reach_load; [fetches | proper_value | ]
      | TPeek _ _ => eapply reach_peek; [fetches | ]
      | TWrite _ _ _ _ => eapply reach_write; [assigns | ]; updates
      | truth (HLoc _) _ => rewrite truth_loc
      | truth (HVal _) _ => rewrite truth_val
      | truthy (owner_of _) _ => rewrite truthy_owner_of
      | truthy (VUniq _) _ => rewrite truthy_owner
      | truthy (VPtr _) _ => rewrite truthy_pointer
      | truthy (VInt KBool _) _ => rewrite truthy_flag
      | into_own _ _ _ (RInt KBool) (HVal (VInt _ _)) _ => rewrite into_own_flag
      | into_own _ _ _ RPtr (HVal (VPtr _)) _ => rewrite into_own_pointer
      | into_own _ _ _ (RClass _) (HVal (VObj _ _)) _ => rewrite into_own_iterator
      | into_own _ _ _ RPtr (HLoc _) _ => eapply reach_into_pointer_loc; [fetches | ]
      | into_own _ _ _ RPtr (HMove _) _ => eapply reach_into_pointer_move; [fetches | ]
      | assign_to _ _ _ _ (HVal (VPtr _)) _ => eapply reach_assign_pointer; [fetches | assigns | ]; updates
      | local (VPtr _) _ _ => rewrite local_pointer
      end
  | |- reach _ _ (TUnwound _ (TAutomatic _ :: _) _) _ => eapply reach_unwind_auto; [apply NativeUnrBufferLogic.popped_top|]
  | |- reach _ _ (TUnwound _ (TTurns _ _ :: _) _) _ => apply reach_unwind_turns
  | |- reach _ _ (TUnwound _ (TCaller _ :: _) _) _ => apply reach_unwind_caller
  end; tidy.
Ltac go := repeat go1.
Ltac open := cbn [kernel_ops real_ops o_into o_element o_obtain o_initialize o_truth o_combine o_unary o_compound
  o_assign o_cast o_arm o_order o_node o_fresh o_blank]; tidy.
Ltac returns := apply reach_here; eexists _, (Normal _); split; [reflexivity|].
(* The same under `opens`: a rule of `reach` with or without a record. *)
Ltac ogo1 := first
  [ eapply opens_quiet; [let R0 := fresh "R0" in let H0 := fresh "H0" in intros R0 H0; go1; exact H0 |]
  | eapply opens_onward; [let R0 := fresh "R0" in let H0 := fresh "H0" in intros R0 H0; go1; exact H0 |] ]; tidy.
Ltac ogo := repeat ogo1.
Ltac oreturns := apply OHere; eexists _, (Normal _); split; [reflexivity|].
(* Under std::less no comparison is client code: the part of client code a
   comparison leaves is the part it found. `same` closes a goal that says so
   from the equations the walk has collected. *)
Ltac same := let Hn := fresh "Hn" in intros Hn;
  repeat match goal with H : i_order _ = None -> _ |- _ => specialize (H Hn) end;
  cbn [client] in *; congruence.

(* ------------------------------------------------------------------------ *)
(* The read-only members. *)

(* An iterator: at a node, or past the last row. *)
Definition iterator_at (p : option place) : value := VObj s_iterator [(s_position, VPtr p)].
Definition iterator (c : option nat) : value := iterator_at (option_map at_cell c).
Definition table_object (t : tree) : value := VObj s_table [(s_root, owner_of t)].
Definition key_spot (a : nat) : spot := Slot (member (member (at_cell a) s_row) s_first).

Section Read.
Variable E : platform.
Local Abbreviation does := (twp E kernel_table).

(* empty(): whether the root owns no node. *)
Theorem empty_does : forall batch T h cq gq t,
  lookup cq (memory (blocks h)) = Some (Cell gq (table_object t)) ->
  does (code_132 batch T (kernel_ops batch T) (Slot (at_cell cq))) h
    (fun ns h' r => ns = [] /\ h' = h /\
       r = Normal (HVal (VBool match t with Leaf => true | Branch _ _ _ _ _ _ => false end))).
Proof.
  intros batch T [C [A n] [B m] op q] cq gq t Lq k K. cbn [blocks memory] in Lq. unfold code_132. open. go.
  returns. split; [reflexivity|]. split; [reflexivity|]. destruct t; reflexivity.
Qed.

(* const_iterator(n): the iterator at what n points to. *)
Theorem iterator_does : forall batch T C A n B op q r p,
  (r = HVal (VPtr p) \/ exists l, r = HLoc l /\ outer n l /\ is_seen l = false /\
     spot_fetch (HStore C (State A n) B op q) l = Some (VPtr p)) ->
  does (code_121 batch T (kernel_ops batch T) r) (HStore C (State A n) B op q)
    (fun ns h' x => ns = [] /\ aged (HStore C (State A n) B op q) h' /\ x = Normal (HVal (iterator_at p))).
Proof.
  intros batch T C A n B op q r p Arg k K. unfold code_121, iterator_at. open. go.
  destruct Arg as [->|(l & -> & Out & Unseen & Fe)].
  - go. returns. split; [reflexivity|]. split; [apply aged_store; lia | reflexivity].
  - eapply reach_into_pointer_loc; [rewrite (fetch_outer_pushed C A B op q n (S n) n _ l Out (le_n n)); exact Fe|].
    unfold looked. rewrite Unseen. tidy. go. returns. split; [reflexivity|]. split; [apply aged_store; lia | reflexivity].
Qed.

(* end(): the iterator past the last row. *)
Theorem end_does : forall batch T C A n B op q l,
  does (code_134 batch T (kernel_ops batch T) l) (HStore C (State A n) B op q)
    (fun ns h' x => ns = [] /\ aged (HStore C (State A n) B op q) h' /\ x = Normal (HVal (iterator None))).
Proof.
  intros batch T C A n B op q l k K. unfold code_134. open. go.
  eapply reach_called; [apply enters_121 | apply (iterator_does batch T C A n B op q _ None); left; reflexivity |].
  intros ns h' x (-> & Ag & ->). unfold iterator_at. tidy. go. returns. split; [reflexivity|]. split; [exact Ag | reflexivity].
Qed.

(* *it: the row of the node the iterator is at. *)
Theorem deref_does : forall batch T h ci gi c,
  lookup ci (memory (blocks h)) = Some (Cell gi (iterator (Some c))) ->
  does (code_123 batch T (kernel_ops batch T) (Slot (at_cell ci))) h
    (fun ns h' x => ns = [] /\ h' = h /\ x = Normal (HLoc (Slot (member (at_cell c) s_row)))).
Proof.
  intros batch T [C [A n] [B m] op q] ci gi c Li k K. cbn [blocks memory] in Li. unfold iterator in Li. cbn [option_map] in Li.
  unfold code_123. open. go. returns. auto.
Qed.

(* it->: the address of that row. *)
Theorem arrow_does : forall batch T h ci gi c,
  lookup ci (memory (blocks h)) = Some (Cell gi (iterator (Some c))) ->
  does (code_124 batch T (kernel_ops batch T) (Slot (at_cell ci))) h
    (fun ns h' x => ns = [] /\ h' = h /\ x = Normal (HVal (VPtr (Some (member (at_cell c) s_row))))).
Proof.
  intros batch T [C [A n] [B m] op q] ci gi c Li k K. pose proof Li as Li'. cbn [blocks memory] in Li'.
  unfold iterator in Li'. cbn [option_map] in Li'. unfold code_124. open. go.
  eapply reach_called; [apply enters_123 | exact (deref_does batch T _ ci gi c Li) |].
  intros ns h' x (-> & -> & ->). tidy. go. returns. auto.
Qed.
End Read.

(* ------------------------------------------------------------------------ *)
(* The vocabulary of the members that search and of those that change the
   tree (NativeUnrTableGoals states their contracts with it). *)

(* What a member function leaves of everything but the storage. *)
Definition kept (h h' : hstore) : Prop :=
  client h' = client h /\ operation h' = operation h /\ asked h' = asked h /\
  memory (autos h') = memory (autos h) /\ next (autos h) <= next (autos h').
(* A value whose end frees nothing, and one whose copy asks for nothing. *)
Definition inert (E : platform) (v : value) : Prop :=
  forall k K h (R : list note -> tconfig -> Prop),
    reach E kernel_table (TRunning k K h) R -> reach E kernel_table (TRunning (TDelete v k) K h) R.
Definition unowning (v : value) : Prop := forall k : value -> tcommand, duplicate kernel_shape v k = k v.
(* The keys of a tree under std::less: integers of one kind. *)
Definition kinded (c : ikind) (t : tree) : Prop := Forall (fun row => exists z, fst row = VInt c z) (rows t).
Lemma kinded_branch : forall c l a k v h r, kinded c (Branch l a k v h r) ->
  kinded c l /\ (exists z, k = VInt c z) /\ kinded c r.
Proof.
  intros c l a k v h r H. unfold kinded in *. cbn [rows] in H. apply Forall_app in H. destruct H as [Hl Hr].
  inversion Hr as [|x xs Hk Hr']; subst. cbn [fst] in Hk. auto.
Qed.

(* The row Node(p, key, args...) makes (NativeUnrTableSource.init_member and
   construct): the key from `key`, then the mapped value from no argument,
   one, or two for a pair; the key ends if the mapped value throws. *)
Definition mapped (batch : bool) (T : instance) (rest : list hrv) : tprog value :=
  match rest with
  | [] => given Construct (blank kernel_layout 8 (i_value T))
  | [r] => into kernel_shape kernel_layout batch (i_value T) r
  | [r; s] =>
      match i_value T with
      | RPair a b => (x <- into kernel_shape kernel_layout batch a r ;
                      y <- unwinding (delete x) (into kernel_shape kernel_layout batch b s) ; done (VPair x y))%tprog
      | _ => fault Construct
      end
  | _ => fault Construct
  end.
Definition row_of (batch : bool) (T : instance) (key : hrv) (rest : list hrv) : tprog value :=
  (x <- into kernel_shape kernel_layout batch (i_key T) key ;
   y <- unwinding (delete x) (mapped batch T rest) ; done (VPair x y))%tprog.

(* The record of a search for the key at `key` in t: the comparisons made on
   the way down, with what the key's spot held (X holds of it) and the key of
   the node; it ends at rank i, on the node f or off the tree. *)
Inductive descent (key : spot) (X : option value -> Prop) : tree -> list mark -> nat -> option nat -> Prop :=
| DLeaf : descent key X Leaf [] 0 None
| DLeft : forall l a k v h r x ms i f, X x -> descent key X l ms i f ->
    descent key X (Branch l a k v h r) (Asked key (key_spot a) x (Some k) true :: ms) i f
| DRight : forall l a k v h r x x' ms i f, X x -> X x' -> descent key X r ms i f ->
    descent key X (Branch l a k v h r)
      (Asked key (key_spot a) x (Some k) false :: Asked (key_spot a) key (Some k) x' true :: ms)
      (S (List.length (cells l)) + i) f
| DHere : forall l a k v h r x x', X x -> X x' ->
    descent key X (Branch l a k v h r)
      [Asked key (key_spot a) x (Some k) false; Asked (key_spot a) key (Some k) x' false]
      (List.length (cells l)) (Some a).
(* The record of a search whose comparison threw e. *)
Inductive refused (key : spot) (X : option value -> Prop) : tree -> list mark -> exception_kind -> Prop :=
| RFirst : forall l a k v h r e, refused key X (Branch l a k v h r) [Refused key (key_spot a) e] e
| RSecond : forall l a k v h r x e, X x ->
    refused key X (Branch l a k v h r) [Asked key (key_spot a) x (Some k) false; Refused (key_spot a) key e] e
| RLeft : forall l a k v h r x ms e, X x -> refused key X l ms e ->
    refused key X (Branch l a k v h r) (Asked key (key_spot a) x (Some k) true :: ms) e
| RRight : forall l a k v h r x x' ms e, X x -> X x' -> refused key X r ms e ->
    refused key X (Branch l a k v h r)
      (Asked key (key_spot a) x (Some k) false :: Asked (key_spot a) key (Some k) x' true :: ms) e.
