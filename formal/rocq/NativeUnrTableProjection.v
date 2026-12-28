(* Marked table insertions and lookups at the boundary between the
   client and the OrderedTable text. The existing typed call witness
   supplies the policy and each drawing's event trace. Dispatch takes
   the first table-machine step. Reception reads the stopped result
   and the physical tree, and re-establishes the caller's projection. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrBufferMachine NativeUnrKernelMembers
  NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree
  NativeUnrTableMembers NativeUnrTableInsert NativeUnrTableSites NativeUnrTableStored NativeUnrTableSearch
  NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTableTurns NativeUnrSpecialSource NativeUnrTableCallbacks NativeUnrTableQuestions
  NativeUnrTablePicked NativeUnrTablePickedWalk NativeUnrTablePickedPolicy NativeUnrTablePickedDivisions
  NativeUnrTablePickedHost.
From CppL Require NativeUnrSource.
From CppL Require NativeCxxMaps NativeKernelLinearValues NativeCxxHeap NativeCxxLogic NativeKernelOrderedTableRotate
  NativeKernelOrderedTableInsert NativeKernelOrderedTableRemovePure ResourceCall NativeKernelCells
  NativeUnrBufferSource NativeUnrBufferHost NativeUnrBufferClient NativeUnrBufferEndpoint
  NativeUnrBufferAgreement NativeUnrBufferTags NativeUnrTableNames.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The projection follows ownership down the actual cells. Each nonempty
   subtree consumes one cell on its branch. The fuel is the size of the
   physical heap, independent of the height bound used by insertion. *)
Definition parent_is (parent : option nat) (p : option place) :=
  match parent, p with
  | None, None => true
  | Some a, Some (Place b None []) => Nat.eqb a b
  | _, _ => false
  end.

Fixpoint read_nodes (B : NativeCxxLogic.heap) (fuel : nat) (parent : option nat) (v : value) : option tree :=
  match v with
  | VUniq None => Some Leaf
  | VUniq (Some (VPtr (Some (Place a None [])))) =>
    match fuel with
    | O => None
    | S n =>
      match lookup a B with
      | Some (Cell _ (VObj tag [(row, VObj cls [(first, k); (second, w)]);
                           (lt, vl); (rt, vr); (up, VPtr p); (height, VInt (KI 32) h)])) =>
        if Pos.eqb cls s_pair && Pos.eqb first s_first && Pos.eqb second s_second &&
           Pos.eqb tag s_node && Pos.eqb row s_row && Pos.eqb lt s_left &&
           Pos.eqb rt s_right && Pos.eqb up s_parent && Pos.eqb height s_height && parent_is parent p then
          match read_nodes B n (Some a) vl, read_nodes B n (Some a) vr with
          | Some l, Some r => Some (Branch l a k w h r)
          | _, _ => None
          end
        else None
      | _ => None
      end
    end
  | _ => None
  end.

Definition read_table (B : NativeCxxLogic.heap) (cq : nat) : option tree :=
  match lookup cq B with
  | Some (Cell _ (VObj tag [(field, v)])) =>
      if Pos.eqb tag s_table && Pos.eqb field s_root then read_nodes B (List.length B) None v else None
  | _ => None
  end.

Lemma read_nodes_exact : forall B t parent, nodes_in B parent t -> forall n,
  List.length (cells t) <= n -> read_nodes B n parent (owner_of t) = Some t.
Proof.
  intros B t. induction t as [|l L a k w h r R]; intros parent Nodes [|n] Enough; [reflexivity|reflexivity| |].
  - cbn [cells] in Enough. rewrite length_app in Enough. cbn [List.length] in Enough. lia.
  - destruct Nodes as ((g & CellAt) & Left & Right).
    cbn [cells] in Enough. rewrite length_app in Enough. cbn [List.length] in Enough.
    assert (Up : parent_is parent (option_map at_cell parent) = true).
    { destruct parent; [apply Nat.eqb_refl|reflexivity]. }
    cbn [read_nodes owner_of NativeCxxHeap.owner at_cell]. rewrite CellAt. unfold node, VPair.
    rewrite Up, (L _ Left n) by lia. rewrite (R _ Right n) by lia. reflexivity.
Qed.

Theorem read_table_exact : forall B cq gq t, table_in B cq gq t -> read_table B cq = Some t.
Proof.
  intros B cq gq t (Header & Nodes & Distinct & _).
  assert (Names : incl (cells t) (map fst B)).
  { intros a In. destruct (NativeKernelOrderedTableRotate.nodes_in_cells _ _ _ a Nodes In) as (cl & Look).
    exact (in_map fst _ (a,cl) (NativeUnrBufferAgreement.lookup_in _ _ _ Look)). }
  apply NoDup_cons_iff in Distinct as [_ Unique].
  pose proof (NoDup_incl_length Unique Names) as Len. rewrite length_map in Len.
  unfold read_table. rewrite Header. unfold table_object. exact (read_nodes_exact _ _ _ Nodes _ Len).
Qed.

(* The text returns a pointer. Obtain the library index from its
   in-order position in the new physical tree. *)
Definition read_put (t : tree) (v : hrv) : option (nat * bool) :=
  match v with
  | HVal (VObj cls [(first, VObj it [(pos, VPtr (Some (Place a None [])))]);
                     (second, VInt KBool b)]) =>
    if Pos.eqb cls s_pair && Pos.eqb first s_first && Pos.eqb second s_second &&
       Pos.eqb it s_iterator && Pos.eqb pos s_position then
      match ResourceCall.index_of a (cells t) with
      | Some i => if Z.eqb b 0 then Some (i,false) else if Z.eqb b 1 then Some (i,true) else None
      | None => None
      end
    else None
  | _ => None
  end.

Lemma read_put_exact : forall t q i b v, NoDup (cells t) ->
  handed t q v (put_answer q i b) -> read_put t v = Some (i,b).
Proof.
  intros t q i b v Distinct Hand. unfold put_answer, VPair, VBool in Hand.
  inversion Hand; subst.
  match goal with At : nth_error (cells t) _ = Some _ |- _ =>
    pose proof (ResourceCall.index_of_nth _ _ _ Distinct At) as Eq end.
  cbn [read_put emplaced iterator_at at_cell]. rewrite Eq. destruct b, b0; first [reflexivity|discriminate].
Qed.

Definition read_iterator (t : tree) (v : hrv) : option nat :=
  match v with
  | HVal (VObj it [(pos,VPtr q)]) =>
    if Pos.eqb it s_iterator && Pos.eqb pos s_position then
      match q with
      | Some (Place a None []) => ResourceCall.index_of a (cells t)
      | None => Some (List.length (cells t))
      | _ => None
      end
    else None
  | _ => None
  end.

Lemma read_iterator_exact : forall t q i v, NoDup (cells t) ->
  handed t q v (RVal (VIter q i)) -> read_iterator t v = Some i.
Proof.
  intros t q i v Unique Hand. inversion Hand; subst.
  destruct (nth_error (cells t) i) as [node|] eqn:Here.
  - exact (ResourceCall.index_of_nth _ _ _ Unique Here).
  - apply nth_error_None in Here. replace i with (List.length (cells t)) by lia. reflexivity.
Qed.

(* The caller holds its FrameBuffers in its existing store. The table
   object at p has a slot in the store of the table text. A value
   crosses by value. For a lookup the key stays in caller storage.
   The table starts at the caller's clock after the key declaration. *)
Local Abbreviation point := NativeUnrBufferEndpoint.point.
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation caller_view := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy).
Local Abbreviation paused := NativeUnrBufferHost.pending.
Local Abbreviation running := NativeUnrBufferHost.PRunning.
Local Abbreviation pending := NativeUnrBufferHost.Pending.

Record site := Site {
  receiver : place;
  slot : nat;
  local_store : state;
  node_store : state;
  call_number : nat;
  claim_number : nat
}.

Definition stored_at p cq h :=
  Site p cq (autos h) (blocks h) (operation h) (asked h).

Record waiting := Waiting {
  saved_call : paused;
  object : place;
  header : nat;
  old_generation : nat;
  old_count : nat;
  suspended_locals : option state
}.

Definition send (s : site) (m : paused) (g n : nat) (v : value) : waiting * tconfig :=
  let h := NativeUnrBufferHost.p_store m in
  let body := HStore (State [] (S (next (client h)))) (local_store s) (node_store s)
                       (call_number s) (claim_number s) in
  (Waiting m (receiver s) (slot s) g n None,
   TRunning (TCall false T_divisions 136 [HLoc (Slot (at_cell (slot s))); HVal v; HVal (VBool true)] TReturn)
     [] body).

(* A borrowed key remains in the caller's store. Its address and the
   generation of the receiver reach each real comparison unchanged.
   Only the private automatic cells belong to the table machine. *)
Definition borrow_args (s : site) (m : paused) (T : instance) (g n : nat) (id : positive)
    (args : list hrv) : waiting * tconfig :=
  let entry := NativeUnrBufferHost.p_store m in
  let src := caller_view (NativeUnrBufferHost.p_held m) entry in
  let h := HStore (State [] (next src)) src (node_store s) (call_number s) (claim_number s) in
  (Waiting m (receiver s) (slot s) g n (Some (local_store s)),
   TRunning (TCall false T id (HLoc (Slot (at_cell (slot s))) :: args) TReturn) [] h).

Definition borrow (s : site) (m : paused) (T : instance) (g n key : nat) :=
  borrow_args s m T g n 135 [HLoc (Auto (at_cell key))].

Definition query_site (s : site) (id : positive) p k K own h :=
  let M := memory (caller_view own h) in
  match lookup (root p) M, fetch M p with
  | Some cl, Some (VMap order key mapped rs) =>
    if same_place (receiver s) p then
      let m := pending id [RLoc p] k K own h in
      Some (borrow_args s m (Instance key mapped order) (generation cl) (List.length rs) id [])
    else None
  | _, _ => None
  end.

(* A client iterator is represented by its node for the duration of a
   member call. Its storage is distinct from the nodes and is released
   before projecting the result. *)
Definition cursor_call T id ci :=
  TCall false T id [HLoc (Slot (at_cell ci))] (fun v =>
    if Pos.eqb id 125 then TLoad (Slot (at_cell ci)) (fun it => TDrop ci (TReturn (HVal it)))
    else TDrop ci (TReturn v)).

Definition iterator_member T id node :=
  TPlace (NativeUnrTableTree.iterator (Some node)) (cursor_call T id).

Definition iterator_site (s : site) (m : paused) (v : option value) :=
  let src := caller_view (NativeUnrBufferHost.p_held m) (NativeUnrBufferHost.p_store m) in
  let p := receiver s in
  match v, lookup (root p) (memory src), fetch (memory src) p, read_table (memory (node_store s)) (slot s) with
  | Some (VIter q i), Some cl, Some (VMap order key mapped rs), Some t =>
    if same_place (stamped (generation cl) p) q then
      match nth_error (cells t) i with
      | Some node =>
        let h := HStore (State [] (next src)) src (node_store s) (call_number s) (claim_number s) in
        Some (Waiting m p (slot s) (generation cl) (List.length rs) (Some (local_store s)),
          TRunning (iterator_member (Instance key mapped order) (NativeUnrBufferHost.p_index m) node) [] h)
      | None => None end
    else None
  | _, _, _, _ => None
  end.

Definition table_arg r :=
  match r with RVal v => HVal v | RLoc p => HLoc (Auto p) | RMove p => HMove (Auto p) end.

Definition insert_site (s : site) (id : positive) p q args k K own h :=
  let src := caller_view own h in
  let M := memory src in
  let m := pending id (RLoc p :: RLoc q :: args) k K own h in
  match lookup (root p) M, fetch M p with
  | Some cl, Some (VMap None (RInt (KU 32)) mapped rs) =>
    if same_place (receiver s) p then
      Some (borrow_args s m (Instance (RInt (KU 32)) mapped None) (generation cl) (List.length rs)
        id (HLoc (Auto q) :: map table_arg args))
    else None
  | Some cl, Some (VMap (Some order) (RClass key) (RClass mapped) rs) =>
    match id,q,args with
    | 137%positive, Place _ None [], [RLoc (Place e None [])] =>
      if same_place (receiver s) p && Pos.eqb order C_TypedTermOrder &&
         Pos.eqb key C_TypedTerm && Pos.eqb mapped C_Expression then
        let cq := slot s in let A := local_store s in
        Some (Waiting m p cq (generation cl) (List.length rs) (Some A),
          TRunning (TCall false T_values 137
            [HLoc (Slot (at_cell cq)); HLoc (Auto q); HLoc (Auto (at_cell e))] TReturn) []
            (HStore (State [] (next src)) (State (memory A) (next src))
              (node_store s) (call_number s) (claim_number s)))
      else None
    | _, _, _ => None end
  | _, _ => None end.

Definition term_site (s : site) (id : positive) p key k K own h :=
  let M := memory (caller_view own h) in
  match lookup (root p) M, fetch M p with
  | Some cl, Some (VMap None (RInt (KU 32)) (RInt (KI 128)) rs) =>
    if same_place (receiver s) p then
      let m := pending id [RLoc p; RLoc key] k K own h in
      Some (borrow_args s m T_terms (generation cl) (List.length rs) id [HLoc (Auto key)])
    else None
  | _, _ => None
  end.

Definition dispatch_site (s : site) (y : point) : option (waiting * tconfig) :=
  match snd (snd y) with
  | running (Invoke 123 [RVal it] k) K own h =>
    iterator_site s (pending 123 [RVal it] k K own h) (Some it)
  | running (Invoke 124 [RLoc it] k) K own h =>
    iterator_site s (pending 124 [RLoc it] k K own h) (fetch (memory (caller_view own h)) it)
  | running (Invoke 125 [RVal it] k) K own h =>
    iterator_site s (pending 125 [RVal it] k K own h) (Some it)
  | running (Invoke 132 [RLoc p] k) K own h => query_site s 132 p k K own h
  | running (Invoke 133 [RLoc p] k) K own h => query_site s 133 p k K own h
  | running (Invoke 134 [RLoc p] k) K own h => query_site s 134 p k K own h
  | running (Invoke 138 [RLoc p; RLoc key] k) K own h => term_site s 138 p key k K own h
  | running (Invoke 139 [RLoc p; RLoc key] k) K own h => term_site s 139 p key k K own h
  | running (Invoke 135 [RLoc p; RLoc arg] k) K own h =>
    let M := memory (caller_view own h) in
    match lookup (root p) M, fetch M p, arg with
    | Some cl, Some (VMap (Some order) (RClass key) mapped rs), Place q None [] =>
      if same_place (receiver s) p && Pos.eqb order C_TypedTermOrder && Pos.eqb key C_TypedTerm then
        let m := pending 135 [RLoc p; RLoc (at_cell q)] k K own h in
        Some (borrow s m (Instance (RClass key) mapped (Some order)) (generation cl) (List.length rs) q)
      else None
    | Some cl, Some (VMap None (RInt (KU 32)) mapped rs), _ =>
      if same_place (receiver s) p then
        let m := pending 135 [RLoc p; RLoc arg] k K own h in
        Some (borrow_args s m (Instance (RInt (KU 32)) mapped None) (generation cl) (List.length rs) 135
          [HLoc (Auto arg)])
      else None
    | _, _, _ => None
    end
  | running (Invoke 136 [RLoc p; RLoc q; RVal x] k) K own h =>
    insert_site s 136 p q [RVal x] k K own h
  | running (Invoke 136 [RLoc p; RLoc q; RVal x; RVal y] k) K own h =>
    insert_site s 136 p q [RVal x; RVal y] k K own h
  | running (Invoke 137 [RLoc p; RLoc q; arg] k) K own h =>
    insert_site s 137 p q [arg] k K own h
  | running (Invoke 137 [RLoc p; RMove (Place q None []); RLoc (Place idx None [])] k) K own h =>
    let M := memory (caller_view own h) in
    match lookup (root p) M, fetch M p with
    | Some cl, Some (VMap (Some order) (RClass key) (RInt (KU 32)) rs) =>
      if same_place (receiver s) p && Pos.eqb order C_TypedTermOrder && Pos.eqb key C_TypedTerm then
        let m := pending 137 [RLoc p; RMove (at_cell q); RLoc (at_cell idx)] k K own h in
        Some (borrow_args s m T_variables (generation cl) (List.length rs) 137
          [HMove (Auto (at_cell q)); HLoc (Auto (at_cell idx))])
      else None
    | _, _ => None
    end
  | running (Invoke 136 [RLoc p; RVal v; RVal (VInt KBool 1)] k) K own h =>
    match version p, lookup (root p) (memory (client h)), fetch (memory (client h)) p with
    | None, Some cl, Some (VMap (Some order) (RClass key) (RInt KBool) rs) =>
      if same_place (receiver s) p && negb (own (root p)) &&
         Pos.eqb order C_TypedTermOrder && Pos.eqb key C_TypedTerm then
        let m := pending 136 [RLoc p; RVal v; RVal (VBool true)] k K own h in
        Some (send s m (generation cl) (List.length rs) v)
      else None
    | _, _, _ => None
    end
  | _ => None
  end.

Definition waiting_for p cq g t v k K own entry :=
  Waiting (pending 136 [RLoc p; RVal v; RVal (VBool true)] k K own entry) p cq g (List.length (cells t)) None.

Definition invoked E sigma p v k K own entry : point :=
  (E,(sigma,running (Invoke 136 [RLoc p; RVal v; RVal (VBool true)] k) K own entry)).

Lemma dispatch_exact : forall E sigma p cq A B op j g t v k K own entry M c,
  map_at T_divisions (rows t) g (State M c) p -> own_object p ->
  caller_view own entry = State M c -> own (root p) = false ->
  dispatch_site (Site p cq A B op j) (invoked E sigma p v k K own entry) =
    Some (waiting_for p cq g t v k K own entry,
      TRunning (TCall false T_divisions 136 [HLoc (Slot (at_cell cq)); HVal v; HVal (VBool true)] TReturn) []
        (HStore (State [] (S c)) A B op j)).
Proof.
  intros E sigma p cq A B op j g t v k K own entry M c Mp [Plain _] View Free.
  pose proof (NativeUnrBufferClient.fetch_plain own entry p Free) as Read.
  pose proof (NativeUnrBufferClient.view_plain own entry _ Free) as Look.
  rewrite View, (map_fetch _ _ _ _ _ Mp) in Read. destruct Mp as (w & CellAt & _).
  rewrite View, CellAt in Look.
  assert (Clock : next (client entry) = c) by exact (f_equal next View).
  unfold dispatch_site, invoked. cbn [snd VBool Z.b2z].
  rewrite Plain, <- Look, <- Read. cbn [map_value T_divisions i_order i_key i_value receiver].
  rewrite NativeKernelCells.same_place_refl, Free, rows_cells. unfold send. rewrite <- Clock. reflexivity.
Qed.

(* A successful variables_.emplace moves the caller's key before
   installing the new rows. Duplicate keys and exceptions bypass both
   writes. The divisions_ call owns its copy of the argument. *)
Definition write_rows (m : paused) p t i :=
  let entry := NativeUnrBufferHost.p_store m in
  let own := NativeUnrBufferHost.p_held m in
  match NativeUnrBufferHost.p_args m with
  | [RLoc _; RLoc key; RLoc expr] =>
    (* A copied Expression owns a fresh tree. Only its client encoding
       may enter the caller's map, at the rank of the returned node. *)
    let M := memory (caller_view own entry) in
    match fetch M p, fetch M key, fetch M expr with
    | Some (VMap _ _ _ rs), Some kv, Some ev =>
      NativeUnrBufferClient.assigned own true entry p (map_value T_values (insert_at i (kv,ev) rs))
    | _, _, _ => None end
  | [RLoc _; RMove key; RLoc _] =>
    match fetch (memory (caller_view own entry)) key with
    | Some kv =>
      match NativeUnrBufferClient.assigned own false entry key (moved_from kv) with
      | Some moved => NativeUnrBufferClient.assigned own true moved p (map_value T_variables (rows t))
      | None => None end
    | None => None end
  | [RLoc _; RVal _; RVal _] =>
    NativeUnrBufferClient.assigned own true entry p (map_value T_divisions (rows t))
  | _ => None
  end.

Definition term_result (m : paused) p t (changed : bool) (result : rv) :=
  let entry := NativeUnrBufferHost.p_store m in
  let own := NativeUnrBufferHost.p_held m in
  if changed then
    match NativeUnrBufferClient.assigned own true entry p (map_value T_terms (rows t)) with
    | Some saved => Some (saved,Normal result,0)
    | None => None end
  else Some (entry,Normal result,0).

Definition read_term (w : waiting) (t : tree) (v : hrv) :=
  let m := saved_call w in let p := object w in
  match v with
  | HLoc (Slot (Place node None [PField row; PField snd])) =>
    if Pos.eqb row s_row && Pos.eqb snd s_second then
      match ResourceCall.index_of node (cells t) with
      | Some i =>
        let made := negb (Nat.eqb (List.length (cells t)) (old_count w)) in
        let g := old_generation w in
        let key := stamped (if made then S g else g) p in
        term_result m p t made (RLoc (NativeCxxValue.member (NativeUnrSource.row_at key i) s_second))
      | None => None end
    else None
  | _ => None
  end.

Definition read_erasure (w : waiting) (t : tree) (v : hrv) :=
  match v with
  | HVal (VInt KBool b) =>
    if Z.eqb b 0 then term_result (saved_call w) (object w) t false (RVal (VSize 0))
    else if Z.eqb b 1 then term_result (saved_call w) (object w) t true (RVal (VSize 1))
    else None
  | _ => None
  end.

(* The caller projection is computed from what the physical run
   returned. No post-state, proposed index or proposed row is supplied. *)
Definition read_end (w : waiting) (h : hstore) (r : ending hrv) : option (hstore * ending rv * nat) :=
  let m := saved_call w in
  let entry := NativeUnrBufferHost.p_store m in
  let p := object w in
  let g := old_generation w in
  match r with
  | Thrown e => Some (entry,Thrown e,0)
  | Normal v =>
    match read_table (memory (blocks h)) (header w) with
    | Some t =>
      if Pos.eqb (NativeUnrBufferHost.p_index m) 123 || Pos.eqb (NativeUnrBufferHost.p_index m) 124 then
        match v with
        | HLoc (Slot (Place node None [PField row]))
        | HVal (VPtr (Some (Place node None [PField row]))) =>
          if Pos.eqb row s_row then
            match ResourceCall.index_of node (cells t) with
            | Some i => Some (entry, Normal (RLoc (NativeUnrSource.row_at (stamped g p) i)), 0)
            | None => None end
          else None
        | _ => None end
      else if Pos.eqb (NativeUnrBufferHost.p_index m) 132 then
        match v with HVal (VInt KBool b) => Some (entry, Normal (RVal (VInt KBool b)), 0) | _ => None end
      else if Pos.eqb (NativeUnrBufferHost.p_index m) 125 ||
              Pos.eqb (NativeUnrBufferHost.p_index m) 133 ||
              Pos.eqb (NativeUnrBufferHost.p_index m) 134 ||
              Pos.eqb (NativeUnrBufferHost.p_index m) 135 then
        match read_iterator t v with
        | Some i => Some (entry, Normal (RVal (VIter (stamped g p) i)), 0)
        | None => None end
      else if Pos.eqb (NativeUnrBufferHost.p_index m) 138 then read_term w t v
      else if Pos.eqb (NativeUnrBufferHost.p_index m) 139 then read_erasure w t v
      else match read_put t v with
      | Some (i,true) =>
        let answer := put_answer (stamped (S g) p) i true in
        let compared := match write_rows m p t i with
          | Some saved => Some (saved,Normal answer,digits (old_count w)) | None => None end in
        match NativeUnrBufferHost.p_args m with
        | RLoc _ :: RLoc _ :: _ =>
          match fetch (memory (caller_view (NativeUnrBufferHost.p_held m) entry)) p with
          | Some (VMap None kt vt _) =>
            match NativeUnrBufferClient.assigned (NativeUnrBufferHost.p_held m) true entry p
              (VMap None kt vt (rows t)) with
            | Some saved => Some (saved,Normal answer,0)
            | None => None end
          | _ => compared end
        | _ => compared
        end
      | Some (i,false) => Some (entry,Normal (put_answer (stamped g p) i false),0)
      | None => None
      end
    | None => None
    end
  end.

Definition resume_site (E : platform) (tau : nat -> nat) (w : waiting) (h : hstore) (r : ending hrv)
    : option (site * point) :=
  match read_end w h r with
  | Some (saved,a,width) =>
    let m := saved_call w in
    let after := match suspended_locals w with
      | Some locals => Site (object w) (header w) locals (blocks h) (operation h) (asked h)
      | None => stored_at (object w) (header w) h end in
    Some (after,
      response_point E tau (NativeUnrBufferHost.p_held m) (at_clock saved (next (client h)))
        (NativeUnrBufferHost.p_next m) (NativeUnrBufferHost.p_frames m) a width)
  | None => None
  end.

Definition receive_site E tau w (x : tconfig) :=
  match x with
  | TStopped (Returned h v) => resume_site E tau w h (Normal v)
  | TStopped (Raised h e) => resume_site E tau w h (Thrown e)
  | _ => None
  end.

Lemma read_end_exact : forall E t row p M g res d ns t' M' g' f r' h r cq gq,
  division_change E t row p M g res d ns t' M' g' (next (client h)) f r' ->
  table_in (memory (blocks h)) cq gq t' -> ends_alike t' (stamped g' p) r r' ->
  forall own entry saved, writeback own p t' ns entry = Some saved ->
  forall v k K, read_end (waiting_for p cq g t v k K own entry) h r =
                Some (saved,r',f - next (client h)).
Proof.
  intros E t row p M g [[i [|]]|e] d ns t' M' g' f r' h r cq gq Change Tb Match own entry saved Write v k K.
  all: destruct (final_charge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as (_ & Time & _).
  all: rewrite Time, Nat.add_comm, Nat.add_sub.
  all: pose proof (read_table_exact _ _ _ _ Tb) as Tree.
  all: pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Tb))))) as Unique.
  all: cbn [division_change] in Change.
  - destruct Change as (-> & _ & _ & -> & _ & _ & ->).
    cbn [writeback] in Write. injection Write as <-.
    destruct r as [value|]; [|contradiction].
    cbn [read_end waiting_for saved_call NativeUnrBufferHost.p_index header].
    rewrite Tree, (read_put_exact _ _ _ _ _ Unique Match). reflexivity.
  - destruct (serve E d 0 _) as [ex|].
    + destruct Change as (-> & _ & _ & -> & _).
      cbn [writeback] in Write. injection Write as <-.
      destruct r as [|u]; [contradiction|]. cbn [ends_alike] in Match. subst u. reflexivity.
    + destruct Change as (-> & _ & _ & -> & -> & _).
      destruct r as [value|]; [|contradiction].
      cbn [read_end waiting_for saved_call NativeUnrBufferHost.p_index header object NativeUnrBufferHost.p_store NativeUnrBufferHost.p_held].
      cbn [write_rows NativeUnrBufferHost.p_args NativeUnrBufferHost.p_store NativeUnrBufferHost.p_held]. cbn [writeback] in Write. rewrite Tree, (read_put_exact _ _ _ _ _ Unique Match), Write. reflexivity.
  - destruct Change as (-> & _ & _ & -> & _).
    cbn [writeback] in Write. injection Write as <-.
    destruct r as [|u]; [contradiction|]. cbn [ends_alike] in Match. subst u. reflexivity.
Qed.

(* The private store is closed to direct writes on the caller. The
   weaker bound on the allocator is enough here even when given no
   uniqueness hypothesis on the other cells of its heap. *)
Definition private (h : hstore) :=
  memory (client h) = [] /\ NativeCxxLogic.below (next (blocks h)) (memory (blocks h)).
Definition private_at (x : tconfig) :=
  match x with
  | TRunning _ _ h | TUnwound _ _ h | TStopped (Returned h _) | TStopped (Raised h _) => private h
  | _ => True
  end.

Lemma private_write : forall b l v h h', spot_assign b h l v = Some h' -> private h -> private h'.
Proof.
  intros b l v h h' Write [Empty Bl]. induction l as [p|p|p|l IH]; cbn [spot_assign] in Write.
  - destruct (assign b _ p v); [|discriminate]. injection Write as <-. exact (conj Empty Bl).
  - destruct (assign b _ p v) as [M|] eqn:SetAt; [|discriminate]. injection Write as <-.
    split; [exact Empty|]. pose proof (NativeKernelOrderedTableInsert.assign_spine _ _ _ _ _ SetAt) as Names.
    exact (NativeKernelOrderedTableInsert.below_spine_le _ _ _ _ Names Bl (le_n _)).
  - rewrite Empty in Write. discriminate.
  - exact (IH Write).
Qed.

Lemma private_new : forall h v, private h -> private (placed v h).
Proof.
  intros h v [Empty Bl]. split; [exact Empty|]. apply NativeCxxLogic.below_cons.
  - exact (NativeCxxLogic.below_later _ _ _ Bl (Nat.le_succ_diag_r _)).
  - exact (Nat.lt_succ_diag_r _).
Qed.

Lemma private_drop : forall a h h', dropped a h = Some h' -> private h -> private h'.
Proof.
  intros a h h' Gone [Empty Bl]. unfold dropped in Gone.
  destruct (NativeCxxHeap.remove_cell _ _) eqn:Out; [|discriminate]. injection Gone as <-.
  split; [exact Empty|]. rewrite (NativeUnrTableNames.remove_cell_is _ _ _ Out).
  exact (NativeKernelOrderedTableRemovePure.below_dropped _ _ _ Bl).
Qed.

Lemma private_pop : forall a h h', popped a h = Some h' -> private h -> private h'.
Proof.
  intros a h h' Pop Good. unfold popped in Pop. destruct (release _ _); [|discriminate].
  injection Pop as <-. exact Good.
Qed.

Lemma private_step : forall E enter x e y, tstep E enter x = Some (e,y) -> private_at x -> private_at y.
Proof.
  intros E enter [cmd K h|ex K h|o] e y S Good; cbn [tstep] in S; [| |discriminate].
  - destruct cmd; cbn [tperform] in S; try discriminate;
      repeat match type of S with context [match ?x with _ => _ end] => destruct x eqn:? end;
      unfold twrong in S; injection S as <- <-;
      first [exact Good | exact I | exact (private_new _ _ Good) | eapply private_write; eassumption
            | eapply private_drop; eassumption | eapply private_pop; eassumption].
  - unfold tunwind in S.
    repeat match type of S with context [match ?x with _ => _ end] => destruct x eqn:? end;
      unfold twrong in S; injection S as <- <-;
      first [exact Good | exact I | eapply private_pop; eassumption].
Qed.

Lemma private_runs : forall E enter x es ns y, truns E enter x es ns y -> private_at x -> private_at y.
Proof.
  intros E enter x es ns y Run. induction Run as [x|x e y es ns z S _ IH]; intro Good.
  - exact Good.
  - exact (IH (private_step _ _ _ _ _ S Good)).
Qed.

Lemma private_walk : forall E ks t M p q g c x ms y, picked_walk E ks t M p q g c x ms y ->
  private_at x -> private_at y /\ (NativeUnrTableNames.numbered_in x -> NativeUnrTableNames.numbered_in y).
Proof.
  intros E ks t M p q g c x ms y Walk.
  induction Walk as [c x es ns y Steps Def|c x es h a b k K z d r tail y Steps Def Cl Rank L R Le Typed Pick More IH];
    intros Good.
  - exact (conj (private_runs _ _ _ _ _ _ Steps Good) (NativeUnrTableNames.numbered_runs _ _ _ _ _ _ Steps)).
  - pose proof (private_runs _ _ _ _ _ _ Steps Good) as Safe.
    destruct IH as [Final Next]; [destruct r; exact Safe|].
    split; [exact Final|]. intros Unique. apply Next. destruct r;
      exact (NativeUnrTableNames.numbered_runs _ _ _ _ _ _ Steps Unique).
Qed.

(* The link at the next client command, including an unwinding command.
   The map is in the caller's own client memory at precisely the old
   place; the index in its iterator bears the current generation. *)
Definition linked (s : site) (h : hstore) gq t dt g :=
  table_in (memory (node_store s)) (slot s) gq t /\
  NativeCxxLogic.below (next (node_store s)) (memory (node_store s)) /\
  rows t = map division_row dt /\ every Keys.key_fits dt /\
  map_at T_divisions (rows t) g (client h) (receiver s) /\ own_object (receiver s).

Lemma projected_map : forall t g M c p own h,
  map_at T_divisions (rows t) g (State M c) p -> caller_view own h = State M c ->
  own (root p) = false -> map_at T_divisions (rows t) g (client h) p.
Proof.
  intros t g M c p own h (v & Look & Rest) View Free. exists v. split; [|exact Rest].
  rewrite <- (NativeUnrBufferClient.view_plain own h _ Free), View. exact Look.
Qed.

Lemma projected_keys : forall E t key p M g res d ns t' M' g' b f r,
  division_change E t (division_row key) p M g res d ns t' M' g' b f r ->
  forall dt, rows t = map division_row dt -> every Keys.key_fits dt -> Keys.key_fits key ->
  exists dt', rows t' = map division_row dt' /\ every Keys.key_fits dt'.
Proof.
  intros E t key p M g [[i [|]]|e] d ns t' M' g' b f r Change dt Rows Fit Key;
    cbn [division_change] in Change.
  - destruct Change as (_ & _ & _ & _ & -> & _). exists dt. exact (conj Rows Fit).
  - destruct (serve E d 0 _).
    + destruct Change as (_ & _ & _ & _ & -> & _). exists dt. exact (conj Rows Fit).
    + destruct Change as (_ & _ & _ & _ & _ & _ & New & _).
      exists (insert_at i key dt). split.
      * rewrite NativeCxxMaps.map_insert_at, <- Rows. exact New.
      * exact (NativeKernelLinearValues.every_insert_at _ _ _ _ _ Fit Key).
  - destruct Change as (_ & _ & _ & _ & -> & _). exists dt. exact (conj Rows Fit).
Qed.

Lemma projected_view : forall i tau k K own h M f r,
  client_at i (response_point (allocator (environment i)) tau own h k K r 0)
              (tau, ends k K (State M f) r) -> caller_view own h = State M f.
Proof.
  intros i tau k K own h M f [v|e] ((Eq & Seen) & _); cbn [response_point ends snd turn_number done] in Seen;
    inversion Seen; subst; reflexivity.
Qed.

Definition exit_event (r : ending hrv) :=
  match r with Normal _ => Action Control | Thrown _ => Action Unwind end.
Definition exit_state (h : hstore) (r : ending hrv) :=
  TStopped (match r with Normal v => Returned h v | Thrown e => Raised h e end).

Lemma exit_step : forall E h r,
  tstep E kernel_special (lands TReturn [] h r) = Some (exit_event r,exit_state h r).
Proof. intros E h [v|e]; reflexivity. Qed.

Lemma exit_requests : forall es r width,
  requests (es ++ exit_event r :: List.repeat Tick width) = requests es.
Proof.
  intros es r width. assert (No : requests (List.repeat Tick width) = []).
  { induction width as [|w IH]; [reflexivity|exact IH]. }
  unfold requests in *. rewrite flat_map_app. destruct r; cbn [flat_map exit_event question]; rewrite No, app_nil_r; reflexivity.
Qed.

Definition waiting_key p cq g t A key k K own entry :=
  Waiting (pending 135 [RLoc p; RLoc key] k K own entry)
    p cq g (List.length (cells t)) (Some A).

Definition waiting_lookup p cq g t A key k K own entry :=
  waiting_key p cq g t A (at_cell key) k K own entry.

Lemma dispatch_lookup : forall E sigma T rs p cq A B op j g key k K own entry M c t,
  i_order T = Some C_TypedTermOrder -> i_key T = RClass C_TypedTerm ->
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  caller_view own entry = State M c ->
  dispatch_site (Site p cq A B op j)
    (E,(sigma,running (Invoke 135 [RLoc p; RLoc (at_cell key)] k) K own entry)) =
    Some (waiting_lookup p cq g t A key k K own entry,
      TRunning (TCall false T 135 [HLoc (Slot (at_cell cq)); HLoc (Auto (at_cell key))] TReturn) []
        (HStore (State [] c) (State M c) B op j)).
Proof.
  intros * Order TypeKey Size Mp View.
  pose proof (map_fetch _ _ _ _ _ Mp) as Read. destruct Mp as (w & CellAt & _).
  destruct T as [kt vt ord]. cbn [i_order i_key] in Order,TypeKey. subst ord kt.
  unfold dispatch_site. cbn [snd]. rewrite View, CellAt, Read.
  cbn [map_value i_order i_key i_value receiver]. rewrite NativeKernelCells.same_place_refl, Size.
  unfold borrow,borrow_args. cbn [NativeUnrBufferHost.p_store NativeUnrBufferHost.p_held]. rewrite View. reflexivity.
Qed.

Definition waiting_term id p cq g t A key k K own entry :=
  Waiting (pending id [RLoc p; RLoc key] k K own entry) p cq g (List.length (cells t)) (Some A).

Lemma dispatch_term : forall E sigma id p cq A B op j g key k K own entry M c t,
  id = 138%positive \/ id = 139%positive ->
  map_at T_terms (rows t) g (State M c) p -> caller_view own entry = State M c ->
  dispatch_site (Site p cq A B op j)
    (E,(sigma,running (Invoke id [RLoc p; RLoc key] k) K own entry)) =
    Some (waiting_term id p cq g t A key k K own entry,
      TRunning (TCall false T_terms id [HLoc (Slot (at_cell cq)); HLoc (Auto key)] TReturn) []
        (HStore (State [] c) (State M c) B op j)).
Proof.
  intros * Id Mp View.
  pose proof (map_fetch _ _ _ _ _ Mp) as Read. destruct Mp as (w & CellAt & _).
  destruct Id as [-> | ->]; unfold dispatch_site; cbn [snd]; unfold term_site;
    rewrite View,CellAt,Read; cbn [map_value T_terms i_order i_key i_value receiver];
    rewrite NativeKernelCells.same_place_refl,rows_cells;
    unfold borrow_args; cbn [NativeUnrBufferHost.p_store NativeUnrBufferHost.p_held]; rewrite View; reflexivity.
Qed.

Definition waiting_values p cq g t A key expr k K own entry :=
  Waiting (pending 137 [RLoc p; RLoc (at_cell key); RLoc (at_cell expr)] k K own entry)
    p cq g (List.length (cells t)) (Some A).

Lemma dispatch_values : forall E sigma p cq A B op j g key expr k K own entry M c t rs,
  List.length rs = List.length (cells t) ->
  map_at T_values rs g (State M c) p -> caller_view own entry = State M c ->
  dispatch_site (Site p cq A B op j)
    (E,(sigma,running (Invoke 137 [RLoc p; RLoc (at_cell key); RLoc (at_cell expr)] k) K own entry)) =
    Some (waiting_values p cq g t A key expr k K own entry,
      TRunning (TCall false T_values 137
        [HLoc (Slot (at_cell cq)); HLoc (Auto (at_cell key)); HLoc (Auto (at_cell expr))] TReturn) []
        (HStore (State [] c) (State (memory A) c) B op j)).
Proof.
  intros * Size Mp View.
  pose proof (map_fetch _ _ _ _ _ Mp) as Read. destruct Mp as (w & CellAt & _).
  unfold dispatch_site. cbn [snd]. unfold insert_site. rewrite View, CellAt, Read.
  cbn [map_value T_values i_order i_key i_value receiver at_cell].
  rewrite NativeKernelCells.same_place_refl,Size. reflexivity.
Qed.

Definition waiting_variable p cq g t A key idx k K own entry :=
  Waiting (pending 137 [RLoc p; RMove (at_cell key); RLoc (at_cell idx)] k K own entry)
    p cq g (List.length (cells t)) (Some A).

Lemma dispatch_variable : forall E sigma p cq A B op j g key idx k K own entry M c t,
  map_at T_variables (rows t) g (State M c) p -> caller_view own entry = State M c ->
  dispatch_site (Site p cq A B op j)
    (E,(sigma,running (Invoke 137 [RLoc p; RMove (at_cell key); RLoc (at_cell idx)] k) K own entry)) =
    Some (waiting_variable p cq g t A key idx k K own entry,
      TRunning (TCall false T_variables 137
        [HLoc (Slot (at_cell cq)); HMove (Auto (at_cell key)); HLoc (Auto (at_cell idx))] TReturn) []
        (HStore (State [] c) (State M c) B op j)).
Proof.
  intros * Mp View.
  pose proof (map_fetch _ _ _ _ _ Mp) as Read. destruct Mp as (w & CellAt & _).
  unfold dispatch_site. cbn [snd]. rewrite View, CellAt, Read.
  cbn [map_value T_variables i_order i_key i_value receiver].
  rewrite NativeKernelCells.same_place_refl,rows_cells. unfold borrow_args.
  cbn [NativeUnrBufferHost.p_store NativeUnrBufferHost.p_held]. rewrite View. reflexivity.
Qed.

Lemma receive_key : forall E tau p cq g t A key k K own entry h r r' gq,
  table_in (memory (blocks h)) cq gq t -> ends_alike t (stamped g p) r r' ->
  (forall v, r' = Normal v -> exists i, v = RVal (VIter (stamped g p) i)) ->
  receive_site E tau (waiting_key p cq g t A key k K own entry) (exit_state h r) =
    Some (Site p cq A (blocks h) (operation h) (asked h),
          response_point E tau own (at_clock entry (next (client h))) k K r' 0).
Proof.
  intros * Tb Same Result.
  destruct r as [v|e],r' as [x|f]; [|contradiction|contradiction|].
  - destruct (Result x eq_refl) as (index & ->).
    pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Tb))))) as Unique.
    cbn [receive_site exit_state]. unfold resume_site. cbn [read_end waiting_key saved_call
         NativeUnrBufferHost.p_index header].
    rewrite (read_table_exact _ _ _ _ Tb), (read_iterator_exact _ _ _ _ Unique Same). reflexivity.
  - cbn [ends_alike] in Same. subst f. reflexivity.
Qed.

Lemma receive_lookup : forall E tau p cq g t A key k K own entry h r r' gq,
  table_in (memory (blocks h)) cq gq t -> ends_alike t (stamped g p) r r' ->
  (forall v, r' = Normal v -> exists i, v = RVal (VIter (stamped g p) i)) ->
  receive_site E tau (waiting_lookup p cq g t A key k K own entry) (exit_state h r) =
    Some (Site p cq A (blocks h) (operation h) (asked h),
          response_point E tau own (at_clock entry (next (client h))) k K r' 0).
Proof. intros. eapply receive_key; eassumption. Qed.

(* The dispatching step is the first step of the table text. The
   projection below removes exactly this step from the witnessed run. *)
Definition launch_site (s : site) (y : point) : option (event * waiting * tconfig) :=
  match dispatch_site s y with
  | Some (w,x) =>
    match tstep (fst y) kernel_special x with
    | Some (e,z) => Some (e,w,z)
    | None => None
    end
  | None => None
  end.

Definition entering_table (args : list hrv) h :=
  TRunning (TCall false T_divisions 136 args TReturn) [] h.
Definition in_table (args : list hrv) h :=
  TRunning (kernel_special false T_divisions 136 args) [TCaller TReturn] h.

Lemma entered_body : forall E args h es ns y,
  truns E kernel_special (entering_table args h) es ns y -> y <> entering_table args h ->
  exists fs, es = Action Control :: fs /\ truns E kernel_special (in_table args h) fs ns y.
Proof.
  intros E args h es ns y Steps Other. inversion Steps as [|x e z tail marks rest First Later]; subst.
  - contradiction.
  - change (Some (Action Control,in_table args h) = Some (e,z)) in First.
    injection First as <- <-. exists tail. exact (conj eq_refl Later).
Qed.

Lemma entered_projection : forall E ks t M p q g c x ms y
  (Walk : picked_walk E ks t M p q g c x ms y) es, emitted Walk es ->
  forall args h u r, x = entering_table args h -> y = lands TReturn [] u r ->
  exists tail (More : picked_walk E ks t M p q g c (in_table args h) ms y),
     es = Action Control :: tail /\ emitted More tail.
Proof.
  intros E ks t M p q g c x ms y Walk es Emit.
  destruct Emit as [c x es ns y Steps Def|c x es h a b k K z d r tail y Steps Def Cl Rank L R Le Typed Pick More
                    body rest Body Next]; intros args entry out answer -> ->.
  - destruct (entered_body _ _ _ _ _ _ Steps ltac:(destruct answer; discriminate)) as (fs & -> & Later).
    exists fs,(WalkEnd _ _ _ _ _ _ _ _ _ _ _ _ Later (Forall_inv_tail Def)). split; [reflexivity|constructor].
  - destruct (entered_body _ _ _ _ _ _ Steps ltac:(discriminate)) as (fs & -> & Later).
    exists (fs ++ body ++ rest),
      (WalkAsk E ks t M p q g c _ fs h a b k K z d r _ _ Later (Forall_inv_tail Def) Cl Rank L R Le Typed Pick More).
    split; [reflexivity|]. econstructor; [exact Body|exact Next].
Qed.

(* Dispatch is a function of the actual client command and the site.
   The receiving transition consumes the physical machine's stopped
   outcome. Both transitions use the original continuation. *)
Theorem divisions_projected : forall i A n B m op j cq gq t dt key M c p g,
  table_in B cq gq t -> NativeCxxLogic.below m B -> (depth t < 2 ^ 28)%Z ->
  rows t = map division_row dt -> every Keys.key_fits dt -> Keys.key_fits key ->
  NativeCxxLogic.below c M -> map_at T_divisions (rows t) g (State M c) p -> own_object p ->
  let E := allocator (environment i) in
  let v := Keys.enc_key key in
  let s := Site p cq (State A n) (State B m) op j in
  let ks := Auto (at_cell n) in
  let L := (c,Cell 0 v) :: M in
  forall base,
  exists x pre ns res d h r t' dt' M' g' f r' u
    (Walk : picked_walk E ks t L p (at_cell c) g (S c) x (pre ++ noting ns) (lands TReturn [] h r)),
    let b := next (client h) in
    let s' := stored_at p cq h in
    tstep E kernel_special (lands TReturn [] h r) = Some (exit_event r,exit_state h r) /\
    search_result ks (eq (Some v)) t pre res /\
    division_change E t (division_row key) p M g res d ns t' M' g' b f r' /\
    outside (S c) f base u /\ inside d b base u /\
    alike E (replying (environment i) (table_reply i u)) /\
    memory (autos h) = A /\ private h /\
    (NoDup (map fst B) -> NativeUnrTableNames.numbered h) /\
    read_table (memory (blocks h)) cq = Some t' /\
    map_at T_divisions (rows t') g' (State M' f) p /\ ends_alike t' (stamped g' p) r r' /\
    forall sigma k K own entry,
      let start := (sigma,Running (Invoke 136 [RLoc p; RVal v; RVal (VBool true)] k) K (State M c)) in
      let y := invoked E sigma p v k K own entry in
      let w := waiting_for p cq g t v k K own entry in
      client_at i y start ->
      linked s entry gq t dt g /\ own (root p) = false /\ dispatch_site s y = Some (w,x) /\
      exists z, launch_site s y = Some (Action Control,w,z) /\
      exists fs tau es q saved tail
        (More : picked_walk E ks t L p (at_cell c) g (S c) z (pre ++ noting ns) (lands TReturn [] h r)),
        let target := (tau, ends k K (State M' f) r') in
        let actual := es ++ exit_event r :: List.repeat Tick (f - b) in
        let final := response_point E tau own (at_clock saved f) k K r' 0 in
        fs <> [] /\ through_call i start (table_reply i u) fs target /\
        emitted Walk es /\ es = Action Control :: tail /\ emitted More tail /\
        Forall defined actual /\ requests actual = requests fs /\
        (forall a j ds, In (RequestAt a j ds) fs -> c <= a < f) /\
        (forall F e, caused F fs e -> caused F actual e) /\
        receive_site E tau w (exit_state h r) = Some (s',q) /\
        host_walk q (List.repeat Tick (f - b)) final /\
        NativeUnrBufferEndpoint.clock final = f /\ client_at i final target /\
        writeback own p t' ns entry = Some saved /\ linked s' (at_clock saved f) gq t' dt' g'.
Proof.
  intros i A n B m op j cq gq t dt key M c p g Tb Bl Depth Rows Fit Key Low Mp Own E v s ks L base.
  set (args := [HLoc (Slot (at_cell cq)); HVal v; HVal (VBool true)]).
  set (store := HStore (State [] (S c)) (State A n) (State B m) op j).
  set (x := entering_table args store).
  destruct (divisions_answer i [] A n B m op j cq gq t dt key M c p g TReturn []
             Tb Bl Depth Rows Fit Key Low Mp Own base)
    as (pre & ns & res & d & h & r & t' & M' & g' & f & r' & u & Walk & Res & Change &
        Out & In & Al & Auto & Table & Map & Hand & Clock & Same & Call).
  rewrite digits_store in Auto,Table.
  change (memory (autos h) = A) in Auto. change (table_in (memory (blocks h)) cq gq t') in Table.
  destruct (projected_keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change dt Rows Fit Key)
    as (dt' & Rows' & Fit').
  destruct (private_walk _ _ _ _ _ _ _ _ _ _ _ Walk (conj eq_refl Bl)) as [Safe Count].
  assert (Closed : private h) by (destruct r; exact Safe).
  exists x,pre,ns,res,d,h,r,t',dt',M',g',f,r',u,Walk.
  split; [apply exit_step|]. split; [exact Res|]. split; [exact Change|].
  split; [exact Out|]. split; [exact In|]. split; [exact Al|].
  split; [exact Auto|]. split; [exact Closed|].
  split; [intros Nodup; specialize (Count (conj Nodup Bl)); destruct r; exact Count|].
  split; [exact (read_table_exact _ _ _ _ Table)|]. split; [exact Map|]. split; [exact Hand|].
  intros sigma k K own entry start y w Seen.
  destruct (entering _ _ _ _ _ _ _ _ _ _ Seen) as (Tidy & View & Tags & _).
  pose proof (separate_map _ _ _ _ _ _ _ Tags Mp Own) as Free.
  split; [exact (conj Tb (conj Bl (conj Rows (conj Fit (conj
    (projected_map _ _ _ _ _ _ _ Mp View Free) Own)))))|].
  split; [exact Free|].
  assert (Send : dispatch_site s y = Some (w,x)).
  { exact (dispatch_exact E sigma p cq _ _ op j g t v k K own entry M c Mp Own View Free). }
  split; [exact Send|]. exists (in_table args store). split; [unfold launch_site; rewrite Send; reflexivity|].
  destruct (Call sigma k K) as (fs & tau & es & NE & Through & Emit & Def & Costs & Range & Cause & TickRun & Back).
  destruct (Back own entry Seen) as (saved & Write & Moves & Time & Last).
  pose proof (read_end_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Table Hand
                own entry saved Write v k K) as End.
  set (q := response_point E tau own (at_clock saved (next (client h))) k K r' (f - next (client h))).
  destruct (entered_projection _ _ _ _ _ _ _ _ _ _ _ Walk _ Emit args store h r eq_refl eq_refl)
    as (tail & More & First & Rest).
  exists fs,tau,es,q,saved,tail,More. split; [exact NE|]. split; [exact Through|].
  split; [exact Emit|]. split; [exact First|]. split; [exact Rest|].
  split.
  - apply Forall_app. split; [exact Def|]. constructor; [destruct r; exact I|].
    apply Forall_forall. intros ev At. apply repeat_spec in At. subst ev. exact I.
  - split; [rewrite exit_requests; exact Costs|]. split; [exact Range|].
    split; [apply causes_transfer; rewrite exit_requests; exact Costs|].
    split.
    + change (read_end w h r = Some (saved,r',f - next (client h))) in End.
      destruct r; cbn [receive_site exit_state]; unfold resume_site; rewrite End; reflexivity.
    + split; [exact Moves|]. split; [exact Time|]. split; [exact Last|]. split; [exact Write|].
      pose proof (projected_view _ _ _ _ _ _ _ _ _ Last) as Final.
      exact (conj Table (conj (proj2 Closed) (conj Rows' (conj Fit' (conj
               (projected_map _ _ _ _ _ _ _ Map Final Free) Own))))).
Qed.
