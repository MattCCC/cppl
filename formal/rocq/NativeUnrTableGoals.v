(* The contracts of the members of ordered_table.hpp that change the tree or
   copy it, as statements. Each is a Prop `name_goal`, proved as
   `Theorem name_goal_holds : name_goal` in the module of its member:
   - height, refresh and balance in NativeUnrTableHeights;
   - rotate_left and rotate_right in NativeUnrTableRotate;
   - rebalance in NativeUnrTableRebalance;
   - the end of an owner (delete_goal) in NativeUnrTableDelete;
   - detach_first in NativeUnrTableDetach;
   - clone and the copy constructor of a table in NativeUnrTableClone;
   - remove in NativeUnrTableRemove.
   insert hands its run to the caller where the row is made, so it is stated
   where it is proved (NativeUnrTableInsert.insert_walk).

   They are the theorems of the heap corpus (NativeKernelOrderedTableRotate,
   Balance, Rebalance, RemoveDetach, Copy and NativeKernelOrderedTable's
   delete_tree_spec) said of the table machine: the same trees, the same pure
   functions (hrotate_left, hrebalance, hdetach, copy_of), the same form of
   an `Owner&` as a member of an object in a cell (`holder`, `apart`), with
   `memory (blocks h)` for the heap. What the machine has beside the heap is
   said by `kept`: client code's part, the request state and the automatic
   objects are as they were.

   Place under the M7 theorem: with NativeUnrTableRead, NativeUnrTableInsert
   and NativeUnrTableMembers these are what a host needs of the text to
   follow the map operations of NativeUnrLibrary. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemovePure NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree.
Import ListNotations.
Local Open Scope list_scope.

(* height(n): the recorded height of the tree n owns. *)
Definition height_goal : Prop := forall (E : platform) batch T h l t parent,
  spot_fetch h l = Some (owner_of t) -> is_seen l = false -> nodes_in (memory (blocks h)) parent t ->
  (0 <= depth t < 2 ^ 31)%Z ->
  twp E kernel_table (code_108 batch T (kernel_ops batch T) l) h
    (fun ns h' x => ns = [] /\ h' = h /\ x = Normal (HVal (VInt (KI 32) (depth t)))).

(* refresh(n): the height of a node from those of its subtrees. *)
Definition refresh_goal : Prop := forall (E : platform) batch T h a g k v l r p hh,
  let M := memory (blocks h) in
  lookup a M = Some (Cell g (node k v l r p hh)) -> nodes_in M (Some a) l -> nodes_in M (Some a) r ->
  (0 <= depth l < 2 ^ 30)%Z -> (0 <= depth r < 2 ^ 30)%Z ->
  twp E kernel_table (code_109 batch T (kernel_ops batch T) (Slot (at_cell a))) h
    (fun ns h' x => ns = [] /\ x = Normal (HVal VUnit) /\ kept h h' /\ next (blocks h') = next (blocks h) /\
       memory (blocks h') = put a (node k v l r p (refreshed l r)) M).

(* balance(n): the difference of the two heights. *)
Definition balance_goal : Prop := forall (E : platform) batch T h a g k v l r p hh,
  let M := memory (blocks h) in
  lookup a M = Some (Cell g (node k v l r p hh)) -> nodes_in M (Some a) l -> nodes_in M (Some a) r ->
  (0 <= depth l < 2 ^ 30)%Z -> (0 <= depth r < 2 ^ 30)%Z ->
  twp E kernel_table (code_110 batch T (kernel_ops batch T) (Slot (at_cell a))) h
    (fun ns h' x => ns = [] /\ aged h h' /\ x = Normal (HVal (VInt (KI 32) (depth l - depth r)))).

(* rotate_left(root), rotate_right(root): NativeKernelOrderedTableRotate.rotate_left_spec and
   NativeKernelOrderedTableRotateRight.rotate_right_spec. *)
Definition rotate_left_goal : Prop := forall (E : platform) batch T h cq gq cc pre post f p A x kx vx hx B y ky vy hy C,
  let M := memory (blocks h) in
  let t := Branch A x kx vx hx (Branch B y ky vy hy C) in
  lookup cq M = Some (Cell gq (holder cc pre post f (owner x))) -> apart f pre ->
  nodes_in M p t -> NoDup (cq :: cells t) ->
  (0 <= depth A < 2 ^ 30)%Z -> (0 <= depth B < 2 ^ 30)%Z -> (0 <= depth C < 2 ^ 30)%Z ->
  twp E kernel_table (code_111 batch T (kernel_ops batch T) (Slot (member (at_cell cq) f))) h
    (fun ns h' r => ns = [] /\ r = Normal (HVal VUnit) /\ kept h h' /\ next (blocks h') = next (blocks h) /\
       map fst (memory (blocks h')) = map fst M /\ touches (cq :: x :: y :: tops B) M (memory (blocks h')) /\
       lookup cq (memory (blocks h')) = Some (Cell gq (holder cc pre post f (owner y))) /\
       nodes_in (memory (blocks h')) p (hrotate_left t)).
Definition rotate_right_goal : Prop := forall (E : platform) batch T h cq gq cc pre post f p A x kx vx hx B y ky vy hy C,
  let M := memory (blocks h) in
  let t := Branch (Branch A x kx vx hx B) y ky vy hy C in
  lookup cq M = Some (Cell gq (holder cc pre post f (owner y))) -> apart f pre ->
  nodes_in M p t -> NoDup (cq :: cells t) ->
  (0 <= depth A < 2 ^ 30)%Z -> (0 <= depth B < 2 ^ 30)%Z -> (0 <= depth C < 2 ^ 30)%Z ->
  twp E kernel_table (code_112 batch T (kernel_ops batch T) (Slot (member (at_cell cq) f))) h
    (fun ns h' r => ns = [] /\ r = Normal (HVal VUnit) /\ kept h h' /\ next (blocks h') = next (blocks h) /\
       map fst (memory (blocks h')) = map fst M /\ touches (cq :: y :: x :: tops B) M (memory (blocks h')) /\
       lookup cq (memory (blocks h')) = Some (Cell gq (holder cc pre post f (owner x))) /\
       nodes_in (memory (blocks h')) p (hrotate_right t)).

(* rebalance(root): NativeKernelOrderedTableRebalance.rebalance_spec. *)
Definition rebalance_goal : Prop := forall (E : platform) batch T h cq gq cc pre post f p t,
  let M := memory (blocks h) in
  lookup cq M = Some (Cell gq (holder cc pre post f (owner_of t))) -> apart f pre ->
  nodes_in M p t -> NoDup (cq :: cells t) -> low t ->
  twp E kernel_table (code_113 batch T (kernel_ops batch T) (Slot (member (at_cell cq) f))) h
    (fun ns h' r => ns = [] /\ r = Normal (HVal VUnit) /\ kept h h' /\ next (blocks h') = next (blocks h) /\
       map fst (memory (blocks h')) = map fst M /\ touches (cq :: cells t) M (memory (blocks h')) /\
       lookup cq (memory (blocks h')) = Some (Cell gq (holder cc pre post f (owner_of (hrebalance t)))) /\
       nodes_in (memory (blocks h')) p (hrebalance t)).

(* The end of an owner: its tree goes, node by node (NativeKernelOrderedTable.delete_tree_spec), when
   the end of a key or a mapped value frees nothing. *)
Definition delete_goal : Prop := forall (E : platform) t parent k K h (R : list note -> tconfig -> Prop),
  nodes_in (memory (blocks h)) parent t -> NoDup (cells t) ->
  Forall (fun row => inert E (fst row) /\ inert E (snd row)) (rows t) ->
  reach E kernel_table (TRunning k K (HStore (client h) (autos h)
      (State (NativeKernelOrderedTable.dropped t (memory (blocks h))) (next (blocks h))) (operation h) (asked h))) R ->
  reach E kernel_table (TRunning (TDelete (owner_of t) k) K h) R.

(* detach_first(root): NativeKernelOrderedTableRemoveDetach.detach_spec. *)
Definition detach_goal : Prop := forall (E : platform) batch T h cq gq cc pre post f p t,
  let M := memory (blocks h) in
  lookup cq M = Some (Cell gq (holder cc pre post f (owner_of t))) -> apart f pre ->
  nodes_in M p t -> NoDup (cq :: cells t) -> heights_ok t -> avl_balanced (NativeKernelOrderedTableHeights.shape t) ->
  (depth t < 2 ^ 28)%Z -> t <> Leaf ->
  twp E kernel_table (code_118 batch T (kernel_ops batch T) (Slot (member (at_cell cq) f))) h
    (fun ns h' x => ns = [] /\ kept h h' /\ next (blocks h') = next (blocks h) /\
       map fst (memory (blocks h')) = map fst M /\ touches (cq :: cells t) M (memory (blocks h')) /\
       match hdetach t with
       | Some (c, ck, cv, hc, t') => x = Normal (HVal (owner c)) /\
           lookup cq (memory (blocks h')) = Some (Cell gq (holder cc pre post f (owner_of t'))) /\
           nodes_in (memory (blocks h')) p t' /\
           exists g pc, lookup c (memory (blocks h')) = Some (Cell g (node ck cv Leaf Leaf pc hc))
       | None => False
       end).

(* clone(source, parent) inside a copy (NativeKernelOrderedTableCopy.clone_spec), for rows whose copies
   ask for nothing: one request for each node, in the order the nodes are made, and on a refusal the
   nodes made so far are gone again. *)
Definition claims (T : instance) (op q step count : nat) : list note :=
  map (fun j => Claimed op (q + j * step) [Row (i_key T) (i_value T)] None) (seq 0 count).
Definition plain_rows (E : platform) (T : instance) (t : tree) : Prop :=
  i_key T <> RSpan /\ i_value T <> RSpan /\
  Forall (fun row => unowning (fst row) /\ unowning (snd row) /\
            coerce kernel_layout conversion_depth (i_key T) (fst row) = Some (fst row) /\
            coerce kernel_layout conversion_depth (i_value T) (snd row) = Some (snd row) /\
            proper (fst row) = true /\ proper (snd row) = true /\ inert E (fst row) /\ inert E (snd row)) (rows t).
Definition cloned (E : platform) (T : instance) (h : hstore) (t : tree) (p : option nat) (made : tree -> value)
    (ns : list note) (h' : hstore) (x : ending hrv) : Prop :=
  let M := memory (blocks h) in
  let step := asks E (operation h) [Row (i_key T) (i_value T)] in
  client h' = client h /\ operation h' = operation h /\
  memory (autos h') = memory (autos h) /\ next (autos h) <= next (autos h') /\
  match x with
  | Normal r => exists t' L, r = HVal (made t') /\ copy_of t t' /\
      ns = claims T (operation h) (asked h) step (List.length (cells t)) /\
      asked h' = asked h + List.length (cells t) * step /\
      memory (blocks h') = L ++ M /\ map fst L = rev (preorder t') /\
      preorder t' = seq (next (blocks h)) (List.length (cells t)) /\
      next (blocks h') = next (blocks h) + List.length (cells t) /\
      nodes_in (memory (blocks h')) p t'
  | Thrown e => exists j, j < List.length (cells t) /\
      ns = claims T (operation h) (asked h) step j ++
           [Claimed (operation h) (asked h + j * step) [Row (i_key T) (i_value T)] (Some e)] /\
      asked h' = asked h + S j * step /\
      memory (blocks h') = M /\ next (blocks h) <= next (blocks h')
  end.
Definition clone_goal : Prop := forall (E : platform) T h l t sp p,
  spot_fetch h l = Some (owner_of t) -> outer (next (autos h)) l -> is_seen l = false ->
  nodes_in (memory (blocks h)) sp t -> below (next (blocks h)) (memory (blocks h)) ->
  heights_ok t -> (depth t < 2 ^ 31)%Z -> plain_rows E T t ->
  twp E kernel_table (code_116 true T (kernel_ops true T) l (HVal (VPtr (option_map at_cell p)))) h
    (cloned E T h t p owner_of).
(* OrderedTable(other), which NativeUnrTableLibrary.duplicate calls. *)
Definition copy_construct_goal : Prop := forall (E : platform) T h l t sp,
  spot_fetch h l = Some (table_object t) -> outer (next (autos h)) l -> is_seen l = false ->
  nodes_in (memory (blocks h)) sp t -> below (next (blocks h)) (memory (blocks h)) ->
  heights_ok t -> (depth t < 2 ^ 31)%Z -> plain_rows E T t ->
  twp E kernel_table (code_128 true T (kernel_ops true T) l) h (cloned E T h t None table_object).

(* remove(root, key): the search, then the tree without the row found. The search is on record
   (NativeUnrTableTree.descent); nothing is assumed of the answers, so the tree left is said by what
   a host needs of it and not by a function of an order.
   The names of the storage are apart (NativeUnrTableNames.numbered): the machine gives back the first cell
   of a name, so a second cell of the node's name would still be found after the node has gone.
   What the key's place holds is asked for every part of client code where a comparison is client code. Under
   std::less nothing runs between the reads of the key, and it is asked only for the part the call begins
   with: the key may lie in an object of the caller. *)
Definition remove_goal : Prop :=
  forall (E : platform) batch T C A n B m op q cq gq cc pre post f p t key (X : option value -> Prop),
  NoDup (map fst B) ->
  lookup cq B = Some (Cell gq (holder cc pre post f (owner_of t))) -> apart f pre ->
  nodes_in B p t -> NoDup (cq :: cells t) -> heights_ok t -> avl_balanced (NativeKernelOrderedTableHeights.shape t) -> (depth t < 2 ^ 28)%Z ->
  outer n key ->
  (forall C', (i_order T = None -> C' = C) -> X (spot_fetch (HStore C' (State A n) (State B m) op q) key)) ->
  (i_order T = None -> exists c z,
     spot_fetch (HStore C (State A n) (State B m) op q) key = Some (VInt c z) /\
     is_seen key = false /\ kinded c t) ->
  Forall (fun row => inert E (fst row) /\ inert E (snd row)) (rows t) ->
  otwp E kernel_table T (code_119 batch T (kernel_ops batch T) (Slot (member (at_cell cq) f)) key)
    (HStore C (State A n) (State B m) op q)
    (fun ms h' x =>
       memory (autos h') = A /\ n <= next (autos h') /\ operation h' = op /\ asked h' = q /\
       (i_order T = None -> client h' = C) /\ next (blocks h') = m /\
       match x with
       | Normal r => exists i found, descent key X t ms i found /\
           match found with
           | None => r = HVal (VBool false) /\ memory (blocks h') = B
           | Some a => r = HVal (VBool true) /\ exists t',
               lookup cq (memory (blocks h')) = Some (Cell gq (holder cc pre post f (owner_of t'))) /\
               nodes_in (memory (blocks h')) p t' /\
               rows t' = firstn i (rows t) ++ skipn (S i) (rows t) /\
               Permutation (a :: cells t') (cells t) /\ lookup a (memory (blocks h')) = None /\
               touches (cq :: cells t) B (memory (blocks h')) /\
               heights_ok t' /\ avl_balanced (NativeKernelOrderedTableHeights.shape t') /\ (depth t' <= depth t)%Z
           end
       | Thrown e => refused key X t ms e /\ memory (blocks h') = B
       end).
