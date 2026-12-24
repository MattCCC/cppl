(* The contract of the constructor of a node as `clone` calls it, as a
   statement; NativeUnrTableClone.node_copy_goal_holds proves it.

   Node(p, key, mapped) with the key and the mapped value read from the two
   members of a row, inside a copy: when the copies of the two ask for nothing
   (NativeUnrTableGoals.plain_rows says that of every row of a tree), the node
   is made without a request and nothing but the automatic storage of the call
   is touched. The constructor as `insert` calls it, with arguments of the
   program, is part of NativeUnrTableInsert.insert_walk.

   Place under the M7 theorem: `clone` (NativeUnrTableGoals.clone_goal) makes
   every node of the copy of a table through this call. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree.
Import ListNotations.
Local Open Scope list_scope.

Definition node_copy_goal : Prop := forall (E : platform) T C A n B op q p parent lk lv kv vv,
  let h := HStore C (State A n) B op q in
  (p = HVal (VPtr (option_map at_cell parent)) \/
   exists l, p = HLoc l /\ outer n l /\ is_seen l = false /\ spot_fetch h l = Some (VPtr (option_map at_cell parent))) ->
  outer n lk -> is_seen lk = false -> spot_fetch h lk = Some kv ->
  outer n lv -> is_seen lv = false -> spot_fetch h lv = Some vv ->
  i_key T <> RSpan -> i_value T <> RSpan -> unowning kv -> unowning vv ->
  coerce kernel_layout conversion_depth (i_key T) kv = Some kv ->
  coerce kernel_layout conversion_depth (i_value T) vv = Some vv ->
  proper kv = true -> proper vv = true ->
  twp E kernel_table (code_107 true T (kernel_ops true T) p (HLoc lk) [HLoc lv]) h
    (fun ns h' x => ns = [] /\ aged h h' /\ x = Normal (HVal (node kv vv Leaf Leaf parent 1))).
