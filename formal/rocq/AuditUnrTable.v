(* The assumptions of the machine that runs the kernel's OrderedTable from
   its parsed text, of the program of every member function the machine
   enters, of the rules for a comparison the program answers, of the
   contract of each member function, of the names of the storage, of the
   bound on the height of a table and of what a search under std::less ends
   at. Every answer must be "Closed under the global context". *)
From CppL Require Import NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic
  NativeUnrTableTree NativeUnrTableRead NativeUnrTableHeights NativeUnrTableRotate NativeUnrTableRebalance
  NativeUnrTableDelete NativeUnrTableDetach NativeUnrTableRemove NativeUnrTableClone NativeUnrTableNames
  NativeUnrTableInsert NativeUnrTableMembers NativeUnrTableBound NativeUnrTableRank.

(* The machine: it stops only with an outcome or at a question to the order,
   a Fault stops it, its run is the only one, and its record carries the
   questions to the allocator in the order of the text. *)
Print Assumptions NativeUnrTableMachine.tprogress.
Print Assumptions NativeUnrTableMachine.tfault_stops.
Print Assumptions NativeUnrTableMachine.truns_defined.
Print Assumptions NativeUnrTableMachine.truns_split.
Print Assumptions NativeUnrTableMachine.truns_questions.
Print Assumptions NativeUnrTableMachine.truns_answered.

(* The parsed text: the class, its member functions, and what a call of each
   one runs, found by computation. *)
Print Assumptions NativeUnrTableSource.kernel_shape_found.
Print Assumptions NativeUnrTableCode.kernel_members_listed.
Print Assumptions NativeUnrTableCode.enters_107.
Print Assumptions NativeUnrTableCode.enters_108.
Print Assumptions NativeUnrTableCode.enters_109.
Print Assumptions NativeUnrTableCode.enters_110.
Print Assumptions NativeUnrTableCode.enters_111.
Print Assumptions NativeUnrTableCode.enters_112.
Print Assumptions NativeUnrTableCode.enters_113.
Print Assumptions NativeUnrTableCode.enters_114.
Print Assumptions NativeUnrTableCode.enters_115.
Print Assumptions NativeUnrTableCode.enters_116.
Print Assumptions NativeUnrTableCode.enters_117.
Print Assumptions NativeUnrTableCode.enters_118.
Print Assumptions NativeUnrTableCode.enters_119.
Print Assumptions NativeUnrTableCode.enters_121.
Print Assumptions NativeUnrTableCode.enters_122.
Print Assumptions NativeUnrTableCode.enters_123.
Print Assumptions NativeUnrTableCode.enters_124.
Print Assumptions NativeUnrTableCode.enters_125.
Print Assumptions NativeUnrTableCode.enters_126.
Print Assumptions NativeUnrTableCode.enters_127.
Print Assumptions NativeUnrTableCode.enters_128.
Print Assumptions NativeUnrTableCode.enters_132.
Print Assumptions NativeUnrTableCode.enters_133.
Print Assumptions NativeUnrTableCode.enters_134.
Print Assumptions NativeUnrTableCode.enters_135.
Print Assumptions NativeUnrTableCode.enters_136.
Print Assumptions NativeUnrTableCode.enters_137.
Print Assumptions NativeUnrTableCode.enters_138.
Print Assumptions NativeUnrTableCode.enters_139.

(* What `opens` says of a member that compares keys: under an order of the
   program the run to the next question, for every answer to the last one;
   under std::less the run to the end with the answers of the integers. *)
Print Assumptions NativeUnrTableLogic.opens_next.
Print Assumptions NativeUnrTableLogic.opens_natural.

(* The members that read the tree. *)
Print Assumptions NativeUnrTableTree.empty_does.
Print Assumptions NativeUnrTableTree.iterator_does.
Print Assumptions NativeUnrTableTree.end_does.
Print Assumptions NativeUnrTableTree.deref_does.
Print Assumptions NativeUnrTableTree.arrow_does.
Print Assumptions NativeUnrTableRead.equal_does.
Print Assumptions NativeUnrTableRead.first_does.
Print Assumptions NativeUnrTableRead.begin_does.
Print Assumptions NativeUnrTableRead.successor_does.
Print Assumptions NativeUnrTableRead.next_does.
Print Assumptions NativeUnrTableRead.find_does.

(* The heights, the rotations and rebalance, the end of an owner, and
   detach_first, clone and the copy of a table. *)
Print Assumptions NativeUnrTableHeights.height_goal_holds.
Print Assumptions NativeUnrTableHeights.refresh_goal_holds.
Print Assumptions NativeUnrTableHeights.balance_goal_holds.
Print Assumptions NativeUnrTableRotate.rotate_left_goal_holds.
Print Assumptions NativeUnrTableRotate.rotate_right_goal_holds.
Print Assumptions NativeUnrTableRebalance.rebalance_goal_holds.
Print Assumptions NativeUnrTableDelete.delete_goal_holds.
Print Assumptions NativeUnrTableDetach.detach_goal_holds.
Print Assumptions NativeUnrTableClone.node_copy_goal_holds.
Print Assumptions NativeUnrTableClone.clone_goal_holds.
Print Assumptions NativeUnrTableClone.copy_construct_goal_holds.

(* The members that take a row out. *)
Print Assumptions NativeUnrTableRemove.remove_holds.
Print Assumptions NativeUnrTableRemove.remove_goal_holds.
Print Assumptions NativeUnrTableRemove.spine_gone.
Print Assumptions NativeUnrTableMembers.erase_as_remove.
Print Assumptions NativeUnrTableMembers.erase_does.

(* The members that put a row into a table: up to where the row is made, and
   from every end of that to the end of the member; a prvalue argument as a
   temporary of the member; and one member whole. *)
Print Assumptions NativeUnrTableInsert.insert_walk.
Print Assumptions NativeUnrTableMembers.insert_puts.
Print Assumptions NativeUnrTableMembers.try_emplace_puts.
Print Assumptions NativeUnrTableMembers.emplace_puts.
Print Assumptions NativeUnrTableMembers.subscript_puts.
Print Assumptions NativeUnrTableMembers.code_136_value.
Print Assumptions NativeUnrTableMembers.code_137_key_value.
Print Assumptions NativeUnrTableMembers.code_137_value.
Print Assumptions NativeUnrTableMembers.fetch_clock.
Print Assumptions NativeUnrTableMembers.ascends_onward.
Print Assumptions NativeUnrTableMembers.ascends_row.
Print Assumptions NativeUnrTableMembers.row_blank.
Print Assumptions NativeUnrTableMembers.subscript_natural.

(* The names of the storage are apart: at the beginning, at a comparison,
   at a write through a reference, and in every run of the machine of the
   table and of the machine of the buffer, which share the storage. *)
Print Assumptions NativeUnrTableNames.numbered_none.
Print Assumptions NativeUnrTableNames.numbered_client.
Print Assumptions NativeUnrTableNames.numbered_assign.
Print Assumptions NativeUnrTableNames.numbered_step.
Print Assumptions NativeUnrTableNames.numbered_runs.
Print Assumptions NativeUnrTableNames.numbered_opens.
Print Assumptions NativeUnrTableNames.numbered_twp.
Print Assumptions NativeUnrTableNames.numbered_otwp.
Print Assumptions NativeUnrTableNames.numbered_bstep.
Print Assumptions NativeUnrTableNames.numbered_bruns.
Print Assumptions NativeUnrTableNames.numbered_bwp.

(* The bound on the height for keys that are integers of at most 32 bits, and
   the rank a search under std::less ends at. *)
Print Assumptions NativeUnrTableBound.natural_rows_bounded.
Print Assumptions NativeUnrTableBound.depth_bounded.
Print Assumptions NativeUnrTableBound.natural_depth.
Print Assumptions NativeUnrTableRank.descent_within.
Print Assumptions NativeUnrTableRank.descent_natural.
