(* The assumptions of what is proved of the kernel's own tables: of what they
   hold, of every member on them as kernel/src calls it, of their ends, of the
   agreement of each use with the library's operation, and of the facts
   computed over the text of the kernel. Every answer must be "Closed under
   the global context". *)
From CppL Require Import NativeUnrTableValues NativeUnrTableStored NativeUnrTableEnds NativeUnrTableSites
  NativeUnrTableParked NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared NativeUnrTableUses.

(* Keys and mapped values that hold no table: the copy asks one need after the
   other what the library asks at once, the end frees nothing, and a row is
   made from the arguments of a call. *)
Print Assumptions NativeUnrTableValues.serve_each.
Print Assumptions NativeUnrTableValues.duplicate_whole.
Print Assumptions NativeUnrTableValues.copy_whole.
Print Assumptions NativeUnrTableValues.whole_inert.
Print Assumptions NativeUnrTableValues.into_value.
Print Assumptions NativeUnrTableValues.into_object.
Print Assumptions NativeUnrTableValues.into_moved.
Print Assumptions NativeUnrTableValues.row_made.

(* The six tables: their types in the parsed text, the premises of the
   contracts on their rows, the one premise that is false of values_, and the
   copy of an Expression. *)
Print Assumptions NativeUnrTableStored.member_tables.
Print Assumptions NativeUnrTableStored.terms_inert.
Print Assumptions NativeUnrTableStored.ranges_inert.
Print Assumptions NativeUnrTableStored.variables_inert.
Print Assumptions NativeUnrTableStored.divisions_inert.
Print Assumptions NativeUnrTableStored.terms_plain.
Print Assumptions NativeUnrTableStored.terms_indexed.
Print Assumptions NativeUnrTableStored.ranges_indexed.
Print Assumptions NativeUnrTableStored.indexed_kinded.
Print Assumptions NativeUnrTableStored.indexed_rise.
Print Assumptions NativeUnrTableStored.indexed_depth.
Print Assumptions NativeUnrTableStored.compared_depth.
Print Assumptions NativeUnrTableStored.value_row_owns.
Print Assumptions NativeUnrTableStored.expression_copied.

(* The ends of the tables. *)
Print Assumptions NativeUnrTableEnds.table_end.
Print Assumptions NativeUnrTableEnds.expression_end.
Print Assumptions NativeUnrTableEnds.owned_empty.
Print Assumptions NativeUnrTableEnds.owned_over.
Print Assumptions NativeUnrTableEnds.owned_put.
Print Assumptions NativeUnrTableEnds.values_end.

(* The calls under std::less, each from the text to its end. *)
Print Assumptions NativeUnrTableSites.simple_index.
Print Assumptions NativeUnrTableSites.simple_wide.
Print Assumptions NativeUnrTableSites.simple_range.
Print Assumptions NativeUnrTableSites.put_holds.
Print Assumptions NativeUnrTableSites.emplace_value.
Print Assumptions NativeUnrTableSites.emplace_object.
Print Assumptions NativeUnrTableSites.try_emplace_value.
Print Assumptions NativeUnrTableSites.try_emplace_pair.
Print Assumptions NativeUnrTableSites.subscript_blank.
Print Assumptions NativeUnrTableSites.find_natural.
Print Assumptions NativeUnrTableSites.erase_natural.

(* The rows of the tables that TypedTermOrder sorts. *)
Print Assumptions NativeUnrTableParked.variables_parked.
Print Assumptions NativeUnrTableParked.divisions_parked.
Print Assumptions NativeUnrTableParked.expression_object.
Print Assumptions NativeUnrTableParked.values_row.
Print Assumptions NativeUnrTableParked.values_parked.

(* The walk of the text as a search of the library, and a platform for it. *)
Print Assumptions NativeUnrTableSearch.arrives_reaches.
Print Assumptions NativeUnrTableSearch.named_spelled.
Print Assumptions NativeUnrTableSearch.named_silent.
Print Assumptions NativeUnrTableSearch.directed_asks.
Print Assumptions NativeUnrTableSearch.directed_ends.
Print Assumptions NativeUnrTableSearch.directed_hears.
Print Assumptions NativeUnrTableSearch.directed_fails.
Print Assumptions NativeUnrTableSearch.sought_hears.
Print Assumptions NativeUnrTableSearch.sought_fails.
Print Assumptions NativeUnrTableSearch.again_settles.
Print Assumptions NativeUnrTableSearch.search_named.
Print Assumptions NativeUnrTableSearch.descent_walks.
Print Assumptions NativeUnrTableSearch.refused_walks.
Print Assumptions NativeUnrTableSearch.find_row_hears.
Print Assumptions NativeUnrTableSearch.find_row_fails.

(* The library's operations as source_host runs them. *)
Print Assumptions NativeUnrTableAgreement.map_written.
Print Assumptions NativeUnrTableAgreement.handed_reads.
Print Assumptions NativeUnrTableAgreement.find_arrives.
Print Assumptions NativeUnrTableAgreement.emplace_arrives.
Print Assumptions NativeUnrTableAgreement.subscript_arrives.
Print Assumptions NativeUnrTableAgreement.erase_arrives.
Print Assumptions NativeUnrTableAgreement.empty_arrives.
Print Assumptions NativeUnrTableAgreement.begin_arrives.
Print Assumptions NativeUnrTableAgreement.end_arrives.
Print Assumptions NativeUnrTableAgreement.elements_arrives.
Print Assumptions NativeUnrTableAgreement.equality_arrives.
Print Assumptions NativeUnrTableAgreement.pointee_arrives.
Print Assumptions NativeUnrTableCompared.compared_find_arrives.
Print Assumptions NativeUnrTableCompared.compared_find_throws.
Print Assumptions NativeUnrTableCompared.compared_put_arrives.
Print Assumptions NativeUnrTableCompared.compared_put_throws.
Print Assumptions NativeUnrTableCompared.library_rest_arrives.

(* The uses of the kernel on both sides: under std::less and reading, .. *)
Print Assumptions NativeUnrTableAgreement.wide_coerces.
Print Assumptions NativeUnrTableAgreement.range_coerces.
Print Assumptions NativeUnrTableAgreement.bounds_coerce.
Print Assumptions NativeUnrTableAgreement.ranked_rows.
Print Assumptions NativeUnrTableAgreement.emplace_value_agrees.
Print Assumptions NativeUnrTableAgreement.emplace_object_agrees.
Print Assumptions NativeUnrTableAgreement.try_emplace_value_agrees.
Print Assumptions NativeUnrTableAgreement.try_emplace_pair_agrees.
Print Assumptions NativeUnrTableAgreement.subscript_agrees.
Print Assumptions NativeUnrTableAgreement.find_agrees.
Print Assumptions NativeUnrTableAgreement.erase_agrees.
Print Assumptions NativeUnrTableAgreement.empty_agrees.
Print Assumptions NativeUnrTableAgreement.begin_agrees.
Print Assumptions NativeUnrTableAgreement.end_agrees.
Print Assumptions NativeUnrTableAgreement.equal_agrees.
Print Assumptions NativeUnrTableAgreement.deref_agrees.
Print Assumptions NativeUnrTableAgreement.next_agrees.
Print Assumptions NativeUnrTableAgreement.range_agrees.
Print Assumptions NativeUnrTableAgreement.mapped_write_agrees.

(* .. and under an order of the program. *)
Print Assumptions NativeUnrTableCompared.heard_somewhere.
Print Assumptions NativeUnrTableCompared.compared_find_agrees.
Print Assumptions NativeUnrTableCompared.compared_put_follows.
Print Assumptions NativeUnrTableCompared.compared_put_fails.
Print Assumptions NativeUnrTableCompared.shown_ranked.
Print Assumptions NativeUnrTableCompared.shown_reads.
Print Assumptions NativeUnrTableCompared.values_kept_empty.
Print Assumptions NativeUnrTableCompared.values_kept_over.
Print Assumptions NativeUnrTableCompared.variables_put_agrees.
Print Assumptions NativeUnrTableCompared.divisions_put_agrees.
Print Assumptions NativeUnrTableCompared.expression_copy_agrees.
Print Assumptions NativeUnrTableCompared.values_put_timed NativeUnrTableCompared.values_put_agrees.

(* What the text of the kernel does with its tables. *)
Print Assumptions NativeUnrTableUses.text_complete.
Print Assumptions NativeUnrTableUses.tables_typed.
Print Assumptions NativeUnrTableUses.maps_apart.
Print Assumptions NativeUnrTableUses.tables_used.
Print Assumptions NativeUnrTableUses.uses_counted.
Print Assumptions NativeUnrTableUses.calls_agree.
Print Assumptions NativeUnrTableUses.erase_unread.
Print Assumptions NativeUnrTableUses.changed_objects.
Print Assumptions NativeUnrTableUses.holders_closed.
Print Assumptions NativeUnrTableUses.holders_taken.
Print Assumptions NativeUnrTableUses.elements_plain.
Print Assumptions NativeUnrTableUses.builder_local.
Print Assumptions NativeUnrTableUses.owners_plain.
Print Assumptions NativeUnrTableUses.classes_hidden.
Print Assumptions NativeUnrTableUses.iterators_used.
Print Assumptions NativeUnrTableUses.order_closed.
Print Assumptions NativeUnrTableUses.order_called.
Print Assumptions NativeUnrTableUses.order_writes.
Print Assumptions NativeUnrTableUses.order_plain.
