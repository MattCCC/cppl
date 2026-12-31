From CppL Require NativeUnrBoxProjection NativeUnrPublishedHeap.
Print Assumptions NativeUnrBoxProjection.field
  NativeUnrBoxProjection.element
  NativeUnrBoxProjection.table_entry
  NativeUnrBoxProjection.nested
  NativeUnrBoxProjection.physical
  NativeUnrBoxProjection.copy_then_assign
  NativeUnrBoxProjection.after_conversion.
Print Assumptions NativeUnrPublishedHeap.assignment
  NativeUnrPublishedHeap.retirement
  NativeUnrPublishedHeap.member_back
  NativeUnrPublishedHeap.member_step
  NativeUnrPublishedHeap.carried
  NativeUnrPublishedHeap.last_store
  NativeUnrPublishedHeap.visible_client
  NativeUnrPublishedHeap.exit_blocks
  NativeUnrPublishedHeap.caller_exit
  NativeUnrPublishedHeap.returned_blocks
  NativeUnrPublishedHeap.checked_blocks
  NativeUnrPublishedHeap.publication_heap
  NativeUnrPublishedHeap.different_roots
  NativeUnrPublishedHeap.defined_context.
From CppL Require NativeUnrInputBoxes.
Print Assumptions NativeUnrInputBoxes.direct
  NativeUnrInputBoxes.many
  NativeUnrInputBoxes.vector
  NativeUnrInputBoxes.label
  NativeUnrInputBoxes.record_fields
  NativeUnrInputBoxes.variant
  NativeUnrInputBoxes.optional
  NativeUnrInputBoxes.proposition_input
  NativeUnrInputBoxes.certificate_input
  NativeUnrInputBoxes.facts
  NativeUnrInputBoxes.evidence_input
  NativeUnrInputBoxes.reads
  NativeUnrInputBoxes.from_image.
