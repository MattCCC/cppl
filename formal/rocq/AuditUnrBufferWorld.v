From CppL Require NativeUnrBufferVisible NativeUnrBufferPreceding NativeUnrBufferWorld.
Print Assumptions NativeUnrBufferVisible.valid_pair
  NativeUnrBufferVisible.valid_get
  NativeUnrBufferVisible.inside_nodes
  NativeUnrBufferVisible.valid_incoming
  NativeUnrBufferVisible.points_set
  NativeUnrBufferVisible.valid_update
  NativeUnrBufferVisible.valid_write
  NativeUnrBufferVisible.valid_projected
  NativeUnrBufferVisible.visible_overlap
  NativeUnrBufferVisible.argument_low
  NativeUnrBufferVisible.heap_entry
  NativeUnrBufferVisible.visible_fetch
  NativeUnrBufferVisible.visible_count
  NativeUnrBufferVisible.update_member
  NativeUnrBufferVisible.heap_assignment
  NativeUnrBufferVisible.heap_begin
  NativeUnrBufferVisible.heap_release.
Print Assumptions NativeUnrBufferPreceding.tracked
  NativeUnrBufferPreceding.no_observation
  NativeUnrBufferPreceding.loaded_here
  NativeUnrBufferPreceding.preceding_step
  NativeUnrBufferPreceding.reserve_last.
Print Assumptions NativeUnrBufferWorld.sound_step
  NativeUnrBufferWorld.scoped_entry
  NativeUnrBufferWorld.later_step
  NativeUnrBufferWorld.valid_later
  NativeUnrBufferWorld.heap_later
  NativeUnrBufferWorld.local_step
  NativeUnrBufferWorld.advancing
  NativeUnrBufferWorld.heap_prefix
  NativeUnrBufferWorld.loads_suffice
  NativeUnrBufferWorld.clients_on_heap
  NativeUnrBufferWorld.stays_from_heap
  NativeUnrBufferWorld.after_heap.
