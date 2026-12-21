(* The same header sites, initial words and live blocks determine
   both projections. A failed push does not add a binder to the scope
   that can be popped. *)
From Stdlib Require Import List Arith.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeKernelTrees NativeKernelEncoding
  NativeKernelChecker NativeKernelFrameBufferContext NativeKernelFrameBufferSteps
  NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent NativeKernelFrameBufferReturn
  NativeKernelFrameBufferCheck NativeKernelFrameBufferStart NativeKernelFrameBufferNested
  NativeKernelFrameBufferReuse NativeKernelPublicTrace NativeKernelPublicFrames
  NativeKernelValidationSpace NativeKernelBufferStacks NativeKernelStackBacking
  NativeKernelStackImage NativeKernelStackFill NativeKernelStackReturn NativeKernelStackReload
  NativeKernelStackReused NativeKernelStackCheckpoint NativeKernelImageStorage
  NativeKernelPublicationSpace NativeKernelPublicationContainers.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque source_layers checker_layers pops project_stacks enc_of_prop.

Definition reserved E M G cap bs :=
  placed E M G [] cap 0 bs /\
  forall extra, scan_blocks (extra ++ bs) = true -> placed E M G [] cap 0 (extra ++ bs).

Lemma reserve_prefix : forall E s u l h G cap bs,
  stack_checkpoint E s u l h G [] cap 0 -> disjoint bs ->
  reserved E (memory s) G cap bs.
Proof.
  intros * Both Good. split;[exact (place_checkpoint _ _ _ _ _ _ _ _ _ _ Both Good)|].
  intros extra Checked. exact (place_checkpoint _ _ _ _ _ _ _ _ _ _ Both (proj1 (scan_exact _) Checked)).
Qed.

Definition retained E M s cap ts bs :=
  let G := scope_after ts [] in
  same_backing M (memory s) /\ reserved E (memory s) G cap bs /\
  (forall m old new,
    installed E M [] [] cap 0 bs m old ->
    installed E (memory s) G [] cap 0 bs m new ->
    stable_image (first_header bs) old new) /\
  wp (pops (pop_source E) (length ts))
    (fun t _ => same_backing M (memory t) /\
      identical_projection E (State M 5) t [] [] cap 0)
    (fun _ _ => False) s.

Lemma retain_scope : forall E M s u l h cap ts bs,
  same_backing M (memory s) -> stack_checkpoint E s u l h (scope_after ts []) [] cap 0 ->
  disjoint bs -> retained E M s cap ts bs.
Proof.
  intros * Kept Both Good. split;[exact Kept|].
  split;[exact (reserve_prefix _ _ _ _ _ _ _ _ Both Good)|]. split.
  - intros m old new First Second.
    destruct (projection_stable E M (memory s) [] (scope_after ts []) [] cap 0
      (first_header bs) (second_header bs) bs m old Kept (proj1 First)) as [im [Eq Stable]].
    rewrite (proj1 Second) in Eq. injection Eq as <-. exact Stable.
  - eapply wp_mono;[exact (scope_pops E s u l h ts [] [] cap 0 (proj1 Both))| |].
    + intros t z Pop. pose proof (backing_chain _ _ _ Kept Pop) as Same.
      split;[exact Same|exact (projection_again E (State M 5) t [] [] cap 0 Same)].
    + intros t ex Bad. exact Bad.
Qed.

Definition buffered E l h q V ts Q bs :=
  let P := quantified ts Q in
  let cap := binder_peak (native_of_prop P) in
  let M := spare_heap cap P in
  reserved E M [] cap bs /\
  wp (source_layers E ts (input_slot 4))
    (fun s _ =>
      retained E M s cap ts bs /\
      exists es, layer_events E 0 cap (length ts) 5 (next s) es /\
        reused E (prefix_schedule (S h) es) (S h) 0 cap (length ts) es /\
        wp (checker_layers E (prefix_schedule (S h) es) l ts q)
          (fun u _ => stack_checkpoint E s u l h (scope_after ts []) [] cap 0)
          (fun _ _ => False) (State V (S h)))
    (fun s x =>
      exists prefix T rest es, ts = prefix ++ T :: rest /\
        retained E M s cap prefix bs /\
        layer_events E 0 cap (S (length prefix)) 5 (next s) es /\
        reused E (prefix_schedule (S h) es) (S h) 0 cap (S (length prefix)) es /\
        wp (checker_layers E (prefix_schedule (S h) es) l ts q)
          (fun _ _ => False) (fun u y => same_allocation (Some x) (Some y) /\
            stack_checkpoint E s u l h (scope_after prefix []) [] cap 0)
          (State V (S h)))
    (State M 5).

Theorem buffer_execution : forall E ds L ctx q k lim ts Q e N l g h bs,
  inputs_live E ds L ctx q k lim (quantified ts Q) (introductions ts e) N l g h ->
  every ty_fits ts -> length ts <= binder_peak (native_of_prop (quantified ts Q)) ->
  physical_reuse E ds L ctx l h q k lim (evidence_frame N l g h 0) ts Q e ->
  disjoint bs -> buffered E l h q (evidence_frame N l g h 0) ts Q bs.
Proof.
  intros E ds L ctx q k lim ts Q e N l g h bs
    (_ & [Left Right] & _ & Read & _ & Live) Fits Size Run Good.
  set (P := quantified ts Q) in *. set (cap := binder_peak (native_of_prop P)) in *.
  destruct (spare_object cap P) as [Obj Parent].
  pose proof (fill_backing E l h ts [] 0 Q Fits [] cap (spare_heap cap P) 5
    (evidence_frame N l g h 0) (S h) (input_slot 4) q Size
    (spare_below cap P) Live Obj Left Right Parent Read) as Fill.
  split;[exact (reserve_prefix _ _ _ _ _ _ _ _ (checkpoint_live _ _ _ _ _ _ _ _ _ Live) Good)|].
  unfold physical_reuse in Run.
  eapply wp_mono;[exact (paired_posts _ _ _ _ _ _ _ Run Fill)| |].
  - intros s r [[_ (es & Events & Reuse & Check)] Kept].
    split;[|exists es; exact (conj Events (conj Reuse Check))].
    destruct Check as [[u z|u y| |] [End Both]];try contradiction.
    exact (retain_scope E _ s u l h cap ts bs Kept Both Good).
  - intros s x [[_ (prefix & T & rest & es & Eq & Events & Reuse & Check)] Kept].
    exists prefix,T,rest,es. split;[exact Eq|]. split;[|exact (conj Events (conj Reuse Check))].
    destruct Check as [[u z|u y| |] [End Both]];try contradiction.
    exact (retain_scope E _ s u l h cap prefix bs Kept (proj2 Both) Good).
Qed.
