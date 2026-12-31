(* A range field can be absent, malformed, duplicated or moved from.
   The invariant only excludes a span as its immediate value. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxOperands NativeCxxLogic NativeCxxHeapLogic
  NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelProjectionApart
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferReview NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferRoots
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferStored
  NativeUnrBufferTransfers NativeUnrBufferElementLink NativeUnrBufferStoreSites
  NativeUnrBufferStructural NativeUnrBufferClosures.
From CppL Require NativeUnrRun NativeUnrBufferTags NativeUnrContexts NativeKernelDefine NativeCxxUnits NativeCxxUnitRules.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Definition no_span v := match v with VSpan _ _ _ => false | _ => true end.
Definition range_slot f v := range_field f = true -> no_span v = true.
Definition range_node := slots range_slot.
Definition range_value := O.every range_node.

Definition range_decl (d : sym * rty * option value) :=
  if range_field (fst (fst d)) then
    match snd (fst d), snd d with
    | RVec _, None | RMap _ _ _, None => true
    | _, _ => false
    end
  else true.

Lemma named_ranges :
  forallb (fun row => forallb range_decl (snd row)) kernel_layouts = true.
Proof. vm_compute. reflexivity. Qed.

Theorem layout_ranges : forall c fs, kernel_layout c = Some fs ->
  Forall (fun fld => forall v, may_build kernel_layout (snd (fst fld)) (snd fld) v ->
    range_slot (fst (fst fld)) v) fs.
Proof.
  intros c fs Get. unfold kernel_layout in Get. apply lookup_in in Get.
  pose proof (proj1 (forallb_forall _ _) named_ranges _ Get) as All.
  apply Forall_forall. intros [[f t] d] Here v From Field.
  pose proof (proj1 (forallb_forall _ _) All _ Here) as Decl.
  cbn [fst snd] in From,Field. unfold range_decl in Decl. cbn [snd fst] in Decl.
  rewrite Field in Decl.
  destruct t, d; try discriminate Decl.
  all: destruct From as [Eq|[[[|n] Eq]|[[[|n] Eq]|([|n] & x & Eq)]]]; try discriminate Eq;
    try now injection Eq as <-.
  all: pose proof (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ Eq 0) as Test;
    destruct v; first [reflexivity|discriminate Test].
Qed.

Lemma move_range : forall f v, range_slot f v -> range_slot f (moved_from v).
Proof.
  intros f v Good Field. specialize (Good Field). destruct v; try discriminate Good; try reflexivity.
  cbn [moved_from]. destruct (Pos.eqb _ _); reflexivity.
Qed.

Lemma pair_slots : forall v, range_slot s_first v /\ range_slot s_second v.
Proof. intros. split; intro H; discriminate H. Qed.

Lemma pair_range : forall x y, range_node (VPair x y).
Proof. intros. constructor; [apply pair_slots|constructor; [apply pair_slots|constructor]]. Qed.

Lemma range_get : forall c fs f v, range_node (VObj c fs) ->
  field_get f fs = Some v -> range_slot f v.
Proof.
  intros c fs f v. induction fs as [|[key x] fs IH]; intros Shape Get; [discriminate|].
  apply Forall_cons_iff in Shape as [Head Tail]. cbn [field_get] in Get.
  destruct (Pos.eqb_spec f key); [subst key; now injection Get as <-|exact (IH Tail Get)].
Qed.

Lemma no_links_range : forall v, O.every (fun x => ~ is_link x) v -> range_value v.
Proof.
  intros v Plain x Here. destruct x; try exact I. apply Forall_forall.
  intros [f y] InY Flag. destruct y; try reflexivity. exfalso.
  refine (Plain (VSpan p first count) (inside_nodes _ _ Here _ _) I).
  right. apply in_flat_map. exists (f,VSpan p first count). split; [exact InY|now left].
Qed.

Local Opaque conversion_depth.

Local Ltac scalar_incompatible v Co :=
  solve [destruct v; cbn [adapt] in Co; try discriminate Co;
    destruct (Pos.eqb _ _) in Co; discriminate Co].

Lemma span_change : forall v b w, changed v b w -> no_span v = true -> no_span w = true.
Proof.
  intros * Change Good. destruct Change as [layout old v w Co| |old Small| | |]; try reflexivity.
  - destruct w; try reflexivity.
    destruct old; try discriminate Good; try discriminate Co; try scalar_incompatible v Co.
    + destruct (adapted_object _ _ _ _ _ Co) as [fs Eq]. discriminate.
    + destruct (converted_container _ _ _ _ Co) as [_ Impossible]. contradiction.
    + change (coerce layout conversion_depth (ROpt t) v = Some (VSpan p first count)) in Co.
      generalize dependent conversion_depth. intros [|n] E; [discriminate|].
      pose proof (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ E 0); discriminate.
    + change (coerce layout conversion_depth (RExp t e) v = Some (VSpan p first count)) in Co.
      generalize dependent conversion_depth. intros [|n] E; [discriminate|].
      pose proof (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ E 0); discriminate.
  - destruct old; try discriminate Good; try reflexivity.
    cbn [moved_from]. destruct (Pos.eqb _ _); reflexivity.
Qed.

(* A direct write either preserves non-spans at the edited leaf, or is
   elsewhere. The previous value is needed only for a matching leaf. *)
Definition range_leaf route w v :=
  forall pre f x, route = pre ++ [PField f] -> path_get route v = Some x ->
    range_slot f x -> range_slot f w.

Lemma range_replace : forall c fs f w gs, field_set f w fs = Some gs ->
  range_node (VObj c fs) -> range_slot f w -> range_node (VObj c gs).
Proof.
  intros c fs f w. induction fs as [|[key y] fs IH]; intros gs Put R Slot; [discriminate|].
  apply Forall_cons_iff in R as [Head Tail]. cbn [field_set] in Put.
  destruct (Pos.eqb_spec f key).
  - subst key. injection Put as <-. constructor; assumption.
  - destruct (field_set _ _ _) as [hs|] eqn:SetAt; [|discriminate].
    injection Put as <-. constructor; [exact Head|exact (IH _ eq_refl Tail Slot)].
Qed.

Lemma range_step : forall st w v u, step_set st w v = Some u ->
  range_value v -> range_value w -> (forall f, st = PField f -> range_slot f w) ->
  range_value u.
Proof.
  intros * Put V W Leaf x Here.
  destruct (proj2 (O.step_set_nodes _ _ _ _ Put) x Here) as [<-|Both].
  2: { apply in_app_or in Both as [H|H]; [exact (W _ H)|exact (V _ H)]. }
  destruct st,v; try discriminate Put.
  - cbn [step_set] in Put. destruct (field_set _ _ _) as [gs|] eqn:SetAt; [|discriminate].
    injection Put as <-. exact (range_replace _ _ _ _ _ SetAt (V _ (O.nodes_self _)) (Leaf f eq_refl)).
  - cbn [step_set] in Put. destruct (Nat.eqb _ _); [now injection Put as <-|discriminate].
  - cbn [step_set] in Put. destruct (list_set _ _ _); [now injection Put as <-|discriminate].
  - destruct o; [now injection Put as <-|discriminate].
  - destruct good; [now injection Put as <-|discriminate].
  - destruct good; [discriminate|now injection Put as <-].
  - destruct o; [now injection Put as <-|discriminate].
  - apply row_replacement in Put as (? & ? & ? & ? & ? & ? & _ & -> & _). exact I.
Qed.

Lemma range_write : forall route w v u, path_set route w v = Some u ->
  range_value v -> range_value w -> range_leaf route w v -> range_value u.
Proof.
  induction route as [|st tail IH]; intros w v u Put V W Leaf.
  - now injection Put as <-.
  - apply path_write_parts in Put as (x & y & Get & SetAt & Put).
    refine (range_step _ _ _ _ Put V (IH _ _ _ SetAt _ W _) _).
    + exact (O.every_step_get _ pair_range _ _ _ Get V).
    + intros pre f z Eq Read. apply (Leaf (st::pre) f z); [now rewrite Eq|].
      cbn [path_get]. now rewrite Get.
    + intros f ->. destruct tail as [|h tail].
      * injection SetAt as <-. refine (Leaf [] f x eq_refl _ _).
        -- cbn [path_get]. now rewrite Get.
        -- destruct v; try discriminate Get. exact (range_get _ _ _ _ (V _ (O.nodes_self _)) Get).
      * apply path_write_parts in SetAt as (a & b & _ & _ & SetAt).
        pose proof (proj1 (O.step_set_nodes _ _ _ _ SetAt)) as Kind.
        intro. destruct y; first [reflexivity|exact (match Kind with end)].
Qed.

Lemma range_written : forall route w, range_value w -> range_value (path_written route w).
Proof.
  intros route w Good. destruct route as [|st tail] using rev_ind; [exact Good|].
  rewrite leaf_written. destruct st; try exact Good. destruct w; try exact Good.
  destruct fields as [|[f a] [|[g b] [|extra fs]]]; try exact Good.
  intros x [<-|Here]; [apply pair_range|]. exact (Good x (or_intror Here)).
Qed.

Theorem range_overlap : forall route w v u, path_set route w v = Some u ->
  range_value w -> range_leaf route w v -> forall q y, path_get q u = Some y ->
    (forall x, path_get q v = Some x -> range_value x) -> range_value y.
Proof.
  intros * Put Good Leaf q y Get Old.
  destruct (divergent route q) eqn:D.
  { rewrite (path_write_frame _ _ _ _ Put _ D) in Get. exact (Old _ Get). }
  destruct (NativeUnrContexts.one_within _ _ D) as [[rest Sub]|[rest Sub]].
  - rewrite Sub, (descendant_observation _ _ _ _ rest Put) in Get.
    exact (O.every_path_get _ pair_range _ _ _ Get (range_written route w Good)).
  - rewrite Sub, NativeKernelDefine.path_set_app in Put.
    destruct (path_get q v) as [x|] eqn:Read; [|discriminate].
    destruct (path_set rest w x) as [z|] eqn:At; [|discriminate].
    rewrite (path_readback _ _ _ _ Put) in Get. injection Get as <-.
    apply range_written. refine (range_write _ _ _ _ At (Old _ eq_refl) Good _).
    intros pre f t Eq Seen. apply (Leaf (q ++ pre) f t).
    + rewrite Sub,Eq. apply app_assoc.
    + rewrite Sub, NativeCxxLogic.path_get_app, Read. exact Seen.
Qed.

Definition range_heap i M :=
  NativeUnrBufferTags.tagged_with (fun _ c => range_value (contents c))
    (Nat.leb (next (store_at i))) M /\
  on_inputs i (fun _ => range_value) M.

Lemma range_entry : forall i, checking i -> owed i -> range_heap i (memory (store_at i)).
Proof.
  intros * Check Ow. split.
  - intros a c InM New. apply Nat.leb_le in New. exfalso.
    exact (proj1 (Nat.lt_nge _ _) (checking_below _ Check Ow a (in_map fst _ _ InM)) New).
  - intros p v Under Read. apply no_links_range. intros x Here Alias.
    exact (absent_fetch _ Alias i _ (absent_entry x Alias i Check Ow) p v
      (or_intror Under) Read Here).
Qed.

Lemma range_fetch : forall i M p v, range_heap i M -> visible i p ->
  fetch M p = Some v -> range_value v.
Proof.
  intros * [Fresh Args] [New|Under] Read; [|exact (Args _ _ Under Read)].
  unfold fetch in Read. destruct (lookup _ M) as [c|] eqn:Found; [|discriminate].
  destruct (current p c); [|discriminate].
  exact (O.every_path_get _ pair_range _ _ _ Read
    (Fresh _ _ (O.lookup_in _ _ _ Found) (proj2 (Nat.leb_le _ _) New))).
Qed.

Lemma range_assignment : forall i M b p w N,
  range_heap i M -> assign b M p w = Some N -> range_value w ->
  (forall c, lookup (root p) M = Some c -> range_leaf (NativeCxxValue.path p) w (contents c)) ->
  range_heap i N.
Proof.
  intros * [New Args] Put A Leaf. split.
  2: { refine (inputs_written_from _ _ _ _ _ _ _ Args Put _).
       intros * Found Write. exact (range_overlap _ _ _ _ Write A (Leaf _ Found)). }
  unfold assign in Put.
  destruct (lookup _ M) as [cl|] eqn:Found; [|discriminate].
  destruct (current _ _); [|discriminate].
  destruct (path_set _ _ _) as [u|] eqn:Write; [|discriminate]. injection Put as <-.
  intros a c Here Fresh.
  destruct (update_member _ _ _ _ Here) as [Eq|Old]; [|exact (New _ _ Old Fresh)].
  injection Eq as <- <-.
  exact (range_write _ _ _ _ Write (New _ _ (O.lookup_in _ _ _ Found) Fresh) A (Leaf _ eq_refl)).
Qed.

Lemma field_edge : forall p pre f,
  NativeCxxValue.path p = pre ++ [PField f] -> range_field f = true ->
  ~ subscript_place p.
Proof.
  intros * Route Field (before & last & Eq & Last). rewrite Route in Eq.
  apply app_inj_tail in Eq as [_ <-]. destruct Last as [[j Eq]|Eq]; [discriminate|].
  injection Eq as ->. discriminate Field.
Qed.

Lemma field_leaf : forall s b p w k, store_effect unobserved s b p w k ->
  forall c, lookup (root p) (memory s) = Some c -> range_leaf (NativeCxxValue.path p) w (contents c).
Proof.
  intros * Site c Look pre f x Route Read Slot Field.
  destruct Site as [[_ C]|[[_ [(q & g & -> & Key & _) _]]|[(v & Get & Ch)|[Index _]]]].
  - destruct w; first [reflexivity|contradiction].
  - cbn [NativeCxxValue.member NativeCxxValue.path] in Route.
    apply app_inj_tail in Route as [_ Eq]. injection Eq as ->. congruence.
  - unfold fetch in Get. rewrite Look in Get. destruct (current _ _); [|discriminate].
    rewrite Read in Get. injection Get as <-. exact (span_change _ _ _ Ch (Slot Field)).
  - exact (False_rect _ (field_edge p pre f Route Field Index)).
Qed.

Lemma range_progress : forall i G sigma x E pick ev y, checking i -> owed i ->
  led i G (sigma,x) -> holds_memory (range_heap i) x ->
  supplied_at (fun _ => range_value) (fun _ _ _ => False) x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> holds_memory (range_heap i) y.
Proof.
  intros * Check Ow Run. refine (preserve_supplied _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Run).
  - intros * _ _ [].
  - intros * Bound [New Args] A. split.
    + intros a c [Eq|Old] Fresh; [injection Eq as <- <-; exact A|exact (New _ _ Old Fresh)].
    + exact (inputs_begin _ _ _ _ Check Ow Bound Args).
  - intros * Bound [New Args] Drop. split.
    + exact (NativeUnrBufferTags.preserve_release _ _ _ _ _ New Drop).
    + exact (inputs_release _ _ _ _ _ Check Ow Bound Args Drop).
Qed.

Theorem preserve_ranges : forall i G sigma x E pick ev y, checking i -> owed i ->
  led i G (sigma,x) -> holds_memory (range_heap i) x ->
  supplied_at (fun _ => range_value) (fun _ _ => range_value) x ->
  NativeUnrMachine.step E enter open pick x = Some (ev,y) -> holds_memory (range_heap i) y.
Proof.
  intros * Check Ow Run Heap Add One.
  destruct x as [c K s| |]; [destruct c| |];
    try exact (range_progress _ _ _ _ _ _ _ _ Check Ow Run Heap Add One).
  cbn [NativeUnrMachine.step perform] in One.
  destruct (assign _ _ _ _) as [M|] eqn:SetAt in One; injection One as _ <-; [|exact I].
  exact (range_assignment _ _ _ _ _ _ Heap SetAt (Add _ SetAt)
    (field_leaf _ _ _ _ _ (classified_store _ _ _ _ _ _ _ (frames_along _ _ _ Ow Run)))).
Qed.
