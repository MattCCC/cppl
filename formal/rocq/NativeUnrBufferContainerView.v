(* The object storing a by-value container cannot become a span by
   changing one of its elements. Allow all three container tags and
   changes of generation during the lifetime of the cell. *)
From Stdlib Require Import List Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxHeapLogic NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeKernelSelectorReplacement NativeKernelPathReplacement
  NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferWorld NativeUnrBufferOrigins NativeUnrBufferDirect NativeUnrBufferCountOrigin
  NativeUnrBufferGeneration NativeUnrBufferRecovery NativeUnrBufferRepairShape
  NativeUnrBufferStoreSites NativeUnrBufferDamage.
From CppL Require NativeUnrBufferEvidence.
Import ListNotations.
Local Open Scope nat_scope.

Lemma changed_container : forall old b w, container_value old ->
  changed old b w -> container_value w.
Proof.
  intros * Tag Op.
  destruct Op as [layout old v w Co|old v Ty|old Small| | |]; try contradiction.
  - destruct old; try contradiction.
    + destruct v; try discriminate Co. injection Co as <-. exact I.
    + exact (proj2 (converted_container _ _ _ _ Co)).
    + destruct v; try discriminate Co. injection Co as <-. exact I.
  - destruct old; try contradiction; discriminate Ty.
  - destruct old; try contradiction; exact I.
Qed.

Lemma inner_container : forall st tail old w u, container_value old ->
  path_set (st::tail) w old = Some u -> container_value u.
Proof.
  intros * Tag SetAt. apply path_write_parts in SetAt as (x & y & Read & _ & Put).
  destruct old; try contradiction; destruct st; try discriminate Read.
  - cbn [step_set] in Put. destruct (list_set _ _ _); [injection Put as <-; exact I|discriminate].
  - apply row_replacement in Put as (? & ? & ? & ? & ? & ? & _ & -> & _). exact I.
Qed.

Definition container_tag v :=
  match v with VVec _ _ | VMap _ _ _ _ | VStr _ => true | _ => false end.

Lemma container_tag_spec : forall v, container_tag v = true <-> container_value v.
Proof. intro v. destruct v; split; first [reflexivity|exact (fun _ => I)|discriminate|contradiction]. Qed.

(* The same cell can acquire a different generation. A structural
   write at its root is still a container write. *)
Theorem container_store : forall i G sigma K s b p w k M,
  owed i -> led i G (sigma,Running (Write b p w k) K s) ->
  assign b (memory s) p w = Some M ->
  qualifies container_tag (fetch (memory s) (at_cell (root p))) = true ->
  qualifies container_tag (fetch M (at_cell (root p))) = true.
Proof.
  intros * Ow Run Put Before. unfold assign in Put.
  destruct (lookup (root p) (memory s)) as [old|] eqn:Read; [|discriminate].
  destruct (current _ _) eqn:Cur; [|discriminate].
  destruct (path_set _ _ _) as [u|] eqn:SetAt; [|discriminate]. injection Put as <-.
  unfold fetch in Before |- *. cbn [root at_cell] in Before |- *.
  rewrite Read in Before. apply container_tag_spec in Before.
  rewrite (lookup_update_same _ _ _ _ Read). change (container_tag u = true).
  apply container_tag_spec.
  destruct (NativeCxxValue.path p) as [|st tail] eqn:Route.
  2: { exact (inner_container _ _ _ _ _ Before SetAt). }
  injection SetAt as <-.
  destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Route) as [[_ Good]|(x & Look & Op)]; [exact Good|].
  unfold fetch in Look. rewrite Read,Cur,Route in Look. injection Look as <-.
  exact (changed_container _ _ _ Before Op).
Qed.

Theorem container_suffix : forall i a start z, checking i -> owed i ->
  prefix_at i start -> a < O.bound (world_at start) -> follows i start z ->
  holds_at (at_cell a) container_tag start = true ->
  holds_at (at_cell a) container_tag z = true.
Proof.
  intros * Check Ow Run Bound Walk Good.
  destruct (holds_at (at_cell a) container_tag z) eqn:Final; [reflexivity|].
  destruct (first_loss _ (advances i) (holds_at (at_cell a) container_tag) _ _ Walk Good Final)
    as (u & v & Prefix & Before & Edge & After & Rest).
  destruct (suffix_later _ _ _ Check Ow (followed_before _ _ _ _ _ Prefix) Run) as [Now Later].
  pose proof (Nat.lt_le_trans _ _ _ Bound (O.later_bound _ _ Later)) as Below.
  destruct (projection_changed i (at_cell a) container_tag _ _ Check Ow Now Below Edge Before After)
    as (G & sigma & b & p & w & k & J & s & M & -> & -> & Root & Put).
  change (root p = a) in Root. subst a.
  rewrite <- After. exact (container_store _ _ _ _ _ _ _ _ _ _ Ow Now Put Before).
Qed.

Theorem allocated_container : forall i z a v h, checking i -> owed i ->
  container_value v -> allocation i z a v h ->
  forall s cl, O.store_of (snd (snd z)) = Some s ->
    lookup a (memory s) = Some cl -> container_value (contents cl).
Proof.
  intros * Check Ow Tag (G & sigma & K & u & BeginAt & <- & Walk).
  pose proof (LedNext i _ _ (reply_at (environment i) 0) (BeginCell v)
    (sigma,Running (h (at_cell (next u))) (Automatic (next u)::K) (born v u)) BeginAt eq_refl) as Start.
  assert (Good : qualifies container_tag (fetch (memory (born v u)) (at_cell (next u))) = true).
  { unfold fetch. cbn [at_cell root memory born lookup]. rewrite Nat.eqb_refl.
    exact (proj2 (container_tag_spec _) Tag). }
  pose proof (container_suffix i (next u)
    (ghosted G (Running (Begin v h) K u),
      (sigma,Running (h (at_cell (next u))) (Automatic (next u)::K) (born v u))) z
    Check Ow Start (Nat.lt_succ_diag_r _) Walk Good) as Kept.
  intros s cl Here Get. unfold holds_at,fetch in Kept. rewrite Here in Kept.
  cbn [root at_cell] in Kept. rewrite Get in Kept. exact (proj1 (container_tag_spec _) Kept).
Qed.
