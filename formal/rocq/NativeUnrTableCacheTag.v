From Stdlib Require Import List Bool Arith Lia ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxOperands NativeCxxHeapLogic NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelProjectionApart
  NativeUnrTarget NativeUnrMachine NativeUnrEntry NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferReview NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferDefinitions
  NativeUnrBufferBindings NativeUnrBufferStatements
  NativeUnrBufferOrigins NativeUnrBufferEmplace NativeUnrBufferUnwind NativeUnrBufferCountOrigin
  NativeUnrBufferGeneration NativeUnrBufferRecovery NativeUnrBufferRepairShape
  NativeUnrBufferStoreSites NativeUnrBufferPlacement NativeUnrBufferClosures.
From CppL Require NativeUnrBufferAgreement.
From CppL Require Import NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrAdaptive NativeUnrKernelMembers NativeUnrBufferMachine NativeUnrBufferDamage NativeUnrBufferDirect
  NativeUnrBufferExchangeView NativeUnrBufferMoveView NativeUnrBufferWorld NativeUnrBufferActive
  NativeUnrTableMachine NativeUnrTableStored NativeUnrTableTree NativeUnrTableAgreement NativeUnrTableRouting NativeUnrTableOrigin.
From CppL Require NativeUnrContexts NativeUnrBufferSource NativeUnrTableTermRegions.
From CppL Require Import NativeUnrTableCacheOrigin.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation field a := (NativeCxxValue.member (at_cell a) F_values_).
Local Abbreviation path := NativeCxxValue.path.
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Definition cache_tag v :=
  match v with
  | VMap (Some o) (RClass x) (RClass y) _ =>
      Pos.eqb o C_TypedTermOrder && Pos.eqb x C_TypedTerm && Pos.eqb y C_Expression
  | VMap _ _ _ _ => false
  | _ => true end.

Lemma typed_value : forall T rows,
  cache_tag (map_value T rows) = true -> T = T_values.
Proof.
  intros [x y o] rows. destruct o as [o|];[|discriminate].
  destruct x;try discriminate. destruct y;try discriminate.
  cbn [map_value i_order i_key i_value cache_tag].
  rewrite !andb_true_iff,!Pos.eqb_eq. intros [[-> ->] ->]. reflexivity.
Qed.

Lemma subobject_tag : forall st tail w v u,
  path_set (st::tail) w v = Some u -> cache_tag v = cache_tag u.
Proof.
  intros * Put. apply path_write_parts in Put as (old & y & Read & Sub & Write).
  destruct st,v;try discriminate Read;try discriminate Write.
  1: { cbn [step_set] in Write. destruct (field_set _ _ _);[injection Write as <-;reflexivity|discriminate]. }
  1: { cbn [step_set] in Write. destruct (Nat.eqb _ _);[injection Write as <-;reflexivity|discriminate]. }
  1: { cbn [step_set] in Write. destruct (list_set _ _ _);[injection Write as <-;reflexivity|discriminate]. }
  1-4: first [destruct o | destruct good];try discriminate Read;injection Write as <-;reflexivity.
  apply row_replacement in Write as (? & ? & ? & ? & ? & ? & _ & -> & _). reflexivity.
Qed.

Lemma tag_write : forall M N b p a w,
  root p = a -> assign b M p w = Some N ->
  qualifies cache_tag (fetch M (field a)) = true ->
  qualifies cache_tag (fetch N (field a)) = false ->
  (path p = [] /\ qualifies cache_tag (path_get [PField F_values_] w) = false) \/
  (path p = [PField F_values_] /\ cache_tag w = false).
Proof.
  intros * Root Put Before After. subst a. unfold fetch in Before,After.
  change (qualifies cache_tag
    (match lookup (root p) M with Some c => path_get [PField F_values_] (contents c)
                                | None => None end) = true) in Before.
  change (qualifies cache_tag
    (match lookup (root p) N with Some c => path_get [PField F_values_] (contents c)
                                | None => None end) = false) in After.
  unfold assign in Put. destruct (lookup (root p) M) as [[g v]|] eqn:Here;[|discriminate].
  destruct (current p _);[|discriminate]. cbn [contents] in Put.
  destruct (path_set _ _ _) as [u|] eqn:At;[|discriminate]. injection Put as <-.
  rewrite (lookup_update_same _ _ _ _ Here) in After.
  cbn [contents] in Before,After.
  assert (Diff : path_get [PField F_values_] u <> path_get [PField F_values_] v) by congruence.
  destruct (NativeUnrContexts.one_within _ _ (different_observation _ _ _ _ _ At Diff))
    as [[tail Route]|[[|st tail] Route]].
  - rewrite Route,(descendant_observation _ _ _ _ _ At) in After.
    destruct (path p) as [|s rest].
    + left. split;[reflexivity|]. rewrite Route. exact After.
    + injection Route as <- Eq. symmetry in Eq. apply app_eq_nil in Eq as [-> ->]. right. now split.
  - rewrite app_nil_r in Route. rewrite <- Route,(path_readback _ _ _ _ At) in After.
    right. split;[exact Route|]. now rewrite Route in After.
  - rewrite Route in At.
    destruct (strict_update _ (st::tail) _ _ _ ltac:(discriminate) At) as (x & y & Read & New & Sub).
    rewrite Read in Before. rewrite New in After. cbn [qualifies] in Before,After.
    rewrite (subobject_tag _ _ _ _ _ Sub) in Before. congruence.
Qed.

Lemma tag_move : forall v, cache_tag v = true -> cache_tag (moved_from v) = true.
Proof.
  destruct v;try reflexivity.
  - cbn [moved_from]. destruct (Pos.eqb _ _);reflexivity.
  - trivial.
Qed.

Lemma prior_tag : forall M p a x tail,
  root p = a -> fetch M p = Some x -> [PField F_values_] = path p ++ tail ->
  qualifies cache_tag (fetch M (field a)) = true ->
  qualifies cache_tag (path_get tail x) = true.
Proof.
  intros * Root Got Path Before. subst a. unfold fetch in Got,Before.
  cbn [root NativeCxxValue.member at_cell] in Before.
  destruct (lookup _ M) as [[g v]|] eqn:Here;[|discriminate].
  destruct (current p _);[|discriminate].
  change (qualifies cache_tag (path_get [PField F_values_] v) = true) in Before.
  cbn [contents] in Got. rewrite Path,path_get_app,Got in Before. exact Before.
Qed.

Lemma preserved_tag : forall old w tail,
  changed old false w -> qualifies cache_tag (path_get tail old) = true ->
  qualifies cache_tag (path_get tail w) = true.
Proof.
  intros * Change Before.
  destruct (nonstructural _ _ Change) as [[Leaf _]|[_ ->]].
  - destruct tail as [|st tail].
    + destruct w;try reflexivity;discriminate.
    + cbn [path_get]. now rewrite (leaf_step _ Leaf).
  - destruct (path_get tail (moved_from old)) eqn:Moved;[|reflexivity].
    destruct (moved_projection _ _ _ Moved) as (x & Got & ->).
    rewrite Got in Before. exact (tag_move _ Before).
Qed.

(* The transient constructor object starts with VMoved in every field.
   The completed Builder, including a nonempty one, carries the typed map. *)
Definition builder_image v :=
  (exists fields : list NativeCxxSyntax.field, v = VObj C_Builder
    (map (fun x => (match intern kernel_names (fld_name x) with
                    | Some s => s | None => 1%positive end,VMoved)) fields)) \/
  (exists pc pl locals fuel vars st vt xt dt rt,
    v = enc_builder pc pl locals fuel vars st vt xt dt rt).

Lemma builder_tag : forall v, builder_image v ->
  qualifies cache_tag (path_get [PField F_values_] v) = true.
Proof.
  intros v [(fields & ->)|(pc & pl & locals & fuel & vars & st & vt & xt & dt & rt & ->)];
    [|reflexivity].
  induction fields as [|f fields IH];[reflexivity|].
  cbn [map field_get path_get step_get]. destruct (Pos.eqb _ _);[reflexivity|exact IH].
Qed.

Definition cache_read a p v :=
  root p = a -> path p = [PField F_values_] -> cache_tag v = true.

Definition watched a := Reading (cache_read a).

Lemma cache_frame_step : forall i a u v, advances i u v ->
  @in_frames (watched a) with_closures (snd (snd u)) ->
  (O.bound (world_at u) <= a \/ holds_at (field a) cache_tag u = true) ->
  @in_frames (watched a) with_closures (snd (snd v)).
Proof.
  intros i a [G [sigma x]] [H [tau y]] [_ (pick & e & Edge)] Fr Good.
  cbn [snd] in Fr, Edge |- *.
  assert (Seen : @reviewed_at with_closures (watched a) x).
  { intros p k K s v Is Get Root Path.
    assert (Read : O.store_of x = Some s /\ O.bound (world_at (G,(sigma,x))) = next s).
    { destruct Is as [-> | ->]; split;reflexivity. }
    destruct Read as [Store Bound].
    unfold fetch in Get. rewrite Root in Get.
    destruct (lookup a (memory s)) as [c|] eqn:Here;[|discriminate].
    destruct Good as [Future|Safe].
    - change (O.bound (world_at (G,(sigma,x))) <= a) in Future. rewrite Bound in Future.
      destruct Is as [-> | ->];destruct Fr as (_ & (_ & _ & Below & _) & _);
        exfalso;exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _
          (Below a (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here))) Future)).
    - unfold holds_at in Safe. cbn [snd] in Safe. rewrite Store in Safe.
      unfold fetch in Safe. cbn [root at_cell NativeCxxValue.member] in Safe. rewrite Here in Safe.
      destruct (current p c);[|discriminate]. rewrite Path in Get.
      change (qualifies cache_tag (path_get [PField F_values_] (contents c)) = true) in Safe.
      rewrite Get in Safe. exact Safe. }
  unfold stepping, pace in Edge.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y']|] eqn:One;[|discriminate].
  injection Edge as _ _ Eq. subst y.
  exact (@in_frames_if (watched a) with_closures _ _ _ _ _ Seen Fr (entry_reviewed _ Fr) One).
Qed.

Lemma future_frames : forall i G d a,
  checking i -> owed i -> led i G d -> O.bound (world_at (G,d)) <= a ->
  @in_frames (watched a) with_closures (snd d).
Proof.
  intros * Check Ow Run. induction Run as [sigma|G d pick e y Run IH Step];intro Bound.
  - eexists. exact (@begun_in with_closures (watched a) startable i Ow (include_all _ _)).
  - assert (Edge : advances i (G,d) (ghosted G (snd d),y)).
    { split;[reflexivity|]. exists pick,e. exact Step. }
    pose proof (suffix_later i _ _ Check Ow (rt_step _ _ _ _ Edge) Run) as [_ Later].
    pose proof (Nat.le_trans _ _ _ (O.later_bound _ _ Later) Bound) as Old.
    exact (cache_frame_step _ _ _ _ Edge (IH Old) (or_introl Old)).
Qed.

Lemma preceding_frames : forall i a u x,
  before_loss i (field a) cache_tag u x ->
  @in_frames (watched a) with_closures (snd (snd u)) ->
  @in_frames (watched a) with_closures (snd (snd x)).
Proof.
  intros * Path. induction Path as [u x [Edge Good]|u|u y x _ IH _ Rest];intro Fr.
  - exact (cache_frame_step _ _ _ _ Edge Fr (or_intror Good)).
  - exact Fr.
  - exact (Rest (IH Fr)).
Qed.

Lemma cache_replacement : forall a K s p w k,
  @in_frames (watched a) with_closures (Running (Write true p w k) K s) ->
  root p = a -> path p = [PField F_values_] -> cache_tag w = false ->
  exists old layout v, fetch (memory s) p = Some old /\ adapt layout old v = Some w.
Proof.
  intros * (_ & _ & fresh & Code & _ & _ & Read & _) Root Path Lost.
  assert (Apart : forall q, path q = [PField F_values_] -> subscript_place q -> False).
  { intros q Full (pre & last & Eq & Which). rewrite Full in Eq.
    change ([] ++ [PField F_values_] = pre ++ [last]) in Eq.
    apply app_inj_tail in Eq as [_ <-]. destruct Which as [[j Eq]|Eq];discriminate. }
  destruct Code as [[Site _]|(q & x & r & Seen & Flag & Index & Ret & _)].
  - remember true as b eqn:Flag in Site.
    destruct Site as [p w TypeOf Tag|p f w Born Key Init|b p old w Seen Op _|q x Seen Index].
    + destruct w;try discriminate Lost. destruct Tag as [rs Same].
      specialize (Same Root Path).
      cbn [cache_tag] in Lost, Same. congruence.
    + discriminate.
    + subst b. pose proof (@store_rest (watched a) _ _ _ Op) as Change.
      inversion Change;subst;try discriminate. exists old. do 2 eexists. split;[exact (Read _ _ Seen)|eassumption].
    + exact (False_rect _ (Apart _ Path (proj1 (Index eq_refl)))).
  - exact (False_rect _ (Apart _ Path (proj1 (Index eq_refl)))).
Qed.

Definition changed_tag (s : state) b p w :=
  (path p = [] /\ b = true /\ qualifies cache_tag (path_get [PField F_values_] w) = false /\
   ~ builder_image w /\ exists old layout v, fetch (memory s) p = Some old /\ adapt layout old v = Some w) \/
  (path p = [PField F_values_] /\ cache_tag w = false /\
   b = true /\ exists old layout v, fetch (memory s) p = Some old /\ adapt layout old v = Some w).

Lemma tag_cause : forall i G sigma K s b p w k a N,
  owed i -> led i G (sigma,Running (Write b p w k) K s) ->
  @in_frames (watched a) with_closures (Running (Write b p w k) K s) ->
  root p = a -> assign b (memory s) p w = Some N ->
  qualifies cache_tag (fetch (memory s) (field a)) = true ->
  qualifies cache_tag (fetch N (field a)) = false -> changed_tag s b p w.
Proof.
  intros * Ow Run Seen Root Put Before After.
  destruct (tag_write _ _ _ _ _ _ Root Put Before After) as [[Whole Lost]|[Path Lost]].
  - left. split;[exact Whole|].
    destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Whole)
      as [[_ Container]|(old & Get & Op)].
    { destruct w;try contradiction;discriminate. }
    destruct b.
    + split;[reflexivity|]. split;[exact Lost|]. split.
      { intro Good. rewrite (builder_tag _ Good) in Lost. discriminate. }
      exists old.
      inversion Op;subst;try discriminate. do 2 eexists. split; eassumption.
    + pose proof (prior_tag _ _ _ _ [PField F_values_] Root Get
        ltac:(now rewrite Whole) Before) as Prev.
      rewrite (preserved_tag _ _ _ Op Prev) in Lost. discriminate.
  - right. split;[exact Path|]. split;[exact Lost|].
    destruct b;[exact (conj eq_refl (cache_replacement _ _ _ _ _ _ Seen Root Path Lost))|].
    destruct (classified_store _ _ _ _ _ _ _ (NativeUnrBufferClosures.frames_along _ _ _ Ow Run))
      as [[Bad _]|[[_ [(q & f & Eq & _ & _ & Init) _]]|[(old & Get & Op)|[(pre & last & Eq & Which) _]]]].
    + discriminate.
    + rewrite Eq in Path. change (path q ++ [PField f] = [] ++ [PField F_values_]) in Path.
      apply app_inj_tail in Path. destruct Path as [_ Same]. injection Same as Same. rewrite (Init Same) in Lost. discriminate.
    + pose proof (prior_tag _ _ _ _ [] Root Get ltac:(now rewrite Path) Before) as Prev.
      pose proof (preserved_tag _ _ _ Op Prev) as Good. change (cache_tag w = true) in Good. congruence.
    + rewrite Path in Eq. destruct pre as [|st tail].
      * injection Eq as <-. destruct Which as [[j Eq]|Eq];discriminate Eq.
      * injection Eq as _ Eq. symmetry in Eq. apply app_eq_nil in Eq as [_ Bad]. discriminate.
Qed.

Lemma interval_allocated : forall i pi sigma K s v k events z G,
  led i G (sigma,Running (Begin v k) K s) ->
  course drawing reply event count (stepping i) pi (sigma,Running (Begin v k) K s) events z ->
  snd z <> Running (Begin v k) K s ->
  exists H, allocation i (H,z) (next s) v k.
Proof.
  intros * Run Walk Diff.
  assert (Steps : forall d fs, course drawing reply event count (stepping i) pi d fs z ->
    forall F, exists H, NativeUnrBufferOrigins.follows i (F,d) (H,z)).
  { clear Walk Diff. intros d fs Path. induction Path as [u|u e y es t One _ IH];intros F.
    - exists F. apply rt_refl.
    - destruct (IH (ghosted F (snd u))) as (H & Tail). exists H.
      refine (rt_trans _ _ _ _ _ _ Tail). apply rt_step. split;[reflexivity|].
      do 2 eexists. exact One. }
  inversion Walk as [|d e y es last One Tail];subst.
  - exact (False_rect _ (Diff eq_refl)).
  - change (Some (BeginCell v,(sigma,Running (k (at_cell (next s)))
      (Automatic (next s)::K) (born v s))) = Some (e,y)) in One.
    injection One as <- <-.
    destruct (Steps _ _ Tail (ghosted G (Running (Begin v k) K s))) as (H & Path).
    exists H,G,sigma,K,s. exact (conj Run (conj eq_refl Path)).
Qed.

Definition malformed i z a fs k :=
  (allocation i z a (VObj C_Builder fs) k /\
   qualifies cache_tag (field_get F_values_ fs) = false /\ ~ builder_image (VObj C_Builder fs)) \/
  exists H sigma b p w h K s N,
    let start := (H,(sigma,Running (Write b p w h) K s)) in
    let finish := (H,(sigma,Running h K (State N (next s)))) in
    allocation i start a (VObj C_Builder fs) k /\ prefix_at i start /\
    root p = a /\ assign b (memory s) p w = Some N /\ changed_tag s b p w /\
    qualifies cache_tag (fetch (memory s) (field a)) = true /\
    advances i start finish /\ NativeUnrBufferOrigins.follows i finish z.

Lemma cache_loss : forall i z a fs k,
  checking i -> owed i -> allocation i z a (VObj C_Builder fs) k ->
  holds_at (field a) cache_tag z = false -> malformed i z a fs k.
Proof.
  intros * Check Ow Born Final.
  destruct (qualifies cache_tag (field_get F_values_ fs)) eqn:Tag;[right|].
  2: { left. split;[exact Born|]. split;[exact Tag|].
       intro Image. pose proof (builder_tag _ Image) as Good.
       cbn [path_get step_get] in Good.
       destruct (field_get F_values_ fs);cbn [qualifies] in *;congruence. }
  destruct Born as (G & sigma & K & s & BeginAt & <- & Walk).
  set (v := VObj C_Builder fs) in *.
  set (u := (ghosted G (Running (Begin v k) K s),
    (sigma,Running (k (at_cell (next s))) (Automatic (next s)::K) (born v s)))) in *.
  assert (Start : prefix_at i u).
  { exact (LedNext i _ _ (reply_at (environment i) 0) (BeginCell v)
      (sigma,Running (k (at_cell (next s))) (Automatic (next s)::K) (born v s)) BeginAt eq_refl). }
  assert (Good : holds_at (field (next s)) cache_tag u = true).
  { change (qualifies cache_tag (fetch (memory (born v s)) (field (next s))) = true).
    unfold fetch. cbn [root NativeCxxValue.member at_cell memory born lookup].
    rewrite Nat.eqb_refl.
    change (qualifies cache_tag (match field_get F_values_ fs with
      | Some x => Some x | None => None end) = true).
    destruct (field_get F_values_ fs);exact Tag. }
  destruct (first_loss _ (advances i) _ _ _ Walk Good Final)
    as (x & y & Prefix & Before & Edge & After & Rest).
  assert (Seen : @in_frames (watched (next s)) with_closures (snd (snd x))).
  { apply (preceding_frames _ _ _ _ Prefix).
    assert (Edge0 : advances i (G,(sigma,Running (Begin v k) K s)) u).
    { split;[reflexivity|]. exists (reply_at (environment i) 0),(BeginCell v). reflexivity. }
    exact (cache_frame_step _ _ _ _ Edge0
      (future_frames _ _ _ _ Check Ow BeginAt (Nat.le_refl (next s))) (or_introl (Nat.le_refl _))). }
  pose proof (followed_before _ _ _ _ _ Prefix) as Earlier.
  destruct (suffix_later _ _ _ Check Ow Earlier Start) as [Now Later].
  pose proof (Nat.lt_le_trans _ _ _ (Nat.lt_succ_diag_r (next s)) (O.later_bound _ _ Later)) as Below.
  destruct (projection_changed i (field (next s)) _ _ _ Check Ow Now Below Edge Before After)
    as (H & tau & b & p & w & h & J & t & M & -> & -> & Root & Put).
  exists H,tau,b,p,w,h,J,t,M. split.
  - exists G,sigma,K,s. exact (conj BeginAt (conj eq_refl Earlier)).
  - exact (conj Now (conj Root (conj Put
      (conj (tag_cause _ _ _ _ _ _ _ _ _ _ _ Ow Now Seen Root Put Before After)
        (conj Before (conj Edge Rest)))))).
Qed.

Definition cache_inputs := forall i, checking i -> owed i -> ready i ->
  forall H tau K state a fs start id args k T,
  let call := Invoke id (RLoc (field a) :: args) k in
  let z := (H,(tau,Running call K state)) in
  NativeUnrTableTermRegions.putting call = true ->
  fetch (memory state) (field a) = Some (map_value T []) ->
  T <> T_values -> malformed i z a fs start -> False.

Theorem typed_declarations : cache_inputs -> declared_cache.
Proof.
  intros Clean i sigma Ready Check pi events tau K own h fs start stop id args k stack state T
    a cmd d call (_ & Ow & _ & _ & G & Run & _) Past Course Put Fetch.
  destruct (cache_tag (map_value T [])) eqn:Tag;[exact (typed_value _ _ Tag)|].
  destruct (interval_allocated i pi tau K (src own h) (VObj C_Builder fs) start events
    (stop,Running call stack state) G Run Course ltac:(discriminate)) as (H & Born).
  exfalso. apply (Clean i Check Ow Ready H stop stack state a fs start id args k T Put Fetch).
  - intros ->. discriminate Tag.
  - refine (cache_loss _ _ _ _ _ Check Ow Born _).
    change (qualifies cache_tag (fetch (memory state) (field a)) = false).
    rewrite Fetch. exact Tag.
Qed.

Theorem from_replacements : owned_receivers -> cache_inputs -> m7 host.
Proof.
  intros Inputs Clean. exact (from_declarations Inputs (typed_declarations Clean)).
Qed.
