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
From CppL Require NativeCxxUnitRules.
From CppL Require NativeUnrBufferAgreement NativeUnrBufferUpdateEntry NativeUnrBufferUpdateScan
  NativeUnrBufferSelectorPointer.
From CppL Require Import NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrAdaptive NativeUnrKernelMembers NativeUnrBufferMachine NativeUnrBufferDamage NativeUnrBufferDirect
  NativeUnrBufferExchangeView NativeUnrBufferMoveView NativeUnrBufferWorld NativeUnrBufferActive
  NativeUnrTableMachine NativeUnrTableStored NativeUnrTableTree NativeUnrTableAgreement NativeUnrTableRouting NativeUnrTableOrigin.
From CppL Require NativeUnrContexts NativeUnrBufferSource NativeUnrTableTermRegions.
From CppL Require NativeUnrTableChecking NativeUnrTableRegionUpdate NativeUnrTableDonors NativeUnrTableSecured.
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

(* Once the actual Builder has been installed, a whole container update
   must have read its receiver with the same map type. *)
Definition map_kind T v :=
  match v with
  | VMap o kt vt _ => NativeCxxOperands.value_same (VMap o kt vt []) (map_value T [])
  | _ => false end.

Lemma map_kind_is : forall T v, map_kind T v = true <-> exists rows, v = map_value T rows.
Proof.
  intros [kt vt o] v. split.
  - destruct v;try discriminate. cbn [map_kind]. rewrite NativeCxxOperands.value_same_iff.
    unfold map_value. cbn [i_order i_key i_value]. intro Eq. injection Eq as -> -> ->. now eexists.
  - intros [rows ->]. change (NativeCxxOperands.value_same (map_value (Instance kt vt o) [])
      (map_value (Instance kt vt o) []) = true). now apply NativeCxxOperands.value_same_iff.
Qed.

Lemma subobject_views : forall T st tail w v u,
  path_set (st::tail) w v = Some u -> (cache_tag v,non_index v,map_kind T v) = (cache_tag u,non_index u,map_kind T u).
Proof.
  intros * Put. apply path_write_parts in Put as (old & y & Read & Sub & Write).
  destruct st,v;try discriminate Read;try discriminate Write.
  1: { cbn [step_set] in Write. destruct (field_set _ _ _);[injection Write as <-;reflexivity|discriminate]. }
  1: { cbn [step_set] in Write. destruct (Nat.eqb _ _);[injection Write as <-;reflexivity|discriminate]. }
  1: { cbn [step_set] in Write. destruct (list_set _ _ _);[injection Write as <-;reflexivity|discriminate]. }
  1-4: first [destruct o | destruct good];try discriminate Read;injection Write as <-;reflexivity.
  apply row_replacement in Write as (? & ? & ? & ? & ? & ? & _ & -> & _). reflexivity.
Qed.

Lemma subobject_kinds : forall st tail w v u,
  path_set (st::tail) w v = Some u -> (cache_tag v,non_index v) = (cache_tag u,non_index u).
Proof. intros * Put. exact (f_equal fst (subobject_views T_values _ _ _ _ _ Put)). Qed.

Lemma inner_map : forall T st tail w v u,
  path_set (st::tail) w v = Some u -> map_kind T v = map_kind T u.
Proof. intros * Put. exact (f_equal snd (subobject_views T _ _ _ _ _ Put)). Qed.

Lemma subobject_tag : forall st tail w v u,
  path_set (st::tail) w v = Some u -> cache_tag v = cache_tag u.
Proof. intros * Put. exact (f_equal fst (subobject_kinds _ _ _ _ _ Put)). Qed.

Lemma field_tag_write : forall f (test : value -> bool),
  (forall st tail w v u, path_set (st::tail) w v = Some u -> test v = test u) -> forall M N b p a w,
  root p = a -> assign b M p w = Some N ->
  qualifies test (fetch M (NativeCxxValue.member (at_cell a) f)) = true ->
  qualifies test (fetch N (NativeCxxValue.member (at_cell a) f)) = false ->
  (path p = [] /\ qualifies test (path_get [PField f] w) = false) \/
  (path p = [PField f] /\ test w = false).
Proof.
  intros f test Preserve. intros * Root Put Before After. subst a. unfold fetch in Before,After.
  change (qualifies test
    (match lookup (root p) M with Some c => path_get [PField f] (contents c)
                                | None => None end) = true) in Before.
  change (qualifies test
    (match lookup (root p) N with Some c => path_get [PField f] (contents c)
                                | None => None end) = false) in After.
  unfold assign in Put. destruct (lookup (root p) M) as [[g v]|] eqn:Here;[|discriminate].
  destruct (current p _);[|discriminate]. cbn [contents] in Put.
  destruct (path_set _ _ _) as [u|] eqn:At;[|discriminate]. injection Put as <-.
  rewrite (lookup_update_same _ _ _ _ Here) in After.
  cbn [contents] in Before,After.
  assert (Diff : path_get [PField f] u <> path_get [PField f] v) by congruence.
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
    rewrite (Preserve _ _ _ _ _ Sub) in Before. congruence.
Qed.

Lemma tag_write : forall M N b p a w,
  root p = a -> assign b M p w = Some N ->
  qualifies cache_tag (fetch M (field a)) = true ->
  qualifies cache_tag (fetch N (field a)) = false ->
  (path p = [] /\ qualifies cache_tag (path_get [PField F_values_] w) = false) \/
  (path p = [PField F_values_] /\ cache_tag w = false).
Proof. exact (field_tag_write F_values_ cache_tag subobject_tag). Qed.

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

Section Field.
Variable f : sym.
Variable test : value -> bool.

Definition observes_field a p v :=
  root p = a -> path p = [PField f] -> test v = true.

Definition field_watch a := Reading (observes_field a).

Definition checking_field a :=
  TraceUpdates (Updates (fun n => n <> a) (fun _ => True))
    (NativeUnrBufferUpdateScan.alternative (Updates (fun n => n <> a) (fun _ => True)) (inr (observes_field a))).

Lemma field_frame_step : forall i a u v, advances i u v ->
  @in_frames (field_watch a) (checking_field a) (snd (snd u)) ->
  (O.bound (world_at u) <= a \/ holds_at (NativeCxxValue.member (at_cell a) f) test u = true) ->
  (forall w k K s, snd (snd u) = Running (Begin w k) K s ->
    tracked_birth w (k (at_cell (next s))) -> next s <> a) ->
  @in_frames (field_watch a) (checking_field a) (snd (snd v)).
Proof.
  intros i a [G [sigma x]] [H [tau y]] [_ (pick & e & Edge)] Fr Good Birth.
  cbn [snd] in Fr, Edge |- *.
  assert (Seen : @reviewed_at (checking_field a) (field_watch a) x).
  { split;[|intros w k K s Is;split;[exact (Birth _ _ _ _ Is)|intros;exact I]]. intros p k K s v Is Get Root Path.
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
      change (qualifies test (path_get [PField f] (contents c)) = true) in Safe.
      rewrite Get in Safe. exact Safe. }
  unfold stepping, pace in Edge.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y']|] eqn:One;[|discriminate].
  injection Edge as _ _ Eq. subst y.
  exact (@in_frames_if (field_watch a) (checking_field a) _ _ _ _ _ Seen Fr (NativeUnrBufferUpdateEntry.updated_entry (Updates (fun n => n <> a) (fun _ => True)) (inr (observes_field a)) x Fr) One).
Qed.

Lemma before_allocation : forall i G d a,
  checking i -> owed i -> led i G d -> O.bound (world_at (G,d)) <= a ->
  @in_frames (field_watch a) (checking_field a) (snd d).
Proof.
  intros * Check Ow Run. induction Run as [sigma|G [sigma x] pick e y Run IH Step];intro Bound.
  - eexists. apply (@begun_in (checking_field a) (field_watch a) startable i Ow).
    destruct i;reflexivity.
  - assert (Edge : advances i (G,(sigma,x)) (ghosted G x,y)).
    { split;[reflexivity|]. exists pick,e. exact Step. }
    pose proof (suffix_later i _ _ Check Ow (rt_step _ _ _ _ Edge) Run) as [_ Later].
    pose proof (Nat.le_trans _ _ _ (O.later_bound _ _ Later) Bound) as Old.
    refine (field_frame_step _ _ _ _ Edge (IH Old) (or_introl Old) _).
    cbn [snd]. intros w k K s -> _ Same.
    pose proof (NativeUnrBufferSelectorPointer.begin_before i G sigma K s w k _ _ Check Ow Run Edge (rt_refl _ _ _)) as Before.
    subst a. exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Before Bound)).
Qed.

Lemma field_from_birth : forall i z a fs k, checking i -> owed i ->
  allocation i z a (VObj C_Builder fs) k ->
  qualifies test (field_get f fs) = true ->
  (forall G sigma K s b p w h N,
    led i G (sigma,Running (Write b p w h) K s) ->
    @in_frames (field_watch a) (checking_field a) (Running (Write b p w h) K s) ->
    root p = a -> assign b (memory s) p w = Some N ->
    qualifies test (fetch (memory s) (NativeCxxValue.member (at_cell a) f)) = true ->
    qualifies test (fetch N (NativeCxxValue.member (at_cell a) f)) = false -> False) ->
  @in_frames (field_watch a) (checking_field a) (snd (snd z)) /\
  holds_at (NativeCxxValue.member (at_cell a) f) test z = true.
Proof.
  intros * Check Ow (G & sigma & K & s & BeginAt & <- & Walk) Init Preserve.
  set (v := VObj C_Builder fs) in *.
  set (u := (ghosted G (Running (Begin v k) K s),
    (sigma,Running (k (at_cell (next s))) (Automatic (next s)::K) (born v s)))) in *.
  assert (Start : prefix_at i u).
  { exact (LedNext i _ _ (reply_at (environment i) 0) (BeginCell v)
      (sigma,Running (k (at_cell (next s))) (Automatic (next s)::K) (born v s)) BeginAt eq_refl). }
  assert (Below : next s < O.bound (world_at u)) by exact (Nat.lt_succ_diag_r _).
  assert (Frame : @in_frames (field_watch (next s)) (checking_field (next s)) (snd (snd u))).
  { assert (Edge : advances i (G,(sigma,Running (Begin v k) K s)) u).
    { split;[reflexivity|]. exists (reply_at (environment i) 0),(BeginCell v). reflexivity. }
    refine (field_frame_step _ _ _ _ Edge
      (before_allocation _ _ _ _ Check Ow BeginAt (Nat.le_refl (next s))) (or_introl (Nat.le_refl _)) _).
    intros w h J t Eq [_ Apart]. injection Eq as <- <- <- <-. discriminate Apart. }
  assert (Good : holds_at (NativeCxxValue.member (at_cell (next s)) f) test u = true).
  { change (qualifies test (fetch (memory (born v s)) (NativeCxxValue.member (at_cell (next s)) f)) = true).
    unfold fetch. cbn [root NativeCxxValue.member at_cell memory born lookup]. rewrite Nat.eqb_refl.
    change (qualifies test (match field_get f fs with Some x => Some x | None => None end) = true).
    destruct (field_get f fs);exact Init. }
  clearbody u. revert Start Below Frame Good.
  induction Walk as [x y Edge|x|x y z First IH _ Rest];intros Start Below Frame Good.
  - split.
    + refine (field_frame_step _ _ _ _ Edge Frame (or_intror Good) _).
      destruct x as [H [tau c]]. cbn [snd]. intros w h J t -> _ Same.
      change (next s < next t) in Below. now rewrite Same in Below;apply (Nat.lt_irrefl _ Below).
    + destruct (holds_at (NativeCxxValue.member (at_cell (next s)) f) test y) eqn:Final;[reflexivity|].
      destruct (projection_changed i (NativeCxxValue.member (at_cell (next s)) f) test _ _ Check Ow Start Below Edge Good Final)
        as (H & tau & b & p & w & h & J & t & M & -> & -> & Root & Put).
      exfalso. exact (Preserve _ _ _ _ _ _ _ _ _ Start Frame Root Put Good Final).
  - now split.
  - destruct (suffix_later _ _ _ Check Ow First Start) as [Run Later].
    destruct (IH Start Below Frame Good) as [Seen Safe].
    exact (Rest Run (Nat.lt_le_trans _ _ _ Below (O.later_bound _ _ Later)) Seen Safe).
Qed.
End Field.

Definition cache_read := observes_field F_values_ cache_tag.
Definition watched := field_watch F_values_ cache_tag.
Definition checking_cache := checking_field F_values_ cache_tag.

Lemma cache_frame_step : forall i a u v, advances i u v ->
  @in_frames (watched a) (checking_cache a) (snd (snd u)) ->
  (O.bound (world_at u) <= a \/ holds_at (field a) cache_tag u = true) ->
  (forall w k K s, snd (snd u) = Running (Begin w k) K s ->
    tracked_birth w (k (at_cell (next s))) -> next s <> a) ->
  @in_frames (watched a) (checking_cache a) (snd (snd v)).
Proof. exact (field_frame_step F_values_ cache_tag). Qed.

Lemma future_frames : forall i G d a,
  checking i -> owed i -> led i G d -> O.bound (world_at (G,d)) <= a ->
  @in_frames (watched a) (checking_cache a) (snd d).
Proof. exact (before_allocation F_values_ cache_tag). Qed.

Lemma preceding_frames : forall i a u x, checking i -> owed i ->
  before_loss i (field a) cache_tag u x ->
  prefix_at i u -> a < O.bound (world_at u) ->
  @in_frames (watched a) (checking_cache a) (snd (snd u)) ->
  @in_frames (watched a) (checking_cache a) (snd (snd x)).
Proof.
  intros * Check Ow Path. induction Path as [u x [Edge Good]|u|u y x First IH _ Rest];intros Start Below Fr.
  - refine (cache_frame_step _ _ _ _ Edge Fr (or_intror Good) _).
    destruct u as [G [sigma c]]. cbn [snd]. intros v k K s -> _ Same.
    change (a < next s) in Below. now rewrite Same in Below;apply (Nat.lt_irrefl _ Below).
  - exact Fr.
  - destruct (suffix_later _ _ _ Check Ow (followed_before _ _ _ _ _ First) Start) as [Run Later].
    exact (Rest Run (Nat.lt_le_trans _ _ _ Below (O.later_bound _ _ Later)) (IH Start Below Fr)).
Qed.

Lemma cache_replacement : forall a K s p w k,
  @in_frames (watched a) (checking_cache a) (Running (Write true p w k) K s) ->
  root p = a ->
  (path p = [] /\ qualifies cache_tag (path_get [PField F_values_] w) = false) \/
  (path p = [PField F_values_] /\ cache_tag w = false) -> False.
Proof.
  intros * (_ & _ & fresh & Code & _ & _ & Read & _) Root Lost.
  assert (Apart : subscript_place p -> False).
  { intros (pre & last & Eq & Which). destruct Lost as [[Full _]|[Full _]];rewrite Full in Eq.
    - symmetry in Eq. apply app_eq_nil in Eq as [_ Bad]. discriminate.
    - change ([] ++ [PField F_values_] = pre ++ [last]) in Eq.
      apply app_inj_tail in Eq as [_ <-]. destruct Which as [[j Eq]|Eq];discriminate. }
  destruct Code as [[Site _]|(q & x & r & Seen & Flag & Index & Ret & _)].
  - remember true as b eqn:Flag in Site.
    destruct Site as [p w TypeOf Tag|p f w Born Key Init|b p old w Seen Op [_ Assigned]|q x Seen Index].
    + destruct Lost as [[_ Bad]|[Path Bad]].
      * pose proof (@store_rest (watched a) _ _ _ TypeOf) as Container.
        destruct w;try contradiction;discriminate.
      * destruct w;try discriminate Bad. destruct Tag as [rs [Same _]].
        specialize (Same Root Path). cbn [cache_tag] in Bad, Same. congruence.
    + discriminate.
    + assert (Large : structure w).
      { destruct Lost as [[_ Bad]|[_ Bad]];destruct w;try exact I;discriminate. }
      destruct (Assigned Flag Large) as [Whole Field].
      destruct Lost as [[At _]|[At _]];[exact (Whole At Root)|].
      destruct (Field eq_refl) as [Full|(head & f & Tail & Allowed)];[congruence|].
      rewrite At in Tail. change ([] ++ [PField F_values_] = head ++ [PField f]) in Tail.
      apply app_inj_tail in Tail as [_ Eq]. injection Eq as <-. discriminate Allowed.
    + exact (Apart (proj1 (Index eq_refl))).
  - exact (Apart (proj1 (Index eq_refl))).
Qed.

Lemma tag_cause : forall i G sigma K s b p w k a N,
  owed i -> led i G (sigma,Running (Write b p w k) K s) ->
  @in_frames (watched a) (checking_cache a) (Running (Write b p w k) K s) ->
  root p = a -> assign b (memory s) p w = Some N ->
  qualifies cache_tag (fetch (memory s) (field a)) = true ->
  qualifies cache_tag (fetch N (field a)) = false -> False.
Proof.
  intros * Ow Run Seen Root Put Before After.
  pose proof (tag_write _ _ _ _ _ _ Root Put Before After) as BadWrite.
  destruct b;[exact (cache_replacement _ _ _ _ _ _ Seen Root BadWrite)|].
  destruct BadWrite as [[Whole Lost]|[Path Lost]].
  - destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Whole)
      as [[Wrong _]|(old & Get & Op)];[discriminate|].
    pose proof (prior_tag _ _ _ _ [PField F_values_] Root Get
      ltac:(now rewrite Whole) Before) as Prev.
    rewrite (preserved_tag _ _ _ Op Prev) in Lost. discriminate.
  - destruct (classified_store _ _ _ _ _ _ _ (NativeUnrBufferClosures.frames_along _ _ _ Ow Run))
      as [[Bad _]|[[_ [(q & f & Eq & _ & _ & Init) _]]|[(old & Get & Op)|[(pre & last & Eq & Which) _]]]].
    + discriminate.
    + rewrite Eq in Path. change (path q ++ [PField f] = [] ++ [PField F_values_]) in Path.
      apply app_inj_tail in Path. destruct Path as [_ Same]. injection Same as ->. rewrite (Init T_values eq_refl) in Lost. discriminate.
    + pose proof (prior_tag _ _ _ _ [] Root Get ltac:(now rewrite Path) Before) as Prev.
      pose proof (preserved_tag _ _ _ Op Prev) as Good. change (cache_tag w = true) in Good. congruence.
    + rewrite Path in Eq. destruct pre as [|st tail].
      * injection Eq as <-. destruct Which as [[j Eq]|Eq];discriminate Eq.
      * injection Eq as _ Eq. symmetry in Eq. apply app_eq_nil in Eq as [_ Bad]. discriminate.
Qed.

Lemma course_follows : forall i pi d fs z,
  course drawing reply event count (stepping i) pi d fs z ->
  forall F, exists H, NativeUnrBufferOrigins.follows i (F,d) (H,z).
Proof.
  intros i pi d fs z Path. induction Path as [u|u e y es t One _ IH];intros F.
  - exists F. apply rt_refl.
  - destruct (IH (ghosted F (snd u))) as (H & Tail). exists H.
    refine (rt_trans _ _ _ _ _ _ Tail). apply rt_step. split;[reflexivity|].
    do 2 eexists. exact One.
Qed.

Lemma interval_allocated : forall i pi sigma K s v k events z G,
  led i G (sigma,Running (Begin v k) K s) ->
  course drawing reply event count (stepping i) pi (sigma,Running (Begin v k) K s) events z ->
  snd z <> Running (Begin v k) K s ->
  exists H, allocation i (H,z) (next s) v k.
Proof.
  intros * Run Walk Diff.
  inversion Walk as [|d e y es last One Tail];subst.
  - exact (False_rect _ (Diff eq_refl)).
  - change (Some (BeginCell v,(sigma,Running (k (at_cell (next s)))
      (Automatic (next s)::K) (born v s))) = Some (e,y)) in One.
    injection One as <- <-.
    destruct (course_follows _ _ _ _ _ Tail (ghosted G (Running (Begin v k) K s))) as (H & Path).
    exists H,G,sigma,K,s. exact (conj Run (conj eq_refl Path)).
Qed.

Lemma cache_loss : forall i z a fs k,
  checking i -> owed i -> allocation i z a (VObj C_Builder fs) k ->
  holds_at (field a) cache_tag z = false -> qualifies cache_tag (field_get F_values_ fs) = false /\ ~ builder_image (VObj C_Builder fs).
Proof.
  intros * Check Ow Born Final.
  destruct (qualifies cache_tag (field_get F_values_ fs)) eqn:Tag;[exfalso|].
  2: { split;[reflexivity|].
       intro Image. pose proof (builder_tag _ Image) as Good.
       cbn [path_get step_get] in Good.
       destruct (field_get F_values_ fs);cbn [qualifies] in *;congruence. }
  pose proof (proj2 (field_from_birth F_values_ cache_tag _ _ _ _ _ Check Ow Born Tag
    (fun G tau K s b p w h N => tag_cause i G tau K s b p w h a N Ow))) as Good.
  congruence.
Qed.

Definition cache_inputs := forall i, checking i -> owed i -> ready i ->
  forall H tau K state a fs start id args k T,
  let call := Invoke id (RLoc (field a) :: args) k in
  let z := (H,(tau,Running call K state)) in
  NativeUnrTableTermRegions.putting call = true ->
  fetch (memory state) (field a) = Some (map_value T []) ->
  T <> T_values -> allocation i z a (VObj C_Builder fs) start ->
  qualifies cache_tag (field_get F_values_ fs) = false /\ ~ builder_image (VObj C_Builder fs) -> False.

Theorem typed_declarations : cache_inputs -> declared_cache.
Proof.
  intros Clean i sigma Ready Check pi events tau K own h fs start stop id args k stack state T
    a cmd d call (_ & Ow & _ & _ & G & Run & _) Past Course Put Fetch.
  destruct (cache_tag (map_value T [])) eqn:Tag;[exact (typed_value _ _ Tag)|].
  destruct (interval_allocated i pi tau K (src own h) (VObj C_Builder fs) start events
    (stop,Running call stack state) G Run Course ltac:(discriminate)) as (H & Born).
  exfalso. apply (Clean i Check Ow Ready H stop stack state a fs start id args k T Put Fetch).
  - intros ->. discriminate Tag.
  - exact Born.
  - refine (cache_loss _ _ _ _ _ Check Ow Born _).
    change (qualifies cache_tag (fetch (memory state) (field a)) = false).
    rewrite Fetch. exact Tag.
Qed.

Theorem from_replacements : owned_receivers -> cache_inputs -> m7 host.
Proof.
  intros Inputs Clean. exact (from_declarations Inputs (typed_declarations Clean)).
Qed.

(* At a linked insert the actual source arguments also distinguish a
   TypedTerm cache from an empty numeric table. *)

Lemma keeps_non_index : forall old b w,
  changed old b w -> non_index old = true -> non_index w = true.
Proof.
  intros * Change. destruct Change;try reflexivity;try discriminate.
  - intros Before. destruct w;try reflexivity.
    all: unfold adapt in H;generalize dependent conversion_depth;intros [|depth] Co.
      all: destruct old;try discriminate Before;cbv beta iota zeta in Co.
      all: try match type of Co with coerce _ _ (if ?b then _ else _) _ = _ => destruct b end.
      all: try match type of Co with coerce _ _ _ _ = _ =>
        pose proof (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ Co 0) as C;discriminate C end.
      all: destruct v;try discriminate Co.
      all: try match type of Co with (if ?b then _ else _) = _ => destruct b;discriminate Co end.
  - destruct old;try reflexivity;try discriminate.
    cbn [moved_from]. destruct (Pos.eqb _ _);reflexivity.
Qed.

Lemma key_store : forall i G sigma K s b p w k a M, owed i ->
  led i G (sigma,Running (Write b p w k) K s) ->
  root p = a -> assign b (memory s) p w = Some M ->
  qualifies non_index (fetch (memory s) (at_cell a)) = true ->
  qualifies non_index (fetch M (at_cell a)) = true.
Proof.
  intros * Ow Run Root Put Before. subst a. unfold fetch in Before |- *.
  cbn [root at_cell current version] in Before |- *.
  unfold assign in Put.
  destruct (lookup (root p) (memory s)) as [[g v]|] eqn:Here;[|discriminate].
  destruct (current p _) eqn:Live;[|discriminate]. cbn [contents] in Put.
  destruct (path_set _ _ _) as [u|] eqn:At;[|discriminate]. injection Put as <-.
  rewrite (lookup_update_same _ _ _ _ Here).
  change (non_index v = true) in Before. change (non_index u = true).
  destruct (path p) as [|st tail] eqn:Path.
  2: { exact (eq_trans (eq_sym (f_equal snd (subobject_kinds _ _ _ _ _ At))) Before). }
  injection At as <-.
  destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Path) as [[_ Cont]|(old & Get & Changed)].
  - destruct w;try reflexivity;contradiction.
  - unfold fetch in Get. rewrite Here,Live,Path in Get. injection Get as ->.
    now apply (keeps_non_index _ _ _ Changed).
Qed.

Theorem key_not_index : forall i z a v k, checking i -> owed i ->
  allocation i z a v k -> non_index v = true -> holds_at (at_cell a) non_index z = true.
Proof.
  intros * Check Ow (G & sigma & K & s & BeginAt & <- & Walk) Init.
  set (u := (ghosted G (Running (Begin v k) K s),
    (sigma,Running (k (at_cell (next s))) (Automatic (next s)::K) (born v s)))) in *.
  assert (Start : prefix_at i u).
  { exact (LedNext i _ _ (reply_at (environment i) 0) (BeginCell v)
      (sigma,Running (k (at_cell (next s))) (Automatic (next s)::K) (born v s)) BeginAt eq_refl). }
  assert (Good : holds_at (at_cell (next s)) non_index u = true).
  { change (qualifies non_index (fetch (memory (born v s)) (at_cell (next s))) = true).
    unfold fetch. cbn [root at_cell memory born lookup]. rewrite Nat.eqb_refl. exact Init. }
  destruct (holds_at (at_cell (next s)) non_index z) eqn:Final;[reflexivity|exfalso].
  destruct (first_loss _ (advances i) _ _ _ Walk Good Final)
    as (x & y & Prefix & Before & Edge & After & Rest).
  pose proof (followed_before _ _ _ _ _ Prefix) as Earlier.
  destruct (suffix_later _ _ _ Check Ow Earlier Start) as [Now Later].
  pose proof (Nat.lt_le_trans _ _ _ (Nat.lt_succ_diag_r (next s)) (O.later_bound _ _ Later)) as Below.
  destruct (projection_changed i (at_cell (next s)) _ _ _ Check Ow Now Below Edge Before After)
    as (H & tau & b & p & val & h & J & t & M & -> & -> & Root & Put).
  pose proof (key_store _ _ _ _ _ _ _ _ _ _ _ Ow Now Root Put Before) as Still.
  change (qualifies non_index (fetch M (at_cell (next s))) = false) in After.
  exact (diff_true_false (eq_trans (eq_sym Still) After)).
Qed.

Definition earlier_read i z p v :=
  exists H sigma x k K s u,
    let start := (H,(sigma,Running x K s)) in
    led i H (snd start) /\ (x = Load p k \/ x = Peek p k) /\
    fetch (memory s) p = Some v /\ advances i start u /\ NativeUnrBufferOrigins.follows i u z.

Definition trace_updates sites allow :=
  TraceUpdates sites (NativeUnrBufferUpdateScan.alternative sites (inr allow)).

Lemma recorded_frames : forall i z sites (allow : place -> value -> Prop),
  (forall p v, earlier_read i z p v -> allow p v) ->
  (forall a v k, allocation i z a v k -> update_birth sites a v (tracked_birth v (k (at_cell a)))) ->
  forall G d, owed i -> led i G d -> NativeUnrBufferOrigins.follows i (G,d) z ->
  @in_frames (Reading allow) (trace_updates sites allow) (snd d).
Proof.
  intros * Read Birth G d Ow Run. induction Run as [sigma|G [sigma x] pick e y Run IH Step];intro Tail.
  - eexists. apply (@begun_in (trace_updates sites allow) (Reading allow) startable i Ow).
    destruct i;reflexivity.
  - assert (Edge : advances i (G,(sigma,x)) (ghosted G x,y)).
    { split;[reflexivity|]. exists pick,e. exact Step. }
    specialize (IH (rt_trans _ _ _ _ _ (rt_step _ _ _ _ Edge) Tail)).
    assert (Seen : @reviewed_at (trace_updates sites allow) (Reading allow) x).
    { split.
      - intros p k K s v [-> | ->] Get;apply Read;
          eexists G,sigma,_,k,K,s,_;refine (conj Run (conj _ (conj Get (conj Edge Tail))));auto.
      - intros v k K s ->. apply Birth. exists G,sigma,K,s. split;[exact Run|]. split;[reflexivity|].
        injection Step as _ <-. exact Tail. }
    unfold stepping, pace in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y']|] eqn:One;[|discriminate].
    injection Step as _ Eq. subst y.
    exact (@in_frames_if (Reading allow) (trace_updates sites allow) _ _ _ _ _ Seen IH
      (NativeUnrBufferUpdateEntry.updated_entry sites (inr allow) x IH) One).
Qed.

Lemma inspected_write : forall sites allow K s p w k,
  @in_frames (Reading allow) (trace_updates sites allow) (Running (Write true p w k) K s) ->
  (container_value w /\ @same_container (Reading allow) p w) \/
  ((exists old, fetch (memory s) p = Some old /\ changed old true w) /\
   (structure w -> writable_assignment p /\ (path p = [] -> sites (root p)))) \/
  subscript_place p.
Proof.
  intros * (_ & _ & fresh & Code & _ & _ & Read & _).
  change (@scoped (trace_updates sites allow) (Reading allow)
    K fresh (Write true p w k)) in Code.
  destruct Code as [[Site _]|(q & x & r & Seen & Flag & Index & Ret & _)].
  - remember true as b eqn:Flag in Site.
    destruct Site as [p w TypeOf Tag|p f w Born Key Init|b p old w Seen Op [_ Assigned]|q x Seen Index].
    + left. exact (conj (proj2 TypeOf) Tag).
    + discriminate.
    + right. left. split.
      * exists old. split;[exact (Read _ _ Seen)|]. rewrite <- Flag. exact (proj2 Op).
      * intro Large. destruct (Assigned Flag Large) as [Whole Field]. exact (conj (Field eq_refl) Whole).
    + right. right. exact (proj1 (Index eq_refl)).
  - right. right. exact (proj1 (Index eq_refl)).
Qed.

Definition writable_slot i z a :=
  exists v k, allocation i z a v k /\ tracked_birth v (k (at_cell a)).

Lemma structural_write : forall i G sigma K s p w k,
  let d := (sigma,Running (Write true p w k) K s) in let z := (G,d) in
  owed i -> led i G d ->
  (container_value w /\ @same_container (Reading (earlier_read i z)) p w) \/
  ((exists old, fetch (memory s) p = Some old /\ changed old true w) /\
   (structure w -> writable_assignment p /\ (path p = [] -> writable_slot i z (root p)))) \/
  subscript_place p.
Proof.
  intros * Ow Run.
  set (sites := Updates (writable_slot i z) (fun _ => True)).
  assert (Birth : forall a v k, allocation i z a v k ->
      update_birth sites a v (tracked_birth v (k (at_cell a)))).
  { intros a v f Open. split;[intro Allowed;exists v,f;now split|intros;exact I]. }
  exact (inspected_write sites (earlier_read i z) K s p w k
    (recorded_frames i z sites (earlier_read i z) (fun _ _ H => H) Birth _ _ Ow Run (rt_refl _ _ _))).
Qed.

Lemma inspected_container : forall sites allow K s p w k pre f,
  @in_frames (Reading allow) (trace_updates sites allow) (Running (Write true p w k) K s) ->
  path p = pre ++ [PField f] -> plain_update_field f = false ->
  (structure w \/ exists o key item rows, fetch (memory s) p = Some (VMap o key item rows)) ->
  container_value w /\ @same_container (Reading allow) p w.
Proof.
  intros * Run At Guard Before.
  destruct (inspected_write _ _ _ _ _ _ _ Run) as [Issued|[[(old & Get & Op) Site]|Sub]];[exact Issued| |].
  - assert (Large : structure w).
    { destruct Before as [Large|(o & key & item & rows & Before)];[exact Large|].
      rewrite Before in Get. injection Get as <-.
      inversion Op;subst.
      - destruct v;try discriminate. match goal with
        | Eq : adapt _ _ _ = Some _ |- _ => injection Eq as <-;exact I end.
      - discriminate. }
    destruct (proj1 (Site Large)) as [Whole|(head & g & Tail & Allowed)].
    + rewrite At in Whole. apply app_eq_nil in Whole as [_ Bad]. discriminate.
    + rewrite At in Tail. apply app_inj_tail in Tail as [_ Same]. injection Same as <-. congruence.
  - destruct Sub as (head & st & Tail & Kind). rewrite At in Tail.
    apply app_inj_tail in Tail as [_ <-]. destruct Kind as [[j Eq]|Eq];[discriminate|].
    injection Eq as ->. discriminate Guard.
Qed.

Lemma protected_container : forall i G sigma K s p w k pre f,
  let d := (sigma,Running (Write true p w k) K s) in
  owed i -> led i G d -> path p = pre ++ [PField f] -> plain_update_field f = false ->
  (structure w \/ exists o key item rows, fetch (memory s) p = Some (VMap o key item rows)) ->
  container_value w /\ @same_container (Reading (earlier_read i (G,d))) p w.
Proof.
  intros * Ow Run.
  exact (inspected_container (Updates (writable_slot i (G,d)) (fun _ => True))
    (earlier_read i (G,d)) K s p w k pre f
    (recorded_frames i (G,d) (Updates (writable_slot i (G,d)) (fun _ => True)) (earlier_read i (G,d)) (fun _ _ H => H)
      ltac:(intros a v h Open;split;[intro Allowed;exists v,h;now split|intros;exact I]) _ _ Ow Run (rt_refl _ _ _))).
Qed.

(* A nonempty replacement of a protected field cannot be a reset.
   The receiver was read at the same place and with the same map type. *)
Definition map_revision i z p T rs :=
  exists before, earlier_read i z p (map_value T before) /\
    ((exists j item, rs = insert_at j item before) \/ exists j, rs = remove_at j before).

Lemma nonempty_replacement : forall i G sigma K s p w k pre f T rs,
  let d := (sigma,Running (Write true p w k) K s) in
  owed i -> led i G d -> path p = pre ++ [PField f] -> plain_update_field f = false ->
  w = map_value T rs -> rs <> [] -> map_revision i (G,d) p T rs.
Proof.
  intros * Ow Run Path Guard Eq Many. subst w.
  destruct (proj2 (protected_container _ _ _ _ _ _ _ _ pre f Ow Run Path Guard (or_introl I)))
    as (before & Read & [Empty|Edit]).
  - contradiction.
  - exists before. exact (conj Read Edit).
Qed.

Lemma map_preserved : forall i G sigma K s b p w h a f T N,
  owed i -> led i G (sigma,Running (Write b p w h) K s) ->
  @in_frames (field_watch f (map_kind T) a) (checking_field f (map_kind T) a)
    (Running (Write b p w h) K s) ->
  plain_update_field f = false ->
  (forall v, range_field f = false -> member_initialized f v -> map_kind T v = true) ->
  root p = a -> assign b (memory s) p w = Some N ->
  qualifies (map_kind T) (fetch (memory s) (NativeCxxValue.member (at_cell a) f)) = true ->
  qualifies (map_kind T) (fetch N (NativeCxxValue.member (at_cell a) f)) = false -> False.
Proof.
  intros * Ow Run Seen Guard Init Root Put Before After.
  destruct (field_tag_write f (map_kind T) (inner_map T) _ _ _ _ _ _ Root Put Before After)
    as [[Whole Lost]|[Path Lost]].
  - destruct b.
    + destruct (inspected_write (Updates (fun n => n <> a) (fun _ => True))
        (observes_field f (map_kind T) a) _ _ _ _ _ Seen) as [[Container _]|[[_ Site]|Sub]].
      * destruct w;try contradiction;discriminate Lost.
      * assert (Large : structure w) by (destruct w;try exact I;discriminate Lost).
        exact (proj2 (Site Large) Whole Root).
      * exact (subscript_not_whole _ Sub Whole).
    + destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Whole)
        as [[Wrong _]|(old & Get & Op)];[discriminate|].
      destruct (nonstructural _ _ Op) as [[Leaf _]|[_ Move]].
      * cbn [path_get] in Lost. rewrite (leaf_step _ Leaf) in Lost. discriminate.
      * rewrite Move in Lost.
        destruct (path_get [PField f] (moved_from old)) eqn:Now;[|discriminate Lost].
        destruct (moved_projection _ _ _ Now) as (x & Sub & ->).
        unfold fetch in Get,Before. rewrite Root in Get. cbn [root at_cell NativeCxxValue.member] in Before.
        destruct (lookup a _) as [c|];[|discriminate]. destruct (current p _);[|discriminate].
        rewrite Whole in Get. injection Get as <-.
        change (qualifies (map_kind T) (path_get [PField f] (contents c)) = true) in Before.
        rewrite Sub in Before. cbn [qualifies] in Before,Lost.
        apply map_kind_is in Before as [rows ->]. apply (Bool.diff_true_false).
        rewrite <- Lost. symmetry. apply map_kind_is. exists []. reflexivity.
  - assert (Read : exists rows, fetch (memory s) p = Some (map_value T rows)).
    { unfold assign in Put. unfold fetch in Before |- *. rewrite Root in Put |- *.
      cbn [root NativeCxxValue.member at_cell] in Before.
      destruct (lookup a _) as [c|];[|discriminate]. destruct (current p _);[|discriminate].
      change (qualifies (map_kind T) (path_get [PField f] (contents c)) = true) in Before.
      rewrite Path. destruct (path_get [PField f] (contents c)) as [v|] eqn:Old.
      - cbn [qualifies] in Before. apply map_kind_is in Before as [rows ->]. now exists rows.
      - rewrite Path in Put. cbn [path_get] in Old. destruct (step_get (PField f) (contents c)) eqn:Step;try discriminate.
        cbn [path_set] in Put. rewrite Step in Put. discriminate. }
    destruct Read as [rows Read]. destruct b.
    + assert (Input : exists o kt vt entries, fetch (memory s) p = Some (VMap o kt vt entries))
        by (do 4 eexists;exact Read).
      destruct (inspected_container (Updates (fun n => n <> a) (fun _ => True))
        (observes_field f (map_kind T) a) _ _ _ _ _ [] f Seen Path Guard
        (or_intror Input)) as [Container Same].
      destruct w;try contradiction.
      all: first [destruct Same as [u [From _]]|destruct Same as [u From]];
        specialize (From Root Path);cbn [map_kind] in From,Lost;congruence.
    + destruct (classified_store _ _ _ _ _ _ _ (NativeUnrBufferClosures.frames_along _ _ _ Ow Run))
        as [[Bad _]|[[_ [(q & g & Eq & Range & _ & Open) _]]|[(old & Get & Op)|[(pre & last & Eq & Which) _]]]].
      * discriminate.
      * rewrite Eq in Path. change (path q ++ [PField g] = [] ++ [PField f]) in Path.
        apply app_inj_tail in Path as [_ Same]. injection Same as ->. rewrite (Init _ Range Open) in Lost. discriminate.
      * rewrite Read in Get. injection Get as <-. destruct (nonstructural _ _ Op) as [[_ [Bad _]]|[_ ->]];
          [discriminate|].
        assert (Same : map_kind T (map_value T []) = true) by (apply map_kind_is;now exists []).
        exact (Bool.diff_true_false (eq_trans (eq_sym Same) Lost)).
      * rewrite Path in Eq. change ([] ++ [PField f] = pre ++ [last]) in Eq.
        apply app_inj_tail in Eq as [_ <-]. destruct Which as [[j Eq]|Eq];[discriminate|].
        injection Eq as ->. discriminate Guard.
Qed.

Lemma table_image_at_write : forall i G sigma K s b p w h a N fs k T rows g f U,
  let d := (sigma,Running (Write b p w h) K s) in
  checking i -> owed i -> led i G d ->
  allocation i (G,d) a (VObj C_Builder fs) k ->
  table_field f = Some U -> field_get f fs = Some (map_value U []) ->
  root p = a -> assign b (memory s) p w = Some N ->
  map_at T rows g s (NativeCxxValue.member (at_cell a) f) ->
  T = U /\ forall val, fetch N (NativeCxxValue.member (at_cell a) f) = Some val ->
    exists updated, val = map_value T updated.
Proof.
  intros * Check Ow Run Born Kind Fresh Root Put Map.
  assert (Guard : plain_update_field f = false).
  { unfold plain_update_field. unfold table_field in Kind.
    destruct (Pos.eqb f F_values_),(Pos.eqb f F_variables_),(Pos.eqb f F_divisions_),(Pos.eqb f F_ranges_);
      try reflexivity;discriminate. }
  assert (Init : forall v, range_field f = false ->
      member_initialized f v -> map_kind U v = true).
  { intros v _ Default. apply map_kind_is. exists []. exact (Default U Kind). }
  assert (Good : qualifies (map_kind U) (field_get f fs) = true).
  { rewrite Fresh. apply map_kind_is. now exists []. }
  pose proof (fun G sigma K s b p w h N Run Seen =>
    map_preserved i G sigma K s b p w h a f U N Ow Run Seen Guard Init) as Safe.
  destruct (field_from_birth _ _ _ _ _ _ _ Check Ow Born Good Safe) as [Frame Before].
  set (dest := NativeCxxValue.member (at_cell a) f) in *.
  change (qualifies (map_kind U) (fetch (memory s) dest) = true) in Before.
  assert (Typed : T = U).
  { rewrite (map_fetch _ _ _ _ _ Map) in Before. cbn [qualifies] in Before.
    apply map_kind_is in Before as [xs Eq].
    destruct T as [kt vt o], U as [kt' vt' o']. unfold map_value in Eq. cbn [i_order i_key i_value] in Eq.
    injection Eq as -> -> -> _. reflexivity. }
  subst T. split;[reflexivity|].
  assert (After : qualifies (map_kind U) (fetch N dest) = true).
  { destruct (qualifies (map_kind U) (fetch N dest)) eqn:Value;[reflexivity|].
    exact (False_rect _ (Safe _ _ _ _ _ _ _ _ _ Run Frame Root Put Before Value)). }
  intros val Read. rewrite Read in After. exact (proj1 (map_kind_is U val) After).
Qed.

Lemma cache_image_at_write : forall i G sigma K s b p w h a N fs k T rows g,
  let d := (sigma,Running (Write b p w h) K s) in
  checking i -> owed i -> led i G d ->
  allocation i (G,d) a (VObj C_Builder fs) k ->
  field_get F_values_ fs = Some (map_value T_values []) ->
  root p = a -> assign b (memory s) p w = Some N ->
  map_at T rows g s (field a) -> fetch N (field a) = Some w ->
  T = T_values /\ exists updated, w = map_value T updated.
Proof.
  intros * Check Ow Run Born Fresh Root Put Map Updated.
  destruct (table_image_at_write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F_values_ T_values
    Check Ow Run Born eq_refl Fresh Root Put Map) as [Eq After].
  exact (conj Eq (After _ Updated)).
Qed.

Definition key_history i z := Updates (fun _ => True) (fun a =>
  exists v k, allocation i z a v k /\ non_index v = true).
Definition ignore_read (_ : place) (_ : value) := True.
Definition tracking_keys i z :=
  TraceUpdates (key_history i z)
    (NativeUnrBufferUpdateScan.alternative (key_history i z) (inr ignore_read)).

Lemma key_frames : forall i z G d, owed i -> led i G d -> NativeUnrBufferOrigins.follows i (G,d) z ->
  @in_frames (Reading ignore_read) (tracking_keys i z) (snd d).
Proof.
  intros * Ow Run Tail.
  refine (recorded_frames i z (key_history i z) ignore_read (fun _ _ _ => I) _ _ _ Ow Run Tail).
  intros * Beg. split;[intros;exact I|]. intro Key. eexists _,_. exact (conj Beg Key).
Qed.

Definition other_sites a := Updates (fun n => n <> a) (fun _ => True).
Definition excludes_slot a := trace_updates (other_sites a) ignore_read.

Lemma continue_exclusion : forall i a pi d events last, checking i -> owed i ->
  course drawing reply event count (stepping i) pi d events last ->
  forall G, led i G d -> a < count d ->
    @in_frames (Reading ignore_read) (excludes_slot a) (snd d) ->
    @in_frames (Reading ignore_read) (excludes_slot a) (snd last).
Proof.
  intros * Check Ow Walk. induction Walk as [x|[sigma x] e y es z Step Tail IH];intros G Run Old Frames.
  - exact Frames.
  - assert (Edge : advances i (G,(sigma,x)) (ghosted G x,y)).
    { split;[reflexivity|]. eexists _,e. exact Step. }
    destruct (suffix_later _ _ _ Check Ow (rt_step _ _ _ _ Edge) Run) as [Next Later].
    refine (IH _ Next (Nat.lt_le_trans _ _ _ Old (O.later_bound _ _ Later)) _).
    assert (Seen : @reviewed_at (excludes_slot a) (Reading ignore_read) x).
    { split;[intros;exact I|]. intros v k K s ->. split;[|intros;exact I].
      intros _ Same. change (a < next s) in Old. lia. }
    unfold on,stepping,pace in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y']|] eqn:One;[|discriminate].
    injection Step as _ Eq. subst y.
    exact (@in_frames_if (Reading ignore_read) (excludes_slot a) _ _ _ _ _ Seen Frames
      (NativeUnrBufferUpdateEntry.updated_entry (other_sites a) (inr ignore_read) x Frames) One).
Qed.

Definition declared_value i a val start :=
  exists G sigma k K s,
    led i G (sigma,Running (Begin val k) K s) /\ a = next s /\
    start = (sigma,Running (k (at_cell a)) (Automatic a::K) (born val s)).

Lemma excludes_declared : forall i a val start,
  checking i -> owed i -> declared_value i a val start -> ~ assignment_birth val ->
  forall pi events last, course drawing reply event count (stepping i) pi start events last ->
    @in_frames (Reading ignore_read) (excludes_slot a) (snd last).
Proof.
  intros * Check Ow (G & sigma & k & K & s & Run & -> & ->) Absent. intros * Walk.
  set (x := Running (Begin val k) K s).
  set (d := (sigma,Running (k (at_cell (next s))) (Automatic (next s)::K) (born val s))) in *.
  assert (Step : stepping i (reply_at (environment i) 0) (sigma,x) = Some (BeginCell val,d))
    by reflexivity.
  refine (continue_exclusion _ _ _ _ _ _ Check Ow Walk _
    (LedNext i _ _ _ _ _ Run Step) (Nat.lt_succ_diag_r _) _).
  assert (Frames : @in_frames (Reading ignore_read) (excludes_slot (next s)) x).
  { refine (recorded_frames i (G,(sigma,x)) (other_sites (next s)) ignore_read (fun _ _ _ => I)
      _ _ _ Ow Run (rt_refl _ _ _)).
    intros n v f (H & rho & J & t & Beg & <- & Rest). split;[|intros;exact I].
    intros _ Eq. apply (Nat.lt_irrefl (next s)).
    rewrite <- Eq at 1.
    refine (NativeUnrBufferSelectorPointer.begin_before i H rho J t v f _ (G,(sigma,x))
      Check Ow Beg _ Rest).
    split;[reflexivity|]. exists (reply_at (environment i) 0),(BeginCell v). reflexivity. }
  assert (Seen : @reviewed_at (excludes_slot (next s)) (Reading ignore_read) x).
  { split;[intros * [Bad|Bad];discriminate Bad|]. intros v f J t Eq.
    unfold x in Eq. injection Eq as <- <- <- <-. split;[|intros;exact I].
    intros [_ Birth]. exact (False_rect _ (Absent Birth)). }
  exact (@in_frames_if (Reading ignore_read) (excludes_slot (next s)) (environment i) 0
    x (BeginCell val) (snd d) Seen Frames
    (NativeUnrBufferUpdateEntry.updated_entry (other_sites (next s)) (inr ignore_read) x Frames) eq_refl).
Qed.

Lemma launch_keys : forall i G sigma K s j p args k, owed i ->
  led i G (sigma,Running (Invoke j (RLoc p :: args) k) K s) ->
  put_number j = true -> path p = [PField F_values_] ->
  j = 137%positive /\ forall q rest, args = RLoc q :: rest ->
    q = at_cell (root q) /\
    exists v start, allocation i (G,(sigma,Running (Invoke j (RLoc p :: args) k) K s))
      (root q) v start /\ non_index v = true.
Proof.
  intros * Ow Run Put Path.
  destruct (key_frames _ _ _ _ Ow Run (rt_refl _ _ _))
    as (H & _ & fresh & (_ & _ & [Keys _]) & _).
  exact (Keys Put Path).
Qed.

Theorem launched_cache : NativeUnrTableSecured.empty_at_launch.
Proof.
  intros i sigma Ready pi es u node tau own h K cmd R y state d
    Run Call Past View Earlier Owned Link Put.
  destruct (called _ _ Call) as (b & site & c & served & replies & _ & Mark).
  pose proof (NativeUnrTableChecking.calls_on_checks _ _ _ View Mark) as Check.
  destruct View as (_ & Ow & _ & _ & ghost & Lead & _).
  subst d y. clear Run Past Mark Earlier.
  destruct Link as
    [T rs g p id t slot tag k Addr Id
    |T rs g p id t slot tag k x index Addr Id
    | | |T slot tag t keys g p q ix id args raw x k Addr Order Key Tabled Keys Map Object Got Fit Args Coerce
    |slot tag t dt key p g k Addr Table Depth Rows Keys Fit Map Object
    |a slot tag t addr idx ix w sign v budget fields k Addr Tabled Read Obj Key Index Fit Limit Valid
    |a ds L G budget st rs slot tag t w sign v addr idx g x te seq limit k q tg Addr Terms
        Physical Builder Room Bound Table Kept Map Fit Key Expr Held
    | | | ];try discriminate Put.
  - destruct Id as [-> | [-> | ->]];discriminate.
  - destruct Id as [-> | [-> | ->]];discriminate.
  - intros T' _. left. unfold NativeUnrTableRegionUpdate.ordinary.
    destruct (same_place p (field (root p))) eqn:Here;[|reflexivity].
    assert (Number : put_number id = true) by (destruct Args;reflexivity).
    destruct (launch_keys _ _ _ _ _ id p (RLoc q :: args) k Ow Lead Number (NativeUnrTableDonors.place_paths _ _ Here)) as [_ KeysAt].
    destruct (KeysAt q args eq_refl) as [Whole (v & start & Born & Kind)].
    pose proof (key_not_index _ _ _ _ _ Check Ow Born Kind) as Safe.
    change (qualifies non_index (fetch (memory state) (at_cell (root q))) = true) in Safe.
    rewrite <- Whole,Got in Safe. discriminate.
  - intros T' _. left. unfold NativeUnrTableRegionUpdate.ordinary.
    destruct (same_place p (field (root p))) eqn:Here;[|reflexivity].
    destruct (launch_keys _ _ _ _ _ 136%positive p _ k Ow Lead eq_refl (NativeUnrTableDonors.place_paths _ _ Here)) as [Bad _].
    discriminate.
  - intros T' _. left. unfold NativeUnrTableRegionUpdate.ordinary, same_place. cbn [root NativeCxxValue.member at_cell].
    now rewrite Nat.eqb_refl.
  - intros T' _. right. exists rs. exact (map_fetch _ _ _ _ _ Map).
Qed.

Theorem table_refined_from_ownership : owned_receivers -> m7 host.
Proof. intro Inputs. exact (NativeUnrTableSecured.from_launches Inputs launched_cache). Qed.
