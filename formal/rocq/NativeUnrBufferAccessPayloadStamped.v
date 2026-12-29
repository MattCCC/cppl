(* A projection through a fresh proposition's variant carries its
   generation. A structural write invalidates that stamp. An exchange
   has the birth of a container and a constructor never writes node. *)
From Stdlib Require Import List Arith Bool ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxMachine
  NativeCxxOperands NativeCxxHeapLogic
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeKernelSelectorReplacement NativeKernelPathReplacement
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferWorld NativeUnrBufferOrigins NativeUnrBufferDirect NativeUnrBufferRoots
  NativeUnrBufferUnwind NativeUnrBufferCountOrigin NativeUnrBufferGeneration NativeUnrBufferRecovery
  NativeUnrBufferRepairShape NativeUnrBufferStoreSites NativeUnrBufferMoveView
  NativeUnrBufferPlacement NativeUnrBufferDamage NativeUnrBufferExchangeRoots
  NativeUnrBufferProjections NativeUnrBufferReview
  NativeUnrBufferConstruction NativeUnrBufferContainerView NativeUnrBufferOperandOrigin
  NativeUnrBufferVisible NativeUnrBufferLinks NativeUnrBufferLexical NativeUnrBufferGrants
  NativeUnrBufferAgreement NativeUnrBufferClosures NativeUnrBufferSelected
  NativeUnrBufferSelectorPointer NativeUnrBufferAccessPayload NativeUnrBufferAccessPayloadData.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition initial_root a := Place a (Some 0) [].

Definition object_or_moved v :=
  match v with VObj _ _ | VMoved => true | _ => false end.
Definition through_node suffix v :=
  object_or_moved v && qualifies data_node (path_get (PField F_node :: suffix) v).

Lemma data_change : forall path old w v u,
  changed old false w -> path_get path v = Some old -> path_set path w v = Some u ->
  forall q, qualifies data_node (path_get q v) = true ->
    qualifies data_node (path_get q u) = true.
Proof.
  intros * Op Get Put q Good.
  assert (Clean : qualifies payload_node (path_get q v) = true).
  { destruct (path_get q v); [exact (proj1 (andb_prop _ _ Good))|reflexivity]. }
  pose proof (payload_replacement _ _ _ _ _ Op Get Put q Clean) as Remains.
  destruct (path_get q u) as [y|] eqn:Now; [|reflexivity].
  apply andb_true_intro. split; [exact Remains|].
  destruct (nonstructural _ _ Op) as [[Leaf Same]|[_ ->]].
  - pose proof (path_views _ _ _ _ _ Get Put Leaf Same q) as View.
    rewrite Now in View. destruct (path_get q v) as [x|]; [|discriminate].
    injection View as _ _ Eq _. rewrite <- Eq. exact (proj2 (andb_prop _ _ Good)).
  - destruct (path_move _ _ _ _ Get Put _ _ Now) as (x & Before & [View|(fs & -> & _ & ->)]).
    + rewrite Before in Good. injection View as _ _ Eq _. rewrite <- Eq.
      exact (proj2 (andb_prop _ _ Good)).
    + reflexivity.
Qed.

Lemma inside_object : forall st rest v w u,
  object_or_moved v = true -> path_set (st :: rest) w v = Some u ->
  object_or_moved u = true.
Proof.
  intros * Tag Put. apply path_write_parts in Put as (x & y & Read & _ & Put).
  destruct v; try discriminate Tag; destruct st; try discriminate Read.
  cbn [step_set] in Put. destruct (field_set _ _ _); [now injection Put as <-|discriminate].
Qed.

Lemma change_object : forall q v old w u, changed old false w ->
  path_get q v = Some old -> path_set q w v = Some u ->
  object_or_moved v = true -> object_or_moved u = true.
Proof.
  intros [|st tail] v old w u Op Read Put Tag; [|exact (inside_object _ _ _ _ _ Tag Put)].
  injection Put as <-. injection Read as <-.
  destruct (nonstructural _ _ Op) as [[_ [Leaf _]]|[_ ->]].
  - destruct v; first [discriminate Tag|discriminate Leaf].
  - destruct v; try discriminate Tag; try reflexivity.
    cbn [moved_from]. destruct (Pos.eqb _ _); reflexivity.
Qed.

Lemma different_field : forall f v w u suffix, f <> F_node ->
  path_set [PField f] w v = Some u ->
  through_node suffix v = true -> through_node suffix u = true.
Proof.
  intros * Other Put Good. unfold through_node in Good |- *.
  apply andb_prop in Good as [Tag Good]. rewrite (inside_object _ _ _ _ _ Tag Put).
  apply path_write_parts in Put as (x & y & _ & _ & Put).
  cbn [path_get] in Good |- *.
  rewrite (selector_sibling _ _ _ _ Put (PField F_node)); [exact Good|].
  intro Eq. injection Eq as E. congruence.
Qed.

Lemma exchange_container : forall i target path a s c,
  checking i -> owed i -> linear i target path -> owned_on i path a ->
  O.store_of (snd (snd target)) = Some s -> lookup a (memory s) = Some c ->
  container_value (contents c).
Proof.
  intros * Check Ow [Along _] [_ (v & k & K & t & Tag & (G & sigma & y & There) & Time & _)].
  destruct (Along _ _ There) as [Run [Edge Tail]].
  apply (allocated_container _ _ _ v k Check Ow Tag).
  exists G,sigma,K,t. split; [exact Run|]. split; [exact Time|].
  destruct y as [H d]. destruct Edge as [Eq (resp & e & Step)].
  cbn [fst snd] in Eq,Step. injection Step as _ <-. subst H a. exact Tail.
Qed.

Lemma stamped_change : forall i G sigma K s p w k N v suffix, checking i -> owed i ->
  led i G (sigma,Running (Write false p w k) K s) ->
  lookup (root p) (memory s) = Some (Cell 0 v) ->
  assign false (memory s) p w = Some N -> ~ extends (memory s) N ->
  through_node suffix v = true -> forall u, path_set (NativeCxxValue.path p) w v = Some u ->
  through_node suffix u = true.
Proof.
  intros * Check Ow Run Here Put Diff Good u SetAt.
  destruct (inspected_prefix _ _ _ Check Ow Run) as (path & Whole & Prev).
  specialize (Prev _ (checked_uses _ _ _ Check Ow Whole)).
  destruct (@AfterArguments.changed_store i (TraceExchange (owned_on i path))
    _ _ _ _ _ _ _ _ Ow Run Put Diff Prev) as (H & _ & fresh & Code & _ & _ & Read & _).
  assert (Foreign : forall q, root q = root p ->
    ~ @swap_target (TraceExchange (owned_on i path)) q).
  { intros q Root Hit. pose proof (proj2 (Hit eq_refl)) as Home. rewrite Root in Home.
    pose proof (exchange_container _ _ _ _ _ _ Check Ow Whole Home eq_refl Here) as Container.
    unfold through_node in Good. apply andb_prop in Good as [Tag _].
    destruct v; first [discriminate Tag|contradiction]. }
  destruct Code as [[Site _]|(q & x & r & Seen & Flag & Index & Ret)].
  - remember false as flag eqn:Flag in Site.
    destruct Site as [p w TypeOf _|p f w Born Key _|b p old w Seen Op _|q x Seen Index].
    + discriminate.
    + refine (different_field f v w u suffix _ _ Good).
      * intro Eq. subst f. discriminate Key.
      * cbn [NativeCxxValue.member NativeCxxValue.path] in SetAt.
        rewrite (proj2 Born) in SetAt. exact SetAt.
    + pose proof (Read _ _ Seen) as Got. unfold fetch in Got. rewrite Here in Got.
      destruct (current _ _) eqn:Ok; [|discriminate Got].
      cbn [contents] in Got. rewrite Flag in Op. unfold through_node in Good |- *.
      apply andb_prop in Good as [Tag Good]. apply andb_true_intro.
      exact (conj (change_object _ _ _ _ _ Op Got SetAt Tag)
        (data_change _ _ _ _ _ Op Got SetAt _ Good)).
    + exact (False_rect _ (Foreign _ eq_refl Index)).
  - exact (False_rect _ (Foreign _ eq_refl Index)).
Qed.

Lemma stamped_write : forall i G sigma K s b p w k N suffix,
  checking i -> owed i -> led i G (sigma,Running (Write b p w k) K s) ->
  assign b (memory s) p w = Some N ->
  qualifies (through_node suffix) (fetch (memory s) (initial_root (root p))) = true ->
  qualifies (through_node suffix) (fetch N (initial_root (root p))) = true.
Proof.
  intros * Check Ow Run Put Before.
  assert (Ext : extends (memory s) N -> qualifies (through_node suffix)
    (fetch N (initial_root (root p))) = true).
  { intros Same. unfold assign in Put. destruct (lookup _ _) as [old|] eqn:Here; [|discriminate].
    unfold fetch in Before |- *. cbn [root initial_root] in Before |- *.
    rewrite Here in Before. rewrite (Same _ _ Here). exact Before. }
  destruct (qualifies (through_node suffix) (fetch N (initial_root (root p)))) eqn:After;
    [reflexivity|].
  assert (Diff : ~ extends (memory s) N) by (intro H; specialize (Ext H); congruence).
  pose proof Put as Write. unfold assign in Write.
  destruct (lookup (root p) (memory s)) as [[g v]|] eqn:Here; [|discriminate Write].
  destruct (current p _); [|discriminate Write]. cbn [contents] in Write.
  destruct (path_set _ _ _) as [u|] eqn:SetAt; [|discriminate Write].
  injection Write as <-.
  unfold fetch in Before,After. cbn [root initial_root] in Before,After.
  rewrite Here in Before. rewrite (lookup_update_same _ _ _ _ Here) in After.
  destruct b; [discriminate After|]. destruct g; [|discriminate After].
  rewrite <- After. exact (stamped_change _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Here Put Diff Before u SetAt).
Qed.

Theorem stamped_prefix : forall i z a v h suffix,
  checking i -> owed i -> through_node suffix v = true -> allocation i z a v h ->
  holds_at (initial_root a) (through_node suffix) z = true.
Proof.
  intros * Check Ow Tag (G & sigma & K & s & BeginAt & <- & Walk).
  set (u := (ghosted G (Running (Begin v h) K s),
    (sigma,Running (h (at_cell (next s))) (Automatic (next s)::K) (born v s)))) in *.
  assert (Start : prefix_at i u).
  { exact (LedNext i _ _ (reply_at (environment i) 0) (BeginCell v)
      (sigma,Running (h (at_cell (next s))) (Automatic (next s)::K) (born v s)) BeginAt eq_refl). }
  assert (Good : holds_at (initial_root (next s)) (through_node suffix) u = true).
  { change (qualifies (through_node suffix) (fetch (memory (born v s)) (initial_root (next s))) = true).
    unfold fetch. cbn [initial_root root memory born lookup]. rewrite Nat.eqb_refl. exact Tag. }
  destruct (holds_at (initial_root (next s)) (through_node suffix) z) eqn:Final; [reflexivity|].
  destruct (first_loss _ (advances i) _ _ _ Walk Good Final)
    as (x & y & Prefix & Before & Edge & After & Rest).
  destruct (suffix_later _ _ _ Check Ow (followed_before _ _ _ _ _ Prefix) Start) as [Now Later].
  pose proof (Nat.lt_le_trans _ _ _ (Nat.lt_succ_diag_r (next s)) (O.later_bound _ _ Later)) as Below.
  destruct (projection_changed i (initial_root (next s)) _ _ _ Check Ow Now Below Edge Before After)
    as (H & tau & b & p & w & k & J & t & M & -> & -> & Root & Put).
  change (root p = next s) in Root. rewrite <- Root in Before,After.
  rewrite <- After. exact (stamped_write _ _ _ _ _ _ _ _ _ _ _ Check Ow Now Put Before).
Qed.

Theorem stamped_data : forall i z a cl fs h suffix s v,
  checking i -> owed i -> allocation i z a (VObj cl fs) h -> local_data (VObj cl fs) ->
  O.store_of (snd (snd z)) = Some s ->
  fetch (memory s) (Place a (Some 0) (PField F_node :: suffix)) = Some v ->
  local_data v.
Proof.
  intros * Check Ow Born Tree At Read q w Get.
  assert (Good : through_node (suffix ++ q) (VObj cl fs) = true).
  { unfold through_node. cbn [object_or_moved andb].
    destruct (path_get (PField F_node :: suffix ++ q) (VObj cl fs)) as [x|] eqn:E;
      [exact (Tree _ _ E)|reflexivity]. }
  pose proof (stamped_prefix _ _ _ _ _ _ Check Ow Good Born) as Now.
  unfold holds_at in Now. rewrite At in Now. unfold fetch in Now,Read.
  cbn [root initial_root] in Now,Read.
  destruct (lookup a (memory s)) as [[g u]|] eqn:Look; [|discriminate Read].
  destruct g; [|discriminate Read].
  change (through_node (suffix ++ q) u = true) in Now.
  unfold through_node in Now. apply andb_prop in Now as [_ Now].
  change (path_get (PField F_node :: suffix) u = Some v) in Read.
  change (qualifies data_node (path_get ((PField F_node :: suffix) ++ q) u) = true) in Now.
  rewrite path_get_app, Read, Get in Now. exact Now.
Qed.

Lemma visible_birth : forall i z path G sigma c K s after p v source,
  checking i -> owed i -> linear i z path -> path (G,(sigma,Running c K s)) after ->
  fetch (memory s) p = Some v -> installed (on_path path) source (root p) ->
  exists h, allocation i (G,(sigma,Running c K s)) (root p) source h.
Proof.
  intros * Check Ow [Along Order] Seen Read (J & h & t & (H & tau & y & Open) & Clock).
  destruct (Along _ _ Seen) as (Run & Edge & _).
  destruct (Along _ _ Open) as (Start & Next & _).
  destruct (frames_along _ _ _ Ow Run) as (_ & (_ & _ & Below & _) & _).
  assert (Before : next s <= next t -> False).
  { intros Bound. rewrite Clock in Bound.
    rewrite (NativeUnrBufferGrants.future_absent p s Below Bound) in Read. discriminate. }
  destruct (Order _ _ _ _ Open Seen) as [Eq|[Forward|Reverse]].
  - injection Eq as E. subst t. exact (False_rect _ (Before (le_n _))).
  - exists h,H,tau,J,t. split; [exact Start|]. split; [exact Clock|].
    destruct y as [I d]. destruct Next as [Eq (a & e & Step)].
    cbn [fst snd] in Eq,Step. injection Step as _ <-. subst I. now rewrite <- Clock.
  - pose proof (rt_trans _ _ _ _ _ (rt_step _ _ _ _ Edge) Reverse) as Walk.
    exact (False_rect _ (Before (O.later_bound _ _ (proj2 (suffix_later _ _ _ Check Ow Walk Run))))).
Qed.

Theorem stamped_projection : forall z path i b cl fs suffix, checking i -> owed i ->
  linear i z path -> installed (on_path path) (VObj cl fs) b -> local_data (VObj cl fs) ->
  stamped_local path (Place b (Some 0) (PField F_node :: suffix)).
Proof.
  intros * Check Ow Whole Seen Tree. split; [reflexivity|].
  intros tail c K s v (G & sigma & after & Edge) Read.
  destruct (visible_birth _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Whole Edge Read Seen) as [h Born].
  exact (stamped_data i _ b cl fs h (suffix ++ tail) s v Check Ow Born Tree eq_refl Read).
Qed.
