(* The visible part of the store starts at actual argument paths, not
   the roots of their owners. Fresh automatics join that part. A span
   can name the base of a buffer, but ordinary references to its whole
   are excluded by O.refs. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeCxxFrames NativeCxxHeapLogic NativeCxxOperands
  NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelEncoding
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferInput NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferRoots
  NativeUnrBufferDimensions NativeUnrBufferUnwind.
From CppL Require NativeUnrBufferTags NativeUnrBufferEvidence.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition visible i p := next (store_at i) <= root p \/ under_argument i p.
Definition points i v :=
  match v with
  | VPtr (Some q) | VRef q | VSpan q _ _ | VIter q _ => visible i q
  | _ => True
  end.

Definition fits_count i v := forall m, size_of v = Some m ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (convert (KU 64) (Z.of_nat m)) = true.

(* The ordinary view records the places that can be read. The second
   view additionally tracks the destinations of stored reference members
   and iterators. Neither a raw pointer nor a span grants write access. *)
Inductive link_policy := ReadLinks | WriteLinks.
Existing Class link_policy.
#[global] Instance ordinary_links : link_policy | 100 := ReadLinks.

Section Links.
Context {policy : link_policy}.

Definition link_right W v :=
  match policy with
  | ReadLinks => O.refs W v
  | WriteLinks =>
      match v with
      | VRef _ | VIter _ _ => O.frees W v
      | _ => O.refs W v
      end
  end.

Lemma link_later : forall W W' v, O.later W W' -> link_right W v -> link_right W' v.
Proof.
  intros * Step. unfold link_right. destruct policy; [exact (O.refs_later _ _ _ Step)|].
  destruct v; first [apply (O.refs_later _ _ _ Step) | apply (O.frees_later _ _ _ Step)].
Qed.

Lemma link_set : forall W st w v u, step_set st w v = Some u ->
  link_right W v -> link_right W u.
Proof.
  intros * Put H. unfold link_right in *. destruct policy; [exact (O.refs_set _ _ _ _ _ Put H)|].
  pose proof (proj1 (O.step_set_nodes _ _ _ _ Put)) as Alike.
  destruct u; first [exact I|exact (match Alike with end)].
Qed.

Definition valid_node i W v :=
  link_right W v /\ points i v /\
    forall w, step_get (PField F_facts) v = Some w -> fits_count i w.
Definition valid i W := O.every (valid_node i W).

Lemma valid_pair : forall i W a b, valid_node i W (VPair a b).
Proof. intros. split; [unfold link_right; destruct policy; exact I|]. split; [exact I|]. intros w G. discriminate. Qed.

Lemma valid_get : forall i W path v x, valid i W v -> path_get path v = Some x -> valid i W x.
Proof. intros. eapply O.every_path_get; [apply valid_pair|eassumption|assumption]. Qed.

(* value_parts omits the children of VInit and VUnexpected, while
   value_all omits map rows. nodes traverses all three. *)
Lemma inside_nodes : forall v x, In x (O.nodes v) -> incl (O.nodes x) (O.nodes v).
Proof.
  fix descend 1.
  intros [k z|e z|s|c fs|t xs|t [v|]|t e g v|v|j v|[v|]|o|ord kt vt rs|q|q|q fi co|q j|c|xs| | |k]
    x [<-|H]; try apply incl_refl; try contradiction; apply incl_tl;
    try exact (descend v x H).
  - induction fs as [|[f w] fs IH]; [contradiction|]. cbn [flat_map snd] in H.
    apply in_app_or in H as [Here|There]; [apply incl_appl; exact (descend w x Here)|apply incl_appr; exact (IH There)].
  - induction xs as [|w xs IH]; [contradiction|]. cbn [flat_map] in H.
    apply in_app_or in H as [Here|There]; [apply incl_appl; exact (descend w x Here)|apply incl_appr; exact (IH There)].
  - induction rs as [|[a b] rs IH]; [contradiction|]. cbn [flat_map fst snd] in H.
    apply in_app_or in H as [Here|There]; [apply incl_appl|apply incl_appr; exact (IH There)].
    apply in_app_or in Here as [A|B]; [apply incl_appl; exact (descend a x A)|apply incl_appr; exact (descend b x B)].
  - induction xs as [|w xs IH]; [contradiction|]. cbn [flat_map] in H.
    apply in_app_or in H as [Here|There]; [apply incl_appl; exact (descend w x Here)|apply incl_appr; exact (IH There)].
Qed.

Lemma valid_incoming : forall i W v, incoming i v -> valid i W v.
Proof.
  intros i W v [Tree Sizes] x InX. pose proof (Tree _ InX) as T.
  split; [|split].
  - unfold link_right. destruct policy; [exact (proj1 (proj1 (incoming_strict i v W (conj Tree Sizes))) _ InX)|].
    destruct x; try exact I; try contradiction.
    match goal with o : option place |- _ => destruct o; [contradiction|exact I] end.
  - destruct x; try exact I; try contradiction.
    match goal with o : option place |- _ => destruct o; [contradiction|exact I] end.
  - intros w Get m. exact (incoming_room _ _ _ m
      (conj (fun y H => Tree _ (inside_nodes _ _ InX y H))
        (fun y H => Sizes _ (inside_nodes _ _ InX y H))) Get).
Qed.

Lemma points_set : forall i st w v u, step_set st w v = Some u -> points i u.
Proof.
  intros * Put. pose proof (proj1 (O.step_set_nodes _ _ _ _ Put)) as Alike.
  destruct u; first [exact I|exact (match Alike with end)].
Qed.

Lemma valid_update : forall i W st w v u,
  step_set st w v = Some u -> valid i W v -> valid i W w ->
  (st = PField F_facts -> fits_count i w) -> valid i W u.
Proof.
  intros * Put V A Fits x Here.
  destruct (proj2 (O.step_set_nodes _ _ _ _ Put) x Here) as [<-|Both].
  - destruct (V v (O.nodes_self _)) as [Refs [_ Field]].
    split; [exact (link_set _ _ _ _ _ Put Refs)|].
    split; [exact (points_set _ _ _ _ _ Put)|]. intros z Get.
    destruct (step_same (PField F_facts) st) eqn:S.
    + apply step_same_iff in S. subst st. rewrite (selector_readback _ _ _ _ Put) in Get.
      injection Get as <-. exact (Fits eq_refl).
    + rewrite (selector_sibling _ _ _ _ Put _) in Get; [exact (Field _ Get)|].
      intros Eq. rewrite (proj2 (step_same_iff _ _) Eq) in S. discriminate.
  - apply in_app_or in Both as [B|B]; [exact (A _ B)|exact (V _ B)].
Qed.

(* Only replacing the facts field itself can introduce a new count.
   Editing a descendant keeps the length, even for a projected map row. *)
Definition leaf_count i route w :=
  forall prefix, route = prefix ++ [PField F_facts] -> fits_count i w.

Lemma valid_write : forall i W route w v u,
  path_set route w v = Some u -> valid i W v -> valid i W w ->
  leaf_count i route w -> valid i W u.
Proof.
  intros i W route. induction route as [|st tail IH]; intros w v u Put V A Leaf.
  - injection Put as <-. exact A.
  - apply path_write_parts in Put as (x & y & Get & SetAt & Put).
    refine (valid_update _ _ _ _ _ _ Put V (IH _ _ _ SetAt _ A _) _).
    + exact (O.every_step_get _ (valid_pair _ _) _ _ _ Get V).
    + intros prefix Eq. apply (Leaf (st::prefix)). now rewrite Eq.
    + intros ->. destruct tail as [|h tail].
      * injection SetAt as <-. exact (Leaf [] eq_refl).
      * apply path_write_parts in SetAt as (a & b & _ & _ & SetAt).
        intros m Size. rewrite (size_after_part _ _ _ _ SetAt) in Size.
        exact (proj2 (proj2 (V v (O.nodes_self _))) _ Get m Size).
Qed.

Lemma valid_projected : forall i W st w, valid i W w -> valid i W (projected_write st w).
Proof.
  intros i W st w V. destruct st; try exact V. destruct w; try exact V.
  destruct fields as [|[f a] [|[g b] [|extra fs]]]; try exact V.
  intros x [<-|Here]; [apply valid_pair|]. exact (V x (or_intror Here)).
Qed.

(* The owner may contain arbitrary other values. Require validity
   only where the observation path already had a readable value. *)
Theorem visible_overlap : forall i W route w v u,
  path_set route w v = Some u -> valid i W w -> leaf_count i route w ->
  forall q y, path_get q u = Some y ->
    (forall x, path_get q v = Some x -> valid i W x) -> valid i W y.
Proof.
  intros i W route. induction route as [|st tail IH]; intros w v u Put A Leaf q y Read Old.
  - injection Put as <-. exact (valid_get _ _ _ _ _ A Read).
  - destruct q as [|b q].
    + injection Read as <-. exact (valid_write _ _ _ _ _ _ Put (Old _ eq_refl) A Leaf).
    + apply path_write_parts in Put as (x & z & Get & SetAt & Put).
      cbn [path_get] in Read, Old.
      destruct (step_same b st) eqn:S.
      * apply step_same_iff in S. subst b. rewrite Get in Old.
        destruct tail as [|h tail].
        -- injection SetAt as <-. rewrite (selector_readback _ _ _ _ Put) in Read.
           exact (valid_get _ _ _ _ _ (valid_projected _ _ st _ A) Read).
        -- rewrite (written_child st v x (h::tail) w z u (ltac:(discriminate)) Get SetAt Put) in Read.
           refine (IH _ _ _ SetAt A _ q y Read Old).
           intros prefix Eq. apply (Leaf (st::prefix)). now rewrite Eq.
      * rewrite (selector_sibling _ _ _ _ Put _) in Read; [exact (Old _ Read)|].
        intros Eq. rewrite (proj2 (step_same_iff _ _) Eq) in S. discriminate.
Qed.

Definition locals_ok i W := NativeUnrBufferTags.tagged_with
  (fun _ c => valid i W (contents c)) (Nat.leb (next (store_at i))).
Definition on_inputs i (P : list NativeCxxValue.step -> value -> Prop) M :=
  forall p v, under_argument i p -> fetch M p = Some v -> P (NativeCxxValue.path p) v.

Lemma inputs_written_from : forall i P M b p w N,
  on_inputs i P M -> assign b M p w = Some N ->
  (forall c u, lookup (root p) M = Some c -> path_set (NativeCxxValue.path p) w (contents c) = Some u ->
    forall q y, path_get q u = Some y -> (forall x, path_get q (contents c) = Some x -> P q x) -> P q y) ->
  on_inputs i P N.
Proof.
  intros * Old Put At. unfold assign in Put.
  destruct (lookup _ M) as [cl|] eqn:Found; [|discriminate].
  destruct (current _ _); [|discriminate].
  destruct (path_set _ _ _) as [u|] eqn:Write; [|discriminate]. injection Put as <-.
  intros q y Under Read. destruct (Nat.eq_dec (root q) (root p)) as [Eq|Diff].
  - unfold fetch in Read. rewrite Eq, (lookup_update_same _ _ _ _ Found) in Read.
    destruct (current _ _); [|discriminate].
    refine (At _ _ eq_refl Write (NativeCxxValue.path q) _ Read _).
    intros x Get. apply (Old (Place (root q) None (NativeCxxValue.path q)) x Under).
    unfold fetch. cbn [root]. rewrite Eq, Found. exact Get.
  - apply (Old q y Under). unfold fetch in *. now rewrite (lookup_update_other _ _ _ _ Diff) in Read.
Qed.

Lemma inputs_written : forall i P M b p w N,
  on_inputs i P M -> assign b M p w = Some N ->
  (forall v u, path_set (NativeCxxValue.path p) w v = Some u ->
    forall q y, path_get q u = Some y -> (forall x, path_get q v = Some x -> P q x) -> P q y) ->
  on_inputs i P N.
Proof.
  intros * Old Put At. refine (inputs_written_from _ _ _ _ _ _ _ Old Put _).
  intros * _ Write. exact (At _ _ Write).
Qed.

Definition visible_heap i W M := locals_ok i W M /\
  on_inputs i (fun _ => valid i W) M.

Lemma argument_low : forall i p, checking i -> owed i -> under_argument i p ->
  root p < next (store_at i).
Proof.
  intros * Check Ow (q & path & Here & -> & _).
  destruct (argument_at _ _ Check Ow Here) as (v & Read & _).
  exact (fetch_root _ _ _ _ Read (initial_below _ Check Ow)).
Qed.

Lemma inputs_begin : forall i P s v, checking i -> owed i ->
  next (store_at i) <= next s -> on_inputs i P (memory s) -> on_inputs i P (memory (born v s)).
Proof.
  intros * Check Ow Bound Old p w Under Read. apply (Old _ _ Under).
  unfold fetch in *. cbn [born memory lookup] in Read.
  destruct (Nat.eqb_spec (root p) (next s)) as [Same|]; [|exact Read].
  pose proof (argument_low _ _ Check Ow Under) as Lt. rewrite Same in Lt.
  exact (False_rect _ (proj1 (Nat.lt_nge _ _) Lt Bound)).
Qed.

Lemma inputs_release : forall i P a s t, checking i -> owed i ->
  next (store_at i) <= a -> on_inputs i P (memory s) -> release a s = Some t ->
  on_inputs i P (memory t).
Proof.
  intros * Check Ow Bound Old Drop p v Under Read. apply (Old _ _ Under). unfold fetch in *.
  assert (Apart : root p <> a).
  { intro Eq. rewrite <- Eq in Bound. exact (proj1 (Nat.lt_nge _ _) (argument_low _ _ Check Ow Under) Bound). }
  now rewrite (NativeUnrBufferEvidence.release_spares _ _ _ _ Drop Apart) in Read.
Qed.

Theorem heap_entry : forall i W, checking i -> owed i ->
  visible_heap i W (memory (store_at i)).
Proof.
  intros * Check Ow. split.
  - intros a c InM New. apply Nat.leb_le in New. exfalso.
    exact (proj1 (Nat.lt_nge _ _) (checking_below _ Check Ow a (in_map fst _ _ InM)) New).
  - intros p v Under Read. apply valid_incoming.
    exact (below_argument _ _ _ _ Check Ow (extends_refl _) Under Read).
Qed.

Theorem visible_fetch : forall i W M p v, visible_heap i W M ->
  visible i p -> fetch M p = Some v -> valid i W v.
Proof.
  intros * [Fresh Args] [New|Under] Read; [|exact (Args _ _ Under Read)].
  unfold fetch in Read. destruct (lookup _ M) as [c|] eqn:Found; [|discriminate].
  destruct (current p c); [|discriminate].
  exact (valid_get _ _ _ _ _ (Fresh _ _ (O.lookup_in _ _ _ Found) (proj2 (Nat.leb_le _ _) New)) Read).
Qed.

Theorem visible_count : forall i W M q v, visible_heap i W M -> visible i q ->
  fetch M (NativeCxxValue.member q F_facts) = Some v -> fits_count i v.
Proof.
  intros * Heap Seen Read. destruct (parent_read _ _ _ _ Read) as (u & Parent & Get).
  exact (proj2 (proj2 (visible_fetch _ _ _ _ _ Heap Seen Parent u (O.nodes_self _))) v Get).
Qed.

Lemma update_member : forall a c M, incl (update a c M) ((a,c)::M).
Proof.
  intros a c M. induction M as [|[b d] M IH]; intros z I; [contradiction|].
  cbn [update] in I. destruct (Nat.eqb_spec a b) as [->|Diff].
  - destruct I as [<-|I]; [left; reflexivity|right; right; exact I].
  - destruct I as [<-|I]; [right; left; reflexivity|].
    destruct (IH z I) as [Eq|Old]; [left; exact Eq|right; right; exact Old].
Qed.

Theorem heap_assignment : forall i W M b p w N,
  visible_heap i W M -> assign b M p w = Some N ->
  valid i W w -> leaf_count i (NativeCxxValue.path p) w ->
  visible_heap i W N.
Proof.
  intros * [New Args] Put A Leaf. split.
  2: { refine (inputs_written _ _ _ _ _ _ _ Args Put _).
       intros * Write. exact (visible_overlap _ _ _ _ _ _ Write A Leaf). }
  unfold assign in Put.
  destruct (lookup _ M) as [cl|] eqn:Found; [|discriminate].
  destruct (current _ _); [|discriminate].
  destruct (path_set _ _ _) as [u|] eqn:Write; [|discriminate]. injection Put as <-.
  intros a c Here Fresh.
  destruct (update_member _ _ _ _ Here) as [Eq|Old]; [|exact (New _ _ Old Fresh)].
  injection Eq as <- <-.
  exact (valid_write _ _ _ _ _ _ Write (New _ _ (O.lookup_in _ _ _ Found) Fresh) A Leaf).
Qed.

Theorem heap_begin : forall i W s v, checking i -> owed i ->
  next (store_at i) <= next s -> visible_heap i W (memory s) -> valid i W v ->
  visible_heap i W (memory (born v s)).
Proof.
  intros * Check Ow Bound [New Args] A. split.
  - intros a c [Eq|Old] Fresh; [injection Eq as <- <-; exact A|exact (New _ _ Old Fresh)].
  - exact (inputs_begin _ _ _ _ Check Ow Bound Args).
Qed.

Theorem heap_release : forall i W a s t, checking i -> owed i ->
  next (store_at i) <= a -> visible_heap i W (memory s) -> release a s = Some t ->
  visible_heap i W (memory t).
Proof.
  intros * Check Ow Bound [New Args] Drop. split.
  - exact (NativeUnrBufferTags.preserve_release _ _ _ _ _ New Drop).
  - exact (inputs_release _ _ _ _ _ Check Ow Bound Args Drop).
Qed.
End Links.
