(* Deep payloads of both checker vectors share a lifetime namespace. Vector
   buffers own slots; each live slot in turn owns its recursively allocated
   payload. Moving slots during growth transfers those roots without cloning
   them. A new copy is constructed before publishing a push. Allocation IDs
   are logical generation tokens, NOT C++ byte addresses. *)
From Stdlib Require Import List Bool Arith Lia Sorting.Permutation.
From CppL Require Import Syntax NativeExecution NativeRecursiveValue
  NativeRecursiveLifetime NativeLayoutInjectivity NativeStackExecution NativeAcceptance.
Import ListNotations.
Local Open Scope nat_scope.

Record frame_payloads := mkFramePayloads {
  payload_heap : recursive_heap;
  local_roots : list owned_tree;
  assumption_roots : list owned_tree
}.
Definition root_tokens (xs : list owned_tree) := concat (map tree_addresses xs).
Definition payload_tokens p := root_tokens (local_roots p) ++ root_tokens (assumption_roots p).
Definition payload_wf p := recursive_heap_wf (payload_heap p) /\
  Permutation (recursive_live (payload_heap p)) (payload_tokens p).
Definition assumption_layout (a : prop * nat) := VPair (prop_layout (fst a)) (vn (snd a)).
(* The stacks contain values in outermost-first order; roots are stored top-first. *)
Definition payload_matches p (L : list ty) (H : list (prop * nat)) :=
  map read_tree (local_roots p) = map (fun T => Some (type_layout T)) (rev L) /\
  map read_tree (assumption_roots p) = map (fun A => Some (assumption_layout A)) (rev H).
Definition empty_payloads := mkFramePayloads (mkRecursiveHeap 0 []) [] [].
Lemma empty_payloads_wf : payload_wf empty_payloads.
Proof. split; [split; constructor|constructor]. Qed.
Lemma empty_payloads_matches : payload_matches empty_payloads [] [].
Proof. split; reflexivity. Qed.
Lemma root_tokens_app : forall a b, root_tokens (a++b) = root_tokens a ++ root_tokens b.
Proof. intros. unfold root_tokens. now rewrite map_app, concat_app. Qed.
Lemma payload_nodup_right : forall (a b : list nat), NoDup (a++b) -> NoDup b.
Proof. induction a; simpl; intros b W; [exact W|inversion W; eauto]. Qed.
Lemma payload_nodup_disjoint : forall (a b : list nat), NoDup (a++b) ->
  forall x, In x a -> ~ In x b.
Proof.
  induction a as [|u a IH]; intros b W x I J; simpl in I; [contradiction|].
  simpl in W. inversion W as [|? ? Not Tail]; subst. destruct I as [<-|I].
  - apply Not. apply in_app_iff; auto.
  - eapply IH; eauto.
Qed.
Lemma payload_nodup_left : forall (a b : list nat), NoDup (a++b) -> NoDup a.
Proof.
  intros a b W. apply (payload_nodup_right b a).
  eapply Permutation_NoDup; [apply Permutation_app_comm|exact W].
Qed.
Lemma payload_root_partition : forall (roots : list owned_tree) root,
  In root roots -> exists before after, roots = before ++ root :: after.
Proof. intros. now apply in_split in H. Qed.
Lemma root_tokens_member : forall roots root a,
  In root roots -> In a (tree_addresses root) -> In a (root_tokens roots).
Proof.
  induction roots as [|u roots IH]; intros root a R A; simpl in R; [contradiction|].
  change (In a (tree_addresses u ++ root_tokens roots)). apply in_app_iff.
  destruct R as [<-|R]; [now left|right; eapply IH; eauto].
Qed.
Lemma root_tokens_nodup_root : forall roots root,
  NoDup (root_tokens roots) -> In root roots -> tree_wf root.
Proof.
  induction roots as [|u roots IH]; intros root W R; simpl in R; [contradiction|].
  change (NoDup (tree_addresses u ++ root_tokens roots)) in W.
  destruct R as [<-|R]; [eapply payload_nodup_left; exact W|].
  apply IH; [eapply payload_nodup_right; exact W|exact R].
Qed.
Lemma payload_live_root : forall p root,
  payload_wf p -> In root (local_roots p ++ assumption_roots p) -> recursive_root (payload_heap p) root.
Proof.
  intros p root [[N B] Perm] I. assert (Tokens : payload_tokens p = root_tokens (local_roots p ++ assumption_roots p)).
  { unfold payload_tokens. symmetry. apply root_tokens_app. }
  split.
  - eapply root_tokens_nodup_root; [|exact I]. rewrite <- Tokens. eapply Permutation_NoDup; eauto.
  - intros a A. eapply Permutation_in; [apply Permutation_sym; exact Perm|].
    rewrite Tokens. eapply root_tokens_member; eauto.
Qed.

(* The provisional copy is not visible until construction succeeds. A failed
   prefix is destroyed and cannot invalidate any previously published root.
   Roll back the *unpublished* generation counter on failure. *)
Definition payload_push (local : bool) (v : value_tree) budget p : outcome frame_payloads unit :=
  let h := payload_heap p in
  match bounded_allocate (recursive_next h) budget v with
  | None => Raised p AllocationFailure
  | Some root =>
      let next := mkRecursiveHeap (recursive_next h + allocation_count v)
        (recursive_live h ++ tree_addresses root) in
      Returned (if local then mkFramePayloads next (root :: local_roots p) (assumption_roots p)
                         else mkFramePayloads next (local_roots p) (root :: assumption_roots p)) tt
  end.
Theorem payload_push_success : forall local v budget p q,
  payload_wf p -> payload_push local v budget p = Returned q tt ->
  exists root, payload_wf q /\ read_tree root = Some v /\
    tree_addresses root = seq (recursive_next (payload_heap p)) (allocation_count v) /\
    recursive_next (payload_heap q) = recursive_next (payload_heap p) + allocation_count v /\
    local_roots q = (if local then root :: local_roots p else local_roots p) /\
    assumption_roots q = (if local then assumption_roots p else root :: assumption_roots p).
Proof.
  intros local v budget p q [W Perm] E. unfold payload_push in E.
  destruct (bounded_allocate (recursive_next (payload_heap p)) budget v) as [root|] eqn:C; [|discriminate].
  apply bounded_allocate_success in C as [_ ->].
  destruct local; inversion E; subst q; clear E;
    exists (allocate_tree (recursive_next (payload_heap p)) v); split.
  - split.
    + cbn [payload_heap]. rewrite allocated_tree_addresses. now apply append_fresh_heap_wf.
    + unfold payload_tokens. cbn [payload_heap recursive_live local_roots assumption_roots root_tokens map concat].
      eapply Permutation_trans; [apply Permutation_app_comm|].
      change (Permutation (tree_addresses (allocate_tree (recursive_next (payload_heap p)) v) ++ recursive_live (payload_heap p))
        ((tree_addresses (allocate_tree (recursive_next (payload_heap p)) v) ++ root_tokens (local_roots p)) ++ root_tokens (assumption_roots p))).
      rewrite <- app_assoc. apply Permutation_app_head. exact Perm.
  - repeat split; try reflexivity; [apply allocated_tree_read|apply allocated_tree_addresses].
  - split.
    + cbn [payload_heap]. rewrite allocated_tree_addresses. now apply append_fresh_heap_wf.
    + cbn [payload_heap recursive_live]. eapply Permutation_trans.
      * apply Permutation_app_tail. exact Perm.
      * unfold payload_tokens. cbn [local_roots assumption_roots root_tokens map concat].
        (* Move the new block across the assumptions only. *)
        rewrite <- app_assoc. apply Permutation_app_head, Permutation_app_comm.
  - repeat split; try reflexivity; [apply allocated_tree_read|apply allocated_tree_addresses].
Qed.
Theorem payload_push_failure : forall local v budget p q ex,
  payload_wf p -> payload_push local v budget p = Raised q ex ->
  q = p /\ ex = AllocationFailure /\ budget < allocation_count v /\
  release_since (recursive_next (payload_heap p))
    (recursive_live (payload_heap p) ++ seq (recursive_next (payload_heap p)) budget) = recursive_live (payload_heap p).
Proof.
  intros local v budget p q ex [[N B] Perm] E. unfold payload_push in E.
  destruct (bounded_allocate (recursive_next (payload_heap p)) budget v) eqn:C;
    [destruct local; discriminate|]. inversion E; subst q ex.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - exact (proj1 (bounded_allocate_failure _ _ _) C).
  - now apply release_partial_copy.
Qed.
Lemma payload_push_defined : forall local v budget p,
  exists q, payload_push local v budget p = Returned q tt \/ payload_push local v budget p = Raised q AllocationFailure.
Proof.
  intros local v budget p. unfold payload_push. destruct (bounded_allocate (recursive_next (payload_heap p)) budget v).
  - eexists; left; reflexivity.
  - eexists; right; reflexivity.
Qed.
Theorem payload_push_local_matches : forall T budget p q L H,
  payload_wf p -> payload_matches p L H -> payload_push true (type_layout T) budget p = Returned q tt ->
  payload_wf q /\ payload_matches q (L++[T]) H.
Proof.
  intros T budget p q L H W [ML MH] E.
  destruct (payload_push_success _ _ _ _ _ W E) as [r [Wq [Read [_ [_ [Loc Assum]]]]]].
  split; [exact Wq|]. unfold payload_matches. cbn in Loc,Assum. rewrite Loc,Assum,rev_app_distr.
  simpl. now rewrite Read,ML,MH.
Qed.
Theorem payload_push_assumption_matches : forall A budget p q L H,
  payload_wf p -> payload_matches p L H -> payload_push false (assumption_layout A) budget p = Returned q tt ->
  payload_wf q /\ payload_matches q L (H++[A]).
Proof.
  intros A budget p q L H W [ML MH] E.
  destruct (payload_push_success _ _ _ _ _ W E) as [r [Wq [Read [_ [_ [Loc Assum]]]]]].
  split; [exact Wq|]. unfold payload_matches. cbn in Loc,Assum. rewrite Loc,Assum,rev_app_distr.
  simpl. now rewrite Read,ML,MH.
Qed.

(* Destruction operates on the shared heap, not just the root list. The
   partition proof excludes accidentally destroying a sibling's allocation. *)
Fixpoint destroy_payload_roots (roots : list owned_tree) h : recursive_heap :=
  match roots with [] => h | r::rest => destroy_payload_roots rest (destroy_root h r) end.
Lemma destroy_payload_roots_wf : forall roots h,
  recursive_heap_wf h -> recursive_heap_wf (destroy_payload_roots roots h).
Proof. induction roots; simpl; intros h W; [exact W|apply IHroots, destroy_root_wf, W]. Qed.
Lemma destroy_payload_roots_next : forall roots h,
  recursive_next (destroy_payload_roots roots h) = recursive_next h.
Proof. induction roots; simpl; intros; [reflexivity|rewrite IHroots; reflexivity]. Qed.
Lemma destroy_payload_roots_live : forall roots h a,
  In a (recursive_live (destroy_payload_roots roots h)) <->
  In a (recursive_live h) /\ ~ In a (root_tokens roots).
Proof.
  induction roots as [|r rest IH]; intros h a; simpl; [tauto|].
  change (In a (recursive_live (destroy_payload_roots rest (destroy_root h r))) <->
    In a (recursive_live h) /\ ~ In a (tree_addresses r ++ root_tokens rest)).
  rewrite IH, destroy_root_live, in_app_iff. tauto.
Qed.
Lemma destroy_payload_partition : forall h dead keep,
  recursive_heap_wf h -> Permutation (recursive_live h) (root_tokens dead ++ keep) ->
  recursive_heap_wf (destroy_payload_roots dead h) /\
  Permutation (recursive_live (destroy_payload_roots dead h)) keep.
Proof.
  intros h dead keep W Perm. pose proof (destroy_payload_roots_wf dead h W) as W'.
  assert (N : NoDup (root_tokens dead ++ keep)) by (eapply Permutation_NoDup; [exact Perm|exact (proj1 W)]).
  split; [exact W'|]. apply NoDup_Permutation; [exact (proj1 W')|eapply payload_nodup_right; exact N|].
  intros a. rewrite destroy_payload_roots_live. split.
  - intros [I D]. assert (J : In a (root_tokens dead ++ keep)) by (eapply Permutation_in; [exact Perm|exact I]).
    apply in_app_iff in J. tauto.
  - intros I. split.
    + eapply Permutation_in; [apply Permutation_sym; exact Perm|]. apply in_app_iff; auto.
    + intro D. exact (payload_nodup_disjoint _ _ N a D I).
Qed.
Definition payload_pop (local : bool) p : option frame_payloads :=
  let roots := if local then local_roots p else assumption_roots p in
  match roots with
  | [] => None
  | r::rest => let h := destroy_root (payload_heap p) r in
      Some (if local then mkFramePayloads h rest (assumption_roots p)
                     else mkFramePayloads h (local_roots p) rest)
  end.
Theorem payload_pop_success : forall local p q,
  payload_wf p -> payload_pop local p = Some q ->
  exists r rest, payload_wf q /\
    (if local then local_roots p = r::rest /\ local_roots q = rest /\ assumption_roots q = assumption_roots p
              else assumption_roots p = r::rest /\ assumption_roots q = rest /\ local_roots q = local_roots p) /\
    recursive_next (payload_heap q) = recursive_next (payload_heap p) /\
    (forall a, In a (tree_addresses r) -> ~ In a (recursive_live (payload_heap q))).
Proof.
  intros local p q [W Perm] E. unfold payload_pop in E. destruct local.
  - destruct (local_roots p) as [|r rest] eqn:R; [discriminate|]. inversion E; subst q.
    exists r,rest. split.
    + unfold payload_wf, payload_tokens. cbn [payload_heap local_roots assumption_roots].
      change (recursive_heap_wf (destroy_root (payload_heap p) r) /\
        Permutation (recursive_live (destroy_root (payload_heap p) r)) (root_tokens rest ++ root_tokens (assumption_roots p))).
      apply (destroy_payload_partition (payload_heap p) [r] (root_tokens rest ++ root_tokens (assumption_roots p)) W).
      unfold payload_tokens in Perm. rewrite R in Perm.
      change (Permutation (recursive_live (payload_heap p))
        ((tree_addresses r ++ root_tokens rest) ++ root_tokens (assumption_roots p))) in Perm.
      change (Permutation (recursive_live (payload_heap p))
        ((tree_addresses r ++ []) ++ (root_tokens rest ++ root_tokens (assumption_roots p)))).
      rewrite app_nil_r, app_assoc. exact Perm.
    + repeat split; try reflexivity. intros a A. now apply destroy_root_invalidates.
  - destruct (assumption_roots p) as [|r rest] eqn:R; [discriminate|]. inversion E; subst q.
    exists r,rest. split.
    + unfold payload_wf, payload_tokens. cbn [payload_heap local_roots assumption_roots].
      change (recursive_heap_wf (destroy_root (payload_heap p) r) /\
        Permutation (recursive_live (destroy_root (payload_heap p) r)) (root_tokens (local_roots p) ++ root_tokens rest)).
      apply (destroy_payload_partition (payload_heap p) [r] (root_tokens (local_roots p) ++ root_tokens rest) W).
      unfold payload_tokens in Perm. rewrite R in Perm.
      change (Permutation (recursive_live (payload_heap p))
        (root_tokens (local_roots p) ++ (tree_addresses r ++ root_tokens rest))) in Perm.
      change (Permutation (recursive_live (payload_heap p))
        ((tree_addresses r ++ []) ++ (root_tokens (local_roots p) ++ root_tokens rest))).
      rewrite app_nil_r. eapply Permutation_trans; [exact Perm|].
      rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
    + repeat split; try reflexivity. intros a A. now apply destroy_root_invalidates.
Qed.
Lemma rev_removelast_payload : forall A (xs : list A), rev (removelast xs) = tl (rev xs).
Proof.
  intros A xs. induction xs using rev_ind; [reflexivity|].
  rewrite stack_removelast_snoc, rev_app_distr. reflexivity.
Qed.
Theorem payload_pop_local_matches : forall p L H,
  payload_wf p -> payload_matches p L H -> L <> [] ->
  exists q, payload_pop true p = Some q /\ payload_wf q /\ payload_matches q (removelast L) H.
Proof.
  intros p L H W [ML MH] N. destruct (local_roots p) as [|r rest] eqn:R.
  - exfalso. apply N. apply (f_equal (@length (option value_tree))) in ML. rewrite !map_length,rev_length in ML. destruct L; [reflexivity|simpl in ML; lia].
  - eexists. assert (E : payload_pop true p = Some (mkFramePayloads (destroy_root (payload_heap p) r) rest (assumption_roots p)))
      by (unfold payload_pop; now rewrite R).
    split; [exact E|]. split.
    + destruct (payload_pop_success _ _ _ W E) as [? [? [Q _]]]. exact Q.
    + unfold payload_matches. cbn. split; [|exact MH]. rewrite rev_removelast_payload.
      apply (f_equal (@tl (option value_tree))) in ML. simpl in ML.
      destruct (rev L); simpl in *; exact ML.
Qed.
Theorem payload_pop_assumption_matches : forall p L H,
  payload_wf p -> payload_matches p L H -> H <> [] ->
  exists q, payload_pop false p = Some q /\ payload_wf q /\ payload_matches q L (removelast H).
Proof.
  intros p L H W [ML MH] N. destruct (assumption_roots p) as [|r rest] eqn:R.
  - exfalso. apply N. apply (f_equal (@length (option value_tree))) in MH. rewrite !map_length,rev_length in MH. destruct H; [reflexivity|simpl in MH; lia].
  - eexists. assert (E : payload_pop false p = Some (mkFramePayloads (destroy_root (payload_heap p) r) (local_roots p) rest))
      by (unfold payload_pop; now rewrite R).
    split; [exact E|]. split.
    + destruct (payload_pop_success _ _ _ W E) as [? [? [Q _]]]. exact Q.
    + unfold payload_matches. cbn. split; [exact ML|]. rewrite rev_removelast_payload.
      apply (f_equal (@tl (option value_tree))) in MH. simpl in MH.
      destruct (rev H); simpl in *; exact MH.
Qed.
Definition payload_clear_locals p := mkFramePayloads
  (destroy_payload_roots (local_roots p) (payload_heap p)) [] (assumption_roots p).
Theorem payload_clear_matches : forall p L H,
  payload_wf p -> payload_matches p L H ->
  payload_wf (payload_clear_locals p) /\ payload_matches (payload_clear_locals p) [] H.
Proof.
  intros p L H [W Perm] [_ MH]. split.
  - exact (destroy_payload_partition (payload_heap p) (local_roots p) (root_tokens (assumption_roots p)) W Perm).
  - split; [reflexivity|exact MH].
Qed.
Definition payload_retire p := mkFramePayloads
  (destroy_payload_roots (local_roots p ++ assumption_roots p) (payload_heap p)) [] [].
Theorem payload_retire_clean : forall p,
  payload_wf p -> payload_wf (payload_retire p) /\
  recursive_live (payload_heap (payload_retire p)) = [] /\
  recursive_next (payload_heap (payload_retire p)) = recursive_next (payload_heap p).
Proof.
  intros p [W Perm]. assert (D : Permutation (recursive_live (payload_heap p))
    (root_tokens (local_roots p ++ assumption_roots p) ++ [])).
  { rewrite app_nil_r, root_tokens_app. exact Perm. }
  destruct (destroy_payload_partition _ _ _ W D) as [Well Empty].
  split; [exact (conj Well Empty)|]. split.
  - destruct (recursive_live (payload_heap (payload_retire p))) as [|a rest] eqn:E; [reflexivity|].
    exfalso. change (Permutation (recursive_live (payload_heap (payload_retire p))) []) in Empty.
    rewrite E in Empty. apply Permutation_length in Empty. simpl in Empty. lia.
  - apply destroy_payload_roots_next.
Qed.
Theorem payload_assumption_read : forall p L H i A,
  payload_wf p -> payload_matches p L H -> nth_error (rev H) i = Some A ->
  exists root, nth_error (assumption_roots p) i = Some root /\
    read_live_tree (payload_heap p) root = Some (assumption_layout A).
Proof.
  intros p L H i A W [_ MH] N.
  apply (f_equal (fun xs => nth_error xs i)) in MH. rewrite !nth_error_map,N in MH.
  destruct (nth_error (assumption_roots p) i) as [r|] eqn:R; [|discriminate].
  simpl in MH. injection MH as Read. exists r. split; [reflexivity|].
  apply live_read_exact. split; [|exact Read]. apply payload_live_root; [exact W|].
  apply in_app_iff. right. eapply nth_error_In; exact R.
Qed.

Theorem payload_local_read : forall p L H i T,
  payload_wf p -> payload_matches p L H -> nth_error (rev L) i = Some T ->
  exists root, nth_error (local_roots p) i = Some root /\
    read_live_tree (payload_heap p) root = Some (type_layout T).
Proof.
  intros p L H i T W [ML _] N.
  apply (f_equal (fun xs => nth_error xs i)) in ML. rewrite !nth_error_map,N in ML.
  destruct (nth_error (local_roots p) i) as [r|] eqn:R; [|discriminate].
  simpl in ML. injection ML as Read. exists r. split; [reflexivity|].
  apply live_read_exact. split; [|exact Read]. apply payload_live_root; [exact W|].
  apply in_app_iff. left. eapply nth_error_In; exact R.
Qed.

(* Actual value reads from a represented frame cannot consult a dead payload.
   These predicates also reject inconsistent externally supplied states. *)
Fixpoint read_payload_list {A} (layout : A -> value_tree) heap roots values : bool :=
  match roots, values with
  | [], [] => true
  | root::rest, x::xs => live_matches heap root (layout x) && read_payload_list layout heap rest xs
  | _, _ => false end.
Theorem read_payload_list_complete : forall A (layout : A -> value_tree) heap roots (values : list A),
  map read_tree roots = map (fun a => Some (layout a)) values ->
  (forall root, In root roots -> recursive_root heap root) ->
  read_payload_list layout heap roots values = true.
Proof.
  intros A layout heap roots. induction roots as [|r roots IH]; intros [|x xs] M W;
    cbn [map read_payload_list] in *; try discriminate; [reflexivity|].
  assert (Read : read_tree r = Some (layout x)) by congruence.
  assert (Tail : map read_tree roots = map (fun a => Some (layout a)) xs) by congruence.
  apply andb_true_iff. split.
  - apply live_matches_exact, live_read_exact. split; [apply W; now left|exact Read].
  - apply IH; [exact Tail|]. intros root R. apply W; now right.
Qed.
Theorem read_payload_list_exact : forall A (layout : A -> value_tree) heap roots (values : list A),
  read_payload_list layout heap roots values = true ->
  Forall2 (fun r x => read_live_tree heap r = Some (layout x)) roots values.
Proof.
  intros A layout heap roots. induction roots as [|r roots IH]; intros [|x xs] E;
    cbn [read_payload_list] in E; try discriminate; [constructor|].
  apply andb_true_iff in E as [R Rest]. constructor; [now apply live_matches_exact|now apply IH].
Qed.
Definition payload_locals_readable p L := read_payload_list type_layout (payload_heap p) (local_roots p) (rev L).
Theorem payload_locals_readable_complete : forall p L H,
  payload_wf p -> payload_matches p L H -> payload_locals_readable p L = true.
Proof.
  intros p L H W [M _]. unfold payload_locals_readable. apply read_payload_list_complete; [exact M|].
  intros r R. apply payload_live_root; [exact W|apply in_app_iff; auto].
Qed.

(* Popping an object and then pushing another one cannot revive its stale
   allocation token. Numerical addresses may be reused by an allocator; the
   token counter is the lifetime generation and never decreases on success. *)
Theorem payload_pop_then_push_invalidates : forall local p q local' v budget u,
  payload_wf p -> payload_pop local p = Some q -> payload_push local' v budget q = Returned u tt ->
  exists r rest,
    (if local then local_roots p = r::rest else assumption_roots p = r::rest) /\
    forall a, In a (tree_addresses r) -> ~ In a (recursive_live (payload_heap u)).
Proof.
  intros local p q local' v budget u W Pop Push.
  destruct (payload_pop_success local p q W Pop) as [r [rest [Wq [R [Next Dead]]]]].
  assert (Origin : In r (local_roots p ++ assumption_roots p)).
  { apply in_app_iff. destruct local; cbn in R; destruct R as [E _];
      [left|right]; rewrite E; now left. }
  pose proof (payload_live_root p r W Origin) as [_ Live].
  exists r,rest. split; [destruct local; exact (proj1 R)|].
  intros a A I. pose proof (Live a A) as Old. destruct W as [[_ Below] _]. rewrite Forall_forall in Below.
  specialize (Below a Old). unfold payload_push in Push.
  destruct (bounded_allocate (recursive_next (payload_heap q)) budget v) as [root|] eqn:C; [|discriminate].
  apply bounded_allocate_success in C as [_ ->].
  destruct local'; inversion Push; subst u; cbn [payload_heap recursive_live] in I;
    apply in_app_iff in I as [I|I].
  - exact (Dead a A I).
  - apply allocated_tree_interval in I. lia.
  - exact (Dead a A I).
  - apply allocated_tree_interval in I. lia.
Qed.

(* Interleaved owners and immediate re-push: the old generation stays dead,
   the other stack remains live, and an unsuccessful copy publishes nothing. *)
Definition payload_fixture_layout := VBox (VAtom (ANat 42)).
Definition payload_fixture_root n := allocate_tree n payload_fixture_layout.
Definition payload_fixture_one := mkFramePayloads (mkRecursiveHeap 1 [0]) [payload_fixture_root 0] [].
Definition payload_fixture_two := mkFramePayloads (mkRecursiveHeap 2 [0;1])
  [payload_fixture_root 0] [payload_fixture_root 1].
Definition payload_fixture_popped := mkFramePayloads (mkRecursiveHeap 2 [1]) [] [payload_fixture_root 1].
Definition payload_fixture_reused := mkFramePayloads (mkRecursiveHeap 3 [1;2])
  [payload_fixture_root 2] [payload_fixture_root 1].
Example payload_interleave_first : payload_push true payload_fixture_layout 1 empty_payloads = Returned payload_fixture_one tt.
Proof. reflexivity. Qed.
Example payload_interleave_second : payload_push false payload_fixture_layout 1 payload_fixture_one = Returned payload_fixture_two tt.
Proof. reflexivity. Qed.
Example payload_interleave_failure : payload_push true payload_fixture_layout 0 payload_fixture_two = Raised payload_fixture_two AllocationFailure.
Proof. reflexivity. Qed.
Example payload_interleave_pop : payload_pop true payload_fixture_two = Some payload_fixture_popped.
Proof. reflexivity. Qed.
Example payload_interleave_repush : payload_push true payload_fixture_layout 1 payload_fixture_popped = Returned payload_fixture_reused tt.
Proof. reflexivity. Qed.
Example payload_interleave_stale : read_live_tree (payload_heap payload_fixture_reused) (payload_fixture_root 0) = None.
Proof. reflexivity. Qed.
Example payload_interleave_other : read_live_tree (payload_heap payload_fixture_reused) (payload_fixture_root 1) = Some payload_fixture_layout.
Proof. reflexivity. Qed.
Example payload_interleave_clear : recursive_live (payload_heap (payload_clear_locals payload_fixture_reused)) = [1].
Proof. reflexivity. Qed.
Example payload_interleave_retire : recursive_live (payload_heap (payload_retire payload_fixture_reused)) = [].
Proof. reflexivity. Qed.
