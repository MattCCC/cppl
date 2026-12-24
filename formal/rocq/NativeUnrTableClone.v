(* The copy of a table on the table machine: the constructor of a node as
   clone calls it, clone and the copy constructor of ordered_table.hpp.

   Purpose: the contracts NativeUnrTableGoals2 and NativeUnrTableGoals state
   of them (code_107 with a key and a mapped value that lie in a row,
   code_116, code_128), the transliteration of
   NativeKernelOrderedTableCopy.clone_spec and table_copy_construct_spec. The
   new nodes lie on top of the storage there was, in the order they were
   made; one request is on record for each; a request that is refused ends
   every node made so far, and the storage is what it was.

   Premises: those of the goals and no other. The source is read through a
   spot that is not on record and is none of the automatic objects of the
   copy; the storage is numbered below its next name; the recorded heights
   are the heights and below 2^31; the copies of keys and mapped values ask
   for nothing and their ends free nothing (`plain_rows`).

   Place under M7: row `library-primitives`, OrderedTable; this is the copy
   that NativeUnrTableLibrary.duplicate runs where a value of the kernel that
   holds a table is copied. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemovePure NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals
  NativeUnrTableGoals2 NativeUnrTableHeights NativeUnrTableDelete.
From CppL Require NativeUnrBufferLogic NativeKernelOrderedTableInsert.
Import ListNotations.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* Storage with new cells on top of it. *)
Lemma lookup_over : forall (L B : list (nat * cell)) c, ~ In c (map fst L) -> lookup c (L ++ B) = lookup c B.
Proof.
  induction L as [|[b d] L IH]; intros B c N; [reflexivity|]. cbn [app map fst] in *.
  rewrite lookup_cons_ne by (intros ->; apply N; left; reflexivity). apply IH. intros I0. apply N. right. exact I0.
Qed.
Lemma fetch_over : forall (L B : list (nat * cell)) q, ~ In (root q) (map fst L) -> fetch (L ++ B) q = fetch B q.
Proof. intros L B q N. unfold fetch. rewrite (lookup_over L B _ N). reflexivity. Qed.
Lemma put_over : forall m w g x (L B : list (nat * cell)), ~ In m (map fst L) ->
  put m w (L ++ (m, Cell g x) :: B) = L ++ (m, Cell g w) :: B.
Proof.
  induction L as [|[b d] L IH]; intros B N; cbn [app map fst] in *; [apply put_cons_eq|].
  rewrite put_cons_ne by (intros ->; apply N; left; reflexivity). f_equal. apply IH. intros I0. apply N. right. exact I0.
Qed.
Lemma lookup_here_over : forall m c (L B : list (nat * cell)), ~ In m (map fst L) -> lookup m (L ++ (m, c) :: B) = Some c.
Proof. intros m c L B N. rewrite (lookup_over L _ _ N). apply lookup_cons_eq. Qed.
Lemma lookup_beside : forall (L B : list (nat * cell)) m x y c, c <> m -> lookup c (L ++ (m, x) :: B) = lookup c (L ++ (m, y) :: B).
Proof.
  intros L B m x y c N. induction L as [|[b d] L IH]; cbn [app]; [rewrite !lookup_cons_ne by exact N; reflexivity|].
  destruct (Nat.eq_dec c b) as [->|Nb]; [rewrite !lookup_cons_eq; reflexivity | rewrite !lookup_cons_ne by exact Nb; exact IH].
Qed.
Lemma below_over : forall n m (L B : list (nat * cell)), below n B -> n <= m -> (forall c, In c (map fst L) -> c < m) ->
  below m (L ++ B).
Proof.
  induction L as [|[b d] L IH]; intros B Bl Le Up; cbn [app]; [exact (below_le _ _ _ Bl Le)|].
  apply NativeKernelOrderedTableRotate.below_cons; [|apply Up; left; reflexivity].
  apply IH; [exact Bl | exact Le | intros c I0; apply Up; right; exact I0].
Qed.
(* The nodes of t end where they lie on top, last made first. *)
Lemma dropped_over : forall t (Y M : list (nat * cell)), map fst Y = rev (preorder t) ->
  NativeKernelOrderedTable.dropped t (Y ++ M) = M.
Proof.
  induction t as [|l IHl a k v h r IHr]; intros Y M S.
  - destruct Y; [reflexivity | discriminate].
  - cbn [preorder rev] in S. rewrite rev_app_distr, <- app_assoc in S.
    apply map_eq_app in S. destruct S as (Yr & Y1 & -> & Sr & S). apply map_eq_app in S. destruct S as (Yl & Ya & -> & Sl & Sa).
    destruct Ya as [|[b c] [|]]; try discriminate Sa. cbn [map fst] in Sa. injection Sa as ->.
    cbn [NativeKernelOrderedTable.dropped]. rewrite <- !app_assoc. cbn [app]. rewrite (IHr Yr _ Sr), (IHl Yl _ Sl).
    unfold drop. rewrite Nat.eqb_refl. reflexivity.
Qed.
(* The names of the nodes of a copy. *)
Lemma named : forall (L : list (nat * cell)) a b c, map fst L = rev (seq a b) -> In c (map fst L) -> a <= c < a + b.
Proof. intros L a b c S I0. rewrite S in I0. apply in_rev in I0. apply in_seq in I0. exact I0. Qed.
Lemma named_cells : forall t a b c, preorder t = seq a b -> In c (cells t) -> a <= c < a + b.
Proof.
  intros t a b c S I0. apply (Permutation_in _ (Permutation_sym (preorder_cells t))) in I0. rewrite S in I0.
  apply in_seq in I0. exact I0.
Qed.

(* A source that is read where no record is kept, through a spot that names none of the objects
   that have begun since: it reads what it read. *)
Lemma source_reads : forall C A n B m op q l v, spot_fetch (HStore C (State A n) (State B m) op q) l = Some v ->
  outer n l -> below m B -> forall J n1 L m1 op1 q1, (forall c, In c (map fst J) -> n <= c) ->
  (forall c, In c (map fst L) -> m <= c) ->
  spot_fetch (HStore C (State (J ++ A) n1) (State (L ++ B) m1) op1 q1) l = Some v.
Proof.
  intros C A n B m op q l v Fe Out Bl J n1 L m1 op1 q1 HJ HL. induction l as [s|s|s|l IH];
    cbn [spot_fetch autos blocks client memory outer] in *.
  - rewrite fetch_over; [exact Fe | intros I0; specialize (HJ _ I0); lia].
  - rewrite fetch_over; [exact Fe|]. intros I0. specialize (HL _ I0). pose proof (fetch_below _ _ _ _ Bl Fe). lia.
  - exact Fe.
  - exact (IH Fe Out).
Qed.

(* ------------------------------------------------------------------------ *)
(* The record of the requests of a copy. *)
Lemma claims_S : forall T op q step c, claims T op q step (S c) =
  Claimed op q [Row (i_key T) (i_value T)] None :: claims T op (q + step) step c.
Proof.
  intros T op q step c. unfold claims. cbn [seq map]. f_equal; [f_equal; lia|].
  rewrite <- seq_shift, map_map. apply map_ext. intros j. f_equal. lia.
Qed.
Lemma claims_add : forall T op step a b q, claims T op q step (a + b) =
  claims T op q step a ++ claims T op (q + a * step) step b.
Proof.
  intros T op step a b. induction a as [|a IH]; intros q; cbn [plus].
  - cbn [claims seq map app]. f_equal. lia.
  - rewrite !claims_S, IH. cbn [app]. do 2 f_equal. f_equal. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* A key or a mapped value of a new node, from the member of a row. *)
Lemma listed_vector : forall L n u xs, coerce L (S n) (RVec u) (VInit xs) <> Some (VInit xs).
Proof. intros L n u xs H. cbn [coerce] in H. match type of H with option_map _ ?o = _ => destruct o; discriminate H end. Qed.
Lemma initialize_same : forall F L t v (k : value -> tcommand),
  coerce L conversion_depth t v = Some v -> initialize F L true t v k = k v.
Proof.
  intros F L t v k H. assert (G : given Construct (coerce L conversion_depth t v) k = k v) by (rewrite H; reflexivity).
  destruct t; try exact G; destruct v; try exact G.
  - destruct xs as [|[] [|[] [|]]]; try exact G; destruct i; exact G.
  - destruct (listed_vector L 11 t xs H).
Qed.
Lemma reach_element : forall (E : platform) enter F L t l v k K h (R : list note -> tconfig -> Prop),
  t <> RSpan -> (forall k' : value -> tcommand, duplicate F v k' = k' v) -> coerce L conversion_depth t v = Some v ->
  spot_fetch h l = Some v -> proper v = true -> is_seen l = false ->
  reach E enter (TRunning (k v) K h) R -> reach E enter (TRunning (into F L true t (HLoc l) k) K h) R.
Proof.
  intros E enter F L t l v k K h R Ns Un Co Fe Pr Un' H.
  assert (G : into F L true t (HLoc l) k = TLoad l (fun w => duplicate F w (fun x => initialize F L true t x k)))
    by (destruct t; first [contradiction | reflexivity]).
  rewrite G. eapply reach_load; [exact Fe | exact Pr |]. unfold looked. rewrite Un'. rewrite Un.
  rewrite (initialize_same F L t v k Co). exact H.
Qed.
(* The owner of a tree given to an owner that owns nothing. *)
Lemma reach_assign_tree_value : forall (E : platform) enter F L batch l t k K h h' (R : list note -> tconfig -> Prop),
  spot_fetch h l = Some (VUniq None) -> spot_assign false h l (owner_of t) = Some h' ->
  reach E enter (TRunning (k (HLoc l)) K h') (fun ns => R (peeked l (VUniq None) ++ wrote false l (owner_of t) ++ ns)) ->
  reach E enter (TRunning (assign_to F L batch l (HVal (owner_of t)) k) K h) R.
Proof.
  intros E enter F L batch l t k K h h' R. destruct t as [|tl a kk v hh tr].
  - exact (reach_assign_owner_value E enter F L batch l None k K h h' R).
  - exact (reach_assign_owner_value E enter F L batch l (Some (VPtr (Some (at_cell a)))) k K h h' R).
Qed.

Lemma fresh_owner : fresh kernel_layout 8 (RUniq (RClass 25%positive)) = Some (VUniq None).
Proof. reflexivity. Qed.
Lemma blank_owner : blank kernel_layout 8 (RUniq (RClass 25%positive)) = Some (VUniq None).
Proof. reflexivity. Qed.
Lemma splice_one : forall r, splice [r] [] = [r].
Proof. reflexivity. Qed.

(* The steps of a copy: those of NativeUnrTableTree, those of NativeUnrTableHeights, a read of the
   source, a cell that begins, and what an exception passes. *)
Ltac mine1 :=
  lazymatch goal with
  | |- reach _ _ (TRunning ?c ?K _) _ =>
      lazymatch c with
      | TPlace _ _ => apply reach_place; stores
      | TResume => lazymatch K with TPending _ :: _ => apply reach_resume end
      | TLoad ?l _ => lazymatch goal with
                      | U : is_seen l = false |- _ => eapply reach_load; [eassumption | proper_value |]; unfold looked; rewrite U
                      end
      end
  | |- reach _ _ (TUnwound _ (TCleanup _ :: _) _) _ => apply reach_unwind_cleanup
  end; tidy.
Ltac step1 := first [mine1 | go1 | more1].
Ltac steps := repeat first [step1 | progress (cbv beta iota delta [owner]) | progress (cbn [Z.eqb negb Z.b2z])].

(* Node(p, key, mapped). *)
Theorem node_copy_goal_holds : node_copy_goal.
Proof.
  intros Pl T C A n [B m] op q p parent lk lv kv vv h Par Ok Uk Fk Ov Uv Fv Nk Nv Dk Dv Ck Cv Pk Pv k K. subst h.
  assert (Two : forall l w x y n', outer n l -> spot_fetch (HStore C (State A n) (State B m) op q) l = Some w ->
            spot_fetch (HStore C (State ((S n, x) :: (n, y) :: A) n') (State B m) op q) l = Some w).
  { intros l w x y n' Ol Fl. rewrite !(fetch_outer_pushed C _ _ op q n) by (first [exact Ol | lia]). exact Fl. }
  unfold code_107. begin. rewrite splice_one, fresh_owner. cbv beta iota. apply reach_begin; stores.
  assert (Go : forall (R : list note -> tconfig -> Prop) c K1 h1,
    (reach Pl kernel_table (TRunning (c (VPtr (option_map at_cell parent))) K1 h1) R) ->
    h1 = HStore C (State ((n, Cell 0 (VObj 25%positive [(140%positive, VMoved); (141%positive, VMoved);
           (142%positive, VMoved); (143%positive, VMoved); (144%positive, VMoved)])) :: A) (S n)) (State B m) op q ->
    reach Pl kernel_table (TRunning (into_own kernel_shape kernel_layout true RPtr p c) K1 h1) R).
  { intros R c K1 h1 H ->. destruct Par as [->|(l & -> & Out & Unseen & Fe)]; [rewrite into_own_pointer; exact H|].
    eapply reach_into_pointer_loc; [rewrite (fetch_outer_pushed C A _ op q n (S n) n _ l Out (le_n n)); exact Fe|].
    unfold looked. rewrite Unseen. exact H. }
  apply Go; [clear Go Par | reflexivity]. steps.
  eapply reach_element; [exact Nk | exact Dk | exact Ck | apply Two; [exact Ok | exact Fk] | exact Pk | exact Uk |]. steps.
  eapply reach_element; [exact Nv | exact Dv | exact Cv | apply Two; [exact Ov | exact Fv] | exact Pv | exact Uv |]. steps.
  returns. split; [reflexivity|]. split; [repeat split; cbn [autos next]; lia | reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
(* clone(source, parent). *)
Lemma plain_branch : forall (E : platform) T l a k v h r, plain_rows E T (Branch l a k v h r) ->
  plain_rows E T l /\ plain_rows E T r /\ i_key T <> RSpan /\ i_value T <> RSpan /\ unowning k /\ unowning v /\
  coerce kernel_layout conversion_depth (i_key T) k = Some k /\
  coerce kernel_layout conversion_depth (i_value T) v = Some v /\
  proper k = true /\ proper v = true /\ inert E k /\ inert E v.
Proof.
  intros E T l a k v h r (Nk & Nv & P). cbn [rows] in P. apply Forall_app in P. destruct P as [Pl Pr].
  inversion Pr as [|x xs H Pr']; subst. cbn [fst snd] in H. unfold plain_rows. tauto.
Qed.
Lemma plain_inert : forall (E : platform) T t t', plain_rows E T t -> copy_of t t' ->
  Forall (fun row => inert E (fst row) /\ inert E (snd row)) (rows t').
Proof.
  intros E T t t' (_ & _ & P) C. rewrite (proj1 (copy_rows _ _ C)). eapply Forall_impl; [|exact P]. cbv beta. tauto.
Qed.
(* The storage as it is written below, and a read of the source with Y on top of the new node. *)
Ltac stored M' T := lazymatch goal with |- reach _ _ (TRunning _ _ (HStore _ _ (State ?M _) _ _)) _ => replace M with M' by T end.
Ltac source Y := lazymatch goal with
  Fes : (forall x1 x2 n' Y c1 m' q', _ -> spot_fetch _ ?l = _), U : is_seen ?l = false |- _ =>
    eapply reach_load; [apply (Fes _ _ _ Y) | reflexivity | unfold looked; rewrite U; tidy] end.

Theorem clone_goal_holds : clone_goal.
Proof.
  intros Pl T h src t. revert h src. induction t as [|l IHl a kk v hh r IHr];
    intros [C [A n] [B m] op q] src sp p Fe Out Unseen Nt Bl Hs Dt Pr k K; cbn [autos blocks memory next] in *;
    pose proof (source_reads _ _ _ _ _ _ _ _ _ Fe Out Bl) as Src;
    pose (par := Cell 0 (VPtr (option_map at_cell p)));
    assert (Fe1 : spot_fetch (HStore C (State ((n, par) :: A) (S n)) (State B m) op q) src =
                  Some (owner_of _)) by (apply (Src [(n, par)] (S n) [] m op q); cbn [map fst In]; [intros c [<-|[]]; lia | intros c []]);
    subst par.
  - (* no source node *)
    cbn [owner_of] in Fe1. unfold code_116. begin. rewrite blank_owner. cbv beta iota. steps.
    returns. unfold cloned. cbn [client operation autos memory next blocks asked cells List.length].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    exists Leaf, []. split; [reflexivity|]. split; [exact I|]. split; [reflexivity|]. split; [lia|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia | exact I].
  - (* the root of the source *)
    destruct (plain_branch _ _ _ _ _ _ _ _ Pr) as (Prl & Prr & Nk & Nv & Uk & Uv & Ck & Cv & Pk & Pv & Ik & Iv).
    destruct Nt as [[ga La] [Nl Nr]]. pose proof (lookup_below _ _ _ _ Bl La) as Am.
    destruct (heights_children l a kk v hh r Hs) as [Dl Dr]. pose proof Hs as [HSl [HSr HSh]].
    rewrite depth_branch in Dt.
    set (step := asks Pl op [Row (i_key T) (i_value T)]).
    cbn [owner_of] in Fe1. unfold code_116. begin. rewrite blank_owner. cbv beta iota. steps.
    cbv beta iota delta [make_node acquire sequel call read house done].
    apply reach_request_in; [intros e Sv | intros Sv]; stores.
    { (* the storage of the root is refused *)
      steps. apply reach_here. eexists _, (Thrown e). split; [reflexivity|]. unfold cloned.
      cbn [client operation autos memory next blocks asked]. fold step.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
      exists 0. split; [cbn [cells]; rewrite length_app; cbn [List.length]; lia|].
      split; [cbn [claims seq map app]; rewrite Nat.add_0_r; reflexivity|]. split; [lia|]. split; [reflexivity | lia]. }
    fold step.
    eapply reach_called; [apply enters_107
      | eapply (node_copy_goal_holds Pl T C _ (S n) (State B m) op (q + step) _ p _ _ kk v);
          [ right; eexists; split; [reflexivity|]; split; [cbn [outer root at_cell]; lia|]; split; [reflexivity|]; fetches2
          | exact I | reflexivity | fetches2 | exact I | reflexivity | fetches2
          | exact Nk | exact Nv | exact Uk | exact Uv | exact Ck | exact Cv | exact Pk | exact Pv ]
      | intros ns1 h1 x1 (-> & Ag & ->)].
    destruct (aged_inv _ _ _ _ _ _ _ Ag) as (n1 & Le1 & ->). clear Ag.
    assert (Fes : forall x1 x2 n' Y c1 m' q', (forall c, In c (map fst Y) -> m <= c) ->
              spot_fetch (HStore C (State ((n1, x1) :: (n, x2) :: A) n') (State (Y ++ (m, c1) :: B) m') op q') src =
              Some (VUniq (Some (VPtr (Some (at_cell a)))))).
    { intros x1 x2 n' Y c1 m' q' HY. change ((m, c1) :: B) with ([(m, c1)] ++ B). rewrite app_assoc.
      apply (Src [(n1, x1); (n, x2)] n' (Y ++ [(m, c1)]) m' op q').
      - cbn [map fst]. intros c [<- | [<- | []]]; lia.
      - rewrite map_app. cbn [map fst]. intros c I0. apply in_app_or in I0. destruct I0 as [I0 | [<- | []]]; [exact (HY c I0) | lia]. }
    tidy. steps.
    source ([] : list (nat * cell)). { intros c []. }
    steps.
    eapply reach_called; [apply enters_116
      | eapply (IHl _ (Slot (member (at_cell a) s_left)) (Some a) (Some m)); cbn [autos blocks memory next];
        [ fetches2 | exact I | reflexivity | apply nodes_in_cons; [exact Nl | exact Bl]
        | apply NativeKernelOrderedTableRotate.below_cons; [exact (below_le _ _ _ Bl (Nat.le_succ_diag_r m)) | lia]
        | exact HSl | lia | exact Prl ]
      | intros ns2 [C2 [A2 n2] [B2 m2] op2 q2] x2 Post ].
    unfold cloned in Post. cbn [client operation autos memory next blocks asked] in Post. fold step in Post.
    destruct Post as (-> & -> & -> & Le2 & Post).
    destruct x2 as [r2|e2].
    2: { (* a node of the left subtree is refused: the root of the copy ends *)
      destruct Post as (j & Lj & -> & -> & -> & Lb2). tidy. steps.
      refine (delete_goal_holds Pl (Branch Leaf m kk v 1 Leaf) p _ _ _ _ _ _ _ _); cbn [client autos blocks memory next operation asked].
      - split; [exists 0; apply lookup_cons_eq | split; exact I].
      - constructor; [intros [] | constructor].
      - constructor; [split; assumption | constructor].
      - change ((m, Cell 0 (node kk v Leaf Leaf p 1)) :: B) with ([(m, Cell 0 (node kk v Leaf Leaf p 1))] ++ B).
        rewrite (dropped_over (Branch Leaf m kk v 1 Leaf) [(m, Cell 0 (node kk v Leaf Leaf p 1))] B eq_refl). steps.
        apply reach_here. eexists _, (Thrown e2). split; [reflexivity|]. unfold cloned.
        cbn [client operation autos memory next blocks asked]. fold step.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
        exists (S j). split; [cbn [cells]; rewrite length_app; cbn [List.length]; lia|].
        split; [rewrite app_nil_r, claims_S; cbn [app]; do 4 f_equal; lia|].
        split; [lia|]. split; [reflexivity | lia]. }
    destruct Post as (l' & Ll & -> & Cl & -> & -> & -> & Sl & Ol & -> & Nl').
    (* the left copy is hung into the new node *)
    assert (Rl : forall c, In c (map fst Ll) -> S m <= c < S m + List.length (cells l))
      by (intros c; apply named; rewrite Sl, Ol; reflexivity).
    assert (Rcl : forall c, In c (cells l') -> S m <= c < S m + List.length (cells l)) by (intros c; apply named_cells; exact Ol).
    assert (Ml : ~ In m (map fst Ll)) by (intros I0; specialize (Rl _ I0); lia).
    tidy. steps.
    eapply reach_assign_tree_value;
      [ cbn [spot_fetch blocks memory]; eapply fetch_member; [eapply fetch_cell; apply lookup_here_over; exact Ml | reflexivity]
      | apply slot_assigns; eapply assign_field_put; [apply lookup_here_over; exact Ml | reflexivity] |].
    stored (Ll ++ (m, Cell 0 (node kk v l' Leaf p 1)) :: B) ltac:(first [apply put_over; exact Ml | symmetry; apply put_over; exact Ml]).
    tidy. steps. source Ll. { intros c I0. specialize (Rl c I0). lia. }
    steps.
    (* the right subtree *)
    assert (Low : forall c x, c < m -> lookup c (Ll ++ (m, x) :: B) = lookup c B).
    { intros c x Lc. rewrite lookup_over by (intros I0; specialize (Rl _ I0); lia). apply lookup_cons_ne. lia. }
    assert (Nl3 : nodes_in (Ll ++ (m, Cell 0 (node kk v l' Leaf p 1)) :: B) (Some m) l').
    { eapply nodes_in_frame; [|exact Nl']. intros c I0. specialize (Rcl _ I0). apply lookup_beside. lia. }
    eapply reach_called; [apply enters_116
      | eapply (IHr _ (Slot (member (at_cell a) s_right)) (Some a) (Some m)); cbn [autos blocks memory next];
        [ cbn [spot_fetch blocks memory]; eapply fetch_member; [eapply fetch_cell; rewrite (Low _ _ Am); exact La | reflexivity]
        | exact I | reflexivity
        | eapply nodes_in_frame; [|exact Nr]; intros c I0; apply Low; exact (NativeKernelOrderedTableInsert.nodes_cells_below _ _ _ _ _ Nr Bl I0)
        | apply (below_over (S m)); [apply NativeKernelOrderedTableRotate.below_cons; [exact (below_le _ _ _ Bl (Nat.le_succ_diag_r m)) | lia]
                                    | lia | intros c I0; exact (proj2 (Rl c I0))]
        | exact HSr | lia | exact Prr ]
      | intros ns3 [C3 [A3 n3] [B3 m3] op3 q3] x3 Post ].
    unfold cloned in Post. cbn [client operation autos memory next blocks asked] in Post. fold step in Post.
    destruct Post as (-> & -> & -> & Le3 & Post).
    destruct x3 as [r3|e3].
    2: { (* a node of the right subtree is refused: the root of the copy ends, and its left subtree with it *)
      destruct Post as (j & Lj & -> & -> & -> & Lb3). tidy. steps.
      refine (delete_goal_holds Pl (Branch l' m kk v 1 Leaf) p _ _ _ _ _ _ _ _); cbn [client autos blocks memory next operation asked].
      - split; [exists 0; apply lookup_here_over; exact Ml | split; [exact Nl3 | exact I]].
      - apply (Permutation_NoDup (preorder_cells (Branch l' m kk v 1 Leaf))). cbn [preorder]. rewrite app_nil_r, Ol.
        exact (seq_NoDup (S (List.length (cells l))) m).
      - cbn [rows]. apply Forall_app. split; [exact (plain_inert _ _ _ _ Prl Cl) | constructor; [split; assumption | constructor]].
      - replace (Ll ++ (m, Cell 0 (node kk v l' Leaf p 1)) :: B) with ((Ll ++ [(m, Cell 0 (node kk v l' Leaf p 1))]) ++ B)
          by (rewrite <- app_assoc; reflexivity).
        rewrite (dropped_over (Branch l' m kk v 1 Leaf)) by (rewrite map_app, Sl; cbn [preorder map fst]; rewrite app_nil_r; reflexivity).
        steps. apply reach_here. eexists _, (Thrown e3). split; [reflexivity|]. unfold cloned.
        cbn [client operation autos memory next blocks asked]. fold step.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
        exists (S (List.length (cells l) + j)). split; [cbn [cells]; rewrite length_app; cbn [List.length]; lia|].
        split; [rewrite app_nil_r, claims_S, claims_add; cbn [app]; rewrite <- app_assoc; do 5 f_equal; nia|].
        split; [nia|]. split; [reflexivity | lia]. }
    (* the right copy is hung in, and the height refreshed *)
    destruct Post as (r' & Lr & -> & Cr & -> & -> & -> & Sr & Or & -> & Nr').
    assert (Rr : forall c, In c (map fst Lr) ->
              S m + List.length (cells l) <= c < S m + List.length (cells l) + List.length (cells r))
      by (intros c; apply named; rewrite Sr, Or; reflexivity).
    assert (Rcr : forall c, In c (cells r') ->
              S m + List.length (cells l) <= c < S m + List.length (cells l) + List.length (cells r))
      by (intros c; apply named_cells; exact Or).
    assert (Mlr : ~ In m (map fst (Lr ++ Ll))).
    { rewrite map_app. intros I0. apply in_app_or in I0. destruct I0 as [I0|I0]; [specialize (Rr _ I0) | specialize (Rl _ I0)]; lia. }
    tidy. steps.
    stored ((Lr ++ Ll) ++ (m, Cell 0 (node kk v l' Leaf p 1)) :: B) ltac:(first [apply app_assoc | symmetry; apply app_assoc]).
    eapply reach_assign_tree_value;
      [ cbn [spot_fetch blocks memory]; eapply fetch_member; [eapply fetch_cell; apply lookup_here_over; exact Mlr | reflexivity]
      | apply slot_assigns; eapply assign_field_put; [apply lookup_here_over; exact Mlr | reflexivity] |].
    stored ((Lr ++ Ll) ++ (m, Cell 0 (node kk v l' r' p 1)) :: B)
      ltac:(first [apply put_over; exact Mlr | symmetry; apply put_over; exact Mlr]).
    tidy. steps.
    destruct (copy_depth l l' Cl HSl) as [_ Dl']. destruct (copy_depth r r' Cr HSr) as [_ Dr'].
    assert (Hung : forall x, nodes_in ((Lr ++ Ll) ++ (m, x) :: B) (Some m) l' /\ nodes_in ((Lr ++ Ll) ++ (m, x) :: B) (Some m) r').
    { intros x. split.
      - eapply nodes_in_frame; [|exact Nl']. intros c I0. specialize (Rcl _ I0). rewrite <- app_assoc.
        rewrite (lookup_over Lr) by (intros I1; specialize (Rr _ I1); lia). apply lookup_beside. lia.
      - eapply nodes_in_frame; [|exact Nr']. intros c I0. specialize (Rcr _ I0). rewrite app_assoc. apply lookup_beside. lia. }
    eapply reach_called; [apply enters_109
      | eapply (refresh_wide Pl true T _ m 0 kk v l' r' p 1); cbn [blocks memory];
        [ apply lookup_here_over; exact Mlr | exact (proj1 (Hung _)) | exact (proj2 (Hung _)) | rewrite Dl'; lia | rewrite Dr'; lia ]
      | intros ns4 h4 x4 (-> & -> & Kept & Nx & Mem) ].
    cbn [blocks memory] in Mem. rewrite put_over in Mem by exact Mlr. settle Kept Nx Mem. steps.
    returns. unfold cloned. cbn [client operation autos memory next blocks asked cells]. fold step.
    rewrite length_app. cbn [List.length].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    exists (Branch l' m kk v (refreshed l' r') r'), (Lr ++ Ll ++ [(m, Cell 0 (node kk v l' r' p (refreshed l' r')))]).
    split; [reflexivity|]. split; [cbn [copy_of]; auto|].
    split.
    { rewrite app_nil_r. replace (List.length (cells l) + S (List.length (cells r)))
        with (S (List.length (cells l) + List.length (cells r))) by lia. rewrite claims_S, claims_add. reflexivity. }
    split; [nia|]. split; [rewrite <- !app_assoc; reflexivity|].
    split; [rewrite !map_app, Sl, Sr; cbn [preorder map fst rev]; rewrite rev_app_distr, <- app_assoc; reflexivity|].
    split.
    { cbn [preorder]. rewrite Ol, Or. replace (List.length (cells l) + S (List.length (cells r)))
        with (S (List.length (cells l) + List.length (cells r))) by lia. cbn [seq]. rewrite seq_app. reflexivity. }
    split; [lia|]. cbn [nodes_in]. split; [exists 0; apply lookup_here_over; exact Mlr | exact (Hung _)].
Qed.

(* ------------------------------------------------------------------------ *)
(* OrderedTable(other). *)
Lemma member_reads : forall h l c fs s v, spot_fetch h l = Some (VObj c fs) -> field_get s fs = Some v ->
  spot_fetch h (member_spot l s) = Some v.
Proof.
  intros h l c fs s v Fe G. induction l as [q|q|q|l IH]; cbn [spot_fetch member_spot] in *;
    [eapply fetch_member; eassumption .. | exact (IH Fe)].
Qed.
Lemma into_unique_tree : forall F L batch u t (k : value -> tcommand),
  into_own F L batch (RUniq u) (HVal (owner_of t)) k = k (owner_of t).
Proof. intros F L batch u [|l a kk v h r] k; reflexivity. Qed.
Lemma outer_later : forall n n' l, outer n l -> n <= n' -> outer n' l.
Proof. intros n n' l O Le. induction l as [q|q|q|l IH]; cbn [outer] in *; auto. lia. Qed.
Lemma member_outer : forall n l s, outer n l -> outer n (member_spot l s).
Proof. intros n l s O. induction l as [q|q|q|l IH]; cbn [member_spot outer] in *; auto. Qed.
Lemma member_unseen : forall l s, is_seen (member_spot l s) = is_seen l.
Proof. intros [q|q|q|l] s; reflexivity. Qed.

Theorem copy_construct_goal_holds : copy_construct_goal.
Proof.
  intros Pl T [C [A n] [B m] op q] src t sp Fe Out Unseen Nt Bl Hs Dt Pr k K. cbn [autos blocks memory next] in *.
  unfold table_object in Fe.
  assert (Fr : spot_fetch (HStore C (State A n) (State B m) op q) (member_spot src s_root) = Some (owner_of t))
    by (eapply member_reads; [exact Fe | reflexivity]).
  unfold code_128. open. steps.
  eapply reach_called; [apply enters_116
    | eapply (clone_goal_holds Pl T _ (member_spot src s_root) t sp None); cbn [autos blocks memory next];
      [ rewrite (fetch_outer_pushed C A (State B m) op q n (S n) n _ _ (member_outer n src s_root Out) (le_n n)); exact Fr
      | apply member_outer; exact (outer_later _ _ _ Out (Nat.le_succ_diag_r n)) | rewrite member_unseen; exact Unseen
      | exact Nt | exact Bl | exact Hs | exact Dt | exact Pr ]
    | intros ns [C2 [A2 n2] [B2 m2] op2 q2] x Post ].
  unfold cloned in Post. cbn [client operation autos memory next blocks asked] in Post.
  destruct Post as (-> & -> & -> & Le2 & Post). destruct x as [r|e].
  - destruct Post as (t' & L & -> & Post). tidy. steps. rewrite into_unique_tree. cbn [member_spot]. steps.
    returns. unfold cloned. cbn [client operation autos memory next blocks asked].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    exists t', L. split; [reflexivity|]. rewrite app_nil_r. exact Post.
  - tidy. steps. apply reach_here. eexists _, (Thrown e). split; [reflexivity|].
    unfold cloned. cbn [client operation autos memory next blocks asked].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. rewrite app_nil_r. exact Post.
Qed.
