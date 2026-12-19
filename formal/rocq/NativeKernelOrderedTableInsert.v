(* detail::OrderedTable insertion from its source: the node constructor, insert, try_emplace, emplace and
   operator[], against the AVL insertion of NativeOrderedTable and the machine's map_emplace and map_subscript. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights.
Import ListNotations.
Local Open Scope exec_scope.


#[local] Arguments wp : simpl never.
#[local] Arguments chain : simpl never.
#[local] Arguments ret : simpl never.
#[local] Arguments raise : simpl never.
#[local] Arguments undefined : simpl never.
#[local] Arguments load : simpl never.
#[local] Arguments peek : simpl never.
#[local] Arguments store : simpl never.
#[local] Arguments quiet : simpl never.
#[local] Arguments then_ : simpl never.
#[local] Arguments catching : simpl never.
#[local] Arguments with_cell : simpl never.
#[local] Arguments NativeCxxMachine.repeat : simpl never.
#[local] Arguments acquire : simpl never.
#[local] Arguments new_cell : simpl never.
#[local] Arguments free_cell : simpl never.
#[local] Arguments heap_run : simpl never.
#[local] Arguments binary : simpl never.
#[local] Arguments copy : simpl never.
#[local] Arguments into : simpl never.
#[local] Arguments truthy : simpl never.
#[local] Arguments local : simpl never.
#[local] Arguments htruth : simpl never.
#[local] Arguments hinto : simpl never.
#[local] Arguments put : simpl never.
#[local] Arguments drop : simpl never.
#[local] Arguments pointed : simpl never.
#[local] Arguments call_member : simpl never.
#[local] Arguments hmethod : simpl never.
#[local] Arguments dereference_heap : simpl never.

#[local] Arguments depth : simpl never.
#[local] Arguments owner_of : simpl never.
#[local] Arguments refreshed : simpl never.
#[local] Arguments forwarding : simpl never.
#[local] Arguments class_templates : simpl never.
#[local] Arguments blank : simpl never.
Definition tb_insert := Eval vm_compute in table_function "detail::OrderedTable::insert".
Ltac settle_types :=
  repeat match goal with
  | |- context [htyped ?sc ?t] => let v := eval vm_compute in (htyped sc t) in
      replace (htyped sc t) with v by (vm_compute; reflexivity)
  | |- context [hkind ?sc ?t] => let v := eval vm_compute in (hkind sc t) in
      replace (hkind sc t) with v by (vm_compute; reflexivity)
  | |- context [forwarding ?f ?t] => let v := eval vm_compute in (forwarding f t) in
      replace (forwarding f t) with v by (vm_compute; reflexivity)
  end.
(* Whether a parameter of the function is a forwarding reference, decided once. *)
Ltac settle_forwarding :=
  match goal with
  | |- context [forwarding ?f ?t] => let v := eval vm_compute in (forwarding f t) in
      replace (forwarding f t) with v by (vm_compute; reflexivity)
  | |- context [forwarding ?n ?f ?t] => let v := eval vm_compute in (forwarding n f t) in
      replace (forwarding n f t) with v by (vm_compute; reflexivity)
  end.
Definition tb_node := Eval vm_compute in table_function "detail::OrderedTable::Node::constructor".
Definition node_fn := Eval vm_compute in function_of tb_node.
Definition insert_fn := Eval vm_compute in function_of tb_insert.
Lemma taken_cons : forall r x M M1 m c, taken r x M M1 -> source r <> m -> taken r x ((m, c) :: M) ((m, c) :: M1).
Proof.
  intros r x M M1 m c T N. pose proof (taken_frame r x M M1 [(m, c)] [] T) as H. rewrite !app_nil_r in H. apply H.
  cbn. destruct (Nat.eqb_spec (source r) m); [contradiction | reflexivity].
Qed.
Lemma taken_root : forall r x M M1 n, taken r x M M1 -> below n M -> source r < n.
Proof. intros [v|q|q] x M M1 n T B; cbn in T |- *; [contradiction | |]; destruct T as [F _]; exact (fetch_below _ _ _ _ B F). Qed.
(* The element arguments of a row: none, for a blank value, or one to copy or move from. *)
Definition made (tv : rty) (rs : list rv) (xv : value) (M1 M2 : heap) : Prop :=
  match rs with
  | [] => blank kernel_layout 8 tv = Some xv /\ M2 = M1
  | [r] => taken r xv M1 M2 /\ settled kernel_layout tv xv
  | _ => False
  end.
Definition fails (rs : list rv) (xv : value) (e : exception_kind) : Prop :=
  match rs with [r] => throws r xv e | _ => False end.
Definition sources (rs : list rv) : list nat := map source rs.

Lemma wp_hassign_owner_value : forall layout refuse M p v old M1 (Q : state -> rv -> Prop) E n,
  fetch M p = Some (VUniq old) -> assign false M p (VUniq v) = Some M1 ->
  wp (deleting (VUniq old)) (fun s _ => Q s (RLoc p)) E (State M1 n) ->
  wp (hassign layout refuse p (RVal (VUniq v))) Q E (State M n).
Proof.
  intros. unfold hassign, hobtain, obtain. apply wp_chain_ret. apply wp_chain. eapply wp_peek; [exact H |]. cbn.
  apply wp_chain. eapply wp_store; [exact H0 |]. apply wp_chain. eapply wp_mono; [exact H1 | | auto].
  intros s x Hs. apply wp_ret. exact Hs.
Qed.


Lemma update_spine : forall a c M, map fst (update a c M) = map fst M.
Proof.
  intros a c M. induction M as [|[b d] M IH]; cbn; [reflexivity|].
  destruct (Nat.eqb a b); cbn; [reflexivity | rewrite IH; reflexivity].
Qed.
Lemma assign_spine : forall s M q w M1, assign s M q w = Some M1 -> map fst M1 = map fst M.
Proof.
  intros s M q w M1 H. unfold assign in H. destruct (lookup (root q) M) as [c|]; [|discriminate].
  destruct (current q c); [|discriminate]. destruct (path_set (path q) w (contents c)); [|discriminate].
  injection H as <-. apply update_spine.
Qed.
Lemma made_cons : forall tv rs xv M1 M2 m c, made tv rs xv M1 M2 -> ~ In m (sources rs) ->
  made tv rs xv ((m, c) :: M1) ((m, c) :: M2).
Proof.
  intros tv [|r [|r' rs]] xv M1 M2 m c H N; cbn in *; [| | contradiction].
  - destruct H as [B ->]. split; [exact B | reflexivity].
  - destruct H as [T S]. split; [apply taken_cons; [exact T | intro E; apply N; left; exact E] | exact S].
Qed.
Lemma made_other : forall tv rs xv M1 M2 c, made tv rs xv M1 M2 -> ~ In c (sources rs) -> lookup c M2 = lookup c M1.
Proof.
  intros tv [|r [|r' rs]] xv M1 M2 c H N; cbn in *; [| | contradiction].
  - destruct H as [_ ->]. reflexivity.
  - destruct H as [T _]. eapply taken_other; [exact T | intro E; apply N; left; symmetry; exact E].
Qed.
Lemma made_below : forall tv rs xv M1 M2 n, made tv rs xv M1 M2 -> below n M1 -> below n M2.
Proof.
  intros tv [|r [|r' rs]] xv M1 M2 n H B; cbn in *; [| | contradiction].
  - destruct H as [_ ->]. exact B.
  - destruct H as [T _]. exact (taken_below _ _ _ _ _ T B).
Qed.
Lemma made_spine : forall tv rs xv M1 M2, made tv rs xv M1 M2 -> map fst M2 = map fst M1.
Proof.
  intros tv [|r [|r' rs]] xv M1 M2 H; cbn in *; [| | contradiction].
  - destruct H as [_ ->]. reflexivity.
  - destruct H as [T _]. destruct r as [v|q|q]; cbn in T; [contradiction | destruct T as [_ [_ ->]]; reflexivity |].
    destruct T as [_ A]. destruct (is_scalar xv); [subst; reflexivity|]. exact (assign_spine _ _ _ _ _ A).
Qed.

Lemma made_root : forall tv rs xv M1 M2 n c, made tv rs xv M1 M2 -> below n M1 -> In c (sources rs) -> c < n.
Proof.
  intros tv [|r [|r' rs]] xv M1 M2 n c H B I; cbn in *; [contradiction | | contradiction].
  destruct H as [T _]. destruct I as [<- | []]. exact (taken_root _ _ _ _ _ T B).
Qed.
Lemma lookup_app_other : forall c m d M, c <> m -> lookup c (M ++ [(m, d)]) = lookup c M.
Proof.
  intros c m d M N. induction M as [|[b e] M IH]; cbn.
  - destruct (Nat.eqb_spec c m); [contradiction | reflexivity].
  - destruct (Nat.eqb c b); [reflexivity | exact IH].
Qed.
Ltac notin Hc := let E := fresh "E" in intro E; apply Hc; subst; cbn [In]; tauto.
Lemma wp_hassign_object : forall layout refuse M p c fs v w M' (Q : state -> rv -> Prop) E n,
  fetch M p = Some (VObj c fs) -> adapt layout (VObj c fs) v = Some w ->
  assign (negb (is_scalar w)) M p w = Some M' -> Q (State M' n) (RLoc p) ->
  wp (hassign layout refuse p (RVal v)) Q E (State M n).
Proof.
  intros. unfold hassign, hobtain, obtain. apply wp_chain_ret. apply wp_chain. eapply wp_peek; [exact H |]. cbn.
  apply wp_chain. unfold store_converted. apply wp_chain. eapply wp_peek; [exact H |]. apply wp_chain.
  eapply wp_of_option; [exact H0 |]. eapply wp_store; [exact H1 |]. apply wp_ret. exact H2.
Qed.
(* The pair<Node*, bool> insert returns, as built or as stored in a local. *)
Definition result_pair (c : nat) (b : bool) : value := VObj s_pair [(s_first, VPtr (Some (at_cell c))); (s_second, VBool b)].
Definition pair_result (c : nat) (b : bool) (r : rv) : Prop :=
  r = RVal (VPair (VPtr (Some (at_cell c))) (VBool b)) \/ r = RVal (result_pair c b).
Lemma adapt_pair : forall c b o z, adapt kernel_layout (VObj s_pair [(s_first, VPtr o); (s_second, VInt KBool z)])
  (VPair (VPtr (Some (at_cell c))) (VBool b)) = Some (result_pair c b).
Proof. intros. destruct b; reflexivity. Qed.
Lemma adapt_result : forall c b o z, adapt kernel_layout (VObj s_pair [(s_first, VPtr o); (s_second, VInt KBool z)])
  (result_pair c b) = Some (result_pair c b).
Proof. intros. destruct b; reflexivity. Qed.
Lemma spine_head : forall M a L d, map fst M = a :: L -> lookup a M = Some d -> exists R, M = (a, d) :: R /\ map fst R = L.
Proof.
  intros [|[b e] R] a L d H Hl; cbn in H; [discriminate|]. injection H as -> HL.
  rewrite lookup_cons_eq in Hl. injection Hl as ->. exists R. split; [reflexivity | exact HL].
Qed.
Lemma lookup_absent : forall c M, ~ In c (map fst M) -> lookup c M = None.
Proof.
  intros c M. induction M as [|[b e] M IH]; intros N; [reflexivity|]. cbn in N |- *.
  destruct (Nat.eqb_spec c b); [subst; exfalso; apply N; left; reflexivity | apply IH; tauto].
Qed.
Lemma below_tail : forall m x d R, below m ((x, d) :: R) -> below m R.
Proof.
  intros m x d R B a c L. destruct (Nat.eq_dec a x) as [->|N].
  - exact (B x d (lookup_cons_eq _ _ _)).
  - apply (B a c). rewrite lookup_cons_ne by exact N. exact L.
Qed.
Lemma below_spine_le : forall n m M M', map fst M' = map fst M -> below n M -> n <= m -> below m M'.
Proof. intros. eapply below_le; [eapply below_spine; eassumption | exact H1]. Qed.
Lemma nodes_cells_below : forall M p t n c, nodes_in M p t -> below n M -> In c (cells t) -> c < n.
Proof. intros. destruct (nodes_in_cells _ _ _ _ H H1) as [y L]. exact (lookup_below _ _ _ _ H0 L). Qed.
Lemma assign_cell_update : forall M a g v w, lookup a M = Some (Cell g v) ->
  assign true M (at_cell a) w = Some (update a (Cell (S g) w) M).
Proof. intros. unfold assign. cbn. rewrite H. reflexivity. Qed.
Lemma update_cons_eq : forall a c d M, update a c ((a, d) :: M) = (a, c) :: M.
Proof. intros. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma wp_htruth_flag : forall M p b (Q : state -> bool -> Prop) E n,
  fetch M p = Some (VBool b) -> Q (State M n) b -> wp (htruth (RLoc p)) Q E (State M n).
Proof.
  intros. unfold htruth. apply wp_chain. eapply wp_read_place; [exact H | destruct b; reflexivity |].
  destruct b; apply wp_ret; exact H0.
Qed.
Lemma wp_hinto_result_move : forall refuse M q c b M' (Q : state -> value -> Prop) E n,
  fetch M q = Some (result_pair c b) -> assign false M q (moved_from (result_pair c b)) = Some M' -> Q (State M' n) (result_pair c b) ->
  wp (hinto kernel_layout refuse (RPair RPtr (RInt KBool)) (RMove q)) Q E (State M n).
Proof.
  intros. unfold hinto, hobtain. apply wp_chain. apply wp_chain. eapply wp_load; [exact H | destruct b; reflexivity |].
  cbn. unfold obtain. apply wp_chain. eapply wp_load; [exact H | destruct b; reflexivity |]. cbn.
  apply wp_chain. eapply wp_store; [exact H0 |]. apply wp_ret. destruct b; first [exact H1 | (eapply wp_of_option; [reflexivity | exact H1]) | (apply wp_ret; exact H1)].
Qed.
Lemma spine_below : forall n M c, below n M -> In c (map fst M) -> c < n.
Proof.
  intros n M c B I. induction M as [|[a d] M IH]; [destruct I|]. cbn in I. destruct I as [E|I]; [subst a|].
  - exact (B c d (lookup_cons_eq _ _ _)).
  - apply IH; [exact (below_tail _ _ _ _ B) | exact I].
Qed.
Lemma absent_spine : forall n M R b c, below n M -> map fst R = map fst M ++ [b] -> n <= c -> c <> b -> lookup c R = None.
Proof.
  intros n M R b c B E L N. apply lookup_absent. rewrite E, in_app_iff. intros [I | [I | []]]; [| congruence].
  pose proof (spine_below _ _ _ B I). lia.
Qed.
Lemma nodup_insert2 : forall (q b : nat) L, NoDup (q :: L) -> ~ In b (q :: L) -> NoDup (q :: b :: L).
Proof.
  intros q b L H N. inversion H as [|? ? Hq HL]; subst.
  constructor; [intros [E|E]; [apply N; left; exact (eq_sym E) | exact (Hq E)] |].
  constructor; [intro E; apply N; right; exact E | exact HL].
Qed.
Ltac ifetch := cbn [memory]; first [ofetch | repeat rewrite fetch_cons_other by (cbn [root at_cell member]; lia); eassumption].
(* A native table key can own its ordinary storage, but cannot own a node
   of this heap. The latter would require a subtree in its representation.
   Copying already excludes such ownership. *)
Definition key_ready (tk : rty) (x : value) := settled kernel_layout tk x /\ node_of x = None.
Lemma copyable_key_ready : forall tk x, copying x <> CopyMoved -> settled kernel_layout tk x -> key_ready tk x.
Proof.
  intros tk x C S. split; [exact S|]. destruct x; try reflexivity.
  match goal with |- node_of (VUniq ?o) = None =>
    destruct o as [v|]; [destruct v; try reflexivity; exfalso; apply C; reflexivity | reflexivity] end.
Qed.

(* Record the allocator request before the constructor and the new cell.
   The operation counter and the address of the node need not coincide. *)
Definition node_grant E n b :=
  exists j, n <= j < b /\ serve E j 0 [Object (RClass s_node)] = None.

Lemma node_grant_before : forall E n m b, n <= m -> node_grant E m b -> node_grant E n b.
Proof. intros E n m b H [j [R G]]. exists j. split; [lia|exact G]. Qed.

Lemma acquire_node : forall E M n (Q : state -> unit -> Prop) X,
  (serve E n 0 [Object (RClass s_node)] = None -> Q (State M (S n)) tt) ->
  (forall e, only_allocation e -> X (State M (S n)) e) ->
  wp (acquire E [Object (RClass s_node)]) Q X (State M n).
Proof.
  intros E M n Q X Done Fail. destruct (serve E n 0 [Object (RClass s_node)]) eqn:R.
  - eapply wp_now_raises; [|exact (Fail _ (serve_kind _ _ _ _ _ R))].
    intros d. unfold acquire. cbn [memory next]. rewrite R. reflexivity.
  - eapply wp_now; [|exact (Done eq_refl)].
    intros d. unfold acquire. cbn [memory next]. rewrite R. reflexivity.
Qed.

Lemma acquire_node_at : forall E M n (Q : state -> unit -> Prop) X,
  (serve E n 0 [Object (RClass s_node)] = None -> Q (State M (S n)) tt) ->
  (forall e, serve E n 0 [Object (RClass s_node)] = Some e -> only_allocation e -> X (State M (S n)) e) ->
  wp (acquire E [Object (RClass s_node)]) Q X (State M n).
Proof.
  intros E M n Q X Done Fail. destruct (serve E n 0 [Object (RClass s_node)]) eqn:R.
  - eapply wp_now_raises; [|exact (Fail _ eq_refl (serve_kind _ _ _ _ _ R))].
    intros d. unfold acquire. cbn [memory next]. rewrite R. reflexivity.
  - eapply wp_now; [|exact (Done eq_refl)].
    intros d. unfold acquire. cbn [memory next]. rewrite R. reflexivity.
Qed.

(* A scalar key cannot take the allocating copy path. *)
Definition key_exception r x e :=
  throws r x e /\ (copying x = CopyOk -> owns_storage x = true).

Lemma into_key : forall refuse layout t r x M M1 (Q : state -> value -> Prop) E n,
  taken r x M M1 -> settled layout t x ->
  (forall m, n <= m <= S n -> Q (State M1 m) x) ->
  (forall m e, n <= m <= S n -> key_exception r x e -> E (State M m) e) ->
  wp (into refuse layout t r) Q E (State M n).
Proof.
  intros refuse layout t r x M M1 Q E n T S HQ HE.
  destruct (owns_storage x) eqn:Own.
  - eapply wp_into_taken; [exact T|exact S|exact HQ|].
    intros m e H X. apply HE; [exact H|split; auto].
  - destruct r as [v|q|q]; [contradiction| |].
    + destruct T as [F [C ->]]. eapply wp_into_copy; [exact F|exact S|].
      unfold copied. destruct (copying x) eqn:Cx; [rewrite Own; apply HQ; lia| |contradiction].
      split; [apply HE; [lia|split; [right; auto|congruence]]|].
      intros e H. apply HE; [lia|split; [left; exact H|congruence]].
    + destruct T as [F A]. eapply wp_into_move; [exact F|exact S|].
      destruct (is_scalar x); [subst; apply HQ; lia|exists M1; split; [exact A|apply HQ; lia]].
Qed.

Ltac istep1 :=
  lazymatch goal with
  | |- wp (with_cell _ _) _ _ _ => apply wp_cell
  | |- wp (acquire _ _) _ _ _ => first [apply acquire_node; [intro Granted|] | apply wp_acquire]
  | |- wp (hinto _ _ RPtr (RLoc _)) _ _ _ => eapply wp_hinto_pointer; [ifetch |]
  | |- wp (into _ _ _ _) _ _ _ =>
      eapply wp_into_taken; [repeat (apply taken_cons; [| cbn [source root]; lia]); eassumption | eassumption | |]
  | |- forall m : nat, _ <= m <= _ -> wp _ _ _ _ => let m := fresh "m" in let H := fresh "Hm" in intros m H
  | |- wp (store false _ _) _ _ _ => eapply wp_store; [oassign |]
  | |- wp (read (RVal _)) _ _ _ => apply wp_read_value
  | |- wp (hinto _ _ (RPair RPtr (RInt KBool)) (RMove _)) _ _ _ => eapply wp_hinto_result_move; [ifetch | oassign |]
  | |- wp (htruth (RLoc _)) _ _ _ => first [eapply wp_htruth_flag; [ifetch |] | ostep1]
  | |- wp (hassign _ _ _ (RVal (VPair _ _))) _ _ _ =>
      eapply wp_hassign_object; [ifetch | apply adapt_pair | cbn; eapply assign_cell_update; look; reflexivity |]
  | |- wp (hassign _ _ _ (RVal (result_pair _ _))) _ _ _ =>
      eapply wp_hassign_object; [ifetch | apply adapt_result | cbn; eapply assign_cell_update; look; reflexivity |]
  | |- wp (load _) _ _ _ => eapply wp_load; [ifetch | first [reflexivity | eapply order_proper; eassumption] |]
  | |- wp (local (VObj _ _) _) _ _ _ => apply wp_local_plain; [intros o; discriminate |]
  | |- wp (new_cell _) _ _ _ => apply wp_new_cell
  | |- wp (unwinding _ _) _ _ _ => apply wp_unwinding
  | |- wp (deleting _) _ _ _ => apply wp_deleting_plain;
      [first [reflexivity | match goal with S : settled _ _ ?x |- node_of ?x = None => exact (settled_plain _ _ _ S) end] |]
  | |- wp (of_option ?o) _ _ _ =>
      first [eapply wp_of_option; [eassumption |]
            | let v := eval vm_compute in o in change o with v; eapply wp_of_option; [reflexivity |]]
  | |- wp (hassign _ _ _ (RVal (owner _))) _ _ _ => eapply wp_hassign_owner_value; [ifetch | oassign |]
  | _ => ostep1
  end.
Ltac istep := repeat (first [istep1 | progress rewrite ?Nat.eqb_refl | settle_forwarding]; cbn).
(* Node(p, key, args...): the row built from the key and the element arguments, no children, height 1. *)
Lemma node_ctor_precise : forall refuse tk tv less, steady less -> forall M n pq p rk xk rs xv M1 M2,
  fetch M pq = Some (VPtr (option_map at_cell p)) -> below n M ->
  taken rk xk M M1 -> key_ready tk xk -> made tv rs xv M1 M2 ->
  wp (table_run refuse tk tv less tb_node (RLoc pq :: rk :: rs))
     (fun s r => memory s = M2 /\ n <= next s /\ r = RVal (node xk xv Leaf Leaf p 1))
     (fun s e => (memory s = M /\ (match rs with [] => key_exception rk xk e | _ => throws rk xk e end) \/ memory s = M1 /\ fails rs xv e) /\ n <= next s) (State M n).
Proof.
  intros refuse tk tv less St M n pq p rk xk rs xv M1 M2 Fp B0 Tk [Sk Nk] Mv.
  pose proof (fetch_below _ _ _ _ B0 Fp) as Pn.
  pose proof (taken_root _ _ _ _ _ Tk B0) as Kn. assert (B1 : below n M1) by exact (taken_below _ _ _ _ _ Tk B0).
  destruct rs as [|r [|r' rs]]; [| | contradiction].
  - destruct Mv as [Bv ->]. destruct rk as [v0|kq|kq]; [contradiction| |]; cbn [source] in Kn.
    all: table_enter_as tb_node node_fn; cbn; repeat (first [lazymatch goal with
      | |- wp (into _ _ _ _) _ _ _ => eapply into_key;
        [repeat (apply taken_cons; [| cbn [source root]; lia]); eassumption | eassumption | |] end
      | istep1 | progress rewrite ?Nat.eqb_refl | settle_forwarding]; cbn).
    all: try (split; [lia | reflexivity]).

    all: intros ? ? ? He; split; [reflexivity|]; split; [reflexivity|]; cbn [memory next].
    all: split; [left; split; [reflexivity | exact He] | lia].
  - destruct Mv as [Tv Sv]. pose proof (taken_root _ _ _ _ _ Tv B1) as Vn.
    destruct rk as [v0|kq|kq]; [contradiction| |]; destruct r as [v1|vq|vq]; try contradiction; cbn [source] in Kn, Vn.
    all: table_enter_as tb_node node_fn; cbn; istep.
    all: try (split; [lia | reflexivity]).
    all: intros ? ? ? He; istep; repeat (split; [reflexivity|]); cbn [memory next].
    all: split; [first [left; split; [reflexivity | exact He] | right; split; [reflexivity | exact He]] | lia].
Qed.
(* Node(p, key, args...) as a call: its result and its failures. *)
Lemma wp_node_precise : forall refuse tk tv less, steady less -> forall M n pq p rk xk rs xv M1 M2 (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  fetch M pq = Some (VPtr (option_map at_cell p)) -> below n M ->
  taken rk xk M M1 -> key_ready tk xk -> made tv rs xv M1 M2 ->
  (forall m, n <= m -> Q (State M2 m) (RVal (node xk xv Leaf Leaf p 1))) ->
  (forall m e, n <= m -> (match rs with [] => key_exception rk xk e | _ => throws rk xk e end) -> E (State M m) e) ->
  (forall m e, n <= m -> fails rs xv e -> E (State M1 m) e) ->
  wp (table_run refuse tk tv less tb_node (RLoc pq :: rk :: rs)) Q E (State M n).
Proof.
  intros refuse tk tv less St. intros.
  eapply wp_mono; [exact (node_ctor_precise refuse tk tv less St M n pq p rk xk rs xv M1 M2 H H0 H1 H2 H3) | |].
  - intros [Ms ns] r [Em [Hn Er]]. cbn in *. subst. apply H4. exact Hn.
  - intros [Ms ns] e [[[Em He] | [Em He]] Hn]; cbn in *; subst; [apply H5 | apply H6]; assumption.
Qed.
Lemma node_ctor_spec : forall refuse tk tv less, steady less -> forall M n pq p rk xk rs xv M1 M2,
  fetch M pq = Some (VPtr (option_map at_cell p)) -> below n M ->
  taken rk xk M M1 -> key_ready tk xk -> made tv rs xv M1 M2 ->
  wp (table_run refuse tk tv less tb_node (RLoc pq :: rk :: rs))
     (fun s r => memory s = M2 /\ n <= next s /\ r = RVal (node xk xv Leaf Leaf p 1))
     (fun s e => (memory s = M /\ throws rk xk e \/ memory s = M1 /\ fails rs xv e) /\ n <= next s) (State M n).
Proof.
  intros. eapply wp_mono; [eapply node_ctor_precise; eassumption|auto|].
  intros s e [[[Mem X] | Y] T]; [destruct rs; [destruct X|]|]; auto.
Qed.
Lemma wp_node : forall refuse tk tv less, steady less -> forall M n pq p rk xk rs xv M1 M2 (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  fetch M pq = Some (VPtr (option_map at_cell p)) -> below n M ->
  taken rk xk M M1 -> key_ready tk xk -> made tv rs xv M1 M2 ->
  (forall m, n <= m -> Q (State M2 m) (RVal (node xk xv Leaf Leaf p 1))) ->
  (forall m e, n <= m -> throws rk xk e -> E (State M m) e) ->
  (forall m e, n <= m -> fails rs xv e -> E (State M1 m) e) ->
  wp (table_run refuse tk tv less tb_node (RLoc pq :: rk :: rs)) Q E (State M n).
Proof.
  intros refuse tk tv less St. intros.
  eapply wp_mono; [exact (node_ctor_spec refuse tk tv less St M n pq p rk xk rs xv M1 M2 H H0 H1 H2 H3) | |].
  - intros [Ms ns] r [Em [Hn Er]]. cbn in *. subst. apply H4. exact Hn.
  - intros [Ms ns] e [[[Em He] | [Em He]] Hn]; cbn in *; subst; [apply H5 | apply H6]; assumption.
Qed.
(* What insert leaves: the node tree is hinsert's, with the new node b appended to the heap, or nothing changed. *)
Definition inserted (E : platform) (ltb : value -> value -> bool) (x xv : value) (M M2 : heap) (cq gq : nat) (cc : sym)
    (pre post : list (sym * value)) (f : sym) (p : option nat) (t : tree) (n : nat) (s : state) (r : rv) : Prop :=
  n <= next s /\ below (next s) (memory s) /\ exists b, n <= b /\
  match hinsert ltb x xv b t with
  | (t', c, true) => pair_result c true r /\ node_grant E n b /\
      map fst (memory s) = map fst M2 ++ [b] /\ touches (b :: cq :: cells t) M2 (memory s) /\
      lookup cq (memory s) = Some (Cell gq (holder cc pre post f (owner_of t'))) /\ nodes_in (memory s) p t'
  | (_, c, false) => pair_result c false r /\ memory s = M
  end.

(* Record the failed request, including its position in the call and
   the search miss that reached the allocator. *)
Definition insert_error E n ltb t rk x rs xv M M1 (s : state) e :=
  snd (hinsert ltb x xv 0 t) = true /\
  (memory s = M /\ ((exists j, n <= j < next s /\ serve E j 0 [Object (RClass s_node)] = Some e) \/
                     match rs with [] => key_exception rk x e | _ => throws rk x e end)
   \/ memory s = M1 /\ fails rs xv e).

Lemma insert_leaf : forall refuse tk tv less dom ltb, steady less -> forall M n cq gq cc pre post f p kq rk x rs xv M1 M2,
  strict_weak dom less ltb ->
  lookup cq M = Some (Cell gq (holder cc pre post f (owner_of Leaf))) -> apart f pre ->
  nodes_in M p Leaf -> NoDup (cq :: cells Leaf) -> below n M -> dom x ->
  (rk = RLoc kq \/ rk = RMove kq) -> fetch M kq = Some x -> taken rk x M M1 -> key_ready tk x ->
  made tv rs xv M1 M2 -> (forall c, In c (source rk :: sources rs) -> ~ In c (cq :: cells Leaf)) ->
  wp (table_run refuse tk tv less tb_insert
        (RLoc (member (at_cell cq) f) :: RVal (VPtr (option_map at_cell p)) :: rk :: rs))
     (inserted refuse ltb x xv M M2 cq gq cc pre post f p Leaf n)
     (insert_error refuse n ltb Leaf rk x rs xv M M1)
     (State M n).
Proof.
  intros refuse tk tv less dom ltb St M n cq gq cc pre post f p kq rk x rs xv M1 M2 SW Lq Ap Nt ND B0 Dx Rk Fk Tk Sk Mv Away.
  change (owner_of Leaf) with (VUniq None) in Lq.
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  table_enter_as tb_insert insert_fn. cbn.
  pose proof (fetch_below _ _ _ _ B0 Fk) as Kn. assert (B1 : below n M1) by exact (taken_below _ _ _ _ _ Tk B0).
  assert (Vn : forall c, In c (sources rs) -> c < n) by (intros c Ic; exact (made_root _ _ _ _ _ _ _ Mv B1 Ic)).
  assert (Lq2 : lookup cq M2 = Some (Cell gq (holder cc pre post f (VUniq None)))).
  { rewrite (made_other _ _ _ _ _ _ Mv), (taken_other _ _ _ _ _ Tk); [exact Lq | |].
    - intro E. apply (Away cq); [left; symmetry; exact E | left; reflexivity].
    - intro I. apply (Away cq); [right; exact I | left; reflexivity]. }
  destruct Rk as [-> | ->]; repeat (first [apply acquire_node_at; [intro Granted|]
    | istep1 | progress rewrite ?Nat.eqb_refl | settle_forwarding]; cbn); try rewrite app_nil_r.
  all: try (intros ? R A; repeat (split; [reflexivity|]); left; split; [reflexivity | left; eexists; split; [|exact R]; cbn [next]; lia]).
  all: eapply (wp_node_precise _ _ _ _ St); [ifetch | apply below_cons; [eapply below_le; [exact B0 | lia] | lia] | apply taken_cons; [exact Tk | cbn; lia] | exact Sk
       | apply made_cons; [exact Mv | intros Ic; specialize (Vn _ Ic); lia] | intros m Hm | intros m e Hm He | intros m e Hm He].
  all: istep.
  all: try (split; [reflexivity|]; left; split; [reflexivity | right; exact He]).
  all: try (split; [reflexivity|]; right; split; [reflexivity | exact He]).
  all: assert (B2 : below n M2) by exact (made_below _ _ _ _ _ _ Mv B1).
  all: unfold inserted; cbn [memory next].
  all: split; [lia|]; split; [apply below_put, below_app; [eapply below_le; [exact B2 | lia] | lia] |].
  all: exists m; split; [lia|]; cbn [hinsert].
  all: split; [left; reflexivity|]; split; [unfold node_grant; eexists; split; [|exact Granted]; lia|].
  all: split; [rewrite map_fst_put, map_app; reflexivity|].
  all: split; [intros c Hc; rewrite lookup_put_other, lookup_app_other by notin Hc; reflexivity |].
  all: split; [erewrite lookup_put_same; [reflexivity | apply lookup_app_old; exact Lq2] |].
  all: split; [exists 0; rewrite lookup_put_other by lia; rewrite lookup_app_new by (eapply lookup_none_below; [exact B2 | lia]); rewrite lookup_cons_eq; reflexivity | split; exact I].

Qed.

(* The specification of insert(root, parent, key, args...) on the subtree t. *)
Definition insert_ok (refuse : platform) (tk tv : rty) (less : precedes) (dom : value -> Prop)
    (ltb : value -> value -> bool) (t : tree) : Prop := forall M n cq gq cc pre post f p kq rk x rs xv M1 M2,
  strict_weak dom less ltb ->
  lookup cq M = Some (Cell gq (holder cc pre post f (owner_of t))) -> apart f pre ->
  nodes_in M p t -> NoDup (cq :: cells t) -> below n M ->
  heights_ok t -> avl_balanced (shape t) -> (depth t < 2 ^ 28)%Z -> Forall (fun row => dom (fst row)) (rows t) -> dom x ->
  (rk = RLoc kq \/ rk = RMove kq) -> fetch M kq = Some x -> taken rk x M M1 -> key_ready tk x ->
  made tv rs xv M1 M2 -> (forall c, In c (source rk :: sources rs) -> ~ In c (cq :: cells t)) ->
  wp (table_run refuse tk tv less tb_insert
        (RLoc (member (at_cell cq) f) :: RVal (VPtr (option_map at_cell p)) :: rk :: rs))
     (inserted refuse ltb x xv M M2 cq gq cc pre post f p t n)
     (insert_error refuse n ltb t rk x rs xv M M1)
     (State M n).

(* The same for the keys x with C x. *)
Definition insert_case (refuse : platform) (tk tv : rty) (less : precedes) (dom : value -> Prop)
    (ltb : value -> value -> bool) (t : tree) (C : value -> Prop) : Prop := forall M n cq gq cc pre post f p kq rk x rs xv M1 M2,
  C x ->
  strict_weak dom less ltb ->
  lookup cq M = Some (Cell gq (holder cc pre post f (owner_of t))) -> apart f pre ->
  nodes_in M p t -> NoDup (cq :: cells t) -> below n M ->
  heights_ok t -> avl_balanced (shape t) -> (depth t < 2 ^ 28)%Z -> Forall (fun row => dom (fst row)) (rows t) -> dom x ->
  (rk = RLoc kq \/ rk = RMove kq) -> fetch M kq = Some x -> taken rk x M M1 -> key_ready tk x ->
  made tv rs xv M1 M2 -> (forall c, In c (source rk :: sources rs) -> ~ In c (cq :: cells t)) ->
  wp (table_run refuse tk tv less tb_insert
        (RLoc (member (at_cell cq) f) :: RVal (VPtr (option_map at_cell p)) :: rk :: rs))
     (inserted refuse ltb x xv M M2 cq gq cc pre post f p t n)
     (insert_error refuse n ltb t rk x rs xv M M1)
     (State M n).

(* The key in the node: nothing is inserted. *)
Lemma insert_found : forall refuse tk tv less dom ltb, steady less -> forall l a k v h r,
  insert_case refuse tk tv less dom ltb (Branch l a k v h r) (fun x => ltb x k = false /\ ltb k x = false).
Proof.
  intros refuse tk tv less dom ltb St l a k v h r 
    M n cq gq cc pre post f p kq rk x rs xv M1 M2 [E1 E2] SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Rk Fk Tk Sk Mv Away.
  change (owner_of (Branch l a k v h r)) with (owner a) in Lq.
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  destruct Nt as [[ga La] [Nl Nr]]. assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La).
  pose proof (fetch_below _ _ _ _ B0 Fk) as Kn. assert (B1 : below n M1) by exact (taken_below _ _ _ _ _ Tk B0).
  assert (Vn : forall c, In c (sources rs) -> c < n) by (intros c Ic; exact (made_root _ _ _ _ _ _ _ Mv B1 Ic)).
  assert (Fm : forall c0, c0 = cq \/ In c0 (cells (Branch l a k v h r)) -> lookup c0 M2 = lookup c0 M).
  { intros c0 I.
    assert (S1 : ~ In c0 (sources rs)) by (intro I'; apply (Away c0 (or_intror I')); destruct I as [<-|I]; [left; reflexivity | right; exact I]).
    assert (S2 : c0 <> source rk) by (intro E; apply (Away c0 (or_introl (eq_sym E))); destruct I as [<-|I]; [left; reflexivity | right; exact I]).
    rewrite (made_other _ _ _ _ _ _ Mv S1), (taken_other _ _ _ _ _ Tk S2). reflexivity. }
  assert (Lq2 : lookup cq M2 = Some (Cell gq (holder cc pre post f (owner a)))) by (rewrite (Fm cq (or_introl eq_refl)); exact Lq).
  assert (B2 : below n M2) by exact (made_below _ _ _ _ _ _ Mv B1).
  pose proof (fun c (I : In c (cells l)) => nodes_cells_below _ _ _ _ _ Nl B0 I) as Cl.
  pose proof (fun c (I : In c (cells r)) => nodes_cells_below _ _ _ _ _ Nr B0 I) as Cr.
  assert (Fq : ~ In cq (cells (Branch l a k v h r))) by (apply NoDup_cons_iff in ND; exact (proj1 ND)).
  assert (Dlr : forall c0, In c0 (cells l) -> ~ In c0 (a :: cells r))
    by (intros c0 I; apply nodup_tail in ND; cbn in ND; exact (nodup_app_apart _ _ _ ND I)).
  destruct (heights_children _ _ _ _ _ _ Hs) as [Hdl Hdr]. rewrite depth_branch in Dt.
  destruct Hs as [HSl [HSr HSh]]. destruct Av as [AVl [AVr AVg]].
  cbn [rows] in Dr. apply Forall_app in Dr. destruct Dr as [Drl Dkr]. apply Forall_cons_iff in Dkr. destruct Dkr as [Dk Drr]. cbn in Dk.
  assert (NDt : kept (NoDup (cq :: cells (Branch l a k v h r)))) by exact ND.
  pose proof (nodup_child_left _ _ _ _ _ _ (nodup_tail _ _ ND)) as NDl.
  pose proof (nodup_child_right _ _ _ _ _ _ (nodup_tail _ _ ND)) as NDr.
  assert (Dar : ~ In a (cells r)) by (apply NoDup_cons_iff in NDr; exact (proj1 NDr)).
  assert (Dal : ~ In a (cells l)) by (apply NoDup_cons_iff in NDl; exact (proj1 NDl)).
  table_enter_as tb_insert insert_fn. cbn.
  destruct Rk as [-> | ->]; istep.
  all: eapply (wp_less dom); [exact SW | exact Dx | exact Dk |]; rewrite E1; cbn; istep.
  all: eapply (wp_less dom); [exact SW | exact Dk | exact Dx |]; rewrite E2; cbn; istep.
  all: unfold inserted; cbn [memory next]; split; [lia|]; split; [eapply below_le; [exact B0 | lia]|].
  all: exists n; split; [lia|]; cbn [hinsert]; rewrite E1, E2; split; [left; reflexivity | reflexivity].
Qed.
