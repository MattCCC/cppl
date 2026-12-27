(* A finite comparison walk for find and both insertion members. Recover
   the two operands at every TAsk from the member's trace. The bound is
   derived from the tree and does not limit supported executions.
   At a grant or refusal the client has already paid for the final silent
   consult. No equality of requests across evaluation orders is required.
   A key in arbitrary client storage can still use search_step with the
   current read instead of a fixed key predicate. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableSource
  NativeUnrTableLogic NativeUnrTableCode NativeUnrTableTree NativeUnrTableMembers NativeUnrTableRead NativeUnrTableSites
  NativeUnrTableStored NativeUnrMachine NativeUnrLibrary
  NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared NativeUnrTableTurns
  NativeUnrSpecialSource NativeUnrTableDispatch NativeUnrTableInsertCalls NativeUnrTableCallbacks NativeUnrTableQuestions NativeUnrTablePicked.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeKernelLinearValues.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The exact result of find_does, including the values read by the
   physical comparisons. Retain the descent on which walk_search and
   throwing_search operate. *)
Definition find_result T C A n B m op j ks X t k K ms y :=
  exists h r, y = lands k K h r /\
    blocks h = State B m /\ memory (autos h) = A /\ n <= next (autos h) /\
    operation h = op /\ asked h = j /\ (i_order T = None -> client h = C) /\
    match r with
    | Normal a => exists i f, descent ks X t ms i f /\ a = HVal (NativeUnrTableTree.iterator f)
    | Thrown e => refused ks X t ms e
    end.

Theorem searching_find : forall E T C A n B m op j cq gq t ks (X : option value -> Prop) M p q g k K,
  let h0 := HStore C (State A n) (State B m) op j in
  i_order T = Some C_TypedTermOrder -> table_in B cq gq t -> outer n ks ->
  (forall C', X (spot_fetch (with_client C' h0) ks)) ->
  NativeUnrTableCallbacks.table_keys T h0 ks t M p q g ->
  searching E T (TRunning (TCall false T 135 [HLoc (Slot (at_cell cq)); HLoc ks] k) K h0)
    (find_result T C A n B m op j ks X t k K) h0 ks X t M p q g.
Proof.
  intros E T C A n B m op j cq gq t ks X M p q g k K h0 Order [Top [Nodes _]] Out Accept Data.
  constructor; [exact Order|exact Data|reflexivity| | |].
  - pose proof (find_does E false T C A n B m op j cq gq t None ks X Top Nodes Out (fun C' _ => Accept C')
      ltac:(rewrite Order; discriminate)) as Member.
    exact (table_call_contract E T false T 135 [HLoc (Slot (at_cell cq)); HLoc ks] _ _ _
           eq_refl (enters_135 _ _ _ _) Member k K).
  - intros ms y (h & [a|e] & _ & _ & _ & _ & _ & _ & _ & Finish).
    + destruct Finish as (i & f & D & _).
      destruct (descent_walks _ _ _ _ _ _ D) as (qs & b & Ans & _).
      exact (addresses_script ks t ms qs None Ans).
    + destruct (refused_walks _ _ _ _ _ Finish) as (ms0 & a & b & qs & z & bs & -> & Ans & _).
      exact (addresses_answers _ _ _ _ Ans _ (addresses_one _ _ (Refused a b e) I)).
  - intros ms y (h & [a|e] & _ & _ & _ & _ & _ & _ & _ & Finish).
    + destruct Finish as (i & f & D & _). exact (descent_inspected h0 _ _ _ _ _ _ D None Nodes).
    + exact (refused_inspected h0 _ _ _ _ _ Finish None Nodes).
Qed.

(* For either insertion, use the same search up to the exact stop at the
   return, exception or grant. Its granted row keeps the ascends proof. *)
Theorem searching_insert : forall E T x C A n B m op j ks X cq gq t key v ret K M p q g,
  let h0 := HStore C (State A n) (State B m) op j in
  i_order T = Some C_TypedTermOrder -> table_clock x = Some (next C) ->
  NativeUnrTableCallbacks.table_keys T h0 ks t M p q g ->
  opens E kernel_special T x (insert_stop E T A n B m op j ks X cq gq t key v ret K) ->
  searching E T x (insert_stop E T A n B m op j ks X cq gq t key v ret K) h0 ks X t M p q g.
Proof.
  intros E T x C A n B m op j ks X cq gq t key v ret K M p q g h0 Order Time Data Run.
  constructor; [exact Order | exact Data | exact Time | exact Run | apply insert_covers |].
  pose proof (keys_stored _ _ _ _ _ _ _ _ Data) as Nodes.
  intros ms y Stop.
  destruct Stop as [ms i a C2 n2 D _ _|ms e C2 n2 F _ _|ms i C2 n2 e D _ _ _|ms i C2 J1 n2 k1 K1 D _ _ _ _ _].
  - exact (descent_inspected h0 _ _ _ _ _ _ D None Nodes).
  - exact (refused_inspected h0 _ _ _ _ _ F None Nodes).
  - apply Forall_app. split; [exact (descent_inspected h0 _ _ _ _ _ _ D None Nodes)|].
    constructor; [exact I|constructor].
  - apply Forall_app. split; [exact (descent_inspected h0 _ _ _ _ _ _ D None Nodes)|].
    constructor; [exact I|constructor].
Qed.

(* Connect the builder's existing key bounds to the entry relation.
   Only the key projection is used. Values may own distinct subtrees. *)
Lemma fitted_keys : forall rs keys,
  map (@fst value value) rs = map Keys.enc_key keys -> every Keys.key_fits keys ->
  Forall (fun kv => exists x, Keys.key_fits x /\ fst kv = Keys.enc_key x) rs.
Proof.
  induction rs as [|[k v] rs IH]; intros [|u keys] Names Fit; try discriminate Names; [constructor|].
  injection Names as Key Tail. destruct Fit as [U Rest]. constructor.
  - exists u. split; [exact U|exact Key].
  - exact (IH keys Tail Rest).
Qed.

Lemma entry_table_keys : forall T h ks t M p q g same rs keys,
  key_at_both h ks M q -> NativeCxxLogic.below (next (client h)) M ->
  nodes_in (memory (blocks h)) None t -> shown same (memory (blocks h)) t rs ->
  map_at T rs g (State M (next (client h))) p ->
  map fst rs = map Keys.enc_key keys -> every Keys.key_fits keys ->
  NativeUnrTableCallbacks.table_keys T h ks t M p q g.
Proof.
  intros T h ks t M p q g same rs keys Key Low Nodes Sh At Names Fit.
  constructor; [exact Key|exact Low| |exact Nodes|exists same,rs; exact (conj Sh At)].
  refine (fitted_keys _ _ _ Fit). rewrite <- Names. clear - Sh. unfold shown in Sh.
  induction Sh as [|u v xs ys [Eq _] _ IH]; [reflexivity|]. cbn [map]. rewrite Eq, IH. reflexivity.
Qed.

(* The source materializes a prvalue in the cell numbered c, advancing
   its clock to S c. The member has its own automatic cell numbered n.
   Matching the cells requires no equality of those independent names. *)
Lemma temporary_keys : forall T C A n B m op j t M p c g same rs keys key,
  NativeCxxLogic.below c M -> map_at T rs g (State M c) p ->
  nodes_in B None t -> shown same B t rs ->
  map fst rs = map Keys.enc_key keys -> every Keys.key_fits keys -> Keys.key_fits key ->
  let kv := Keys.enc_key key in
  NativeUnrTableCallbacks.table_keys T
    (HStore (State C (S c)) (State ((n, Cell 0 kv) :: A) (S n)) (State B m) op j)
    (Auto (at_cell n)) t ((c, Cell 0 kv) :: M) p (at_cell c) g.
Proof.
  intros T C A n B m op j t M p c g same rs keys key Low Mp Nodes Sh Names Fit U kv.
  eapply entry_table_keys; [| |exact Nodes |exact Sh | |exact Names |exact Fit].
  - exists key. split; [exact U|]. split; apply NativeCxxLogic.fetch_here.
  - apply NativeCxxLogic.below_cons; [exact (NativeCxxLogic.below_later _ (S c) _ Low (Nat.le_succ_diag_r _))|].
    exact (Nat.lt_succ_diag_r _).
  - pose proof (NativeCxxLogic.fetch_root _ _ _ _ (map_fetch _ _ _ _ _ Mp) Low) as Below.
    destruct Mp as (v & L & V & G). exists v. split; [|exact (conj V G)].
    cbn [memory]. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact L.
Qed.

Lemma fixed_later : forall h ks (X : option value -> Prop) d,
  (forall v, X v -> spot_fetch h ks = v) -> forall v, X v -> spot_fetch (at_clock h d) ks = v.
Proof.
  intros [C A B op j] ks X d Key v H. unfold at_clock, with_client. rewrite fetch_clock. exact (Key _ H).
Qed.

(* A successful answer is followed by a fresh consult, including
   the final quiet consult just before returning or asking for a row.
   A throw skips that consult. The table's client clock must account
   for these digits before it can request storage. *)
Definition after_comparison (t : tree) (d : nat) (r : ending bool) : nat :=
  match r with Normal _ => d + digits (List.length (cells t)) | Thrown _ => d end.

Inductive picked_walk (E : platform) (ks : spot) (t : tree) (M : NativeCxxLogic.heap) (p q : place) (g : nat)
    : nat -> tconfig -> list mark -> tconfig -> Prop :=
| WalkEnd : forall c x es ns y, truns E kernel_special x es ns y -> Forall defined es ->
    picked_walk E ks t M p q g c x (noting ns) y
| WalkAsk : forall c x es h a b k K z d r ms y,
    truns E kernel_special x es [] (TRunning (TAsk C_TypedTermOrder (HLoc a) (HLoc b) k) K h) ->
    Forall defined es -> (next (client h) = c \/ next (client h) = c + digits (List.length (cells t))) ->
    poses ks (cells t) a b z ->
    key_at_both h a M (fst (row_places g p q z)) -> key_at_both h b M (snd (row_places g p q z)) ->
    c + code_width (List.length (cells t)) <= d -> typed_reply h a b r ->
    picked_comparison E M c (List.length (cells t)) p q g z d r ->
    picked_walk E ks t M p q g d (resumed_at h k K (after_comparison t d r) r) ms y ->
    picked_walk E ks t M p q g c x (reply_mark h a b r :: ms) y.

(* The logical cursor is just after the previous comparison. The physical
   continuation can already be at the end of the next consult. Both
   continuations are supplied by the same universal answer rule. *)
Lemma finish_search : forall n E T x R h0 ks X t M p q g,
  searching E T x R h0 ks X t M p q g ->
  (forall v, X v -> spot_fetch h0 ks = v) -> (forall ms y, R ms y -> List.length ms < n) ->
  forall actual, opens E kernel_special T actual R ->
    (table_clock actual = Some (next (client h0)) \/
     table_clock actual = Some (next (client h0) + digits (List.length (cells t)))) ->
    exists ms y, R ms y /\ picked_walk E ks t M p q g (next (client h0)) actual ms y.
Proof.
  induction n as [|n IH]; intros E T x R h0 ks X t M p q g Start Key Short actual Run Time.
  - destruct (opens_has_result _ _ _ _ _ Run) as (ms & y & Hit). specialize (Short ms y Hit). lia.
  - pose proof Start as [Order Data _ _ Covered Reads].
    destruct (opens_next _ _ _ _ _ Run ltac:(rewrite Order; discriminate)) as (es & ns & y & Steps & Def & Exit).
    destruct Exit as [Done|(o & a & b & k & K & h & Is & -> & Yes & No)].
    + exists (noting ns),y. split; [exact Done|]. eapply WalkEnd; eassumption.
    + rewrite Order in Is. injection Is as <-.
      destruct (opens_has_result _ _ _ _ _ (Yes (client h) true)) as (more & y & Finish).
      destruct (Covered _ _ Finish (noting ns) _ _ _ _ true more eq_refl) as (Quiet & z & Rank).
      rewrite notes_of_noting in Quiet. subst ns.
      destruct (continue_search _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true Start Rank
                 (Forall_inv (Reads _ _ Finish)) Yes No (Key _)) as (Left & Right & d & r & Le & Result & Pick & Next).
      set (next_state := resumed_at h k K (after_comparison t d r) r).
      assert (Rest : forall ms y', R (reply_mark h a b r :: ms) y' -> List.length ms < n).
      { intros ms y' After. specialize (Short _ _ After). cbn [List.length] in Short. lia. }
      destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ Next (fixed_later _ _ _ d Key) Rest next_state)
        as (tail & end_state & Hit & Walk).
      * unfold next_state. destruct r; [apply Yes|apply No].
      * unfold next_state. destruct r; [right|left]; reflexivity.
      * exists (reply_mark h a b r :: tail),end_state. split; [exact Hit|].
        refine (WalkAsk _ _ _ _ _ _ _ _ _ es h a b k K z d r _ _ Steps Def _ Rank Left Right Le Result Pick Walk).
        pose proof (run_clock _ _ _ _ _ _ _ Steps eq_refl eq_refl) as At.
        rewrite At in Time. destruct Time as [Eq|Eq]; [left|right]; injection Eq as Eq; exact Eq.
Qed.

(* At most two questions per node, followed at most by acquisition. *)
Lemma descent_bound : forall ks X t ms i f,
  descent ks X t ms i f -> List.length ms <= 2 * List.length (cells t).
Proof.
  intros ks X t ms i f D. induction D; cbn [cells List.length]; rewrite ?length_app; cbn [List.length]; lia.
Qed.
Lemma refused_bound : forall ks X t ms e,
  refused ks X t ms e -> List.length ms <= 2 * List.length (cells t).
Proof.
  intros ks X t ms e F. induction F; cbn [cells List.length]; rewrite ?length_app; cbn [List.length]; lia.
Qed.

Theorem finish_find : forall E T x h0 ks X t M p q g C A n B m op j k K,
  let R := find_result T C A n B m op j ks X t k K in
  searching E T x R h0 ks X t M p q g ->
  (forall v, X v -> spot_fetch h0 ks = v) ->
  exists ms y, R ms y /\ picked_walk E ks t M p q g (next (client h0)) x ms y.
Proof.
  intros E T x h0 ks X t M p q g C A n B m op j k K R Start Key.
  pose proof Start as [_ _ Time Run _ _].
  refine (finish_search (S (2 * List.length (cells t))) _ _ _ _ _ _ _ _ _ _ _ _ Start Key _ x Run (or_introl Time)).
  intros ms y (h & [a|e] & _ & _ & _ & _ & _ & _ & _ & Finish).
  - destruct Finish as (i & f & D & _). apply Nat.lt_succ_r. exact (descent_bound _ _ _ _ _ _ D).
  - apply Nat.lt_succ_r. exact (refused_bound _ _ _ _ _ Finish).
Qed.

Theorem finish_insert : forall E T x h0 ks X t M p q g A n B m op j cq gq key v ret K,
  let R := insert_stop E T A n B m op j ks X cq gq t key v ret K in
  searching E T x R h0 ks X t M p q g ->
  (forall w, X w -> spot_fetch h0 ks = w) ->
  exists ms y, R ms y /\ picked_walk E ks t M p q g (next (client h0)) x ms y.
Proof.
  intros E T x h0 ks X t M p q g A n B m op j cq gq key v ret K R Start Key.
  pose proof Start as [_ _ Time Run _ _].
  refine (finish_search (S (S (2 * List.length (cells t)))) _ _ _ _ _ _ _ _ _ _ _ _ Start Key _ x Run (or_introl Time)).
  intros ms y Stop.
  destruct Stop as [ms i a C2 n2 D _ _|ms e C2 n2 F _ _|ms i C2 n2 e D _ _ _|ms i C2 J1 n2 k1 K1 D _ _ _ _ _].
  - pose proof (descent_bound _ _ _ _ _ _ D). lia.
  - pose proof (refused_bound _ _ _ _ _ F). lia.
  - pose proof (descent_bound _ _ _ _ _ _ D). rewrite length_app. cbn [List.length]. lia.
  - pose proof (descent_bound _ _ _ _ _ _ D). rewrite length_app. cbn [List.length]. lia.
Qed.

(* The concrete divisions_.try_emplace(TypedTerm{...}, true) call.
   No extra heap, rank or request agreement is imposed at any callback.
   For a grant, the retained insert_stop is precisely the input to
   divisions_granted. *)
Theorem divisions_search : forall E C A n B m op j cq gq t dt key M c p g k K,
  table_in B cq gq t -> (depth t < 2 ^ 28)%Z -> rows t = map division_row dt ->
  every Keys.key_fits dt -> Keys.key_fits key ->
  NativeCxxLogic.below c M -> map_at T_divisions (rows t) g (State M c) p ->
  let kv := Keys.enc_key key in
  let h0 := HStore (State C (S c)) (State ((n, Cell 0 kv) :: A) (S n)) (State B m) op j in
  let ks := Auto (at_cell n) in
  let x := TRunning (TCall false T_divisions 136 [HLoc (Slot (at_cell cq)); HVal kv; HVal (VBool true)] k) K
             (HStore (State C (S c)) (State A n) (State B m) op j) in
  let R := insert_stop E T_divisions ((n, Cell 0 kv) :: A) (S n) B m op j ks (eq (Some kv)) cq gq t
             (HMove ks) (HVal (VBool true)) (fun a => TLeave (TReturn a)) (TAutomatic n :: TCaller k :: K) in
  key_given T_divisions kv (RVal kv) (State M c) (RMove (at_cell c)) (at_cell c) (born kv (State M c)) /\
  NativeUnrTableCallbacks.table_keys T_divisions h0 ks t (memory (born kv (State M c))) p (at_cell c) g /\
  (exists ms y, R ms y /\ picked_walk E ks t (memory (born kv (State M c))) p (at_cell c) g (S c) x ms y).
Proof.
  intros E C A n B m op j cq gq t dt key M c p g k K Table Depth Rows Fit Key Low Mp kv h0 ks x R.
  split; [unfold kv; destruct key as [[w s] u]; repeat split; reflexivity|].
  assert (Names : map fst (rows t) = map Keys.enc_key dt) by (rewrite Rows; apply Keys.division_rows_keys).
  pose proof (temporary_keys T_divisions C A n B m op j t M p c g plain_shown (rows t) dt key
              Low Mp (proj1 (proj2 Table)) (proj2 (shown_plain B t (rows t)) eq_refl) Names Fit Key) as Data.
  split; [exact Data|].
  pose proof (try_value_called E T_divisions (State C (S c)) A n B m op j cq gq t kv (HVal (VBool true)) k K
              ltac:(discriminate) ltac:(discriminate) Table Depth) as Run.
  apply (finish_insert E T_divisions x h0 ks (eq (Some kv)) t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - exact (searching_insert E T_divisions x (State C (S c)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
           eq_refl eq_refl Data Run).
  - intros v <-. apply NativeCxxLogic.fetch_here.
Qed.
