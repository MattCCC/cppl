(* insert(root, parent, key, args...) of ordered_table.hpp (function 117), with
   the constructor of a node (107) that it calls, run from the text on the
   table machine.

   The search is the one of find (NativeUnrTableRead.find_does): each
   comparison is on record and nothing is assumed of the answers. Where the
   key is found the tree is left as it was. Where it is not, the text asks for
   the storage of a row, begins the node and makes its row from the
   arguments: the key from `key`, the mapped value from `rest`
   (NativeUnrTableTree.row_of). What that does is the caller's to say: it may
   copy a value that holds a table, move from an object of client code, ask
   for storage, throw. So the theorem (`insert_walk`) has four cases, each a
   continuation of the caller: the key is there (Fin), a comparison threw
   (Thr), the storage was refused (Deny), and the row is about to be made
   (Park). In the last the run stands at `row_of false T key rest k1`, and
   the caller gets `ascends`: from every end of that program that keeps the
   automatic objects begun since, the cells of the tree and the freshness of
   new names, the run goes on to the end of insert with the tree grown by
   the row (`grown`): the node placed, the heights refreshed and the tree
   rebalanced on the way up, as NativeKernelOrderedTableHeights.hinsert does
   it with an order.

   Why the run is handed over and no contract of the row is taken: under an
   order of the program every comparison is answered by client code, which
   may have changed its objects, so `opens` holds for every state of client
   code; and the row is made from objects of client code. The caller knows
   that this succeeds for the state there is, not for every state.

   The key is an lvalue or an xvalue: try_emplace begins a temporary for a
   prvalue before it calls insert, and operator[] passes its reference.

   Place under the M7 theorem: with NativeUnrTableRead this is what a host
   needs of the text for try_emplace, emplace and operator[] of the maps of
   NativeUnrLibrary. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals
  NativeUnrTableRead NativeUnrTableHeights NativeUnrTableRotate NativeUnrTableRebalance.
From CppL Require NativeUnrBufferLogic.
Import ListNotations.
Local Open Scope list_scope.

Local Abbreviation tshape := NativeKernelOrderedTableHeights.shape.
Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).

(* ------------------------------------------------------------------------ *)
(* Lists of cells and of rows. *)

Lemma rows_cells : forall t, List.length (rows t) = List.length (cells t).
Proof.
  induction t as [|l IHl a k v h r IHr]; [reflexivity|]. cbn [rows cells]. rewrite !length_app. cbn [List.length]. lia.
Qed.
(* A search that ends off the tree ends at a rank of the tree. *)
Lemma descent_rank : forall ks X t ms i f, descent ks X t ms i f -> f = None -> i <= List.length (cells t).
Proof.
  intros ks X t ms i f D.
  induction D as [|l a k v h r x ms i f Hx D IH|l a k v h r x x' ms i f Hx Hx' D IH|l a k v h r x x' Hx Hx'];
    intros Ef; cbn [cells]; rewrite ?length_app; cbn [List.length];
    [lia | specialize (IH Ef); lia | specialize (IH Ef); lia | discriminate Ef].
Qed.
Lemma put_names : forall a v (M : list (nat * cell)), map fst (put a v M) = map fst M.
Proof.
  intros a v M. induction M as [|[b c] M IH]; [reflexivity|]. cbn [put].
  destruct (Nat.eqb a b); cbn [map fst]; [reflexivity | rewrite IH; reflexivity].
Qed.
(* What NoDup (q :: L ++ a :: R) says of the holder q, the node a and its two subtrees. *)
Lemma nodup_parts : forall (q a : nat) L R, NoDup (q :: L ++ a :: R) ->
  q <> a /\ ~ In q L /\ ~ In q R /\ ~ In a L /\ ~ In a R /\ (forall x, In x L -> In x R -> False) /\
  NoDup (a :: L) /\ NoDup (a :: R).
Proof.
  intros q a L R N. apply NoDup_cons_iff in N. destruct N as [Hq N].
  pose proof (NoDup_remove_1 _ _ _ N) as N1. pose proof (NoDup_remove_2 _ _ _ N) as N2.
  split; [intros ->; apply Hq; apply in_or_app; right; left; reflexivity|].
  split; [intros I0; apply Hq; apply in_or_app; left; exact I0|].
  split; [intros I0; apply Hq; apply in_or_app; right; right; exact I0|].
  split; [intros I0; apply N2; apply in_or_app; left; exact I0|].
  split; [intros I0; apply N2; apply in_or_app; right; exact I0|].
  split; [intros x Il Ir; exact (nodup_apart _ _ _ N1 Il Ir)|].
  split; constructor.
  - intros I0. apply N2. apply in_or_app. left. exact I0.
  - exact (NoDup_app_remove_r _ _ N1).
  - intros I0. apply N2. apply in_or_app. right. exact I0.
  - exact (NoDup_app_remove_l _ _ N1).
Qed.
Lemma notin3 : forall (x b a : nat) L, x <> b -> x <> a -> ~ In x L -> ~ In x (b :: a :: L).
Proof. intros x b a L Nb Na NL [E0 | [E0 | I0]]; [exact (Nb (eq_sym E0)) | exact (Na (eq_sym E0)) | exact (NL I0)]. Qed.
Lemma nodup_grown : forall (q b : nat) L L', NoDup (q :: L) -> ~ In b (q :: L) -> Permutation L' (b :: L) ->
  NoDup (q :: L').
Proof.
  intros q b L L' N F P. apply NoDup_cons_iff in N. destruct N as [Hq N].
  eapply Permutation_NoDup; [apply perm_skip; symmetry; exact P|].
  constructor; [intros [E0 | I0]; [apply F; left; exact (eq_sym E0) | exact (Hq I0)]|].
  constructor; [intros I0; apply F; right; exact I0 | exact N].
Qed.
Lemma perm_right : forall (L : list nat) a b R R', Permutation R' (b :: R) ->
  Permutation (L ++ a :: R') (b :: L ++ a :: R).
Proof.
  intros L a b R R' P. transitivity (L ++ a :: b :: R); [apply Permutation_app_head; constructor; exact P|].
  change (L ++ a :: b :: R) with (L ++ [a] ++ b :: R). change (b :: L ++ a :: R) with (b :: L ++ [a] ++ R).
  rewrite !app_assoc. symmetry. apply Permutation_middle.
Qed.
(* What is touched below a node and then by its rebalancing is touched by the insertion. *)
Lemma touches_grown : forall (M2 M' M'' : list (nat * cell)) (b q : nat) (Told Tnew Xs : list nat),
  touches Xs M2 M' -> touches (q :: Tnew) M' M'' -> Permutation Tnew (b :: Told) ->
  (forall x, In x Xs -> x = b \/ In x Told) -> touches (b :: q :: Told) M2 M''.
Proof.
  intros M2 M' M'' b q Told Tnew Xs T1 T2 P Sub x Hx. transitivity (lookup x M').
  - apply T2. intros [E0 | I0]; [apply Hx; right; left; exact E0|].
    destruct (Permutation_in _ P I0) as [E0 | I1]; apply Hx; [left; exact E0 | right; right; exact I1].
  - apply T1. intros I0. destruct (Sub x I0) as [E0 | I1]; apply Hx; [left; exact (eq_sym E0) | right; right; exact I1].
Qed.
(* The name of the next object in storage is none of the tree's. *)
Lemma fresh_cell : forall (B M2 : list (nat * cell)) m2 cq x p t,
  below m2 M2 -> (forall a, In a (cq :: cells t) -> lookup a M2 = lookup a B) ->
  lookup cq B = Some x -> nodes_in B p t -> ~ In m2 (cq :: cells t).
Proof.
  intros B M2 m2 cq x p t Bl Fr Lq N Hin.
  assert (Ly : exists y, lookup m2 B = Some y).
  { destruct Hin as [E0 | I0]; [rewrite <- E0; exists x; exact Lq | exact (nodes_in_cells _ _ _ _ N I0)]. }
  destruct Ly as [y Ly]. rewrite <- (Fr m2 Hin) in Ly. pose proof (Bl _ _ Ly). lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* The tree with a subtree grown by a row, rebalanced at its root. *)

Lemma lifted_left : forall l l' a kk v h r row i b,
  heights_ok (Branch l a kk v h r) -> avl_balanced (tshape (Branch l a kk v h r)) ->
  heights_ok l' -> avl_balanced (tshape l') -> height_gap (tshape l) (tshape l') 1 ->
  rows l' = insert_at i row (rows l) -> i <= List.length (cells l) -> cells l' = insert_at i b (cells l) ->
  let t' := hrebalance (Branch l' a kk v h r) in
  rows t' = insert_at i row (rows (Branch l a kk v h r)) /\ cells t' = insert_at i b (cells (Branch l a kk v h r)) /\
  heights_ok t' /\ avl_balanced (tshape t') /\ height_gap (tshape (Branch l a kk v h r)) (tshape t') 1.
Proof.
  intros l l' a kk v h r row i b [Hl [Hr Eh]] Av Hl' Al' Gl Rw Le Cw t'.
  cbn [NativeKernelOrderedTableHeights.shape avl_balanced] in Av. destruct Av as [Al [Ar Gp]].
  subst t'. rewrite rows_rebalance, cells_rebalance. cbn [rows cells].
  split; [rewrite Rw; symmetry; apply insert_at_app; rewrite rows_cells; exact Le|].
  split; [rewrite Cw; symmetry; apply insert_at_app; exact Le|].
  split; [apply heights_rebalance; assumption|].
  rewrite (shape_rebalance l' a kk v h r Hl' Hr). cbn [NativeKernelOrderedTableHeights.shape].
  exact (rebalance_after_single_change _ (tshape l) (tshape r) (tshape l') (tshape r) (kk, v) (kk, v)
           Al' Ar Gp Gl (height_gap_self _ _) (or_intror eq_refl)).
Qed.
Lemma lifted_right : forall l a kk v h r r' row i b,
  heights_ok (Branch l a kk v h r) -> avl_balanced (tshape (Branch l a kk v h r)) ->
  heights_ok r' -> avl_balanced (tshape r') -> height_gap (tshape r) (tshape r') 1 ->
  rows r' = insert_at i row (rows r) -> cells r' = insert_at i b (cells r) ->
  let t' := hrebalance (Branch l a kk v h r') in
  rows t' = insert_at (S (List.length (cells l)) + i) row (rows (Branch l a kk v h r)) /\
  cells t' = insert_at (S (List.length (cells l)) + i) b (cells (Branch l a kk v h r)) /\
  heights_ok t' /\ avl_balanced (tshape t') /\ height_gap (tshape (Branch l a kk v h r)) (tshape t') 1.
Proof.
  intros l a kk v h r r' row i b [Hl [Hr Eh]] Av Hr' Ar' Gr Rw Cw t'.
  cbn [NativeKernelOrderedTableHeights.shape avl_balanced] in Av. destruct Av as [Al [Ar Gp]].
  subst t'. rewrite rows_rebalance, cells_rebalance. cbn [rows cells].
  split.
  { rewrite Rw.
    replace (S (List.length (cells l)) + i) with (List.length (rows l ++ [(kk, v)]) + i)
      by (rewrite length_app, rows_cells; cbn [List.length]; lia).
    replace (rows l ++ (kk, v) :: rows r) with ((rows l ++ [(kk, v)]) ++ rows r) by (rewrite <- app_assoc; reflexivity).
    rewrite insert_at_shift, <- app_assoc. reflexivity. }
  split.
  { rewrite Cw.
    replace (S (List.length (cells l)) + i) with (List.length (cells l ++ [a]) + i)
      by (rewrite length_app; cbn [List.length]; lia).
    replace (cells l ++ a :: cells r) with ((cells l ++ [a]) ++ cells r) by (rewrite <- app_assoc; reflexivity).
    rewrite insert_at_shift, <- app_assoc. reflexivity. }
  split; [apply heights_rebalance; assumption|].
  rewrite (shape_rebalance l a kk v h r' Hl Hr'). cbn [NativeKernelOrderedTableHeights.shape].
  exact (rebalance_after_single_change _ (tshape l) (tshape r) (tshape l) (tshape r') (kk, v) (kk, v)
           Al Ar' Gp (height_gap_self _ _) Gr (or_introl eq_refl)).
Qed.
(* It is low enough for rebalance to be called on it. *)
Lemma low_mid : forall l a kk v h r l' r',
  heights_ok (Branch l a kk v h r) -> (depth (Branch l a kk v h r) < 2 ^ 28)%Z ->
  heights_ok l' -> heights_ok r' -> height_gap (tshape l) (tshape l') 1 -> height_gap (tshape r) (tshape r') 1 ->
  low (Branch l' a kk v h r').
Proof.
  intros l a kk v h r l' r' [Hl [Hr Eh]] Dp Hl' Hr' Gl Gr. unfold height_gap in Gl, Gr. cbn [depth] in Dp.
  pose proof (depth_height l Hl) as El. pose proof (depth_height r Hr) as Er.
  pose proof (depth_height l' Hl') as El'. pose proof (depth_height r' Hr') as Er'.
  unfold refreshed in Eh. assert (P28 : (2 ^ 28 < 2 ^ 29)%Z) by reflexivity.
  cbn [low]. split; [lia|]. split; apply heights_low; try assumption; lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* The values of the text. *)

(* What insert returns: a pointer to the node of the key and whether the node is new. *)
Definition flagged (q : option place) (z : Z) : value := VObj s_pair [(s_first, VPtr q); (s_second, VInt KBool z)].
Abbreviation answer_pair c b := (flagged (Some (at_cell c)) (Z.b2z b)).

Lemma fresh_flagged : fresh kernel_layout 8 (RPair RPtr (RInt KBool)) = Some (flagged None 0).
Proof. reflexivity. Qed.
Lemma fresh_owner : fresh kernel_layout 8 (RUniq (RClass 25%positive)) = Some (VUniq None).
Proof. reflexivity. Qed.
Lemma initialize_listed : forall batch q z (k : value -> tcommand), (z = 0 \/ z = 1)%Z ->
  initialize kernel_shape kernel_layout batch (RPair RPtr (RInt KBool)) (VInit [VPtr q; VInt KBool z]) k = k (flagged q z).
Proof. intros batch q z k [-> | ->]; reflexivity. Qed.
Lemma obtain_own_value : forall F batch v (k : value -> tcommand), obtain_own F batch (HVal v) k = k v.
Proof. reflexivity. Qed.
Lemma local_flagged : forall A q z (m : spot -> tprog A) (k : A -> tcommand),
  local (flagged q z) m k = TBegin (flagged q z) (fun p => m (Auto p) (fun a => TLeave (k a))).
Proof. reflexivity. Qed.
Lemma splice_nil : forall rs, splice rs [] = rs.
Proof. intros rs. unfold splice. apply app_nil_r. Qed.
Lemma assign_auto_whole : forall a g v w (M : list (nat * cell)),
  assign true ((a, Cell g v) :: M) (at_cell a) w = Some ((a, Cell (S g) w) :: M).
Proof.
  intros a g v w M. rewrite (NativeUnrBufferLogic.assign_whole _ a g v w (lookup_cons_eq _ _ _)).
  rewrite update_cons_eq. reflexivity.
Qed.

Section Rules.
Variable E : platform.
Variable enter : bool -> instance -> positive -> list hrv -> tcommand.
Variable batch : bool.

(* A request at the client's clock, refused and granted. *)
Lemma opens_request_refused : forall T ds k K h e (R : list mark -> tconfig -> Prop),
  serve E (next (client h)) 0 ds = Some e ->
  opens E enter T (TUnwound e K (ticked h)) (fun ms => R (Note (Acquired (next (client h)) ds (Some e)) :: ms)) ->
  opens E enter T (TRunning (TRequest ds k) K h) R.
Proof.
  intros T ds k K h e R Sv H. eapply OStep; [cbn [tstep tperform]; rewrite Sv; reflexivity | exact I |].
  cbn [tnoted]. rewrite Sv. exact H.
Qed.
Lemma opens_request_granted : forall T ds k K h (R : list mark -> tconfig -> Prop),
  serve E (next (client h)) 0 ds = None ->
  opens E enter T (TRunning k K (ticked h)) (fun ms => R (Note (Acquired (next (client h)) ds None) :: ms)) ->
  opens E enter T (TRunning (TRequest ds k) K h) R.
Proof.
  intros T ds k K h R Sv H. eapply OStep; [cbn [tstep tperform]; rewrite Sv; reflexivity | exact I |].
  cbn [tnoted]. rewrite Sv. exact H.
Qed.

(* The result of the call below, assigned to the local that holds the result. *)
Lemma reach_assign_flagged : forall l o z q y k K h h' (R : list note -> tconfig -> Prop),
  spot_fetch h l = Some (flagged o z) -> spot_assign true h l (flagged q y) = Some h' ->
  reach E enter (TRunning (k (HLoc l)) K h')
    (fun ns => R (peeked l (flagged o z) ++ peeked l (flagged o z) ++ wrote true l (flagged q y) ++ ns)) ->
  reach E enter (TRunning (assign_to kernel_shape kernel_layout batch l (HVal (flagged q y)) k) K h) R.
Proof.
  intros l o z q y k K h h' R Fe As H.
  cbv beta iota delta [assign_to sequel obtain_own done peek].
  eapply reach_peek; [exact Fe|].
  cbv beta iota delta [flagged store_converted sequel peek].
  eapply reach_peek; [exact Fe|].
  change (adapt kernel_layout (VObj s_pair [(s_first, VPtr o); (s_second, VInt KBool z)])
            (VObj s_pair [(s_first, VPtr q); (s_second, VInt KBool y)])) with (Some (flagged q y)).
  cbv beta iota delta [given done store sequel is_scalar negb flagged].
  eapply reach_write; [exact As|]. exact H.
Qed.
(* The result moved out of its local at the return. *)
Lemma reach_into_flagged_move : forall l q z k K h h' (R : list note -> tconfig -> Prop),
  spot_fetch h l = Some (flagged q z) -> spot_assign false h l (flagged q z) = Some h' ->
  reach E enter (TRunning (k (flagged q z)) K h') (fun ns => R (looked l (flagged q z) ++ wrote false l (flagged q z) ++ ns)) ->
  reach E enter (TRunning (into_own kernel_shape kernel_layout batch (RPair RPtr (RInt KBool)) (HMove l) k) K h) R.
Proof.
  intros l q z k K h h' R Fe As H.
  cbv beta iota delta [into_own sequel obtain_own load].
  eapply reach_load; [exact Fe | reflexivity |].
  cbv beta iota delta [flagged is_scalar store sequel done].
  change (vacated (VObj s_pair [(s_first, VPtr q); (s_second, VInt KBool z)])) with (flagged q z).
  eapply reach_write; [exact As|].
  change (initialize kernel_shape kernel_layout batch (RPair RPtr (RInt KBool))
            (VObj s_pair [(s_first, VPtr q); (s_second, VInt KBool z)]) k) with (k (flagged q z)).
  exact H.
Qed.
End Rules.

(* ------------------------------------------------------------------------ *)
(* What insert leaves where the row was made, or where making it threw: said
   of the store h2 the row program ended in, with the automatic objects A2 of
   the caller. What is returned is `ans` of the new node: insert returns the
   pointer to it and `true`, and the members that call insert make their own
   answers of that (NativeUnrTableMembers). *)
Definition grown (ans : nat -> hrv) (cq gq : nat) (cc : sym) (pre post : list (sym * value)) (f : sym)
    (p : option nat) (t : tree)
    (J : list (nat * cell)) (n1 i : nat) (h2 : hstore) (A2 : list (nat * cell)) (x : ending (value * value))
    (h' : hstore) (r : ending hrv) : Prop :=
  client h' = client h2 /\ operation h' = operation h2 /\ asked h' = asked h2 /\
  memory (autos h') = J ++ A2 /\ n1 <= next (autos h') /\
  match x with
  | Thrown e => r = Thrown e /\ blocks h' = blocks h2
  | Normal row =>
      let b := next (blocks h2) in
      r = Normal (ans b) /\ next (blocks h') = S b /\
      map fst (memory (blocks h')) = b :: map fst (memory (blocks h2)) /\
      touches (b :: cq :: cells t) (memory (blocks h2)) (memory (blocks h')) /\
      exists t', lookup cq (memory (blocks h')) = Some (Cell gq (holder cc pre post f (owner_of t'))) /\
        nodes_in (memory (blocks h')) p t' /\
        rows t' = insert_at i row (rows t) /\ cells t' = insert_at i b (cells t) /\
        heights_ok t' /\ avl_balanced (tshape t') /\ height_gap (tshape t) (tshape t') 1
  end.
(* From every end of the row program the run goes on to the end of insert. *)
Definition ascends (E : platform) (T : instance) (ans : nat -> hrv) (B : list (nat * cell)) (cq gq : nat) (cc : sym)
    (pre post : list (sym * value)) (f : sym) (p : option nat) (t : tree) (J : list (nat * cell)) (n1 i : nat)
    (k : hrv -> tcommand) (K : list tframe) (J1 : list (nat * cell)) (n2 : nat) (k1 : value -> tcommand)
    (K1 : list tframe) : Prop :=
  forall h2 A2 (x : ending (value * value)),
    memory (autos h2) = J1 ++ A2 -> n2 <= next (autos h2) ->
    (forall a, In a (cq :: cells t) -> lookup a (memory (blocks h2)) = lookup a B) ->
    below (next (blocks h2)) (memory (blocks h2)) ->
    opens E kernel_table T (lands (fun e : value * value => k1 (VPair (fst e) (snd e))) K1 h2 x)
      (fun ms' y' => ms' = [] /\ exists h' r, y' = lands k K h' r /\ grown ans cq gq cc pre post f p t J n1 i h2 A2 x h' r).

(* Automatic objects begun after n: an outer spot names none of them. *)
Lemma fetch_outer_over : forall C A B op q n J n1 l, outer n l -> Forall (fun x : nat * cell => n <= fst x) J ->
  spot_fetch (HStore C (State (J ++ A) n1) B op q) l = spot_fetch (HStore C (State A n) B op q) l.
Proof.
  intros C A B op q n J n1 l Out HJ. induction HJ as [|[j c] J Hj HJ IH]; cbn [app]; [apply fetch_outer_aged|].
  cbn [fst] in Hj. rewrite (fetch_outer_pushed C (J ++ A) B op q n n1 j c l Out Hj).
  rewrite (fetch_outer_aged C (J ++ A) B op q n1 n l). exact IH.
Qed.

(* ------------------------------------------------------------------------ *)
(* Tactics. *)
Ltac whole := cbn [spot_assign member_spot client autos blocks memory next]; rewrite assign_auto_whole; reflexivity.
Ltac mine1 :=
  lazymatch goal with
  | |- reach _ _ (TRunning ?c _ _) _ =>
      lazymatch c with
      | TPlace _ _ => apply reach_place; stores
      | local (flagged _ _) _ _ => rewrite local_flagged
      | obtain_own _ _ (HVal _) _ => rewrite obtain_own_value
      | initialize _ _ _ (RPair RPtr (RInt KBool)) (VInit [VPtr _; VInt KBool 0%Z]) _ =>
          rewrite (initialize_listed _ _ 0%Z _ (or_introl eq_refl))
      | initialize _ _ _ (RPair RPtr (RInt KBool)) (VInit [VPtr _; VInt KBool 1%Z]) _ =>
          rewrite (initialize_listed _ _ 1%Z _ (or_intror eq_refl))
      | into_own _ _ _ (RInt (KI 32)) (HVal (VInt (KI 32) 1%Z)) _ => apply reach_into_i32; [reflexivity|]
      | assign_to _ _ _ _ (HVal (flagged _ _)) _ => eapply reach_assign_flagged; [fetches | whole |]
      | into_own _ _ _ (RPair RPtr (RInt KBool)) (HMove _) _ => eapply reach_into_flagged_move; [fetches | assigns |]
      end
  end; tidy.
Ltac step1 := first [mine1 | go1 | more1].
Ltac ostep1 := first
  [ eapply opens_quiet; [let R0 := fresh "R0" in let H0 := fresh "H0" in intros R0 H0; step1; exact H0 |]
  | eapply opens_onward; [let R0 := fresh "R0" in let H0 := fresh "H0" in intros R0 H0; step1; exact H0 |] ]; tidy.
Ltac osteps := repeat ostep1.
(* The automatic objects of this function are above the caller's. *)
Ltac above HJ := repeat (constructor; [cbn [fst]; lia|]); exact HJ.
(* The program for a key that is an lvalue or an xvalue: one text, with the key passed on as it came. *)
Ltac generic_117 ks Hkey :=
  lazymatch goal with |- opens _ _ _ (TRunning (code_117 ?b ?T ?o ?l ?p ?key ?rest ?k) _ _) _ =>
    let c := eval cbv beta iota delta [code_117] in (code_117 b T o l p (HMove ks) rest k) in
    let g := eval pattern (HMove ks) in c in
    lazymatch g with ?G _ =>
      replace (code_117 b T o l p key rest k) with (G key)
        by (let Ek := fresh "Ek" in destruct Hkey as [Ek | Ek]; rewrite Ek; reflexivity)
    end
  end; cbv beta.
Ltac generic_107 ks Hkey :=
  lazymatch goal with |- opens _ _ _ (TRunning (code_107 ?b ?T ?o ?p ?key ?rest ?k) _ _) _ =>
    let c := eval cbv beta iota delta [code_107] in (code_107 b T o p (HMove ks) rest k) in
    let g := eval pattern (HMove ks) in c in
    lazymatch g with ?G _ =>
      replace (code_107 b T o p key rest k) with (G key)
        by (let Ek := fresh "Ek" in destruct Hkey as [Ek | Ek]; rewrite Ek; reflexivity)
    end
  end; cbv beta.

(* ------------------------------------------------------------------------ *)
(* insert. *)
Theorem insert_walk : forall (E : platform) T C A n B m op q ks key rest (X : option value -> Prop) c z,
  (key = HLoc ks \/ key = HMove ks) -> outer n ks ->
  (forall C', (i_order T = None -> C' = C) -> X (spot_fetch (HStore C' (State A n) (State B m) op q) ks)) ->
  (i_order T = None ->
     spot_fetch (HStore C (State A n) (State B m) op q) ks = Some (VInt c z) /\ is_seen ks = false) ->
  forall u cq gq cc pre post f p,
  lookup cq B = Some (Cell gq (holder cc pre post f (owner_of u))) -> apart f pre ->
  nodes_in B p u -> NoDup (cq :: cells u) -> heights_ok u -> avl_balanced (tshape u) -> (depth u < 2 ^ 28)%Z ->
  (i_order T = None -> kinded c u) ->
  forall C1 J n1 k K (R : list mark -> tconfig -> Prop),
  (i_order T = None -> C1 = C) -> Forall (fun x : nat * cell => n <= fst x) J -> n <= n1 ->
  (* the key is there *)
  (forall ms i a C2 n2, descent ks X u ms i (Some a) -> (i_order T = None -> C2 = C) -> n1 <= n2 ->
     opens E kernel_table T
       (TRunning (k (HVal (answer_pair a false))) K (HStore C2 (State (J ++ A) n2) (State B m) op q))
       (fun ms' => R (ms ++ ms'))) ->
  (* a comparison threw *)
  (forall ms e C2 n2, refused ks X u ms e -> i_order T <> None -> n1 <= n2 ->
     opens E kernel_table T (TUnwound e K (HStore C2 (State (J ++ A) n2) (State B m) op q))
       (fun ms' => R (ms ++ ms'))) ->
  (* the storage of the row was refused *)
  (forall ms i C2 n2 e, descent ks X u ms i None -> (i_order T = None -> C2 = C) -> n1 <= n2 ->
     serve E (next C2) 0 (row_need T) = Some e ->
     opens E kernel_table T
       (TUnwound e K (HStore (State (memory C2) (S (next C2))) (State (J ++ A) n2) (State B m) op q))
       (fun ms' => R ((ms ++ [Note (Acquired (next C2) (row_need T) (Some e))]) ++ ms'))) ->
  (* the row is about to be made *)
  (forall ms i C2 J1 n2 k1 K1, descent ks X u ms i None -> (i_order T = None -> C2 = C) ->
     serve E (next C2) 0 (row_need T) = None -> Forall (fun x : nat * cell => n <= fst x) J1 -> n <= n2 ->
     ascends E T (fun b => HVal (answer_pair b true)) B cq gq cc pre post f p u J n1 i k K J1 n2 k1 K1 ->
     R (ms ++ [Note (Acquired (next C2) (row_need T) None)])
       (TRunning (row_of false T key rest k1) K1
          (HStore (State (memory C2) (S (next C2))) (State (J1 ++ A) n2) (State B m) op q))) ->
  opens E kernel_table T
    (TRunning (code_117 false T (kernel_ops false T) (Slot (member (at_cell cq) f))
                 (HVal (VPtr (option_map at_cell p))) key rest k) K
       (HStore C1 (State (J ++ A) n1) (State B m) op q)) R.
Proof.
  intros E T C A n B m op q ks key rest X c z Hkey Out HX NatK.
  induction u as [|l IHl a kk v h r IHr];
    intros cq gq cc pre post f p Lq Ap Nu ND Hh Av Dp Ku C1 J n1 k K R HC HJ Hn Fin Thr Deny Park.
  - (* no node: it is made here *)
    generic_117 ks Hkey. open. cbn [member_spot]. rewrite ?splice_nil. osteps.
    cbv beta iota delta [make_node acquire sequel call read house done].
    destruct (serve E (next C1) 0 (row_need T)) as [e|] eqn:Sv.
    + eapply opens_request_refused; [exact Sv|]. stores. osteps.
      apply (Deny [] 0 C1 _ e (DLeaf ks X) HC); [lia | exact Sv].
    + eapply opens_request_granted; [exact Sv|]. stores.
      eapply opens_quiet; [intros R0 H0; apply reach_call; exact H0|]. rewrite enters_107.
      generic_107 ks Hkey. open. cbn [member_spot]. rewrite ?splice_nil, ?fresh_owner. osteps.
      lazymatch goal with |- opens _ _ _ (TRunning ?cmd _ _) _ =>
        lazymatch cmd with context [TLeave (TWrite false ?sp _ ?c2)] =>
          pose (k1 := fun row : value => TWrite false sp row c2);
          assert (Erow : cmd = row_of false T key rest k1)
            by (unfold k1; generalize rest; intros [|r0 [|s0 [|u0 rest0]]]; reflexivity)
        end end.
      rewrite Erow. apply OHere.
      eapply (Park [] 0 C1 (_ :: _ :: _ :: J) _ k1 _ (DLeaf ks X) HC Sv); [above HJ | lia |].
      intros h2 A2 x Ea Hn2 Fr Bl. destruct h2 as [C2 [Au2 n2] [M2 m2] op2 q2].
      cbn [autos memory next blocks] in Ea, Hn2, Fr, Bl. subst Au2.
      assert (Lq2 : lookup cq M2 = Some (Cell gq (holder cc pre post f (VUniq None))))
        by (rewrite (Fr cq (or_introl eq_refl)); exact Lq).
      pose proof (Bl _ _ Lq2) as Hb.
      destruct x as [[kx vx]|e]; cbn [lands fst snd]; unfold k1.
      * tidy. osteps. rewrite put_cons_ne by lia.
        apply OHere. split; [reflexivity|]. eexists _, (Normal _). split; [reflexivity|].
        unfold grown. cbn [client operation asked autos memory next blocks].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
        split; [reflexivity|]. split; [reflexivity|].
        split; [cbn [map fst]; rewrite put_names; reflexivity|].
        split.
        { intros x0 Hx0. rewrite lookup_cons_ne by (intros ->; apply Hx0; cbn [In]; auto).
          rewrite lookup_put_other by (intros ->; apply Hx0; cbn [In]; auto). reflexivity. }
        exists (Branch Leaf m2 kx vx 1 Leaf).
        split; [rewrite lookup_cons_ne by lia; eapply lookup_put_same; exact Lq2|].
        split; [cbn [nodes_in]; split; [eexists; apply lookup_cons_eq | split; exact I]|].
        split; [reflexivity|]. split; [reflexivity|].
        split; [cbn [heights_ok]; repeat split|].
        split; [cbn; unfold height_gap; cbn; repeat split; lia | unfold height_gap; cbn; lia].
      * tidy. osteps. apply OHere. split; [reflexivity|]. eexists _, (Thrown e). split; [reflexivity|].
        unfold grown. cbn [client operation asked autos memory next blocks]. repeat split; try reflexivity; lia.
  - (* a node: the key against its key *)
    destruct Nu as [[g La] [Nl Nr]]. pose proof Hh as [Hl [Hr Eh]].
    pose proof Av as Av0. cbn [NativeKernelOrderedTableHeights.shape avl_balanced] in Av0. destruct Av0 as [Al [Ar Gp]].
    destruct (heights_children l a kk v h r Hh) as [Dl Dr]. cbn [depth] in Dp. cbn [cells] in ND.
    destruct (nodup_parts cq a (cells l) (cells r) ND) as (Nqa & Nql & Nqr & Nal & Nar & Dlr & NDl & NDr).
    assert (Kl : i_order T = None -> kinded c l /\ (exists zx, kk = VInt c zx) /\ kinded c r)
      by (intros Hn0; exact (kinded_branch _ _ _ _ _ _ _ (Ku Hn0))).
    assert (Apl : apart s_left [(s_row, VPair kk v)]) by (repeat constructor; cbv; discriminate).
    assert (Apr : apart s_right [(s_row, VPair kk v); (s_left, owner_of l)]) by (repeat constructor; cbv; discriminate).
    generic_117 ks Hkey. open. cbn [member_spot]. rewrite ?splice_nil, ?fresh_flagged. osteps.
    lazymatch goal with |- opens _ _ _ (TRunning (order _ (HLoc _) (HLoc ?b) _) _ ?h0) _ =>
      assert (Fb : spot_fetch h0 b = Some kk) by fetches;
      assert (Fk : spot_fetch h0 ks = spot_fetch (HStore C1 (State A n) (State B m) op q) ks)
        by (apply (fetch_outer_over C1 A (State B m) op q n (_ :: _ :: J)); [exact Out | above HJ]) end.
    apply opens_compare.
    + intros Hn0. destruct (NatK Hn0) as [Kc Unseen]. destruct (Kl Hn0) as (_ & (zx & Ek) & _).
      exists c, z, zx. split; [rewrite Fk, (HC Hn0); exact Kc|]. split; [rewrite Fb, Ek; reflexivity|].
      split; [exact Unseen | reflexivity].
    + intros C2 answer HC2. rewrite Fb, Fk. cbn [client] in HC2.
      assert (HC2' : i_order T = None -> C2 = C) by (intros Hn0; rewrite (HC2 Hn0); exact (HC Hn0)).
      destruct answer; tidy; osteps.
      * (* before the key of the node: into the left subtree *)
        eapply opens_quiet; [intros R0 H0; apply reach_call; exact H0|]. rewrite enters_117.
        eapply (IHl a g s_node [(s_row, VPair kk v)]
                  [(s_right, owner_of r); (s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) h)]
                  s_left (Some a) La Apl Nl NDl Hl Al ltac:(lia) (fun Hn0 => proj1 (Kl Hn0))
                  C2 ((S n1, _) :: (n1, _) :: J) (S (S n1)) TReturn); [exact HC2' | above HJ | lia | | | |].
        -- intros ms i x C3 n3 D HC3 Le. tidy. osteps.
           apply (Fin (_ :: ms) i x C3 n3); [apply DLeft; [apply HX; same | exact D] | exact HC3 | lia].
        -- intros ms e C3 n3 Rf Hn0 Le. tidy. osteps.
           apply (Thr (_ :: ms) e C3 n3); [apply RLeft; [apply HX; same | exact Rf] | exact Hn0 | lia].
        -- intros ms i C3 n3 e D HC3 Le Sv. tidy. osteps.
           apply (Deny (_ :: ms) i C3 n3 e); [apply DLeft; [apply HX; same | exact D] | exact HC3 | lia | exact Sv].
        -- intros ms i C3 J1 n3 k1 K1 D HC3 Sv HJ1 Hn3 G.
           apply (Park (_ :: ms) i C3 J1 n3 k1 K1);
             [apply DLeft; [apply HX; same | exact D] | exact HC3 | exact Sv | exact HJ1 | exact Hn3 |].
           pose proof (descent_rank _ _ _ _ _ _ D eq_refl) as Li.
           intros h2 A2 x Ea Hn4 Fr Bl.
           eapply opens_then; [apply (G h2 A2 x Ea Hn4); [|exact Bl]|].
           { intros c0 Hc0. apply Fr. cbn [cells]. destruct Hc0 as [E0 | Hc0];
               [rewrite <- E0; right; apply in_or_app; right; left; reflexivity | right; apply in_or_app; left; exact Hc0]. }
           intros ms' y' (-> & h' & r' & -> & Gr). cbn [app].
           pose proof (fresh_cell B _ _ cq _ p (Branch l a kk v h r) Bl Fr Lq (conj (ex_intro _ g La) (conj Nl Nr))) as Fm.
           destruct h' as [C' [Au' n'] [M' m'] op' q']. destruct h2 as [C2' [Au2 n2] [M2 m2] op2 q2].
           unfold grown in Gr. cbn [client operation asked autos memory next blocks] in Gr, Ea, Hn4, Fr, Bl, Fm.
           cbn [cells] in Fr, Fm. destruct Gr as (-> & -> & -> & -> & Le' & Gr). subst Au2.
           destruct x as [row|e].
           ++ destruct Gr as (-> & -> & Sp & To & l' & La' & Nl' & Rw & Cw & Hl' & Al' & Gl').
              assert (Pm : Permutation (cells l') (m2 :: cells l)) by (rewrite Cw; apply insert_at_perm).
              assert (Nqm : cq <> m2) by (intros ->; apply Fm; left; reflexivity).
              assert (Lq' : lookup cq M' = Some (Cell gq (holder cc pre post f (owner a)))).
              { rewrite (To cq (notin3 cq m2 a (cells l) Nqm Nqa Nql)), (Fr cq (or_introl eq_refl)). exact Lq. }
              assert (Nm : nodes_in M' p (Branch l' a kk v h r)).
              { cbn [nodes_in]. split; [exists g; exact La'|]. split; [exact Nl'|].
                eapply nodes_in_frame; [|exact Nr]. intros c0 Hc0.
                assert (Ic : In c0 (cq :: cells l ++ a :: cells r)) by (right; apply in_or_app; right; right; exact Hc0).
                transitivity (lookup c0 M2); [apply To | exact (Fr c0 Ic)].
                apply notin3; [intros ->; exact (Fm Ic) | intros ->; exact (Nar Hc0) | intros Il; exact (Dlr c0 Il Hc0)]. }
              assert (NDm : NoDup (cq :: cells (Branch l' a kk v h r)))
                by exact (nodup_grown cq m2 _ _ ND Fm (Permutation_app_tail (a :: cells r) Pm)).
              assert (Lw : low (Branch l' a kk v h r))
                by exact (low_mid l a kk v h r l' r Hh Dp Hl' Hr Gl' (height_gap_self _ _)).
              tidy. osteps.
              eapply opens_called_twp;
                [apply enters_113
                | eapply (rebalance_goal_holds E false T _ cq gq cc pre post f p (Branch l' a kk v h r));
                    cbn [blocks memory]; [exact Lq' | exact Ap | exact Nm | exact NDm | exact Lw] |].
              intros ns h'' rr (-> & -> & Kp & Nx & Sp'' & To'' & Lq'' & N''). settles Kp Nx. osteps.
              apply OHere. split; [reflexivity|]. eexists _, (Normal _). split; [reflexivity|].
              unfold grown. cbn [client operation asked autos memory next blocks].
              split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
              split; [reflexivity|]. split; [reflexivity|].
              split; [rewrite Sp''; exact Sp|].
              split.
              { apply (touches_grown M2 M' _ m2 cq (cells l ++ a :: cells r) _ (m2 :: a :: cells l) To To''
                         (Permutation_app_tail (a :: cells r) Pm)).
                intros x0 [E0 | [E0 | I0]];
                  [left; exact (eq_sym E0) | right; apply in_or_app; right; left; exact E0
                  | right; apply in_or_app; left; exact I0]. }
              exists (hrebalance (Branch l' a kk v h r)). split; [exact Lq''|]. split; [exact N''|].
              exact (lifted_left l l' a kk v h r row i m2 Hh Av Hl' Al' Gl' Rw Li Cw).
           ++ destruct Gr as [-> Eb]. injection Eb as -> ->. tidy. osteps.
              apply OHere. split; [reflexivity|]. eexists _, (Thrown e). split; [reflexivity|].
              unfold grown. cbn [client operation asked autos memory next blocks]. repeat split; try reflexivity; lia.
      * (* not before it: is the key of the node before the key? *)
        lazymatch goal with |- opens _ _ _ (TRunning (order _ (HLoc ?b) (HLoc _) _) _ ?h0) _ =>
          assert (Fb2 : spot_fetch h0 b = Some kk) by fetches;
          assert (Fk2 : spot_fetch h0 ks = spot_fetch (HStore C2 (State A n) (State B m) op q) ks)
            by (apply (fetch_outer_over C2 A (State B m) op q n (_ :: _ :: J)); [exact Out | above HJ]) end.
        apply opens_compare.
        -- intros Hn0. destruct (NatK Hn0) as [Kc Unseen]. destruct (Kl Hn0) as (_ & (zx & Ek) & _).
           exists c, zx, z. split; [rewrite Fb2, Ek; reflexivity|]. split; [rewrite Fk2, (HC2' Hn0); exact Kc|].
           split; [reflexivity | exact Unseen].
        -- intros C3 answer HC3. rewrite Fb2, Fk2. cbn [client] in HC3.
           assert (HC3' : i_order T = None -> C3 = C) by (intros Hn0; rewrite (HC3 Hn0); exact (HC2' Hn0)).
           destruct answer; tidy; osteps.
           ++ (* after the key of the node: into the right subtree *)
              eapply opens_quiet; [intros R0 H0; apply reach_call; exact H0|]. rewrite enters_117.
              eapply (IHr a g s_node [(s_row, VPair kk v); (s_left, owner_of l)]
                        [(s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) h)]
                        s_right (Some a) La Apr Nr NDr Hr Ar ltac:(lia) (fun Hn0 => proj2 (proj2 (Kl Hn0)))
                        C3 ((S n1, _) :: (n1, _) :: J) (S (S n1)) TReturn); [exact HC3' | above HJ | lia | | | |].
              ** intros ms i x C4 n4 D HC4 Le. tidy. osteps.
                 apply (Fin (_ :: _ :: ms) (S (List.length (cells l)) + i) x C4 n4);
                   [apply DRight; [apply HX; same | apply HX; same | exact D] | exact HC4 | lia].
              ** intros ms e C4 n4 Rf Hn0 Le. tidy. osteps.
                 apply (Thr (_ :: _ :: ms) e C4 n4); [apply RRight; [apply HX; same | apply HX; same | exact Rf] | exact Hn0 | lia].
              ** intros ms i C4 n4 e D HC4 Le Sv. tidy. osteps.
                 apply (Deny (_ :: _ :: ms) (S (List.length (cells l)) + i) C4 n4 e);
                   [apply DRight; [apply HX; same | apply HX; same | exact D] | exact HC4 | lia | exact Sv].
              ** intros ms i C4 J1 n4 k1 K1 D HC4 Sv HJ1 Hn4 G.
                 apply (Park (_ :: _ :: ms) (S (List.length (cells l)) + i) C4 J1 n4 k1 K1);
                   [apply DRight; [apply HX; same | apply HX; same | exact D] | exact HC4 | exact Sv | exact HJ1 | exact Hn4 |].
                 intros h2 A2 x Ea Hn5 Fr Bl.
                 eapply opens_then; [apply (G h2 A2 x Ea Hn5); [|exact Bl]|].
                 { intros c0 Hc0. apply Fr. cbn [cells]. destruct Hc0 as [E0 | Hc0];
                     [rewrite <- E0; right; apply in_or_app; right; left; reflexivity
                     | right; apply in_or_app; right; right; exact Hc0]. }
                 intros ms' y' (-> & h' & r' & -> & Gr). cbn [app].
                 pose proof (fresh_cell B _ _ cq _ p (Branch l a kk v h r) Bl Fr Lq (conj (ex_intro _ g La) (conj Nl Nr))) as Fm.
                 destruct h' as [C' [Au' n'] [M' m'] op' q']. destruct h2 as [C2' [Au2 n2] [M2 m2] op2 q2].
                 unfold grown in Gr. cbn [client operation asked autos memory next blocks] in Gr, Ea, Hn5, Fr, Bl, Fm.
                 cbn [cells] in Fr, Fm. destruct Gr as (-> & -> & -> & -> & Le' & Gr). subst Au2.
                 destruct x as [row|e].
                 --- destruct Gr as (-> & -> & Sp & To & r2 & La' & Nr' & Rw & Cw & Hr' & Ar' & Gr').
                     assert (Pm : Permutation (cells r2) (m2 :: cells r)) by (rewrite Cw; apply insert_at_perm).
                     assert (Nqm : cq <> m2) by (intros ->; apply Fm; left; reflexivity).
                     assert (Lq' : lookup cq M' = Some (Cell gq (holder cc pre post f (owner a)))).
                     { rewrite (To cq (notin3 cq m2 a (cells r) Nqm Nqa Nqr)), (Fr cq (or_introl eq_refl)). exact Lq. }
                     assert (Nm : nodes_in M' p (Branch l a kk v h r2)).
                     { cbn [nodes_in]. split; [exists g; exact La'|]. split; [|exact Nr'].
                       eapply nodes_in_frame; [|exact Nl]. intros c0 Hc0.
                       assert (Ic : In c0 (cq :: cells l ++ a :: cells r)) by (right; apply in_or_app; left; exact Hc0).
                       transitivity (lookup c0 M2); [apply To | exact (Fr c0 Ic)].
                       apply notin3; [intros ->; exact (Fm Ic) | intros ->; exact (Nal Hc0) | intros Ir; exact (Dlr c0 Hc0 Ir)]. }
                     assert (NDm : NoDup (cq :: cells (Branch l a kk v h r2)))
                       by exact (nodup_grown cq m2 _ _ ND Fm (perm_right (cells l) a m2 (cells r) (cells r2) Pm)).
                     assert (Lw : low (Branch l a kk v h r2))
                       by exact (low_mid l a kk v h r l r2 Hh Dp Hl Hr' (height_gap_self _ _) Gr').
                     tidy. osteps.
                     eapply opens_called_twp;
                       [apply enters_113
                       | eapply (rebalance_goal_holds E false T _ cq gq cc pre post f p (Branch l a kk v h r2));
                           cbn [blocks memory]; [exact Lq' | exact Ap | exact Nm | exact NDm | exact Lw] |].
                     intros ns h'' rr (-> & -> & Kp & Nx & Sp'' & To'' & Lq'' & N''). settles Kp Nx. osteps.
                     apply OHere. split; [reflexivity|]. eexists _, (Normal _). split; [reflexivity|].
                     unfold grown. cbn [client operation asked autos memory next blocks].
                     split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
                     split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
                     split; [rewrite Sp''; exact Sp|].
                     split.
                     { apply (touches_grown M2 M' _ m2 cq (cells l ++ a :: cells r) _ (m2 :: a :: cells r) To To''
                                (perm_right (cells l) a m2 (cells r) (cells r2) Pm)).
                       intros x0 [E0 | [E0 | I0]];
                         [left; exact (eq_sym E0) | right; apply in_or_app; right; left; exact E0
                         | right; apply in_or_app; right; right; exact I0]. }
                     exists (hrebalance (Branch l a kk v h r2)). split; [exact Lq''|]. split; [exact N''|].
                     exact (lifted_right l a kk v h r r2 row i m2 Hh Av Hr' Ar' Gr' Rw Cw).
                 --- destruct Gr as [-> Eb]. injection Eb as -> ->. tidy. osteps.
                     apply OHere. split; [reflexivity|]. eexists _, (Thrown e). split; [reflexivity|].
                     unfold grown. cbn [client operation asked autos memory next blocks].
                     repeat split; try reflexivity; lia.
           ++ (* neither: the key of the node is the key *)
              apply (Fin [_; _] (List.length (cells l)) a C3 _); [apply DHere; apply HX; same | exact HC3' | lia].
        -- intros C3 e Hn0. tidy. osteps. apply (Thr [_; _] e C3 _); [apply RSecond; apply HX; same | exact Hn0 | lia].
    + intros C2 e Hn0. tidy. osteps. apply (Thr [_] e C2 _); [apply RFirst | exact Hn0 | lia].
Qed.
