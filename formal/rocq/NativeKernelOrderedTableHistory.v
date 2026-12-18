(* Successive erase(key) calls with keys held outside the table. The
   references are checked at the start. Their values and the placement of
   every surviving node are recovered after each call. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeCxxDepth NativeCxxMaps NativeKernelProgram NativeKernelOrderedTable
  NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelPlatforms.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

Fixpoint run_keys {A} (op : A -> exec rv) (keys : list A) : exec (list rv) :=
  match keys with
  | [] => ret []
  | k :: ks => r <- op k ; rs <- run_keys op ks ; ret (r :: rs)
  end.

Definition external_key tk (dom : value -> Prop) M a t (arg : place * value) :=
  let '(q, x) := arg in fetch M q = Some x /\ ~ In (root q) (a :: cells t) /\ dom x /\ native_key tk x.

Lemma keys_kept : forall tk dom M a t args N t',
  Forall (external_key tk dom M a t) args ->
  touches (a :: cells t) M N -> incl (cells t') (cells t) ->
  Forall (external_key tk dom N a t') args.
Proof.
  intros tk dom M a t args N t' K Frame Sub.
  rewrite Forall_forall in K |- *. intros [q x] I. destruct (K _ I) as [F [A D]].
  split.
  - unfold fetch in *. now rewrite Frame by exact A.
  - split; [|exact D]. intros [H|H]; apply A; [left|right; apply Sub]; exact H.
Qed.

Definition booleans (bs : list bool) := map (fun b => RVal (VBool b)) bs.
Definition counts (bs : list bool) := map (fun b : bool => RVal (VSize (if b then 1 else 0))) bs.

Theorem erase_history : forall E tk tv f dom less ltb a c o,
  steady less -> strict_weak dom less ltb ->
  forall args g t M n V m,
  table_rep E tk tv f dom ltb a c o g t (State M n) (State V m) ->
  Forall (external_key tk dom M a t) args ->
  wp (run_keys (fun q => table_run E tk tv less tb_erase [RLoc (at_cell a); RLoc q]) (map fst args))
    (fun s results => n <= next s /\ touches (a :: cells t) M (memory s) /\
      wp (run_keys (map_erase kernel_layout less (at_cell c)) (map snd args))
        (fun u answers => exists bs t',
          length bs = length args /\ results = booleans bs /\ answers = counts bs /\
          incl (cells t') (cells t) /\ length (rows t') + count_occ Bool.bool_dec bs true = length (rows t) /\
          table_rep E tk tv f dom ltb a c o (g + count_occ Bool.bool_dec bs true) t' s u)
        (fun _ _ => False) (State V m))
    (fun _ _ => False) (State M n).
Proof.
  intros E tk tv f dom less ltb a c o St SW args.
  induction args as [|[q x] args IH]; intros g t M n V m Rep Keys.
  - apply wp_ret. split; [apply Nat.le_refl|]. split; [intros z _; reflexivity|].
    apply wp_ret. exists [], t. cbn [count_occ]. rewrite !Nat.add_0_r.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [apply incl_refl|]. auto.
  - inversion_clear Keys as [|? ? Head Rest]. destruct Head as [F [Away [Dx K]]].
    cbn [map fst snd run_keys]. apply wp_chain. eapply wp_mono;
      [exact (erase_step E tk tv f dom less ltb a c o g t M n V m q x St SW Rep F Dx K)| |intros ? ? []].
    intros [N n'] r [Bound [Frame [[ [W m'] w | | | ] [Run Post]]]]; try contradiction.
    destruct Post as [found [t' [-> [-> [Rep' Change]]]]].
    assert (Sub : incl (cells t') (cells t) /\
                  length (rows t') + (if found then 1 else 0) = length (rows t)).
    { destruct found.
      - destruct Change as [[i [b [At [Cells Rows]]]] _]. rewrite Cells, Rows. split.
        + intros z I. eapply in_remove_at. exact I.
        + assert (I : i < length (cells t)) by (apply nth_error_Some; congruence).
          rewrite cells_length in I. pose proof (length_remove_at _ _ _ I). lia.
      - destruct Change as [_ [_ ->]]. split; [apply incl_refl|lia]. }
    destruct Sub as [Sub Len]. cbn [next memory] in Bound, Frame.
    apply wp_chain. eapply wp_mono;
      [exact (IH _ _ N n' W m' Rep' (keys_kept _ _ _ _ _ _ _ _ Rest Frame Sub))| |intros ? ? []].
    intros s rs [Ns [Other Later]]. apply wp_ret. split; [lia|]. split.
    + intros z A. rewrite Other, Frame; [reflexivity|exact A|].
      intros [Z|Z]; apply A; [left|right; apply Sub]; exact Z.
    + apply wp_chain. exists (Returned (State W m') (RVal (VSize (if found then 1 else 0)))).
      split; [exact Run|]. apply wp_chain. eapply wp_mono; [exact Later| |intros ? ? []].
      intros u ws (bs & last & L & -> & -> & S & R & Final). apply wp_ret.
      exists (found :: bs), last. split; [cbn [length]; congruence|].
      split; [reflexivity|]. split; [reflexivity|].
      split; [eapply incl_tran; eassumption|]. cbn [count_occ]. destruct (Bool.bool_dec found true) as [->|H].
      * split; [lia|]. rewrite Nat.add_succ_r. exact Final.
      * destruct found; [contradiction|]. split; [lia|exact Final].
Qed.

Definition index_domain (x : value) := exists z, x = VInt (KU 32) z /\ in_kind (KU 32) z = true.
Definition index_less (x y : value) :=
  match x, y with VInt _ u, VInt _ v => (u <? v)%Z | _, _ => false end.

Lemma index_order : strict_weak index_domain natural_order index_less.
Proof.
  constructor.
  - intros x [z [-> _]]. reflexivity.
  - intros x y s [p [-> _]] [q [-> _]]. exists 0. intros. reflexivity.
  - intros x [z [-> _]]. apply Z.ltb_irrefl.
  - intros x y z [p [-> _]] [q [-> _]] [r [-> _]]. cbn [index_less].
    rewrite !Z.ltb_lt. lia.
  - intros x y z [p [-> _]] [q [-> _]] [r [-> _]]. cbn [index_less].
    rewrite !Z.ltb_ge. lia.
Qed.

Lemma index_steady : steady natural_order.
Proof. intros near far H. apply orders_natural. Qed.

(* Two keys in external cells. The first call removes the root. Repeating
   that call must leave the other node and its key available. *)
Definition key32 (z : Z) := VInt (KU 32) z.
Definition wide (z : Z) := VInt (KI 128) z.
Definition child := Branch Leaf 1 (key32 9) (wide 90) 1 Leaf.
Definition pair_tree := Branch Leaf 0 (key32 3) (wide 30) 2 child.
Definition pair_heap :=
  [(4, Cell 0 (key32 9)); (3, Cell 0 (key32 3));
   (2, Cell 0 (VObj s_table [(s_root, owner_of pair_tree)]));
   (1, Cell 0 (node (key32 9) (wide 90) Leaf Leaf (Some 0) 1));
   (0, Cell 0 (node (key32 3) (wide 30) Leaf child None 2))].
Definition pair_map := [(0, Cell 0 (VMap None (RInt (KU 32)) (RInt (KI 128)) (rows pair_tree)))].

Lemma pair_resident : exists f,
  table_rep gnu_example (RInt (KU 32)) (RInt (KI 128)) f index_domain index_less
    2 0 None 0 pair_tree (State pair_heap 5) (State pair_map 1).
Proof.
  destruct place_distinct_nodes as [f D]. exists f. constructor; [| |exact D|reflexivity].
  - constructor.
    + exists 0. reflexivity.
    + split; [exists 0; reflexivity|]. split; [exact I|]. split; [exists 0; reflexivity|]. split; exact I.
    + change (NoDup [2;0;1]). repeat constructor; cbn; intuition discriminate.
    + constructor; [exists 3%Z; split; reflexivity|]. constructor; [exists 9%Z; split; reflexivity|constructor].
    + repeat constructor.
    + vm_compute. intuition discriminate.
  - intros z v H. cbn [next]. destruct z as [|[|[|[|[|z]]]]]; try lia. discriminate.
Qed.

Theorem repeated_erase : wp
  (run_keys (fun q => table_run gnu_example (RInt (KU 32)) (RInt (KI 128)) natural_order
    tb_erase [RLoc (at_cell 2); RLoc q]) [at_cell 3; at_cell 3; at_cell 4])
  (fun s results => results = booleans [true; false; true] /\
    table_holds index_domain index_less (memory s) 2 Leaf /\
    fetch (memory s) (at_cell 3) = Some (key32 3) /\ fetch (memory s) (at_cell 4) = Some (key32 9))
  (fun _ _ => False) (State pair_heap 5).
Proof.
  destruct pair_resident as [f Rep].
  pose (args := [(at_cell 3, key32 3); (at_cell 3, key32 3); (at_cell 4, key32 9)]).
  assert (K : Forall (external_key (RInt (KU 32)) index_domain pair_heap 2 pair_tree) args).
  { unfold args. repeat apply Forall_cons; try apply Forall_nil.
    all: split; [reflexivity|]; split; [cbn; intuition discriminate|]; split;
      [eexists; split; reflexivity|constructor; reflexivity]. }
  eapply wp_mono;
    [exact (erase_history _ _ _ _ _ _ _ _ _ _ index_steady index_order args _ _ _ _ _ _ Rep K)| |intros ? ? []].
  intros s results [_ [Frame [[u answers| | |] [[d Run] Post]]]]; try contradiction.
  destruct Post as (bs & t & _ & -> & Ans & _ & Len & Final).
  specialize (Run d (Nat.le_refl d)).
  change (Some (Returned (State [(0, Cell 2 (VMap None (RInt (KU 32)) (RInt (KI 128)) []))] 1)
    (counts [true; false; true])) = Some (Returned u answers)) in Run.
  injection Run as _ R. rewrite <- R in Ans.
  destruct bs as [|[|] [|[|] [|[|] [|b bs]]]]; try discriminate.
  split; [reflexivity|]. split.
  - change (length (rows t) + 2 = 2) in Len.
    assert (Empty : rows t = []) by (apply length_zero_iff_nil; lia).
    destruct t as [|l a k v h r]; [exact (source_table _ _ _ _ _ _ _ _ _ _ _ _ _ Final)|].
    cbn [rows] in Empty. apply app_eq_nil in Empty. destruct Empty as [_ Bad]. discriminate.
  - unfold fetch. cbn [root at_cell]. rewrite !Frame by (cbn; intuition discriminate). split; reflexivity.
Qed.
