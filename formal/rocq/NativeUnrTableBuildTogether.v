From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeCxxValue NativeCxxHeap NativeKernelOrderedTable
  NativeKernelOrderedTableRotate NativeKernelOrderedTableHeights NativeKernelOrderedTableCopy NativeUnrTableTree
  NativeUnrTableStored NativeUnrTableSites NativeUnrTableCompared.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeUnrTableClone NativeUnrTableSubtractCopy.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation heap := NativeCxxLogic.heap.

(* The two member paths use private block numbers.  Keep the live
   cache numbers, and embed the expression's labels above that block
   space.  This is an injective change of coordinates for a witness.
   It takes no execution step and emits no allocation request. *)
Fixpoint term_image (m : nat) t :=
  match t with
  | Leaf => Leaf
  | Branch l a k v h r => Branch (term_image m l) (m + a) k v h (term_image m r)
  end.

Definition inner_pointer m p := Place (m + root p) (version p) (NativeCxxValue.path p).
Definition inner_owner m v :=
  match v with
  | VUniq (Some (VPtr p)) => VUniq (Some (VPtr (option_map (inner_pointer m) p)))
  | _ => v
  end.
Definition inner_node m v :=
  match v with
  | VObj cl [row; (l,x); (r,y); (up,VPtr p); height] =>
      VObj cl [row; (l,inner_owner m x); (r,inner_owner m y);
               (up,VPtr (option_map (inner_pointer m) p)); height]
  | _ => v
  end.
Definition inner_cell m cl := Cell (generation cl) (inner_node m (contents cl)).

Definition image_blocks m (D : heap) xs :=
  flat_map (fun a =>
    match lookup a D with
    | Some c => [(m + a,inner_cell m c)]
    | None => []
    end) xs.
Definition shared_blocks m B D te := image_blocks m D (cells te) ++ B.

Lemma image_read : forall m D xs B a c,
  In a xs -> lookup a D = Some c ->
  lookup (m+a) (image_blocks m D xs ++ B) = Some (inner_cell m c).
Proof.
  intros m D xs. induction xs as [|x xs IH]; intros B a c Member Old; [contradiction|].
  destruct (Nat.eq_dec x a) as [->|Other].
  - unfold image_blocks. cbn [flat_map]. rewrite Old. apply NativeCxxHeapLogic.lookup_cons_eq.
  - destruct Member as [Bad|Member]; [contradiction|].
    unfold image_blocks. cbn [flat_map]. destruct (lookup x D).
    + cbn [app]. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. now apply IH.
    + now apply IH.
Qed.

Lemma image_addresses : forall m D xs a,
  In a (map fst (image_blocks m D xs)) ->
  exists b c, In b xs /\ lookup b D = Some c /\ a = m + b.
Proof.
  intros * Member. apply in_map_iff in Member as ([p cl] & <- & Seen).
  apply in_flat_map in Seen as (x & Live & Here).
  destruct (lookup x D) as [item|] eqn:Read; [|contradiction].
  destruct Here as [Eq|[]]. injection Eq as <- <-.
  exists x,item. now split.
Qed.

Lemma image_nodes : forall m D B xs t parent,
  incl (cells t) xs -> nodes_in D parent t ->
  nodes_in (image_blocks m D xs ++ B) (option_map (Nat.add m) parent) (term_image m t).
Proof.
  intros m D B xs t. induction t as [|l Left a k v h r Right]; intros p Inside Nodes; [exact I|].
  destruct Nodes as ((g & Read) & L & R). split; [|split].
  - exists g.
    assert (Here : In a xs) by (apply Inside,in_or_app;right;now left).
    pose proof (image_read m D xs B a _ Here Read) as Get.
    destruct l,r,p; exact Get.
  - apply (Left (Some a)); [intros b Ib;apply Inside,in_or_app;now left|exact L].
  - apply (Right (Some a)); [intros b Ib;apply Inside,in_or_app;right;now right|exact R].
Qed.

Lemma image_layout : forall m t,
  cells (term_image m t) = map (Nat.add m) (cells t) /\
  preorder (term_image m t) = map (Nat.add m) (preorder t) /\
  (heights_ok t -> copy_of t (term_image m t)).
Proof.
  intros m t. induction t as [|l [Cl [Pl Hl]] a k v h r [Cr [Pr Hr]]].
  - split;[reflexivity|]. split;[reflexivity|]. intros _;exact I.
  - cbn [term_image cells preorder]. split; [rewrite map_app,Cl,Cr;reflexivity|].
    split;[cbn [map];rewrite map_app,Pl,Pr;reflexivity|].
    intros (L & R & ->). split;[reflexivity|]. split;[reflexivity|].
    split; [destruct l,r;reflexivity|]. exact (conj (Hl L) (Hr R)).
Qed.

(* Include only live term nodes.  The expression contains integer
   keys and coefficients, so only owner and parent links need a new
   coordinate.  Every cache address and every nested owner stays put. *)
Theorem shared_table : forall B m cq gq t rs D n te ys,
  let N := shared_blocks m B D te in let image := term_image m te in
  table_in B cq gq t -> values_kept B t rs -> NativeCxxLogic.below m B ->
  holds_terms D te ys -> NativeCxxLogic.below n D ->
  table_in N cq gq t /\ values_kept N t rs /\ NativeCxxLogic.below (m+n) N /\
  holds_terms N image ys /\ NativeCxxLogic.extends B N /\
  (forall c, In c (cells image) -> m <= c /\ c < m+n) /\
  (forall c cl, In c (cells te) -> lookup c D = Some cl -> lookup (m+c) N = Some (inner_cell m cl)).
Proof.
  intros * (Header & Nodes & Tail) Kept Small Term Low.
  destruct Term as (Read & Heights & Avl & Rows & Fit).
  set (L := image_blocks m D (cells te)).
  assert (Range : forall a, In a (map fst L) -> m <= a /\ a < m+n).
  { intros a InA. destruct (image_addresses _ _ _ _ InA) as (c & cl & _ & Found & ->).
    pose proof (Low _ _ Found). lia. }
  assert (Above : forall c, In c (map fst L) -> m <= c) by (intros;now apply Range).
  assert (Ext : NativeCxxLogic.extends B N).
  { intros c cl Found. unfold N,shared_blocks.
    rewrite NativeUnrTableClone.lookup_over; [exact Found|].
    intro Mem. pose proof (Above c Mem). pose proof (Small _ _ Found). lia. }
  destruct (image_layout m te) as (Cells & _ & Relabel).
  specialize (Relabel Heights).
  destruct (copy_rows _ _ Relabel) as (Labels & Shape).
  split.
  - split;[now apply Ext|]. split;[|exact Tail].
    eapply nodes_in_frame; [|exact Nodes].
    intros c Live. destruct (nodes_in_cells _ _ _ _ Nodes Live) as (cl & Old).
    rewrite Old. exact (Ext _ _ Old).
  - split; [exact (values_kept_over _ _ _ _ _ Small Above Kept)|].
    split.
    + eapply (NativeUnrTableClone.below_over m (m+n) L B Small);[lia|].
      intros;now apply Range.
    + split.
      * split; [exact (image_nodes m D B (cells te) te None (incl_refl _) Read)|].
        split;[exact (proj1 (copy_depth _ _ Relabel Heights))|].
        unfold image. rewrite Shape,Labels. exact (conj Avl (conj Rows Fit)).
      * split; [exact Ext|]. split.
        -- unfold image. rewrite Cells. intros c Live.
           apply in_map_iff in Live as (a & <- & Inside).
           destruct (nodes_in_cells _ _ _ _ Read Inside) as (cl & Old).
           pose proof (Low _ _ Old). lia.
        -- intros c cl Inside Old. exact (image_read m D _ B c cl Inside Old).
Qed.
