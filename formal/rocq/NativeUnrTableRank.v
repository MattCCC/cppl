(* What a search under std::less ends at, said of the rows of the table.

   The members record a search as `descent`: the comparisons made on the way
   down, with their answers, a rank and the node found or none. Nothing is
   assumed of the answers there. Under std::less the answers are those of
   the integers (NativeUnrTableLogic.opens_natural gives `natural` of the
   record), and where the rows are in the order of their keys the search is
   the search of a sorted list: the rows before the rank have smaller keys;
   a node found is the one at the rank and its key is the key; with none
   found the rows from the rank on have greater keys, so the rank is where
   the key belongs.

   Place under the M7 theorem: this is the tree's half of the agreement with
   the position of a key in the rows of a map (NativeUnrLibrary.position: find,
   emplace, [], erase of a table under std::less), which
   NativeUnrTablePosition joins to it. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals
  NativeUnrTableRead NativeUnrTableHeights NativeUnrTableRotate NativeUnrTableRebalance NativeUnrTableInsert.
Import ListNotations.
Local Open Scope list_scope.

(* The key of a row that is an integer. *)
Definition key_of (row : value * value) : Z := match fst row with VInt _ z => z | _ => 0%Z end.
(* Rows in the order of their keys, each key once. *)
Definition keys_rise (L : list (value * value)) : Prop :=
  StronglySorted (fun a b => (key_of a < key_of b)%Z) L.

Lemma rise_parts : forall L1 x L2, keys_rise (L1 ++ x :: L2) ->
  keys_rise L1 /\ keys_rise L2 /\
  Forall (fun y => (key_of y < key_of x)%Z) L1 /\ Forall (fun y => (key_of x < key_of y)%Z) L2.
Proof.
  unfold keys_rise. induction L1 as [|y L1 IH]; intros x L2 S; cbn [app] in S.
  - inversion S as [|? ? S2 F2]; subst. split; [constructor|]. split; [exact S2|]. split; [constructor | exact F2].
  - inversion S as [|? ? S1 F1]; subst. destruct (IH x L2 S1) as (A1 & A2 & B1 & B2).
    apply Forall_app in F1. destruct F1 as [F1 F1x].
    split; [constructor; [exact A1 | exact F1]|]. split; [exact A2|].
    split; [constructor; [exact (Forall_inv F1x) | exact B1] | exact B2].
Qed.
(* A search ends at a rank of the tree. *)
Lemma descent_within : forall ks X t ms i f, descent ks X t ms i f -> i <= List.length (cells t).
Proof.
  intros ks X t ms i f D.
  induction D as [|l a k v h r x ms i f Hx D IH|l a k v h r x x' ms i f Hx Hx' D IH|l a k v h r x x' Hx Hx'];
    cbn [cells]; rewrite ?length_app; cbn [List.length]; lia.
Qed.

Theorem descent_natural : forall ks c z t ms i f,
  descent ks (fun o => o = Some (VInt c z)) t ms i f -> natural ms -> kinded c t -> keys_rise (rows t) ->
  Forall (fun row => (key_of row < z)%Z) (firstn i (rows t)) /\
  match f with
  | Some a => nth_error (cells t) i = Some a /\ exists v, nth_error (rows t) i = Some (VInt c z, v)
  | None => Forall (fun row => (z < key_of row)%Z) (skipn i (rows t))
  end.
Proof.
  intros ks c z t ms i f D.
  induction D as [|l a k v h r x ms i f Hx D IH|l a k v h r x x' ms i f Hx Hx' D IH|l a k v h r x x' Hx Hx'];
    intros Nat Kd Rs.
  - cbn. split; constructor.
  - (* before the key of the node *)
    cbv beta in Hx. subst x. destruct (kinded_branch _ _ _ _ _ _ _ Kd) as (Kl & (zk & ->) & Kr).
    unfold natural in Nat. apply Forall_cons_iff in Nat. destruct Nat as [Hm Nat']. cbv beta iota in Hm.
    destruct Hm as [_ Lt]. symmetry in Lt. apply Z.ltb_lt in Lt.
    cbn [rows] in Rs. destruct (rise_parts _ _ _ Rs) as (Rl & Rr & Fl & Fr).
    destruct (IH Nat' Kl Rl) as [Before After].
    pose proof (descent_within _ _ _ _ _ _ D) as Le. rewrite <- rows_cells in Le.
    cbn [rows cells]. split.
    + rewrite firstn_app. replace (i - List.length (rows l)) with 0 by lia. cbn [firstn]. rewrite app_nil_r.
      exact Before.
    + destruct f as [b|].
      * destruct After as [Nc (v0 & Nr)]. split.
        -- rewrite nth_error_app1; [exact Nc | apply nth_error_Some; rewrite Nc; discriminate].
        -- exists v0. rewrite nth_error_app1; [exact Nr | apply nth_error_Some; rewrite Nr; discriminate].
      * rewrite skipn_app. replace (i - List.length (rows l)) with 0 by lia. cbn [skipn].
        apply Forall_app. split; [exact After|]. constructor; [cbn [key_of fst]; exact Lt|].
        eapply Forall_impl; [|exact Fr]. intros row Hrow. cbn [key_of fst] in Hrow. lia.
  - (* after it *)
    cbv beta in Hx, Hx'. subst x x'. destruct (kinded_branch _ _ _ _ _ _ _ Kd) as (Kl & (zk & ->) & Kr).
    unfold natural in Nat. apply Forall_cons_iff in Nat. destruct Nat as [Hm1 Nat1].
    apply Forall_cons_iff in Nat1. destruct Nat1 as [Hm2 Nat2]. cbv beta iota in Hm1, Hm2.
    destruct Hm2 as [_ Lt]. symmetry in Lt. apply Z.ltb_lt in Lt.
    cbn [rows] in Rs. destruct (rise_parts _ _ _ Rs) as (Rl & Rr & Fl & Fr).
    destruct (IH Nat2 Kr Rr) as [Before After].
    cbn [rows cells]. rewrite <- (rows_cells l).
    replace (S (List.length (rows l)) + i) with (List.length (rows l) + S i) by lia. split.
    + rewrite firstn_app_2. cbn [firstn]. apply Forall_app. split.
      * eapply Forall_impl; [|exact Fl]. intros row Hrow. cbn [key_of fst] in Hrow. lia.
      * constructor; [cbn [key_of fst]; exact Lt | exact Before].
    + destruct f as [b|].
      * destruct After as [Nc (v0 & Nr)]. split.
        -- rewrite (rows_cells l), nth_error_app2 by lia.
           replace (List.length (cells l) + S i - List.length (cells l)) with (S i) by lia. exact Nc.
        -- exists v0. rewrite nth_error_app2 by lia.
           replace (List.length (rows l) + S i - List.length (rows l)) with (S i) by lia. exact Nr.
      * rewrite skipn_app, skipn_all2 by lia.
        replace (List.length (rows l) + S i - List.length (rows l)) with (S i) by lia. exact After.
  - (* the key of the node *)
    cbv beta in Hx, Hx'. subst x x'. destruct (kinded_branch _ _ _ _ _ _ _ Kd) as (Kl & (zk & ->) & Kr).
    unfold natural in Nat. apply Forall_cons_iff in Nat. destruct Nat as [Hm1 Nat1].
    apply Forall_cons_iff in Nat1. destruct Nat1 as [Hm2 _]. cbv beta iota in Hm1, Hm2.
    destruct Hm1 as [_ G1]. symmetry in G1. apply Z.ltb_ge in G1.
    destruct Hm2 as [_ G2]. symmetry in G2. apply Z.ltb_ge in G2.
    assert (Ez : zk = z) by lia. subst zk.
    cbn [rows] in Rs. destruct (rise_parts _ _ _ Rs) as (Rl & Rr & Fl & Fr).
    cbn [rows cells]. rewrite <- (rows_cells l). split.
    + replace (List.length (rows l)) with (List.length (rows l) + 0) by lia.
      rewrite firstn_app_2. cbn [firstn]. rewrite app_nil_r. exact Fl.
    + split.
      * rewrite (rows_cells l), nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
      * exists v. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.
