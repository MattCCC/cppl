(* Exact flags and comparator-call budget. Less(key,node) is tried first;
   only if false does the native code evaluate Less(node,key). A comparator
   can throw even on a hit, before allocation or mutation. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeOrderedTable NativeExecution.
Import ListNotations.
Local Open Scope nat_scope.
Section Search.
Context {K V : Type}.
Variable cmp : K -> K -> comparison.
Definition search_tree := ordered_tree (K*V).
Definition has_value (o : option V) := match o with Some _ => true | None => false end.
Theorem insert_flag_exact : forall k v (t : search_tree),
  snd (@tree_insert K V cmp k v t) = negb (has_value (@tree_find K V cmp k t)).
Proof.
  intros k v t. induction t as [|l IHl [q u] r IHr]; [reflexivity|].
  cbn [tree_insert tree_find]. destruct (cmp k q); [reflexivity| |].
  - destruct (@tree_insert K V cmp k v l) as [l' b] eqn:E. try rewrite E in IHl. cbn [snd] in IHl. destruct b; exact IHl.
  - destruct (@tree_insert K V cmp k v r) as [r' b] eqn:E. try rewrite E in IHr. cbn [snd] in IHr. destruct b; exact IHr.
Qed.
Theorem remove_flag_exact : forall k (t : search_tree),
  snd (@tree_remove K V cmp k t) = has_value (@tree_find K V cmp k t).
Proof.
  intros k t. induction t as [|l IHl [q u] r IHr]; [reflexivity|].
  cbn [tree_remove tree_find]. destruct (cmp k q).
  - destruct l as [|ll a lr], r as [|rl b rr]; try reflexivity.
    change (snd (match @tree_detach_first K V (OTNode rl b rr) with
      | Some (row,tail) => (tree_rebalance (OTNode (OTNode ll a lr) row tail),true)
      | None => (OTNode (OTNode ll a lr) (q,u) (OTNode rl b rr),false) end) = true).
    destruct (tree_detach_nonempty (OTNode rl b rr) ltac:(discriminate)) as [row [rest E]].
    now rewrite E.
  - destruct (@tree_remove K V cmp k l) as [l' b] eqn:E. try rewrite E in IHl. cbn [snd] in IHl. destruct b; exact IHl.
  - destruct (@tree_remove K V cmp k r) as [r' b] eqn:E. try rewrite E in IHr. cbn [snd] in IHr. destruct b; exact IHr.
Qed.
Fixpoint tree_compare_count (k : K) (t : search_tree) : nat :=
  match t with OTEmpty => 0 | OTNode l (q,_) r =>
    match cmp k q with Eq => 2 | Lt => S (tree_compare_count k l) | Gt => S (S (tree_compare_count k r)) end end.
Fixpoint tree_probe (k : K) (t : search_tree) (budget : nat) : option (option V * nat) :=
  match t with OTEmpty => Some (None,budget) | OTNode l (q,u) r =>
    match budget with O => None | S b =>
      match cmp k q with
      | Lt => tree_probe k l b
      | Eq => match b with O => None | S rest => Some (Some u,rest) end
      | Gt => match b with O => None | S rest => tree_probe k r rest end
      end end end.
Theorem tree_probe_success : forall k (t : search_tree) budget value rest,
  tree_probe k t budget = Some (value,rest) ->
  value = @tree_find K V cmp k t /\ rest + tree_compare_count k t = budget.
Proof.
  intros k t. induction t as [|l IHl [q u] r IHr]; intros [|budget] value rest E;
    cbn [tree_probe tree_find tree_compare_count] in *; try discriminate.
  - inversion E; subst. auto.
  - inversion E; subst. split; [reflexivity|lia].
  - destruct (cmp k q); [destruct budget| |destruct budget]; try discriminate.
    + inversion E; subst. split; [reflexivity|lia].
    + destruct (IHl _ _ _ E) as [-> C]. split; [reflexivity|lia].
    + destruct (IHr _ _ _ E) as [-> C]. split; [reflexivity|lia].
Qed.
Theorem tree_probe_complete : forall k (t : search_tree) budget,
  tree_compare_count k t <= budget -> exists rest, tree_probe k t budget = Some (@tree_find K V cmp k t,rest).
Proof.
  intros k t. induction t as [|l IHl [q u] r IHr]; intros budget B; [eexists; reflexivity|].
  cbn [tree_compare_count] in B. destruct budget as [|budget].
  - destruct (cmp k q); lia.
  - cbn [tree_probe tree_find]. destruct (cmp k q).
    + destruct budget; [lia|eexists; reflexivity].
    + apply IHl. lia.
    + destruct budget; [lia|apply IHr; lia].
Qed.
Theorem tree_probe_failure_exact : forall k (t : search_tree) budget,
  tree_probe k t budget = None <-> budget < tree_compare_count k t.
Proof.
  intros k t budget; split.
  - intro E. destruct (Nat.le_gt_cases (tree_compare_count k t) budget) as [B|B]; [|exact B].
    destruct (tree_probe_complete k t budget B) as [rest F]. congruence.
  - intro B. destruct (tree_probe k t budget) as [[v rest]|] eqn:E; [|reflexivity].
    apply tree_probe_success in E as [_ C]. lia.
Qed.

Definition checked_find k budget (t : search_tree) : outcome search_tree (option V) :=
  match tree_probe k t budget with Some (v,_) => Returned t v | None => Raised t OtherException end.
Definition checked_insert k v budget (construction : option exception_kind) (t : search_tree) : outcome search_tree bool :=
  match tree_probe k t budget with
  | None => Raised t OtherException
  | Some (Some _,_) => Returned t false
  | Some (None,_) => match construction with
    | Some ex => Raised t ex
    | None => let '(u,flag) := @tree_insert K V cmp k v t in Returned u flag end end.
Definition checked_remove k budget (t : search_tree) : outcome search_tree bool :=
  match tree_probe k t budget with
  | None => Raised t OtherException
  | Some _ => let '(u,flag) := @tree_remove K V cmp k t in Returned u flag end.
Theorem checked_find_exact : forall k budget (t u : search_tree) v,
  checked_find k budget t = Returned u v -> u=t /\ v = @tree_find K V cmp k t.
Proof.
  intros k budget t u v E. unfold checked_find in E. destruct (tree_probe k t budget) as [[w rest]|] eqn:P; [|discriminate].
  inversion E; subst u v. split; [reflexivity|exact (proj1 (tree_probe_success _ _ _ _ _ P))].
Qed.
Theorem checked_insert_exact : forall k v budget f (t u : search_tree) flag,
  checked_insert k v budget f t = Returned u flag -> @tree_insert K V cmp k v t = (u,flag).
Proof.
  intros k v budget f t u flag E. unfold checked_insert in E.
  destruct (tree_probe k t budget) as [[[old|] rest]|] eqn:P; [| |discriminate].
  - apply tree_probe_success in P as [H _]. symmetry in H.
    pose proof (insert_flag_exact k v t) as Flag. rewrite H in Flag.
    pose proof (@insert_hit_unchanged K V cmp k v t Flag) as Same.
    inversion E; subst u flag. destruct (@tree_insert K V cmp k v t) eqn:I; try rewrite I in Flag,Same; f_equal; [exact Same|exact Flag].
  - destruct f; [discriminate|]. destruct (@tree_insert K V cmp k v t); inversion E; reflexivity.
Qed.
Theorem checked_remove_exact : forall k budget (t u : search_tree) flag,
  checked_remove k budget t = Returned u flag -> @tree_remove K V cmp k t = (u,flag).
Proof. intros. unfold checked_remove in H. destruct (tree_probe k t budget) as [[v rest]|]; [|discriminate]. destruct (@tree_remove K V cmp k t); inversion H; reflexivity. Qed.
Theorem checked_insert_atomic : forall k v budget f (t u : search_tree) ex,
  checked_insert k v budget f t = Raised u ex -> u=t.
Proof.
  intros. unfold checked_insert in H. destruct (tree_probe k t budget) as [[[old|] rest]|]; try discriminate.
  - destruct f; [congruence|]. destruct (@tree_insert K V cmp k v t); discriminate.
  - congruence.
Qed.
Theorem checked_remove_atomic : forall k budget (t u : search_tree) ex,
  checked_remove k budget t = Raised u ex -> u=t.
Proof. intros. unfold checked_remove in H. destruct (tree_probe k t budget) as [[v rest]|]; [destruct (@tree_remove K V cmp k t); discriminate|congruence]. Qed.
Theorem comparison_failure_before_mutation : forall k v budget f (t : search_tree),
  budget < tree_compare_count k t ->
  checked_find k budget t = Raised t OtherException /\
  checked_insert k v budget f t = Raised t OtherException /\
  checked_remove k budget t = Raised t OtherException.
Proof. intros. apply tree_probe_failure_exact in H. unfold checked_find, checked_insert, checked_remove. now rewrite H. Qed.
End Search.

Definition comparison_fixture := OTNode OTEmpty (1%nat,7%nat) OTEmpty.
Example duplicate_comparator_can_fail :
  @checked_insert nat nat Nat.compare 1 9 1 None comparison_fixture = Raised comparison_fixture OtherException.
Proof. reflexivity. Qed.
Example duplicate_no_construction :
  @checked_insert nat nat Nat.compare 1 9 2 (Some AllocationFailure) comparison_fixture = Returned comparison_fixture false.
Proof. reflexivity. Qed.
Example empty_insert_needs_no_comparison :
  @checked_insert nat nat Nat.compare 1 9 0 None OTEmpty = Returned (OTNode OTEmpty (1,9) OTEmpty) true.
Proof. reflexivity. Qed.
