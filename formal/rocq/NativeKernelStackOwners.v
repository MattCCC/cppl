(* All live caller cells, in the order of the stored heap. A borrowed
   expression is selected by cell identity, never by value equality. *)
From Stdlib Require Import List Arith Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxLogic NativeCxxRepresentation
  NativeKernelCallerLifetime NativeKernelOwnerStorage NativeKernelImageStorage
  NativeKernelExpressionImage NativeKernelImageNodes NativeKernelLinearState.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition cell_values (V : heap) := map (fun entry => contents (snd entry)) V.

Fixpoint before_cell a (V : heap) :=
  match V with
  | [] => []
  | (b,c) :: tail => if a =? b then [] else contents c :: before_cell a tail
  end.

Fixpoint after_cell a (V : heap) :=
  match V with
  | [] => []
  | (b,c) :: tail => if a =? b then cell_values tail else after_cell a tail
  end.

Lemma split_cells : forall V a c, lookup a V = Some c ->
  cell_values V = before_cell a V ++ contents c :: after_cell a V.
Proof.
  induction V as [|[b d] V IH]; intros a c Read; [discriminate|].
  cbn [lookup] in Read. cbn [before_cell after_cell].
  destruct (a =? b); [now injection Read as <-|].
  change (contents d :: cell_values V = contents d :: (before_cell a V ++ contents c :: after_cell a V)).
  now rewrite (IH a c Read).
Qed.

Lemma present_owner : forall V a c, lookup a V = Some c -> In (contents c) (cell_values V).
Proof. intros. rewrite (split_cells _ _ _ H). apply in_or_app. right. now left. Qed.

Lemma other_owner : forall V a b c d,
  lookup a V = Some c -> lookup b V = Some d -> a <> b ->
  In (contents d) (before_cell a V ++ after_cell a V).
Proof.
  induction V as [|[k v] V IH]; intros a b c d L H Ne; [discriminate|].
  cbn [lookup] in L,H. cbn [before_cell after_cell].
  destruct (a =? k) eqn:A, (b =? k) eqn:B.
  - apply Nat.eqb_eq in A,B. congruence.
  - exact (present_owner _ _ _ H).
  - injection H as <-. now left.
  - right. exact (IH _ _ _ _ L H Ne).
Qed.

Lemma live_addresses : forall V n, stacked n V -> NoDup (map fst V).
Proof.
  induction V as [|[a c] V IH]; intros n S; [constructor|].
  destruct S as [Lt Tail]. constructor; [|exact (IH _ Tail)].
  intros Member. apply in_map_iff in Member as [[b u] [Eq Found]].
  cbn [fst] in Eq. subst b. clear IH Lt n.
  assert (Range : forall W k, stacked k W -> In (a,u) W -> a < k).
  { induction W as [|[i x] W Step]; intros k Live Here; [contradiction|].
    destruct Live as [Hi T]. destruct Here as [Same|Later].
    - now injection Same as -> ->.
    - specialize (Step i T Later). lia. }
  exact (Nat.lt_irrefl _ (Range V a Tail Found)).
Qed.

Definition outside a V := before_cell a V ++ after_cell a V.

Theorem stack_reservations : forall E low under V im a c D y,
  read_image E low under (cell_values V) im = true ->
  lookup a V = Some c -> contents c = enc_expression D y ->
  let pre := before_cell a V in
  let nodes := donor_blocks pre im D in
  let rest := enclosing pre im D in
  length nodes = length D /\
  Forall2 (houses E) (List.repeat term_row (length D)) nodes /\
  Forall2 (houses E) (flat_map stored (outside a V)) rest /\
  Permutation (nodes ++ rest) (allocations im) /\ disjoint (nodes ++ rest).
Proof.
  intros E low under V im a c D y Read Lookup Value pre nodes rest.
  rewrite (split_cells _ _ _ Lookup), Value in Read.
  exact (proj2 (proj2 (expression_image _ _ _ _ _ _ _ _ Read))).
Qed.

Theorem outside_storage : forall E low under V im a c D y,
  read_image E low under (cell_values V) im = true ->
  lookup a V = Some c -> contents c = enc_expression D y ->
  forall b d, lookup b V = Some d -> b <> a ->
  exists xs ys zs,
    enclosing (before_cell a V) im D = xs ++ ys ++ zs /\
    Forall2 (houses E) (stored (contents d)) ys /\ disjoint ys.
Proof.
  intros E low under V im a c D y Read Lookup Value b d Other Ne.
  destruct (stack_reservations _ _ _ _ _ _ _ _ _ Read Lookup Value)
    as (_ & _ & Houses & _ & Dis).
  pose proof (other_owner _ _ _ _ _ Lookup Other (not_eq_sym Ne)) as Found.
  apply in_split in Found as [pre [post Eq]]. unfold outside in Houses.
  rewrite Eq, flat_map_app in Houses. cbn [flat_map] in Houses.
  destruct (housed_split _ _ _ _ Houses) as (xs & tail & Layout & _ & Tail).
  destruct (housed_split _ _ _ _ Tail) as (ys & zs & -> & Rows & _).
  exists xs,ys,zs. split; [exact Layout|]. split; [exact Rows|].
  pose proof (drop_blocks _ _ Dis) as Whole. rewrite Layout in Whole.
  exact (middle_blocks _ _ _ Whole).
Qed.
