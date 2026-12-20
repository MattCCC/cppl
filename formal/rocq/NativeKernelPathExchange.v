(* The diamond for arbitrary divergent paths includes a common ancestor
   of arbitrary depth, even when it contains map rows. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxOperands.
From CppL Require Import NativeKernelSlotReplacement.
From CppL Require Import NativeKernelSelectorReplacement.
From CppL Require Import NativeKernelPathReplacement.
From CppL Require Import NativeKernelProjectionExchange.
From CppL Require Import NativeKernelSelectorExchange NativeKernelProjectionApart.
From CppL Require Import NativeKernelWritableProjection.
Import ListNotations.
Local Open Scope nat_scope.

Theorem disjoint_selectors : forall a b p q u v x first second,
  a <> b -> path_set (a::p) u x = Some first -> path_set (b::q) v x = Some second ->
  exists joined, path_set (b::q) v first = Some joined /\ path_set (a::p) u second = Some joined.
Proof.
  intros * Ne A B. apply path_write_parts in A as (left & l & ReadL & SetL & WriteL).
  apply path_write_parts in B as (right & r & ReadR & SetR & WriteR).
  destruct (selector_swap _ _ _ _ _ _ _ WriteL WriteR Ne) as (joined & L & R).
  exists joined. split;apply path_write_parts.
  - exists right,r. rewrite (selector_sibling _ _ _ _ WriteL b) by congruence. auto.
  - exists left,l. rewrite (selector_sibling _ _ _ _ WriteR a Ne). auto.
Qed.

Theorem common_selector : forall a p q u v x first second,
  p <> [] -> q <> [] ->
  (forall z l r, path_set p u z = Some l -> path_set q v z = Some r ->
    exists both, path_set q v l = Some both /\ path_set p u r = Some both) ->
  path_set (a::p) u x = Some first -> path_set (a::q) v x = Some second ->
  exists joined, path_set (a::q) v first = Some joined /\ path_set (a::p) u second = Some joined.
Proof.
  intros * P Q Swap A B. apply path_write_parts in A as (z & l & Read & SetL & WriteL).
  apply path_write_parts in B as (y & r & Other & SetR & WriteR).
  rewrite Read in Other. injection Other as <-.
  destruct (Swap z l r SetL SetR) as (both & L & R).
  pose proof (written_child _ _ _ _ _ _ _ P Read SetL WriteL) as ReadL.
  pose proof (written_child _ _ _ _ _ _ _ Q Read SetR WriteR) as ReadR.
  destruct (ancestor_writable _ _ _ _ _ _ Q ReadL L) as [joined Done].
  exists joined. split; apply path_write_parts.
  - now exists l,both.
  - exists r,both. rewrite (selector_overwrite _ _ _ _ WriteR).
    rewrite (selector_overwrite _ _ _ _ WriteL) in Done. auto.
Qed.

Theorem path_diamond : forall p q u v x first second, divergent p q = true ->
  path_set p u x = Some first -> path_set q v x = Some second ->
  exists joined, path_set q v first = Some joined /\ path_set p u second = Some joined.
Proof.
  induction p as [|a p IH];intros [|b q] u v x first second Apart A B;try discriminate.
  cbn [divergent] in Apart. destruct (step_same a b) eqn:Test.
  - apply step_same_iff in Test. subst b.
    assert (P : p <> []) by (intros Eq;subst p;discriminate).
    assert (Q : q <> []) by (intros Eq;subst q;destruct p;discriminate).
    refine (common_selector _ _ _ _ _ _ _ _ P Q _ A B).
    intros z l r. exact (IH q u v z l r Apart).
  - assert (Ne : a <> b) by (intro Eq;apply step_same_iff in Eq;congruence).
    exact (disjoint_selectors _ _ _ _ _ _ _ _ _ Ne A B).
Qed.

Theorem path_exchange : forall p q u v x first joined, divergent p q = true ->
  path_set p u x = Some first -> path_set q v first = Some joined ->
  exists second, path_set q v x = Some second /\ path_set p u second = Some joined.
Proof.
  intros * Apart One Two.
  destruct (proj1 (sibling_writable _ _ _ _ _ v One Apart) (ex_intro _ joined Two))
    as [second Step].
  destruct (path_diamond _ _ _ _ _ _ _ Apart One Step) as (both & L & R).
  rewrite Two in L. injection L as <-. now exists second.
Qed.

Definition two_path_writes p u q v x :=
  match path_set p u x with Some first => path_set q v first | None => None end.

Theorem two_paths_hit : forall p u q v x joined,
  two_path_writes p u q v x = Some joined <->
  exists first, path_set p u x = Some first /\ path_set q v first = Some joined.
Proof.
  intros. unfold two_path_writes. split.
  - destruct (path_set p u x) as [first|];[|discriminate]. intro. now exists first.
  - intros (first & -> & After). exact After.
Qed.

Theorem two_paths_commute : forall p u q v x, divergent p q = true ->
  two_path_writes p u q v x = two_path_writes q v p u x.
Proof.
  intros * Apart.
  destruct (two_path_writes p u q v x) as [joined|] eqn:Left.
  - apply two_paths_hit in Left as (first & One & Two). symmetry. apply two_paths_hit.
    exact (path_exchange _ _ _ _ _ _ _ Apart One Two).
  - destruct (two_path_writes q v p u x) as [joined|] eqn:Right; [|reflexivity].
    apply two_paths_hit in Right as (second & One & Two). rewrite divergent_symmetry in Apart.
    assert (Hit : two_path_writes p u q v x = Some joined).
    { apply two_paths_hit. exact (path_exchange _ _ _ _ _ _ _ Apart One Two). }
    congruence.
Qed.
