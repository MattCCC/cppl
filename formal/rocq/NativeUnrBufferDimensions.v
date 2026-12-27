(* The other possible destructor is BuilderFuel::Scope. Replacing an
   integer cannot change a size observed through any selector path.
   A map row is projected back to its canonical pair on assignment. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxLogic NativeCxxFrames
  NativeCxxHeapLogic NativeCxxOperands NativeKernelSelectorReplacement NativeKernelPathReplacement.
Import ListNotations.
Local Open Scope list_scope.

Definition dimension v :=
  match v with Some x => size_of x | None => None end.

Lemma size_after_part : forall st w v u, step_set st w v = Some u ->
  size_of u = size_of v.
Proof.
  intros st w v u SetAt.
  destruct st as [f|i|i| | | |i|];
    destruct v as [ki z|tag z|str|c fs|t xs|t opt|t e ok y|u'|j y|own|shared|
      order k t rows|ptr|ref|p first count|p i0|cmp|xs| | |ki]; try discriminate.
  - cbn [step_set] in SetAt. destruct (field_set _ _ _); [injection SetAt as <-; reflexivity|discriminate].
  - cbn [step_set] in SetAt. destruct (Nat.eqb _ _); [injection SetAt as <-; reflexivity|discriminate].
  - cbn [step_set] in SetAt. destruct (list_set _ _ _) as [ys|] eqn:Placed; [|discriminate].
    injection SetAt as <-. cbn [size_of]. now rewrite (list_set_length _ _ _ _ _ Placed).
  - destruct opt; [injection SetAt as <-; reflexivity|discriminate].
  - destruct ok; [injection SetAt as <-; reflexivity|discriminate].
  - destruct ok; [discriminate|injection SetAt as <-; reflexivity].
  - destruct own; [injection SetAt as <-; reflexivity|discriminate].
  - destruct (row_replacement _ _ _ _ _ _ _ SetAt) as (tag & f & a & g & b & ys & _ & -> & Placed).
    cbn [size_of]. now rewrite (list_set_length _ _ _ _ _ Placed).
Qed.

Lemma scalar_size : forall route v u k z l y,
  path_get route v = Some (VInt k z) -> path_set route (VInt l y) v = Some u ->
  forall q, dimension (path_get q u) = dimension (path_get q v).
Proof.
  induction route as [|st tail IH]; intros v u k z l y Read SetAt q.
  - injection Read as ->. injection SetAt as <-. destruct q as [|[] q]; reflexivity.
  - apply path_write_parts in SetAt as (x & w & Get & SetAt & Put).
    cbn [path_get] in Read. rewrite Get in Read.
    destruct q as [|b q]; [exact (size_after_part _ _ _ _ Put)|].
    cbn [path_get]. destruct (step_same b st) eqn:Same.
    + apply step_same_iff in Same. subst b. rewrite Get.
      assert (Write : step_get st u = Some w).
      { destruct tail as [|h tail].
        - injection SetAt as <-. rewrite (selector_readback _ _ _ _ Put). destruct st; reflexivity.
        - exact (written_child st v x (h :: tail) (VInt l y) w u (ltac:(discriminate)) Get SetAt Put). }
      rewrite Write. exact (IH _ _ _ _ _ _ Read SetAt q).
    + rewrite (selector_sibling _ _ _ _ Put b); [reflexivity|].
      intro Eq. rewrite (proj2 (step_same_iff _ _) Eq) in Same. discriminate.
Qed.

Lemma integer_size : forall M N p k z l y, fetch M p = Some (VInt k z) ->
  assign false M p (VInt l y) = Some N ->
  forall q, dimension (fetch N q) = dimension (fetch M q).
Proof.
  intros M N p k z l y Read SetAt q.
  unfold assign in SetAt. unfold fetch in *.
  destruct (lookup (root p) M) as [cl|] eqn:Found; [|discriminate].
  destruct (current p cl); [|discriminate].
  destruct (path_set _ _ _) as [u|] eqn:Write; [|discriminate]. injection SetAt as <-.
  destruct (Nat.eq_dec (root q) (root p)) as [Eq|Apart].
  - rewrite Eq, Found, (lookup_update_same _ _ _ _ Found).
    change (current q (Cell (generation cl) u)) with (current q cl).
    destruct (current q cl); [exact (scalar_size _ _ _ _ _ _ _ Read Write _)|reflexivity].
  - now rewrite (update_other _ _ _ _ _ Found Apart).
Qed.
