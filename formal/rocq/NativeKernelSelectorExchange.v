(* The update laws hold for every C++ selector, including distinct
   vector indices, alternative tags, map rows and duplicate fields. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxOperands.
From CppL Require Import NativeKernelSlotReplacement.
From CppL Require Import NativeKernelSelectorReplacement.
From CppL Require Import NativeKernelPathReplacement.
From CppL Require Import NativeKernelProjectionExchange.
Import ListNotations.
Local Open Scope nat_scope.

Theorem selector_swap : forall st other u v x first second,
  step_set st u x = Some first -> step_set other v x = Some second -> st <> other ->
  exists both, step_set other v first = Some both /\ step_set st u second = Some both.
Proof.
  intros st other left right x lefts rights A B Ne.
  destruct st as [f|i|i| | | |i|]; destruct x as [ki z|tag z|str|c fs|t xs|t opt|t e ok y|u|j y|own|shared|
      order k t rows|ptr|ref|p first count|p i0|cmp|xs| | |ki];try discriminate.
  - destruct other as [g| | | | | | |];try discriminate.
    cbn [step_set] in A,B.
    destruct (field_set f left fs) as [l|] eqn:Set1;[|discriminate].
    destruct (field_set g right fs) as [r|] eqn:Set2;[|discriminate].
    injection A as <-. injection B as <-.
    destruct (field_slot_swap _ _ _ _ Set1 _ _ _ Set2 ltac:(congruence)) as (joined & L & R).
    exists (VObj c joined). cbn [step_set]. now rewrite L,R.
  - destruct other as [|k| | | | | |]; try discriminate.
    cbn [step_set] in A,B.
    destruct (Nat.eqb i j) eqn:L; [|discriminate].
    destruct (Nat.eqb k j) eqn:R; [|discriminate].
    apply Nat.eqb_eq in L,R. congruence.
  - destruct other as [| |k| | | | |];try discriminate.
    cbn [step_set] in A,B.
    destruct (list_set i left xs) as [l|] eqn:Set1;[|discriminate].
    destruct (list_set k right xs) as [r|] eqn:Set2;[|discriminate].
    injection A as <-. injection B as <-.
    destruct (list_slot_swap _ _ _ _ _ Set1 _ _ _ Set2 ltac:(congruence)) as (joined & L & R).
    exists (VVec t joined). cbn [step_set]. now rewrite L,R.
  - destruct other; try discriminate; contradiction.
  - destruct ok,other;try discriminate;contradiction.
  - destruct ok,other;try discriminate;contradiction.
  - destruct other;try discriminate;contradiction.
  - destruct other as [| | | | | |m|];try discriminate.
    exact (row_slot_swap _ _ _ _ _ _ _ _ _ _ A B ltac:(congruence)).
Qed.

Theorem row_overwrite : forall i order k t rows x changed,
  step_set (PRow i) x (VMap order k t rows) = Some changed -> forall w,
  step_set (PRow i) w changed = step_set (PRow i) w (VMap order k t rows).
Proof.
  intros * Run w. destruct (row_replacement _ _ _ _ _ _ _ Run)
    as (tag & f & a & g & b & updated & -> & -> & At).
  destruct w; try reflexivity.
  match goal with
  | |- step_set _ (VObj _ ?fs) _ = _ => destruct fs as [|[p u] [|[q v] [|z tail]]]; try reflexivity
  end.
  cbn [step_set]. now rewrite (list_overwrite _ _ _ _ _ At).
Qed.

Theorem selector_overwrite : forall st w x changed, step_set st w x = Some changed ->
  forall z, step_set st z changed = step_set st z x.
Proof.
  intros st w x changed Run new.
  destruct st as [f|i|i| | | |i|]; destruct x as [ki z|tag z|str|c fs|t xs|t opt|t e ok y|u|j y|own|shared|
      order k t rows|ptr|ref|p first count|p i0|cmp|xs| | |ki];try discriminate.
  - cbn [step_set] in Run. destruct (field_set f w fs) as [updated|] eqn:SetAt; [|discriminate].
    injection Run as <-. cbn [step_set]. now rewrite (field_overwrite _ _ _ _ SetAt).
  - cbn [step_set] in Run. destruct (Nat.eqb i j);[|discriminate]. injection Run as <-. reflexivity.
  - cbn [step_set] in Run. destruct (list_set i w xs) as [updated|] eqn:SetAt; [|discriminate].
    injection Run as <-. cbn [step_set]. now rewrite (list_overwrite _ _ _ _ _ SetAt).
  - destruct opt;[|discriminate]. injection Run as <-. reflexivity.
  - destruct ok;[|discriminate]. injection Run as <-. reflexivity.
  - destruct ok;[discriminate|]. injection Run as <-. reflexivity.
  - destruct own;[|discriminate]. injection Run as <-. reflexivity.
  - exact (row_overwrite _ _ _ _ _ _ _ Run new).
Qed.

Theorem selector_writable : forall st v x, step_get st v = Some x ->
  forall w, (forall i, st = PRow i -> exists a b, w = VPair a b) ->
  exists changed, step_set st w v = Some changed.
Proof.
  intros st value0 x Get w Pair.
  destruct st as [f|i|i| | | |i|]; destruct value0 as [ki z|tag z|str|c fs|t xs|t opt|t e ok y|u|j y|own|shared|
      order k t rows|ptr|ref|p first count|p i0|cmp|xs| | |ki];try discriminate.
  - destruct (field_slot_exists f x w fs Get) as [updated At].
    exists (VObj c updated). cbn [step_set]. now rewrite At.
  - cbn [step_get] in Get. destruct (Nat.eqb i j) eqn:Test; [|discriminate].
    exists (VAlt j w). cbn [step_set]. now rewrite Test.
  - destruct (list_slot_exists _ i x w xs Get) as [updated At].
    exists (VVec t updated). cbn [step_set]. now rewrite At.
  - destruct opt;[now exists (VOpt t (Some w))|discriminate].
  - destruct ok;[now exists (VExp t e true w)|discriminate].
  - destruct ok;[discriminate|now exists (VExp t e false w)].
  - destruct own;[now exists (VUniq (Some w))|discriminate].
  - destruct (Pair i eq_refl) as (a & b & ->). cbn [step_get] in Get.
    destruct (nth_error rows i) as [xy|] eqn:Elem;[|discriminate].
    destruct (list_slot_exists _ i xy (a,b) rows Elem) as [updated At].
    exists (VMap order k t updated). cbn [step_set VPair]. now rewrite At.
Qed.

Theorem ancestor_writable : forall st v x rest w y, rest <> [] ->
  step_get st v = Some x -> path_set rest w x = Some y ->
  exists changed, step_set st y v = Some changed.
Proof.
  intros * More Get SetAt. apply (selector_writable _ _ _ Get).
  intros i Eq. subst st. apply selector_row_shape in Get as (a & b & ->).
  exact (updated_pair _ _ _ _ _ More SetAt).
Qed.
