(* The only leaf payload restriction of path_set is the two-field
   object expected when a whole row is replaced. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxOperands NativeCxxLogic.
From CppL Require Import NativeKernelSlotReplacement.
From CppL Require Import NativeKernelSelectorReplacement.
From CppL Require Import NativeKernelPathReplacement.
From CppL Require Import NativeKernelProjectionExchange.
From CppL Require Import NativeKernelSelectorExchange NativeKernelProjectionApart.
Import ListNotations.
Local Open Scope nat_scope.

Definition row_payload w :=
  exists tag f a g b, w = VObj tag [(f,a);(g,b)].

Fixpoint path_payload p w : Prop :=
  match p with
  | [] => True
  | st::rest =>
      match rest with [] => forall i, st = PRow i -> row_payload w
                    | _ => path_payload rest w end
  end.

Theorem row_payload_required : forall i x w y, step_set (PRow i) w x = Some y -> row_payload w.
Proof.
  intros * Run. destruct x;try discriminate.
  destruct (row_replacement _ _ _ _ _ _ _ Run)
    as (tag & f & a & g & b & updated & Eq & _). now exists tag,f,a,g,b.
Qed.

Theorem row_payload_sufficient : forall i x w y, step_get (PRow i) x = Some y ->
  row_payload w -> exists z, step_set (PRow i) w x = Some z.
Proof.
  intros i x w y Read (name & f & a & g & b & ->).
  destruct x as [ki z|tag z|str|c fs|t xs|t opt|t e ok val|u|j val|own|shared|
      order k t rows|ptr|ref|p first count|p i0|cmp|xs| | |ki];try discriminate.
  cbn [step_get] in Read. destruct (nth_error rows i) as [xy|] eqn:At; [|discriminate].
  destruct (list_slot_exists _ i xy (a,b) rows At) as [changed Step].
  exists (VMap order k t changed). cbn [step_set]. now rewrite Step.
Qed.

Lemma leaf_payload_sufficient : forall st x w y, step_get st x = Some y ->
  (forall i, st = PRow i -> row_payload w) -> exists z, step_set st w x = Some z.
Proof.
  intros st x w y Read Valid. destruct st as [| | | | | |i|].
  all: try solve [apply (selector_writable _ _ _ Read);intros;discriminate].
  exact (row_payload_sufficient _ _ _ _ Read (Valid i eq_refl)).
Qed.

Theorem path_payload_required : forall p w v changed, path_set p w v = Some changed -> path_payload p w.
Proof.
  induction p as [|st rest IH]; intros w v changed Hit;[exact I|].
  apply path_write_parts in Hit as (x & y & Get & SetAt & Write).
  destruct rest as [|a tail].
  - injection SetAt as <-. cbn [path_payload]. intros i Eq. subst st.
    exact (row_payload_required _ _ _ _ Write).
  - exact (IH _ _ _ SetAt).
Qed.

Theorem path_payload_sufficient : forall p w v x, path_get p v = Some x ->
  path_payload p w -> exists changed, path_set p w v = Some changed.
Proof.
  induction p as [|st rest IH]; intros w v x Get Valid; [now exists w|].
  cbn [path_get] in Get. destruct (step_get st v) as [child|] eqn:At; [|discriminate].
  destruct rest as [|a tail].
  - destruct (leaf_payload_sufficient _ _ w _ At Valid) as [changed Write].
    exists changed. apply path_write_parts. now exists child,w.
  - destruct (IH w child x Get Valid) as [y SetAt].
    assert (More : a::tail <> []) by discriminate.
    destruct (ancestor_writable _ _ _ _ _ _ More At SetAt) as [changed Write].
    exists changed. apply path_write_parts. now exists child,y.
Qed.

Theorem path_writable : forall p w v,
  (exists changed, path_set p w v = Some changed) <->
  (exists x, path_get p v = Some x) /\ path_payload p w.
Proof.
  split.
  - intros [changed Write]. split;[|exact (path_payload_required _ _ _ _ Write)].
    destruct p as [|st rest];[now exists v|].
    apply path_write_parts in Write as (x & y & Get & SetAt & _).
    destruct (path_set_reads _ _ _ _ SetAt) as [u At].
    exists u. cbn [path_get]. now rewrite Get.
  - intros [[x Get] Valid]. exact (path_payload_sufficient _ _ _ _ Get Valid).
Qed.

Theorem sibling_writable : forall p u v changed q w,
  path_set p u v = Some changed -> divergent p q = true ->
  ((exists result, path_set q w changed = Some result) <->
   (exists result, path_set q w v = Some result)).
Proof. intros * Run Apart. now rewrite !path_writable,(path_write_frame _ _ _ _ Run _ Apart). Qed.
