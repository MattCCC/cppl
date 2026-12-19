(* A borrow uses the original bytes and blocks, including the case
   where several arguments reach the same object.  Keep the actual
   portion of the owner's layout, rather than choosing a fresh layout. *)
From Stdlib Require Import List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeCxxLogic NativeCxxFrames NativeKernelOrderedTableSteps.
Import ListNotations.
Local Open Scope nat_scope.

Lemma drop_blocks : forall xs ys, disjoint (xs ++ ys) -> disjoint ys.
Proof.
  induction xs as [|x xs IH]; intros ys D; [exact D|].
  apply IH. exact (disjoint_tail x _ D).
Qed.

Lemma middle_blocks : forall xs ys zs,
  disjoint (xs ++ ys ++ zs) -> disjoint ys.
Proof.
  intros xs ys zs D. destruct (drop_blocks _ _ D) as [bs [P L]].
  apply (drop_blocks zs). exists bs. split; [|exact L].
  eapply Permutation_trans; [apply Permutation_app_comm|exact P].
Qed.

Lemma housed_split : forall E ds es bs,
  Forall2 (houses E) (ds ++ es) bs ->
  exists left right, bs = left ++ right /\
    Forall2 (houses E) ds left /\ Forall2 (houses E) es right.
Proof.
  intros E ds. induction ds as [|d ds IH]; intros es bs H.
  - exists [],bs. split; [reflexivity|]. split; [constructor|exact H].
  - cbn [app] in H. inversion H as [|? b ? rest Here Tail]; subst.
    destruct (IH _ _ Tail) as (xs & ys & -> & L & R).
    exists (b :: xs),ys. split; [reflexivity|]. split; [now constructor|exact R].
Qed.

Definition portion (parent child : list need) :=
  exists xs ys, parent = xs ++ child ++ ys.

Lemma portion_refl : forall ds, portion ds ds.
Proof. intros ds. exists [],[]. now rewrite app_nil_r. Qed.

Lemma portion_before : forall ds es, portion (ds ++ es) ds.
Proof. intros ds es. now exists [],es. Qed.

Lemma portion_after : forall ds es, portion (ds ++ es) es.
Proof. intros ds es. exists ds,[]. now rewrite app_nil_r. Qed.

Lemma portion_trans : forall xs ys zs, portion xs ys -> portion ys zs -> portion xs zs.
Proof.
  intros xs ys zs (a & b & ->) (c & d & ->).
  exists (a ++ c),(d ++ b). now rewrite !app_assoc.
Qed.

Lemma portion_storage : forall E xs ys bs,
  portion xs ys -> disjoint bs -> Forall2 (houses E) xs bs ->
  exists pre slice post, bs = pre ++ slice ++ post /\
    disjoint slice /\ Forall2 (houses E) ys slice.
Proof.
  intros E xs ys bs (a & b & ->) D H.
  destruct (housed_split _ _ _ _ H) as (pre & more & -> & _ & Tail).
  destruct (housed_split _ _ _ _ Tail) as (part & post & -> & Slice & _).
  exists pre,part,post. split; [reflexivity|].
  split; [exact (middle_blocks _ _ _ D)|exact Slice].
Qed.

Definition embedded low under v w :=
  (written low under v -> written low under w) /\ portion (stored v) (stored w).

Lemma embedded_refl : forall low under v, embedded low under v v.
Proof. intros. split; [auto|apply portion_refl]. Qed.

Lemma embedded_trans : forall low under v w u,
  embedded low under v w -> embedded low under w u -> embedded low under v u.
Proof.
  intros low under v w u [A B] [C D].
  split; [auto|exact (portion_trans _ _ _ B D)].
Qed.

Lemma embedded_field : forall low under c fs f v,
  field_get f fs = Some v -> embedded low under (VObj c fs) v.
Proof.
  intros low under c fs. induction fs as [|[g w] fs IH]; intros f v H; [discriminate|].
  cbn [field_get] in H. destruct (Pos.eqb f g).
  - injection H as <-. split; [intros [A _]; exact A|apply portion_before].
  - destruct (IH _ _ H) as [W S]. split; [intros [_ A]; now apply W|].
    eapply portion_trans; [|exact S]. apply portion_after.
Qed.

Lemma embedded_element : forall low under t vs i v,
  nth_error vs i = Some v -> embedded low under (VVec t vs) v.
Proof.
  intros low under t vs i v H. split.
  - revert i H. induction vs as [|w vs IH]; intros [|i] H W; try discriminate.
    + injection H as <-. exact (proj1 W).
    + exact (IH _ H (proj2 W)).
  - cbn [stored]. eapply portion_trans; [apply (portion_after [Elements t (length vs)])|].
    revert i H. induction vs as [|w vs IH]; intros [|i] H; try discriminate.
    + injection H as <-. apply portion_before.
    + eapply portion_trans; [|exact (IH _ H)]. apply portion_after.
Qed.

Lemma embedded_row : forall low under o k t rows i a b,
  nth_error rows i = Some (a,b) -> embedded low under (VMap o k t rows) (VPair a b).
Proof.
  intros low under o k t rows. induction rows as [|[x y] rows IH]; intros [|i] a b H; try discriminate.
  - injection H as <- <-. split.
    + intros [A [B _]]. exact (conj A (conj B I)).
    + cbn [VPair stored]. rewrite app_nil_r.
      eapply portion_trans; [apply (portion_after [Row k t])|].
      rewrite app_assoc. apply portion_before.
  - destruct (IH _ _ _ H) as [W S]. split; [intros [_ [_ A]]; now apply W|].
    eapply portion_trans; [|exact S]. cbn [stored].
    eapply portion_trans; [apply (portion_after [Row k t])|].
    eapply portion_trans; apply portion_after.
Qed.

Theorem embedded_step : forall low under st v w,
  step_get st v = Some w -> embedded low under v w.
Proof.
  intros low under st v w H. destruct st, v; try discriminate.
  - eapply embedded_field; exact H.
  - cbn [step_get] in H. destruct (Nat.eqb _ _) in H; [|discriminate].
    injection H as <-. split; [auto|apply portion_refl].
  - eapply embedded_element; exact H.
  - destruct o; [|discriminate]. injection H as <-. split; [auto|apply portion_refl].
  - destruct good; [|discriminate]. injection H as <-. split; [auto|apply portion_refl].
  - destruct good; [discriminate|]. injection H as <-. split; [auto|apply portion_refl].
  - destruct o; [|discriminate]. injection H as <-.
    split; [auto|apply (portion_after [Object (object_type v)])].
  - cbn [step_get] in H. destruct (nth_error rows i) as [[a b]|] eqn:Row; [|discriminate].
    injection H as <-. exact (embedded_row _ _ _ _ _ _ _ _ _ Row).
Qed.

Theorem embedded_path : forall low under p v w,
  path_get p v = Some w -> embedded low under v w.
Proof.
  intros low under p. induction p as [|st p IH]; intros v w H.
  - injection H as <-. apply embedded_refl.
  - cbn [path_get] in H. destruct (step_get st v) as [u|] eqn:S; [|discriminate].
    exact (embedded_trans _ _ _ _ _ (embedded_step _ _ _ _ _ S) (IH _ _ H)).
Qed.

Theorem native_path : forall E low under vs v p w,
  native E low under vs -> In v vs -> path_get p v = Some w ->
  native E low under [w].
Proof.
  intros E low under vs v p w [W [bs [D H]]] Member Read.
  destruct (embedded_path low under _ _ _ Read) as [Bytes Part].
  split.
  - constructor; [apply Bytes; now apply Forall_forall with (x:=v) in W|constructor].
  - assert (All : portion (flat_map stored vs) (stored v)).
    { destruct (in_split _ _ Member) as (xs & ys & ->).
      exists (flat_map stored xs),(flat_map stored ys). now rewrite flat_map_app. }
    destruct (portion_storage _ _ _ _ (portion_trans _ _ _ All Part) D H)
      as (pre & slice & post & _ & Fits & Layout).
    exists slice. cbn [flat_map]. now rewrite app_nil_r.
Qed.
