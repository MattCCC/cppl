(* The exact prefix before an interior reference. The vector
   allocation, unique owner and each ordered row contribute a block
   before their contents, even if those contents have no fields. *)
From Stdlib Require Import List ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxRepresentation NativeKernelMemoryImage.
Import ListNotations.
Local Open Scope nat_scope.

Record layout := Layout { fields_at : list field_read; needs_at : list need }.
Definition empty_layout := Layout [] [].
Definition layout_of under v := Layout (scalar_fields under v) (stored v).
Definition combine_layout p q :=
  Layout (fields_at p ++ fields_at q) (needs_at p ++ needs_at q).
Definition reserve d p := Layout (fields_at p) (d :: needs_at p).

Fixpoint member_prefix under f fs :=
  match fs with
  | [] => empty_layout
  | (g,v)::rest => if Pos.eqb f g then empty_layout
                   else combine_layout (layout_of under v) (member_prefix under f rest)
  end.

Fixpoint elements_prefix under i vs :=
  match i,vs with
  | S j,v::rest => combine_layout (layout_of under v) (elements_prefix under j rest)
  | _,_ => empty_layout
  end.

Fixpoint rows_prefix under k t i rows :=
  match i,rows with
  | S j,(a,b)::rest =>
      reserve (Row k t) (combine_layout (layout_of under a)
        (combine_layout (layout_of under b) (rows_prefix under k t j rest)))
  | _,_ => reserve (Row k t) empty_layout
  end.

Definition step_prefix under st v :=
  match st,v with
  | PField f,VObj _ fs => member_prefix under f fs
  | PIdx i,VVec t vs => reserve (Elements t (length vs)) (elements_prefix under i vs)
  | PRow i,VMap _ k t rows => rows_prefix under k t i rows
  | POwn,VUniq (Some w) => reserve (Object (object_type w)) empty_layout
  | _,_ => empty_layout
  end.

Fixpoint path_prefix under p v :=
  match p with
  | [] => empty_layout
  | st::rest =>
      match step_get st v with
      | None => empty_layout
      | Some w => combine_layout (step_prefix under st v) (path_prefix under rest w)
      end
  end.

Definition located under v w prefix :=
  (exists tail, scalar_fields under v = fields_at prefix ++ scalar_fields under w ++ tail) /\
  (exists tail, stored v = needs_at prefix ++ stored w ++ tail).

Lemma located_self : forall under v, located under v v empty_layout.
Proof.
  intros. split; exists []; cbn [empty_layout fields_at needs_at app]; now rewrite app_nil_r.
Qed.

Lemma located_deeper : forall under v w u a b,
  located under v w a -> located under w u b ->
  located under v u (combine_layout a b).
Proof.
  intros * [[i I] [j J]] [[k K] [l L]].
  split; [exists (k ++ i)|exists (l ++ j)]; cbn [combine_layout fields_at needs_at].
  - rewrite I, K. now rewrite !app_assoc.
  - rewrite J, L. now rewrite !app_assoc.
Qed.

Lemma locate_member : forall under c fs f v, field_get f fs = Some v ->
  located under (VObj c fs) v (member_prefix under f fs).
Proof.
  intros under c fs. induction fs as [|[g w] fs IH]; intros f v H; [discriminate|].
  cbn [field_get member_prefix] in *. destruct (Pos.eqb f g).
  - injection H as <-. split; eexists; reflexivity.
  - destruct (IH _ _ H) as [[i I] [j J]]. split; [exists i|exists j].
    + lazymatch goal with |- _ = ?rhs => change (scalar_fields under w ++ scalar_fields under (VObj c fs) = rhs) end.
      rewrite I. cbn [combine_layout fields_at layout_of]. now rewrite app_assoc.
    + lazymatch goal with |- _ = ?rhs => change (stored w ++ stored (VObj c fs) = rhs) end.
      rewrite J. cbn [combine_layout needs_at layout_of]. now rewrite app_assoc.
Qed.

Lemma locate_element : forall under t vs i v, nth_error vs i = Some v ->
  located under (VVec t vs) v (step_prefix under (PIdx i) (VVec t vs)).
Proof.
  intros under t vs. induction vs as [|w vs IH]; intros [|i] v H; try discriminate.
  - injection H as <-. split; eexists; reflexivity.
  - destruct (IH _ _ H) as [[a A] [b B]]. split; [exists a|exists b].
    + lazymatch goal with |- _ = ?rhs => change (scalar_fields under w ++ scalar_fields under (VVec t vs) = rhs) end.
      rewrite A. cbn [step_prefix reserve fields_at elements_prefix combine_layout layout_of].
      now rewrite app_assoc.
    + cbn [stored step_prefix reserve needs_at elements_prefix combine_layout layout_of] in B |- *.
      injection B as Tail. rewrite Tail. now rewrite app_assoc.
Qed.

Lemma locate_row : forall under o k t rows i a b, nth_error rows i = Some (a,b) ->
  located under (VMap o k t rows) (VPair a b) (rows_prefix under k t i rows).
Proof.
  intros under o k t rows. induction rows as [|[x y] rows IH]; intros [|i] a b H; try discriminate.
  - injection H as <- <-. split.
    + exists (scalar_fields under (VMap o k t rows)).
      cbn [VPair scalar_fields rows_prefix reserve fields_at empty_layout app].
      now rewrite app_nil_r, app_assoc.
    + exists (stored (VMap o k t rows)).
      cbn [VPair stored rows_prefix reserve needs_at empty_layout app].
      now rewrite app_nil_r, app_assoc.
  - destruct (IH _ _ _ H) as [[p P] [q Q]]. split; [exists p|exists q].
    + lazymatch goal with |- _ = ?rhs => change (scalar_fields under x ++ scalar_fields under y ++
        scalar_fields under (VMap o k t rows) = rhs) end.
      rewrite P. cbn [rows_prefix reserve fields_at combine_layout layout_of]. now rewrite !app_assoc.
    + lazymatch goal with |- _ = ?rhs => change (Row k t :: stored x ++ stored y ++ stored (VMap o k t rows) = rhs) end.
      rewrite Q. cbn [rows_prefix reserve needs_at combine_layout layout_of app]. now rewrite !app_assoc.
Qed.

Theorem locate_step : forall under st v w, step_get st v = Some w ->
  located under v w (step_prefix under st v).
Proof.
  intros under st v w H. destruct st, v; try discriminate.
  - eapply locate_member. exact H.
  - cbn [step_get] in H. destruct (Nat.eqb _ _) in H; [|discriminate]. injection H as <-. exact (located_self under v).
  - eapply locate_element. exact H.
  - destruct o; [|discriminate]. injection H as <-. exact (located_self under v).
  - destruct good; [|discriminate]. injection H as <-. exact (located_self under v).
  - destruct good; [discriminate|]. injection H as <-. exact (located_self under v).
  - destruct o; [|discriminate]. injection H as <-. split; exists [];
      cbn [scalar_fields stored step_prefix reserve fields_at needs_at empty_layout app]; now rewrite app_nil_r.
  - cbn [step_get] in H. destruct (nth_error rows i) as [[a b]|] eqn:Got; [|discriminate].
    injection H as <-. exact (locate_row _ _ _ _ _ _ _ _ Got).
Qed.

Theorem locate_path : forall under p v w, path_get p v = Some w ->
  located under v w (path_prefix under p v).
Proof.
  intros under p. induction p as [|st p IH]; intros v w H.
  - injection H as <-. apply located_self.
  - cbn [path_get path_prefix] in *. destruct (step_get st v) as [u|] eqn:S; [|discriminate].
    exact (located_deeper _ _ _ _ _ _ (locate_step _ _ _ _ S) (IH _ _ H)).
Qed.
