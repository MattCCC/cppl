From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxRepresentation NativeKernelMemoryImage NativeKernelImageStorage.
Import ListNotations.

(* CopyOk excludes premature termination at an empty box and at a
   moved-from value. The order of the machine's requests then coincides
   with the order of the storage descriptors, even in nested containers. *)
Definition all_demands v := copying v = CopyOk -> copy_demands v = (stored v,true).

Lemma sequence_demands : forall vs, Forall all_demands vs -> all_demands (VInit vs).
Proof.
  intros vs H. induction H as [|v vs H _ IH]; [intro; reflexivity|].
  unfold all_demands in *. cbn [copying copy_demands stored] in *.
  destruct (copying v) eqn:C; try discriminate. intro Ok.
  rewrite (H eq_refl), (IH Ok). reflexivity.
Qed.

Lemma object_demands : forall cl fs,
  Forall (fun f => all_demands (snd f)) fs -> all_demands (VObj cl fs).
Proof.
  intros cl fs H. induction H as [|[f v] fs H _ IH]; [intro; reflexivity|].
  unfold all_demands in *. cbn [snd copying copy_demands stored] in *.
  destruct (copying v) eqn:C; try discriminate. intro Ok.
  rewrite (H eq_refl), (IH Ok). reflexivity.
Qed.

Lemma map_demands : forall o k t rows,
  Forall (fun r => all_demands (fst r) /\ all_demands (snd r)) rows ->
  all_demands (VMap o k t rows).
Proof.
  intros o k t rows H. induction H as [|[x y] rows [X Y] _ IH]; [intro; reflexivity|].
  unfold all_demands in *. cbn [fst snd copying copy_demands stored] in *.
  destruct (copying x) eqn:A; try discriminate. destruct (copying y) eqn:B; try discriminate.
  intro Ok. rewrite (X eq_refl), (Y eq_refl), (IH Ok). reflexivity.
Qed.

Lemma vector_demands : forall t vs, Forall all_demands vs -> all_demands (VVec t vs).
Proof.
  intros t vs H. pose proof (sequence_demands vs H) as Seq.
  unfold all_demands in *. cbn [copying copy_demands stored] in *.
  intro Good. rewrite (Seq Good). reflexivity.
Qed.

Lemma unique_demands : forall v, all_demands v -> all_demands (VUniq (Some v)).
Proof.
  intros v H. unfold all_demands in *. intro Ok.
  assert (C : copying v = CopyOk) by (destruct v; try exact Ok; discriminate).
  cbn [copy_demands stored]. rewrite (H C). reflexivity.
Qed.

Theorem successful_demands : forall v, all_demands v.
Proof.
  fix self 1.
  intros [k z|e z|s|c fs|t vs|t [v|]|t e g v|v|i v|[v|]|o|o k t rs|p|p|p f c|p i|c|vs| | |k];
    try (intro C; reflexivity); try (intro C; discriminate).
  - apply object_demands. induction fs as [|[f w] fs IH]; constructor; [exact (self w)|exact IH].
  - apply vector_demands. induction vs as [|w ws IH]; constructor; [exact (self w)|exact IH].
  - exact (self v).
  - exact (self v).
  - exact (self v).
  - exact (self v).
  - apply unique_demands, self.
  - apply map_demands. induction rs as [|[x y] rs IH]; constructor; [split; [exact (self x)|exact (self y)]|exact IH].
  - apply sequence_demands. induction vs as [|w ws IH]; constructor; [exact (self w)|exact IH].
Qed.

Theorem successful_needs : forall v, copying v = CopyOk -> copy_needs v = stored v.
Proof.
  intros * C. unfold copy_needs. rewrite (successful_demands v C). reflexivity.
Qed.

Theorem copy_served_blocks : forall E low under v im,
  read_image E low under [v] im = true -> copying v = CopyOk ->
  Forall2 (houses E) (copy_needs v) (allocations im).
Proof.
  intros * R C. destruct (image_storage _ _ _ _ _ R) as [_ [_ B]].
  cbn [flat_map] in B. rewrite app_nil_r in B. now rewrite successful_needs.
Qed.
