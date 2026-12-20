From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeCxxHeapLogic NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelStackOwners NativeKernelArgumentImage.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint before_field f (fs : list (sym * value)) :=
  match fs with
  | [] => []
  | (g,v)::rest => if Pos.eqb f g then [] else v :: before_field f rest
  end.

Fixpoint after_field f (fs : list (sym * value)) :=
  match fs with
  | [] => []
  | (g,_)::rest => if Pos.eqb f g then map snd rest else after_field f rest
  end.

Lemma split_fields : forall fs f x, field_get f fs = Some x ->
  map snd fs = before_field f fs ++ x :: after_field f fs.
Proof.
  induction fs as [|[g y] fs IH]; intros f x H; [discriminate|].
  cbn [map snd before_field after_field field_get] in *.
  destruct (Pos.eqb f g); [inversion H; reflexivity|]. cbn [app]. f_equal. now apply IH.
Qed.

Lemma write_fields : forall fs f x w, field_get f fs = Some x ->
  exists fs', field_set f w fs = Some fs' /\ field_get f fs' = Some w /\
    map snd fs' = before_field f fs ++ w :: after_field f fs.
Proof.
  induction fs as [|[g y] fs IH]; intros f x w H; [discriminate|].
  cbn [field_get] in H. cbn [field_set before_field after_field].
  destruct (Pos.eqb f g) eqn:E.
  - exists ((g,w)::fs). cbn [map snd field_get]. rewrite E. auto.
  - destruct (IH _ _ w H) as [out [Write [Get M]]]. rewrite Write.
    exists ((g,y)::out). cbn [option_map map snd field_get app]. rewrite E, Get, M. auto.
Qed.

Lemma write_cells : forall V a d c, lookup a V = Some d ->
  cell_values (update a c V) = before_cell a V ++ contents c :: after_cell a V.
Proof.
  induction V as [|[b y] V IH]; intros a d c H; [discriminate|].
  cbn [lookup] in H. cbn [before_cell after_cell update].
  destruct (Nat.eqb a b); [reflexivity|]. cbn [app].
  exact (f_equal (cons (contents y)) (IH a d c H)).
Qed.

Lemma object_fields : forall under cl fs,
  scalar_fields under (VObj cl fs) = flat_map (scalar_fields under) (map snd fs) /\
  stored (VObj cl fs) = flat_map stored (map snd fs).
Proof.
  intros *; induction fs as [|[f x] fs [I B]]; [split; reflexivity|].
  cbn [scalar_fields stored map snd flat_map] in *. rewrite I, B. auto.
Qed.

Lemma read_object : forall E low under pre post cl fs im,
  read_image E low under (pre ++ VObj cl fs :: post) im =
  read_image E low under (pre ++ map snd fs ++ post) im.
Proof.
  intros. destruct (object_fields under cl fs) as [I B]. unfold read_image.
  rewrite !flat_map_app. cbn [flat_map]. now rewrite I, B.
Qed.

Definition field_left V a f fs := before_cell a V ++ before_field f fs.
Definition field_right V args a f fs :=
  after_field f fs ++ after_cell a V ++ flat_map temporaries args.

Lemma member_image : forall E low under V args a g cl fs f x im,
  lookup a V = Some (Cell g (VObj cl fs)) -> field_get f fs = Some x ->
  read_image E low under (owners_of V args) im =
  read_image E low under (field_left V a f fs ++ x :: field_right V args a f fs) im.
Proof.
  intros * L G. unfold owners_of, field_left, field_right.
  rewrite (split_cells _ _ _ L), <- app_assoc. cbn [app contents].
  rewrite read_object, (split_fields _ _ _ G), <- !app_assoc. reflexivity.
Qed.

Definition field_place a version f := Place a version [PField f].

Theorem structural_write : forall V args a g cl fs f x w v,
  lookup a V = Some (Cell g (VObj cl fs)) -> field_get f fs = Some x ->
  current (field_place a v f) (Cell g (VObj cl fs)) = true ->
  exists V', assign true V (field_place a v f) w = Some V' /\
    fetch V' (field_place a None f) = Some w /\
    fetch V' (field_place a (Some g) f) = None /\
    (forall b, b <> a -> lookup b V' = lookup b V) /\
    forall E low under im, read_image E low under (owners_of V' args) im =
      read_image E low under (field_left V a f fs ++ w :: field_right V args a f fs) im.
Proof.
  intros * L G C. destruct (write_fields _ _ _ w G) as [out [Write [Get M]]].
  exists (update a (Cell (S g) (VObj cl out)) V).
  split.
  - unfold assign. cbn [field_place root path]. rewrite L, C.
    cbn [field_place contents path path_set step_get step_set]. rewrite G. cbn [path_set step_set]. now rewrite Write.
  - pose proof (lookup_update_same _ (Cell (S g) (VObj cl out)) _ _ L) as U.
    split.
    + unfold fetch. cbn [field_place root]. rewrite U. cbn [field_place current version path
        contents path_get step_get]. now rewrite Get.
    + split.
      * unfold fetch. cbn [field_place root]. rewrite U.
        cbn [field_place current version generation].
        assert (N : Nat.eqb g (S g) = false) by (apply Nat.eqb_neq; lia).
        now rewrite N.
      * split; [intros; now apply lookup_update_other|].
        intros. unfold owners_of, field_left, field_right.
        rewrite (write_cells _ _ _ _ L), <- app_assoc. cbn [app contents].
        rewrite read_object, M, <- !app_assoc. reflexivity.
Qed.
