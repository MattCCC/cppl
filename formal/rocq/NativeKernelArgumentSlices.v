(* The location of a temporary depends on its occurrence. A
   reference depends only on the place and caller, including when
   another argument denotes the same object with a different category. *)
From Stdlib Require Import List Bool Arith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelObjectMatch NativeKernelMemoryImage NativeKernelImageStorage
  NativeKernelImageSlices NativeKernelInteriorImage NativeKernelStackOwners
  NativeKernelArgumentImage.
Import ListNotations.
Local Open Scope nat_scope.

Definition borrowed_image under M p im :=
  match lookup (root p) M with
  | None => None
  | Some c =>
      if current p c then
        let v := contents c in
        let owner := subimage under (before_cell (root p) M) [v] im in
        option_map (fun w => (w,path_image under (path p) v w owner)) (path_get (path p) v)
      else None
  end.

Definition argument_image under M prior r im :=
  match r with
  | RVal v => Some (v,subimage under (owners_of M prior) [v] im)
  | RLoc p | RMove p => borrowed_image under M p im
  end.

Theorem argument_fetch : forall under M prior r im,
  option_map fst (argument_image under M prior r im) = argument_value M r.
Proof.
  intros under M prior r im. destruct r as [v|p|p]; [reflexivity| |];
    cbn [argument_image argument_value]; unfold borrowed_image, fetch;
    destruct (lookup (root p) M) as [c|]; try reflexivity;
    destruct (current p c); try reflexivity; destruct (path_get (path p) (contents c)); reflexivity.
Qed.

Theorem image_missing : forall under M pre r im,
  argument_image under M pre r im = None <-> argument_value M r = None.
Proof.
  intros. rewrite <- (argument_fetch under M pre r im).
  destruct (argument_image _ _ _ _ _) as [[v sub]|]; cbn [option_map]; split; congruence.
Qed.

Theorem image_matches : forall under M pre r im v,
  matches_argument M r v = true <-> exists sub, argument_image under M pre r im = Some (v,sub).
Proof.
  intros. rewrite exact_argument, <- (argument_fetch under M pre r im).
  destruct (argument_image _ _ _ _ _) as [[w sub]|]; cbn [option_map fst].
  - split; [intros E; injection E as <-; now exists sub|intros [a H]; now injection H as -> _].
  - split; [discriminate|intros [a H]; discriminate].
Qed.

Lemma owner_in_arguments : forall E low under M args im a c,
  read_image E low under (owners_of M args) im = true -> lookup a M = Some c ->
  read_image E low under [contents c] (subimage under (before_cell a M) [contents c] im) = true.
Proof.
  intros * Read Found. unfold owners_of in Read.
  rewrite (split_cells _ _ _ Found), <- app_assoc in Read.
  exact (read_subimage E low under (before_cell a M) [contents c]
    (after_cell a M ++ flat_map temporaries args) im Read).
Qed.

Theorem borrowed_image_valid : forall E low under M args p im v sub,
  read_image E low under (owners_of M args) im = true ->
  borrowed_image under M p im = Some (v,sub) ->
  read_image E low under [v] sub = true.
Proof.
  intros * Read Got. unfold borrowed_image in Got.
  destruct (lookup (root p) M) as [c|] eqn:C; [|discriminate].
  destruct (current p c); [|discriminate].
  destruct (path_get (path p) (contents c)) as [w|] eqn:Path; [|discriminate].
  injection Got as <- <-.
  exact (read_path_image _ _ _ _ _ _ _ (owner_in_arguments _ _ _ _ _ _ _ _ Read C) Path).
Qed.

Theorem argument_image_valid : forall E low under M pre r post im v sub,
  read_image E low under (owners_of M (pre ++ r::post)) im = true ->
  argument_image under M pre r im = Some (v,sub) ->
  read_image E low under [v] sub = true.
Proof.
  intros * Read Got. destruct r as [w|p|p].
  - injection Got as <- <-. unfold owners_of in Read. rewrite flat_map_app, app_assoc in Read.
    exact (read_subimage E low under (owners_of M pre) [w] (flat_map temporaries post) im Read).
  - exact (borrowed_image_valid _ _ _ _ _ _ _ _ _ Read Got).
  - exact (borrowed_image_valid _ _ _ _ _ _ _ _ _ Read Got).
Qed.

Theorem aliases_share_image : forall under M pre other p q im,
  root p = root q -> path p = path q -> fetch M p <> None -> fetch M q <> None ->
  argument_image under M pre (RLoc p) im = argument_image under M other (RMove q) im.
Proof.
  intros * Root Path. cbn [argument_image]. unfold borrowed_image, fetch.
  rewrite Root, Path. destruct (lookup (root q) M) as [c|]; [|reflexivity].
  destruct (current p c), (current q c); congruence.
Qed.
