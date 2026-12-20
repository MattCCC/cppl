From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxPlatform NativeCxxHeapLogic NativeCxxLogic NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking NativeKernelFirstRow NativeKernelRowPacking
  NativeKernelRowStorage NativeKernelRowAssembly
  NativeKernelAssemblyShape NativeKernelPayloadSplit NativeKernelRowCopy
  NativeKernelArgumentImage NativeKernelArgumentSlices NativeKernelStackOwners
  NativeKernelInteriorImage NativeKernelInteriorLayout NativeKernelOwnerPush NativeKernelBorrowedCopy
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelRequestTrace NativeKernelRowRequests NativeKernelCopyOperation.
Import ListNotations.

(* Both kinds of binding use the interpreter's declaration operation.
   Reference binding does not run obtain or consume a cell identifier. *)
Definition local_map_env x o k t (env : environment) a :=
  (x,BObj (RMap o k t) (at_cell a)) :: env.

Definition map_frame V a v := State ((a,Cell 0 v)::V) (S a).

Lemma reference_map_binding : forall A N layout E sc ty x p env (cont : environment -> exec A)
  o k t rows V n d,
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = true ->
  fetch V p = Some (VMap o k t rows) ->
  declare N layout E sc ty x (RLoc p) env cont d (State V n) =
    cont ((x,BRef (RMap o k t) p)::env) d (State V n).
Proof.
  intros * T Ref F. unfold declare. rewrite T, Ref.
  unfold bind_reference, chain, peek. cbn [memory]. rewrite F. reflexivity.
Qed.

Lemma expired_map_binding : forall A N layout E sc ty x p env (cont : environment -> exec A)
  o k t V n d,
  resolved N sc ty = Some (RMap o k t) -> fetch V p = None ->
  declare N layout E sc ty x (RLoc p) env cont d (State V n) = Some Undefined.
Proof.
  intros * T F. unfold declare. rewrite T. destruct (is_reference ty).
  - unfold bind_reference, chain, peek. cbn [memory]. now rewrite F.
  - unfold into, obtain, chain, load. cbn [memory]. now rewrite F.
Qed.

Lemma successful_map_binding : forall A N layout E sc ty x p env (cont : environment -> exec A)
  o k t rows V n a d,
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = false ->
  obtain E (RLoc p) d (State V n) = Some (Returned (State V a) (VMap o k t rows)) ->
  declare N layout E sc ty x (RLoc p) env cont d (State V n) =
    with_cell (VMap o k t rows)
      (fun q => cont ((x,BObj (RMap o k t) q)::env)) d (State V a).
Proof.
  intros * T Obj Get. unfold declare. rewrite T, Obj. unfold into, chain. rewrite Get.
  reflexivity.
Qed.

Lemma failed_map_binding : forall A N layout E sc ty x p env (cont : environment -> exec A)
  o k t V n a d e,
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = false ->
  obtain E (RLoc p) d (State V n) = Some (Raised (State V a) e) ->
  declare N layout E sc ty x (RLoc p) env cont d (State V n) = Some (Raised (State V a) e).
Proof.
  intros * T Obj Fail. unfold declare. rewrite T, Obj. unfold into, chain. now rewrite Fail.
Qed.

Theorem map_binding_return : forall A N layout E sc ty x p env (cont : environment -> exec A)
  o k t rows V n a d c W m result,
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = false ->
  obtain E (RLoc p) d (State V n) = Some (Returned (State V a) (VMap o k t rows)) ->
  cont (local_map_env x o k t env a) d (map_frame V a (VMap o k t rows)) =
    Some (Returned (State ((a,c)::W) m) result) ->
  declare N layout E sc ty x (RLoc p) env cont d (State V n) =
    Some (Returned (State W m) result).
Proof.
  intros * T Obj Get Body.
  rewrite (successful_map_binding A N layout E sc ty x p env cont _ _ _ _ _ _ _ _ T Obj Get).
  unfold with_cell. cbn [memory next]. unfold local_map_env, map_frame in Body.
  rewrite Body. unfold release. cbn [memory next]. now rewrite Nat.eqb_refl.
Qed.

Theorem map_binding_unwind : forall A N layout E sc ty x p env (cont : environment -> exec A)
  o k t rows V n a d c W m e,
  resolved N sc ty = Some (RMap o k t) -> is_reference ty = false ->
  obtain E (RLoc p) d (State V n) = Some (Returned (State V a) (VMap o k t rows)) ->
  cont (local_map_env x o k t env a) d (map_frame V a (VMap o k t rows)) =
    Some (Raised (State ((a,c)::W) m) e) ->
  declare N layout E sc ty x (RLoc p) env cont d (State V n) =
    Some (Raised (State W m) e).
Proof.
  intros * T Obj Get Body.
  rewrite (successful_map_binding A N layout E sc ty x p env cont _ _ _ _ _ _ _ _ T Obj Get).
  unfold with_cell. cbn [memory next]. unfold local_map_env, map_frame in Body.
  rewrite Body. unfold release. cbn [memory next]. now rewrite Nat.eqb_refl.
Qed.
