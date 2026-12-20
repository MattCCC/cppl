(* Rows in Builder::values_ store expressions by value. Resolve
   each map hit through the member, the chosen row and its second
   field. Prove the reverse direction for every abstract cache hit. *)
From Stdlib Require Import List ZArith Lia Permutation Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms Syntax Linear NativeCxxSemantics NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelValues NativeKernelLogic NativeKernelLinearState NativeKernelLinearValues
  NativeKernelComparison NativeKernelDescriptions NativeKernelOrderedTableTyped
  NativeKernelOrderedTablePosition NativeKernelOrderedTableEqual NativeKernelOrderedTableFind
  NativeKernelOrderedTableRank NativeKernelLinear NativeKernelOrderedTableMember NativeKernelOrderedTableBuilder
  NativeKernelArgumentImage NativeKernelBorrowedWindow NativeKernelImageStorage
  NativeKernelImageNodes NativeKernelInteriorLayout NativeKernelExpressionImage
  NativeKernelRowStorage NativeKernelMapStorage NativeKernelBuilderStorage
  NativeKernelExpressionRead NativeKernelNestedCheck NativeKernelArgumentSlices
  NativeKernelNestedDonor NativeKernelExpressionScan.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition values_path c i := Place c None [PField F_values_; PRow i; PField s_second].

Lemma values_fetch : forall V c xt i w s t R x,
  fetch V (member (at_cell c) F_values_) = Some (typed_map (RClass C_Expression) (map value_row xt)) ->
  nth_error xt i = Some (w,s,t,(R,x)) ->
  fetch V (values_path c i) = Some (enc_expression R x).
Proof.
  intros * Get Hit.
  unfold fetch, member, at_cell, values_path in *. cbn [current root version path app] in *.
  destruct (lookup c V) as [cell|]; [|discriminate].
  cbn [path_get] in Get |- *.
  destruct (step_get (PField F_values_) (contents cell)) as [v|]; [|discriminate].
  injection Get as ->. cbn [typed_map step_get]. rewrite nth_error_map, Hit. reflexivity.
Qed.

Section Cache.
Variables (E : platform) (under : sym -> ikind) (V : heap) (im : image) (c : nat)
  (S : Linear.state) (xt : list (nat * bool * term * (list (nat * Z) * Z))).
Hypothesis Values : value_table xt S.
Hypothesis Store : member_storage E under V im (member (at_cell c) F_values_)
  (RClass C_Expression) (map value_row xt).

Theorem values_read : forall i w s t R x,
  nth_error xt i = Some (w,s,t,(R,x)) ->
  (exists e, find_value (svalues S) w s t = Some e /\ expr_same R x e) /\
  exists pos, read_nested under V (values_path c i) = Some ((R,x),pos).
Proof.
  intros * Hit. destruct Store as (offset & Get & _).
  destruct (proj1 (proj2 Values) _ _ _ _ _ (nth_error_In _ _ Hit)) as [e [Found Same]].
  split; [now exists e|]. pose proof (values_fetch _ _ _ _ _ _ _ _ _ Get Hit) as Read.
  destruct (fetch_offsets under _ _ _ Read) as [pos At]. exists pos. apply read_nested_exact.
  exact (conj Read (conj (proj1 Same) At)).
Qed.

Theorem values_complete : forall w s t e, find_value (svalues S) w s t = Some e ->
  exists i R x pos, nth_error xt i = Some (w,s,t,(R,x)) /\
    expr_same R x e /\ read_nested under V (values_path c i) = Some ((R,x),pos).
Proof.
  intros * Found. destruct (proj2 (proj2 Values) w s t e Found) as [R [x Member]].
  apply In_nth_error in Member as [i Hit].
  destruct (values_read i w s t R x Hit) as [[e' [Same Spec]] [pos Read]].
  rewrite Found in Same. injection Same as <-. exists i,R,x,pos. auto.
Qed.

Theorem values_image : forall low args w s t e,
  read_image E low under (owners_of V args) im = true ->
  find_value (svalues S) w s t = Some e ->
  exists i R x pos, expr_same R x e /\
    read_nested under V (values_path c i) = Some ((R,x),pos) /\
    rows_fit R /\ fits_wide x /\ length (nested_nodes im pos R) = length R.
Proof.
  intros * Read Found. destruct (values_complete _ _ _ _ Found) as (i & R & x & pos & _ & Spec & Got).
  exists i,R,x,pos. split; [exact Spec|]. split; [exact Got|].
  apply read_nested_exact in Got as (Fetch & _ & At).
  exact (proj2 (proj2 (nested_expression _ _ _ _ _ _ _ _ _ _ Read Fetch At))).
Qed.
End Cache.
