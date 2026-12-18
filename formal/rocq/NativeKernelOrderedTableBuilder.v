(* The same Builder state supplies all three maps, including their
   member paths, row orders, key domains and link to the model. *)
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
  NativeKernelOrderedTableRank NativeKernelLinear NativeKernelOrderedTableMember.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition builder_lookups V m c vt xt dt :=
  matches_lookup V m (member (at_cell c) F_variables_) (RInt (KU 32)) (map var_row vt) (map key_of vt) /\
  matches_lookup V m (member (at_cell c) F_values_) (RClass C_Expression) (map value_row xt) (map key_of xt) /\
  matches_lookup V m (member (at_cell c) F_divisions_) (RInt KBool) (map division_row dt) dt.

Theorem builder_lookups_at : forall V m c ds L G r S,
  builder_at V c ds L G r S -> below m V ->
  exists vt xt dt, var_table vt S /\ value_table xt S /\ division_table dt S /\
    builder_lookups V m c vt xt dt.
Proof.
  intros V m c ds L G r S Live B.
  destruct (builder_at_parts ds L G V c r S Live)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Read & Parts & _).
  destruct Parts as (_ & Vars & Values & Divs & _ & _ & Fits & _).
  exists vt, xt, dt. split; [exact Vars|]. split; [exact Values|]. split; [exact Divs|].
  split.
  - apply matches_member; [exact B| |apply var_rows_keys|exact (sorted_rows _ _ (proj1 Vars))|
      exact (var_keys_fit _ _ _ _ Fits)].
    rewrite (fetch_field _ _ _ _ _ _ Read). reflexivity.
  - split.
    + apply matches_member; [exact B| |apply value_rows_keys|exact (sorted_rows _ _ (proj1 Values))|
        exact (value_keys_fit _ _ _ _ Fits)].
      rewrite (fetch_field _ _ _ _ _ _ Read). reflexivity.
    + apply matches_member; [exact B| |apply division_rows_keys|exact (division_rows_sorted _ (proj1 Divs))|
        exact (division_keys_fit _ _ _ _ Fits)].
      rewrite (fetch_field _ _ _ _ _ _ Read). reflexivity.
Qed.
