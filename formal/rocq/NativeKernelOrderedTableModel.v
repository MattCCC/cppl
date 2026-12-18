(* The payload at a returned row is the first result of the corresponding
   linear model lookup. In particular a missing query has no row at the
   end iterator. An expression is compared by its coefficients. *)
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
  NativeKernelOrderedTableRank NativeKernelLinear NativeKernelOrderedTableMember
  NativeCxxProgramDepth NativeKernelDepth NativeKernelOrderedTableTraversal NativeKernelOrderedTableCompared.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition model_rows S vt xt dt :=
  forall w s t,
    let k := (w, s, t) in
    nth_error (map var_row vt) (builder_index k (map key_of vt)) =
      option_map (fun i => (enc_key k, V_index i)) (find_var (svarmap S) w s t) /\
    (match find_value (svalues S) w s t with
     | Some e => exists rs z,
         nth_error (map value_row xt) (builder_index k (map key_of xt)) =
           Some (enc_key k, enc_expression rs z) /\ expr_same rs z e
     | None => nth_error (map value_row xt) (builder_index k (map key_of xt)) = None
     end) /\
    nth_error (map division_row dt) (builder_index k dt) =
      if mem_div (sdivs S) w s t then Some (enc_key k, VBool true) else None.

Lemma rows_at_rank : forall S vt xt dt,
  var_table vt S -> value_table xt S -> division_table dt S ->
  model_rows S vt xt dt.
Proof.
  intros S vt xt dt Vars Values Divs w s t. cbv zeta.
  unfold builder_index. split.
  - destruct (key_in (w,s,t) (map key_of vt)) eqn:Found.
    + destruct (var_table_found _ _ _ _ _ Vars Found) as [i [Row Hit]].
      now rewrite nth_error_map, Row, Hit.
    + rewrite (var_table_missing _ _ _ _ _ Vars Found).
      apply nth_error_None. rewrite !length_map. apply Nat.le_refl.
  - split.
    + destruct (key_in (w,s,t) (map key_of xt)) eqn:Found.
      * destruct (value_table_found _ _ _ _ _ Values Found) as [rs [z [e [Row [Hit Same]]]]].
        rewrite Hit. exists rs, z. split; [now rewrite nth_error_map, Row|exact Same].
      * rewrite (value_table_missing _ _ _ _ _ Values Found).
        apply nth_error_None. rewrite !length_map. apply Nat.le_refl.
    + destruct (key_in (w,s,t) dt) eqn:Found.
      * rewrite (division_table_found _ _ _ _ _ Divs Found), nth_error_map.
        now rewrite (sorted_key_at _ _ (division_rows_sorted dt (proj1 Divs)) Found).
      * rewrite (division_table_missing _ _ _ _ _ Divs Found).
        apply nth_error_None. rewrite length_map. apply Nat.le_refl.
Qed.

Theorem compared_builder : forall V m c ds L G r S,
  builder_at V c ds L G r S -> below m V ->
  exists vt xt dt, model_rows S vt xt dt /\
    compared_lookup V m (member (at_cell c) F_variables_) (RInt (KU 32)) (map var_row vt) (map key_of vt) /\
    compared_lookup V m (member (at_cell c) F_values_) (RClass C_Expression) (map value_row xt) (map key_of xt) /\
    compared_lookup V m (member (at_cell c) F_divisions_) (RInt KBool) (map division_row dt) dt.
Proof.
  intros V m c ds L G r S Live B.
  destruct (builder_at_parts ds L G V c r S Live)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Read & Parts & _).
  destruct Parts as (_ & Vars & Values & Divs & _ & _ & Fits & _).
  exists vt, xt, dt. split; [exact (rows_at_rank _ _ _ _ Vars Values Divs)|].
  split.
  - apply compare_member; [exact B| |apply var_rows_keys|exact (sorted_rows _ _ (proj1 Vars))|
      exact (var_keys_fit _ _ _ _ Fits)].
    rewrite (fetch_field _ _ _ _ _ _ Read). reflexivity.
  - split.
    + apply compare_member; [exact B| |apply value_rows_keys|exact (sorted_rows _ _ (proj1 Values))|
        exact (value_keys_fit _ _ _ _ Fits)].
      rewrite (fetch_field _ _ _ _ _ _ Read). reflexivity.
    + apply compare_member; [exact B| |apply division_rows_keys|exact (division_rows_sorted _ (proj1 Divs))|
        exact (division_keys_fit _ _ _ _ Fits)].
      rewrite (fetch_field _ _ _ _ _ _ Read). reflexivity.
Qed.
