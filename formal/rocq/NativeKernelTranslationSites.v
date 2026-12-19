(* Count resolved occurrences, preserving duplicates. A selected call
   in a Builder body is counted once even when several facts reach it. *)
From Stdlib Require Import String List Bool Arith ZArith Sorting.Permutation.
From CppL Require Import NativeKernelProgram NativeKernelInterface NativeKernelMemberOrder
  NativeKernelCallSites NativeKernelStandaloneSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition translated_bodies :=
  [builder_id "Builder::bound"; builder_id "Builder::define_conversion"].

Definition in_translation (p : positive * site) :=
  existsb (Pos.eqb (fst p)) translated_bodies.

Definition in_typed_branch (p : positive * site) :=
  existsb (Pos.eqb (fst p)) with_typing.

Definition beyond_typing := filter (fun p => negb (in_typed_branch p)) standalone_sites.
Definition translation_sites := filter in_translation beyond_typing.
Definition outside_translation := filter (fun p => negb (in_translation p)) beyond_typing.

Theorem translation_partition :
  Permutation standalone_sites
    (filter in_typed_branch standalone_sites ++ translation_sites ++ outside_translation).
Proof. exact (classify_twice in_typed_branch in_translation standalone_sites). Qed.

Example translation_inventory :
  (length (filter in_typed_branch standalone_sites), occurrence_counts translated_bodies translation_sites,
   length outside_translation, length (filter from_local_body outside_translation),
   length (filter from_indexed_body outside_translation)) =
    (14, [1;3], 21, 16, 5).
Proof. vm_compute. reflexivity. Qed.

Example other_linear_sites :
  (occurrence_counts [builder_id "Builder::unbounded"; builder_id "Builder::outside"] outside_translation,
   occurrence_counts translated_bodies outside_translation) = ([1;1],[0;0]).
Proof. vm_compute. reflexivity. Qed.
