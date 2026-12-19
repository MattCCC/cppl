(* A two-node tree at addresses 0 and 1, with its table at 2.
   Use actual signed and unsigned byte fields and the two library
   layouts from the arithmetic allocation examples. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxHeap NativeCxxRepresentation
  NativeKernelPlatforms NativeKernelOrderedTable NativeKernelOrderedTableHistory
  NativeKernelSubtractCases NativeKernelLinearState NativeKernelImageStorage
  NativeKernelTreeRead NativeKernelTableRead NativeKernelTablePairRead
  NativeKernelExpressionScan NativeKernelSubtractionInputs.
Import ListNotations.
Local Open Scope nat_scope.

Definition terms_39 := [(3,30%Z);(9,90%Z)].
Definition borrowed_39 := RLoc (Place 7 (Some 4) []).
Definition caller_39 := [(7, Cell 4 (enc_expression terms_39 0))].
Definition low_bytes (z : Z) n := z :: List.repeat 0%Z n.
Definition fields_39 := [low_bytes 3 3; low_bytes 30 15; low_bytes 9 3;
                         low_bytes 90 15; low_bytes 0 15].
Definition image_39 := Image fields_39 [Block 256 64; Block 64 64].

Example two_libraries : forall lib,
  check_inputs (with_nodes lib) true (fun _ => KI 32) image_39
    caller_39 8 borrowed_39 borrowed_39 pair_heap 5 2 2 =
  Some ((terms_39,0%Z),(terms_39,0%Z),(pair_tree,pair_tree)).
Proof. destruct lib; reflexivity. Qed.

Example short_platform_node :
  scan_operands gnu_example true (fun _ => KI 32) image_39
    caller_39 borrowed_39 borrowed_39 = Some ((terms_39,0%Z),(terms_39,0%Z)) /\
  check_inputs gnu_example true (fun _ => KI 32) image_39
    caller_39 8 borrowed_39 borrowed_39 pair_heap 5 2 2 = None.
Proof. split; reflexivity. Qed.

Example overlapping_rows :
  check_inputs (with_nodes Libstdcxx16) true (fun _ => KI 32)
    (Image fields_39 [Block 64 64; Block 112 64])
    caller_39 8 borrowed_39 borrowed_39 pair_heap 5 2 2 = None.
Proof. reflexivity. Qed.

Example wrong_parent :
  read_tree ((1, Cell 0 (node (key32 9) (wide 90) Leaf Leaf (Some 2) 1)) :: pair_heap)
    2 2 = None.
Proof. reflexivity. Qed.

Example cyclic_owner :
  read_tree ((0, Cell 0 (node (key32 3) (wide 30) Leaf pair_tree None 2)) :: pair_heap)
    2 2 = None.
Proof. reflexivity. Qed.

Example inconsistent_height :
  read_table ((0, Cell 0 (node (key32 3) (wide 30) Leaf child None 1)) :: pair_heap)
    2 terms_39 = None.
Proof. reflexivity. Qed.

Example changed_coefficient :
  read_table pair_heap 2 [(3,30%Z);(9,91%Z)] = None.
Proof. reflexivity. Qed.

Example wrong_row_count :
  read_tree pair_heap 2 1 = None /\ read_tree pair_heap 2 3 = None.
Proof. split; reflexivity. Qed.

Example hidden_alias :
  let M := (5, Cell 0 (VObj s_table [(s_root,owner_of pair_tree)])) :: pair_heap in
  read_table M 5 terms_39 = Some pair_tree /\
  read_table M 2 terms_39 = Some pair_tree /\
  read_pair false M 6 2 5 terms_39 terms_39 = None.
Proof. repeat split; reflexivity. Qed.

Example bad_source_clock :
  read_pair true pair_heap 4 2 2 terms_39 terms_39 = None.
Proof. reflexivity. Qed.

Example separate_empty_table :
  let M := (5, Cell 0 (VObj s_table [(s_root,VUniq None)])) :: pair_heap in
  read_pair false M 6 5 2 [] terms_39 = Some (Leaf,pair_tree) /\
  read_pair true M 6 5 2 [] terms_39 = None.
Proof. split; reflexivity. Qed.
