(* The functions of ordered_table.hpp as sequences of operations.

   NativeUnrTableSource.member_body turns the parsed tree of a function into a
   program of the table machine each time the function is entered: it looks
   the function up, resolves names and types and decides value categories.
   All of that is decided by the text alone. Here it is computed once for each
   function of the header in the kernel, leaving the program the function runs
   with only the operations of `ops` unopened, and the result is proved equal
   to what `member_body` gives (`code_*_eq`, by computation from
   NativeKernelProgram.kernel_functions, that is from the captured bytes of
   ordered_table.hpp) and to be what a call of the function runs on
   `kernel_table` (`enters_*`). No program here is written by hand.

   Place under the M7 theorem: the contracts of the table are proved by
   stepping these programs, so that their statements are about the text the
   kernel is built from.

   A function with a parameter pack has one program for every number of
   arguments: the pack is the list `rest`. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeKernelProgram
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary NativeUnrTableSource.
Import ListNotations.
Local Open Scope string_scope.

(* Everything is computed but the operations of a running function, the types
   of the instance and the choice of a rule that depends on a value. `local`
   stays closed so that its test of the value is not copied into every
   continuation. *)
Ltac norm x := let y := eval lazy -[o_into o_element o_obtain o_initialize o_truth o_combine o_unary o_compound
  o_assign o_cast o_arm o_order o_node o_fresh o_blank member_spot declared arm_rule_of arm_copy_of local
  same_class i_key i_value splice field_get] in x in exact y.
Local Ltac same := intros; lazy -[o_into o_element o_obtain o_initialize o_truth o_combine o_unary o_compound
  o_assign o_cast o_arm o_order o_node o_fresh o_blank member_spot declared arm_rule_of arm_copy_of local
  same_class i_key i_value splice field_get]; reflexivity.

Local Abbreviation body := (member_body kernel_names kernel_functions).

(* Node(Node* p, K&& key, Args&&... args). *)
Definition code_107 := ltac:(norm (fun batch T o p key rest => body (fun _ _ => o) batch T 107 (p :: key :: rest))).
(* height, refresh, balance, rotate_left, rotate_right, rebalance: static. *)
Definition code_108 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 108 [HLoc l])).
Definition code_109 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 109 [HLoc l])).
Definition code_110 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 110 [HLoc l])).
Definition code_111 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 111 [HLoc l])).
Definition code_112 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 112 [HLoc l])).
Definition code_113 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 113 [HLoc l])).
(* first, successor: static. *)
Definition code_114 := ltac:(norm (fun batch T o n => body (fun _ _ => o) batch T 114 [n])).
Definition code_115 := ltac:(norm (fun batch T o n => body (fun _ _ => o) batch T 115 [n])).
(* clone(const Owner& source, Node* parent), insert(Owner& root, Node* parent, K&& key, Args&&... args),
   detach_first(Owner& root), remove(Owner& root, const Key& key): static. *)
Definition code_116 := ltac:(norm (fun batch T o l p => body (fun _ _ => o) batch T 116 [HLoc l; p])).
Definition code_117 := ltac:(norm (fun batch T o l p key rest =>
  body (fun _ _ => o) batch T 117 (HLoc l :: p :: key :: rest))).
Definition code_118 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 118 [HLoc l])).
Definition code_119 := ltac:(norm (fun batch T o l k => body (fun _ _ => o) batch T 119 [HLoc l; HLoc k])).
(* const_iterator: constructor from a node, default constructor, *, ->, ++, ==. *)
Definition code_121 := ltac:(norm (fun batch T o n => body (fun _ _ => o) batch T 121 [n])).
Definition code_122 := ltac:(norm (fun batch T o => body (fun _ _ => o) batch T 122 [])).
Definition code_123 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 123 [HLoc l])).
Definition code_124 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 124 [HLoc l])).
Definition code_125 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 125 [HLoc l])).
Definition code_126 := ltac:(norm (fun batch T o a b => body (fun _ _ => o) batch T 126 [a; b])).
(* OrderedTable() = default; OrderedTable(const OrderedTable&). *)
Definition code_127 := ltac:(norm (fun batch T o => body (fun _ _ => o) batch T 127 [])).
Definition code_128 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 128 [HLoc l])).
(* empty, begin, end, find, try_emplace, emplace, operator[], erase. *)
Definition code_132 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 132 [HLoc l])).
Definition code_133 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 133 [HLoc l])).
Definition code_134 := ltac:(norm (fun batch T o l => body (fun _ _ => o) batch T 134 [HLoc l])).
Definition code_135 := ltac:(norm (fun batch T o l k => body (fun _ _ => o) batch T 135 [HLoc l; HLoc k])).
Definition code_136 := ltac:(norm (fun batch T o l key rest =>
  body (fun _ _ => o) batch T 136 (HLoc l :: key :: rest))).
Definition code_137 := ltac:(norm (fun batch T o l key v => body (fun _ _ => o) batch T 137 [HLoc l; key; v])).
Definition code_138 := ltac:(norm (fun batch T o l k => body (fun _ _ => o) batch T 138 [HLoc l; HLoc k])).
Definition code_139 := ltac:(norm (fun batch T o l k => body (fun _ _ => o) batch T 139 [HLoc l; HLoc k])).

Section Equal.
Variable O : bool -> instance -> ops.
Variable batch : bool.
Variable T : instance.
Local Abbreviation run := (member_body kernel_names kernel_functions O batch T).
Local Abbreviation o := (O batch T).
Lemma code_107_eq : forall p key rest, run 107 (p :: key :: rest) = code_107 batch T o p key rest. Proof. same. Qed.
Lemma code_108_eq : forall l, run 108 [HLoc l] = code_108 batch T o l. Proof. same. Qed.
Lemma code_109_eq : forall l, run 109 [HLoc l] = code_109 batch T o l. Proof. same. Qed.
Lemma code_110_eq : forall l, run 110 [HLoc l] = code_110 batch T o l. Proof. same. Qed.
Lemma code_111_eq : forall l, run 111 [HLoc l] = code_111 batch T o l. Proof. same. Qed.
Lemma code_112_eq : forall l, run 112 [HLoc l] = code_112 batch T o l. Proof. same. Qed.
Lemma code_113_eq : forall l, run 113 [HLoc l] = code_113 batch T o l. Proof. same. Qed.
Lemma code_114_eq : forall n, run 114 [n] = code_114 batch T o n. Proof. same. Qed.
Lemma code_115_eq : forall n, run 115 [n] = code_115 batch T o n. Proof. same. Qed.
Lemma code_116_eq : forall l p, run 116 [HLoc l; p] = code_116 batch T o l p. Proof. same. Qed.
Lemma code_117_eq : forall l p key rest, run 117 (HLoc l :: p :: key :: rest) = code_117 batch T o l p key rest.
Proof. same. Qed.
Lemma code_118_eq : forall l, run 118 [HLoc l] = code_118 batch T o l. Proof. same. Qed.
Lemma code_119_eq : forall l k, run 119 [HLoc l; HLoc k] = code_119 batch T o l k. Proof. same. Qed.
Lemma code_121_eq : forall n, run 121 [n] = code_121 batch T o n. Proof. same. Qed.
Lemma code_122_eq : run 122 [] = code_122 batch T o. Proof. same. Qed.
Lemma code_123_eq : forall l, run 123 [HLoc l] = code_123 batch T o l. Proof. same. Qed.
Lemma code_124_eq : forall l, run 124 [HLoc l] = code_124 batch T o l. Proof. same. Qed.
Lemma code_125_eq : forall l, run 125 [HLoc l] = code_125 batch T o l. Proof. same. Qed.
Lemma code_126_eq : forall a b, run 126 [a; b] = code_126 batch T o a b. Proof. same. Qed.
Lemma code_127_eq : run 127 [] = code_127 batch T o. Proof. same. Qed.
Lemma code_128_eq : forall l, run 128 [HLoc l] = code_128 batch T o l. Proof. same. Qed.
Lemma code_132_eq : forall l, run 132 [HLoc l] = code_132 batch T o l. Proof. same. Qed.
Lemma code_133_eq : forall l, run 133 [HLoc l] = code_133 batch T o l. Proof. same. Qed.
Lemma code_134_eq : forall l, run 134 [HLoc l] = code_134 batch T o l. Proof. same. Qed.
Lemma code_135_eq : forall l k, run 135 [HLoc l; HLoc k] = code_135 batch T o l k. Proof. same. Qed.
Lemma code_136_eq : forall l key rest, run 136 (HLoc l :: key :: rest) = code_136 batch T o l key rest.
Proof. same. Qed.
Lemma code_137_eq : forall l key v, run 137 [HLoc l; key; v] = code_137 batch T o l key v. Proof. same. Qed.
Lemma code_138_eq : forall l k, run 138 [HLoc l; HLoc k] = code_138 batch T o l k. Proof. same. Qed.
Lemma code_139_eq : forall l k, run 139 [HLoc l; HLoc k] = code_139 batch T o l k. Proof. same. Qed.
End Equal.

(* What a call of a function runs: its program, which ends the frame of the
   caller with the result. *)
Local Ltac enters L := intros; unfold kernel_table, entered; rewrite L; reflexivity.
Lemma enters_107 : forall b T p key rest,
  kernel_table b T 107 (p :: key :: rest) = code_107 b T (kernel_ops b T) p key rest TReturn.
Proof. enters code_107_eq. Qed.
Lemma enters_108 : forall b T l, kernel_table b T 108 [HLoc l] = code_108 b T (kernel_ops b T) l TReturn.
Proof. enters code_108_eq. Qed.
Lemma enters_109 : forall b T l, kernel_table b T 109 [HLoc l] = code_109 b T (kernel_ops b T) l TReturn.
Proof. enters code_109_eq. Qed.
Lemma enters_110 : forall b T l, kernel_table b T 110 [HLoc l] = code_110 b T (kernel_ops b T) l TReturn.
Proof. enters code_110_eq. Qed.
Lemma enters_111 : forall b T l, kernel_table b T 111 [HLoc l] = code_111 b T (kernel_ops b T) l TReturn.
Proof. enters code_111_eq. Qed.
Lemma enters_112 : forall b T l, kernel_table b T 112 [HLoc l] = code_112 b T (kernel_ops b T) l TReturn.
Proof. enters code_112_eq. Qed.
Lemma enters_113 : forall b T l, kernel_table b T 113 [HLoc l] = code_113 b T (kernel_ops b T) l TReturn.
Proof. enters code_113_eq. Qed.
Lemma enters_114 : forall b T n, kernel_table b T 114 [n] = code_114 b T (kernel_ops b T) n TReturn.
Proof. enters code_114_eq. Qed.
Lemma enters_115 : forall b T n, kernel_table b T 115 [n] = code_115 b T (kernel_ops b T) n TReturn.
Proof. enters code_115_eq. Qed.
Lemma enters_116 : forall b T l p, kernel_table b T 116 [HLoc l; p] = code_116 b T (kernel_ops b T) l p TReturn.
Proof. enters code_116_eq. Qed.
Lemma enters_117 : forall b T l p key rest,
  kernel_table b T 117 (HLoc l :: p :: key :: rest) = code_117 b T (kernel_ops b T) l p key rest TReturn.
Proof. enters code_117_eq. Qed.
Lemma enters_118 : forall b T l, kernel_table b T 118 [HLoc l] = code_118 b T (kernel_ops b T) l TReturn.
Proof. enters code_118_eq. Qed.
Lemma enters_119 : forall b T l k, kernel_table b T 119 [HLoc l; HLoc k] = code_119 b T (kernel_ops b T) l k TReturn.
Proof. enters code_119_eq. Qed.
Lemma enters_121 : forall b T n, kernel_table b T 121 [n] = code_121 b T (kernel_ops b T) n TReturn.
Proof. enters code_121_eq. Qed.
Lemma enters_122 : forall b T, kernel_table b T 122 [] = code_122 b T (kernel_ops b T) TReturn.
Proof. enters code_122_eq. Qed.
Lemma enters_123 : forall b T l, kernel_table b T 123 [HLoc l] = code_123 b T (kernel_ops b T) l TReturn.
Proof. enters code_123_eq. Qed.
Lemma enters_124 : forall b T l, kernel_table b T 124 [HLoc l] = code_124 b T (kernel_ops b T) l TReturn.
Proof. enters code_124_eq. Qed.
Lemma enters_125 : forall b T l, kernel_table b T 125 [HLoc l] = code_125 b T (kernel_ops b T) l TReturn.
Proof. enters code_125_eq. Qed.
Lemma enters_126 : forall b T x y, kernel_table b T 126 [x; y] = code_126 b T (kernel_ops b T) x y TReturn.
Proof. enters code_126_eq. Qed.
Lemma enters_127 : forall b T, kernel_table b T 127 [] = code_127 b T (kernel_ops b T) TReturn.
Proof. enters code_127_eq. Qed.
Lemma enters_128 : forall b T l, kernel_table b T 128 [HLoc l] = code_128 b T (kernel_ops b T) l TReturn.
Proof. enters code_128_eq. Qed.
Lemma enters_132 : forall b T l, kernel_table b T 132 [HLoc l] = code_132 b T (kernel_ops b T) l TReturn.
Proof. enters code_132_eq. Qed.
Lemma enters_133 : forall b T l, kernel_table b T 133 [HLoc l] = code_133 b T (kernel_ops b T) l TReturn.
Proof. enters code_133_eq. Qed.
Lemma enters_134 : forall b T l, kernel_table b T 134 [HLoc l] = code_134 b T (kernel_ops b T) l TReturn.
Proof. enters code_134_eq. Qed.
Lemma enters_135 : forall b T l k, kernel_table b T 135 [HLoc l; HLoc k] = code_135 b T (kernel_ops b T) l k TReturn.
Proof. enters code_135_eq. Qed.
Lemma enters_136 : forall b T l key rest,
  kernel_table b T 136 (HLoc l :: key :: rest) = code_136 b T (kernel_ops b T) l key rest TReturn.
Proof. enters code_136_eq. Qed.
Lemma enters_137 : forall b T l key v, kernel_table b T 137 [HLoc l; key; v] = code_137 b T (kernel_ops b T) l key v TReturn.
Proof. enters code_137_eq. Qed.
Lemma enters_138 : forall b T l k, kernel_table b T 138 [HLoc l; HLoc k] = code_138 b T (kernel_ops b T) l k TReturn.
Proof. enters code_138_eq. Qed.
Lemma enters_139 : forall b T l k, kernel_table b T 139 [HLoc l; HLoc k] = code_139 b T (kernel_ops b T) l k TReturn.
Proof. enters code_139_eq. Qed.

(* The inventory, by computation: the header has the thirty-five functions
   below. Six have no program here. `valid` (120), `tree_height` (140) and
   `invariant` (141) serve the tests of the header. The move constructor
   (129) and the two assignments (130, 131) are what a move or an assignment
   of a value that holds a table is in the text; on this machine it is that
   of the value (NativeUnrTableLibrary.vacated, copy). *)
Lemma kernel_members_listed : map fst kernel_members =
  [107; 108; 109; 110; 111; 112; 113; 114; 115; 116; 117; 118; 119; 120; 121; 122; 123; 124; 125; 126; 127; 128;
   129; 130; 131; 132; 133; 134; 135; 136; 137; 138; 139; 140; 141]%positive.
Proof. vm_compute. reflexivity. Qed.
