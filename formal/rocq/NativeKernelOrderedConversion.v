From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Typing NativeTypeAdmission Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearRanges NativeKernelLinearConstraints NativeKernelLinearTranslation NativeKernelLinearMembers NativeKernelLinearVariable
  NativeKernelLinearStatic NativeKernelLinearWrap NativeKernelLinearSteps.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder.
From CppL Require Import NativeKernelMemberOrder NativeKernelLinearConversion NativeKernelUnboundedOrder NativeKernelConversionOrders
  NativeKernelInfiniteRangeOrder NativeKernelFiniteRangeOrder.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
#[local] Hint Resolve inlined_term_primitive : inlined_functions.
#[local] Opaque min_int max_int.

Section ConversionOrder.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : NativeCxxPlatform.platform) (pick : selection).

Definition ordered_conversion (r : nat) : Prop := forall N n c0 St a i b w s x,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (V_index i) -> apart c0 a -> fits_index i ->
  i < List.length (svars St) -> gives N b (enc_prim OConvert w s [x]) -> apart c0 b -> int_ty_ok w s = true -> term_fits x ->
  member_execution ds L G N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.define_conversion (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St i w s x) St')
    (helper_call conversion_body pick refuse [RLoc (at_cell c0); a; b]).

Lemma conversion_order_from_values : type_of_refines ->
  forall r, beneath (value_at_level ds L G refuse) r -> ordered_conversion r.
Proof using Type.
  intros T r V N n c0 St a i b w s x B C0 BA A Ap Fi Li Bb Abb Ok Fx.
  destruct (machine_pair ds G w x) eqn:Mode.
  - exact (finite_range_conversion ds L G refuse pick T r V
      N n c0 St a i b w s x B C0 BA A Ap Fi Li Bb Abb Ok Fx Mode).
  - exact (infinite_range_conversion ds L G refuse pick T r V
      N n c0 St a i b w s x B C0 BA A Ap Fi Li Bb Abb Ok Fx Mode).
Qed.
End ConversionOrder.
