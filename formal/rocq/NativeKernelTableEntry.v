(* The literal in the captured entry is signed. Both arithmetic
   branches bind the converted depth in their parameter cell. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes NativeKernelUnder NativeKernelValidation
  NativeKernelRefutes NativeKernelContextAgreement KernelEntry NativeObligations NativeKernelSoundness
  NativeCxxPlatform NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelAcceptance NativeKernelSelectedGuard NativeKernelOrderedEntry
  NativeKernelRecursiveFrame NativeKernelChildCases NativeKernelSelectedRows NativeKernelTableFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Lemma table_zero : forall E pick tables a b c d e f,
  table_guard E pick tables (RLoc a) (RLoc b) (RLoc c) (RLoc d) (RLoc e) (RLoc f)
    (RVal (VInt (KI 32) 0)) =
  table_guard E pick tables (RLoc a) (RLoc b) (RLoc c) (RLoc d) (RLoc e) (RLoc f)
    (RVal (VInt (KU 32) (Z.of_nat 0))).
Proof.
  intros. unfold table_guard, frame_with_tables. cbv beta. reflexivity.
Qed.

Lemma table_at_zero : forall E pick tables e, frame_case (table_frame E pick tables) e ->
  at_zero (table_guard E pick tables) e.
Proof.
  intros E pick tables e V ds L a l p q k d P N n Q X S Gb Fb Ab Gc Fc Ac KQ KE.
  rewrite table_zero. eapply wp_mono;
    [exact (V ds L [] [] (RLoc a) l p (RLoc q) (RLoc k) (RLoc d) 0 P N n S Gb Fb Ab Gc Fc Ac ltac:(cbn; lia)) | |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. auto.
Qed.
