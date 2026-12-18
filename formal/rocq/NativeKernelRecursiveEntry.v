(* Bind the public depth literal before entering any nonempty tree
   of reordered checker frames. The measure on evidence controls only
   the proof of termination. It is separate from the C++ depth limit. *)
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
  NativeKernelRecursiveFrame NativeKernelChildCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.



Definition recursive_guard E pick height a b c d e f g :=
  check_frames E pick height [a; b; c; d; e; f; g].

Lemma guard_zero : forall E pick h a b c d e f,
  recursive_guard E pick (S h) (RLoc a) (RLoc b) (RLoc c) (RLoc d) (RLoc e) (RLoc f)
    (RVal (VInt (KI 32) 0)) =
  recursive_guard E pick (S h) (RLoc a) (RLoc b) (RLoc c) (RLoc d) (RLoc e) (RLoc f)
    (RVal (VInt (KU 32) (Z.of_nat 0))).
Proof.
  intros. cbn [recursive_guard check_frames check_frame].
  unfold recursive_frame. cbv beta. reflexivity.
Qed.

Lemma root_frame : forall E pick h e, frame_case (check_frames E pick (S h)) e ->
  at_zero (recursive_guard E pick (S h)) e.
Proof.
  intros E pick h e V ds L a l p q k d P N n Q X S Gb Fb Ab Gc Fc Ac KQ KE.
  rewrite guard_zero. eapply wp_mono;
    [exact (V ds L [] [] (RLoc a) l p (RLoc q) (RLoc k) (RLoc d) 0 P N n S Gb Fb Ab Gc Fc Ac ltac:(cbn; lia)) | |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. auto.
Qed.

Definition recursive_entry E pick height args :=
  kernel_body E (with_guard E (recursive_guard E pick height)) entry_point args.

Theorem frames_replayable : type_of_refines -> describe_kind_refines ->
  forall E pick h a b c d ds revision P e L M n,
  child_cases (check_frames E pick (S h)) (S h) -> native_evid_size e <= h ->
  below n M -> context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  pure (recursive_entry E pick (S h) [a; b; c; d]) M n (replayable ds revision L P e) only_allocation.
Proof.
  intros TypeOf Describe E pick h a b c d ds rev P e L M n Frames Enough.
  exact (entry_replayable TypeOf Describe (recursive_guard E pick (S h)) E a b c d ds rev P e L M n
    (root_frame E pick h e (Frames e ltac:(lia)))).
Qed.
