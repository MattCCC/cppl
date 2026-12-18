(* A recursive invocation has a smaller evidence tree. The child
   contract is independent of the order selected in its parent. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition frame_case (check : list rv -> exec rv) (e : native_evid) : Prop :=
  forall ds L G H pc pl pa b c pd depth P N n,
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_of_prop P) -> prop_fits P -> away b pl pa ->
  gives N c (enc_evid e) -> fits_evid e -> away c pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  wp (check
        [pc; RLoc (at_cell pl); RLoc (at_cell pa); b; c; pd; RVal (VInt (KU 32) (Z.of_nat depth))])
    (framed_post N n pl pa (locals_value G) (premises_value H) (checked_under ds L G H P e))
    (disturbed_post N n pl pa substitution_fails) (State N n).

Definition child_cases check j :=
  forall e, native_evid_size e < j -> frame_case check e.

Lemma invoke_child : forall check j, child_cases check j ->
  forall ds L G H pc pl pa b c pd depth P e N n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  native_evid_size e < j ->
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_of_prop P) -> prop_fits P -> away b pl pa ->
  gives N c (enc_evid e) -> fits_evid e -> away c pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  (forall gl ga m r, n <= m -> checked_under ds L G H P e r ->
     Q (State (update pl (Cell gl (locals_value G)) (update pa (Cell ga (premises_value H)) N)) m) r) ->
  (forall gl vl ga va m x, n <= m -> substitution_fails x ->
     E (State (update pl (Cell gl vl) (update pa (Cell ga va) N)) m) x) ->
  wp (check
        [pc; RLoc (at_cell pl); RLoc (at_cell pa); b; c; pd; RVal (VInt (KU 32) (Z.of_nat depth))]) Q E (State N n).
Proof.
  intros check j V ds L G H pc pl pa b c pd depth P e N n Q E Z S Gb Fb Ab Gc Fc Ac D KQ KE.
  eapply wp_mono; [exact (V e Z ds L G H pc pl pa b c pd depth P N n S Gb Fb Ab Gc Fc Ac D) | |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. auto.
Qed.

Ltac enter_frame :=
  lazymatch goal with
  | |- wp (check_frame ?E ?pick ?child ?args) ?Q ?X ?s =>
    let term := eval lazy beta iota zeta delta [check_frame recursive_frame]
      in (check_frame E pick child args) in
    lazymatch term with context [selected pick _ _] =>
      lazymatch term with context [child _] => change (wp term Q X s) end
    end
  end.
