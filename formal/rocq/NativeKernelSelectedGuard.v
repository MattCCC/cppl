(* The literal at the public call boundary is converted by the actual
   parameter binder. Substitution of an ordered guard applies only to
   the top-level check_under call of check. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes NativeKernelUnder NativeKernelValidation
  NativeKernelRefutes NativeKernelContextAgreement KernelEntry NativeObligations NativeKernelSoundness
  NativeCxxPlatform NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts
  NativeKernelAcceptance.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.


Definition with_guard E (guard : rv -> rv -> rv -> rv -> rv -> rv -> rv -> exec rv)
    (i : positive) (args : list rv) : exec rv :=
  if Pos.eqb i (check_function "check_under" 0) then
    match args with
    | [a; b; c; d; e; f; g] => guard a b c d e f g
    | _ => undefined
    end
  else kernel E i args.

Definition selected_entry pick E args :=
  kernel_body E (with_guard E (reordered_guard pick E)) entry_point args.

Lemma selected_zero : forall pick E a b c d e f,
  reordered_guard pick E (RLoc a) (RLoc b) (RLoc c) (RLoc d) (RLoc e) (RLoc f) (RVal (VInt (KI 32) 0)) =
  reordered_guard pick E (RLoc a) (RLoc b) (RLoc c) (RLoc d) (RLoc e) (RLoc f) (RVal (VInt (KU 32) (Z.of_nat 0))).
Proof.
  intros. unfold reordered_guard, execution_of_guard. cbv beta. reflexivity.
Qed.

Lemma invoke_guard : forall pick E e, guard_case pick E e ->
  forall ds L a l h q k d P N n (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  proof_state ds L [] [] (RLoc a) (RLoc d) l h N n ->
  fetch N q = Some (enc_of_prop P) -> prop_fits P -> away (RLoc q) l h ->
  fetch N k = Some (enc_evid e) -> fits_evid e -> away (RLoc k) l h ->
  (forall gl ga m r, n <= m -> checked_under ds L [] [] P e r ->
     Q (State (update l (Cell gl (locals_value [])) (update h (Cell ga (premises_value [])) N)) m) r) ->
  (forall gl vl ga va m x, n <= m -> substitution_fails x ->
     X (State (update l (Cell gl vl) (update h (Cell ga va) N)) m) x) ->
  wp (reordered_guard pick E (RLoc a) (RLoc (at_cell l)) (RLoc (at_cell h)) (RLoc q) (RLoc k) (RLoc d)
        (RVal (VInt (KI 32) 0))) Q X (State N n).
Proof.
  intros pick E e V ds L a l h q k d P N n Q X S Gb Fb Ab Gc Fc Ac KQ KE.
  rewrite selected_zero. eapply wp_mono;
    [exact (V ds L [] [] (RLoc a) l h (RLoc q) (RLoc k) (RLoc d) 0 P N n S Gb Fb Ab Gc Fc Ac ltac:(cbn; lia)) | |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. auto.
Qed.
