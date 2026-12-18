(* Stop at a child invocation and apply its contract to the argument
   tuple obtained from the selected order. The existing checker logic
   continues to handle stack updates and the restored frame. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame NativeKernelChildCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Ltac child_ih IH ds L pl pa :=
  lazymatch goal with |- wp (_ [_; _; _; _; _; _; RVal (VInt (KU 32) (Z.of_nat ?d + 1)%Z)]) _ _ _ =>
    replace (Z.of_nat d + 1)%Z with (Z.of_nat (S d)) by lia end;
  lazymatch goal with |- wp _ _ _ (State ?N ?k) => let B := fresh "B" in assert (B : below k N) by below_tac end;
  lazymatch goal with |- wp (_ [_; _; _; ?b; ?c; _; _]) _ _ _ =>
    let X := value_at b in let X := prop_of_value X in let Y := value_at c in let Y := evid_of_value Y in
    eapply (invoke_child _ _ IH ds L _ _ _ pl pa _ _ _ _ X Y) end; [cbn [native_evid_size] in *; lia | proof_state_tac | gives_tac | first [fits_tac | prop_fits_tac] | away_tac | gives_tac | fits_tac | away_tac | lia | |];
  [ let gl := fresh "gl" in let ga := fresh "ga" in let m := fresh "m" in let r := fresh "r" in
    let Lm := fresh "Lm" in let V := fresh "V" in intros gl ga m r Lm V
  | let gl := fresh "gl" in let ga := fresh "ga" in let vl := fresh "vl" in let va := fresh "va" in let m := fresh "m" in
    let x := fresh "x" in let Lm := fresh "Lm" in let V := fresh "V" in intros gl vl ga va m x Lm V ].

Ltac advance_frame IH VIH ds L H pl pa next_case :=
  use_decodes; fgo; try solve [close_disturbed | close_rejected | use_decisions; close_passed | use_decisions; close_undecoded];
  try (first [ progress use_decodes; next_case IH VIH ds L H pl pa |
       let validate := constr:(check_function "validate_proposition" 0) in
       lazymatch goal with
       | |- wp (kernel ?r validate _) _ _ _ => validate_call (VIH r) ds L H pl pa; next_case IH VIH ds L H pl pa
       | |- wp (load (member _ _)) _ _ _ => open_restated; next_case IH VIH ds L H pl pa
       | |- wp (?child _) _ _ _ => is_var child; under_call IH ds L pl pa; next_case IH VIH ds L H pl pa
       end]).
