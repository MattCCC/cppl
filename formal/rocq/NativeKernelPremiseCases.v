(* Identify the three outstanding recursive calls in the resolved
   source and exercise the selector on both abrupt and normal paths. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder
  NativeCxxSemantics NativeKernelProgram NativeKernelInterface NativeKernelLogic
  NativeCxxOperandProducts NativeCxxOperandSelection NativeCxxOperandPositions
  NativeKernelPropositions NativeKernelCallSites NativeKernelReturnOrder NativeKernelGuardOrder
  NativeKernelGuardSelection.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition premise_site i args owner child : site :=
  (check_function "check_under" 0,
    [EId "context" []; EId "locals" []; EId "assumptions" []; ECall (EFunction i) args;
     EUn UDeref (EArrow (EId owner []) child); EId "limits" [];
     EBin BAdd (EId "depth" []) (EInt 1 SufNone)]).

Definition induction_inputs := [EId "type" []; EUn UDeref (EId "motive" [])].

Example recursive_premises :
  filter (calling (check_function "check_under" 0)) (sites_in effect_calls) =
    [premise_site (goal_function "induction_base" 0) induction_inputs "induction" "base";
     premise_site (goal_function "induction_step" 0) induction_inputs "induction" "step";
     premise_site (goal_function "existential_premise" 0)
       [EUn UDeref (EId "existential" []); EId "proposition" []] "opening" "consequence"].
Proof. vm_compute. reflexivity. Qed.

Definition name_arg r := Operand Name (NativeCxxMachine.ret r) [].
Definition failed_arg := Operand Action (raise AllocationFailure) [].
Definition bad_arg := Operand Action undefined [].
Definition choose_fifth := pick_position 4 left_to_right.

Example positional_results : forall a b c d e f g k depth s,
  guard_group choose_fifth plain_platform false
    [name_arg a; name_arg b; name_arg c; name_arg d; name_arg e; name_arg f; name_arg g] k depth s =
    k [a; b; c; d; e; f; g] depth s.
Proof. reflexivity. Qed.

Example earlier_throw : forall a k d s,
  let u := name_arg a in
  let us := [u;u;u;failed_arg;bad_arg;u;u] in
  guard_group left_to_right plain_platform false us k d s = Some (Raised s AllocationFailure) /\
  guard_group choose_fifth plain_platform false us k d s = Some Undefined /\
  guard_group choose_fifth plain_platform true us k d s = Some (Raised s AllocationFailure).
Proof.
  intros. split; [reflexivity|]. split; [reflexivity|].
  change (among plain_platform true us k d s = Some (Raised s AllocationFailure)).
  unfold among. cbn [free]. cbv beta. unfold tried. destruct (turn plain_platform (next s)); reflexivity.
Qed.

Example no_hidden_failure : forall M n X,
  ~ argument_contract M n X bad_arg (fun _ => True).
Proof.
  intros M n X Safe. destruct (Safe n (le_n n)) as [o [[d H] Result]].
  specialize (H d (le_n d)). injection H as <-. exact Result.
Qed.
