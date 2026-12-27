(* Check both choices on every reference input, independently of the
   compiler's choice or the default platform. A single observed answer
   in the permitted set does not establish that both orders survive. *)
From Stdlib Require Import List String Bool ZArith FMapPositive.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxPlatform
  NativeCxxOrderBridge NativeCxxSemantics SemanticComparison LanguageProbeProgram.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition at_order (name : string) (code : nat) : runner :=
  fun refuse => kernel (turning (probe_platform refuse) (fun _ => code)) (kernel_named "" name 0).

Definition answers name code a b z :=
  match plain (at_order name code) (Row a b 0 [] []) with
  | Some (CValue v, _) => Z.eqb v z
  | _ => false
  end.

Definition both name side (left right : Z -> Z -> Z) :=
  let xs := map Z.of_nat (seq 0 side) in
  forallb (fun a => forallb (fun b =>
    answers name 0 a b (left a b) && answers name 1 a b (right a b)) xs) xs.

(* The log begins at 1 and receives a hexadecimal digit from each tap. *)
Theorem additive_orders :
  both "probe::additive_operand_order" 3
    (fun a b => ((1 * 16 + 1) * 16 + 2) * 16 + a + b)
    (fun a b => ((1 * 16 + 2) * 16 + 1) * 16 + a + b) = true.
Proof. vm_compute. reflexivity. Qed.

(* Once is already initialized. The read of total observes the value
   just after or just before the second invocation. *)
Theorem named_capture_orders :
  both "probe::captured_by_name" 4
    (fun a b => (a + b) * 256 + (a + b + 1) * 17)
    (fun a b => (a + b) * 256 + (a + b + 1) * 16 + (a + b)) = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions additive_orders.
Print Assumptions named_capture_orders.

(* An effect in an argument is outside the invocation. In contrast,
   an invocation can write before returning a reference or throwing. *)
Module OperatorTests.
Local Open Scope exec_scope.
Definition x := EId "x" [].
Definition bump := EUn UPreInc x.
Definition bad := EBin BAdd bump x.
Definition arg := ECall (EId "f" []) [bump].
Definition local_place := Place 0 None [].
Definition initial_state := State [(0%nat, Cell 0 (VInt (KI 32) 2))] 1.
Definition evaluate_local (e : expr) := eval kernel_names kernel_global kernel_layout never kernel_tables no_call
  (Scope [] "" "" [])
  [("x", BObj (RInt (KI 32)) local_place);
   ("f", BFun (fun _ => ret (RVal (VInt (KI 32) 7))));
   ("ref", BFun (fun _ => _ <- store false local_place (VInt (KI 32) 11) ; ret (RLoc local_place)));
   ("g", BFun (fun _ => _ <- store false local_place (VInt (KI 32) 11) ; raise OtherException))]
  e 100%nat initial_state.

Definition reference_call := ECall (EId "ref" []) [].

Definition log_name := EId "log" [].
Definition input_name := EId "here" [].
Definition tap_call := ECall (EFunction (kernel_named "" "probe::tap" 0)) [log_name; EInt 1 SufNone; input_name].
Definition place_call := ECall (EFunction (kernel_named "" "probe::place" 0)) [log_name; EInt 1 SufNone; input_name].

Definition store_after (z : Z) (n : nat) := State [(0%nat, Cell 0 (VInt (KI 32) z))] n.
Example unsequenced_updates :
  evaluate_local bump = Some (Returned (store_after 3 1) (RLoc local_place)) /\
  evaluate_local bad = Some Undefined /\
  evaluate_local (EBin BAdd arg x) = Some Undefined /\
  calls_only kernel_tables [] (EAssign x x) x = false /\
  calls_only kernel_tables [] (ECall (EId "f" []) [EAssign x x]) x = false.
Proof. vm_compute. repeat split. Qed.
Example call_raises_after_write :
  evaluate_local (EBin BAdd (ECall (EId "g" []) []) x) = Some (Raised (store_after 11 2) OtherException).
Proof. vm_compute. reflexivity. Qed.
Example read_timing :
  evaluate_local (EBin BAdd x reference_call) = Some (Returned (store_after 11 2) (RVal (VInt (KI 32) 22))) /\
  evaluate_local (EBin BAdd reference_call x) = Some (Returned (store_after 11 2) (RVal (VInt (KI 32) 13))).
Proof. vm_compute. split; reflexivity. Qed.
Definition reference_checks :=
  match PositiveMap.find (kernel_named "" "probe::tap" 0) (reference_args kernel_tables) with
  | Some (Some t :: _) =>
      let ctx b := [("log", BObj t local_place); ("here", b)] in
      let fresh := ctx (BObj (RInt (KI 128)) (Place 1 None [])) in
      let same := ctx (BObj (RInt (KI 128)) local_place) in
      let alias := ctx (BRef (RInt (KI 128)) local_place) in
      calls_only kernel_tables fresh tap_call tap_call &&
      negb (calls_only kernel_tables same tap_call tap_call) &&
      negb (calls_only kernel_tables alias tap_call tap_call) &&
      negb (calls_only kernel_tables fresh tap_call place_call) &&
      negb (calls_only kernel_tables [] reference_call reference_call)
  | _ => false
  end.
Example cross_call_aliases : reference_checks = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions unsequenced_updates.
Print Assumptions call_raises_after_write.
Print Assumptions read_timing.
Print Assumptions cross_call_aliases.
End OperatorTests.
