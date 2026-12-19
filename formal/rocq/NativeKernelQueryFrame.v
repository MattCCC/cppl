(* Substitute just the validation function in the captured checking frame.
   All argument expressions, stack edits and recursive calls stay in place. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelFrameCalls NativeKernelFrameWalks NativeKernelChildDrive NativeKernelBranchOrder NativeKernelEvidenceQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition query_body (E : platform) (pick : selection) (child fp ip : list rv -> exec rv)
    (traversal orders : option selection) :
    (list rv -> exec rv) -> list rv -> exec rv :=
  ltac:(let src := eval lazy beta iota zeta delta [branch_frame branch_body] in
          (branch_frame E pick child fp ip traversal orders) in
        let check := constr:(kernel E (check_function "validate_proposition" 0)) in
        let lifted := eval pattern check in src in
        lazymatch lifted with ?body _ => exact body end).

Definition query_frame E pick child fp ip traversal orders queries :=
  query_body E pick child fp ip traversal orders (validation_target E queries).

Lemma original_query_frame : forall E pick child fp ip traversal orders,
  query_frame E pick child fp ip traversal orders None =
    branch_frame E pick child fp ip traversal orders.
Proof. reflexivity. Qed.

Ltac enter_query_frame :=
  lazymatch goal with
  | |- wp (query_frame ?E ?pick ?child ?fp ?ip ?order ?choices ?queries ?args) ?Q ?X ?s =>
    let term := eval lazy beta iota zeta delta [query_frame query_body branch_group]
      in (query_frame E pick child fp ip order choices queries args) in
    lazymatch term with context [validation_target E queries _] => idtac end;
    lazymatch term with context [branch_evaluation choices _ _ _] => change (wp term Q X s) end
  end.

Ltac query_ih IH ds L H pl pa :=
  lazymatch goal with |- wp (validation_target _ _ [_; _; _; _; RVal (VInt (KU 32) (Z.of_nat ?d + 1)%Z)]) _ _ _ =>
    replace (Z.of_nat d + 1)%Z with (Z.of_nat (S d)) by lia end;
  let X := lazymatch goal with |- wp (validation_target _ _ [_; _; ?b; _; _]) _ _ _ =>
    let v := value_at b in lazymatch v with enc_prop ?X => X | VObj _ [(_, enc_prop_node ?X)] => X end end in
  eapply (invoke_query _ _ IH ds L _ H _ pl pa _ _ _ X); [proof_state_tac | gives_tac | fits_tac | away_tac | lia | |];
  [ let gl := fresh "gl" in let ga := fresh "ga" in let m := fresh "m" in let r := fresh "r" in
    let Lm := fresh "Lm" in let V := fresh "V" in intros gl ga m r Lm V
  | let gl := fresh "gl" in let ga := fresh "ga" in let vl := fresh "vl" in let va := fresh "va" in let m := fresh "m" in
    let x := fresh "x" in let Lm := fresh "Lm" in let V := fresh "V" in intros gl vl ga va m x Lm V ].

Ltac advance_queries IH VIH ds L H pl pa next_case :=
  use_decodes; fgo; try solve [close_disturbed | close_rejected | use_decisions; close_passed | use_decisions; close_undecoded];
  try (first [ progress use_decodes; next_case IH VIH ds L H pl pa |
       lazymatch goal with
       | |- wp (validation_target ?E _ _) _ _ _ => validate_call (VIH E) ds L H pl pa; next_case IH VIH ds L H pl pa
       | |- wp (load (member _ _)) _ _ _ => open_restated; next_case IH VIH ds L H pl pa
       | |- wp (?child _) _ _ _ => is_var child; under_call IH ds L pl pa; next_case IH VIH ds L H pl pa
       end]).
