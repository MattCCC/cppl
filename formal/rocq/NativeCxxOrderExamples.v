(* The text requests share the running counter, so different orders may
   fail at different requests. A write followed by a read shows why the
   store condition cannot simply be dropped. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Text.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable platform : NativeCxxPlatform.platform.
Variable T : tables.
Variable call : positive -> list rv -> exec rv.
Variables (sc : scope) (env : environment).

Definition literal s := argument_role N global layout platform T call sc env (EStr s).
Definition literal_result s (r : rv) := r = RVal (VStr s).

Lemma literal_contract : forall M n s, argument_contract M n only_allocation (literal s) (literal_result s).
Proof.
  intros M n s m _. unfold argument_contract, pure, literal, argument_role.
  cbn [operand_of act eval]. apply wp_chain, wp_acquire.
  - apply wp_ret. split; [reflexivity|]. split; [apply Nat.le_succ_diag_r|reflexivity].
  - intros e H. split; [reflexivity|]. split; [apply Nat.le_succ_diag_r|exact H].
Qed.

Theorem text_arguments : forall M n x y,
  let us := [literal x; literal y] in
  let values := [RVal (VStr x); RVal (VStr y)] in
  let Q := returns M n (eq values) in
  let E := returns M n only_allocation in
  wp (operands platform false us (@ret (list rv))) Q E (State M n) /\
  all_orders us (@ret (list rv)) Q E (State M n).
Proof.
  intros M n x y us values Q E.
  eapply (argument_orders _ _ _ _ _ _ only_allocation [literal_result x; literal_result y]).
  - constructor; [apply literal_contract|]. constructor; [apply literal_contract|constructor].
  - reflexivity.
  - intros j rs Le R. inversion R as [|p a ps rest First Next]; subst.
    inversion Next as [|q b qs tail Second Last]; subst. inversion Last; subst.
    apply wp_ret. split; [reflexivity|]. split; [exact Le|].
    unfold literal_result in *. now subst.
  - intros j e Le H. exact (conj eq_refl (conj Le H)).
Qed.
End Text.

Section Mutation.
Definition write_bit := Operand Action
  (chain (store false (at_cell 0) (VBool true)) (fun _ => ret (RVal VUnit))) [].
Definition read_bit := Operand Action
  (chain (load (at_cell 0)) (fun v => ret (RVal v))) [].
Definition bit_state b := State [(0, Cell 0 (VBool b))] 1.

Example reordered_write :
  exists run, arranged (list rv) [write_bit; read_bit] [read_bit; write_bit] run /\
    forall d,
      in_turn false [write_bit; read_bit] (@ret (list rv)) d (bit_state false) =
        Some (Returned (bit_state true) [RVal VUnit; RVal (VBool true)]) /\
      run (@ret (list rv)) d (bit_state false) =
        Some (Returned (bit_state true) [RVal VUnit; RVal (VBool false)]).
Proof.
  eexists. split.
  - exact (choose_argument (list rv) [write_bit] read_bit [] [write_bit] _ (source_order _ [write_bit])).
  - intros d. split; reflexivity.
Qed.

Example write_excluded : forall d, ~ inspection d (bit_state false) write_bit.
Proof. intros d [[r H]|H]; discriminate. Qed.
End Mutation.
