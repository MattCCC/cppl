(* Copies of Reader::Work and updates of the step counter shared by the
   recursive reader and the product loop. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelReader.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Lemma factors_copy : forall k, every term_fits k -> copying (enc_factors k) = CopyOk.
Proof. intros k H. apply trees_copy, H. Qed.
Definition copying_rows := fix rows (rs : list (value * value)) : copy_result :=
  match rs with
  | [] => CopyOk
  | (a, b) :: rs => match copying a with
      | CopyOk => match copying b with CopyOk => rows rs | r => r end | r => r end end.
Lemma rows_copy : forall w o u v l, every (mono_fits w) l -> copying (VMap o u v (map factor_row l)) = CopyOk.
Proof.
  intros w o u v l H. change (copying_rows (map factor_row l) = CopyOk). induction l as [|[k c] l IH]; [reflexivity|].
  destruct H as [(_ & _ & Tk & _) H]. pose proof (factors_copy k Tk) as C. specialize (IH H).
  change (map factor_row ((k, c) :: l)) with ((enc_factors k, V_wide c) :: map factor_row l).
  cbn [copying_rows]. rewrite C. exact IH.
Qed.
Lemma work_copies : forall w s p, every (mono_fits w) (fst p) -> copying (enc_work w s p) = CopyOk.
Proof.
  intros w s p H. apply copies_object. apply copies_field; [apply int_copies|].
  apply copies_field; [eapply rows_copy; exact H | reflexivity].
Qed.
#[export] Hint Resolve factors_copy rows_copy work_copies : copies.

Lemma readable_work : forall w s p, poly_fits w p -> copying (enc_work w s p) = CopyOk.
Proof. intros w s p [_ [E _]]. exact (work_copies w s p E). Qed.

Ltac settle_updates := repeat first [rewrite update_cons by lia | rewrite update_update | progress (cbn [update]; rewrite ?Nat.eqb_refl)].
Ltac spends Lf :=
  lazymatch goal with |- wp (kernel _ _ [RLoc _; RVal (VInt (KI 32) 1)]) _ _ (State ?N ?m) =>
    eapply wp_mono;
      [eapply (spend_spec _ _ _ _ Lf); [below_tac | cbn [memory]; own_fetch | cbn [memory]; own_fetch | lookup_tac | eassumption | lia | lia]
      | let N2 := fresh "N" in let n2 := fresh "n" in let z3 := fresh "z" in let Z3 := fresh "Z" in let E3 := fresh "E" in let L3 := fresh "L" in
        let ke := fresh "ke" in let se := fresh "se" in let Ke := fresh "Ke" in
        intros [N2 n2] ? [(z3 & Z3 & E3 & L3) [-> | (? & -> & (ke & se & Ke & ->))]]
      | let N2 := fresh "N" in let n2 := fresh "n" in let z3 := fresh "z" in let Z3 := fresh "Z" in let E3 := fresh "E" in let L3 := fresh "L" in
        intros [N2 n2] ? ((z3 & Z3 & E3 & L3) & ?)];
    cbn [memory next] in *; subst; settle_updates end.
