(* Execute the referenced destination and the by-value operand through the
   actual definition from kernel/src/linear.cpp, including frame teardown. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelInterface NativeKernelCertificate
  NativeKernelLinearState.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.

Abbreviation subtract_id := ltac:(function_number "kernel/src/linear.cpp" "subtract_wide" 0) (only parsing).

Definition run_subtract refuse p y := kernel refuse subtract_id [RLoc p; RVal (V_wide y)].

Lemma subtract_reference : forall refuse M n p x y M',
  in_kind (KI 128) y = true -> below n M -> fetch M p = Some (V_wide x) ->
  assign false M p (V_wide (convert (KI 128) (x - y))) = Some M' ->
  wp (run_subtract refuse p y)
     (fun s r => s = State M' (S (S n)) /\ r = RVal (VBool (in_kind (KI 128) (x - y))))
     (fun _ _ => False) (State M n).
Proof.
  intros refuse M n p x y M' Y B F A.
  pose proof (fetch_root M n p _ F B) as R.
  apply in_kind_range in Y. cbn [lowest highest] in Y.
  unfold run_subtract. enter. go.
  eapply wp_store; [apply assign_there; [lia | exact A]|].
  go. destruct (in_kind (KI 128) (x - y)); split; reflexivity.
Qed.
(* Both kinds of lvalues used by Builder::subtract. The coefficient uses the
   current generation of the map. The constant belongs to the local copy. *)
Lemma subtract_coefficient : forall refuse M n a g rows k i v x y,
  in_kind (KI 128) y = true -> below n M ->
  lookup a M = Some (Cell g (enc_expression rows k)) ->
  nth_error rows i = Some (v, x) ->
  wp (run_subtract refuse (member (Place a (Some g) [PField F_terms; PRow i]) s_second) y)
    (fun s r =>
       s = State (update a (Cell g (enc_expression
         (set_coefficient i (convert (KI 128) (x - y)) rows) k)) M) (S (S n)) /\
       r = RVal (VBool (in_kind (KI 128) (x - y))))
    (fun _ _ => False) (State M n).
Proof.
  intros refuse M n a g rows k i v x y Y B L N.
  eapply subtract_reference; [exact Y | exact B | |].
  - unfold fetch, member, current. cbn [root version path List.app]. rewrite L.
    cbn [generation contents]. rewrite Nat.eqb_refl.
    cbn [enc_expression path_get step_get field_get Pos.eqb]. unfold enc_terms.
    rewrite nth_error_map, N. reflexivity.
  - unfold assign, member, current. cbn [root version path List.app]. rewrite L.
    cbn [generation contents]. rewrite Nat.eqb_refl.
    cbn [enc_expression path_set step_get field_get Pos.eqb].
    unfold enc_terms at 1. rewrite nth_error_map, N.
    cbn [VPair fst snd step_get step_set field_set field_get Pos.eqb s_first s_second option_map].
    change (enc_terms rows) with (coefficient_rows rows).
    rewrite (list_set_rows _ _ _ _ _ N). reflexivity.
Qed.

Lemma subtract_constant : forall refuse M n a g rows x y,
  in_kind (KI 128) y = true -> below n M ->
  lookup a M = Some (Cell g (enc_expression rows x)) ->
  wp (run_subtract refuse (member (at_cell a) F_constant) y)
    (fun s r =>
       s = State (update a (Cell g (enc_expression rows (convert (KI 128) (x - y)))) M) (S (S n)) /\
       r = RVal (VBool (in_kind (KI 128) (x - y))))
    (fun _ _ => False) (State M n).
Proof.
  intros refuse M n a g rows x y Y B L.
  eapply subtract_reference; [exact Y | exact B | |].
  - eapply fetch_member; [eapply fetch_cell; exact L | reflexivity].
  - unfold assign, member, at_cell. cbn [root]. rewrite L. reflexivity.
Qed.
