(* The stack operations on a successful path of validate_proposition,
   in traversal order. Each copy reads the binder inside the original
   boxed goal. Falling out of a quantifier restores the outer scope. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Semantics Typing Certificate Checker Linear KernelFuel NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxFrames NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferStart NativeKernelValidationSpace.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Inductive binder_edit :=
| introduce (path : list NativeCxxValue.step)
| close_scope.

Definition binder_path path tag := path ++ [PField F_node; PAlt tag; PField F_binder].
Definition child_path path tag f := path ++ [PField F_node; PAlt tag; PField f; PField F_own; POwn].

Fixpoint traversal P path :=
  match P with
  | PEq _ _ _ | PFalse => []
  | PAll _ Q => introduce (binder_path path 1) :: traversal Q (child_path path 1 F_body) ++ [close_scope]
  | PEx _ Q => introduce (binder_path path 6) :: traversal Q (child_path path 6 F_body) ++ [close_scope]
  | PImp A B => traversal A (child_path path 2 F_premise) ++ traversal B (child_path path 2 F_conclusion)
  | PAnd A B => traversal A (child_path path 3 F_left) ++ traversal B (child_path path 3 F_right)
  | POr A B => traversal A (child_path path 4 F_left) ++ traversal B (child_path path 4 F_right)
  end.

Inductive visits (v : value) : list ty -> nat -> list binder_edit -> list ty -> nat -> Prop :=
| done G cap : visits v G cap [] G cap
| enter_scope T path G cap ops H final :
    path_get path v = Some (enc_ty T) -> ty_fits T ->
    visits v (T :: G) (Nat.max cap (S (length G))) ops H final ->
    visits v G cap (introduce path :: ops) H final
| leave_scope T G cap ops H final :
    visits v G cap ops H final ->
    visits v (T :: G) cap (close_scope :: ops) H final.

Lemma visits_app : forall v G cap xs H mid,
  visits v G cap xs H mid ->
  forall ys K final, visits v H mid ys K final -> visits v G cap (xs ++ ys) K final.
Proof.
  intros v G cap xs H mid X. induction X; intros ys K stop Y; cbn [app].
  - exact Y.
  - eapply enter_scope; eauto.
  - apply leave_scope. eauto.
Qed.

Definition required P G cap := Nat.max cap (length (G : list ty) + binder_peak (native_of_prop P)).

Lemma entering_capacity : forall G T P cap,
  required P (T :: G) (Nat.max cap (S (length G))) =
  Nat.max cap (length G + S (binder_peak (native_of_prop P))).
Proof. unfold required. cbn [length Nat.add]. lia. Qed.

Lemma sibling_capacity : forall G A B cap,
  required B G (required A G cap) =
  Nat.max cap (length G + Nat.max (binder_peak (native_of_prop A)) (binder_peak (native_of_prop B))).
Proof. unfold required. lia. Qed.

Theorem traversal_visits : forall P path v G cap,
  prop_fits P -> path_get path v = Some (enc_of_prop P) ->
  length G <= cap ->
  visits v G cap (traversal P path) G (required P G cap).
Proof.
  induction P as [|T P IH|T P IH|A IA B IB|A IA B IB|A IA B IB|]; intros path v G cap Fit At Size.
  1,7: unfold required; cbn [native_of_prop binder_peak]; rewrite Nat.add_0_r, Nat.max_l by lia; constructor.
  1,2: destruct Fit as [FT FP]; cbn [traversal]; eapply enter_scope with (T := T);
    [unfold binder_path; rewrite path_get_app, At; reflexivity | exact FT |].
  1,2: unfold required at 1; cbn [native_of_prop binder_peak]; rewrite <- (entering_capacity G T P);
    eapply visits_app; [apply IH; [exact FP | unfold child_path; rewrite path_get_app, At; reflexivity | cbn; lia]
                       | apply leave_scope; constructor].
  all: destruct Fit as [FA FB]; cbn [traversal]; unfold required at 1; cbn [native_of_prop binder_peak];
       rewrite <- sibling_capacity; eapply visits_app;
       [apply IA; [exact FA | unfold child_path; rewrite path_get_app, At; reflexivity | exact Size]
       |apply IB; [exact FB | unfold child_path; rewrite path_get_app, At; reflexivity | unfold required; lia]].
Qed.

Corollary whole_traversal : forall P, prop_fits P ->
  visits (enc_of_prop P) [] 0 (traversal P []) [] (binder_peak (native_of_prop P)).
Proof. intros P Fit. exact (traversal_visits P [] _ [] 0 Fit eq_refl (le_n _)). Qed.
