(* An adversarial continuation. The innermost hypothesis is False.
   After leaving the implication and quantifier, Hypothesis(0) must
   not be able to refer to that premise, even with its old array live. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferContext NativeKernelFrameBufferCheck
  NativeKernelEvidence NativeKernelPropositions.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Definition scope_limits := Limits 64 16 16 16 16 16.
Definition scope_input : heap :=
  [(0, Cell 0 (locals_value [u1])); (1, Cell 0 (premises_value [(PFalse, 1)]));
   (2, Cell 0 (enc_context [] (Some 0))); (3, Cell 0 (enc_limits scope_limits));
   (4, Cell 0 (enc_of_prop PFalse)); (5, Cell 0 (enc_evid (NEHyp 0)))].
Definition arg (i : nat) := RLoc (at_cell i).

Lemma scope_state :
  proof_state [] scope_limits [u1] [(PFalse, 1)] (arg 2) (arg 3) 0 1 scope_input 6.
Proof.
  split.
  - unfold scope_input. repeat (apply below_cons; [|lia]). apply below_nil.
  - split.
    + split; [split; [unfold fits_size; cbn; lia|constructor]|]. now exists (Some 0).
    + split; [split; [unfold limits_fit, fits_index, fits_word; cbn; repeat split; lia|reflexivity]|].
      split; [cbn; lia|]. split; [discriminate|]. split; [now exists 0|]. split; [now exists 0|].
      cbn [every ty_fits u1 premise_fits fst prop_fits snd away arg root at_cell].
      unfold fits_size, fits_width. cbn. repeat split; lia.
Qed.

Lemma one_slot : forall E t, fits_storage E t 1.
Proof.
  intros E t. unfold fits_storage. change (Z.of_nat 1) with 1%Z. rewrite Z.mul_1_l. apply object_bounded.
Qed.

Lemma no_hypothesis : forall ds L G P k r,
  checked_under ds L G [] P (NEHyp k) r -> refused r.
Proof.
  intros ds L G P k r [[_ [ev [Eq [l Ok]]]]|Reject]; [|exact Reject].
  cbn [evid_of_native] in Eq. injection Eq as <-. specialize (Ok l (Nat.le_refl l)).
  destruct k; discriminate.
Qed.

Theorem retired_hypothesis : forall E,
  wp (run_edits (source_call E) (close_scopes 0 1))
    (fun s _ => exists events, chronological 4 (next s) events /\
      let f := prefix_schedule 6 events in
      wp (chain (run_edits (checker_call E f) (close_scopes 0 1))
           (fun _ => next_check (scheduled E f) (arg 2) 0 1 (arg 4) (arg 5) (arg 3) 0))
        (fun _ r => refused r)
        (fun _ d => substitution_fails d) (State scope_input 6))
    (fun _ _ => False) (State (stack_heap [u1] [(PFalse, 1)]) 4).
Proof.
  intros E.
  eapply wp_mono; [exact (pop_then_check E [] scope_limits u1 [] (PFalse, 1) [] (arg 2) (arg 3)
    0 1 scope_input 6 (arg 4) (arg 5) 0 PFalse (NEHyp 0) scope_state
    (one_slot _ _) (one_slot _ _) eq_refl I ltac:(split; discriminate)
    eq_refl ltac:(cbn [fits_evid]; unfold fits_index; lia) ltac:(split; discriminate)
    ltac:(lia))| |intros ? ? []].
  intros s _ [es [cl [ca [Time Run]]]]. exists es. split; [exact Time|].
  apply wp_chain. eapply wp_mono; [exact Run| |intros ? ? []].
  intros u _ [_ [_ [_ Check]]]. eapply wp_mono; [exact Check| |].
  - intros t r [_ [_ Result]]. eapply no_hypothesis; exact Result.
  - intros t d [_ [_ Failure]]. exact Failure.
Qed.
