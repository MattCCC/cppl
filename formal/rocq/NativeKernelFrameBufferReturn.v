(* On a normal return from check_under the checker may have changed both
   generations. Pop the binders in reverse order. The arrays keep the
   capacities obtained by the nested pushes. No pop asks for storage. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition stacks_at E s u pl pa G H cl ca :=
  together E s u (stacks pl pa G H cl ca).

Lemma retag_stacks : forall E s V m t pl pa G H cl ca,
  stacks_at E s (State V m) pl pa G H cl ca ->
  framed V pl pa (locals_value G) (premises_value H) t ->
  stacks_at E s t pl pa G H cl ca.
Proof.
  intros E s V m t pl pa G H cl ca [Rep Sep] [gl [ga Same]].
  pose proof (Rep 0 (Buffer pl binders (types_of G) cl) eq_refl) as [FL [HL [i L]]].
  pose proof (Rep 2 (Buffer pa hypotheses (assumptions_of H) ca) eq_refl) as [FA [HA [j A]]].
  assert (Ne : pl <> pa).
  { exact (proj1 (Sep 0 (Buffer pl binders (types_of G) cl)
      2 (Buffer pa hypotheses (assumptions_of H) ca) eq_refl eq_refl ltac:(discriminate))). }
  cbn [vector_cell memory] in L, A.
  destruct (lookup_framed pl pa (Cell gl (locals_value G)) (Cell ga (premises_value H)) V Ne) as [Left Right].
  rewrite L in Left. rewrite A in Right.
  split; [|exact Sep]. intros [|[|[|z]]] b Eq; try discriminate; injection Eq as <-.
  - split; [exact FL|]. split; [exact HL|]. exists gl. now rewrite Same.
  - split; [exact FA|]. split; [exact HA|]. exists ga. now rewrite Same.
Qed.

Lemma after_pop : forall E M n V m pl pa T G H cl ca d g,
  below n M -> stacks_at E (State M n) (State V m) pl pa (T :: G) H cl ca ->
  holds binders (object_size E binders) M 0 d (types_of (T :: G)) cl ->
  lookup pl V = Some (Cell g (locals_value (T :: G))) ->
  let N := stored binders M 0 d (types_of G) cl in
  let W := update pl (Cell (S g) (locals_value G)) V in
  stacks_at E (State N n) (State W m) pl pa G H cl ca.
Proof.
  intros E M n V m pl pa T G H cl ca d g B Both Live Old N W.
  pose proof (proj1 Both 0 (Buffer pl binders (types_of (T :: G)) cl) eq_refl) as [Fit _].
  assert (Next : buffer_rep E binders 0 pl (State N n) (State W m) (types_of G) cl).
  { split; [exact Fit|]. split; [exists d|exists (S g); eapply lookup_update_same; exact Old].
    pose proof (holds_size _ _ _ _ _ _ _ Live) as Len.
    unfold types_of in Len. rewrite <- locals_push, length_app in Len.
    eapply stored_holds; [exact Live|unfold types_of; lia|exact (proj1 (stack_values G H))]. }
  pose proof (shared_update E M n V m _ 0 (Buffer pl binders (types_of (T :: G)) cl) N n W m
    (types_of G) cl B Both eq_refl Next (store_cells _ _ _ _ _ _ _ _ _ Live)
    (fun z Ne => lookup_update_other _ _ _ _ Ne)) as All.
  destruct All as [Rep Sep].
  assert (Eq : forall i, replace_buffer (stacks pl pa (T :: G) H cl ca)
    0 (Buffer pl binders (types_of G) cl) i = stacks pl pa G H cl ca i)
    by (intros [|i]; reflexivity).
  split.
  - intros i v A. apply Rep. rewrite Eq. exact A.
  - intros i v j w A C Ne. apply (Sep i v j w); [rewrite Eq|rewrite Eq|]; assumption.
Qed.

Fixpoint pops (call : exec rv) (n : nat) : exec unit :=
  match n with 0 => ret tt | S k => chain call (fun _ => pops call k) end.

Definition pop_source E := frame_run E binders (object_size E binders) fb_pop_back [RLoc (at_cell 0)].
Definition pop_checker policy pl := call_method policy kernel_layout MPopBack (RLoc (at_cell pl)) [].

Definition objects_intact M N :=
  forall p, rooted_object M p -> lookup (root p) N = lookup (root p) M.

Theorem return_binders : forall E policy pl pa G H cl ca inner M n V m,
  below n M -> stacks_at E (State M n) (State V m) pl pa (inner ++ G) H cl ca ->
  wp (pops (pop_source E) (length inner))
    (fun s _ => next s = n /\ below n (memory s) /\ objects_intact M (memory s) /\
      wp (pops (pop_checker policy pl) (length inner))
        (fun u _ => next u = m /\ apart_cells pl pa V (memory u) /\ stacks_at E s u pl pa G H cl ca)
        (fun _ _ => False) (State V m))
    (fun _ _ => False) (State M n).
Proof.
  intros E policy pl pa G H cl ca inner. induction inner as [|T rest IH]; intros M n V m B Both.
  - apply wp_ret. split; [reflexivity|]. split; [exact B|]. split; [intros p _; reflexivity|]. apply wp_ret.
    split; [reflexivity|]. split; [intros z _ _; reflexivity|exact Both].
  - set (R := rest ++ G). change (stacks_at E (State M n) (State V m) pl pa (T :: R) H cl ca) in Both.
    destruct (proj1 Both 0 (Buffer pl binders (types_of (T :: R)) cl) eq_refl) as [_ [[d Live] [g Old]]].
    change (holds binders (object_size E binders) M 0 d (types_of (T :: R)) cl) in Live.
    change (lookup pl V = Some (Cell g (locals_value (T :: R)))) in Old.
    assert (Last : types_of (T :: R) = types_of R ++ [enc_ty T]) by (symmetry; apply locals_push).
    cbn [pops length]. apply wp_chain. eapply wp_mono;
      [exact (frame_pop_back_counted E _ _ M n _ _ _ _ (element_width E binders) Live)| |].
    + intros [N k] r [_ [_ [Time Update]]]. cbn [memory next] in Time, Update.
      rewrite Last, removelast_last in Update. subst k N.
      pose proof (after_pop _ _ _ _ _ _ _ _ _ _ _ _ _ _ B Both Live Old) as New.
      eapply wp_mono; [exact (IH _ n _ m (stored_below _ _ _ _ _ _ _ B) New)| |auto].
      intros s v [Eq [Bound [Intact Run]]]. split; [exact Eq|]. split; [exact Bound|].
      split.
      { intros p Obj. destruct (keep_object _ _ _ _ _ _ _ _ _ _ _ _ _ Both Obj
          (store_cells _ _ _ _ _ _ _ _ (types_of R) Live)) as [Here Same].
        now rewrite (Intact p Here). }
      apply wp_chain. eapply wp_pop_locals; [exact Old|]. eapply wp_mono; [exact Run| |auto].
      intros u a [Count [Keep LastState]]. split; [exact Count|]. split; [|exact LastState].
      intros z L A. rewrite (Keep z L A). now apply lookup_update_other.
    + intros s e [_ [_ Bad]]. rewrite Last in Bad. symmetry in Bad. now apply app_cons_not_nil in Bad.
Qed.
