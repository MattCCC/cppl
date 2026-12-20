(* A truth frame calls itself at exactly one site. Every other
   recursive call leaves truth for a value translation. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import Syntax Linear NativeExecution NativeCxxPlatform NativeCxxValue
  NativeCxxMachine NativeCxxLogic NativeKernelObjects NativeKernelEncoding NativeKernelTrees
  NativeKernelLinear NativeKernelLinearState NativeKernelLinearMembers NativeKernelLinearTruth
  NativeKernelBuilderTargets NativeKernelFactTargets NativeKernelTruthTargets NativeKernelTruthDepth.
Import ListNotations.
Local Open Scope nat_scope.

Section Frames.
Variables (E : platform) (values arithmetic inside beyond products : method).

Fixpoint truth_frames (height : nat) : method :=
  match height with
  | 0 => fun _ => diverge
  | S k => truth_call E (truth_frames k) values arithmetic inside beyond products
  end.

Definition live_truth : method := fun args =>
  match args with
  | [_;a;_] => fun d s => truth_frames (truth_height (memory s) a) args d s
  | _ => undefined
  end.

Example missing_condition : forall p h, live_truth [p;h] = undefined.
Proof. reflexivity. Qed.

Example expired_condition : forall M p q h d n, fetch M q = None ->
  live_truth [p;RLoc q;h] d (State M n) = None.
Proof.
  intros * Expired. unfold live_truth. cbn [memory].
  rewrite (stale_condition _ _ Expired). reflexivity.
Qed.

Example moved_condition : forall M p q h d n,
  live_truth [p;RMove q;h] d (State M n) = None.
Proof. reflexivity. Qed.

Variables (ds : list definition) (L : core_limits) (G : list ty).
Hypothesis Reads : forall r, value_via ds L G values r.
Hypothesis Exact : exact_via ds L G arithmetic.
Hypothesis Bound : bound_via ds L G inside.
Hypothesis Outside : outside_via ds L G beyond.
Hypothesis Product : product_via ds L G products.

Theorem frames_sufficient : forall height t, negation_count t < height ->
  term_via ds L G (truth_frames height) t.
Proof using Reads Exact Bound Outside Product.
  induction height as [|j IH]; intros t H; [lia|].
  cbn [truth_frames].
  destruct t as [i|w s v|d ts|o w s ts|D i t|D t u|F b|o T ts].
  all: try solve [eapply step_other; [exact Reads|reflexivity|reflexivity|reflexivity|intros l St h; reflexivity]].
  - apply step_literal.
  - destruct ts as [|x [|y [|z ts]]].
    + apply step_ordinary_primitive; [exact Reads|discriminate|discriminate|discriminate|].
      intros l St h. destruct o; reflexivity.
    + destruct o; first [apply step_not; apply IH; cbn [negation_count] in H; lia |
        apply step_ordinary_primitive; first [exact Reads|discriminate|intros l St h; reflexivity]].
    + destruct o; first [apply step_comparison; [exact Reads|reflexivity] |
        apply step_representable; [exact Reads|exact Exact|exact Bound|exact Outside|exact Product|reflexivity] |
        apply step_ordinary_primitive; first [exact Reads|discriminate|intros l St h; reflexivity]].
    + apply step_ordinary_primitive; [exact Reads|discriminate|discriminate|discriminate|].
      intros l St h. destruct o; reflexivity.
Qed.

Theorem truth_from_calls : truth_via ds L G live_truth.
Proof using Reads Exact Bound Outside Product.
  intros N n c0 r St a t h B C BA A Ap Ft.
  pose proof (live_truth_height _ _ _ A) as Size.
  destruct (frames_sufficient (truth_height N a) t ltac:(lia) N n c0 r St a h B C BA A Ap Ft)
    as (o & End & Post). exists o. split; [exact End | exact Post].
Qed.
End Frames.
