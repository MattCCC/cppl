(* A prvalue argument is an automatic object. A grant moves it to the
   new cell and a refusal destroys it with everything it owns. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLogic NativeKernelOrderedTable
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableSource NativeUnrTableLogic NativeUnrTableNames
  NativeUnrTableTree.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals
  NativeUnrSpecialValues NativeUnrSpecialStores NativeUnrSpecialEnd NativeUnrSpecialCode
  NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

(* Once the request succeeds, the take is infallible. Record the
   moved-from parameter on top of the original automatic storage. *)
Lemma housed_move : forall E h w, proper w = true -> takeable w ->
  twp E kernel_special
    (a <- house vacant ;
     y <- unwinding (unhouse a) (obtain kernel_written kernel_shape false (HMove (newest h))) ;
     store false (Slot (at_cell a)) y ;; done (owner a))
    (pushed w h) (fun ns h' x => ns = [] /\ x = Normal (owner (next (blocks h))) /\
      exists j g, h' = topped j (left_by w) g (placed w h)).
Proof.
  intros E h w Good Take. eapply twp_housed.
  - cbn [obtain]. eapply twp_have; [exact (settled_newest w (placed vacant h))|exact Good|].
    exact (take_does E w Take _ _ (settled_newest w (placed vacant h))).
  - intros ns h' x (-> & -> & g & j & h1 & Step & ->).
    change (putting g (top (next (autos h))) (left_by w)
      (topped 0 w 0 (placed vacant h)) = Some h1) in Step.
    rewrite (putting_top (next (autos h)) g 0 (left_by w) w 0 (placed vacant h) eq_refl) in Step.
    injection Step as <-.
    rewrite later_topped. exists (topped (j + 0) (left_by w) (g + 0) (placed w h)). split.
    + rewrite assign_is. unfold putting, rewritten.
      cbn [kind spot_place heap_of topped blocks memory placed pushed at_cell root version
        NativeCxxValue.path].
      rewrite lookup_cons_eq. cbn [current version path_set contents generation].
      rewrite update_cons_eq. reflexivity.
    + split; [reflexivity|]. split; [reflexivity|]. now eexists _, _.
Qed.

Definition box_shell := VObj C_Box [(F_own,VMoved)].

Lemma fill_box : forall h j u g b,
  spot_assign false (topped j u g (pushed box_shell h))
    (member_spot (newest h) F_own) (owner b) =
  Some (topped j u g (pushed (box_at b) h)).
Proof.
  intros h j u g b. rewrite assign_is, putting_topped.
  - cbv beta iota. rewrite pushed_topped. change (newest h) with (top (next (autos h))).
    unfold box_shell. rewrite (putting_top_member (next (autos h)) 0 0 C_Box [(F_own,VMoved)] F_own VMoved
      (owner b) [(F_own,owner b)] 0 h eq_refl eq_refl eq_refl). reflexivity.
  - rewrite member_part, outer_part. cbn [newest at_cell outer root pushed autos next]. lia.
Qed.

Theorem box_goal_holds : box_goal.
Proof.
  intros points E h v w A c d Obj Rep Move Distinct Numbered.
  apply stands_lies in Rep.
  destruct (lies_object _ _ _ _ _ Obj Rep) as [TypeOf (cl & fields & Form)].
  assert (Good : proper w = true) by (rewrite Form; reflexivity).
  assert (Coerce : coerce kernel_layout conversion_depth (i_key of_any) w = Some w)
    by (rewrite Form; reflexivity).
  pose proof (lies_takeable _ _ _ _ _ Rep Move) as Take.
  unfold member_run. rewrite code_10_eq. intros k K. unfold code_10.
  apply reach_begin. cbn [obtain]. unfold done. rewrite Coerce. cbv beta iota.
  set (base := pushed box_shell h).
  unfold scoped, with_auto, destroying. apply reach_begin. apply reach_enter.
  unfold make_unique.
  eapply reach_have; [exact (settled_newest w base)|exact Good|]. rewrite TypeOf.
  apply reach_request.
  - intros e Refused. apply reach_unwind_cleanup.
    eapply reach_look; [exact (settled_newest w (ticked base))|].
    eapply lies_deleted; [exact Rep|exact Distinct|exact Numbered|]. apply reach_resume.
    eapply reach_unwind_auto; [eapply popped_over; reflexivity|].
    eapply reach_unwind_auto; [eapply popped_over; reflexivity|].
    apply reach_here. eexists _, (Thrown e). split; [reflexivity|].
    change (serve E c 0 [d] = Some e) in Refused. rewrite Refused.
    split; [reflexivity|]. split.
    + split; [reflexivity|]. split; [reflexivity|]. cbn [bared without ticked pushed autos next]. lia.
    + split; [reflexivity|]. split; reflexivity.
  - intro Granted. apply (reach_twp E kernel_special _ _ _ _ _ _ _
      (housed_move E (ticked base) w Good Take)).
    intros ns h' x (-> & -> & j & g & ->). cbn [lands app].
    set (b := next (blocks h)).
    change (coerce kernel_layout conversion_depth (RUniq RAny) (owner (next (blocks (ticked base)))))
      with (Some (owner b)). cbv beta iota.
    set (with_cell := placed w (ticked h)).
    eapply reach_write; [exact (fill_box with_cell j (left_by w) g b)|].
    apply reach_enter. eapply reach_look; [apply settled_topped; apply settled_newest|].
    apply reach_leave_cleanup. apply reach_leave_cleanup.
    eapply reach_look; [apply settled_top; reflexivity|].
    apply (hollow_harmless E kernel_special _ (hollow_left _ Take)).
    eapply reach_leave_auto; [eapply popped_over; reflexivity|].
    eapply reach_leave_auto; [eapply popped_over; reflexivity|].
    apply reach_here. eexists _, (Normal (HVal (box_at b))). split; [reflexivity|].
    change (serve E c 0 [d] = None) in Granted. rewrite Granted.
    split; [reflexivity|]. split.
    + split; [reflexivity|]. split; [reflexivity|].
      cbn [bared topped pushed with_cell placed ticked autos next]. lia.
    + split; [reflexivity|]. exists (box_at b). split; [reflexivity|]. split.
      * split; [change (S b = b + 1); lia|]. exists [(b,Cell 0 w)]. split; reflexivity.
      * apply lies_stands. apply (LBox points _ v w b 0 A Obj).
        -- apply lookup_cons_eq.
        -- eapply lies_frame; [|exact Rep]. intros a Inside. apply lookup_cons_ne.
           exact (Nat.lt_neq _ _ (proj2 (there_here _ _ _ _ _ Rep Numbered a Inside))).
Qed.
