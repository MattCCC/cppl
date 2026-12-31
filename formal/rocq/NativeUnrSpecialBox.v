(* A by-value parameter is an automatic object. A grant moves it to the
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

Lemma fill_box_after : forall h z j u g b,
  spot_assign false (topped j u g (topped z box_shell 0 h))
    (member_spot (newest h) F_own) (owner b) =
  Some (topped j u g (topped z (box_at b) 0 h)).
Proof.
  intros h z j u g b. rewrite assign_is, putting_topped.
  - cbv beta iota. change (newest h) with (top (next (autos h))).
    unfold box_shell. rewrite (putting_top_member (next (autos h)) 0 z C_Box [(F_own,VMoved)] F_own VMoved
      (owner b) [(F_own,owner b)] 0 h eq_refl eq_refl eq_refl). reflexivity.
  - rewrite member_part, outer_part. cbn [newest at_cell outer root topped autos next]. lia.
Qed.

Lemma fill_box : forall h j u g b,
  spot_assign false (topped j u g (pushed box_shell h))
    (member_spot (newest h) F_own) (owner b) =
  Some (topped j u g (pushed (box_at b) h)).
Proof. intros. apply (fill_box_after h 0). Qed.

(* In the factories the argument is std::move of a local. The shell
   already exists when its parameter is constructed. A move can age
   temporary names, but it does not change the shell's address. *)
Definition code_argument := ltac:(read_text (fun r => special_body false of_any 10 [r])).
Lemma code_argument_eq : forall r, special_body false of_any 10 [r] = code_argument r.
Proof.
  intros; lazy -[obtain clone take give compare make_unique assign_to coerce declared member_spot
    root_spot same_spot same_class kernel_written kernel_layout kernel_table_assignment conversion_depth
    i_key i_value of_any scoped member_at]; reflexivity.
Qed.

Definition argument_at h r w :=
  match r with HVal x => x = w | HMove (Raw p) => settled_at h (Raw p) w | _ => False end.
Definition after_argument h r w t :=
  match r with HMove l => leaves l (left_by w) h t | _ => t = h end.

Lemma box_received : forall E h r w, argument_at h r w -> proper w = true -> takeable w ->
  twp E kernel_special (obtain kernel_written kernel_shape false r) (pushed box_shell h)
    (fun ns u x => ns = [] /\ x = Normal w /\ exists j t, u = topped j box_shell 0 t /\
      after_argument h r w t /\ next (autos t) = next (autos h) /\ blocks t = blocks h /\
      next (client t) = next (client h)).
Proof.
  intros E h [v|l|l] w S Good Take; [|contradiction|].
  - cbn [argument_at] in S. subst v. apply twp_done.
    split; [reflexivity|]. split; [reflexivity|]. exists 0,h. repeat split.
  - destruct l; try contradiction. cbn [obtain]. rewrite pushed_topped.
    pose proof (settled_topped 0 box_shell 0 _ _ _ S) as Here.
    eapply twp_have; [exact Here|exact Good|].
    eapply twp_mono; [exact (take_does E w Take _ _ Here)|].
    intros ns u x (-> & -> & L).
    destruct (leaves_topped _ _ _ _ _ _ _ (proj1 (proj2 (proj2 S))) L) as (j & t & -> & Left & Clock).
    split; [reflexivity|]. split; [reflexivity|]. exists j,t. split; [reflexivity|].
    split; [exact Left|]. split; [exact Clock|].
    destruct Left as (m & k & y & Put & ->). destruct (putting_some _ _ _ _ _ Put) as (M & _ & ->).
    split; reflexivity.
Qed.

Definition constructed_box points E h v A ns h' (x : ending hrv) :=
  let c := next (client h) in let d := Object (object_type v) in
  ns = [Acquired c [d] (serve E c 0 [d])] /\ rested h h' /\ next (client h') = S c /\
  match x, serve E c 0 [d] with
  | Normal r, None => exists b, r = HVal b /\ enlarged 1 h h' /\
      stands points (memory (blocks h')) (box v) b (next (blocks h) :: A)
  | Thrown e, Some e' => e = e' /\ memory (blocks h') = memory (blocks (without A h)) /\
      next (blocks h') = next (blocks h)
  | _, _ => False
  end.

Theorem box_forwarded : forall points E h r v w A,
  argument_at h r w -> is_object v -> stands points (memory (blocks h)) v w A ->
  movable v = true -> NoDup A -> numbered h ->
  twp E kernel_special (member_run false 10%positive [r]) h (fun ns h' x =>
    exists t, after_argument h r w t /\ blocks t = blocks h /\ next (client t) = next (client h) /\
      constructed_box points E t v A ns h' x).
Proof.
  intros points E origin r v w A Given Obj Rep Move Distinct Numbered.
  apply stands_lies in Rep.
  destruct (lies_object _ _ _ _ _ Obj Rep) as [TypeOf (cl & fields & Form)].
  assert (Good : proper w = true) by (rewrite Form; reflexivity).
  assert (Coerce : coerce kernel_layout conversion_depth (i_key of_any) w = Some w)
    by (rewrite Form; reflexivity).
  pose proof (lies_takeable _ _ _ _ _ Rep Move) as Take.
  unfold member_run. rewrite code_argument_eq. intros k K. unfold code_argument.
  apply reach_begin.
  apply (reach_twp E kernel_special _ _ _ _ _ _ _ (box_received E origin r w Given Good Take)).
  intros ns t x (-> & -> & z & h & -> & Left & Age & Blocks & Clock).
  cbn [lands app]. rewrite Coerce. cbv beta iota.
  rewrite <- Age in *.
  unfold numbered in Numbered. rewrite <- Blocks in Rep, Numbered.
  set (base := topped z box_shell 0 h).
  set (c := next (client h)). set (d := Object (object_type v)).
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
    exists h. split; [exact Left|]. split; [exact Blocks|]. split; [exact Clock|].
    unfold constructed_box. cbv zeta. fold c d.
    change (serve E c 0 [d] = Some e) in Refused. rewrite Refused.
    split; [reflexivity|]. split.
    + split; [reflexivity|]. split; [reflexivity|]. cbn [bared without ticked pushed base topped autos next]. lia.
    + repeat split.
  - intro Granted. apply (reach_twp E kernel_special _ _ _ _ _ _ _
      (housed_move E (ticked base) w Good Take)).
    intros ns h' x (-> & -> & j & g & ->). cbn [lands app].
    set (b := next (blocks h)).
    change (coerce kernel_layout conversion_depth (RUniq RAny) (owner (next (blocks (ticked base)))))
      with (Some (owner b)). cbv beta iota.
    set (with_cell := placed w (ticked h)).
    eapply reach_write; [exact (fill_box_after with_cell z j (left_by w) g b)|].
    apply reach_enter. eapply reach_look; [apply settled_topped; apply settled_top; reflexivity|].
    apply reach_leave_cleanup. apply reach_leave_cleanup.
    eapply reach_look; [apply settled_top; reflexivity|].
    apply (hollow_harmless E kernel_special _ (hollow_left _ Take)).
    eapply reach_leave_auto; [eapply popped_over; reflexivity|].
    eapply reach_leave_auto; [eapply popped_over; reflexivity|].
    apply reach_here. eexists _, (Normal (HVal (box_at b))). split; [reflexivity|].
    exists h. split; [exact Left|]. split; [exact Blocks|]. split; [exact Clock|].
    unfold constructed_box. cbv zeta. fold c d.
    change (serve E c 0 [d] = None) in Granted. rewrite Granted.
    split; [reflexivity|]. split.
    + split; [reflexivity|]. split; [reflexivity|].
      cbn [bared topped pushed base with_cell placed ticked autos next]. lia.
    + split; [reflexivity|]. exists (box_at b). split; [reflexivity|]. split.
      * split; [change (S b = b + 1); lia|]. exists [(b,Cell 0 w)]. split; reflexivity.
      * apply lies_stands. apply (LBox points _ v w b 0 A Obj).
        -- apply lookup_cons_eq.
        -- eapply lies_frame; [|exact Rep]. intros a Inside. apply lookup_cons_ne.
           exact (Nat.lt_neq _ _ (proj2 (there_here _ _ _ _ _ Rep Numbered a Inside))).
Qed.

Theorem box_goal_holds : box_goal.
Proof.
  intros points E h v w A c d Obj Rep Move Distinct Numbered.
  eapply twp_mono; [exact (box_forwarded points E h (HVal w) v w A eq_refl Obj Rep Move Distinct Numbered)|].
  intros ns t x (u & Same & _ & _ & Trace & Rest & Clock & End).
  change (u = h) in Same. subst u. split; [exact Trace|]. split; [exact Rest|]. split; [exact Clock|].
  subst c d. destruct x, (serve E (next (client h)) 0 [Object (object_type v)]);
    first [exact End | exact (conj (proj1 End) (proj1 (proj2 End)))].
Qed.
