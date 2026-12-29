(* A size call, from the actual mark and header through the member text
   and back to the caller. A missing or stale place is lost in A. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferLogic NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferCalls NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferReturn.
From CppL Require NativeUnrRun NativeUnrBufferBound NativeUnrSource NativeUnrLibrary.
From CppL Require Import NativeUnrBufferTags.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

(* A held name need not be present after release. Wherever the view
   has the whole object, its contents come from that very header. *)
Lemma held_cell : forall E own h p, tidy E own h -> whole own p = true ->
  fetch (memory (view F own h)) p = None \/
  exists t g data xs cap, buffer_at E t (root p) g data xs cap h /\
      fetch (memory (view F own h)) p = Some (VVec t xs).
Proof.
  intros E own h p [K _] W. apply andb_prop in W as [Ow Wh].
  assert (Empty : NativeCxxValue.path p = []) by (destruct (NativeCxxValue.path p); [reflexivity | discriminate Wh]).
  destruct (lookup (root p) (memory (client h))) as [cl|] eqn:C.
  - destruct (proj1 (proj2 (proj2 K)) (root p) cl (lookup_in _ _ _ C) Ow) as (t & data & xs & cap & B).
    unfold fetch. rewrite (view_buffer E own _ _ _ _ _ _ _ Ow B), Empty.
    destruct (current p _); [right; do 5 eexists; split; [exact B | reflexivity] | left; reflexivity].
  - left. unfold fetch. rewrite view_cells. cbn [memory]. rewrite lookup_cells, C. reflexivity.
Qed.

Lemma lost_frame : forall i sigma m,
  comes_back i (policy (allocator (environment i),(sigma,invoked m))) (p_index m) (p_args m)
    (view F (p_held m) (p_store m)) Undefined -> framed_member i sigma m.
Proof.
  intros i sigma m Back. left.
  destruct (Back sigma (p_next m) (p_frames m)) as [fs C].
  apply (amissed_step i _ sigma (call_site m) (Action Control) (waiting m) eq_refl eq_refl).
  exists fs,(sigma,Stopped Undefined). split; [exact C | left; left; reflexivity].
Qed.

Lemma lost_call : forall i sigma m,
  comes_back i (policy (allocator (environment i),(sigma,invoked m))) (p_index m) (p_args m)
    (view F (p_held m) (p_store m)) Undefined -> certified i sigma m.
Proof.
  intros * Back. exact (frame_certificate _ _ _ (lost_frame _ _ _ Back)).
Qed.

Definition size_mark := Marks.Mark "FrameBuffer" (Marks.Method "size") [].
Lemma size_marked : Marks.mark_at marks 89 = Some size_mark.
Proof. vm_compute. reflexivity. Qed.

Theorem size_frame : forall i sigma p k K own h G,
  tidy (allocator (environment i)) own h -> led i G (sigma,Running (Invoke 89 [RLoc p] k) K (view F own h)) ->
  accounts own G -> tagged own (memory (view F own h)) -> whole own p = true -> framed_member i sigma (Pending 89 [RLoc p] k K own h).
Proof.
  intros i sigma p k K own h G T Le A Tags W.
  set (m := Pending 89 [RLoc p] k K own h).
  set (E := allocator (environment i)).
  destruct (held_cell E own h p T W) as [Missing|(t & g & data & xs & cap & B & Vec)].
  - apply lost_frame. set (pi := policy (E,(sigma,invoked m))).
    refine (meets_back i pi 89 [RLoc p] (operation_of i pi DSize p) _ _ Undefined
              (entered_member 89 size_mark _ size_marked) _ _).
    + change (meets_at i pi (operation_of i pi DSize p)
        (NativeUnrLibrary.call_method kernel_layout MSize (RLoc p) []) (view F own h)).
      apply meets_method. left. reflexivity.
    + change (operation_of i pi DSize p 0 (view F own h) = Some Undefined).
      cbn [operation_of X.call_method X.read]. unfold X.chain, X.load. rewrite Missing. reflexivity.
  - pose proof (proj1 (andb_prop _ _ W)) as Ow.
    destruct (NativeUnrBufferBound.ends _ _ _ _ _
      (size_agrees E (replying (environment i) (answers i m)) own _ _ _ _ _ _ _ Ow B))
      as (gs & ns & h' & r & Run & Safe & -> & -> & Hand & Lib).
    assert (Joint : joint_of (member E) m =
      Joint (member_call F 89 true false false (at_cell (root p)) [] BReturn)
        (room_of (header F t data (List.length xs) cap))
        (fun h' r => option_map (fun v => (v,own,h')) (handed (root p) g data (List.length xs) r))).
    { unfold joint_of, m. cbn [p_held p_store p_index p_args]. unfold member.
      rewrite size_marked, (proj1 B). cbn [size_mark Marks.mark_role].
      rewrite header_parts_header, Nat2Z.id. reflexivity. }
    refine (normal_frame i sigma m gs ns h (HVal (VSize (List.length xs))) (RVal (VSize (List.length xs)))
      own h _ Safe _ T (conj Tags (retains_same _)) _ _).
    + unfold started_at. fold E. rewrite Joint. exact Run.
    + fold E. rewrite Joint. cbn [j_back]. rewrite Hand. reflexivity.
    + apply (unchanged_grants i sigma m G Le A). unfold Marks.mark_begins. change (Marks.mark_begins marks 89 = false).
      unfold Marks.mark_begins. rewrite size_marked. reflexivity.
    + refine (deed_back i _ 89 size_mark [] DSize p _ _ size_marked eq_refl
        (ex_intro _ t (ex_intro _ xs Vec)) _).
      specialize (Lib 0). cbn [operation_of X.call_method X.read] in Lib |- *.
      unfold X.chain, X.load in Lib |- *. rewrite Vec.
      rewrite (NativeCxxHeapLogic.fetch_cell _ _ _ _ (view_buffer E own _ _ _ _ _ _ _ Ow B)) in Lib. exact Lib.
Qed.

Theorem size_certified : forall i sigma p k K own h G,
  tidy (allocator (environment i)) own h -> led i G (sigma,Running (Invoke 89 [RLoc p] k) K (view F own h)) ->
  accounts own G -> tagged own (memory (view F own h)) -> whole own p = true -> certified i sigma (Pending 89 [RLoc p] k K own h).
Proof.
  intros * T Le A Tags W. apply frame_certificate.
  exact (size_frame _ _ _ _ _ _ _ _ T Le A Tags W).
Qed.

(* Dispatch on the checked mark. The remaining members are a strictly
   smaller obligation. No client call is excluded from the host. *)
Definition other_members := forall i sigma m G, p_index m <> 89%positive ->
  owed i -> fit (environment i) -> tidy (allocator (environment i)) (p_held m) (p_store m) ->
  led i G (sigma,call_site m) -> accounts (p_held m) G -> tags (p_held m) (call_site m) ->
  join (p_held m) (p_index m) (p_args m) = JMember -> certified i sigma m.

Lemma size_join : forall own args, join own 89 args = JMember ->
  exists p, args = [RLoc p] /\ whole own p = true.
Proof.
  intros * J. unfold join in J. rewrite size_marked in J.
  destruct args as [|[v|p|p] rest]; try discriminate J.
  - destruct (whole own p) eqn:Wh; [|discriminate J].
    destruct rest as [|x [|y rest]]; try discriminate J. exists p. now split.
  - destruct (whole own p); discriminate J.
Qed.

Theorem with_size : other_members -> members.
Proof.
  intros Rest i sigma [j args k K own h] G Owed Fit T Le A Tags J.
  destruct (Pos.eq_dec j 89) as [->|Ne].
  - destruct (size_join own args J) as (p & -> & Wh).
    exact (size_certified i sigma p k K own h G T Le A Tags Wh).
  - exact (Rest i sigma (Pending j args k K own h) G Ne Owed Fit T Le A Tags J).
Qed.
Theorem after_size : other_members -> stays -> m7 host.
Proof. intros Rest. exact (from_members (with_size Rest)). Qed.
