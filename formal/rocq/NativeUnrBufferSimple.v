(* The remaining operations on the receiver alone, apart from ending
   its lifetime. None makes an allocation request. The text always sees
   the header by its cell, even when the caller supplied a generation. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferLogic NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferCalls NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferReturn NativeUnrBufferSize.
From CppL Require NativeUnrRun NativeUnrBufferBound NativeUnrSource NativeUnrLibrary.
From CppL Require Import NativeUnrBufferTags.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Inductive simple : positive -> Marks.mark -> deed -> Prop :=
| Span : simple 92 (Marks.Mark "FrameBuffer" Marks.Spans []) DSpan
| Pop : simple 98 (Marks.Mark "FrameBuffer" (Marks.Method "pop_back") []) DPop
| Clear : simple 99 (Marks.Mark "FrameBuffer" (Marks.Method "clear") []) DClear.
Lemma simple_marked : forall j mk d, simple j mk d ->
  Marks.mark_at marks j = Some mk /\ deed_of mk [] = Some d /\ Marks.mark_begins marks j = false.
Proof. intros j mk d D. destruct D; vm_compute; repeat split. Qed.

(* An invalid access to the receiver is a fault in A, including for span. *)
Lemma simple_missing : forall i pi j mk d p s, simple j mk d ->
  fetch (memory s) p = None -> comes_back i pi j [RLoc p] s Undefined.
Proof.
  intros i pi j mk d p s D Miss. destruct (simple_marked _ _ _ D) as [Mk _].
  refine (meets_back i pi j _ (operation_of i pi d p) _ s Undefined (entered_member j mk _ Mk) _ _).
  - destruct D; cbn [operation_of].
    + unfold NativeUnrSource.member_program. cbn [Marks.mark_role].
      apply meets_sequel; [apply meets_into | intros; apply meets_ret].
    + exact (meets_method i pi kernel_layout MPopBack p [] (ltac:(cbn [In]; tauto)) s).
    + exact (meets_method i pi kernel_layout MClear p [] (ltac:(cbn [In]; tauto)) s).
  - destruct D; cbn [operation_of X.into X.call_method X.located]; unfold X.chain, X.load; rewrite Miss; reflexivity.
Qed.

(* For a current whole place, a load, a part and a structural write
   see the same cell as a direct access. This includes the new generation
   of a cleared or shortened sequence. *)
Lemma simple_current : forall i pi j mk d p s g t xs,
  simple j mk d -> NativeCxxValue.path p = [] ->
  lookup (root p) (memory s) = Some (Cell g (VVec t xs)) -> fetch (memory s) p = Some (VVec t xs) ->
  operation_of i pi d p 0 s = operation_of i pi d (at_cell (root p)) 0 s.
Proof.
  intros i pi j mk d [a ver path] s g t xs D Wh L V. cbn [NativeCxxValue.path] in Wh. subst path.
  cbn [root] in L |- *. unfold fetch in V. cbn [root] in V. rewrite L in V.
  destruct ver as [g'|]; [|reflexivity]. cbn [current version generation] in V.
  destruct (Nat.eqb_spec g' g) as [->|]; [|discriminate V].
  destruct D; cbn [operation_of X.into X.call_method X.located];
    unfold X.chain, X.load, fetch; cbn [root at_cell]; rewrite L;
    cbn [current version generation at_cell NativeCxxValue.path contents path_get]; rewrite Nat.eqb_refl;
    cbn [NativeCxxValue.path contents path_get].
  - unfold X.part. cbn [root at_cell]. rewrite L. cbn [current version generation at_cell].
    rewrite Nat.eqb_refl. reflexivity.
  - destruct xs; [reflexivity|]. unfold X.store, assign. cbn [root at_cell]. rewrite L.
    cbn [current version generation at_cell]. rewrite Nat.eqb_refl. reflexivity.
  - unfold X.store, assign. cbn [root at_cell]. rewrite L.
    cbn [current version generation at_cell]. rewrite Nat.eqb_refl. reflexivity.
Qed.

(* The contract at the cell, in the form needed by normal_return. An
   empty pop has no result in the evaluator, even if the text throws. *)
Lemma simple_run : forall i pi j mk d own h a t g data xs cap,
  let E := allocator (environment i) in
  simple j mk d -> tidy E own h -> own a = true -> buffer_at E t a g data xs cap h ->
  let op := operation_of i pi d (at_cell a) 0 (view F own h) in
  op = Some Undefined \/
  exists gs ns h' r v,
    bruns E (kernel_buffer E) (BRunning (text_of j d own h a t BReturn) [] h) gs ns (BStopped (Returned h' r)) /\
    Forall defined gs /\ handed a g data (List.length xs) r = Some v /\ tidy E own h' /\
    op = Some (Returned (view F own h') v).
Proof.
  intros i pi j mk d own h a t g data xs cap E D [K Names] Ow B. cbv zeta.
  set (P := replying (environment i) pi).
  pose proof (view_buffer E own _ _ _ _ _ _ _ Ow B) as L.
  destruct D.
  - destruct (NativeUnrBufferBound.ends _ _ _ _ _ (span_agrees E P own _ _ _ _ _ _ _ Ow B))
      as (gs & ns & h' & res & Run & Safe & -> & r & -> & Hand & Lib).
    right. exists gs,ns,h,r,(RVal (VSpan (Place a (Some g) []) 0 (List.length xs))).
    split; [exact Run|]. split; [exact Safe|]. split; [exact Hand|]. split; [exact (conj K Names)|].
    cbn [operation_of]. unfold X.chain. fold P. rewrite (Lib 0). reflexivity.
  - destruct (NativeUnrBufferBound.ends _ _ _ _ _ (pop_back_agrees E P own _ _ _ _ _ _ _ K Ow B))
      as (gs & ns & h' & res & Run & Safe & Post).
    destruct xs as [|x xs].
    + left. exact (proj2 (proj2 Post) 0).
    + destruct Post as (-> & _ & K' & Lib). right. exists gs,ns,h',(HVal VUnit),(RVal VUnit).
      split; [exact Run|]. split; [exact Safe|]. split; [reflexivity|]. split; [split; [exact K'|] | exact (Lib 0)].
      specialize (Lib 0). rewrite (library_pop_back P _ _ _ _ _ _ 0 L) in Lib.
      injection Lib as _ Eq. rewrite <- Eq. exact Names.
  - destruct (NativeUnrBufferBound.ends _ _ _ _ _ (clear_agrees E P own _ _ _ _ _ _ _ K Ow B))
      as (gs & ns & h' & res & Run & Safe & -> & _ & K' & Lib).
    right. exists gs,ns,h',(HVal VUnit),(RVal VUnit).
    split; [exact Run|]. split; [exact Safe|]. split; [reflexivity|]. split; [split; [exact K'|] | exact (Lib 0)].
    specialize (Lib 0). rewrite (library_clear P _ _ _ _ _ 0 L) in Lib.
    injection Lib as _ Eq. rewrite <- Eq. exact Names.
Qed.

Theorem simple_frame : forall i sigma j mk d p k K own h G, simple j mk d ->
  tidy (allocator (environment i)) own h -> led i G (sigma,Running (Invoke j [RLoc p] k) K (view F own h)) ->
  accounts own G -> tagged own (memory (view F own h)) -> whole own p = true -> framed_member i sigma (Pending j [RLoc p] k K own h).
Proof.
  intros i sigma j mk d p k K own h G D T Le A Tags W.
  set (m := Pending j [RLoc p] k K own h). set (E := allocator (environment i)).
  destruct (simple_marked _ _ _ D) as (Mk & De & Nb).
  destruct (held_cell E own h p T W) as [Missing|(t & g & data & xs & cap & B & Vec)].
  { apply lost_frame. exact (simple_missing i _ _ _ _ _ _ D Missing). }
  apply andb_prop in W as [Ow Wh].
  assert (Path : NativeCxxValue.path p = []) by (destruct (NativeCxxValue.path p); [reflexivity | discriminate Wh]).
  assert (Back : forall pi o, operation_of i pi d (at_cell (root p)) 0 (view F own h) = Some o ->
                   comes_back i pi j [RLoc p] (view F own h) o).
  { intros pi o Ev. refine (deed_back i pi _ _ _ _ p _ _ Mk De (ex_intro _ t (ex_intro _ xs Vec)) _).
    rewrite (simple_current i pi _ _ _ _ _ _ _ _ D Path (view_buffer E own _ _ _ _ _ _ _ Ow B) Vec). exact Ev. }
  assert (Entry : policy (E,(sigma,invoked m)) = answers i m).
  { unfold policy, invoked, m. cbn [fst snd p_index p_args p_next p_frames p_held p_store].
    unfold join. rewrite Mk. assert (W : whole own p = true) by (unfold whole; rewrite Ow, Path; reflexivity).
    destruct D; cbn [Marks.mark_role]; rewrite W; reflexivity. }
  destruct (simple_run i (answers i m) _ _ _ own h _ _ _ _ _ _ D T Ow B) as [Bad|(gs & ns & h' & r & v & Run & Safe & Hand & T' & Ev)].
  { apply lost_frame. fold E. rewrite Entry. exact (Back _ _ Bad). }
  assert (Joint : joint_of (member E) m =
    Joint (text_of j d own h (root p) t BReturn)
      (room_of (header F t data (List.length xs) cap))
      (fun h' r => option_map (fun v => (v,own,h')) (handed (root p) g data (List.length xs) r))).
  { unfold joint_of, m. cbn [p_held p_store p_index p_args]. unfold member.
    rewrite Mk, (proj1 B). destruct D; cbn [Marks.mark_role]; rewrite header_parts_header, Nat2Z.id; reflexivity. }
  refine (normal_frame i sigma m gs ns h' r v own h' _ Safe _ T' _ _ (Back _ _ Ev)).
  - unfold started_at. fold E. rewrite Joint. exact Run.
  - fold E. rewrite Joint. cbn [j_back]. rewrite Hand. reflexivity.
  - pose proof (view_buffer E own _ _ _ _ _ _ _ Ow B) as L.
    set (P := replying (environment i) (answers i m)) in *.
    destruct D; cbn [operation_of] in Ev; fold P in Ev.
    + unfold X.chain in Ev. rewrite (library_span P _ _ _ _ _ 0 L) in Ev.
      exact (frame_return _ _ _ _ _ _ Ev (conj Tags (retains_same _))).
    + destruct xs as [|x xs].
      * rewrite (library_pop_back_empty P _ _ _ _ 0 L) in Ev. discriminate.
      * rewrite (library_pop_back P _ _ _ _ _ _ 0 L) in Ev. refine (frame_return _ _ _ _ _ _ Ev _).
        exact (frame_update _ _ _ _ _ _ _ Tags Ow L).
    + rewrite (library_clear P _ _ _ _ _ 0 L) in Ev. refine (frame_return _ _ _ _ _ _ Ev _).
      exact (frame_update _ _ _ _ _ _ _ Tags Ow L).
  - exact (unchanged_grants i sigma m G Le A Nb).
Qed.

Theorem simple_certified : forall i sigma j mk d p k K own h G, simple j mk d ->
  tidy (allocator (environment i)) own h -> led i G (sigma,Running (Invoke j [RLoc p] k) K (view F own h)) ->
  accounts own G -> tagged own (memory (view F own h)) -> whole own p = true -> certified i sigma (Pending j [RLoc p] k K own h).
Proof.
  intros * D T Le A Tags Wh. apply frame_certificate.
  exact (simple_frame _ _ _ _ _ _ _ _ _ _ _ D T Le A Tags Wh).
Qed.

(* Compute the dispatch inventory from the marked source. For each
   remaining call, retain the exact arguments and ownership tests. *)
Inductive remaining (own : nat -> bool) : positive -> list rv -> Prop :=
| Build p : O.wholeb p = true -> own (root p) = false -> remaining own 83 [RLoc p]
| DestroyBuffer p : whole own p = true -> remaining own 88 [RLoc p]
| Element p n : whole own p = true -> remaining own 93 [RLoc p;n]
| ReserveBuffer p n : whole own p = true -> remaining own 95 [RLoc p;n]
| PushCopy p q : whole own p = true -> whole own q = false -> remaining own 96 [RLoc p;RLoc q]
| PushMove p v : whole own p = true -> remaining own 97 [RLoc p;RVal v].

Lemma classified : forall own j args, j <> 89%positive -> join own j args = JMember ->
  remaining own j args \/
  exists mk d p, simple j mk d /\ args = [RLoc p] /\ whole own p = true.
Proof.
  intros own j args Ne J. unfold join in J.
  destruct (Marks.mark_at marks j) as [mk|] eqn:Mk; [|discriminate J].
  apply marked_in in Mk. unfold mark_table in Mk. cbn [In] in Mk.
  repeat (destruct Mk as [Mk|Mk]; [injection Mk as <- <- | ]); try contradiction Mk;
    try (exfalso; apply Ne; reflexivity); cbn [Marks.mark_role] in J.
  { destruct args as [|[v|p|p] [|x xs]]; try discriminate J.
    destruct (O.wholeb p && negb (own (root p))) eqn:Test; [|discriminate J].
    apply andb_prop in Test as [Wh N]. left. apply Build; [exact Wh | apply negb_true_iff; exact N]. }
  all: destruct args as [|[v|p|p] rest]; try discriminate J;
    destruct (whole own p) eqn:Wh; try discriminate J;
    destruct rest as [|x [|y rest]]; try discriminate J.
  all: first [left; constructor; exact Wh
             |right; do 3 eexists; split; [constructor | split; [reflexivity | exact Wh]]
             |destruct x as [v|q|q]; try discriminate J;
                first [left; apply PushMove; exact Wh
                      |unfold deed_of in J; cbn [Marks.mark_role Marks.mark_takes String.eqb Ascii.eqb Bool.eqb fair] in J;
                       destruct (whole own q) eqn:Wq; [discriminate J|left; exact (PushCopy own p q Wh Wq)]]].
Qed.

Definition outstanding := forall i sigma m G, remaining (p_held m) (p_index m) (p_args m) ->
  owed i -> fit (environment i) -> tidy (allocator (environment i)) (p_held m) (p_store m) ->
  led i G (sigma,call_site m) -> accounts (p_held m) G -> tags (p_held m) (call_site m) -> certified i sigma m.

Theorem dispatch : outstanding -> other_members.
Proof.
  intros Rest i sigma [j args k K own h] G Ne Owed Fit T Le A Tags J.
  destruct (classified own j args Ne J) as [R|(mk & d & p & D & -> & Wh)].
  - exact (Rest i sigma (Pending j args k K own h) G R Owed Fit T Le A Tags).
  - exact (simple_certified i sigma j mk d p k K own h G D T Le A Tags Wh).
Qed.
Theorem after_simple : outstanding -> stays -> m7 host.
Proof. intros Rest. exact (after_size (dispatch Rest)). Qed.
