(* Non-growing member calls. Reads keep the exact backing storage,
   while pop and clear invalidate the old generation but keep capacity. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelSourceDispatch
  NativeSourceOctets NativeUnrTarget NativeUnrMachine NativeUnrPlatforms NativeUnrHost
  NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferLogic NativeUnrBufferSource
  NativeUnrBufferHost NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferReply
  NativeUnrBufferSteps NativeUnrBufferIndex NativeUnrBufferReturn NativeUnrBufferEndpoint
  NativeUnrBufferSize NativeUnrBufferSimple NativeUnrBufferClient NativeUnrBufferAgreement
  NativeUnrBufferContracts NativeUnrBufferCalls NativeUnrBufferDefinitions NativeUnrBufferGrants
  NativeUnrBufferActive NativeUnrBufferLength NativeUnrIntegrated NativeUnrIntegratedAllocation NativeUnrFrameCleanup.
From CppL Require NativeKernelOrderedTableRotate NativeUnrBufferBound NativeUnrLibrary NativeUnrFrameHistory NativeUnrMarks.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module R := NativeUnrFrameHistory.
Module X := NativeCxxMachine.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation at_host E tau p := (Within point (E,(tau,p))).
Local Abbreviation F := kernel_anatomy.

Inductive local_method : positive -> list rv -> place -> deed -> Prop :=
| SizeOf p : local_method 89 [RLoc p] p DSize
| AtIndex p n : local_method 93 [RLoc p;n] p (DIndex n)
| Simple p j mk d : simple j mk d -> local_method j [RLoc p] p d.

Definition stable j := (j = 89 \/ j = 92 \/ j = 93 \/ j = 98 \/ j = 99)%positive.

Local Lemma inspected : forall own j args, stable j -> join own j args = JMember ->
  exists p d, local_method j args p d /\ whole own p = true.
Proof.
  intros own j args Kind J. destruct (Pos.eq_dec j 89) as [->|Ne].
  - destruct (size_join own args J) as (p & -> & Wh). exists p,DSize. split; [constructor|exact Wh].
  - destruct (classified own j args Ne J) as [Cases|(mk & d & p & Method & -> & Wh)].
    + destruct Cases; try solve [unfold stable in Kind; intuition discriminate].
      do 2 eexists. split; [apply AtIndex|assumption].
    + exists p,d. split; [eapply Simple; eassumption|exact Wh].
Qed.

Local Lemma inputs : forall i draw E tau j args k K own h p d,
  observes i (E,(tau,PRunning (Invoke j args k) K own h)) draw ->
  local_method j args p d -> whole own p = true ->
  exists t g data xs cap,
    buffer_at E t (root p) g data xs cap h /\
    match d with
    | DIndex n => count_at own h n < length xs /\ word (count_at own h n)
    | DPop => xs <> []
    | _ => True
    end.
Proof.
  intros i draw E tau j args k K own h p d View Method Whole.
  destruct (observed_invoke _ _ _ _ _ _ _ _ _ _ View) as (Ow & _ & -> & T & G & Ac & Led).
  pose proof (object_held own G p (fun a X => proj1 (Ac a X)) Whole) as [_ Obj].
  assert (Check : checking i).
  { destruct (split_call i) as [Def|Active]; [|exact Active].
    rewrite (definition_objects _ _ _ Ow Def Led) in Obj. contradiction. }
  set (pi := reply_at (environment i)).
  assert (Good : ~ comes_back i pi j args (view F own h) Undefined).
  { apply (checked_method _ _ _ _ _ _ _ _ _ Check Ow Led).
    destruct Method as [| |p j mk d D]; [reflexivity|reflexivity|exact (proj2 (proj2 (simple_marked _ _ _ D)))]. }
  set (E := allocator (environment i)) in *.
  destruct (held_cell E own h p T Whole) as [Missing|(t & g & data & xs & cap & At & Vec)].
  { exfalso. apply Good. destruct Method as [p|p n|p j mk d D].
    - refine (meets_back i pi 89 [RLoc p] (operation_of i pi DSize p) _ _ Undefined
        (entered_member 89 size_mark _ size_marked) _ _).
      + change (meets_at i pi (operation_of i pi DSize p)
          (NativeUnrLibrary.call_method kernel_layout MSize (RLoc p) []) (view F own h)).
        apply meets_method. left. reflexivity.
      + change (operation_of i pi DSize p 0 (view F own h) = Some Undefined).
        cbn [operation_of X.call_method X.read]. unfold X.chain,X.load. rewrite Missing. reflexivity.
    - exact (index_missing i pi _ _ _ Missing).
    - exact (simple_missing i pi _ _ _ _ _ D Missing). }
  apply andb_prop in Whole as [Own Empty].
  assert (Root : NativeCxxValue.path p = []) by (destruct (NativeCxxValue.path p); [reflexivity|discriminate]).
  pose proof (view_buffer E own _ _ _ _ _ _ _ Own At) as Cell.
  exists t,g,data,xs,cap. split; [exact At|]. destruct Method as [p|p n|p j mk d D]; [exact I| |].
  - assert (Read : X.chain (X.read n) (X.subscript (RLoc p)) 0 (view F own h) <> Some Undefined).
    { intro Ev. apply Good.
      refine (deed_back i pi 93 index_mark [n] (DIndex n) p _ _ index_marked eq_refl
        (ex_intro _ t (ex_intro _ xs Vec)) _).
      cbn [operation_of]. unfold X.chain,X.load. rewrite Vec. exact Ev. }
    unfold X.chain in Read.
    destruct (read_outcome n (view F own h)) as [Bad|(v & Fetch)].
    { rewrite Bad in Read. exact (False_rect _ (Read eq_refl)). }
    rewrite Fetch in Read. cbv beta iota in Read.
    rewrite (subscript_whole p _ _ _ _ v Root Cell Vec) in Read.
    destruct (X.index_value v) as [n'|] eqn:Idx; [|exact (False_rect _ (Read eq_refl))].
    destruct (Nat.ltb_spec n' (length xs)) as [Lt|Ge]; [|exact (False_rect _ (Read eq_refl))].
    destruct (in_bounds_count E own h _ _ _ _ _ _ _ _ _ T At Fetch Idx Lt) as [Count Word].
    rewrite Count. exact (conj Lt Word).
  - pose proof (simple_marked _ _ _ D) as [Mk [De _]].
    pose proof (simple_current i pi _ _ _ _ _ _ _ _ D Root Cell Vec) as Current.
    destruct D; [exact I| |exact I]. intro EmptyVec. subst xs. apply Good.
    refine (deed_back i pi _ _ _ _ p _ _ Mk De (ex_intro _ t (ex_intro _ [] Vec)) _).
    rewrite Current. exact (library_pop_back_empty (replying (environment i) pi) _ _ _ _ 0 Cell).
Qed.

Definition answer own h a g (xs : list value) d :=
  match d with
  | DSize => RVal (VSize (length xs))
  | DSpan => RVal (VSpan (Place a (Some g) []) 0 (length xs))
  | DIndex n => RLoc (Place a (Some g) [PIdx (count_at own h n)])
  | _ => RVal VUnit
  end.

Definition preserved E own h a t g data xs cap u d :=
  memory (autos u) = memory (autos h) /\ next (blocks u) = next (blocks h) /\ R.keys u = R.keys h /\
  (forall b, data <> Some b -> lookup b (memory (blocks u)) = lookup b (memory (blocks h))) /\
  match d with
  | DPop => xs <> [] /\ buffer_at E t a (S g) data (removelast xs) cap u
  | DClear => buffer_at E t a (S g) data [] cap u
  | DIndex n => count_at own h n < length xs /\ same_seen h u
  | _ => same_seen h u
  end.

Definition result E own h a t g data xs cap d ns u r :=
  flat_map NativeUnrBufferMachine.asking ns = [] /\ preserved E own h a t g data xs cap u d /\
  exists v, r = Normal v /\ handed a g data (length xs) v = Some (answer own h a g xs d).

Local Lemma contract : forall E own h j args p d t g data xs cap,
  local_method j args p d -> buffer_at E t (root p) g data xs cap h ->
  (match d with DIndex n => count_at own h n < length xs /\ word (count_at own h n)
   | DPop => xs <> [] | _ => True end) ->
  bwp E (kernel_buffer E) (text_of j d own h (root p) t) h
    (result E own h (root p) t g data xs cap d).
Proof.
  intros E own [[M c] [A n] [B m] op q] j args p d t g data xs cap Method At Safe.
  set (h := HStore (State M c) (State A n) (State B m) op q) in *.
  destruct Method as [p|p v|p j mk d D].
  - eapply bwp_mono; [exact (size_contract E t _ _ _ _ _ M c (State A n) (State B m) op q At)|].
    intros ns u r (-> & -> & ->). split; [reflexivity|]. split.
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros;reflexivity|]. split; reflexivity.
    + eexists. split; reflexivity.
  - destruct Safe as [Bound Word].
    eapply bwp_mono; [exact (index_contract E t _ _ _ _ _ _ M c A n B m op q At Word)|].
    intros ns u r (-> & -> & [(Lt & b & -> & ->)|[Out _]]); [|lia].
    split; [reflexivity|]. split.
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros;reflexivity|].
      split; [exact Bound|]. split; reflexivity.
    + eexists. split; [reflexivity|]. unfold handed,NativeCxxHeap.slot.
      now rewrite Nat.eqb_refl,(proj2 (Nat.ltb_lt _ _) Lt).
  - destruct D.
    + eapply bwp_mono; [exact (span_contract E t _ _ _ _ _ M c (State A n) B m op q At)|].
      intros ns u r (-> & -> & ->). split; [reflexivity|]. split.
      * split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros;reflexivity|]. split; reflexivity.
      * eexists. split; [reflexivity|]. destruct data as [b|].
        -- unfold handed,at_cell. cbn [Nat.add]. now rewrite Nat.eqb_refl,Nat.leb_refl.
        -- destruct At as (_ & Le & _ & _ & Zero). cbn in Zero.
           assert (ZeroSize : length xs = 0) by lia. unfold answer. now rewrite ZeroSize.
    + eapply bwp_mono; [exact (pop_back_contract E t _ _ _ _ _ M c (State A n) B m op q At)|].
      intros ns u r [_ Nonempty]. destruct (Nonempty Safe) as (b & -> & -> & -> & -> & Valid).
      split; [reflexivity|]. split.
      * split; [reflexivity|]. split; [reflexivity|].
        split; [apply NativeKernelOrderedTableRotate.map_fst_put|]. split.
        -- intros x Other. apply lookup_put_other. congruence.
        -- exact (conj Safe Valid).
      * eexists. split; reflexivity.
    + eapply bwp_mono; [exact (clear_contract E t _ _ _ _ _ M c (State A n) B m op q At)|].
      intros ns u r (-> & -> & -> & Valid). split; [reflexivity|]. split.
      * split; [reflexivity|]. split; [reflexivity|].
        split; [destruct data; [apply NativeKernelOrderedTableRotate.map_fst_put|reflexivity]|].
        split; [|exact Valid].
        intros x Other. destruct data; [apply lookup_put_other; congruence|reflexivity].
      * eexists. split; reflexivity.
Qed.

Definition stable_at (go : member_continuation) E j args k K own h :=
  exists p d t g data xs cap gs u,
    local_method j args p d /\ buffer_at E t (root p) g data xs cap h /\
    flat_map NativeUnrBufferMachine.question gs = [] /\ R.releases gs = 0 /\
    preserved E own h (root p) t g data xs cap u d /\
    go gs (Action Control) (PRunning (k (answer own h (root p) g xs d)) K own u).

Definition returned prior i sigma pi es E tau :=
  stable_at (resumed_at prior i sigma pi es E tau) E.

Lemma dispatch_at : forall go E tau j args k K own h,
  member_site go E tau j args k K own h -> stable j -> join own j args = JMember ->
  stable_at go E j args k K own h.
Proof.
  intros go E tau j args k K own h [(i & draw & View) [_ Resume]] Kind J.
  destruct (inspected _ _ _ Kind J) as (p & d & Method & Wh).
  destruct (inputs _ _ _ _ _ _ _ _ _ _ _ _ View Method Wh) as (t & g & data & xs & cap & At & Safe).
  set (m := Pending j args k K own h).
  assert (Joint : joint_of (NativeUnrBufferJoin.member E) m =
    Joint (text_of j d own h (root p) t BReturn) (room_of (header F t data (length xs) cap))
      (fun z r => option_map (fun v => (v,own,z)) (handed (root p) g data (length xs) r))).
  { unfold joint_of,m. cbn [p_held p_store p_index p_args]. unfold NativeUnrBufferJoin.member.
    destruct Method as [p|p n|p j mk d D].
    - rewrite size_marked,(proj1 At). cbn [size_mark Marks.mark_role].
      rewrite header_parts_header,Nat2Z.id. reflexivity.
    - rewrite index_marked,(proj1 At). cbn [index_mark Marks.mark_role].
      rewrite header_parts_header,Nat2Z.id. reflexivity.
    - rewrite (proj1 (simple_marked _ _ _ D)),(proj1 At).
      destruct D; cbn [Marks.mark_role]; rewrite header_parts_header,Nat2Z.id; reflexivity. }
  destruct (NativeUnrBufferBound.ends _ _ _ _ _ (contract E own h _ _ _ _ _ _ _ _ _ Method At Safe))
    as (gs & ns & u & r & Run & _ & Silent & Storage & v & -> & Back).
  assert (Body : bruns E (kernel_buffer E) (started_at E m) gs ns
      (NativeUnrBufferBound.finish u (Normal v))).
  { unfold started_at. fold m. now rewrite Joint. }
  assert (Exit : stepP (E,(tau,PInside m (NativeUnrBufferBound.finish u (Normal v)))) =
      Some (Action Control,(E,(tau,PRunning (k (answer own h (root p) g xs d)) K own u)))).
  { unfold stepP, NativeUnrBufferEndpoint.advance, ppace. fold m.
    cbn [fst snd NativeUnrBufferBound.finish parranges pstep pleave].
    rewrite Joint. cbn [j_back]. now rewrite Back. }
  destruct (deliver _ _ _ _ _ _ _ _ _ _ Resume Body Exit) as [Done Paid].
  exists p,d,t,g,data,xs,cap,gs,u. split; [exact Method|]. split; [exact At|].
  split; [now rewrite (bruns_questions _ _ _ _ _ _ Run)|]. split; [|exact (conj Storage Done)].
  pose proof (Paid u eq_refl (or_introl eq_refl)) as Count.
  change (length (R.keys u) + R.releases gs + next (blocks h) =
    length (R.keys h) + next (blocks u)) in Count.
  rewrite (proj1 (proj2 (proj2 Storage))),(proj1 (proj2 Storage)) in Count. lia.
Qed.

Theorem dispatch : forall prior i sigma pi es E tau j args k K own h,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (at_host E tau (PRunning (Invoke j args k) K own h)) ->
  stable j -> join own j args = JMember -> returned prior i sigma pi es E tau j args k K own h.
Proof.
  intros prior i sigma pi es E tau j args k K own h H s Start Path Kind J.
  exact (dispatch_at _ _ _ _ _ _ _ _ _ (integrated_call _ _ _ _ _ _ _ _ _ _ _ _ _ Start Path J) Kind J).
Qed.
