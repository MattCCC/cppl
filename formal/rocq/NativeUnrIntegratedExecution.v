(* Finish any concrete prefix on its original allocator. A storage
   exception identifies the first unmet need in an actual request. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxAddressSpace NativeKernelFrameBuffer NativeKernelRequestService
  NativeKernelConsultations NativeKernelConsultedPrefix NativeKernelSourceDispatch NativeUnrAdaptive
  NativeSourceOctets KernelEntry NativeObligations NativeUnrFreshHost NativeUnrTarget NativeUnrScope
  NativeUnrMachine NativeUnrHost NativeUnrProgress NativeUnrPlatforms NativeUnrEveryPlatform
  NativeUnrAnswering NativeUnrBufferMachine NativeUnrBufferHost NativeUnrBufferJoin
  NativeUnrBufferContracts NativeUnrKernelMembers NativeUnrBufferEndpoint
  NativeUnrTableNames NativeUnrTableLogic NativeUnrIntegrated NativeUnrIntegratedPolicy
  NativeUnrIntegratedAllocation NativeUnrIntegratedContinuation NativeUnrPublishedHeap.
From CppL Require NativeUnrHistory NativeCxxLogic NativeUnrInputBoxes NativeUnrPrimitiveReads
  NativeUnrRetirement NativeUnrMemberOrders NativeUnrRelocationOrder
  NativeUnrPrimitiveMaximum NativeUnrPrimitiveOperands NativeUnrPrimitiveEntry
  NativeUnrPrimitiveReferences NativeUnrPrimitiveAlgorithms NativeCxxHeap NativeCxxHeapLogic
  NativeUnrSpecialStores NativeUnrCallCoverage NativeUnrIntegratedOrder NativeUnrBufferReply
  NativeUnrFrameRepresentation NativeUnrFrameHistory NativeUnrFramePlacement NativeUnrFrameCleanup.
From CppL Require NativeUnrFrameGrowth NativeUnrFrameAppend NativeUnrFrameScope NativeUnrFrameStable.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation named := NativeUnrEveryPlatform.answered.

(* F includes the capacities read from the headers. The allocator
   asked for the bytes and alignment in the trace is E. *)
Definition refused_at E F fs ex :=
  exists op part pre d tail,
    In (RequestAt op part (pre ++ d :: tail)) fs /\
    serve F op part pre = None /\
    let j := final_ask F op part pre in
    match demand_of F op d with
    | Enough => False
    | Invalid a l => ex = invalid_length F op d a l /\ (l < a)%Z /\ limit_of F l
    | Ask r =>
        (ex = StorageFailure (bytes r, difference_max) /\ (difference_max < bytes r)%Z) \/
        (ex = AllocationFailure /\ valid_request r /\ refuses E op j r = true /\
          consultations F op part (pre ++ d :: tail) = consultations F op part pre ++ [(j,r)])
    end.

Local Lemma physical_failure : forall E F fs ex, refuses F = refuses E ->
  caused F fs ex -> refused_at E F fs ex.
Proof.
  intros E F fs ex Eq (op & part & ds & Event & Failed).
  destruct (first_refusal _ _ _ _ _ Failed) as (pre & d & tail & -> & Paid & Bad).
  exists op,part,pre,d,tail. split; [exact Event|]. split; [exact Paid|].
  cbn [serve] in Bad. destruct (demand_of F op d) as [a l| |r] eqn:Ask; [|discriminate|].
  - injection Bad as <-. exact (conj eq_refl (invalid_exceeds _ _ _ _ _ Ask)).
  - destruct (Z.ltb_spec difference_max (bytes r)) as [Large|Fit].
    + injection Bad as <-. left. now split.
    + destruct (refuses F op (final_ask F op part pre) r) eqn:Refusal; [|discriminate].
      injection Bad as <-. right. split; [reflexivity|]. split.
      * destruct (demand_sized _ _ _ _ Ask) as [Bound Aligned]. split; [lia|exact Aligned].
      * split; [now rewrite <- Eq|]. rewrite consultation_append, Paid. cbn [consultations].
        now rewrite Ask, (proj2 (Z.ltb_ge _ _) Fit), Refusal.
Qed.

(* A successful request accounts for every consultation in program
   order. Even the original, unbounded refusal policy granted each
   one. A failure identifies the first unmet need of this very step. *)
Definition paid E op part ds :=
  let A := allocator E in
  match serve A op part ds with
  | Some e => refused_at A A [RequestAt op part ds] e
  | None =>
      part + length (consultations A op part ds) = final_ask A op part ds /\
      forall n j r, nth_error (consultations A op part ds) n = Some (j,r) ->
        j = part + n /\ valid_request r /\ (bytes r < block_limit)%Z /\ refuses E op j r = false
  end.

Local Lemma paid_here : forall E op part ds, paid E op part ds.
Proof.
  intros E op part ds. unfold paid. set (A := allocator E).
  destruct (serve A op part ds) as [e|] eqn:Granted.
  - apply physical_failure; [reflexivity|]. exists op,part,ds. now split; [left|].
  - split; [exact (successful_count _ _ _ _ Granted)|]. intros n j r At.
    split; [exact (consultation_order _ _ _ _ _ _ At)|].
    destruct (proj1 (consulted_exact _ _ _ _ _ _) (nth_error_In _ _ At))
      as (pre & d & tail & -> & Paid & Demand & Small & ->).
    destruct (serve_prefix _ _ _ _ _ Granted) as [_ Tail].
    cbn [serve] in Tail. rewrite Demand, (proj2 (Z.ltb_ge _ _) Small) in Tail.
    destruct (refuses A op (final_ask A op part pre) r) eqn:Reply; [discriminate|].
    pose proof (granted_bytes _ _ _ _ (allocator_space E) Reply) as Bound.
    split.
    + destruct (demand_sized _ _ _ _ Demand) as [Size Align]. split; [lia|exact Align].
    + split; [exact Bound|]. rewrite <- (bounded_same E _ _ _ Bound). exact Reply.
Qed.

Local Abbreviation stock := NativeCxxHeap.slot.
Local Abbreviation available := NativeCxxHeap.vacant.
Local Abbreviation unused_slot := NativeCxxHeap.is_vacant.

Definition acquired E t n h :=
  let A := allocator E in let b := next (blocks h) in
  let g := claimed t n h in
  (0 <= n /\ n * object_size A t < block_limit)%Z /\
  lookup b (memory (blocks h)) = None /\ numbered g /\
  lookup b (memory (blocks g)) = Some (Cell 0 (VVec t (List.repeat available (Z.to_nat n)))) /\
  forall a, a <> b -> lookup a (memory (blocks g)) = lookup a (memory (blocks h)).

Local Lemma fresh_block : forall E t n h, let A := allocator E in
  numbered h -> serve A (operation h) (asked h) [Slots t (object_size A t) n] = None ->
  acquired E t n h.
Proof.
  intros E t n h A Names Ok. unfold acquired. split.
  - cbn [serve demand_of] in Ok.
    destruct (Z.ltb_spec (n * object_size A t) 0) as [Neg|Pos]; [discriminate|].
    destruct (Z.ltb size_max (n * object_size A t)) eqn:Large; [discriminate|].
    cbn [orb bytes] in Ok.
    destruct (Z.ltb difference_max (n * object_size A t)); [discriminate|].
    destruct (refuses A (operation h) (asked h) (array A t n)) eqn:Reply.
    + unfold array in Reply. rewrite Reply in Ok. discriminate.
    + split; [pose proof (object_positive A t); nia|].
      exact (granted_bytes _ _ _ _ (allocator_space E) Reply).
  - split.
    + destruct (lookup (next (blocks h)) (memory (blocks h))) as [cl|] eqn:Get; [|reflexivity].
      exact (False_rect _ (Nat.lt_irrefl _ (proj2 Names _ _ Get))).
    + split; [exact (numbered_claimed t n h Names)|].
      split; [apply NativeCxxHeapLogic.lookup_cons_eq|].
      intros a Diff. apply NativeCxxHeapLogic.lookup_cons_ne. exact Diff.
Qed.

(* Block names cannot be reused after deallocation. Follow the
   actual member continuation through subsequent calls and unwind. *)
Definition absent b p :=
  match p with
  | PRunning _ _ _ h | PUnwound _ _ _ h
  | PInside _ (BRunning _ _ h) | PInside _ (BUnwound _ _ h)
  | PInside _ (BStopped (Returned h _)) | PInside _ (BStopped (Raised h _)) =>
      lookup b (memory (blocks h)) = None
  | _ => True end.

Local Lemma retired_forever : forall b g, numbered g -> b < next (blocks g) ->
  lookup b (memory (blocks g)) = None ->
  forall E rho m k K es y, walk point event stepP (E,(rho,PInside m (BRunning k K g))) es y ->
    absent b (snd (snd y)).
Proof.
  intros b g Names Before Empty E rho m k K es y Run.
  assert (Expired : NativeUnrTableStable.past b (blocks g)).
  { split; [exact Before|]. intros At. destruct (named_in _ _ At) as [cl Read]. congruence. }
  assert (Gone : forall h, Storage.since g h -> lookup b (memory (blocks h)) = None).
  { intros h [_ Past]. destruct (lookup b (memory (blocks h))) as [cl|] eqn:Read; [|reflexivity].
    exfalso. apply (proj2 (Past _ Expired)).
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Read)). }
  pose proof (proj2 (NativeUnrPublishedHeap.numbered_walk _ _ _ Run Names) g
    (conj (ScopeHistory.Idle _) (fun _ H => H))) as Later.
  destruct (snd (snd y)) as [| |m1 [| |[| | |]]|]; first [exact I|exact (Gone _ Later)].
Qed.

Definition released p n h g :=
  exists b t gen xs,
    p = VPtr (Some (stock b 0)) /\ lookup b (memory (blocks h)) = Some (Cell gen (VVec t xs)) /\
    Z.of_nat (length xs) = n /\ forallb unused_slot xs = true /\
    client g = client h /\ autos g = autos h /\ next (blocks g) = next (blocks h) /\
    numbered g /\ lookup b (memory (blocks g)) = None /\
    (forall a, a <> b -> lookup a (memory (blocks g)) = lookup a (memory (blocks h))) /\
    forall E rho m k K es y, walk point event stepP (E,(rho,PInside m (BRunning k K g))) es y ->
      absent b (snd (snd y)).

Local Lemma free_block : forall p n h g, numbered h -> freed p n h = Some g -> released p n h g.
Proof.
  intros p n h g Names Given.
  pose proof (numbered_freed _ _ _ _ Given Names) as Later. unfold freed in Given.
  repeat match type of Given with context [match ?x with _ => _ end] =>
    destruct x eqn:?; try discriminate Given end.
  injection Given as <-.
  match goal with
  | Read : lookup ?b _ = Some (Cell ?gen (VVec ?t ?xs)),
    Ok : (_ && _)%bool = true, Gone : NativeCxxHeap.remove_cell _ _ = Some _ |- _ =>
     exists b,t,gen,xs; apply andb_true_iff in Ok as [Count Clear]; apply Z.eqb_eq in Count;
     split; [reflexivity|]; split; [exact Read|]; split; [exact Count|]; split; [exact Clear|];
     split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [exact Later|];
     pose proof (proj2 Names _ _ Read) as Before;
     match goal with |- ?U /\ _ =>
       assert (Empty : U) by
         (cbn [blocks memory]; rewrite (remove_cell_is _ _ _ Gone),
            (NativeUnrSpecialStores.drop_cleared _ _ (proj1 Names));
          apply NativeUnrSpecialStores.lookup_cleared_in; now left)
     end;
     split; [exact Empty|]; split; [|exact (retired_forever _ _ Later Before Empty)];
     intros a Diff; cbn [blocks memory]; rewrite (remove_cell_is _ _ _ Gone);
     now apply NativeCxxHeapLogic.lookup_drop_other
  end.
Qed.

(* Check the concrete request before it either resumes its continuation
   or begins unwinding. The same allocator handles the client and the
   calls in the member machine. *)
Definition storage prior i sigma pi es u :=
  let E := environment i in let A := allocator E in
  let G := integrated prior in let s := launch i sigma pi in
  match u with
  | Calling _ _ _ _ => True
  | Within _ (P,(rho,p)) =>
      let follows := fun event q => NativeUnrTarget.path G s (es ++ [event]) (Within point (P,(rho,q))) in
      P = A /\ match p with
      | PRunning (Acquire ds k) K own h =>
          let n := next (client h) in
          let stop := match serve A n 0 ds with
            | None => PRunning k K own (ticked h)
            | Some e => PUnwound e K own (ticked h) end in
          pi n = reply_at A n /\ serve (environment (named i pi)) n 0 ds = serve A n 0 ds /\
          paid E n 0 ds /\ follows (RequestAt n 0 ds) stop
      | PRunning (Invoke j args k) K own h =>
          (j = 83%positive -> built_frame prior i sigma pi es P rho args k K own h) /\
          (j = 88%positive -> join own 88 args = JMember ->
            NativeUnrFrameCleanup.disposed prior i sigma pi es P rho args k K own h) /\
          (j = 95%positive -> join own 95 args = JMember ->
            NativeUnrFrameGrowth.capacity prior i sigma pi es P rho args k K own h) /\
          ((j = 96 \/ j = 97)%positive -> join own j args = JMember ->
            NativeUnrFrameAppend.appended prior i sigma pi es P rho j args k K own h) /\
          (NativeUnrFrameStable.stable j -> join own j args = JMember ->
            NativeUnrFrameStable.returned prior i sigma pi es P rho j args k K own h)
      | PInside m (BRunning (BAcquire ds k) K h) =>
          let n := next (client h) in
          let stop := match serve A n 0 ds with
            | None => BRunning k K (ticked h)
            | Some e => BUnwound e K (ticked h) end in
          paid E n 0 ds /\ follows (RequestAt n 0 ds) (PInside m stop)
      | PInside m (BRunning (BClaim t n k) K h) =>
          let ds := [Slots t (object_size A t) n] in
          let op := operation h in let part := asked h in
          let follow := fun q => follows (RequestAt op part ds) (PInside m q) in
          paid E op part ds /\
          match serve A op part ds with
          | Some e => follow (BUnwound e K (refused h))
          | None => acquired E t n h /\
              follow (BRunning (k (VPtr (Some (stock (next (blocks h)) 0)))) K (claimed t n h))
          end
      | PInside m (BRunning (BFree ptr n k) K h) =>
          exists g, freed ptr n h = Some g /\ released ptr n h g /\
            follows (Action Release) (PInside m (BRunning k K g))
      | _ => True
      end
  end.

Local Lemma allocation : forall prior f i sigma pi es u,
  let G := integrated prior in let s := launch i sigma pi in
  start G source_octets f s -> NativeUnrTarget.path G s es u -> storage prior i sigma pi es u.
Proof.
  intros prior f i sigma pi es [|[P [rho p]]] G s Begin Path; [exact I|].
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Begin Path)
    as (gs & -> & Sym & Ow & Fit & _ & [_ All] & Walk).
  assert (Pub : f = symbol i) by (destruct i; exact (eq_sym Sym)). clear Sym. subst f.
  destruct (All _ _ Walk) as (_ & d & [Eq _] & _). cbn [fst] in Eq.
  assert (Bound : P = allocator (environment i)) by (destruct i; exact Eq).
  unfold storage. split; [exact Bound|]. clear Eq. subst P.
  set (A := allocator (environment i)) in *.
  pose proof (proj1 (resident_prefix prior _ _ _ _ Begin Path)) as Names.
  pose proof (fun e z => NativeUnrCallCoverage.client_step prior _ _ _ _ _ e z Begin Path) as Next.
  destruct p as [c K own h| |m x|]; [destruct c| |destruct x as [b K h| |]|]; try exact I.
  - match type of Path with context [Acquire ?ds ?k] => rename ds into needs; rename k into go end.
    set (n := next (client h)).
    set (stop := match serve A n 0 needs with
      | None => PRunning go K own (ticked h)
      | Some e => PUnwound e K own (ticked h) end).
    assert (Step : stepP (A,(rho,PRunning (Acquire needs go) K own h)) =
      Some (RequestAt n 0 needs,(A,(rho,stop)))) by reflexivity.
    destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Begin (proj2 (Next _ _ Step)))
      as (more & Eq & _ & _ & _ & _ & _ & Extend).
    cbn [app] in Eq. injection Eq as <-.
    destruct (All _ _ Extend) as (fs & out & _ & _ & Trace).
    assert (Reply : pi n = reply_at A n).
    { refine (NativeUnrIntegratedOrder.last_reply _ _ _ Walk _ _ _ _ _ _ _
        (first _ _ Ow Fit) Trace _).
      unfold stop. destruct (serve A n 0 needs); exact (Nat.lt_succ_diag_r n). }
    split; [exact Reply|]. split.
    + rewrite answered_environment. exact (NativeUnrBufferReply.reply_serves A pi n Reply 0 needs).
    + exact (conj (paid_here _ _ _ _) (proj2 (Next _ _ Step))).
  - split.
    + intro Entry. rewrite Entry in Path. exact (frame_construction prior _ _ _ _ _ _ _ _ _ _ _ Begin Path).
    + split.
      * intro Entry. rewrite Entry in Path.
        exact (NativeUnrFrameCleanup.destruction prior _ _ _ _ _ _ _ _ _ _ _ Begin Path).
      * split.
        -- intro Entry. rewrite Entry in Path.
           exact (NativeUnrFrameGrowth.reserve prior _ _ _ _ _ _ _ _ _ _ _ Begin Path).
        -- split.
           ++ exact (NativeUnrFrameAppend.push_back prior _ _ _ _ _ _ _ _ _ _ _ _ Begin Path).
           ++ exact (NativeUnrFrameStable.dispatch prior _ _ _ _ _ _ _ _ _ _ _ _ Begin Path).
  - destruct b; try exact I;
      unfold stepP, advance, ppace in Next;
      cbn [fst snd pstep pleave bstep NativeUnrBufferMachine.perform parranges] in Next.
    + split; [apply paid_here|].
      match goal with |- context [serve ?A ?op ?j ?ds] =>
        destruct (serve A op j ds) as [e|] eqn:Reply end.
      * exact (proj2 (Next _ _ eq_refl)).
      * split; [exact (fresh_block _ _ _ _ Names Reply)|exact (proj2 (Next _ _ eq_refl))].
    + match type of Next with context [freed ?r ?n ?h] =>
        destruct (freed r n h) as [g|] eqn:Free end.
      * exists g. exact (conj eq_refl (conj (free_block _ _ _ _ Names Free) (proj2 (Next _ _ eq_refl)))).
      * exact (False_rect _ (proj1 (Next _ _ eq_refl))).
    + split; [apply paid_here|].
      match goal with |- context [serve ?A ?op ?j ?ds] =>
        destruct (serve A op j ds) as [e|] eqn:Reply;
        exact (proj2 (Next _ _ eq_refl)) end.
Qed.

(* A pending member keeps the caller's entry image. Its local relocation
   can temporarily split the elements between two allocations. *)
Definition frame_layout (u : stage point) :=
  match u with
  | Within _ (E,(_,PRunning _ _ own h))
  | Within _ (E,(_,PUnwound _ _ own h)) => NativeUnrFrameRepresentation.images E own h
  | Within _ (E,(_,PInside m _)) => NativeUnrFrameRepresentation.images E (p_held m) (p_store m)
  | _ => True
  end.

Local Lemma frame_images : forall prior f i sigma pi es u,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets f s -> NativeUnrTarget.path H s es u -> frame_layout u.
Proof.
  intros prior f i sigma pi es [|[E [rho p]]] H s Start Path; [exact I|].
  destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Start Path)
    as (gs & _ & _ & _ & _ & _ & [_ All] & W).
  destruct (All _ _ W) as (_ & [tau d] & [Eq [_ [_ [[_ Seen] _]]]] & _).
  cbn [fst] in Eq. subst E. cbn [snd] in Seen.
  destruct p; try exact I; apply NativeUnrFrameRepresentation.represented;
    inversion Seen; subst; match goal with Ht : tidy _ _ _ |- _ => exact (proj1 Ht) end.
Qed.

Definition checked_growth (u : stage point) :=
  match u with
  | Within _ (E,(_,PRunning (Invoke j args _) _ own h)) =>
      addressable E /\
      (join own j args = JMember -> (j = 95 \/ j = 96 \/ j = 97)%positive ->
        exists p a t g data xs cap,
          args = [RLoc p;a] /\ buffer_at E t (root p) g data xs cap h /\
          let n := if Pos.eqb j 95 then count_at own h a else S (List.length xs) in
          (Z.of_nat n <= max_size E t /\ Z.of_nat n <= max_frame (object_size E t))%Z)
  | _ => True
  end.

Local Lemma through : forall H a es b gs c, NativeUnrTarget.path H a es b ->
  NativeUnrTarget.path H b gs c -> NativeUnrTarget.path H a (es ++ gs) c.
Proof.
  intros * Run. induction Run; cbn [app]; intros Rest; [exact Rest|econstructor; eauto].
Qed.

Definition finished prior f i sigma pi es u :=
  let H := integrated prior in
  let E := allocator (environment i) in let rho := fixed_by E pi in
  let j := named i rho in let F := environment j in
  let b := launch i sigma rho in
  checked_growth u /\ memory_at u /\ frame_layout u /\
  NativeUnrFrameHistory.accounted prior i sigma es u /\
  NativeUnrFramePlacement.addresses prior i sigma es u /\ storage prior i sigma pi es u /\
  NativeUnrFrameScope.closed prior i sigma pi es u /\
  NativeUnrRetirement.ended es u /\
  NativeUnrMemberOrders.arguments_at prior i sigma pi es u /\
  NativeUnrRelocationOrder.ordered prior i sigma pi es u /\
  NativeUnrPrimitiveReads.initialized prior i sigma pi es u /\
  NativeUnrPrimitiveMaximum.converted prior i sigma pi es u /\
  NativeUnrPrimitiveOperands.supplied prior i es u /\
  NativeUnrPrimitiveEntry.guarded prior i sigma pi es u /\
  NativeUnrPrimitiveReferences.references prior i es u /\
  NativeUnrPrimitiveAlgorithms.calls prior i sigma pi es u /\
  start H source_octets f b /\
  addressable F /\ refuses F = refuses E /\ turn F = turn (environment i) /\
  exists tail z t r,
    let trace := es ++ tail in let o := observed t r in
    NativeUnrTarget.path H u tail z /\ NativeUnrTarget.path H b trace z /\
    observe_exit H z = Some o /\ post (named i pi) trace o /\ post j trace o /\
    (forall n, next (store_at (prepare prior i)) <= n < next t -> rho n = pi n) /\
    (exists fs picks own h, trace = fs ++ [last_action r] /\
      NativeUnrTarget.path H b fs (Within point (leaving E picks own h r)) /\
      NativeUnrFrameHistory.accounted prior i sigma fs (Within point (leaving E picks own h r)) /\
      numbered h /\ t = client h /\ NativeCxxLogic.below (next t) (memory t) /\
      (forall a cl, In (a,cl) (memory t) -> own a = false) /\
      NativeUnrInputBoxes.inputs j h /\ retained_on j t h /\
      (forall a, In (EndCell a) trace -> NativeUnrTableStable.past a t) /\
      NativeUnrPublishedHeap.transfers prior j t r h /\
      match r with Normal _ => True | Thrown ex => refused_at E F fs ex end) /\
    exists v, retained j t = Some v /\
      forall past k picks, context_given k = v -> owed k -> fit (environment k) ->
      exists answer, let next := integrated past in let call := launch k picks answer in
        start next source_octets (symbol k) call /\ completes next (named k answer) call.

(* Any reached prefix can be finished, even during recursive evaluation
   or cleanup. Both observations are of that same physical execution. *)
Theorem execute : forall prior,
  let H := integrated prior in
  m7 H /\
  forall f i sigma pi es u,
    let s := launch i sigma pi in
    start H source_octets f s -> NativeUnrTarget.path H s es u ->
    finished prior f i sigma pi es u.
Proof.
  intros prior H. pose proof (integrated_refined prior) as M. split; [exact M|].
  intros f i sigma pi es u s Begin Prefix. unfold finished.
  set (E := allocator (environment i)). set (j := named i (fixed_by E pi)).
  destruct (allocator_label prior _ _ _ _ Begin) as (Start & Addr & Refuse & Turn & _ & Agrees & Same).
  split.
  { destruct u as [|[P [tau [c K own h| | |]]]]; try exact I.
    destruct c; try exact I. exact (frame_length prior _ _ _ _ _ _ _ _ _ _ _ Begin Prefix). }
  split; [exact (memory_prefix prior _ _ _ _ Begin Prefix)|].
  split; [exact (frame_images prior _ _ _ _ _ _ Begin Prefix)|].
  pose proof (NativeUnrFrameHistory.prefix prior _ _ _ _ _ _ Begin Prefix) as Ledger.
  split; [exact Ledger|]. split; [exact (NativeUnrFramePlacement.prefix _ _ _ _ _ Ledger)|].
  split; [exact (allocation prior _ _ _ _ _ _ Begin Prefix)|].
  split.
  { destruct (original prior _ _ Begin) as (arg & Entry & Symbol & _).
    change (Some (named i pi) = Some arg) in Entry. injection Entry as <-.
    assert (At : symbol i = f) by (destruct i; exact Symbol).
    rewrite <- At in Begin. exact (NativeUnrFrameScope.both prior _ _ _ _ _ Begin Prefix). }
  split; [exact (NativeUnrRetirement.prefix prior _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrMemberOrders.both_orders prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrRelocationOrder.both_orders prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrPrimitiveReads.by_value prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrPrimitiveMaximum.both prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrPrimitiveOperands.early prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrPrimitiveEntry.invocation prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrPrimitiveReferences.forward_at prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact (NativeUnrPrimitiveAlgorithms.algorithms prior _ _ _ _ _ _ Begin Prefix)|].
  split; [exact Start|]. split; [exact Addr|]. split; [exact Refuse|]. split; [exact Turn|].
  destruct (original prior _ _ Begin) as (a & _ & Symbol & _).
  assert (Pub : f = entry_point \/ f = define_point)
    by (rewrite <- Symbol; destruct a; first [left; reflexivity|right; reflexivity]).
  destruct (proj2 (proj1 M f Pub) _ Begin) as (x & Args & _ & _ & Done).
  change (Some (named i pi) = Some x) in Args. injection Args as <-.
  destruct (continuation_exists _ _ _ Done _ _ Prefix) as (tail & [|y] & o & Rest & Exit & Post);
    [discriminate Exit|].
  pose proof (through _ _ _ _ _ _ Prefix Rest) as Taken.
  pose proof (proj1 (Same _ y) Taken) as Full.
  destruct (caller_exit prior _ _ _ _ _ Start Full Exit) as
    (x & Read & New & t & r & -> & fs & P & picks & own & h & Length & Last & Names & Store & Low & Free & Inputs & Cause).
  change (Some j = Some x) in Read. injection Read as <-.
  exists tail,(Within point y),t,r. cbv zeta.
  split; [exact Rest|]. split; [exact Full|]. split; [exact Exit|].
  split; [exact Post|]. split; [exact New|]. split.
  { pose proof (Agrees _ _ Taken) as All.
    destruct y as [G [sigma' [| | |o]]]; try discriminate Exit.
    injection Exit as ->. destruct r; exact All. }
  split.
  - destruct (NativeUnrIntegrated.inside prior _ _ _ _ _ _ Start Last)
      as (gs & _ & _ & _ & _ & _ & [_ All] & W).
    destruct (All _ _ W) as (_ & d & [Platform _] & _).
    assert (Eq : P = E) by (destruct i; exact Platform). subst P.
    exists fs,picks,own,h. split; [exact Length|]. split; [exact Last|].
    split; [exact (NativeUnrFrameHistory.prefix prior _ _ _ _ _ _ Start Last)|].
    split; [exact Names|]. split; [exact Store|]. split; [exact Low|].
    split; [exact Free|]. split; [exact Inputs|].
    split; [exact (retained_context _ _ t r h New Names Low)|].
    split; [exact (NativeUnrRetirement.release_end prior _ _ _ _ _ _ _ _ _ _ Start Length Last Store)|].
    split.
    + exact (transfer_exit prior _ _ j _ _ t r fs E picks own h
        Start eq_refl Full Exit Length Last Names Store Low).
    + destruct r; [exact I|]. apply (physical_failure _ _ _ _ Refuse).
      clear - Cause. cbn iota in Cause. tauto.
  - destruct (continue_after prior _ _ j _ _ _ Start eq_refl Full Exit)
      as (_ & t' & v & State & Get & _ & Next).
    assert (Eq : t = t') by (destruct r; now injection State). subst t'.
    exists v. exact (conj Get Next).
Qed.
