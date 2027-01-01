(* A named const object or lvalue reference selects the copy. Preserve
   the source and justify the fresh result storage or its cleanup at
   the actual request that failed. *)
From Stdlib Require Import List String ZArith Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree NativeUnrSpecialLibrary
  NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialStores
  NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialContext
  NativeUnrSpecialAcceptanceStorage NativeUnrSpecialAcceptance NativeUnrValueMoves NativeUnrReturnMoves.
From CppL Require NativeUnrBufferContracts NativeUnrSpecialBoxAssign NativeUnrSpecialRecovery.
From CppL Require NativeUnrMemberHistory NativeUnrRepeatedPublication NativeUnrCapabilityMove.
Module R := NativeUnrMemberHistory.
Module Log := NativeUnrRepeatedPublication.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

Definition copy_exit E h l v w (cells : list nat) ns t (y : ending hcontrol) :=
  let c := next (client h) in
  ns = looked l w ++ spelled E c v /\ rested h t /\
  next (client t) = NativeUnrBufferContracts.copy_clock c v /\
  match gives E c v v, y with
  | Normal _, Normal (HReturn (HVal u)) =>
      enlarged (List.length cells) h t /\
      stands eq (memory (blocks t)) v u (seq (next (blocks h)) (List.length cells))
  | Thrown e, Thrown f => e = f /\ restored h t
  | _, _ => False
  end.

Lemma copied_shape : forall ty v w M u cells, value_shape ty v w ->
  stands eq M v u cells -> value_shape ty v u.
Proof.
  intros ty v w M u cells Shape Rep. apply stands_lies in Rep.
  destruct Shape; inversion Rep; subst; constructor; try assumption; discriminate.
Qed.

Lemma into_copy : forall E h l ty v w cells,
  value_shape ty v w -> spot_fetch h l = Some w ->
  stands eq (memory (blocks h)) v w cells -> numbered h ->
  copying v <> CopyMoved -> plain_tables v ->
  twp E kernel_special
    (u <- NativeUnrSpecialSource.into kernel_written B.kernel_shape kernel_layout false ty (HLoc l) ;
     done (HReturn (HVal u))) h (copy_exit E h l v w cells).
Proof.
  intros E h l ty v w cells Shape Read Rep Nu Ok Plain.
  assert (Assoc : forall (m : tprog value) (f : value -> tprog value) (g : value -> tprog hcontrol),
    sequel (sequel m f) g = sequel m (fun u => sequel (f u) g)) by reflexivity.
  unfold NativeUnrSpecialSource.into. rewrite Assoc.
  eapply twp_sequel; [exact (copy_goal_holds eq E h l v w cells Read Rep Nu Ok Plain)|].
  intros ns t y (-> & Rest & Clock & u & -> & Post).
  pose proof (NativeUnrSpecialBoxAssign.gives_case E (next (client h)) v u v) as Case.
  destruct (gives E (next (client h)) v u) as [z|e].
  - destruct Case as [-> Return].
    rewrite (proj2 (shape_cast _ _ _ (copied_shape _ _ _ _ _ _ Shape (proj2 Post)))).
    apply twp_done. unfold copy_exit. rewrite app_nil_r, Return.
    exact (conj eq_refl (conj Rest (conj Clock Post))).
  - unfold copy_exit. rewrite Case.
    exact (conj eq_refl (conj Rest (conj Clock (conj eq_refl Post)))).
Qed.

Definition copied_name h l ty v w cells :=
  forall E T sc p env b,
    (b = B.BLvalue ty l \/ (b = B.BObj ty l /\ constant (par_type p) = true)) ->
    let names := (par_name p, b) :: env in
    let body := named_body false T sc p ty names in
    body = NativeUnrSpecialSource.exec_stmt kernel_names kernel_written B.kernel_shape
      kernel_table_assignment kernel_layout false T sc (ByValue ty) names
      (named (par_name p)) (fun _ => done HNext) /\
    twp E kernel_special body h (copy_exit E h l v w cells).

Theorem named_copy : forall h l ty v w cells,
  value_shape ty v w -> spot_fetch h l = Some w ->
  stands eq (memory (blocks h)) v w cells -> numbered h ->
  copying v <> CopyMoved -> plain_tables v -> copied_name h l ty v w cells.
Proof.
  intros h l ty v w cells Shape Read Rep Nu Ok Plain E T sc p env b [->|[-> Const]].
  all: cbn zeta; rewrite ?reference_result, ?named_result, ?Const; split;
    [cbn [named NativeUnrSpecialSource.exec_stmt NativeUnrSpecialSource.eval];
     unfold NativeUnrSpecialSource.name; cbn [NativeCxxParser.assoc]; now rewrite String.eqb_refl|
     exact (into_copy E _ _ _ _ _ _ Shape Read Rep Nu Ok Plain)].
Qed.

Corollary context_copy : forall h l ds r, numbered h ->
  let v := enc_context ds r in
  spot_fetch h l = Some v -> copied_name h l (RClass C_Context) v v [].
Proof.
  intros h l ds r Nu v Read. pose proof (inline_context ds r) as I.
  apply named_copy; [constructor; discriminate|exact Read|exact (inline_stands v I eq _)|exact Nu|
    unfold v; rewrite intact_context; discriminate|exact (proj1 I)].
Qed.

(* The const parameter and the lvalue reference copy the same payload
   as the mutable return moves, on its existing blocks. *)
Lemma copied_payload : forall wrapper P r p h l cells,
  let v := wrapped wrapper (payload P r true) in
  let w := wrapped wrapper (C.acceptance_object p r true) in
  numbered h -> spot_fetch h l = Some w ->
  stands eq (memory (blocks h)) v w cells ->
  copied_name h l (result_type wrapper) v w cells.
Proof.
  intros wrapper P r p h l cells v w Nu Read Rep.
  destruct (NativeUnrSpecialRecovery.payload_copy P r true) as [Ok Plain].
  apply named_copy; [destruct wrapper; constructor; discriminate|exact Read|exact Rep|exact Nu| |].
  - destruct wrapper; change (copying (payload P r true) <> CopyMoved); rewrite Ok; discriminate.
  - destruct wrapper; exact Plain.
Qed.

Theorem publication_copy : forall c result v h, publication c result v ->
  exists P n z p, let r := revision c in
    result = RVal (wrapped true (payload P r true)) /\
    C.claim (payload P r true) = Some (v,r) /\
    enlarged n h z /\ (numbered h -> numbered z) /\
    forall wrapper t l, let cells := seq (next (blocks h)) n in
      let w := wrapped wrapper (C.acceptance_object p r true) in
      numbered t -> spot_fetch t l = Some w ->
      (forall a, In a cells -> lookup a (memory (blocks t)) = lookup a (memory (blocks z))) ->
      copied_name t l (result_type wrapper) (wrapped wrapper (payload P r true)) w cells.
Proof.
  intros c result v h Pub.
  destruct (publication_move _ _ _ h Pub) as (P & n & z & p & Eq & Claim & G & N & Run).
  exists P, n, z, p. split; [exact Eq|]. split; [exact Claim|]. split; [exact G|]. split; [exact N|].
  intros wrapper t l cells w Nu Read Same.
  apply copied_payload; [exact Nu|exact Read|].
  apply lies_stands. eapply lies_frame; [exact Same|].
  exact (stands_lies _ _ _ _ _ (proj1 (proj1 (Run wrapper (machine c)) false eq))).
Qed.

(* The logical caller keeps the object in a cell. On a copied
   CheckResult this is the active Acceptance, without its wrapper. *)
Definition recorded s x E n failure :=
  (forall d, NativeCxxMachine.copy E x d s = Some (R.copied_to s x n failure)) /\
  forall a g keep, lookup a (memory s) = Some (Cell g x) ->
    (keep = true -> failure = None) ->
    let u := R.after_copy s x n keep in R.member_history s u /\
    forall t seen, Log.checked_since t seen s -> Log.checked_since t seen u.

Lemma record_copy : forall h v s x E n failure,
  (v = x \/ v = wrapped true x) -> next (client h) = next s ->
  copying v = CopyOk ->
  n = NativeUnrBufferContracts.copy_clock (next (client h)) v ->
  failure = match gives E (next (client h)) v v with Normal _ => None | Thrown ex => Some ex end ->
  recorded s x E n failure.
Proof.
  intros h v s x E n failure Shape Clock Ok -> ->.
  assert (Run : forall d, NativeCxxMachine.copy E x d s =
    Some (R.copied_to s x (NativeUnrBufferContracts.copy_clock (next (client h)) v)
      match gives E (next (client h)) v v with Normal _ => None | Thrown ex => Some ex end)).
  { intros d. assert (Good : copying x <> CopyMoved).
    { destruct Shape as [->| ->]; change (copying x = CopyOk) in Ok; congruence. }
    rewrite (library_copy E x d s Good), Clock.
    pose proof (NativeUnrSpecialBoxAssign.gives_case E (next s) v v x) as Case.
    replace (gives E (next s) x x) with (gives E (next s) v x)
      by (destruct Shape as [->| ->]; reflexivity).
    replace (NativeUnrBufferContracts.copy_clock (next s) x)
      with (NativeUnrBufferContracts.copy_clock (next s) v)
      by (destruct Shape as [->| ->]; reflexivity).
    destruct (gives E (next s) v v); [rewrite (proj2 Case)|rewrite Case]; reflexivity. }
  split; [exact Run|]. intros a g keep At Save.
  pose proof (R.Duplicate _ E _ a g _ _ _ keep (R.Initial _) At Run Save) as Copy.
  split; [exact Copy|]. intros t seen H. exact (Log.Members _ _ _ _ H Copy).
Qed.

(* The caller sees the move from its cell before the copy. A refusal
   leaves that cell moved from, without a new published object. *)
Definition local_transfer clock v E n failure :=
  forall s p c fs, let x := VObj c fs in
    (v = x \/ v = wrapped true x) -> c <> s_pair ->
    next s = clock -> fetch (memory s) p = Some x ->
    exists M, NativeUnrCapabilityMove.moved_at s p x M /\
      let d := State M clock in
      (forall depth, NativeCxxMachine.copy E x depth d = Some (R.copied_to d x n failure)) /\
      forall a g keep, p = at_cell a -> lookup a (memory s) = Some (Cell g x) ->
        (keep = true -> failure = None) ->
        forall t seen, Log.checked_since t seen s ->
          Log.checked_since t seen (R.after_copy d x n keep).

Lemma record_local : forall h v E n failure,
  copying v = CopyOk ->
  n = NativeUnrBufferContracts.copy_clock (next (client h)) v ->
  failure = match gives E (next (client h)) v v with Normal _ => None | Thrown ex => Some ex end ->
  local_transfer (next (client h)) v E n failure.
Proof.
  intros h v E n failure Ok Clock Failed s p c fs x Shape Pair Time Read.
  destruct (NativeUnrCapabilityMove.obtain_at s p x Read eq_refl eq_refl)
    as [M Move]; [intros a b H; injection H as Eq _; contradiction|].
  pose proof (proj1 (record_copy h v (State M (next (client h))) x E n failure
    Shape eq_refl Ok Clock Failed)) as Run.
  exists M. split; [exact Move|]. split; [exact Run|].
  intros a g keep -> At Save t seen Past. rewrite <- Time in Run |- *.
  eapply Log.CopyLocal; [exact Past|exact At|exact Move|exact Run| |exact Save].
  rewrite Time, Clock. unfold NativeUnrBufferContracts.copy_clock.
  destruct (NativeUnrBufferContracts.copy_asks v); [apply Nat.le_succ_diag_r|reflexivity].
Qed.

(* The same copy runs when returning a reference or an owning
   parameter. In the latter case the old blocks are retired at exit. *)
Definition copy_effect h v (cells : list nat) (read : heap -> value -> list nat -> Prop)
    (after : platform -> nat -> option exception_kind -> Prop) E es t r :=
  let fresh := seq (next (blocks h)) (List.length cells) in
  rested h t /\
  (forall a, a < next (blocks h) -> lookup a (memory (blocks t)) = lookup a (memory (blocks h))) /\
  match r with
  | Normal (HReturn (HVal u)) =>
      (forall d, NativeCxxMachine.copy E v d (client h) = Some (Returned (client t) v)) /\
      after E (next (client t)) None /\
      enlarged (List.length cells) h t /\ stands eq (memory (blocks t)) v u fresh /\
      read (memory (blocks t)) u fresh /\
      forall g G, reach E kernel_special (TRunning (TDelete u g) G t)
        (fun ns y => ns = [] /\ exists z, y = TRunning g G z /\ restored h z /\ numbered z /\
          client z = client t /\ autos z = autos t)
  | Thrown ex =>
      (forall d, NativeCxxMachine.copy E v d (client h) = Some (Raised (client t) ex)) /\
      after E (next (client t)) (Some ex) /\ restored h t /\ caused E es ex
  | _ => False
  end.

Lemma finish_copy : forall h v cells read after E es t r initial out q w,
  numbered h ->
  copying v = CopyOk -> (forall M u A, stands eq M v u A -> read M u A) ->
  truns E kernel_special initial es (spelled E (next (client h)) v) out ->
  copy_exit E h (Raw q) v w cells (spelled E (next (client h)) v) t r ->
  after E (next (client t))
    (match gives E (next (client h)) v v with Normal _ => None | Thrown ex => Some ex end) ->
  copy_effect h v cells read after E es t r.
Proof.
  intros h v cells read after E es t r initial out q w Nu Ok Observe Run (_ & Rest & Clock & End) RecordCopy.
  split; [exact Rest|].
  pose proof (NativeUnrSpecialBoxAssign.gives_case E (next (client h)) v v v) as Case.
  assert (Abstract : forall d, NativeCxxMachine.copy E v d (client h) = Some
    match gives E (next (client h)) v v with
    | Normal a => Returned (client t) a | Thrown e => Raised (client t) e end).
  { intros d. rewrite (library_copy _ _ _ _ ltac:(rewrite Ok; discriminate)), <- Clock, <- (proj1 Rest).
    now destruct (client t). }
  destruct (gives E (next (client h)) v v) as [z|ex] eqn:Given;
    destruct r as [[| | |[u|l|l]]|e]; try contradiction End.
  - destruct Case as [-> _]. destruct End as [More Result]. split.
    { intros a Old. exact (enlarged_keeps _ _ _ a More Old). }
    split; [exact Abstract|]. split; [exact RecordCopy|]. split; [exact More|]. split; [exact Result|].
    split; [exact (Observe _ _ _ Result)|].
    exact (NativeUnrSpecialReturn.result_ends _ _ _ _ _ _ Nu More Result).
  - destruct End as [<- Back]. split; [intros; now rewrite (proj1 Back)|].
    split; [exact Abstract|]. split; [exact RecordCopy|]. split; [exact Back|].
    exact (copy_refusal _ _ _ _ _ _ _ _ _ Run eq_refl Ok Given).
Qed.

(* The payload stays at its original place. Its copy owns just the
   fresh blocks, which its destructor returns, even in a nonempty heap. *)
Definition physical_copy h q ty v w cells (read : heap -> value -> list nat -> Prop)
    (after : platform -> nat -> option exception_kind -> Prop) :=
  copied_name h (Raw q) ty v w cells /\
  forall E T sc p env b k K,
    (b = B.BLvalue ty (Raw q) \/ (b = B.BObj ty (Raw q) /\ constant (par_type p) = true)) ->
    let body := named_body false T sc p ty ((par_name p,b) :: env) in
    exists es t r, truns E kernel_special (TRunning (body k) K h) es
      (spelled E (next (client h)) v) (lands k K t r) /\
      Forall defined es /\ numbered t /\
      spot_fetch t (Raw q) = Some w /\ stands eq (memory (blocks t)) v w cells /\
      copy_effect h v cells read after E es t r.

Lemma copy_trace : forall h q ty v w cells read s x,
  (v = x \/ v = wrapped true x) -> next (client h) = next s ->
  numbered h -> spot_fetch h (Raw q) = Some w -> stands eq (memory (blocks h)) v w cells ->
  copying v = CopyOk -> copied_name h (Raw q) ty v w cells ->
  (forall M u A, stands eq M v u A -> read M u A) ->
  physical_copy h q ty v w cells read (recorded s x).
Proof.
  intros h q ty v w cells read s x Shape Time Nu At Source Ok Copy Observe.
  split; [exact Copy|]. intros E T sc p env b k K Binding body.
  destruct (numbered_twp _ _ _ _ _ _ (proj2 (Copy E T sc p env b Binding)) Nu k K)
    as (es & ops & y & Run & Good & t & r & -> & (-> & Rest & Clock & End) & Nt).
  cbn [looked is_seen app] in Run.
  exists es,t,r. split; [exact Run|]. split; [exact Good|]. split; [exact Nt|].
  split.
  { cbn [spot_fetch] in *. now rewrite (proj1 Rest). }
  pose proof (finish_copy h v cells read (recorded s x) E es t r _ _ q w Nu Ok Observe Run
    (conj eq_refl (conj Rest (conj Clock End)))
    (record_copy h v s x E _ _ Shape Time Ok Clock eq_refl)) as Effect.
  split; [|exact Effect]. pose proof (stands_lies _ _ _ _ _ Source) as Rep. apply lies_stands.
  eapply lies_frame; [|exact Rep]. intros a InA.
  exact (proj1 (proj2 Effect) a (proj2 (there_here _ _ _ _ _ Rep Nu a InA))).
Qed.

(* The blocks of an owning parameter precede any newly allocated
   result. Removing the parameter preserves the complete result. *)
Lemma released_copy : forall h d t v w cells n,
  numbered d -> stands eq (memory (blocks d)) v w cells ->
  enlarged n d t ->
  enlarged n (without cells d) (NativeUnrSpecialRecovery.retired h cells t) /\
  forall u, stands eq (memory (blocks t)) v u (seq (next (blocks d)) n) ->
    stands eq (memory (blocks (without cells t))) v u (seq (next (blocks d)) n).
Proof.
  intros h d t v w cells n Nu Held (Clock & xs & Names & More).
  assert (Apart : forall a, In a cells -> a < next (blocks d)).
  { intros a InA. exact (proj2 (there_here _ _ _ _ _ (stands_lies _ _ _ _ _ Held) Nu a InA)). }
  split.
  - split; [exact Clock|]. exists xs. split; [exact Names|].
    change (cleared cells (memory (blocks t)) = xs ++ cleared cells (memory (blocks d))).
    rewrite More. unfold cleared. rewrite filter_app. f_equal.
    apply cleared_none. intros a InA. rewrite <- (app_nil_r xs).
    apply NativeUnrTableClone.lookup_over. rewrite Names, <- in_rev, in_seq.
    specialize (Apart _ InA). lia.
  - intros u Rep. apply lies_stands. eapply lies_frame; [|exact (stands_lies _ _ _ _ _ Rep)].
    intros a Fresh. apply lookup_cleared. intros Old. apply in_seq in Fresh.
    specialize (Apart _ Old). lia.
Qed.

Definition local_body T sc p env q ty :=
  NativeUnrSpecialSource.bind kernel_names kernel_written B.kernel_shape kernel_layout false T
    sc p (HMove (Raw q)) env (named_body false T sc p ty).

Lemma const_scope : forall s a h q ty v w cells,
  value_shape ty v w -> fetch (memory s) a = Some v -> settled_at h (Raw q) w ->
  numbered h -> stands eq (memory (blocks h)) v w cells ->
  movable v = true -> NoDup cells -> copying v = CopyOk -> plain_tables v ->
  forall E T sc p env,
    htyped kernel_names [("T", i_key T)] sc (par_type p) = Some ty ->
    is_reference (par_type p) = false -> constant (par_type p) = true ->
    twp E kernel_special (local_body T sc p env q ty) h (fun ns t r =>
      exists d, received v h (Raw q) w (left_by w) eq cells d /\
        copy_exit E (without cells d) (Raw q) v w cells ns t r).
Proof.
  intros s a h q ty v w cells Shape At Here Nu Rep Mov Nd Ok Plain E T sc p env Ty Val Const.
  destruct (stored_by_value s a v h (Raw q) w eq cells ty Shape At Here Rep Mov Nd) as [_ [Init _]].
  unfold local_body. rewrite (bind_move _ false T sc p _ env _ ty Ty Val).
  eapply twp_sequel; [exact (Init E false)|].
  intros ns d r (-> & -> & Moved).
  assert (Decl : NativeCxxHeap.declared ty w = ty) by (destruct Shape; reflexivity).
  rewrite Decl. eapply NativeUnrSpecialRecovery.owning_local with (v := v) (A := cells); [exact Nd|].
  set (b := pushed w d).
  assert (Held : stands eq (memory (blocks b)) v w cells) by exact (proj1 (proj2 (proj2 (proj2 Moved))) I).
  assert (Nb : numbered b) by exact (proj1 (proj2 (proj2 (proj2 (proj2 Moved))) Nu)).
  pose proof (named_copy b (newest d) ty v w cells Shape (proj1 (settled_newest _ _))
    Held Nb ltac:(rewrite Ok; discriminate) Plain E T sc p env _ (or_intror (conj eq_refl Const))) as Body.
  eapply twp_mono; [exact (numbered_twp _ _ _ _ _ _ (proj2 Body) Nb)|].
  intros ms t y [(-> & (Mem & Autos & Later) & Clock & End) Nt].
  split; [exact Autos|]. split; [exact Later|]. split; [exact Nt|].
  assert (Rest : rested (without cells d) (NativeUnrSpecialRecovery.retired d cells t)).
  { split; [exact Mem|]. split; [reflexivity|]. exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) Later). }
  destruct (gives E (next (client b)) v v) as [z|ex] eqn:Given;
    destruct y as [[| | |[u|l|l]]|e]; try contradiction End.
  - destruct End as [More Result]. split.
    { apply lies_stands. eapply NativeUnrSpecialBoxAssign.lies_enlarged;
        [exact Nb|exact (stands_lies _ _ _ _ _ Held)|exact More]. }
    exists d. split; [exact Moved|]. unfold copy_exit.
    split; [reflexivity|]. split; [exact Rest|]. split; [exact Clock|].
    change (next (client (without cells d))) with (next (client b)). rewrite Given.
    destruct (released_copy d b t v w cells _ Nb Held More) as [G Keep].
    exact (conj G (Keep _ Result)).
  - destruct End as [Eq [Back Time]]. split; [now rewrite Back|].
    exists d. split; [exact Moved|]. unfold copy_exit.
    split; [reflexivity|]. split; [exact Rest|]. split; [exact Clock|].
    change (next (client (without cells d))) with (next (client b)). rewrite Given.
    split; [exact Eq|]. split; [|exact Time].
    change (cleared cells (memory (blocks t)) = cleared cells (memory (blocks b))).
    now rewrite Back.
Qed.

Definition const_return h q ty v w cells read :=
  forall E T sc p env k K,
    htyped kernel_names [("T", i_key T)] sc (par_type p) = Some ty ->
    is_reference (par_type p) = false -> constant (par_type p) = true ->
    exists es d t r, truns E kernel_special (TRunning (local_body T sc p env q ty k) K h)
        es (spelled E (next (client h)) v) (lands k K t r) /\
      Forall defined es /\ numbered t /\ received v h (Raw q) w (left_by w) eq cells d /\
      settled_at t (Raw q) (left_by w) /\
      copy_effect (without cells d) v cells read (local_transfer (next (client h)) v) E es t r.

Theorem bound_copy : forall s a h q ty v w cells read,
  value_shape ty v w -> fetch (memory s) a = Some v -> settled_at h (Raw q) w ->
  numbered h -> stands eq (memory (blocks h)) v w cells ->
  movable v = true -> NoDup cells -> copying v = CopyOk -> plain_tables v ->
  (forall M u A, stands eq M v u A -> read M u A) ->
  const_return h q ty v w cells read.
Proof.
  intros s a h q ty v w cells read Shape At Here Nu Rep Mov Nd Ok Plain Observe E T sc p env k K Ty Val Const.
  pose proof (const_scope s a h q ty v w cells Shape At Here Nu Rep Mov Nd Ok Plain E T sc p env Ty Val Const) as W.
  destruct (numbered_twp _ _ _ _ _ _ W Nu k K)
    as (es & ops & y & Run & Good & t & r & -> & (d & Moved & Post) & Nt).
  destruct (leaves_clocks _ _ _ _ (proj1 Moved)) as (_ & _ & Clock & _).
  destruct Post as (-> & Rest & Copy & End).
  cbn [looked is_seen app without client] in Run.
  exists es,d,t,r. split; [now rewrite Clock in Run|]. split; [exact Good|]. split; [exact Nt|].
  split; [exact Moved|]. split.
  - destruct (proj1 (proj2 Moved)) as [Get Steps]. split; [|exact Steps].
    cbn [spot_fetch] in *. rewrite (proj1 Rest). exact Get.
  - eapply (finish_copy (without cells d) v cells read _ E es t r _ _ q w);
      [|exact Ok|exact Observe|exact Run| |].
    + exact (numbered_without _ d (proj1 (proj2 (proj2 (proj2 (proj2 Moved))) Nu))).
    + exact (conj eq_refl (conj Rest (conj Copy End))).
    + rewrite <- Clock. exact (record_local (without cells d) v E _ _ Ok Copy eq_refl).
Qed.

Definition copied_claim P r M u A :=
  exists a, u = wrapped true a /\ exists p, C.claim a = Some (p,r) /\ stands eq M (enc_of_prop P) p A.

Theorem copy_published : forall P r p h q cells s,
  let v := wrapped true (payload P r true) in
  let w := wrapped true (C.acceptance_object p r true) in
  numbered h -> spot_fetch h (Raw q) = Some w -> stands eq (memory (blocks h)) v w cells ->
  next (client h) = S (next s) ->
  physical_copy h q (result_type true) v w cells (copied_claim P r)
    (recorded (A.born (payload P r true) s) (payload P r true)) /\
  (settled_at h (Raw q) w -> NoDup cells ->
    const_return h q (result_type true) v w cells (copied_claim P r)).
Proof.
  intros P r p h q cells s v w Nu At Rep Time.
  assert (Observe : forall M u A, stands eq M v u A -> copied_claim P r M u A).
  { intros M u A S. destruct u; try contradiction S.
    destruct S as (T & F & B0 & S). subst.
    unfold copied_claim. eexists. split; [reflexivity|].
    eapply NativeUnrSpecialRecovery.recovered_claim. exact (conj eq_refl (conj eq_refl (conj eq_refl S))). }
  destruct (NativeUnrSpecialRecovery.payload_copy P r true) as [Ok Plain].
  split.
  - apply copy_trace; [now right|exact Time|exact Nu|exact At|exact Rep|exact Ok|
      exact (copied_payload true P r p _ _ _ Nu At Rep)|exact Observe].
  - intros Here Nd.
    eapply bound_copy with (s := A.born v s) (a := at_cell (next s));
      [constructor; discriminate| |exact Here|exact Nu|exact Rep|apply movable_payload|
       exact Nd|exact Ok|exact Plain|exact Observe].
    eapply fetch_cell. apply lookup_cons_eq.
Qed.

Theorem copy_context : forall h q ds r, numbered h ->
  let v := enc_context ds r in
  spot_fetch h (Raw q) = Some v ->
  let read := fun (_ : heap) u (A : list nat) => u = v /\ A = [] in
  physical_copy h q (RClass C_Context) v v [] read (recorded (client h) v) /\
  (settled_at h (Raw q) v -> const_return h q (RClass C_Context) v v [] read).
Proof.
  intros h q ds r Nu v At read.
  pose proof (inline_context ds r) as I.
  pose proof (inline_stands _ I eq (memory (blocks h))) as Rep.
  assert (Observe : forall M u A, stands eq M v u A -> read M u A).
  { intros M u A S. exact (proj1 (proj2 I _ _ _ _) S). }
  split.
  - apply copy_trace; [now left|reflexivity|exact Nu|exact At|exact Rep|
      exact (intact_context ds r)|exact (context_copy _ _ _ _ Nu At)|exact Observe].
  - intros Here.
    eapply bound_copy with (s := client h) (a := q);
      [constructor; discriminate|exact At|exact Here|exact Nu|exact Rep|reflexivity|
       constructor|exact (intact_context ds r)|exact (proj1 I)|exact Observe].
Qed.
