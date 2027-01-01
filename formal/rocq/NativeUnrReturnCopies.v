(* A named const object or lvalue reference selects the copy. Preserve
   the source and justify the fresh result storage or its cleanup at
   the actual request that failed. *)
From Stdlib Require Import List String ZArith Arith.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree NativeUnrSpecialLibrary
  NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialStores
  NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialContext
  NativeUnrSpecialAcceptanceStorage NativeUnrSpecialAcceptance NativeUnrValueMoves NativeUnrReturnMoves.
From CppL Require NativeUnrBufferContracts NativeUnrSpecialBoxAssign NativeUnrSpecialRecovery.
From CppL Require NativeUnrMemberHistory NativeUnrRepeatedPublication.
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

(* The payload stays at its original place. Its copy owns just the
   fresh blocks, which its destructor returns, even in a nonempty heap. *)
Definition physical_copy h q ty v w cells (read : heap -> value -> list nat -> Prop)
    (after : platform -> nat -> option exception_kind -> Prop) :=
  copied_name h (Raw q) ty v w cells /\
  forall E T sc p env b k K,
    (b = B.BLvalue ty (Raw q) \/ (b = B.BObj ty (Raw q) /\ constant (par_type p) = true)) ->
    let body := named_body false T sc p ty ((par_name p,b) :: env) in
    let fresh := seq (next (blocks h)) (List.length cells) in
    exists es t r, truns E kernel_special (TRunning (body k) K h) es
      (spelled E (next (client h)) v) (lands k K t r) /\
      Forall defined es /\ numbered t /\ rested h t /\
      spot_fetch t (Raw q) = Some w /\ stands eq (memory (blocks t)) v w cells /\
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

Lemma copy_trace : forall h q ty v w cells read s x,
  (v = x \/ v = wrapped true x) -> next (client h) = next s ->
  numbered h -> spot_fetch h (Raw q) = Some w -> stands eq (memory (blocks h)) v w cells ->
  copying v = CopyOk -> copied_name h (Raw q) ty v w cells ->
  (forall M u A, stands eq M v u A -> read M u A) ->
  physical_copy h q ty v w cells read (recorded s x).
Proof.
  intros h q ty v w cells read s x Shape Time Nu At Source Ok Copy Observe.
  split; [exact Copy|]. intros E T sc p env b k K Binding body fresh.
  destruct (numbered_twp _ _ _ _ _ _ (proj2 (Copy E T sc p env b Binding)) Nu k K)
    as (es & ops & y & Run & Good & t & r & -> & (-> & Rest & Clock & End) & Nt).
  cbn [looked is_seen app] in Run.
  exists es,t,r. split; [exact Run|]. split; [exact Good|]. split; [exact Nt|].
  split; [exact Rest|]. split.
  { cbn [spot_fetch] in *. now rewrite (proj1 Rest). }
  pose proof (NativeUnrSpecialBoxAssign.gives_case E (next (client h)) v v v) as Case.
  assert (Abstract : forall d, NativeCxxMachine.copy E v d (client h) = Some
    match gives E (next (client h)) v v with
    | Normal a => Returned (client t) a | Thrown e => Raised (client t) e end).
  { intros d. rewrite (library_copy _ _ _ _ ltac:(rewrite Ok; discriminate)), <- Clock, <- (proj1 Rest).
    now destruct (client t). }
  pose proof (record_copy h v s x E _ _ Shape Time Ok Clock eq_refl) as RecordCopy.
  destruct (gives E (next (client h)) v v) as [z|ex] eqn:Given;
    destruct r as [[| | |[u|l|l]]|e]; try contradiction End.
  - destruct Case as [-> _]. destruct End as [More Result]. split.
    { pose proof (stands_lies _ _ _ _ _ Source) as Rep. apply lies_stands.
      eapply lies_frame; [|exact Rep]. intros a InA.
      exact (enlarged_keeps _ _ _ _ More (proj2 (there_here _ _ _ _ _ Rep Nu a InA))). }
    split; [exact Abstract|]. split; [exact RecordCopy|]. split; [exact More|]. split; [exact Result|].
    split; [exact (Observe _ _ _ Result)|].
    exact (NativeUnrSpecialReturn.result_ends _ _ _ _ _ _ Nu More Result).
  - destruct End as [<- Back]. split; [now rewrite (proj1 Back)|].
    split; [exact Abstract|]. split; [exact RecordCopy|]. split; [exact Back|].
    exact (copy_refusal _ _ _ _ _ _ _ _ _ Run eq_refl Ok Given).
Qed.

Definition copied_claim P r M u A :=
  exists a, u = wrapped true a /\ exists p, C.claim a = Some (p,r) /\ stands eq M (enc_of_prop P) p A.

Theorem copy_published : forall P r p h q cells s,
  let v := wrapped true (payload P r true) in
  let w := wrapped true (C.acceptance_object p r true) in
  numbered h -> spot_fetch h (Raw q) = Some w -> stands eq (memory (blocks h)) v w cells ->
  next (client h) = S (next s) ->
  physical_copy h q (result_type true) v w cells (copied_claim P r)
    (recorded (A.born (payload P r true) s) (payload P r true)).
Proof.
  intros P r p h q cells s v w Nu At Rep Time.
  apply copy_trace; [now right|exact Time|exact Nu|exact At|exact Rep|
    exact (proj1 (NativeUnrSpecialRecovery.payload_copy P r true))|
    exact (copied_payload true P r p _ _ _ Nu At Rep)|].
  intros M u A S. destruct u; try contradiction S.
  destruct S as (T & F & B0 & S). subst.
  unfold copied_claim. eexists. split; [reflexivity|].
  eapply NativeUnrSpecialRecovery.recovered_claim. exact (conj eq_refl (conj eq_refl (conj eq_refl S))).
Qed.

Theorem copy_context : forall h q ds r, numbered h ->
  let v := enc_context ds r in
  spot_fetch h (Raw q) = Some v ->
  physical_copy h q (RClass C_Context) v v [] (fun _ u A => u = v /\ A = []) (recorded (client h) v).
Proof.
  intros h q ds r Nu v At.
  apply copy_trace; [now left|reflexivity|exact Nu|exact At|exact (inline_stands _ (inline_context ds r) eq _)|
    exact (intact_context ds r)|exact (context_copy _ _ _ _ Nu At)|].
  intros M u A S. exact (proj1 (proj2 (inline_context ds r) _ _ _ _) S).
Qed.
