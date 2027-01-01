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
