(* The converting return of check constructs the active arm of expected
   from the Acceptance temporary. Its storage is already owned. The
   conversion must run the written move, retire the temporary and keep
   every block of the proposition for the result. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  KernelEntry NativeObligations NativeSourceOctets
  NativeUnrTarget NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree NativeUnrSpecialLibrary NativeUnrSpecialSource
  NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialStores NativeUnrSpecialCode
  NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialEnd
  NativeUnrSpecialAcceptanceStorage NativeUnrSpecialAcceptance.
From CppL Require NativeUnrSource NativeUnrBufferSorted.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

Definition into_expected (w : value) : tprog value :=
  scoped w (fun l => x <- moving true l ; done (wrapped true x)).

Lemma constructed : forall E h p r b,
  let w := C.acceptance_object p r b in
  takeable w ->
  twp E kernel_special (into_expected w) h (fun ns t x =>
    ns = [] /\ x = Normal (wrapped true w) /\ aged h t).
Proof.
  intros E h p r b w T. apply (twp_scoped E kernel_special _ _ _ h _ _ eq_refl).
  pose proof (settled_top _ 0 w 0 h eq_refl) as S.
  unfold moving. cbn [NativeUnrSpecialLibrary.obtain].
  eapply twp_sequel.
  - eapply twp_have; [exact S|reflexivity|]. exact (acceptance_taken E _ _ p r b false S T).
  - intros ns t x (-> & -> & i & j & z & Put & ->).
    rewrite (putting_top _ _ _ _ _ _ _ eq_refl) in Put. injection Put as <-.
    apply twp_done. rewrite later_topped.
    eexists _, C.emptied, _, h. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (hollow_harmless _ _ _ emptied_hollow)|].
    split; [reflexivity|]. split; [reflexivity|]. apply aged_later. eexists; reflexivity.
Qed.

Lemma check_conversion : forall P r b k,
  NativeUnrSource.finish kernel_layout
    (NativeCxxSemantics.ByValue (RExp (RClass C_Acceptance) (RClass C_Rejection)))
    (RVal (payload P r b)) k = k (CReturn (RVal (wrapped true (payload P r b)))).
Proof. reflexivity. Qed.

(* Freshly materialized storage can sit above an arbitrary old heap.
   Its destruction must leave even the order of the old cells unchanged. *)
Lemma give_back_new : forall h n t, numbered h -> enlarged n h t ->
  restored h (without (seq (next (blocks h)) n) t).
Proof.
  intros h n t [_ B] (Clock & cells & Names & At).
  set (xs := seq (next (blocks h)) n) in *.
  change (cleared xs (memory (blocks t)) = memory (blocks h) /\ next (blocks h) <= next (blocks t)).
  split; [|lia]. rewrite At. unfold cleared. rewrite filter_app.
  assert (Gone : forall M, (forall a, In a (map fst M) -> In a xs) -> cleared xs M = []).
  { intros M. induction M as [|[a c] M IH]; intros All; [reflexivity|].
    cbn [map fst] in All. cbn [cleared filter fst].
    rewrite (proj2 (in_cells a xs) (All a (or_introl eq_refl))).
    apply IH. intros b I0. apply All. right. exact I0. }
  fold (cleared xs cells). rewrite Gone.
  - apply cleared_none. intros a I0. unfold xs in I0. apply in_seq in I0.
    destruct (lookup a (memory (blocks h))) as [c|] eqn:Here; [|reflexivity].
    specialize (B _ _ Here). lia.
  - intros a. rewrite Names, <- in_rev. trivial.
Qed.

Lemma result_ends : forall E h n t v w, numbered h -> enlarged n h t ->
  stands eq (memory (blocks t)) v w (seq (next (blocks h)) n) ->
  forall k K, reach E kernel_special (TRunning (TDelete w k) K t)
    (fun ns y => ns = [] /\ exists u, y = TRunning k K u /\ restored h u /\ numbered u /\
      client u = client t /\ autos u = autos t).
Proof.
  intros E h n t v w Nu G S k K.
  pose proof (numbered_enlarged _ _ _ G Nu) as N.
  eapply end_goal_holds; [exact S|apply seq_NoDup|exact N|]. apply reach_here.
  split; [reflexivity|]. eexists. split; [reflexivity|].
  split; [apply give_back_new; assumption|]. split; [apply numbered_without; exact N|].
  split; reflexivity.
Qed.

(* The abstract result conversion and the execution of the written
   constructor agree in the same representation. No new request occurs
   between the temporary, the result and the caller's first access. *)
Definition conversion E h n t P p r b :=
  let v := payload P r b in let w := C.acceptance_object p r b in
  let s := HStore (client h) (autos h) (blocks t) (operation h) (asked h) in
  (forall k, NativeUnrSource.finish kernel_layout
    (NativeCxxSemantics.ByValue (RExp (RClass C_Acceptance) (RClass C_Rejection)))
    (RVal v) k = k (CReturn (RVal (wrapped true v)))) /\
  forall k K, reach E kernel_special (TRunning (into_expected w k) K s)
    (fun ns y => ns = [] /\ exists u,
      y = TRunning (k (wrapped true w)) K u /\ aged s u /\ numbered u /\
      stands eq (memory (blocks u)) (wrapped true v) (wrapped true w) (seq (next (blocks h)) n) /\
      forall g G, reach E kernel_special (TRunning (TDelete (wrapped true w) g) G u)
        (fun ms z => ms = [] /\ exists a, z = TRunning g G a /\ restored h a /\ numbered a /\
          client a = client h /\ autos a = autos u)).

Theorem result_conversion : forall E h n t P p r b,
  numbered h -> enlarged n h t ->
  (forall wrapper, moved_result P r b wrapper p h t n) ->
  conversion E h n t P p r b.
Proof.
  intros E h n t P p r b Nu New Run. unfold conversion.
  set (v := payload P r b). set (w := C.acceptance_object p r b).
  set (s := HStore (client h) (autos h) (blocks t) (operation h) (asked h)).
  split; [apply check_conversion|].
  pose proof (proj1 (proj1 (Run false E) true eq)) as Bare.
  pose proof (proj1 (proj1 (Run true E) true eq)) as Whole.
  assert (T : takeable w).
  { exact (lies_takeable _ _ _ _ _ (stands_lies _ _ _ _ _ Bare) (movable_payload P r b false)). }
  intros k K. eapply reach_twp; [exact (constructed E s p r b T)|].
  intros ns a x (-> & -> & Age). apply reach_here. split; [reflexivity|].
  exists a. split; [reflexivity|]. split; [exact Age|].
  apply aged_later in Age. destruct Age as [j ->].
  assert (G : enlarged n h (later j s)) by exact New.
  split; [exact (numbered_enlarged _ _ _ G Nu)|]. split; [exact Whole|].
  exact (result_ends E h n _ (wrapped true v) (wrapped true w) Nu G Whole).
Qed.

Theorem checked_result_at : forall H, NativeUnrScope.m7 H -> forall c im s es u t result v,
  start H source_octets entry_point s ->
  observe_arguments H s = Some (Check c im) ->
  NativeUnrTarget.path H s es u ->
  observe_exit H u = Some (Returned t result) -> verdict_of result = Publishes v ->
  publication c result v /\
  forall a D op j, let h := HStore t a D op j in numbered h ->
  exists P n z p,
    result = RVal (wrapped true (payload P (revision c) true)) /\
    C.claim (payload P (revision c) true) = Some (v, revision c) /\
    enlarged n h z /\ numbered z /\ conversion (machine c) h n z P p (revision c) true /\
    forall wrapper, moved_result P (revision c) true wrapper p h z n.
Proof.
  intros H Ref c im s es u t result v St Args Path Exit Verdict.
  destruct (proj2 (proj1 Ref entry_point (or_introl eq_refl)) _ St)
    as (i & At & _ & _ & _ & Done).
  rewrite Args in At. injection At as <-. destruct (Done _ _ Path) as [_ Post]. rewrite Exit in Post.
  destruct Post as (_ & _ & _ & _ & _ & _ & _ & Get).
  pose proof (Get v Verdict) as Pub. split; [exact Pub|].
  intros a D op j h Nu. destruct (publication_move _ _ _ h Pub) as (P & n & z & p & Eq & Claim & G & N & Run).
  exists P, n, z, p. split; [exact Eq|]. split; [exact Claim|].
  split; [exact G|]. split; [exact (N Nu)|]. split; [|exact Run].
  exact (result_conversion _ _ _ _ _ _ _ _ Nu G Run).
Qed.

Local Abbreviation buffer := NativeUnrBufferSorted.sorted_buffer.

Theorem checked_result : forall c im s es u t result v,
  start buffer source_octets entry_point s ->
  observe_arguments buffer s = Some (Check c im) ->
  NativeUnrTarget.path buffer s es u ->
  observe_exit buffer u = Some (Returned t result) -> verdict_of result = Publishes v ->
  publication c result v /\
  forall a first, let h := HStore t a (State [] first) (next t) 0 in
  exists P n z p,
    result = RVal (wrapped true (payload P (revision c) true)) /\
    C.claim (payload P (revision c) true) = Some (v, revision c) /\
    enlarged n h z /\ numbered z /\ conversion (machine c) h n z P p (revision c) true /\
    forall wrapper, moved_result P (revision c) true wrapper p h z n.
Proof.
  intros c im s es u t result v St Args Path Exit Verdict.
  destruct (checked_result_at buffer NativeUnrBufferSorted.sorted_buffer_refined
    _ _ _ _ _ _ _ _ St Args Path Exit Verdict) as [Pub Run].
  split; [exact Pub|]. intros a first h. apply Run. apply numbered_none.
Qed.
