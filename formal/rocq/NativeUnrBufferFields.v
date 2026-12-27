(* Locate the source of a size at a particular rooted field in the
   actual prefix of a call. Specialize to facts only after tracing
   the effects of arbitrary writes and proving the caller image bound. *)
From Stdlib Require Import List Bool Arith ZArith Lia Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxHeapLogic NativeCxxPlatform NativeCxxRepresentation NativeKernelEncoding
  NativeKernelRepresentation NativeKernelSourceDispatch NativeKernelOwnerStorage
  NativeKernelImageStorage NativeKernelArgumentImage NativeKernelStackOwners NativeKernelOpenRefusal
  NativeKernelAcceptance NativeKernelPublicStack NativeKernelOpenObjects NativeKernelOpenCaller
  NativeObligations NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms
  NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferInput NativeUnrBufferContracts NativeUnrBufferLogic NativeUnrBufferActive
  NativeUnrBufferDefinitions NativeUnrBufferGuarded NativeUnrBufferRoots NativeUnrBufferUnwind
  NativeUnrBufferDimensions
  NativeUnrBufferVisible NativeUnrBufferSlots NativeUnrBufferWorld NativeUnrBufferOrigins
  NativeUnrBufferPreceding NativeUnrBufferCountOrigin NativeCxxInteger.
From CppL Require NativeUnrBufferAgreement NativeUnrBufferTags.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section Count.
Variables (f : sym) (addr : nat) (prefix : list NativeCxxValue.step) (m : nat).
Definition supplies s c :=
  match c with
  | Begin v _ => next s = addr /\ field_size f prefix v m
  | Write b p w _ => root p = addr /\ supplies_size f prefix (NativeCxxValue.path p) w m /\
      exists N, assign b (memory s) p w = Some N
  | _ => False
  end.

Definition produced i point :=
  exists H sigma c K s b e d, let x := Running c K s in
    led i H (sigma,x) /\ supplies s c /\
    stepping i b (sigma,x) = Some (e,d) /\ follows i (ghosted H x,d) point.

Definition traceable i point M := forall cl, In (addr,cl) M ->
  field_size f prefix (contents cl) m -> produced i point.

Lemma trace_advance : forall i u v x, advances i u v ->
  holds_memory (traceable i u) x -> holds_memory (traceable i v) x.
Proof.
  intros * One. destruct x as [c K s|ex K s|o]; [| |trivial].
  all: intros T cl InM Count; destruct (T cl InM Count) as
    (H & sigma & cmd & frames & t & b & e & d & Run & Size & Step & Rest).
  all: exists H,sigma,cmd,frames,t,b,e,d; split; [exact Run|]; split; [exact Size|];
    split; [exact Step|exact (rt_trans _ _ _ _ _ Rest (rt_step _ _ _ _ One))].
Qed.

Definition began_with i point a v := a = addr -> field_size f prefix v m -> produced i point.
Definition written_with i point a route w :=
  a = addr -> supplies_size f prefix route w m -> produced i point.

Lemma trace_write : forall i point M b p w N, traceable i point M ->
  assign b M p w = Some N -> written_with i point (root p) (NativeCxxValue.path p) w ->
  traceable i point N.
Proof.
  intros * Before Put W cl InM Size. unfold assign in Put.
  destruct (lookup _ M) as [old|] eqn:Read; [|discriminate].
  destruct (current p old); [|discriminate].
  destruct (path_set _ _ _) as [after|] eqn:At; [|discriminate].
  injection Put as <-. apply update_member in InM.
  destruct InM as [Eq|Was]; [|exact (Before _ Was Size)].
  injection Eq as E <-.
  destruct (field_size_source _ _ _ _ _ _ _ At Size) as [Earlier|Here].
  - rewrite E in Read.
    exact (Before old (NativeUnrBufferAgreement.lookup_in _ _ _ Read) Earlier).
  - exact (W E Here).
Qed.

Lemma trace_inputs : forall i G sigma x b e d,
  led i G (sigma,x) -> stepping i b (sigma,x) = Some (e,d) ->
  supplied_at (began_with i (ghosted G x,d)) (written_with i (ghosted G x,d)) x.
Proof.
  intros i G sigma [c K s|ex K s|o] b e d Run Step; try exact I.
  destruct c; try exact I.
  - intros N Put E Here. eexists G,sigma,_,K,s,b,e,d.
    split; [exact Run|]. split; [exact (conj E (conj Here (ex_intro _ _ Put)))|].
    split; [exact Step|apply rt_refl].
  - intros E Here. eexists G,sigma,_,K,s,b,e,d.
    split; [exact Run|]. split; [exact (conj E Here)|]. split; [exact Step|apply rt_refl].
Qed.

Theorem fresh_field : forall i G d, checking i -> owed i -> next (store_at i) <= addr ->
  led i G d -> holds_memory (traceable i (G,d)) (snd d).
Proof.
  intros * Check Ow Fresh Run. induction Run as [sigma|G [sigma x] b e d Run IH Step].
  - intros cl InM. exfalso. apply (Nat.lt_irrefl addr).
    exact (Nat.lt_le_trans _ _ _ (checking_below _ Check Ow addr (in_map fst _ _ InM)) Fresh).
  - assert (Edge : advances i (G,(sigma,x)) (ghosted G x,d)).
    { split; [reflexivity|now exists b,e]. }
    pose proof (trace_advance _ _ _ _ Edge IH) as T.
    pose proof (trace_inputs _ _ _ _ _ _ _ Run Step) as Supply.
    unfold stepping, pace in Step. cbn [snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:Tick; [|discriminate].
    injection Step as <- <-.
    refine (preserve_supplied _ _ _ _ _ _ _ _ _ _ _ (trace_write i _) _ _ Check Ow Run T Supply Tick).
    + intros s v _ Prev New cl [Eq|Old] Size; [|exact (Prev _ Old Size)].
      injection Eq as E <-. exact (New E Size).
    + intros a [M n] t _ Prev Drop.
      destruct M as [|[p u] M]; [discriminate|].
      unfold release in Drop. cbn [memory] in Drop. destruct (a =? p); [|discriminate].
      injection Drop as <-. intros cl Old. exact (Prev cl (or_intror Old)).
Qed.

Theorem sourced_field : forall i G sigma c K s p v, checking i -> owed i ->
  led i G (sigma,Running c K s) -> next (store_at i) <= addr ->
  root p = addr -> NativeCxxValue.path p = prefix ->
  fetch (memory s) (NativeCxxValue.member p f) = Some v -> size_of v = Some m ->
  produced i (G,(sigma,Running c K s)).
Proof.
  intros * Check Ow Run Fresh R P Field Size.
  unfold fetch, NativeCxxValue.member in Field. cbn [root NativeCxxValue.path] in Field.
  rewrite R in Field. destruct (lookup addr _) as [cl|] eqn:Read; [|discriminate].
  destruct (current _ _); [|discriminate]. rewrite P in Field.
  exact (fresh_field _ _ _ Check Ow Fresh Run cl (NativeUnrBufferAgreement.lookup_in _ _ _ Read)
    (ex_intro _ _ (conj Field Size))).
Qed.
End Count.

(* All live roots of a caller, including unrelated siblings, must fit in
   its physical image. This says nothing about the shape of a sibling. *)
Lemma initial_sizes : forall i q v, checking i -> owed i ->
  fetch (memory (store_at i)) q = Some v -> O.sized (fits_elements (environment i)) v.
Proof.
  intros * Check Ow Read.
  assert (Image : exists low U vs, native (environment i) low U
      (cell_values (memory (store_at i)) ++ vs)).
  { destruct i as [c im|x|c im|x]; try contradiction.
    - destruct Ow as [A _]. unfold check_caller in A. apply andb_true_iff in A as [_ A].
      unfold stack_objects, owners_of in A.
      eexists _,_,_. apply image_exact. exists im. exact A.
    - destruct Ow as [A _]. unfold open_caller in A. apply andb_true_iff in A as [_ A].
      unfold owners_of in A. eexists _,_,_. apply image_exact. exists im. exact A. }
  destruct Image as (low & U & vs & N).
  unfold fetch in Read. destruct (lookup _ _) as [old|] eqn:Found; [|discriminate].
  destruct (current q old); [|discriminate].
  pose proof (native_path _ _ _ _ _ _ _ N (in_or_app _ _ _ (or_introl (present_owner _ _ _ Found))) Read) as Sub.
  exact (represented_sizes _ _ _ (Forall_inv (native_representable _ _ _ _ Sub))).
Qed.

Definition adequate (w : value) := exists cl xs,
  w = VVec (RClass cl) xs /\
  In (RClass C_Proposition) (NativeUnrKernelMembers.kernel_parts cl).

Lemma adequate_room : forall i q w m, checking i -> owed i ->
  fetch (memory (store_at i)) q = Some w -> size_of w = Some m -> adequate w ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (convert (KU 64) (Z.of_nat m)) = true.
Proof.
  intros * Check Ow Read Size (cl & xs & -> & Part).
  injection Size as <-.
  pose proof (initial_sizes _ _ _ Check Ow Read _ (O.nodes_self _)) as Fits.
  change (fits_elements (environment i) (RClass cl) (List.length xs)) in Fits.
  rewrite (NativeUnrBufferLogic.convert_size _ (NativeUnrBufferContracts.fits_word _ _ _ Fits)).
  exact (NativeUnrKernelMembers.roomy_by _ _ _ _ Part Fits).
Qed.

Definition old_field i q m :=
  root q < next (store_at i) /\ ~ under_argument i (NativeCxxValue.member q F_facts) /\
  exists w, fetch (memory (store_at i)) (NativeCxxValue.member q F_facts) = Some w /\
     size_of w = Some m /\ ~ adequate w.

Definition later_field i point q m :=
  next (placed i) <= root q /\
  produced F_facts (root q) (NativeCxxValue.path q) m i point.

Lemma field_split : forall i G sigma p k K s q v m h,
  checking i -> owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  fetch (memory s) p = Some (VVec (RClass C_Proposition) []) ->
  (2 < convert (KU 64) (Z.of_nat m))%Z ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (convert (KU 64) (Z.of_nat m)) = false ->
  led i G (sigma,Running (Load (NativeCxxValue.member q F_facts) h) K s) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v ->
  size_of v = Some m -> ~ argument_slot i (NativeCxxValue.member q F_facts) ->
  old_field i q m \/ later_field i (G,(sigma,Running (Load (NativeCxxValue.member q F_facts) h) K s)) q m.
Proof.
  intros * Check Ow Run Vec Big No Ld Read Size Outside.
  destruct (Nat.lt_ge_cases (root q) (next (store_at i))) as [Old|Fresh].
  - left. split; [exact Old|]. split; [intros Under; exact (Outside (or_introl Under))|].
    destruct (growing_restore _ _ _ _ _ _ _ _ _ _ Check Ow Run Vec ltac:(cbn; lia)) as [_ Dims].
    assert (NotHere : ~ In (root q) (automatics K)).
    { intro Here. apply (proj1 (Nat.lt_nge _ _) Old).
      exact (proj1 (Forall_forall _ _) (checking_above _ _ _ Check Ow Run) _ Here). }
    specialize (Dims (NativeCxxValue.member q F_facts) NotHere).
    rewrite Read in Dims. cbn [dimension] in Dims. rewrite Size in Dims.
    destruct (fetch (memory (store_at i)) _) as [w|] eqn:Was; [|discriminate].
    exists w. split; [reflexivity|]. split; [now symmetry|].
    intro Good. rewrite (adequate_room _ _ _ _ Check Ow Was (eq_sym Dims) Good) in No.
    discriminate.
  - right. split.
    + apply Nat.nlt_ge. intro Early. exact (Outside (or_intror (conj Fresh Early))).
    + exact (sourced_field _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Ld Fresh eq_refl eq_refl Read Size).
Qed.

Definition unbacked i G sigma p k K s m :=
  (2 < convert (KU 64) (Z.of_nat m))%Z /\
  exists q v h, let load := Running (Load (NativeCxxValue.member q F_facts) h) K s in
    led i G (sigma,load) /\ fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ h v = Invoke 95 [RLoc p;RVal (VSize m)] k /\
    (old_field i q m \/ later_field i (G,(sigma,load)) q m).

Theorem unbacked_source : forall i G sigma p k K s m, checking i -> owed i ->
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) ->
  fetch (memory s) p = Some (VVec (RClass C_Proposition) []) ->
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (convert (KU 64) (Z.of_nat m)) = false -> unbacked i G sigma p k K s m.
Proof.
  intros * Check Ow Run Vec No.
  destruct (reserve_outside_parameters _ _ _ _ _ _ _ _ Check Ow Run No)
    as [Big (q & v & h & Ld & Read & Count & Call & NotArg)].
  split; [exact Big|]. exists q,v,h.
  exact (conj Ld (conj Read (conj Count (conj Call (field_split _ _ _ _ _ _ _ _ _ _ _
    Check Ow Run Vec Big No Ld Read Count NotArg))))).
Qed.

Definition reserve_target i G sigma p k K s m :=
  led i G (sigma,Running (Invoke 95 [RLoc p;RVal (VSize m)] k) K s) /\
  accounts (listed G) G /\ NativeUnrBufferTags.tagged (listed G) (memory s) /\
  O.whole p /\ active i G K s p /\
  fetch (memory s) p = Some (VVec (RClass C_Proposition) []) /\
  unbacked i G sigma p k K s m /\
  NativeUnrKernelMembers.roomy (environment i) (RClass C_Proposition)
    (convert (KU 64) (Z.of_nat m)) = false.

Theorem reserve_targets : unlocated_counts <-> forall i G sigma p k K s m,
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  ~ reserve_target i G sigma p k K s m.
Proof.
  rewrite <- counts_after_unwind, <- outside_inputs. split.
  - intros Space i G sigma p k K s m Check Ow Fit
      (Run & A & T & W & Live & Vec & [_ (q & v & h & Ld & Read & Count & _)] & No).
    rewrite (Space _ _ _ _ _ _ _ _ _ _ _ Check Ow Fit Run A T W Live Vec Read Count) in No.
    discriminate.
  - intros Exclude i G sigma p k K s q v m xs Check Ow Fit Run A T W Live Vec _ _.
    destruct (Paired.reserve_empty _ _ _ _ _ _ _ _ _ _ Ow Run Vec) as [_ ->].
    destruct (NativeUnrKernelMembers.roomy _ _ _) eqn:No; [reflexivity|].
    exfalso. apply (Exclude i G sigma p k K s m Check Ow Fit).
    exact (conj Run (conj A (conj T (conj W (conj Live (conj Vec
      (conj (unbacked_source _ _ _ _ _ _ _ _ Check Ow Run Vec No) No))))))).
Qed.

Theorem stays_sources : stays <->
  (forall i G sigma c K s p, checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
    ~ client_target i G sigma c K s p) /\
  (forall i G sigma p k K s m, checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
    ~ reserve_target i G sigma p k K s m).
Proof. rewrite stays_unwind, client_targets, reserve_targets. reflexivity. Qed.
