(* The map branch of an unmarked subscript is selected by the
   actual load, even for an expression whose ordinary type is a
   vector. Recover the exact element and push involved in that load. *)
From Stdlib Require Import List Arith String ZArith Relations.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine
  NativeKernelProgram NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrMarks
  NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin NativeUnrBufferStack
  NativeUnrBufferEndpoint NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferTags NativeUnrBufferStructural
  NativeUnrBufferReview NativeUnrBufferDirect NativeUnrBufferClosures NativeUnrBufferProjections
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessPrograms
  NativeUnrBufferAccessArithmetic NativeUnrBufferAccessMaps NativeUnrBufferAccessDispatch.
From CppL Require NativeUnrLibrary NativeCxxLogic NativeUnrBufferWholeUses NativeKernelNonMapIndex NativeUnrRun.
Module W := NativeUnrBufferWholeUses.
Module L := NativeUnrLibrary.
Import ListNotations.
Local Open Scope nat_scope.

(* This predicate concerns the converted row only. It imposes no type
   invariant on aliases, other heap entries, or key evaluation. *)
Definition row_map z i a :=
  exists cl j fs f rest o t u rows, offered i z a cl j (VObj cl fs) /\
    path_get (PField f :: rest) (VObj cl fs) = Some (VMap o t u rows).

Definition prior_row_map z i a :=
  exists G sigma q h K s,
    ~ O.whole q /\ follows i (G,(sigma,Running (Load q h) K s)) z /\
    row_map (G,(sigma,Running (Load q h) K s)) i a.

Section Publication.
Context {refs : reference_policy} {track : route}.
Variable z : O.ghost * drawing.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation yields := (delivers i a n).

Lemma projection_offered : forall u G sigma p k K s v,
  follows i (G,(sigma,Running (Load p k) K s)) u -> reads p -> root p = a ->
  pending i a n G sigma (Running (Load p k) K s) -> fetch (memory s) p = Some v ->
  exists cl xs g j tail x,
    lookup a (memory s) = Some (Cell (S g) (VVec (RClass cl) xs)) /\
    posted i (G,(sigma,Running (Load p k) K s)) a (Cell (S g) (VVec (RClass cl) xs)) /\
    NativeCxxValue.path p = PIdx j :: tail /\ nth_error xs j = Some x /\
    (version p = None \/ version p = Some (S g)) /\
    offered i u a cl j x /\
    path_get tail x = Some v.
Proof.
  intros * Walk [_ Other] Root Try Get.
  assert (Away : ~ access_at i a (G,(sigma,Running (Load p k) K s))).
  { intros Hit. destruct (proj2 (current_access _ _ _ _ _ _ _ Hit)) as (q & [-> Whole] & Eq).
    exact (Other Whole Eq). }
  pose proof (checked_before _ _ _ _ _ _ _ Try Away) as [[[Tags _] [Origins Rows]] _].
  pose proof Try as (Check & Ow & _ & _ & Run & _ & m & _ & End).

  destruct (frames_along _ _ _ Ow Run) as (_ & [_ [_ [Bound _]]] & _).
  assert (Below : NativeCxxLogic.below (next s) (memory s)).
  { intros b cell Look. exact (Bound _ (in_map fst _ _ (O.lookup_in _ _ _ Look))). }
  destruct (pending_held _ _ _ _ _ _ Try) as (dst & Path & Held).
  pose proof (proj2 (suffix_later _ _ _ Check Ow Path Run)) as Later.
  rewrite <- Root in Held |- *.
  pose proof (proj1 (O.later_old _ _ (root p) Later
    (NativeCxxLogic.fetch_root _ _ _ _ Get Below)) Held) as Before.
  assert (Here : NativeUnrBufferGuarded.listed G (root p) = true)
    by exact (proj2 (listed_in _ _) Before).
  pose proof (forget_labels _ (NativeUnrBufferGuarded.listed G) (Running (Load p k) K s) Tags) as Shape.
  destruct (recorded_access _ _ _ _ _ _ Shape Origins Here Get) as
    [Whole|(g & cl & xs & j & tail & x & Look & Post & Route & At & Version)].
  - exact (False_rect _ (Other Whole Root)).
  - pose proof (proj1 (Rows _ Walk) _ _ (O.lookup_in _ _ _ Look) Here cl xs eq_refl j x At) as Supply.
    exists cl,xs,g,j,tail,x.
    refine (conj Look (conj Post (conj Route (conj At (conj Version (conj Supply _)))))).
    unfold fetch in Get. rewrite Look in Get. destruct (current _ _); [|discriminate Get].
    rewrite Route in Get. cbn [contents path_get step_get] in Get. now rewrite At in Get.
Qed.

Lemma published_projection : forall G sigma p k K s v, reads p -> root p = a ->
  pending i a n G sigma (Running (Load p k) K s) -> fetch (memory s) p = Some v ->
  exists cl xs g j tail x,
    lookup a (memory s) = Some (Cell (S g) (VVec (RClass cl) xs)) /\
    posted i (G,(sigma,Running (Load p k) K s)) a (Cell (S g) (VVec (RClass cl) xs)) /\
    NativeCxxValue.path p = PIdx j :: tail /\ nth_error xs j = Some x /\
    (version p = None \/ version p = Some (S g)) /\
    offered i z a cl j x /\
    path_get tail x = Some v.
Proof.
  intros * Good Root Try Get. pose proof Try as (_ & _ & _ & _ & _ & _ & m & _ & End).
  destruct (distance_path i a _ _ End) as (dst & Walk & Eq & _). subst dst.
  exact (projection_offered _ _ _ _ _ _ _ _ Walk Good Root Try Get).
Qed.

(* RClass accepts an unbraced object unchanged. An aggregate initializer
   is the only other case that can create fields during conversion. *)
Lemma row_map_source : row_map z i a ->
  exists G sigma p j r k K s cl xs v fs f rest o t u rows,
    led i G (sigma,Running (Invoke j [RLoc p;r] k) K s) /\
    follows i (G,(sigma,Running (Invoke j [RLoc p;r] k) K s)) z /\
    object_place G p /\ root p = a /\
    (j = 96%positive \/ j = 97%positive) /\ safe_operand r /\
    fetch (memory s) p = Some (VVec (RClass cl) xs) /\
    read_operand (memory s) r v /\
    coerce kernel_layout conversion_depth (RClass cl) v = Some (VObj cl fs) /\
    path_get (PField f :: rest) (VObj cl fs) = Some (VMap o t u rows) /\
    ((exists vs, v = VInit vs) \/
      (v = VObj cl fs /\ In (VMap o t u rows) (O.nodes v))).
Proof.
  intros (cl & idx & fs & f & rest & o & t & u & rows &
    (G & sigma & p & j & r & k & K & s & xs & v &
      Run & Walk & Object & Root & Push & Good & Fetch & _ & Input & Convert) & Get).
  unfold pushing in Push.
  destruct (mark_at NativeUnrRun.kernel_marks j) as [mk|] eqn:Found; [|discriminate Push].
  destruct (mark_role mk) eqn:Role; try discriminate Push.
  apply String.eqb_eq in Push. subst m.
  exists G,sigma,p,j,r,k,K,s,cl,xs,v,fs,f,rest,o,t,u,rows.
  refine (conj Run (conj Walk (conj Object (conj Root (conj (marked_push _ _ Found Role)
    (conj Good (conj Fetch (conj Input (conj Convert (conj Get _)))))))))).
  assert (Origin : (exists vs, v = VInit vs) \/ v = VObj cl fs).
  { generalize dependent conversion_depth. intros [|m] C; [discriminate C|].
    destruct v; try discriminate C; [|left; eexists; reflexivity].
    cbn [coerce has_type] in C. destruct (Pos.eqb _ _); [right; injection C as -> ->; reflexivity|discriminate C]. }
  destruct Origin as [Braced| ->]; [now left|right; split; [reflexivity|]].
  set (test := fun x => x = VMap o t u rows -> In x (O.nodes (VObj cl fs))).
  assert (Pairs : forall x y, test (VPair x y)) by (intros x y Eq; discriminate Eq).
  exact (O.every_path_get test Pairs _ _ _ Get (fun x Here _ => Here) _ (O.nodes_self _) eq_refl).
Qed.

Lemma alias_no_map : ~ prior_row_map z i a -> forall G sigma p k K s,
  reads p -> root p = a -> pending i a n G sigma (Running (Load p k) K s) ->
  NativeKernelNonMapIndex.no_map s p.
Proof.
  intros No * Good Root Try o t u rows Get. apply No.
  pose proof Try as (_ & _ & _ & _ & _ & _ & m & _ & End).
  destruct (distance_path i a _ _ End) as (dst & Walk & Eq & _). subst dst.
  exists G,sigma,p,k,K,s. split; [intros Whole; exact (proj2 Good Whole Root)|].
  split; [exact Walk|].
  destruct (projection_offered _ _ _ _ _ _ _ _ (rt_refl _ _ _) Good Root Try Get)
    as (cl & xs & g & j & tail & x & _ & _ & _ & _ & _ & Offer & Project).
  pose proof Offer as (H & tau & q & j' & r & h & J & s' & ys & v &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & Convert).
  destruct (converted_class_shape _ _ _ cl _ _ (or_introl eq_refl) Convert) as [fs ->].
  destruct tail as [|st rest]; [discriminate Project|].
  destruct st; try discriminate Project.
  exists cl,j,fs,f,rest,o,t,u,rows. exact (conj Offer Project).
Qed.

Lemma published_receiver : comparisons i a n -> ~ prior_row_map z i a ->
  forall r, gives r -> index_receiver i a n r.
Proof.
  intros Calls No [v|p|p] Good.
  - apply writable_index; [exact Good|intros q Eq; discriminate Eq|exact Calls].
  - split; [exact Good|]. intros K k Catch Next s G sigma Try.
    change (pending i a n G sigma (Running (Load p k) K s)) in Try.
    assert (Safe : forall v, fetch (memory s) p = Some v -> map_right i a n (RLoc p) v).
    { intros v Get. destruct v; try exact I. split; [|exact Calls].
      intros q Eq. injection Eq as <-. split; [exact (proj1 Good)|].
      intros Root. exact (alias_no_map No _ _ _ _ _ _ Good Root Try _ _ _ _ Get). }
    assert (Clear : forall q, reads_writes (Load p k) q -> root q <> a).
    { intros q [-> Whole]. exact (proj2 Good Whole). }
    destruct (continue_command _ _ _ _ _ _ _ _ Try Clear I)
      as (m & E & pick & ev & y & Le & Step & Pending).
    apply (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le)) in Pending.
    cbn [perform] in Step.
    destruct (fetch (memory s) p) as [w|] eqn:Read in Step;
      [|injection Step as _ <-; exact (no_stop _ _ _ _ _ _ Pending)].
    specialize (Safe w Read).
    destruct w; injection Step as _ <-;
      first [exact (no_stop _ _ _ _ _ _ Pending)|exact (Next _ Safe s _ _ Pending)].
  - apply writable_index; [exact Good|intros q Eq; discriminate Eq|exact Calls].
Qed.

Theorem published_index : forall sc env obj key, W.expression sc obj = true ->
  comparisons i a n -> ~ prior_row_map z i a ->
  yields (evaluated sc env obj) gives -> yields (evaluated sc env key) gives ->
  yields (evaluated sc env (EIndex obj key)) gives.
Proof.
  intros * Plain Calls No Base Key. apply unmarked_index; [exact Plain| |exact Key].
  eapply widen_result; [exact Base|exact (published_receiver Calls No)].
Qed.
End Publication.
