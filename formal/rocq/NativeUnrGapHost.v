(* Incomplete Definitions go through the same checked place. The
   answer, including error priority, is that of the observed call. *)
From Stdlib Require Import List ZArith Arith Bool.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeCxxLogic
  NativeCxxRepresentation NativeCxxTokens NativeKernelObjects NativeKernelProgram NativeKernelEncoding
  NativeKernelRepresentation NativeKernelArgumentOwners NativeKernelImageStorage
  NativeKernelInterface NativeKernelDefine NativeKernelDefinitionRefinement NativeKernelDepth
  NativeSourceOctets KernelEntry NativeObligations NativeKernelOpenObjects NativeKernelOpenDefinition
  NativeKernelOpenDefinitionRefusal NativeKernelLent NativeKernelLentPlaces NativeKernelLentDefine
  NativeKernelReachedTokens NativeUnrTarget NativeUnrMachine NativeUnrRun NativeUnrHost
  NativeUnrContexts NativeUnrInPlace NativeUnrInPlaceGap NativeUnrInPlaceHost
  NativeUnrRevisionHistory NativeUnrCallerHistory.
From CppL Require NativeUnrCalls NativeCxxHeapLogic NativeKernelTokens NativeUnrProgress NativeUnrClosed NativeUnrAdequacy.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The exact result of a terminating invocation for this sequence of
   choices, using determinism of source_host only after fixing it. *)
Lemma observed_result : forall i es o depth reply, observed i es o ->
  kernel (choosing_as (NativeUnrTarget.environment i)) (symbol i) (arguments i)
    depth (store_at i) = Some reply ->
  (match reply with Returned _ _ | Raised _ _ => True | _ => False end) ->
  o = reply.
Proof.
  intros i es o depth reply (s & u & Start & Args & Walk & Exit) Eval Good.
  destruct (NativeUnrClosed.beginnings _ _ Start) as (j & sigma & -> & _).
  change (Some j = Some i) in Args. injection Args as ->.
  assert (Steps : comes (NativeUnrTarget.environment i) kernel_enter kernel_open
      (launched i (symbol i)) (Stopped reply)).
  { pose proof (call_runs _ _ _ _ _ _ Eval) as Run.
    destruct reply; try contradiction Good; [exact Run|exact (leads_comes _ _ _ _ _ _ Run)]. }
  destruct (leads_drawn _ _ _ _ _ _ Steps sigma 0) as (trace & Draw & _).
  assert (D : NativeUnrClosed.drawn_to i sigma trace reply).
  { unfold NativeUnrClosed.drawn_to. rewrite NativeUnrCalls.same_entered, NativeUnrCalls.same_opened. exact Draw. }
  destruct (NativeUnrClosed.follows source_host NativeUnrClosed.moves_once NativeUnrClosed.exits_last
    (fun _ z => z = reply) _ _ _ reply (NativeUnrClosed.whole_path _ _ _ _ D) eq_refl
    (NativeUnrClosed.whole_defined _ _ _ _ D ltac:(intros ->; contradiction)) eq_refl)
    as (inv & W & lt & rank & _ & Init & Each).
  pose proof (proj2 (NativeUnrProgress.preserve _ _ _ _ _ _ Each _ _ _ Walk [] Init)) as At.
  specialize (Each _ _ At). rewrite Exit in Each. exact (proj2 Each).
Qed.

Definition gap_cell E low depth s p f ds r arg d N :=
  OpenExtension E low depth (State N (next s)) (root p) (NativeCxxValue.path p) ds r d
    (local_argument (memory s) p f arg).

Definition gap_exit_at E s p f ds r arg d es o :=
  let out := NativeUnrInPlace.resume kernel_beyond (memory s) p f o in
  refused_at E s p f ds r arg d out /\
  (match o, out with
   | Returned _ a, Returned _ b => b = a
   | Raised _ e, Raised _ z => z = e /\ caused E es z
   | _, _ => False end) /\
  exists u, ends_on out u /\ forall initial, follows initial s -> follows initial u.

(* The caller can project a token from any nested object and put
   it back under the caller's private field name. *)
Lemma projected_tokens : forall k q x w, path_get q x = Some w ->
  mentions k w = true -> mentions k x = true.
Proof.
  intros k q. induction q as [|st q IH]; intros x w Read Use; cbn [path_get] in Read.
  - now injection Read as ->.
  - destruct (step_get st x) as [v|] eqn:Step; [|discriminate].
    specialize (IH v w Read Use). destruct st, x; cbn [step_get] in Step; try discriminate.
    + rewrite mentions_obj. apply existsb_exists. exact (ex_intro _ _ (conj (field_get_in _ _ _ Step) IH)).
    + destruct (Nat.eqb i i0); [now injection Step as ->|discriminate].
    + rewrite mentions_vec. apply existsb_exists. exists v. exact (conj (nth_error_In _ _ Step) IH).
    + destruct o; [now injection Step as ->|discriminate].
    + destruct good; [now injection Step as ->|discriminate].
    + destruct good; [discriminate|now injection Step as ->].
    + destruct o; [now injection Step as ->|discriminate].
    + destruct (nth_error rows i) as [r|] eqn:R; [|discriminate]. injection Step as <-.
      rewrite mentions_map. apply existsb_exists. exists r. split; [exact (nth_error_In _ _ R)|].
      cbn [VPair mentions] in IH. now rewrite Bool.orb_false_r in IH.
Qed.

Lemma renamed_from : forall s p v f, fetch (memory s) p = Some v -> from_objects s (under f v).
Proof.
  intros s p v f Read k Held. unfold fetch in Read.
  destruct (lookup (root p) (memory s)) as [c|] eqn:L; [|discriminate].
  destruct (current p c); [|discriminate].
  exists (root p), c. split; [exact L|].
  rewrite NativeKernelTokens.carries_same in *. eapply projected_tokens; [exact Read|].
  destruct v; try exact Held. destruct fields as [|[]]; exact Held.
Qed.

Lemma restored_field : forall M p f t L, stamp M (root p) = stamp (memory t) (root p) ->
  expose_field M p f (memory t) = Some L ->
  forall initial, follows initial t -> follows initial (State L (next t)).
Proof.
  intros M p f t L Stamp Put initial Trace. unfold expose_field in Put.
  destruct (fetch (memory t) (local_place p)) as [v|] eqn:F; [|discriminate].
  eapply (WriteAt _ t false (local_place p)); [exact Trace|exact (renamed_from t _ _ f F)|].
  unfold write_field in Put. rewrite Stamp in Put. unfold stamp in Put.
  unfold assign. cbn [current root version local_place].
  destruct (lookup (root p) (memory t)) as [c|]; [exact Put|discriminate].
Qed.

Lemma gap_back : forall E low dep s p f ds r arg d N t o es,
  fetch (memory s) p = Some (under f (enc_context ds r)) ->
  assign false (memory s) p (enc_context ds r) = Some N ->
  observed (DefineGap (gap_cell E low dep s p f ds r arg d N)) es o ->
  ends_on o t -> passed N (local_argument (memory s) p f arg) (memory t) ->
  forall L, expose_field (memory s) p f (memory t) = Some L ->
    forall initial, follows initial s -> follows initial (State L (next t)).
Proof.
  intros E low dep s p f ds r arg d N t o es Read A O At Pass L Put initial Hist.
  eapply (restored_field (memory s) p f t L); [|exact Put|].
  - rewrite <- (same_stamp _ _ _ _ A).
    destruct arg; cbn [local_argument passed] in Pass;
      [now rewrite Pass|now rewrite Pass|exact (eq_sym (same_stamp _ _ _ _ Pass _))].
  - eapply (Calls _ (DefineGap (gap_cell E low dep s p f ds r arg d N))); [|exact O|exact At].
    eapply (WriteAt _ s false p); [exact Hist|exact (renamed_from _ _ _ F_definitions Read)|exact A].
Qed.

Theorem observed_gap : forall E low dep s p f ds r arg d N es o,
  fetch (memory s) p = Some (under f (enc_context ds r)) ->
  f <> F_revision -> argument_is s (enc_any_definition d) arg ->
  (forall q, arg = RMove q -> apart q p) ->
  assign false (memory s) p (enc_context ds r) = Some N ->
  observed (DefineGap (gap_cell E low dep s p f ds r arg d N)) es o ->
  gap_exit_at E s p f ds r arg d es o.
Proof.
  intros E low dep s p f ds r arg d N es o Read Name Arg Ap A Obs.
  set (y := gap_cell E low dep s p f ds r arg d N) in *.
  pose proof Obs as Copy. destruct Copy as (b & z & Start & Args & Walk & Exit).
  destruct (proj2 (proj1 NativeUnrClosed.kernel_refined _ (or_intror eq_refl)) _ Start)
    as (i & At & _ & Rep & Done).
  rewrite Args in At. injection At as <-. destruct Rep as [Ready Gap].
  destruct (proj2 Done _ _ Walk) as [_ Post]. rewrite Exit in Post. destruct Post as [_ [Cause _]].
  destruct (definition_gap_ends (choosing_as E) y Ready Gap) as (inner & [k Run] & Good).
  pose proof (observed_result _ _ _ k inner Obs (Run k (le_n k))
    ltac:(destruct inner; try contradiction; exact I)) as ->.
  assert (B : below (next s) (memory s)).
  { intros a c L. pose proof (same_stamp _ _ _ _ A a) as S. unfold stamp in S.
    rewrite L in S. destruct (lookup a N) as [z'|] eqn:Here; [exact (proj1 Ready _ _ Here)|discriminate]. }
  destruct (define_gap_refines kernel_beyond (choosing_as E) s p f ds r arg d B Read Name Arg Ap
    (open_definition_index _ Ready) Gap) as (out & _ & Unique & Ref).
  assert (Eq : NativeUnrInPlace.resume kernel_beyond (memory s) p f inner = out).
  { apply (Unique k). unfold NativeUnrInPlace.define_at. rewrite Read.
    rewrite (kept_renamed (enc_context ds r) F_definitions f eq_refl Name).
    change (under F_definitions (under f (enc_context ds r))) with (enc_context ds r).
    rewrite A. exact (f_equal (option_map (NativeUnrInPlace.resume kernel_beyond (memory s) p f))
      (Run k (le_n k))). }
  subst out. unfold gap_exit_at. cbn zeta.
  destruct inner as [t a|t e| |]; try contradiction Good;
    destruct Good as (Answer & _ & Pass);
    destruct (proj2 (argument_only _ _ _ _ _ _ _ _ Read Arg Ap A _ Pass)) as (L & _ & _ & Put).
  - destruct (answer_is_error _ _ _ Answer) as [err ->].
    unfold NativeUnrInPlace.resume, finish_at, NativeKernelGuardDefineEntry.core_refusal in *.
    cbn zeta in Ref |- *. rewrite Put in Ref |- *.
    split; [exact Ref|]. split; [reflexivity|]. exists (State L (next t)). split; [reflexivity|].
    exact (gap_back _ _ _ _ _ _ _ _ _ _ _ _ _ _ Read A Obs eq_refl Pass L Put).
  - unfold NativeUnrInPlace.resume, finish_at in Ref |- *. rewrite Put in Ref |- *.
    split; [exact Ref|]. split; [exact (conj eq_refl Cause)|]. exists (State L (next t)).
    split; [reflexivity|]. exact (gap_back _ _ _ _ _ _ _ _ _ _ _ _ _ _ Read A Obs eq_refl Pass L Put).
Qed.

(* The caller supplies one layout for both arguments. A borrow
   from the receiver uses its existing storage. *)
Theorem gap_source : forall E low dep s p f ds r arg d owners,
  below (next s) (memory s) -> fetch (memory s) p = Some (under f (enc_context ds r)) ->
  f <> F_revision -> argument_is s (enc_any_definition d) arg ->
  (forall q, arg = RMove q -> apart q p) -> walk_definition d = false ->
  native E low kernel_underlying (enc_context ds r :: owners) ->
  (exists q rest, arg = RLoc q /\ root q = root p /\
     NativeCxxValue.path q = NativeCxxValue.path p ++ rest) \/
    exposes (memory s) owners arg (enc_any_definition d) ->
  NativeUnrAdequacy.had (enc_context ds r) ->
  exists N, assign false (memory s) p (enc_context ds r) = Some N /\
    forall sigma, let i := DefineGap (gap_cell E low dep s p f ds r arg d N) in
      let b := NativeUnrClosed.before_call i sigma in
      start source_host source_octets define_point b /\ completes source_host i b /\
      forall es z o, NativeUnrTarget.path source_host b es z -> observe_exit source_host z = Some o ->
        gap_exit_at E s p f ds r arg d es o.
Proof.
  intros E low dep s p f ds r arg d owners B F Name Arg Ap Gap Layout Given Made.
  set (v := enc_context ds r) in *.
  pose proof (kept_renamed v F_definitions f eq_refl Name) as K.
  destruct (NativeKernelDefine.assign_some false _ _ _ v F (context_no_pair _ _ K)) as [c A].
  set (N := update (root p) c (memory s)) in *.
  pose proof (proj1 (checked _ _ _ (written_place _ _ _ _ _ F (context_no_pair _ _ K) A))) as Here.
  pose proof (projected_argument _ _ _ _ _ _ _ F K A Arg (any_given_even d) Ap) as Local.
  exists N. split; [exact A|]. intros sigma i b.
  assert (Begin : forall vs, native E low kernel_underlying (v :: vs) ->
      exposes N (v :: vs) (local_argument (memory s) p f arg) (enc_any_definition d) ->
      start source_host source_octets define_point b).
  { intros vs Fit Exposed. apply (NativeUnrAdequacy.reached_calls_begin i sigma); [|exact Made].
    apply image_exact in Fit as [im Image].
    split; [exact (NativeCxxHeapLogic.below_assign _ _ _ _ _ B A)|].
    split; [exact Gap|]. split.
    - cbn [i gap_cell open_definition_argument local_argument].
      destruct arg; intros q Eq Same; try discriminate. exact (proj1 (Ap _ Eq Same)).
    - exists (v :: vs), im. split; [exact Image|]. split; [|exact Exposed].
      apply (owner_here _ _ _ _ Here). now left. }
  assert (Start : start source_host source_octets define_point b).
  { destruct Given as [(q & rest & -> & Eq & Path)|Given].
    - apply (Begin owners Layout).
      pose proof (argument_reads _ _ _ (or_introl Arg)) as Read.
      pose proof (argument_reads _ _ _ (or_introl Local)) as Read'.
      destruct (lookup (root p) (memory s)) as [obj|] eqn:L.
      2: { unfold fetch in F. rewrite L in F. discriminate. }
      pose proof (carried_inside _ p f (local_place p) F_definitions q rest _ obj Read Eq Path L) as Place.
      destruct (extended_by (generation obj) (renamed f F_definitions rest) (local_place p)) as (R & P & _).
      refine (owner_part _ (v :: owners) _ _ _ (renamed f F_definitions rest) _ Here (or_introl eq_refl) _ _ Read').
      + rewrite Place. exact R.
      + rewrite Place. exact P.
    - destruct (storage_beside _ _ _ s _ _ _ _ _ _ Layout Given Local) as [Fit Exposed].
      exact (Begin [enc_any_definition d] Fit Exposed). }
  split; [exact Start|]. split.
  - destruct (proj2 (proj1 NativeUnrClosed.kernel_refined _ (or_intror eq_refl)) _ Start)
      as (j & Read & _ & _ & Done). change (Some i = Some j) in Read. now injection Read as <-.
  - intros es z o Walk Exit. eapply (observed_gap E low dep s p f ds r arg d N es o F Name Arg Ap A).
    exists b, z. exact (conj Start (conj eq_refl (conj Walk Exit))).
Qed.
