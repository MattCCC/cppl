(* The in-cell entry is a source_host start. Project the Definition's
   original blocks out of its owner when it lies beside the Context.
   An argument inside the Context needs no second copy of its storage. *)
From Stdlib Require Import List ZArith Arith Permutation.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxRepresentation NativeKernelProgram NativeKernelEncoding
  NativeKernelRepresentation NativeKernelArgumentOwners NativeKernelOwnerStorage
  NativeSourceOctets KernelEntry NativeObligations NativeKernelLent NativeKernelLentPlaces
  NativeKernelLentDefine NativeUnrHost NativeUnrInPlace
  NativeCxxTokens NativeKernelReachedTokens NativeKernelCallPoints NativeKernelLentCalls
  NativeUnrMachine NativeUnrRun NativeUnrLentMachine NativeUnrContextPlace NativeUnrLocation
  NativeUnrRevisionHistory NativeUnrNestedHistory NativeUnrPublicationHistory NativeUnrRepeatedPublication.
From CppL Require NativeKernelImageStorage NativeCxxFrames NativeKernelDefine NativeKernelTokens NativeUnrClosed NativeUnrAdequacy NativeUnrLent.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma pair_storage : forall E low U v owners w,
  native E low U (v :: owners) ->
  (exists u r, In u owners /\ path_get r u = Some w) ->
  native E low U [v;w].
Proof.
  intros E low U v owners w [Written (bs & D & Houses)] (u & r & Member & Read).
  destruct (embedded_path low U _ _ _ Read) as [Bytes Part].
  split.
  - constructor; [exact (Forall_inv Written)|]. constructor; [|constructor].
    exact (Bytes (proj1 (Forall_forall _ _) (Forall_inv_tail Written) _ Member)).
  - assert (All : portion (flat_map stored owners) (stored u)).
    { destruct (in_split _ _ Member) as (xs & ys & ->).
      exists (flat_map stored xs), (flat_map stored ys). now rewrite flat_map_app. }
    destruct (portion_trans _ _ _ All Part) as (pre & post & Layout).
    cbn [flat_map] in Houses |- *. rewrite Layout in Houses. rewrite app_nil_r.
    destruct (housed_split _ _ _ _ Houses) as (a & b & -> & A & B).
    destruct (portion_storage E _ (stored w) b (ex_intro _ pre (ex_intro _ post eq_refl)) (drop_blocks _ _ D) B)
      as (l & m & n & -> & _ & C).
    exists (a ++ m). split; [|exact (Forall2_app A C)].
    apply (middle_blocks l _ n). destruct D as [bs [P Fit]]. exists bs. split; [|exact Fit].
    eapply Permutation_trans; [|exact P]. rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

Lemma owner_part : forall M owners p v q r w, fetch M p = Some v -> In v owners ->
  root q = root p -> path q = path p ++ r -> fetch M q = Some w ->
  borrow M owners q w.
Proof.
  intros M owners p v q r w F Member E P R.
  pose proof (path_read _ _ _ _ _ _ F R E P) as Read.
  unfold fetch in F, R. rewrite E in R. destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c); [|discriminate]. destruct (current q c) eqn:C; [|discriminate].
  exists c, (path p), r, v. rewrite E. exact (conj L (conj C (conj P (conj F (conj Member Read))))).
Qed.

Lemma owner_here : forall M owners p v, fetch M p = Some v -> In v owners -> borrow M owners p v.
Proof. intros. exact (owner_part _ _ _ _ p [] _ H H0 eq_refl (eq_sym (app_nil_r _)) H). Qed.

Lemma storage_beside : forall E low U s owners v w r s' r',
  native E low U (v :: owners) -> exposes (memory s) owners r w ->
  argument_is s' w r' ->
  native E low U [v;w] /\ exposes (memory s') [v;w] r' w.
Proof.
  intros E low U s owners v w r s' r' N Given Arg.
  split.
  - apply (pair_storage _ _ _ _ _ _ N). destruct r as [t|q|q].
    + destruct Given as [-> Mem]. exists w, []. now split.
    + destruct Given as (c & a & b & u & _ & _ & _ & _ & Member & R). now exists u, b.
    + destruct Given as (c & a & b & u & _ & _ & _ & _ & Member & R). now exists u, b.
  - destruct r' as [t|q|q].
    + specialize (Arg 0). cbn [read] in Arg. injection Arg as ->. split; [reflexivity|now right; left].
    + exact (owner_here _ [v;w] _ _ (argument_reads _ _ _ (or_introl Arg)) (or_intror (or_introl eq_refl))).
    + exact (owner_here _ [v;w] _ _ (argument_reads _ _ _ (or_intror Arg)) (or_intror (or_introl eq_refl))).
Qed.

(* The argument can be a subobject of the receiver or belong to an
   independent owner. Both complete and incomplete definitions keep the
   original blocks, even when the name of the private field changes. *)
Lemma local_storage : forall E low s owners p f v w arg s',
  fetch (memory s') (local_place p) = Some v ->
  argument_is s w arg ->
  argument_is s' w (local_argument (memory s) p f arg) ->
  native E low kernel_underlying (v :: owners) ->
  (exists q rest, arg = RLoc q /\ root q = root p /\
     NativeCxxValue.path q = NativeCxxValue.path p ++ rest) \/
    exposes (memory s) owners arg w ->
  exists vs, native E low kernel_underlying (v :: vs) /\
    exposes (memory s') (v :: vs) (local_argument (memory s) p f arg) w.
Proof.
  intros E low s owners p f v w arg s' Here Arg Local Layout [(q & rest & -> & Eq & Path)|Given].
  - exists owners. split; [exact Layout|].
    pose proof (argument_reads _ _ _ (or_introl Arg)) as Read.
    pose proof (argument_reads _ _ _ (or_introl Local)) as Read'.
    destruct (lookup (root p) (memory s)) as [obj|] eqn:L.
    2: { unfold fetch in Read. rewrite Eq,L in Read. discriminate. }
    pose proof (carried_inside _ p f (local_place p) F_definitions q rest _ obj Read Eq Path L) as Place.
    destruct (extended_by (generation obj) (renamed f F_definitions rest) (local_place p)) as (R & P & _).
    refine (owner_part _ (v :: owners) _ _ _ (renamed f F_definitions rest) _ Here (or_introl eq_refl) _ _ Read').
    + rewrite Place. exact R.
    + rewrite Place. exact P.
  - exists [w]. exact (storage_beside _ _ _ s _ _ _ _ _ _ Layout Given Local).
Qed.

Lemma in_cell_owed : forall x g f owners, lendable x g f -> f <> F_revision ->
  native (host x) (host_low_byte_first x) kernel_underlying (context_before x :: owners) ->
  NativeUnrLent.of_the_context x (definition_argument x) \/
    exposes (memory (store_before x)) owners (definition_argument x) (given_definition x) ->
  exists N,
    assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N /\
    owed (Define (in_cell x g f N)).
Proof.
  intros x g f owners H Name Layout Given.
  destruct (entered kernel_beyond _ _ _ H Name) as (N & A & Ready & _). exists N. split; [exact A|].
  destruct Ready as (B & C & _ & Arg & Ap & _). set (y := in_cell x g f N) in *.
  destruct H as (_ & _ & _ & Old & Outside & _).
  assert (Origin : (exists q rest, definition_argument x = RLoc q /\ root q = root (reached_by x g) /\
      NativeCxxValue.path q = NativeCxxValue.path (reached_by x g) ++ rest) \/
    exposes (memory (store_before x)) owners (definition_argument x) (given_definition x)).
  { destruct Given as [Inside|Given]; [|now right]. left.
    destruct (definition_argument x) as [v|q|q] eqn:Q; [contradiction Inside| |].
    - destruct Inside as (E & r & P). now exists q,r.
    - destruct Inside as (E & r & P). exact (False_rect _ (proj1 (Outside _ eq_refl E) r P)). }
  destruct (local_storage _ _ (store_before x) _ (reached_by x g) f _ _ _ (store_before y)
    C Old Arg Layout Origin) as (vs & Fit & Exposed).
  split; [exact B|]. split.
  - intros p E Same. exact (proj1 (Ap _ E Same)).
  - apply NativeKernelImageStorage.image_exact in Fit as [im Image].
    exists (context_before x :: vs), im. split; [exact Image|]. split; [|exact Exposed].
    apply (owner_here _ _ _ _ C). now left.
Qed.

Theorem starts_in_cell : forall x g f owners, lendable x g f -> f <> F_revision ->
  native (host x) (host_low_byte_first x) kernel_underlying (context_before x :: owners) ->
  NativeUnrLent.of_the_context x (definition_argument x) \/
    exposes (memory (store_before x)) owners (definition_argument x) (given_definition x) ->
  NativeUnrAdequacy.had (context_before x) ->
  exists N,
    assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N /\
    forall sigma, NativeUnrTarget.start source_host source_octets define_point
      (NativeUnrClosed.before_call (NativeUnrTarget.Define (in_cell x g f N)) sigma).
Proof.
  intros x g f owners H Name Layout Given Made.
  destruct (in_cell_owed _ _ _ _ H Name Layout Given) as (N & A & O).
  exists N. split; [exact A|]. intros sigma.
  exact (NativeUnrAdequacy.reached_calls_begin _ sigma O Made).
Qed.

Lemma projected_bound : forall s p v h, reached s -> fetch (memory s) p = Some v ->
  passes_below (next s) (RVal (under h v)).
Proof.
  intros s p v h R F k Carr. rewrite NativeKernelTokens.carries_same in Carr.
  exact (under_named _ h _ (fetch_under _ _ _ _ F
    (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ R))) k Carr).
Qed.

(* Transfer the very same revision across the field name. Changing
   a generation alone introduces neither an object nor a token. *)
(* Receiving the same object back does not depend on the age order of the caller stack. *)
Lemma exposed_context : forall M p h t N ds r,
  fetch (memory t) (local_place p) = Some (enc_context ds r) ->
  expose_field M p h (memory t) = Some N ->
  (reached t -> reached (State N (next t))) /\
  forall name ds' r', fetch N p = Some (under name (enc_context ds' r')) ->
    fetch (memory t) (local_place p) = Some (enc_context ds' r').
Proof.
  intros M p h t N ds r F Put.
  unfold expose_field in Put. rewrite F in Put. unfold write_field in Put.
  destruct (stamp M (root p)) as [k|]; [|discriminate].
  destruct (lookup (root p) (memory t)) as [[j x]|] eqn:L; [|discriminate].
  cbn [contents] in Put.
  destruct (path_set _ _ _) as [w|] eqn:Write; [|discriminate]. injection Put as <-.
  split.
  - intro R. pose proof (projected_bound _ _ _ h R F) as Bound.
    assert (A : assign false (memory t) (local_place p) (under h (enc_context ds r)) =
        Some (update (root p) (Cell j w) (memory t))).
    { unfold assign. cbn [local_place root]. rewrite L. cbn [local_place current version
        NativeCxxValue.path generation contents]. now rewrite Write. }
    pose proof (reached_assign _ false _ _ _ R Bound A) as Changed.
    pose proof (generation_only _ (root p) j w k Changed (NativeCxxFrames.update_same _ _ _ _ L)) as G.
    cbn [memory next] in G. now rewrite NativeCxxFrames.update_update in G.
  - intros name ds' r' Read. rewrite F. unfold fetch in F, Read.
    cbn [local_place root] in F. rewrite L in F. cbn [current local_place version contents NativeCxxValue.path] in F.
    rewrite (NativeCxxFrames.update_same _ _ _ _ L) in Read.
    destruct (current p _) in Read; [|discriminate]. cbn [contents] in Read.
    rewrite (NativeKernelDefine.path_get_set _ _ _ _ _ F ltac:(intros; discriminate) Write) in Read.
    exact (f_equal Some (same_context _ _ _ _ _ _ (some_same _ _ Read))).
Qed.

Lemma visible_history : forall M p h t N ds r, reached t ->
  fetch (memory t) (local_place p) = Some (enc_context ds r) ->
  expose_field M p h (memory t) = Some N ->
  reached (State N (next t)) /\
  forall name ds' r', fetch N p = Some (under name (enc_context ds' r')) ->
    fetch (memory t) (local_place p) = Some (enc_context ds' r').
Proof.
  intros M p h t N ds r R F Put.
  destruct (exposed_context _ _ _ _ _ _ _ F Put) as [Keep Read].
  exact (conj (Keep R) Read).
Qed.

Lemma resumed_history : forall x g f N o t,
  extends_well (in_cell x g f N) (Some o) ->
  revision_exit (in_cell x g f N) None t -> ends_on o t ->
  let out := resume kernel_beyond (memory (store_before x)) (reached_by x g) f o in
  forall u, ends_on out u -> revision_exit x g u.
Proof.
  intros x g f N o t W (R & Le & Fresh & Built) End.
  assert (There : exists ds r, fetch (memory t) (local_place (reached_by x g)) = Some (enc_context ds r)).
  { destruct o as [u a|u e| |]; try contradiction W; cbn [ends_on] in End; subst u.
    - destruct W as (_ & T & _ & [(d & token & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F & _)
        |(e & _ & _ & F)]); [exists (context_definitions x ++ [d]), (Some token)|exists (context_definitions x), (context_revision x)]; exact F.
    - exists (context_definitions x), (context_revision x). exact (proj2 (proj2 (proj2 (proj2 W)))). }
  destruct There as (ds & r & F).
  assert (After : forall h U,
    expose_field (memory (store_before x)) (reached_by x g) h (memory t) = Some U ->
    revision_exit x g (State U (next t))).
  { intros h U Put.
    destruct (visible_history _ _ _ _ _ _ _ R F Put) as [Ru Read].
    split; [exact Ru|]. split; [exact Le|]. split.
    - intros name d token New. exact (Fresh F_definitions d token (Read _ _ _ New)).
    - intros name all rev B New. exact (Built F_definitions all rev B (Read _ _ _ New)). }
  destruct o as [u a|u e| |]; try contradiction W; cbn [ends_on] in End; subst u;
    unfold resume, finish_at; cbn zeta;
    destruct (expose_field _ _ _ _) as [U|] eqn:Put; intros result Last; try contradiction Last;
    cbn [ends_on] in Last; subst result; exact (After _ _ Put).
Qed.

Lemma installed_in_cell : forall x g f u, lendable x g f ->
  extends_in_place kernel_beyond x g f (Some (Returned u success)) -> installed x g f u.
Proof.
  intros x g f u H Well.
  exact (cell_write _ _ _ _ _ _ Well (fun M => handed_memory _ _ _ M H)).
Qed.

Definition in_place_exit x g f es o :=
  let out := resume kernel_beyond (memory (store_before x)) (reached_by x g) f o in
  extends_in_place kernel_beyond x g f (Some out) /\
  (match o, out with
   | Returned _ a, Returned _ b => b = a
   | Raised _ e, Raised _ z => z = e /\ caused (host x) es z
   | _, _ => False
   end) /\
  exists u, ends_on out u /\
    (forall inner, o = Returned inner success -> f <> F_revision ->
      committed kernel_beyond x g f u) /\
    (reached (store_before x) -> revision_exit x g u /\
      (forall inner, o = Returned inner success -> f <> F_revision ->
        issued kernel_beyond x g f u /\ publication_history x g u)).

Theorem observed_in_cell : forall x g f N s es z o, lendable x g f ->
  assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N ->
  start source_host source_octets define_point s ->
  observe_arguments source_host s = Some (Define (in_cell x g f N)) ->
  NativeUnrTarget.path source_host s es z -> observe_exit source_host z = Some o ->
  in_place_exit x g f es o.
Proof.
  intros x g f N s es z o H A Start Args Walk Exit.
  destruct (proj2 (proj1 NativeUnrClosed.kernel_refined _ (or_intror eq_refl)) _ Start)
    as (i & Read & _ & _ & Done). rewrite Args in Read. injection Read as <-.
  destruct (proj2 Done _ _ Walk) as [_ Post]. rewrite Exit in Post. destruct Post as [_ [Cause W]].
  pose proof (resume_refines kernel_beyond _ _ _ _ o H A W) as Well.
  unfold in_place_exit. cbn zeta.
  set (out := resume kernel_beyond (memory (store_before x)) (reached_by x g) f o) in *.
  split; [exact Well|].
  assert (History : forall u, ends_on out u -> reached (store_before x) -> revision_exit x g u).
  { intros u End R.
    assert (Ready : reached (store_before (in_cell x g f N))).
    { exact (reached_assign _ false _ _ _ R
        (projected_bound _ _ _ F_definitions R (proj1 (proj2 H))) A). }
    assert (Finished : exists t, ends_on o t).
    { destruct o; try contradiction W; eexists; reflexivity. }
    destruct Finished as [t At].
    pose proof (source_history (Define (in_cell x g f N)) _ _ _ _ t Start Args Walk Exit At Ready) as Hist.
    exact (resumed_history x g f N o t W Hist At u End). }
  assert (Same : match o, out with
    | Returned _ a, Returned _ b => b = a
    | Raised _ e, Raised _ z => z = e /\ caused (host x) es z
    | _, _ => False end).
  { unfold out in *. destruct o; try contradiction W; unfold resume, finish_at in *; cbn zeta in *;
      destruct (expose_field _ _ _ _); try contradiction Well; [reflexivity|exact (conj eq_refl Cause)]. }
  split; [exact Same|].
  assert (Finished : exists u, ends_on out u).
  { destruct out; try contradiction Well; eexists; reflexivity. }
  destruct Finished as [u At]. exists u. split; [exact At|].
  assert (Success : forall inner, o = Returned inner success -> out = Returned u success).
  { intros inner ->. destruct out; try contradiction Same. now cbn [ends_on] in At; subst. }
  assert (Commit : forall inner, o = Returned inner success -> f <> F_revision ->
      committed kernel_beyond x g f u).
  { intros inner Ok Name. rewrite (Success _ Ok) in Well.
    exact (commit_named _ _ _ _ _ kernel_beyond_past H Name Well). }
  split; [exact Commit|]. intro R. specialize (History u At R). split; [exact History|].
  intros inner Ok Name. rewrite (Success _ Ok) in Well.
  pose proof (installed_in_cell _ _ _ _ H Well) as Write.
  split.
  - exact (installed_issued _ _ _ _ _ (proj1 (NativeKernelTokens.tokens_below_under _)
      (reached_below _ (proj1 History))) (fun _ => Commit inner Ok Name) Write).
  - exact (installed_history _ _ _ _ R H Write History).
Qed.

(* No restriction on the container path, on argument passing, on the
   order chosen at any step, or on an allocation being refused. *)
Theorem versioned_source : forall x g f owners, lendable x (Some g) f -> f <> F_revision ->
  native (host x) (host_low_byte_first x) kernel_underlying (context_before x :: owners) ->
  NativeUnrLent.of_the_context x (definition_argument x) \/
    exposes (memory (store_before x)) owners (definition_argument x) (given_definition x) ->
  NativeUnrAdequacy.had (context_before x) ->
  exists N,
    assign false (memory (store_before x)) (reached_by x (Some g)) (context_before x) = Some N /\
    is_loan x (Some g) f /\
    forall sigma, let i := Define (in_cell x (Some g) f N) in
      let s := NativeUnrClosed.before_call i sigma in
      start source_host source_octets define_point s /\ completes source_host i s /\
      forall es z o, NativeUnrTarget.path source_host s es z -> observe_exit source_host z = Some o ->
        in_place_exit x (Some g) f es o.
Proof.
  intros x g f owners H Name Layout Given Made.
  destruct (starts_in_cell _ _ _ _ H Name Layout Given Made) as (N & A & Start).
  exists N. split; [exact A|]. split.
  - unfold is_loan, is_lent. rewrite (context_named _ _ Name). apply Bool.orb_true_r.
  - intros sigma i s. split; [exact (Start sigma)|]. split.
    + destruct (proj2 (proj1 NativeUnrClosed.kernel_refined _ (or_intror eq_refl)) _ (Start sigma))
        as (j & Read & _ & _ & Done). change (Some i = Some j) in Read. now injection Read as <-.
    + intros es z o Walk Exit. exact (observed_in_cell _ _ _ _ _ _ _ _ H A (Start sigma) eq_refl Walk Exit).
Qed.
