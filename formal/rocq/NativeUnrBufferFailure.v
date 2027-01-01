(* A storage failure must be paid for by a refused request in this
   member run. The allocator sees Slots at entry and a copy may
   ask again at a later clock. Recover the actual event from the notes. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferLogic NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferCalls NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferReturn NativeUnrBufferSize.
From CppL Require Import NativeUnrBufferClient NativeUnrBufferSimple.
From CppL Require Import NativeCxxHeapLogic NativeUnrBufferReply NativeUnrBufferIndex.
From CppL Require Import NativeUnrAdaptive.
From CppL Require NativeUnrRun NativeUnrBufferBound NativeUnrSource NativeUnrLibrary.
From CppL Require Import NativeUnrBufferTags.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Inductive denied (c stop : nat) (ns : list note) (x : exception_kind) : Prop :=
| NoStorage q t s k : In (Claimed c q [Slots t s k] (Some x)) ns -> c < stop ->
    denied c stop ns x
| NoCopy n ds : In (Acquired n ds (Some x)) ns -> c < n < stop -> denied c stop ns x.

Lemma noted_request : forall E y fs ns z d n q ds,
  bruns E (kernel_buffer E) y fs ns z -> In d ns -> asking d = [(n,q,ds)] ->
  In (RequestAt n q ds) fs /\ answered E d.
Proof.
  intros E y fs ns z d n q ds Run I Ask. split.
  - assert (In (n,q,ds) (flat_map question fs)) as Found.
    { rewrite (bruns_questions _ _ _ _ _ _ Run). apply in_flat_map. exists d.
      split; [exact I|]. rewrite Ask. left. reflexivity. }
    apply in_flat_map in Found as (e & Ev & Eq).
    destruct e; cbn [question In] in Eq; try contradiction.
    destruct Eq as [Eq|[]]. injection Eq as -> -> ->. exact Ev.
  - exact (proj1 (Forall_forall _ _) (bruns_answered _ _ _ _ _ _ Run) d I).
Qed.

Lemma denied_at : forall E pi c room stop y fs ns z x,
  (forall n, pi n = member_pol E c room n) -> bruns E (kernel_buffer E) y fs ns z ->
  denied c stop ns x ->
  exists n q ds, In (RequestAt n q ds) fs /\ c <= n < stop /\ serve (replying E pi) n q ds = Some x.
Proof.
  intros E pi c room stop y fs ns z x Pol Run Denied.
  destruct Denied as [q t s k I Lt|n ds I Lt].
  - destruct (noted_request _ _ _ _ _ _ c q [Slots t s k] Run I eq_refl) as [R A].
    do 3 eexists. split; [exact R|]. split; [lia|].
    rewrite (member_pol_slots E pi c t room (Pol c)). symmetry. exact A.
  - destruct (noted_request _ _ _ _ _ _ n 0 ds Run I eq_refl) as [R A].
    do 3 eexists. split; [exact R|]. split; [lia|].
    rewrite (member_pol_serves E pi c room n (ltac:(lia)) (Pol n)). symmetry. exact A.
Qed.

Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Lemma raised_return : forall i sigma m gs ns h x,
  let E := allocator (environment i) in
  bruns E (kernel_buffer E) (started_at E m) gs ns (BStopped (Raised h x)) ->
  Forall defined gs ->
  (storage_failure x = true -> denied (next (client (p_store m))) (next (client h)) ns x) ->
  tidy E (p_held m) h -> tagged (p_held m) (memory (view F (p_held m) h)) ->
  restored i sigma m (p_held m) ->
  comes_back i (answers i m) (p_index m) (p_args m) (view F (p_held m) (p_store m))
    (Raised (view F (p_held m) h) x) -> certified i sigma m.
Proof.
  intros i sigma m gs ns h x E Run Safe Denied T Tags (G & Le & A) Back. subst E.
  right. split.
  - exists gs, ns, h, (Thrown x). exact (conj Run Safe).
  - intros fs ms o R. cbv zeta. intros e z St. destruct (same_stop _ _ _ _ _ _ _ _ Run R) as (_ & _ & <-).
    cbv beta iota zeta delta [stepP advance ppace fst snd pstep pleave parranges] in St. injection St as <- <-.
    destruct (Back sigma (p_next m) (p_frames m)) as (es & (C & Ne & Give) & Paid).
    destruct (Give G Le) as (G' & Le' & Ob & Gr).
    exists es, (sigma,Unwound x (p_frames m) (view F (p_held m) h)).
    split; [exact Ne|]. split; [exact C|]. split.
    + split; [split; [reflexivity | constructor; exact T]|]. split; [|exact I].
      exists G'. split; [exact Le'|]. split; [|exact Tags]. intros a Ow. rewrite Ob, Gr. exact (A a Ow).
    + right. intros z' Eq. cbv beta iota zeta delta [stepP advance ppace fst snd pstep pleave parranges] in Eq.
      injection Eq as <-. split.
      * pose proof (course_runs (environment i) enter open (answers i m) _ _ _ C) as Runs.
        refine (proj2 (proj2 (requests_between _ _ _ _ Runs _))). intros [Bad|Bad]; discriminate Bad.
      * intros es' x' (before & ps & qs & -> & Prefix) Ca.
        specialize (Paid x' Ca). subst x'. destruct Ca as (op & part & needs & _ & Refused).
        specialize (Denied (serve_kind _ _ _ _ _ Refused)).
        destruct (same_stop _ _ _ _ _ _ _ _ Run Prefix) as [<- _].
        destruct (denied_at _ (answers i m) _ (j_room (joint_of (member (allocator (environment i))) m))
          _ _ _ _ _ _ (fun _ => eq_refl) Run Denied) as (n & q & ds & I & Lt & Ask).
        exists n,q,ds. split; [apply in_or_app; right; exact I | exact (conj Lt Ask)].
Qed.

(* Take the detailed note contract and the agreement theorem on one
   execution. Determinism identifies both the notes and the result. *)
Lemma ends_together : forall E prog h P Q,
  bwp E (kernel_buffer E) prog h P -> bwp E (kernel_buffer E) prog h Q ->
  exists gs ns h' r, bruns E (kernel_buffer E) (BRunning (prog BReturn) [] h) gs ns
    (NativeUnrBufferBound.finish h' r) /\ Forall defined gs /\ P ns h' r /\ Q ns h' r.
Proof.
  intros E prog h P Q HP HQ.
  destruct (NativeUnrBufferBound.ends _ _ _ _ _ HP) as (gs & ns & h' & r & Run & Safe & Post).
  destruct (NativeUnrBufferBound.ends _ _ _ _ _ HQ) as (fs & ms & t & s & Run' & _ & Post').
  exists gs,ns,h',r. split; [exact Run|]. split; [exact Safe|]. split; [exact Post|].
  destruct (same_stop _ _ _ _ _ _ _ _ Run Run') as (_ & <- & Eq).
  destruct r, s; try discriminate Eq; injection Eq as <- <-; exact Post'.
Qed.

Lemma raised_frame : forall i sigma m gs ns h x,
  let E := allocator (environment i) in
  bruns E (kernel_buffer E) (started_at E m) gs ns (BStopped (Raised h x)) ->
  Forall defined gs ->
  (storage_failure x = true -> denied (next (client (p_store m))) (next (client h)) ns x) ->
  tidy E (p_held m) h -> frame_result (p_held m) (memory (view F (p_held m) (p_store m)))
     (memory (view F (p_held m) h)) ->
  restored i sigma m (p_held m) ->
  comes_back i (answers i m) (p_index m) (p_args m) (view F (p_held m) (p_store m))
    (Raised (view F (p_held m) h) x) -> framed_member i sigma m.
Proof.
  intros i sigma m gs ns h x E Run Safe Denied T [Tags Keep] Rest Back.
  right. split.
  - split;[exact (raised_return i sigma m gs ns h x Run Safe Denied T Tags Rest Back)|].
    intros fs ms o Stop. destruct (same_stop _ _ _ _ _ _ _ _ Run Stop) as (_ & _ & <-).
    exact Back.
  - intros fs ms o Stop. destruct (same_stop _ _ _ _ _ _ _ _ Run Stop) as (_ & _ & <-).
    exact Keep.
Qed.
