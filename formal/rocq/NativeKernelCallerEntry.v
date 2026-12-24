From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker Linear LinearCanonical CheckedSubstitution
  NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory
  NativeKernelFactRange NativeKernelFactReplay NativeKernelEvidence NativeKernelChecker NativeKernelCheckLin
  NativeKernelFactEvidence NativeKernelFactSystem NativeKernelLinearSystemMain
  NativeKernelFactLifetime NativeKernelFactConsumption NativeKernelFrameBufferCheck
  NativeKernelFactProjection NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend NativeKernelFactLayout
  NativeKernelFactTeardown NativeKernelFactScope NativeKernelPropositions NativeKernelLogic.
From CppL Require NativeKernelContainerFailures.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


From CppL Require Import NativeKernelFactFrames NativeKernelFactChecks.

From CppL Require Import NativeKernelCallerStorage NativeKernelFactLoop.

From CppL Require Import NativeKernelCallerSteps.

From CppL Require Import NativeKernelCallerLoop NativeKernelFactBranch.

From CppL Require Import NativeKernelCallerFinish.

From CppL Require Import NativeKernelCallerScope NativeKernelFactRoot NativeKernelOpenCoverage NativeKernelGuardWalks NativeKernelGuardEntry
  NativeKernelAcceptance NativeKernelPublicBindings NativeKernelPublicTrace
  NativeKernelSizes NativeKernelValidation NativeKernelRepresentation NativeKernelRefutes
  KernelEntry NativeObligations NativeKernelSoundness NativeKernelFrameBufferPublication.

(* The parameter places are the ones produced by bind_reference.
   Both stacks start empty. The assumptions cell is allocated only
   after validation returns and locals.clear() advances the generation. *)
(* The if-initializer owns the validation result until the branch
   has been selected. Popping its cell does not rewind the counter. *)
Definition local_result r :=
  match r with
  | RVal v => with_cell v (fun p =>
      value <- load p ;
      match value with VExp _ _ ok _ => ret ok | _ => undefined end)
  | _ => undefined
  end.

Lemma local_result_spec : forall M j t u ok w,
  wp (local_result (RVal (VExp t u ok w)))
    (fun s b => s = State M (S j) /\ b = ok) (fun _ _ => False) (State M j).
Proof.
  intros. apply wp_cell. apply wp_chain. eapply wp_load;
    [exact (fetch_cell _ _ _ _ (lookup_cons_eq _ _ _))|reflexivity|].
  apply wp_ret. now repeat split.
Qed.

(* The comparison of the depth limit with the largest value of its type
   is a group whose operands may interfere: the counter moves on once
   before either operand is evaluated. *)
Definition group_tick : exec unit := fun _ s => Some (Returned (State (memory s) (S (next s))) tt).

Lemma wp_group_tick : forall (Q : state -> unit -> Prop) E M n,
  Q (State M (S n)) tt -> wp group_tick Q E (State M n).
Proof. intros Q E M n H. exact (wp_now _ group_tick _ tt Q E (State M n) (fun _ => eq_refl) H). Qed.

Lemma pure_group_tick : forall A (m : exec A) M n P X,
  pure m M (S n) P X -> pure (group_tick ;; m) M n P X.
Proof.
  intros A m M n P X H. unfold pure. apply wp_chain, wp_group_tick.
  eapply wp_mono; [exact H| |]; intros t a (Mem & Time & Ok);
    (split; [exact Mem|split; [lia|exact Ok]]).
Qed.

(* What follows the guard: its first cell is that of the locals. *)
Definition bound_rest E ctx goal proof limits :=
  with_cell (locals_value []) (fun locals =>
    formed <- kernel E (check_function "validate_proposition" 0)
      [RLoc ctx; RLoc locals; RLoc goal; RLoc limits; RVal (VInt (KI 32) 0)] ;
    ok <- local_result formed ;
    if ok then
        call_method E kernel_layout MClear (RLoc locals) [] ;;
        with_cell (premises_value []) (fun assumptions =>
          run_linear_at E (RLoc ctx) (root locals) (root assumptions) goal proof limits 0)
    else ret false).

(* The depth test, then the block of the guard as the text of `check` has it,
   then the rest. The Rejection of a gap is a refusal like the others. *)
Definition bound_linear E ctx goal proof limits :=
  group_tick ;;
  depth <- load (member limits F_max_term_depth) ;
  match depth with
  | VInt (KU 32) n =>
    if (n <? 4294967295)%Z then
      gone <- run_stmt E (arguments ctx goal proof limits) guard_block (fun _ => ret CNext) ;
      match gone with
      | CNext => bound_rest E ctx goal proof limits
      | CReturn _ => ret false
      | _ => undefined
      end
    else ret false
  | _ => undefined
  end.

(* Whole objects pass the guard, or a vector gets no storage. *)
Lemma guard_passes_whole : forall E c p e l P ev M n
    (Q : state -> control -> Prop) (X : state -> exception_kind -> Prop),
  below n M -> fits_prop P -> fits_evid ev ->
  fetch M p = Some (enc_prop P) -> fetch M e = Some (enc_evid ev) ->
  (forall w, n <= w -> Q (State M w) CNext) ->
  (forall w x, n <= w -> only_allocation x -> X (State M w) x) ->
  wp (run_stmt E (arguments c p e l) guard_block (fun _ => ret CNext)) Q X (State M n).
Proof.
  intros * B FP FE Fp Fe HQ HX.
  destruct (prop_is_open P FP) as [WP EP], (evid_is_open ev FE) as [We Ee].
  rewrite <- EP in Fp. rewrite <- Ee in Fe.
  apply (guard_runs E c p e l _ _ M n Q X B Fp Fe); [|exact HX].
  intros w Lw. unfold guard_answer. rewrite WP, We. exact (HQ w Lw).
Qed.

Lemma public_stacks : forall ds rev L M l ctx lim g m,
  below l M -> context_fits ds -> limits_fit L ->
  (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  fetch M ctx = Some (enc_context ds rev) -> fetch M lim = Some (enc_limits L) ->
  S l <= m ->
  proof_state ds L [] [] (RLoc ctx) (RLoc lim) l (S m)
    (evidence_frame M l (S g) (S m) 0) (S (S m)).
Proof.
  intros * B C D Bound Ctx Lim Le.
  pose proof (fetch_root _ _ _ _ Ctx B). pose proof (fetch_root _ _ _ _ Lim B).
  assert (Ext : extends M (evidence_frame M l (S g) (S m) 0)).
  { eapply extends_cons; [|exact B|lia].
    eapply extends_cons; [apply extends_refl|exact B|lia]. }
  split.
  - apply below_cons; [apply below_cons; [eapply below_later; [exact B|lia]|lia]|lia].
  - split; [split; [exact C|exists rev; exact (fetch_extends _ _ _ _ Ctx Ext)]|].
    split; [split; [exact D|exact (fetch_extends _ _ _ _ Lim Ext)]|].
    split; [exact Bound|]. split; [lia|].
    split; [exists (S g); apply lookup_there; [apply lookup_cons_eq|lia]|].
    split; [exists 0; apply lookup_cons_eq|]. split; [exact I|]. split; [unfold fits_size; cbn; lia|].
    split; [exact I|]. split; [unfold fits_size; cbn; lia|]. cbn [away]. lia.
Qed.

Lemma public_place : forall M l p v g m,
  below l M -> S l <= m -> fetch M p = Some v ->
  fetch (evidence_frame M l (S g) (S m) 0) p = Some v /\ away (RLoc p) l (S m).
Proof.
  intros * B Le Read. split.
  - eapply fetch_extends; [exact Read|]. eapply extends_cons; [|exact B|lia].
    eapply extends_cons; [apply extends_refl|exact B|lia].
  - pose proof (fetch_root _ _ _ _ Read B). cbn [away]. lia.
Qed.

Theorem run_bound_linear : forall E, validate_at E -> check_under_at E ->
  (forall Q, alone_case E Q) ->
  (forall a b c d, alike E (check_function "validate_proposition" 0)
    [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KI 32) 0)]
    [RLoc a; RLoc b; RLoc c; RLoc d; RVal (VInt (KU 32) 0)]) ->
  arithmetic_with_empty -> refutes_refines ->
  forall ds rev L P fs k M l ctx goal proof lim,
  below l M -> context_fits ds -> limits_fit L -> fits_prop P -> fits_evid (NELin fs k) ->
  fetch M ctx = Some (enc_context ds rev) -> fetch M goal = Some (enc_prop P) ->
  fetch M proof = Some (enc_evid (NELin fs k)) -> fetch M lim = Some (enc_limits L) ->
  pure (bound_linear E ctx goal proof lim) M l (justified ds L P fs k) linear_exception.
Proof.
  intros E Validate Under Alone Zero System Refute ds rev L P fs k M l ctx goal proof lim
    B C D FP Fit Ctx Goal Ev Lim.
  unfold bound_linear. apply pure_group_tick.
  apply (below_later _ (S l)) in B; [|lia]. revert B. generalize (S l). clear l. intros l B.
  unfold pure. apply wp_chain. eapply wp_load;
    [exact (fetch_member _ _ F_max_term_depth _ (V_index (max_term_depth L)) Lim eq_refl)|reflexivity|].
  cbv beta iota. destruct (Z.ltb_spec (Z.of_nat (max_term_depth L)) 4294967295) as [Bound|Full].
  2: { apply wp_ret. split; [reflexivity|]. split; [reflexivity|intros Bad; discriminate]. }
  apply wp_chain. apply (guard_passes_whole E ctx goal proof lim P (NELin fs k) M l _ _ B FP Fit Goal Ev).
  2: { intros w x Lw Ox. split; [reflexivity|]. split; [exact Lw|now left]. }
  intros w Lw. cbv beta iota. apply (below_later _ w) in B; [|exact Lw].
  apply (pure_later _ _ M l w _ _ Lw). clear Lw. revert B. generalize w. clear l w. intros l B.
  unfold pure, bound_rest.
  pose proof (fetch_root _ _ _ _ Ctx B) as Rc. pose proof (fetch_root _ _ _ _ Goal B) as Rg.
  pose proof (fetch_root _ _ _ _ Lim B) as Rd.
  assert (Ext : extends M (local_frame M l 0)).
  { eapply extends_cons; [apply extends_refl|exact B|lia]. }
  assert (Init : alone_state ds L [] (RLoc ctx) (RLoc lim) l (local_frame M l 0) (S l)).
  { split; [apply below_cons; [eapply below_later; [exact B|lia]|lia]|].
    split; [split; [exact C|exists rev; exact (fetch_extends _ _ _ _ Ctx Ext)]|].
    split; [split; [exact D|exact (fetch_extends _ _ _ _ Lim Ext)]|].
    split; [exact Bound|]. split; [exists 0; apply lookup_cons_eq|]. split; [exact I|].
    split; [unfold fits_size; cbn; lia|]. cbn [away]. lia. }
  apply wp_cell. apply wp_chain. apply (wp_alike _ _ _ _ _ _ _ (Zero _ _ _ _)).
  eapply (call_alone E (S (native_prop_size P)) (fun Q _ => Alone Q) ds L [] (RLoc ctx) l
    (RLoc goal) (RLoc lim) 0 P);
    [lia|exact Init|exact (fetch_extends _ _ _ _ Goal Ext)|exact FP|cbn [away]; lia|lia| |].
  2: { intros g v j x Le Bad. cbn [update]. rewrite Nat.eqb_refl. split; [reflexivity|].
       split; [reflexivity|]. split; [cbn [next]; lia|now left]. }
  intros g j r Le Ans. cbn [update]. rewrite Nat.eqb_refl.
  destruct Ans as [[[w ->] [Q [Dec Valid]]]|[w [-> _]]];
    apply wp_chain; eapply wp_mono;
    [exact (local_result_spec _ _ _ _ _ _)| |intros ? ? []|
     exact (local_result_spec _ _ _ _ _ _)| |intros ? ? []];
    intros s b [-> ->].
  2: { apply wp_ret. split; [reflexivity|]. split; [reflexivity|].
       split; [cbn [next]; lia|intros Bad; discriminate]. }
  apply encoded_prop in Dec. subst P. apply wp_chain. eapply wp_mono;
    [exact (vector_clear_spec E kernel_layout (local_frame M l g) (S j) l g (RClass C_Type) []
      (lookup_cons_eq _ _ _))| |intros ? ? []].
  intros s r [_ ->]. unfold local_frame. cbn [update]. rewrite Nat.eqb_refl. apply wp_cell.
  rename j into m. pose proof Le as Later.
  destruct (public_place _ _ _ _ g _ B Later Goal) as [ReadG AG].
  destruct (public_place _ _ _ _ g _ B Later Ev) as [ReadE AE].
  eapply wp_mono; [exact (linear_at_caller E Validate Under System Refute
    ds L [] [] (RLoc ctx) l (S m) Q fs k _ (S (S m)) goal proof lim 0
    (public_stacks _ _ _ _ _ _ _ g m B C D Bound Ctx Lim ltac:(lia))
    Fit (proj1 (prop_fits_iff Q) FP) ReadG AG ReadE AE)| |].
  - intros [V j] ok [Time [(gl & ga & Eq) Check]].
    cbn [next memory] in Time, Eq. subst V. unfold evidence_frame, local_frame.
    cbn [update]. rewrite ?Nat.eqb_refl, update_cons by lia. cbn [update]. rewrite ?Nat.eqb_refl.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [cbn [next]; lia|]. intros Accepted. destruct (Check Accepted) as [ev [Dec Good]].
    exists Q,ev. auto.
  - intros [V j] x [Time [(gl & vl & ga & va & Eq) Bad]].
    cbn [next memory] in Time, Eq. subst V. unfold evidence_frame, local_frame.
    cbn [update]. rewrite ?Nat.eqb_refl, update_cons by lia. cbn [update]. rewrite ?Nat.eqb_refl.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [cbn [next]; lia|exact Bad].
Qed.
