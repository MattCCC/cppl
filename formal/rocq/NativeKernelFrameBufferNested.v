(* Matching universal introductions in check.cpp. The prefix uses the
   actual buffer methods, the innermost checker still uses vector
   primitives. A normal return pops each binder. A throw skips those
   pops and leaves cleanup to the owning scope. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax Certificate Checker NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext
  NativeKernelFrameBufferExternal NativeKernelFrameBufferBinder NativeKernelFrameBufferLayers NativeKernelFrameBufferDescent
  NativeKernelFrameBufferReturn NativeKernelFrameBufferCheck NativeKernelEvidence
  NativeKernelPropositions NativeKernelCheckRefinement.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Fixpoint introductions (ts : list ty) (e : native_evid) :=
  match ts with
  | [] => e
  | T :: rest => NEAllI (encode_native_type T) (introductions rest e)
  end.

Lemma inner_proof : forall ts V p e,
  fetch V p = Some (enc_evid (introductions ts e)) ->
  fetch V (innermost ts p) = Some (enc_evid e).
Proof.
  induction ts as [|T ts IH]; intros V p e R; [exact R|].
  apply IH. unfold body. rewrite (read_subplace _ _ _ _ R). reflexivity.
Qed.

Lemma inner_root : forall ts p, root (innermost ts p) = root p.
Proof.
  induction ts as [|T ts IH]; intros p; [reflexivity|]. cbn [innermost]. rewrite IH. reflexivity.
Qed.

Lemma inner_fits : forall ts Q e,
  prop_fits (quantified ts Q) -> fits_evid (introductions ts e) ->
  every ty_fits ts /\ prop_fits Q /\ fits_evid e.
Proof.
  induction ts as [|T ts IH]; intros Q e Goal Ev; [exact (conj I (conj Goal Ev))|].
  destruct Goal as [Fit Goal]. destruct Ev as [_ Ev]. destruct (IH Q e Goal Ev) as [Tail More].
  exact (conj (conj Fit Tail) More).
Qed.

Lemma lift_checked : forall ds L ts G H Q e a,
  checked_under ds L (scope_after ts G) H Q e a ->
  checked_under ds L G H (quantified ts Q) (introductions ts e) a.
Proof.
  intros ds L ts. induction ts as [|T ts IH]; intros G H Q e a Check; [exact Check|].
  rewrite scope_cons in Check. destruct (IH _ _ _ _ _ Check) as [[Accept [k [Decode [l Ok]]]]|Reject].
  - left. split; [exact Accept|]. exists (EAllI T k). split.
    + cbn [introductions evid_of_native]. rewrite type_of_encoded, Decode. reflexivity.
    + exists l. intros l' Le. cbn [quantified chk]. rewrite ty_eqb_refl. exact (Ok l' Le).
  - now right.
Qed.

Lemma framed_outside : forall V pl pa vl va t,
  framed V pl pa vl va t -> apart_cells pl pa V (memory t).
Proof.
  intros V pl pa vl va t [gl [ga Eq]] z L A.
  rewrite Eq, !lookup_update_other by assumption. reflexivity.
Qed.

(* Establish the original proof_state on the actual heaps after the
   caller's normal returns. In particular no stale inner hypothesis or
   binder remains visible, and the original arguments are still live. *)
Definition restored E ds L G H pc pd pl pa V m cl ca s t :=
  below (next s) (memory s) /\
  stacks_at E s t pl pa G H cl ca /\ m <= next t /\
  apart_cells pl pa V (memory t) /\ proof_state ds L G H pc pd pl pa (memory t) (next t).

Definition resume_calls E policy ds L G H pc pd pl pa V m ts cl ca s t :=
  wp (pops (pop_source E) (length ts))
    (fun s' _ => next s' = next s /\ objects_intact (memory s) (memory s') /\
      wp (pops (pop_checker policy pl) (length ts))
        (fun t' _ => next t' = next t /\
          restored E ds L G H pc pd pl pa V m (capacity_after ts G cl) ca s' t')
        (fun _ _ => False) t)
    (fun _ _ => False) s.

Lemma finish_calls : forall E policy ds L G H pc pd pl pa V m ts cl ca s W l t,
  proof_state ds L G H pc pd pl pa V m ->
  below (next s) (memory s) -> m <= l -> l <= next t ->
  apart_cells pl pa V W ->
  stacks_at E s (State W l) pl pa (scope_after ts G) H (capacity_after ts G cl) ca ->
  framed W pl pa (locals_value (scope_after ts G)) (premises_value H) t ->
  resume_calls E policy ds L G H pc pd pl pa V m ts cl ca s t.
Proof.
  intros E policy ds L G H pc pd pl pa V m ts cl ca [M n] W l [U k] State0 B ML LK Keep Live Frame.
  pose proof (retag_stacks _ _ _ _ _ _ _ _ _ _ _ Live Frame) as New.
  pose proof (framed_outside _ _ _ _ _ _ Frame) as Other.
  cbn [next memory] in LK, Other. unfold resume_calls.
  rewrite <- (length_rev ts).
  eapply wp_mono; [exact (return_binders E policy pl pa G H _ ca (rev ts) M n U k B New)| |auto].
  intros s' _ [Eq [Bound [Intact Replay]]]. split; [exact Eq|]. split; [exact Intact|].
  eapply wp_mono; [exact Replay| |auto].
  intros t' _ [Time [Outside Both]]. split; [exact Time|].
  pose proof (apart_trans _ _ _ _ _ Keep (apart_trans _ _ _ _ _ Other Outside)) as Full.
  split; [now rewrite Eq|]. split; [exact Both|]. split; [lia|]. split; [exact Full|].
  destruct t' as [W' l']. cbn [memory next] in Time, Full.
  pose proof State0 as [_ [_ [_ [_ [_ [_ [_ [TG [_ [TH _]]]]]]]]]].
  exact (resume_state E ds L G H pc pd pl pa V m s' W' l' G H _ _ State0 ltac:(lia)
    (apart_preserved pl pa G H _ _ Full) Both TG TH).
Qed.

Definition nested_run E ds L G H pc pd pl pa V m ts cl ca p q b Q e depth n s :=
  below (next s) (memory s) /\
  fetch (memory s) (innermost ts p) = Some (enc_of_prop Q) /\
  exists es, layer_events E (length G) cl (length ts) n (next s) es /\
    let f := prefix_schedule m es in
    let policy := scheduled E f in
    wp (checker_layers E f pl ts q)
      (fun u _ => next u = m + length es /\
        stacks_at E s u pl pa (scope_after ts G) H (capacity_after ts G cl) ca /\
        wp (next_check policy pc pl pa (RLoc (innermost ts q)) (RLoc (innermost ts b))
            pd (depth + length ts))
          (fun t a => checked_under ds L G H (quantified ts Q) (introductions ts e) a /\
            resume_calls E policy ds L G H pc pd pl pa V m ts cl ca s t)
          (fun t x => next u <= next t /\ disturbed (memory u) pl pa t /\ substitution_fails x) u)
      (fun _ _ => False) (State V m).

(* A prefix may take its last recursive call one level past the configured
   limit. That call is responsible for rejecting the excessive depth. *)
Theorem nested_check : forall E ds L G H pc pd pl pa V m ts cl ca p q b Q e depth M n,
  proof_state ds L G H pc pd pl pa V m ->
  below n M -> stacks_at E (State M n) (State V m) pl pa G H cl ca ->
  rooted_object M p -> away (RLoc q) pl pa -> away (RLoc b) pl pa ->
  fetch M p = Some (enc_of_prop (quantified ts Q)) ->
  fetch V q = Some (enc_of_prop (quantified ts Q)) ->
  fetch V b = Some (enc_evid (introductions ts e)) ->
  prop_fits (quantified ts Q) -> fits_evid (introductions ts e) ->
  depth + length ts <= S (max_term_depth L) ->
  wp (source_layers E ts p)
    (fun s _ => nested_run E ds L G H pc pd pl pa V m ts cl ca p q b Q e depth n s)
    (stopped_at E pl pa ts G H cl ca p q Q n V m)
    (State M n).
Proof.
  intros E ds L G H pc pd pl pa V m ts cl ca p q b Q e depth M n
    Start B Live Object AQ AB Parent Goal ProofTerm Fit Ready Depth.
  destruct (inner_fits ts Q e Fit Ready) as [Types [FitQ FitE]].
  pose proof Start as [_ [_ [_ [Limit [_ [_ [_ [TG [_ [TH _]]]]]]]]]].
  assert (Safe : (Z.of_nat (depth + length ts) < 4294967296)%Z) by lia.
  assert (Ctx : every ty_fits (scope_after ts G)).
  { apply every_forall, Forall_app. split; [apply Forall_rev|]; now apply every_forall. }
  assert (AQ' : away (RLoc (innermost ts q)) pl pa).
  { cbn [away]. rewrite inner_root. exact AQ. }
  assert (AB' : away (RLoc (innermost ts b)) pl pa).
  { cbn [away]. rewrite inner_root. exact AB. }
  eapply wp_mono; [exact (descend E pl pa ts H ca Q Types G cl M n V m p q B Live Object
    (proj1 AQ) (proj2 AQ) Parent Goal)| |auto].
  intros s _ [Bound [Body [_ [es [W [Trace [Keep [Read [Both Run]]]]]]]]].
  split; [exact Bound|]. split; [exact Body|]. exists es. split; [exact Trace|].
  eapply wp_mono; [exact (Run _ (prefix_covers _ _))| |auto].
  intros u _ ->. split; [reflexivity|]. split; [exact Both|].
  pose proof (apart_preserved pl pa G H _ _ Keep) as K.
  pose proof (resume_state E ds L G H pc pd pl pa V m s W (m + length es)
    (scope_after ts G) H _ _ Start ltac:(lia) K Both Ctx TH) as Inner.
  pose proof (still_given _ _ _ _ _ _ K _ _ AB' (inner_proof ts _ _ _ ProofTerm)) as Ev.
  eapply wp_mono; [exact (check_under_holds _ ds L (scope_after ts G) H pc pl pa
    (RLoc (innermost ts q)) (RLoc (innermost ts b)) pd (depth + length ts)
    Q e W (m + length es) Inner Read FitQ AQ' Ev FitE AB' Safe)| |auto].
  intros t a [Later [Frame Verdict]]. split; [exact (lift_checked ds L ts G H Q e a Verdict)|].
  eapply finish_calls; [exact Start|exact Bound| |exact Later|exact Keep|exact Both|exact Frame]. lia.
Qed.
