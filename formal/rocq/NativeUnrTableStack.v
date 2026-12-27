(* Real client calls inside table comparisons. Transport the entire
   source-machine execution, with its event list and pick indices, onto
   the pending caller stack. Isolate the exact request obligation for
   the all-orders arrival judgment from the evaluator's termination
   and provenance guarantees. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeUnrTarget NativeUnrMachine NativeUnrTableLogic NativeUnrTableSearch.
From CppL Require NativeUnrRun NativeUnrRealize.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Suspend the caller beneath a complete function invocation. Its bottom
   return and unwind steps now pass directly to the waiting caller.
   No call depth, policy or choice of evaluation order is selected. *)
Definition suspend (k : rv -> command) (K : list frame) (x : config) : config :=
  match x with
  | Running c F s => Running c (F ++ Caller k :: K) s
  | Unwound e F s => Unwound e (F ++ Caller k :: K) s
  | Stopped (Returned s r) => Running (k r) K s
  | Stopped (Raised s e) => Unwound e K s
  | Stopped o => Stopped o
  end.

Section Calls.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.

Lemma suspended_step : forall k K pick x e y, step E enter open pick x = Some (e,y) ->
  step E enter open pick (suspend k K x) = Some (e,suspend k K y).
Proof.
  intros k K pick [c F s|u F s|o] e y S;
    [destruct c; cbn [step perform suspend] in S |- *
    |cbn [step suspend] in S |- *; unfold unwind in S |- * |discriminate].
  all: repeat match type of S with
       | Some (match ?z with _ => _ end) = _ => destruct z eqn:?; cbn [app] in S |- *
       | Some (_, match ?z with _ => _ end) = _ => destruct z eqn:?
       | Some (if ?z then _ else _) = _ => destruct z eqn:?
       end; injection S as <- <-; reflexivity.
Qed.

Theorem suspend_drawn : forall k K sigma j x es y, drawn E enter open sigma j x es y ->
  drawn E enter open sigma j (suspend k K x) es (suspend k K y).
Proof.
  intros k K sigma j x es y D. induction D as [|j x e y es z S _ IH].
  - constructor.
  - exact (Draw _ _ _ _ _ _ _ _ _ _ (suspended_step _ _ _ _ _ _ S) IH).
Qed.

Theorem suspend_leads : forall k K P x y, leads E enter open P x y ->
  leads E enter open P (suspend k K x) (suspend k K y).
Proof.
  intros k K P x y L. induction L as [P x End|P x y Go All IH].
  - apply Arrived. exact End.
  - apply Onward.
    + destruct Go as (pick & e & z & S). exists pick,e,(suspend k K z). exact (suspended_step _ _ _ _ _ _ S).
    + intros pick e z S. destruct (progress E enter open pick x) as [[o ->]|(a & w & W)].
      * destruct Go as (p & b & u & B). discriminate B.
      * rewrite (suspended_step k K _ _ _ _ W) in S. injection S as <- <-. exact (IH _ _ _ W).
Qed.

Definition returned (t : state) (r : ending rv) : outcome state rv :=
  match r with Normal a => Returned t a | Thrown e => Raised t e end.
Lemma suspended_end : forall k K t r, suspend k K (Stopped (returned t r)) = ends k K t r.
Proof. intros k K t []; reflexivity. Qed.

Theorem body_invoked : forall i args s rs t r,
  goes E enter open rs (Running (enter i args) [] s) (Stopped (returned t r)) ->
  arrives E enter open (Invoke i args) s rs t r.
Proof.
  intros i args s rs t r Body k K. rewrite <- suspended_end.
  refine (goes_step E enter open _ (Action Control) _ _ rs _ (suspend_leads k K _ _ _ Body)).
  intros pick. reflexivity.
Qed.

(* A body which returns to the empty caller can be taken out and reused
   on another stack. A stopped body cannot cross that caller. *)
Lemma suspended_ended : forall x t r, suspend Return [] x = ends Return [] t r ->
  x = Stopped (returned t r).
Proof.
  intros [c [|f F] s|e [|f F] s|[s v|s e| |]] t [a|u] H; try discriminate H; injection H as -> ->; reflexivity.
Qed.

Lemma unsuspend : forall P x t r,
  leads E enter open P (suspend Return [] x) (ends Return [] t r) ->
  leads E enter open P x (Stopped (returned t r)).
Proof.
  intros P x t r L. remember (suspend Return [] x) as a eqn:A.
  remember (ends Return [] t r) as z eqn:Z. revert x A.
  induction L as [P a End|P a z Go All IH]; intros x ->.
  - rewrite (suspended_ended x t r Z). apply Arrived. exact End.
  - destruct (progress E enter open 0 x) as [[o ->]|(e & y & S)].
    + destruct Go as (pick & e & y & S).
      assert (B : y = Stopped o) by (destruct o; [injection S as <- <- | injection S as <- <- | discriminate | discriminate]; reflexivity).
      subst y. rewrite (stopped_leads _ _ _ _ _ _ (All _ _ _ S)) in Z. destruct r; discriminate.
    + apply Onward; [exists 0,e,y; exact S|]. intros pick e' y' H.
      exact (IH _ _ _ (suspended_step Return [] _ _ _ _ H) Z y' eq_refl).
Qed.

Lemma invoke_body : forall i args s P t r,
  leads E enter open P (Running (Invoke i args Return) [] s) (ends Return [] t r) ->
  leads E enter open (fun es => P (Action Control :: es)) (Running (enter i args) [] s) (Stopped (returned t r)).
Proof.
  intros i args s P t r L. apply unsuspend.
  destruct r; inversion L as [|? ? ? _ Rest]; subst; exact (Rest 0 (Action Control) _ eq_refl).
Qed.

Theorem body_iff : forall i args s rs t r,
  goes E enter open rs (Running (enter i args) [] s) (Stopped (returned t r)) <->
  arrives E enter open (Invoke i args) s rs t r.
Proof.
  intros i args s rs t r. split; [apply body_invoked|]. intros A. exact (invoke_body _ _ _ _ _ _ (A Return [])).
Qed.

(* Exact requests are an observable property of ordinary complete runs.
   The evaluator proves termination with the specified answer. It need
   not be run separately for each continuation or caller stack. *)
Lemma recorded : forall P x y, leads E enter open P x y ->
  leads E enter open (fun es => runs E enter open x es y /\ P es) x y.
Proof.
  intros P x y L. induction L as [P x End|P x y Go _ IH].
  - apply Arrived. split; [constructor|exact End].
  - apply Onward; [exact Go|]. intros pick e z S.
    eapply leads_weaken; [exact (IH _ _ _ S)|]. intros es [R After]. split; [eapply Next; eassumption|exact After].
Qed.

Theorem body_requests : forall i args s t r P,
  leads E enter open P (Running (enter i args) [] s) (Stopped (returned t r)) ->
  forall rs, arrives E enter open (Invoke i args) s rs t r <->
    forall es, runs E enter open (Running (enter i args) [] s) es (Stopped (returned t r)) -> requests es = rs.
Proof.
  intros i args s t r P L rs. rewrite <- body_iff. split.
  - intros Go es Done. destruct (leads_run _ _ _ _ _ _ (leads_along _ _ _ _ _ _ Go _ _ Done))
      as (rest & Run & Trace).
    destruct (stopped_rests _ _ _ _ _ _ Run) as [-> _]. rewrite app_nil_r in Trace. exact Trace.
  - intros All. eapply leads_weaken; [exact (recorded _ _ _ L)|].
    intros es [Run _]. exact (All _ Run).
Qed.
End Calls.

Definition charged {A} (E : platform) (r : ending A) (rs : list request) : Prop :=
  forall e, r = Thrown e -> storage_failure e = true ->
    exists c i ds, In (c,i,ds) rs /\ serve E c i ds = Some e.

Theorem kernel_body_runs : forall E i args d s t r,
  kernel (NativeUnrRun.choosing_as E) i args d s = Some (returned t r) ->
  leads E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open (fun es => charged E r (requests es))
    (Running (NativeUnrRun.kernel_enter i args) [] s) (Stopped (returned t r)).
Proof.
  intros E i args d s t r Evaluated.
  pose proof (NativeUnrRun.kernel_realized E d d i args s) as Run.
  change (NativeUnrRealize.reaches E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
    (kernel (NativeUnrRun.choosing_as E) i args d s) (Invoke i args) s) in Run.
  rewrite Evaluated in Run. destruct r as [v|e].
  - eapply leads_weaken; [exact (invoke_body E _ _ i args s _ t (Normal v) (Run Return []))|].
    intros es _ u H. discriminate.
  - eapply leads_weaken; [exact (invoke_body E _ _ i args s _ t (Thrown e) (Run Return []))|].
    intros es Paid u H Storage. injection H as <-.
    destruct (Paid Storage) as (c & j & ds & [Impossible|Found] & Failed); [discriminate|].
    exists c,j,ds. split; [|exact Failed]. apply in_flat_map. exists (RequestAt c j ds). split; [exact Found|now left].
Qed.

Theorem kernel_requests : forall E i args d s t r,
  kernel (NativeUnrRun.choosing_as E) i args d s = Some (returned t r) ->
  forall rs, arrives E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open (Invoke i args) s rs t r <->
    forall es, runs E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
      (Running (NativeUnrRun.kernel_enter i args) [] s) es (Stopped (returned t r)) -> requests es = rs.
Proof.
  intros E i args d s t r Eval. eapply body_requests. exact (kernel_body_runs _ _ _ _ _ _ _ Eval).
Qed.
