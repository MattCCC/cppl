(* Drive repeated checks with a common interpreter depth. Keep the
   actual state at the end of each scheduled check, also on an
   exception. A missing outcome stops the interpreter. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution.
Import ListNotations.
Local Open Scope nat_scope.

Definition at_store c s :=
  Call (machine c) (low_byte_first c) (depth c) s
    (definitions c) (revision c) (model_context c) (goal c) (evidence c) (limits c)
    (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c).

Fixpoint run_series c plans d s : option (list invocation * state) :=
  match plans with
  | [] => Some ([],s)
  | plan::rest =>
      let current := at_store c s in
      match execute plan current d s with
      | None => None
      | Some o =>
          option_map (fun tail => ((current,o)::fst tail,snd tail))
            (run_series c rest d (exit_state s o))
      end
  end.

Definition series_end c plans s events t :=
  exists k, forall d, k <= d -> run_series c plans d s = Some (events,t).

Lemma series_unique : forall c plans s events t other u,
  series_end c plans s events t -> series_end c plans s other u -> events = other /\ t = u.
Proof.
  intros * [k A] [j B]. specialize (A (k+j) ltac:(lia)). rewrite B in A by lia.
  now injection A as -> ->.
Qed.

Lemma series_append : forall c head tail d s,
  run_series c (head ++ tail) d s =
    match run_series c head d s with
    | None => None
    | Some (first,middle) =>
        option_map (fun last => (first ++ fst last,snd last)) (run_series c tail d middle)
    end.
Proof.
  intros c head. induction head as [|p ps IH]; intros tail d s.
  - cbn [app run_series]. destruct (run_series c tail d s) as [[xs t]|]; reflexivity.
  - cbn [app run_series]. destruct (execute p (at_store c s) d s) as [o|]; [|reflexivity].
    rewrite IH. destruct (run_series c ps d (exit_state s o)) as [[xs m]|]; [|reflexivity].
    cbn [option_map fst snd]. destruct (run_series c tail d m) as [[ys t]|]; reflexivity.
Qed.

Lemma append_ends : forall c head tail s first m last t,
  series_end c head s first m -> series_end c tail m last t ->
  series_end c (head ++ tail) s (first ++ last) t.
Proof.
  intros * [k A] [j B]. exists (k+j). intros d Large.
  rewrite series_append, A by lia. cbn [option_map]. rewrite B by lia. reflexivity.
Qed.

Lemma series_length : forall c plans d s events t,
  run_series c plans d s = Some (events,t) -> length events = length plans.
Proof.
  intros c plans. induction plans as [|p ps IH]; intros d s events t Run.
  - injection Run as <- <-. reflexivity.
  - cbn [run_series] in Run. destruct (execute _ _ _ _) as [o|]; [|discriminate].
    destruct (run_series c ps d (exit_state s o)) as [[xs m]|] eqn:Tail; [|discriminate].
    injection Run as <- <-. cbn [fst length]. f_equal. exact (IH _ _ _ _ Tail).
Qed.

(* Each event is a proper call at its actual entry clock. The image
   stays valid because only the allocation counter may advance. *)
Inductive series c im : state -> list call_plan -> list invocation -> state -> Prop :=
| EmptySeries s : check_caller c im s = true -> series c im s [] [] s
| MoreSeries s plan o plans events t :
    check_caller c im s = true ->
    completed plan (at_store c s) o ->
    stack_exit (at_store c s) im o ->
    series c im (exit_state s o) plans events t ->
    series c im s (plan::plans) ((at_store c s,o)::events) t.

Lemma series_ends : forall c im s plans events t, series c im s plans events t ->
  series_end c plans s events t.
Proof.
  intros * Run. induction Run as [s Check|s plan o plans events t Check [d First] Exit Tail [j Last]].
  - exists 0. intros. reflexivity.
  - exists (d+j). intros k Large. cbn [run_series].
    change (forall k, d <= k -> execute plan (at_store c s) k s = Some o) in First.
    rewrite First, Last by lia. reflexivity.
Qed.

Lemma series_storage : forall c im s plans events t,
  series c im s plans events t ->
  check_caller c im s = true /\ check_caller c im t = true /\ memory t = memory s /\
  next s <= next t /\ Forall event_safe events.
Proof.
  intros * Run. induction Run as [s Check|s plan o plans events t Check End Exit Tail IH].
  - repeat split; auto.
  - destruct IH as (_ & Last & Store & Time & Safe).
    destruct Exit as [Event [[Clock _] [Keep _]]]. cbn [at_store before] in Keep, Clock.
    split; [exact Check|]. split; [exact Last|]. split; [exact (eq_trans Store Keep)|].
    split; [exact (Nat.le_trans _ _ _ Clock Time)|now constructor].
Qed.

Lemma series_observations : forall c im s plans events t,
  series c im s plans events t -> observations s events t.
Proof.
  intros * Run. induction Run as [s Check|s plan o plans events t Check End Exit Tail IH].
  - constructor. constructor.
  - eapply (Observe _ _ _ (stack_objects c s) im); [constructor| |exact (plan_is_checked _ _ _ End)|exact IH].
    exact (proj2 (proj1 (caller_exact (at_store c s) im) Check)).
Qed.

Theorem run_checked_series : forall c im s plans,
  check_caller c im s = true ->
  (exists events t, series_end c plans s events t) /\
  forall events t, series_end c plans s events t -> series c im s plans events t.
Proof.
  intros c im s plans Check.
  assert (Possible : exists events t, series c im s plans events t).
  { revert s Check. induction plans as [|plan plans IH]; intros s Check.
    - exists [],s. now constructor.
    - destruct (execution_from_stack (at_store c s) im Check) as [Done [_ Safe]].
      destruct (Done plan) as [o [End _]].
      specialize (Safe o (plan_is_checked _ _ _ End)).
      destruct (IH (exit_state s o) (proj2 (proj2 (proj2 Safe)))) as (events & t & Tail).
      exists ((at_store c s,o)::events),t. econstructor; eassumption. }
  destruct Possible as (events & t & Run).
  pose proof (series_ends _ _ _ _ _ _ Run) as Done.
  split; [now exists events,t|]. intros other u Last.
  destruct (series_unique _ _ _ _ _ _ _ Done Last) as [<- <-]. exact Run.
Qed.
