(* Run different checked requests on one caller stack. Plans, local
   layouts, goals, evidence, arguments and failure policies may change.
   Keep the actual post-call clock even if allocation failed. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelUniversalPublication NativeKernelMemoryEntry NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelPublicHistory NativeKernelObservedInputs
  NativeKernelImagePublication NativeKernelPublicStack NativeKernelStackExecution NativeKernelStackSeries NativeKernelImageStorage.
Import ListNotations.
Local Open Scope nat_scope.

Record request (P : Type) := Request {
  input : call;
  layout : image;
  choice : P
}.
Arguments input {P}.
Arguments layout {P}.
Arguments choice {P}.
Arguments Request {P}.

Definition ready {P} s (q : request P) := check_caller (input q) (layout q) s = true.

Definition batch_valid {P} s (qs : list (request P)) :=
  forallb (fun q => check_caller (input q) (layout q) s) qs.

Lemma batch_exact : forall P s (qs : list (request P)),
  batch_valid s qs = true <-> Forall (ready s) qs.
Proof. intros. unfold batch_valid, ready. rewrite forallb_forall, Forall_forall. reflexivity. Qed.

Lemma ready_at_store : forall P s (q : request P),
  ready s q <-> check_caller (at_store (input q) s) (layout q) (before (at_store (input q) s)) = true.
Proof. reflexivity. Qed.

Lemma batch_later : forall P s t (qs : list (request P)),
  memory t = memory s -> next s <= next t ->
  Forall (ready s) qs -> Forall (ready t) qs.
Proof.
  intros * Store Clock All. rewrite Forall_forall in *. intros q InQ.
  exact (check_after_clock _ _ _ _ (All q InQ) Store Clock).
Qed.

Section Batch.
Context {P : Type}.
Variable run : P -> call -> exec rv.

Definition request_end s (q : request P) o :=
  ends (run (choice q) (at_store (input q) s)) s o.

Fixpoint run_batch (qs : list (request P)) d s : option (list invocation * state) :=
  match qs with
  | [] => Some ([],s)
  | q::rest =>
      let c := at_store (input q) s in
      match run (choice q) c d s with
      | None => None
      | Some o =>
          option_map (fun tail => ((c,o)::fst tail,snd tail))
            (run_batch rest d (exit_state s o))
      end
  end.

Definition batch_end qs s events t :=
  exists k, forall d, k <= d -> run_batch qs d s = Some (events,t).

Lemma unique_batch : forall qs s events t more u,
  batch_end qs s events t -> batch_end qs s more u -> events = more /\ t = u.
Proof.
  intros * [k A] [j B]. specialize (A (k+j) ltac:(lia)). rewrite B in A by lia.
  now injection A as -> ->.
Qed.

Lemma batch_app : forall head tail d s,
  run_batch (head ++ tail) d s =
    match run_batch head d s with
    | None => None
    | Some (first,middle) =>
        option_map (fun last => (first ++ fst last,snd last)) (run_batch tail d middle)
    end.
Proof.
  induction head as [|q qs IH]; intros tail d s.
  - cbn [app run_batch]. destruct (run_batch tail d s) as [[xs t]|]; reflexivity.
  - cbn [app run_batch]. destruct (run _ _ d s) as [o|]; [|reflexivity].
    rewrite IH. destruct (run_batch qs d (exit_state s o)) as [[xs m]|]; [|reflexivity].
    cbn [option_map fst snd]. destruct (run_batch tail d m) as [[ys t]|]; reflexivity.
Qed.

Theorem batch_join : forall head tail s first m last t,
  batch_end head s first m -> batch_end tail m last t ->
  batch_end (head ++ tail) s (first ++ last) t.
Proof.
  intros * [k A] [j B]. exists (k+j). intros d Large.
  rewrite batch_app, A by lia. cbn [option_map]. rewrite B by lia. reflexivity.
Qed.

Lemma batch_count : forall qs d s events t,
  run_batch qs d s = Some (events,t) -> length events = length qs.
Proof.
  induction qs as [|q qs IH]; intros d s events t Run.
  - injection Run as <- <-. reflexivity.
  - cbn [run_batch] in Run. destruct (run _ _ d s) as [o|]; [|discriminate].
    destruct (run_batch qs d (exit_state s o)) as [[xs m]|] eqn:Tail; [|discriminate].
    injection Run as <- <-. cbn [fst length]. f_equal. exact (IH _ _ _ _ Tail).
Qed.

(* This executable check refuses the batch before reading any request
   through the interpreter if one of the initial images is malformed. *)
Definition checked_batch qs d s :=
  if batch_valid s qs then run_batch qs d s else None.

Theorem invalid_batch : forall qs q d s,
  In q qs -> ~ ready s q -> checked_batch qs d s = None.
Proof.
  intros qs q d s Member Bad. unfold checked_batch.
  destruct (batch_valid s qs) eqn:Valid; [|reflexivity].
  apply batch_exact in Valid. rewrite Forall_forall in Valid. contradiction (Bad (Valid q Member)).
Qed.

Theorem checked_batch_exact : forall qs d s events t,
  checked_batch qs d s = Some (events,t) <->
  Forall (ready s) qs /\ run_batch qs d s = Some (events,t).
Proof.
  intros. unfold checked_batch. rewrite <- batch_exact. destruct (batch_valid s qs).
  - tauto.
  - split; [discriminate|intros [H _]; discriminate].
Qed.
End Batch.

Definition plan_requests c im (plans : list call_plan) :=
  map (Request c im) plans.

Theorem repeated_batch : forall c im plans d s,
  run_batch execute (plan_requests c im plans) d s = run_series c plans d s.
Proof.
  intros c im plans. induction plans as [|p ps IH]; intros d s; [reflexivity|].
  cbn [plan_requests map run_batch run_series input choice].
  destruct (execute p (at_store c s) d s) as [o|]; [|reflexivity].
  rewrite <- IH. reflexivity.
Qed.
