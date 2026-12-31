(* The label follows the actual allocator from the reserved clock. The
   caller's objects, picks and incoming clock remain visible at entry. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeKernelEncoding NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrHost NativeUnrClosed NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAnswering NativeUnrSortedAnswering
  NativeUnrKernelMembers NativeUnrBufferEndpoint NativeUnrBufferExecution NativeUnrBufferSorted
  NativeUnrImportedHistory NativeUnrFreshHost.
From CppL Require NativeUnrWitness.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation matched :=
  (matching point stepP initial observes clock policy smaller reflects).
Local Abbreviation history :=
  (made_here point stepP exitP initial observes clock policy smaller reflects fit).

(* One and the same answering label witnesses the entire run, including
   nested allocations and unwinding. *)
Lemma source_exit : forall i sigma pi es y o, matched i sigma pi ->
  walk point event stepP (initial i sigma) es y -> exitP y = Some o ->
  exists gs, runs (replying (environment i) pi) (entered captured) (opened captured)
    (launched i (symbol i)) gs (Stopped o).
Proof.
  intros i sigma pi es y o [_ All] Walk End.
  destruct (All _ _ Walk) as (gs & d & View & _ & Shadow).
  pose proof (course_runs _ _ _ _ _ _ _ (shadow_course _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Shadow)) as Run.
  rewrite (NativeUnrBufferEndpoint.exits i y d o View End) in Run. now exists gs.
Qed.

Lemma source_history : forall v, history v -> made captured v.
Proof.
  intros v M. induction M as
    [|x sigma pi es y o t v _ IH O _ Match W Exit Store Read
     |x sigma pi es y o t v _ IH O _ Match W Exit Store Read].
  - constructor.
  - destruct (source_exit _ _ _ _ _ _ Match W Exit) as [gs Run].
    exact (Defined captured (on_host x (replying (NativeObligations.host x) pi))
      define_point gs o t v IH O (entries_found (Define x)) Run Store Read).
  - destruct (source_exit _ _ _ _ _ _ Match W Exit) as [gs Run].
    exact (Refused captured (NativeUnrEveryPlatform.open_on_host x (replying (environment (DefineGap x)) pi))
      define_point gs o t v IH O (entries_found (DefineGap x)) Run Store Read).
Qed.

Section Integrated.
Variable prior : list value.

Definition reserve (s : stage point) :=
  match s with
  | Calling _ i sigma pi => Calling point (prepare prior i) sigma pi
  | Within _ _ => s
  end.
Definition enters octets f (s : stage point) :=
  start sorted_buffer octets f (reserve s) /\
  match s with Calling _ i _ _ => owed i | Within _ _ => False end.
Definition integrated := at_launch sorted_buffer enters reserve.

Lemma fixed : forall s e t, transition sorted_buffer s e t -> reserve t = t.
Proof.
  intros [i sigma pi|y] e t [[_ T]|[Bad [_ ->]]].
  - destruct T as [_ ->]. reflexivity.
  - contradiction Bad. exact I.
  - destruct T as (z & _ & ->). reflexivity.
  - destruct y as [E [sigma p]]. reflexivity.
Qed.

Lemma exits : forall s, observe_exit sorted_buffer (reserve s) = observe_exit sorted_buffer s.
Proof. intros []; reflexivity. Qed.

Theorem starts : forall i sigma, owed i -> fit (environment i) ->
  made_plainly point stepP exitP initial fit (context_given i) ->
  exists pi, start integrated source_octets (symbol i) (Calling point i sigma pi).
Proof.
  intros i sigma O F M.
  destruct (buffer_starts (prepare prior i) sigma (prepare_owed prior i O) ltac:(destruct i; exact F)
    ltac:(destruct i; exact M)) as (pi & S).
  exists pi. split; [destruct i; exact S|exact O].
Qed.

Lemma original : forall f s, start integrated source_octets f s ->
  exists i, observe_arguments integrated s = Some i /\ symbol i = f /\ represented i /\
    observe_arguments sorted_buffer (reserve s) = Some (prepare prior i).
Proof.
  intros f [i sigma pi|y] [S O]; [|contradiction].
  destruct S as (checker & j & tau & rho & _ & Found & _ & _ & M & _ & Eq).
  cbn [reserve] in Eq. injection Eq as <- <- <-.
  rewrite entries_found in Found.
  assert (Sym : symbol (answered i pi) = f).
  { rewrite symbol_answered. destruct i; now injection Found. }
  assert (Made : made captured (context_given (answered i pi))).
  { apply source_history. destruct i; exact M. }
  pose proof (may_begin (answered i pi) sigma (owed_every i pi O) Made) as Begin.
  assert (Pub : symbol (answered i pi) = entry_point \/ symbol (answered i pi) = define_point)
    by (destruct (answered i pi); first [left; reflexivity|right; reflexivity]).
  destruct (proj2 (proj1 (fresh_refined prior) _ Pub) _ Begin) as (k & Read & _ & Rep & _).
  change (Some (answered i pi) = Some k) in Read. injection Read as <-.
  exists (answered i pi). split; [reflexivity|]. split; [exact Sym|].
  split; [exact Rep|destruct i; reflexivity].
Qed.

Theorem integrated_refined : m7 integrated.
Proof.
  destruct sorted_buffer_refined as [Ref [Checks Gaps]]. split; [|split].
  - intros f Pub. split.
    + destruct Pub as [->| ->].
      * destruct NativeUnrWitness.sample_input as [im (Image & _ & Tables)].
        destruct (starts (Check NativeUnrWitness.sample im) (fun _ => 0)
          (conj Image Tables) plain_fit (Plain _ _ _ _ _)) as [pi S].
        eexists. exact S.
      * destruct (starts (Define offer) (fun _ => 0) offer_owed plain_fit (Plain _ _ _ _ _)) as [pi S].
        eexists. exact S.
    + intros s S. destruct (original _ _ S) as (i & A & Sym & R & Read).
      destruct (proj2 (Ref f Pub) _ (proj1 S)) as (j & B & _ & _ & Done).
      rewrite Read in B. injection B as <-. exists i.
      exact (conj A (conj Sym (conj R (launch_transfer sorted_buffer enters reserve fixed exits
        s _ _ Done (post_original prior i))))).
  - intros c im s S A Call. destruct (original _ _ S) as (i & B & _ & _ & Read).
    rewrite A in B. injection B as <-.
    exact (launch_transfer sorted_buffer enters reserve fixed exits s (callable_post c) _
      (Checks c im _ (proj1 S) Read Call) (fun _ _ h => h)).
  - intros c im s S A Call. destruct (original _ _ S) as (i & B & _ & _ & Read).
    rewrite A in B. injection B as <-.
    eapply (launch_transfer sorted_buffer enters reserve fixed exits);
      [exact (Gaps c im _ (proj1 S) Read Call)|auto].
Qed.
End Integrated.
