(* How deep the calls of the kernel nest on the native machine, for every
   platform, every order that is picked, every function below the heap level,
   all arguments and every store:

     where the evaluator ends a call with functions calling each other D deep,
     every configuration of every run of that call nests at most
     D * S lambdas + turns calls (kernel_realized_within, call_nests).

   D is the number of unrollings of kernel_at, and not a limit of the checker:
   what the arguments and the limits of a call say about D is not said here.

   Both counts are read off the kernel's text, and none is written down:
   - lambdas is the largest count of a function of the kernel but for one
     (NativeUnrTextWithin.function_calls): the lambdas and the members of a
     marked class or of the ordered table that may be open at once in one run
     of its body;
   - turns is how often the lambda of the one that is left out may be unrolled
     (NativeUnrValid.turns): `valid` of is_supported(const Type&), the only
     lambda of the kernel that is given to itself.

   That turns is added once and not at every level has two reasons, and both
   are checked on the text. One function only has such a lambda (one_turning:
   the list of all that do is written out by computation, so a second one makes
   the proof fail and is not miscounted). And what that function calls never
   comes back to it (NativeUnrValid.valid_turns: its run is its run on a kernel
   without it), so its callees are bounded by without_within, where turns does
   not occur. *)
From Stdlib Require Import List String ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxSemantics NativeKernelProgram NativeUnrMachine NativeUnrRealize NativeUnrProgram NativeUnrRun
  NativeUnrNesting NativeUnrWithin NativeUnrProgramWithin NativeUnrTextWithin NativeUnrTurns NativeUnrValid.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* The counts over the whole text.                                           *)

Definition own_calls (f : positive * func) : nat :=
  if at_heap_level (snd f) || Pos.eqb (fst f) valid_at then 0 else function_calls kernel_names kernel_marks (snd f).
Definition lambdas : nat := largest (map own_calls kernel_functions).

Lemma largest_in : forall ns n, In n ns -> n <= largest ns.
Proof. intros ns n. induction ns as [|m ns IH]; intros H; [contradiction H|]. cbn [largest]. destruct H as [->|H]; [lia | specialize (IH H); lia]. Qed.
Lemma function_listed : forall i f, kernel_function i = Some f -> In (i, f) kernel_functions /\ at_heap_level f = false.
Proof.
  intros i f H. unfold kernel_function in H. destruct (table_lookup i kernel_functions) as [g|] eqn:T; [|discriminate H].
  destruct (at_heap_level g) eqn:C; [discriminate H|]. injection H as ->. exact (conj (Marks.lookup_in _ _ _ _ T) C).
Qed.
Lemma lambdas_most : forall i f, kernel_function i = Some f -> i <> valid_at -> function_calls kernel_names kernel_marks f <= lambdas.
Proof.
  intros i f F Ne. destruct (function_listed i f F) as [M C]. apply largest_in, in_map_iff. exists (i, f). split; [|exact M].
  unfold own_calls. cbn [fst snd]. rewrite C, (proj2 (Pos.eqb_neq _ _) Ne). reflexivity.
Qed.

(* The functions below the heap level that give a lambda to itself: one. *)
Lemma one_turning :
  map fst (filter (fun f => negb (at_heap_level (snd f)) && negb (selfless_function kernel_names (snd f))) kernel_functions) = [valid_at].
Proof. vm_compute. reflexivity. Qed.
Lemma kernel_selfless : forall i f, kernel_function i = Some f -> i <> valid_at -> selfless_function kernel_names f = true.
Proof.
  intros i f F Ne. destruct (function_listed i f F) as [M C]. destruct (selfless_function kernel_names f) eqn:S; [reflexivity|].
  assert (Listed : In i [valid_at]).
  { rewrite <- one_turning. apply in_map_iff. exists (i, f). split; [reflexivity|]. apply filter_In. split; [exact M|].
    cbn [snd]. rewrite C, S. reflexivity. }
  destruct Listed as [E|[]]. contradiction Ne. symmetry. exact E.
Qed.
(* Its text is as NativeUnrTurns.run_given takes it, and with `turns`
   unrollings it counts no more than those and a function besides. *)
Lemma valid_given_function : given_function kernel_names valid_text = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid_counted : given_calls kernel_names kernel_marks turns valid_text <= lambdas + turns.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
Lemma given_calls_more : forall N Mk n m f, n <= m -> given_calls N Mk n f <= given_calls N Mk m f.
Proof.
  intros N Mk n m f L. unfold given_calls. cbv zeta.
  assert (A : forall a b, a <= b -> around_calls N Mk a f <= around_calls N Mk b f) by (intros a b Le; unfold around_calls; cbv zeta; lia).
  apply A. clear A. repeat lazymatch goal with |- context [match ?x with _ => _ end] => destruct x end; try apply le_n.
  match goal with |- context [n * ?k] => pose proof (Nat.mul_le_mono_r n m k L) end. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* Every call of a function of the kernel.                                   *)

Section Calls.
Variable E : platform.
Variable near : nat.
Local Abbreviation realizes := (NativeUnrWithin.realizes_in E kernel_enter kernel_open near).
Local Abbreviation entry_at i code args := (Text.call (Marks.variant (Marks.mk_limit kernel_marks) i code) args).
Local Abbreviation run_kernel call f args := (run_function kernel_names kernel_global kernel_layout (choosing_as E) kernel_tables call f args).

Lemma entered_function : forall i f code args, kernel_function i = Some f ->
  kernel_enter (Marks.variant (Marks.mk_limit kernel_marks) i code) args =
  Text.run_function kernel_names kernel_global kernel_layout kernel_tables kernel_marks code f args Return.
Proof.
  intros i f code args F. destruct (kernel_function_entry i f code F) as [Un En].
  unfold kernel_enter, Text.function_body, Text.function_program. rewrite Un, (kernel_entry_untabled i f code F), En.
  cbn [fst snd]. rewrite F. reflexivity.
Qed.

(* A function whose calls nest at most c, itself included. *)
Lemma function_within : forall (call : positive -> list rv -> exec rv) c, (forall i code args, realizes c (call i args) (entry_at i code args)) ->
  forall i f code args, kernel_function i = Some f -> i <> valid_at -> realizes (S (c + lambdas)) (run_kernel call f args) (entry_at i code args).
Proof.
  intros call c Calls i f code args F Ne.
  apply (realizes_invoke _ _ _ _ (c + lambdas) _ _ args (Text.run_function kernel_names kernel_global kernel_layout kernel_tables kernel_marks code f args));
    [|exact (entered_function i f code args F)].
  apply (realizes_run_function E (choosing_as E) (answers_alike E) widest ltac:(unfold widest; lia) (tries_none E) (orders_alike E)
    kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks near call c Calls kernel_marked kernel_tabled code f args (c + lambdas)
    (kernel_function_plain i f F) (kernel_selfless i f F Ne)).
  pose proof (lambdas_most i f F Ne). lia.
Qed.

(* The kernel without is_supported(const Type&): no turns. *)
Theorem without_within : forall D i code args,
  realizes (D * S lambdas) (kernel_without valid_at (choosing_as E) D i args) (entry_at i code args).
Proof.
  intros D. induction D as [|D IH]; intros i code args; [apply realizes_diverge|]. cbn [kernel_without].
  destruct (Pos.eqb_spec i valid_at) as [->|Ne]; [apply realizes_undefined|]. unfold kernel_body.
  destruct (kernel_function i) as [f|] eqn:F; [|apply realizes_undefined].
  eapply realizes_more; [|exact (function_within _ (D * S lambdas) IH i f code args F Ne)]. cbn [Nat.mul]. lia.
Qed.

(* is_supported(const Type&) itself: its turns, and below them the kernel
   without it. *)
Theorem valid_within : forall D code args,
  realizes (S (D * S lambdas + given_calls kernel_names kernel_marks turns valid_text))
    (kernel_at (choosing_as E) (S D) valid_at args) (entry_at valid_at code args).
Proof.
  intros D code args.
  assert (Given : realizes (S (D * S lambdas + given_calls kernel_names kernel_marks turns valid_text))
    (run_given kernel_names kernel_global kernel_layout kernel_tables (choosing_as E) (unrolled (Nat.min near turns))
      (kernel_without valid_at (choosing_as E) D) valid_text args) (entry_at valid_at code args)).
  { apply (realizes_invoke _ _ _ _ (D * S lambdas + given_calls kernel_names kernel_marks turns valid_text) _ _ args
      (Text.run_function kernel_names kernel_global kernel_layout kernel_tables kernel_marks code valid_text args));
      [|exact (entered_function valid_at valid_text code args valid_function)].
    apply (realizes_run_given E (choosing_as E) (answers_alike E) widest ltac:(unfold widest; lia) (tries_none E) (orders_alike E)
      kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks near (kernel_without valid_at (choosing_as E) D)
      (D * S lambdas) (without_within D) kernel_marked kernel_tabled (Nat.min near turns) code valid_text args _
      (kernel_function_plain valid_at valid_text valid_function) valid_given_function).
    pose proof (given_calls_more kernel_names kernel_marks _ _ valid_text (Nat.le_min_r near turns)). lia. }
  intros s. specialize (Given s). rewrite <- valid_turns in Given. cbn [kernel_at]. unfold kernel_body. rewrite valid_function. exact Given.
Qed.

Theorem kernel_entered_within : forall D i code args,
  realizes (D * S lambdas + turns) (kernel_at (choosing_as E) D i args) (entry_at i code args).
Proof.
  intros D. induction D as [|D IH]; intros i code args; [apply realizes_diverge|].
  destruct (Pos.eq_dec i valid_at) as [->|Ne].
  - eapply realizes_more; [|apply valid_within]. pose proof valid_counted. cbn [Nat.mul]. lia.
  - cbn [kernel_at]. unfold kernel_body. destruct (kernel_function i) as [f|] eqn:F; [|apply realizes_undefined].
    eapply realizes_more; [|exact (function_within _ (D * S lambdas + turns) IH i f code args F Ne)]. cbn [Nat.mul]. lia.
Qed.
End Calls.

Theorem kernel_realized_within : forall E near D i args,
  realizes_in E kernel_enter kernel_open near (D * S lambdas + turns) (kernel_at (choosing_as E) D i args) (Text.call i args).
Proof. intros E near D i args. exact (kernel_entered_within E near D i 0%N args). Qed.

(* Every configuration of every run of a call that the evaluator ends with
   functions calling each other D deep and `near` turns of a loop. *)
Theorem call_nests : forall E near D i args s o, kernel_at (choosing_as E) D i args near s = Some o ->
  match o with
  | Returned _ _ | Raised _ _ => forall es z, runs E kernel_enter kernel_open (Running (Invoke i args Return) [] s) es z ->
      nesting z <= D * S lambdas + turns
  | Undefined | Terminated => True
  end.
Proof.
  intros E near D i args s o H.
  pose proof (bounded_call _ _ _ _ _ _ _ (kernel_realized_within E near D i args) s o H) as B.
  destruct o as [t r|t e| |]; try exact I; exact B.
Qed.
