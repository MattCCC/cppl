(* The machine on the kernel's own text. Every function below the heap level
   meets the conditions of NativeUnrProgram, so what the evaluator says a call
   ends with is what every run of the machine of that call ends with, whatever
   answers and orders the platform gives and whatever order is picked where the
   platform is not asked. The evaluator is asked about a platform that
   answers alike and takes the operands of a group in the same order, but names
   it by a larger number, one that stands for no trial of a single operand. *)
From Stdlib Require Import List String ZArith Bool Arith Factorial Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxSemantics NativeCxxOrderBridge NativeKernelProgram NativeUnrMachine NativeUnrRealize NativeUnrProgram.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma factor : forall m n, m <= n -> exists q, fact n = fact m * q.
Proof.
  intros m n L. induction L as [|n L [q IH]]; [exists 1; lia|]. exists (S n * q).
  change (fact (S n)) with (S n * fact n). rewrite IH. lia.
Qed.
(* An order of m operands is a number below fact m. *)
Lemma same_order : forall X m q c (xs : list X), ordered m (fact m * q + c) xs = ordered m c xs.
Proof.
  intros X m. induction m as [|m IH]; intros q c xs; [reflexivity|]. cbn [ordered].
  assert (E : fact (S m) * q + c = c + (fact m * q) * S m) by (change (fact (S m)) with (S m * fact m); lia).
  assert (D : (fact (S m) * q + c) / S m = fact m * q + c / S m).
  { assert (E' : fact (S m) * q + c = (fact m * q) * S m + c) by (change (fact (S m)) with (S m * fact m); lia).
    rewrite E'. apply Nat.div_add_l. lia. }
  rewrite D, E, Nat.Div0.mod_add. destruct (taken_out (c mod S m) xs) as [[x rest]|]; [|reflexivity]. f_equal. apply IH.
Qed.

(* No group of the kernel has more operands. *)
Definition widest : nat := 9.
Definition choosing_as (E : platform) : platform := turning E (fun n => fact widest + turn E n).
Lemma answers_alike : forall E op i ds, serve (choosing_as E) op i ds = serve E op i ds.
Proof. reflexivity. Qed.
Lemma tries_none : forall E n, widest <= turn (choosing_as E) n.
Proof.
  intros E n. change (widest <= fact widest + turn E n). enough (widest <= fact widest) by lia.
  generalize widest. intros m. induction m as [|m IH]; [lia|]. change (fact (S m)) with (S m * fact m).
  pose proof (lt_O_fact m). nia.
Qed.
Lemma orders_alike : forall E X m (xs : list X) n, m <= widest -> ordered m (turn (choosing_as E) n) xs = ordered m (turn E n) xs.
Proof.
  intros E X m xs n L. change (ordered m (fact widest + turn E n) xs = ordered m (turn E n) xs).
  destruct (factor m widest L) as [q ->]. apply same_order.
Qed.

Lemma kernel_plain :
  forallb (fun f => at_heap_level (snd f) || plain_function widest kernel_names (snd f)) kernel_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma kernel_function_plain : forall i f, kernel_function i = Some f -> plain_function widest kernel_names f = true.
Proof.
  intros i f H. unfold kernel_function in H. destruct (table_lookup i kernel_functions) as [g|] eqn:T; [|discriminate].
  destruct (at_heap_level g) eqn:C; [discriminate|]. injection H as ->. assert (In (i, f) kernel_functions) as M.
  { revert T. generalize kernel_functions. intros l. induction l as [|[j g] l IH]; cbn [table_lookup]; intros T; [discriminate|].
    destruct (Pos.eqb_spec i j) as [->|]; [injection T as ->; left; reflexivity | right; exact (IH T)]. }
  pose proof (proj1 (forallb_forall _ _) kernel_plain _ M) as K. cbn [snd] in K. rewrite C in K. exact K.
Qed.

Definition kernel_enter : positive -> list rv -> command :=
  Text.function_body kernel_names kernel_global kernel_layout kernel_tables kernel_function.
Definition kernel_open : lambda -> list rv -> command := Text.lambda_body kernel_names kernel_global kernel_layout kernel_tables.

Theorem kernel_realized : forall E near depth i args,
  realizes E kernel_enter kernel_open near (kernel_at (choosing_as E) depth i args) (Text.call i args).
Proof.
  intros E near depth. induction depth as [|depth IH]; intros i args; [apply realizes_diverge|]. cbn [kernel_at]. unfold kernel_body.
  destruct (kernel_function i) as [f|] eqn:F; [|apply realizes_undefined].
  apply (realizes_invoke E kernel_enter kernel_names kernel_global kernel_layout kernel_tables near _ i args
    (Text.run_function kernel_names kernel_global kernel_layout kernel_tables f args)).
  - exact (realizes_run_function E (choosing_as E) (answers_alike E) widest ltac:(unfold widest; lia) (tries_none E) (orders_alike E)
      kernel_enter kernel_names kernel_global kernel_layout kernel_tables near _ IH f args (kernel_function_plain i f F)).
  - unfold kernel_enter, Text.function_body, Text.function_program. rewrite F. reflexivity.
Qed.

(* A call and its complete runs: whatever is picked on the way, the run ends
   as the evaluator's one. *)
Theorem call_runs : forall E i args d s o, kernel (choosing_as E) i args d s = Some o ->
  match o with
  | Returned _ _ => comes E kernel_enter kernel_open (Running (Invoke i args Return) [] s) (Stopped o)
  | Raised _ e => leads E kernel_enter kernel_open (paid E e) (Running (Invoke i args Return) [] s) (Stopped o)
  | Undefined | Terminated => True
  end.
Proof.
  intros E i args d s o H. pose proof (kernel_realized E d d i args s) as R. change (kernel_at (choosing_as E) d i args d s) with
    (kernel (choosing_as E) i args d s) in R. rewrite H in R. destruct o as [t r|t e| |]; try exact I.
  - eapply comes_trans; [exact (R Return [])|]. eapply comes_one. intros pick. reflexivity.
  - eapply leads_behind; [apply paid_lasting | exact (R Return []) |]. eapply comes_one. intros pick. reflexivity.
Qed.
