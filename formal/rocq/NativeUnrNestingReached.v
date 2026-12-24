(* What runs come to of the bound D * S lambdas + turns of NativeUnrRunWithin,
   and why no part of it can be left out. Every run here is computed, with the
   first order wherever one is picked, beside a depth D at which the evaluator
   ends the same call.

   - turns_reached: a call of is_supported(const Type&) on a type that is deeper
     than its guard lets through nests S turns calls. D is then so small that
     the bound is less than two functions away.
   - ordinary_nests: a call of check that proves 1 + 2 = 3 nests more calls
     than D, for a lambda waits as a function does and D does not count it.
   - both_parts_needed: check on a goal in which a term has a projection from
     such a type some levels down. It nests more than D * S lambdas, and more
     than D + turns.
   - limit_is_no_depth: the bound with max_term_depth for D is false of a start.
     Where the evidence states another premise than the goal has, check
     describes the stated one before anything validated it, and that nests as
     deep as the stated term does.

   That the factor S lambdas is reached is not shown, and no run is known that
   does. Where a term is typed each level of D nests two calls, a function and
   the lambda that it gives to std::visit. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget Syntax Checker Certificate Linear NativeExecution NativeCxxSyntax NativeCxxValue
  NativeCxxPlatform NativeCxxMachine NativeCxxRepresentation NativeKernelObjects NativeKernelEncoding NativeKernelRepresentation
  NativeKernelImageStorage NativeKernelSubtractionInputs NativeKernelPublicStack NativeKernelSourceDispatch NativeSourceOctets
  KernelEntry NativeObligations NativeKernelProgram NativeUnrMachine NativeUnrRun NativeUnrHistory NativeUnrHost NativeUnrClosed
  NativeUnrScenarios NativeUnrNesting NativeUnrValid NativeUnrRunWithin NativeUnrHostWithin.
Import ListNotations.
Local Open Scope nat_scope.

(* The deepest nesting in the first n steps with the first pick. *)
Section Deep.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Fixpoint deepest (n : nat) (x : config) : nat :=
  match n with
  | O => nesting x
  | S n => Nat.max (nesting x) (match step E enter open 0 x with Some (_, y) => deepest n y | None => 0 end)
  end.
Lemma deepest_seen : forall n x, exists es z, runs E enter open x es z /\ nesting z = deepest n x.
Proof.
  intros n. induction n as [|n IH]; intros x; cbn [deepest]; [exists [], x; split; [constructor | reflexivity]|].
  destruct (step E enter open 0 x) as [[e y]|] eqn:St; [|exists [], x; split; [constructor | lia]].
  destruct (Nat.max_dec (nesting x) (deepest n y)) as [M|M]; rewrite M; [exists [], x; split; [constructor | reflexivity]|].
  destruct (IH y) as (es & z & R & Same). exists (e :: es), z. split; [exact (Next _ _ _ 0 _ _ _ _ _ St R) | exact Same].
Qed.
End Deep.

(* A type that is deeper than the guard of is_supported(const Type&) lets
   through: a level for every turn. *)
Fixpoint nested (k : nat) : ty := match k with O => TInt 8 false | S k => TIndexed (nested k) 1 end.
Definition too_deep : ty := nested turns.

(* Whether the evaluator ends a call, as a test. *)
Definition finishes (E : platform) (near D : nat) (i : positive) (args : list rv) (s : state) : bool :=
  match kernel_at (choosing_as E) D i args near s with Some _ => true | None => false end.
Lemma finishes_exact : forall E near D i args s, finishes E near D i args s = true -> kernel_at (choosing_as E) D i args near s <> None.
Proof. intros E near D i args s H N. unfold finishes in H. rewrite N in H. discriminate H. Qed.

Theorem turns_reached : exists near D args s es z,
  kernel_at (choosing_as plain_platform) D valid_at args near s <> None /\
  runs plain_platform kernel_enter kernel_open (Running (Invoke valid_at args Return) [] s) es z /\
  nesting z = S turns /\ D * S lambdas + turns < nesting z + 2 * S lambdas.
Proof.
  set (args := [RVal (enc_ty too_deep)]). set (s := State [] 0). set (x := Running (Invoke valid_at args Return) [] s).
  destruct (deepest_seen plain_platform kernel_enter kernel_open 4000 x) as (es & z & R & Same).
  exists turns, 2, args, s, es, z. split; [apply finishes_exact; vm_compute; reflexivity|]. split; [exact R|].
  assert (Deep : deepest plain_platform kernel_enter kernel_open 4000 x = S turns) by (vm_compute; reflexivity).
  rewrite Same, Deep. split; [reflexivity|]. apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* Starts of check.                                                          *)

(* The call c is a start of the host, the evaluator ends it at D, and a run
   from the start gets to a situation with `depth` calls that wait. *)
Definition reaches (c : call) (near D depth : nat) : Prop := exists im sigma es t,
  start source_host source_octets entry_point (before_call (Check c im) sigma) /\ ends_by (Check c im) near D /\
  NativeUnrTarget.path source_host (before_call (Check c im) sigma) es t /\ depth_of t = depth.

(* So it is a start of which start_nests speaks. *)
Lemma reaches_within : forall c near D depth, reaches c near D depth -> depth <= D * S lambdas + turns.
Proof.
  intros c near D depth (im & sigma & es & t & Begins & En & W & <-).
  destruct (start_nests _ _ Begins) as (i & Is & _ & _ & Within). injection Is as <-. exact (Within near D En es t W).
Qed.

(* No Context, a goal G and evidence e, each handed over as a value. *)
Definition asks_goal (L : core_limits) (G : prop) (e : native_evid) : call :=
  Call plain_platform true 0 (State [] 0) [] None empty_context (native_of_prop G) e L
    (RVal (enc_context [] None)) (RVal (enc_of_prop G)) (RVal (enc_evid e)) (RVal (enc_limits L)).
Lemma goal_begins : forall L G e,
  laid_out plain_platform kernel_underlying (stack_objects (asks_goal L G e) (State [] 0)) = true ->
  exists im, forall sigma, start source_host source_octets entry_point (before_call (Check (asks_goal L G e) im) sigma).
Proof.
  intros L G e P. destruct (imaged (asks_goal L G e) eq_refl) as [im Image];
    [apply slots_are_reads; repeat split; intro d; reflexivity | exact P|].
  exists im. intros sigma. refine (may_begin (Check (asks_goal L G e) im) sigma (conj Image _) (Empty captured)).
  split; intro d; reflexivity.
Qed.

Definition first_of (c : call) : config :=
  Running (Invoke entry_point [context_argument c; goal_argument c; evidence_argument c; limits_argument c] Return) [] (before c).
Lemma goal_reaches : forall L G e near D n, let c := asks_goal L G e in
  laid_out plain_platform kernel_underlying (stack_objects c (State [] 0)) = true ->
  finishes plain_platform near D entry_point [context_argument c; goal_argument c; evidence_argument c; limits_argument c] (before c) = true ->
  reaches c near D (deepest plain_platform kernel_enter kernel_open n (first_of c)).
Proof.
  intros L G e near D n c P F. destruct (goal_begins L G e P) as [im Begins].
  destruct (deepest_seen plain_platform kernel_enter kernel_open n (first_of c)) as (es & z & R & Same).
  rewrite <- NativeUnrCalls.same_entered, <- NativeUnrCalls.same_opened in R.
  destruct (runs_drawn _ _ _ _ _ _ R 0 (fun _ => 0)) as (sigma & _ & Dr).
  exists im, sigma, (Action Control :: es), (At captured plain_platform sigma (List.length es) z).
  split; [exact (Begins sigma)|]. split; [exact (finishes_exact _ _ _ _ _ _ F)|]. split; [|exact Same].
  econstructor; [split; reflexivity|]. exact (walks _ _ _ _ _ _ _ Dr).
Qed.

(* 1 + 2 = 3 by reflexivity: the call of NativeUnrScenarios.pick_occurs, which
   publishes its goal. *)
Theorem ordinary_nests : exists near D depth, reaches asks_sum near D depth /\ D < depth.
Proof.
  exists 100, 10, (deepest plain_platform kernel_enter kernel_open 4000 (first_of asks_sum)). split.
  - apply (goal_reaches declared_limits sum_is_three NERefl 100 10 4000); vm_compute; reflexivity.
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.

(* A term with t k levels down on its left. *)
Definition zero : term := Lit 8 false 0.
Fixpoint tower (k : nat) (t : term) : term := match k with O => t | S k => Prim AddWrap 8 false [tower k t; zero] end.
Definition asks_projection : call := asks_goal declared_limits (PEq (TInt 8 false) (tower 5 (Proj too_deep 0 zero)) zero) NERefl.
Theorem both_parts_needed : exists c near D depth, reaches c near D depth /\ D * S lambdas < depth /\ D + turns < depth.
Proof.
  exists asks_projection, 100, 13, (deepest plain_platform kernel_enter kernel_open 4000 (first_of asks_projection)). split.
  - apply (goal_reaches _ _ _ 100 13 4000); vm_compute; reflexivity.
  - split; apply Nat.ltb_lt; vm_compute; reflexivity.
Qed.

(* The goal 0 = 0 -> 0 = 0, and evidence that assumes something else instead,
   with a term nested 30 deep in it. The limits are the declared ones but for
   the one that is named after a depth. *)
Definition shallow_limits : core_limits := Limits (max_normalization_steps declared_limits) 3 (max_polynomial_terms declared_limits)
  (max_monomial_degree declared_limits) (max_arithmetic_facts declared_limits) (max_certificate_nodes declared_limits).
Definition zero_is_zero : prop := PEq (TInt 8 false) zero zero.
Definition asks_stated : call := asks_goal shallow_limits (PImp zero_is_zero zero_is_zero)
  (NEImpI (native_of_prop (PEq (TInt 8 false) (tower 30 zero) zero)) NERefl).
Theorem limit_is_no_depth : exists c near D depth, reaches c near D depth /\
  max_term_depth (limits c) * S lambdas + turns < depth.
Proof.
  exists asks_stated, 100, 66, (deepest plain_platform kernel_enter kernel_open 4000 (first_of asks_stated)). split.
  - apply (goal_reaches _ _ _ 100 66 4000); vm_compute; reflexivity.
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
