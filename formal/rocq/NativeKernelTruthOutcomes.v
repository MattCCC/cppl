(* Two forms of failure leave the receiver's fuel at its entry
   level. Only a normal success yields a new abstract Builder state.
   The original argument can be an interior, versioned reference. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution
  NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxLogic NativeKernelObjects
  NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelLinearState
  NativeKernelLinear NativeKernelLinearConstraints NativeKernelLinearMembers
  NativeKernelBuilderTargets NativeKernelFactTargets NativeKernelTruthDepth.
Import ListNotations.
Local Open Scope nat_scope.

Definition truth_args c a h := [RLoc (at_cell c); a; RVal (VBool h)].
Definition truth_unit := RVal (VExp RUnit (RClass C_CoreError) true VUnit).
Definition truth_error v := RVal (VExp RUnit (RClass C_CoreError) false v).

Definition truth_input ds L G N n c r St a t :=
  below n N /\ c < n /\ builder_at N c ds L G r St /\
  gives N a (enc_of_term t) /\ apart c a /\ term_fits t.

Definition translated ds L G St t h :=
  fun l => Linear.truth (signature_of ds) (body_of ds) G (S (max_term_depth L)) l St t h.

Definition restored N n c r u :=
  n <= next u /\ level_at (memory u) c r /\
  exists d, memory u = update c d N.

Definition truth_outcome ds L G N n c r St t h (o : outcome state rv) :=
  match o with
  | Returned u result => restored N n c r u /\
      ((result = truth_unit /\ exists St', builder_at (memory u) c ds L G r St' /\
        eventually (translated ds L G St t h) St') \/
       exists v, result = truth_error v /\ core_error v)
  | Raised u e => restored N n c r u /\ only_allocation e
  | _ => False
  end.

Theorem condition_exit : forall ds L G call N n c r St a t h,
  truth_via ds L G call -> truth_input ds L G N n c r St a t ->
  exists o, ends (call (truth_args c a h)) (State N n) o /\
    truth_outcome ds L G N n c r St t h o.
Proof.
  intros ds L G call N n c r St a t h Run (B & C & BA & A & Apart & Fits).
  destruct (Run N n c r St a t h B C BA A Apart Fits) as [o [End Post]].
  exists o. split; [exact End|]. destruct o as [u res|u e| |]; try contradiction.
  - destruct Post as (d & Change & Time & [(v & S2 & -> & Built & -> & Model) | (v & -> & Error & Level)]).
    + split.
      * exact (conj Time (conj (builder_level _ _ _ _ _ _ _ Built) (ex_intro _ d Change))).
      * left. split; [reflexivity|]. exists S2. auto.
    + split; [exact (conj Time (conj Level (ex_intro _ d Change)))|].
      right. exists v. auto.
  - destruct Post as (d & Change & Time & Allocation & Level).
    exact (conj (conj Time (conj Level (ex_intro _ d Change))) Allocation).
Qed.

Lemma condition_completed : forall ds L G call N n c r St a t h o,
  truth_via ds L G call -> truth_input ds L G N n c r St a t ->
  ends (call (truth_args c a h)) (State N n) o ->
  truth_outcome ds L G N n c r St t h o.
Proof.
  intros * Run Input [d Done].
  destruct (condition_exit _ _ _ _ _ _ _ _ _ _ _ h Run Input) as [z [[k At] Post]].
  specialize (Done (d+k) ltac:(lia)). rewrite At in Done by lia. now injection Done as <-.
Qed.

Lemma condition_success : forall ds L G N n c r St t h u,
  truth_outcome ds L G N n c r St t h (Returned u truth_unit) ->
  exists S2, builder_at (memory u) c ds L G r S2 /\ eventually (translated ds L G St t h) S2.
Proof.
  intros * [_ [[_ Good] | (v & Bad & _)]]; [exact Good|discriminate].
Qed.

Lemma restored_argument : forall ds L G N n c r St a t u,
  truth_input ds L G N n c r St a t -> restored N n c r u ->
  gives (memory u) a (enc_of_term t) /\ truth_height (memory u) a = truth_height N a /\
  (forall p, root p <> c -> fetch (memory u) p = fetch N p).
Proof.
  intros * (_ & _ & BA & A & Ap & _) (_ & _ & d & Change).
  destruct (builder_cell _ _ _ _ _ _ _ BA) as [cell Found].
  assert (Kept : gives (memory u) a (enc_of_term t)).
  { rewrite Change. exact (gives_away _ _ _ _ _ (away_update _ _ _ _ Found) Ap A). }
  split; [exact Kept|]. split.
  - rewrite (live_truth_height _ _ _ Kept). symmetry. exact (live_truth_height _ _ _ A).
  - intros p Other. rewrite Change. exact (fetch_update_away _ _ _ _ _ Found Other).
Qed.

Theorem condition_keeps_inputs : forall ds L G N n c r St a t h o,
  truth_input ds L G N n c r St a t -> truth_outcome ds L G N n c r St t h o ->
  o <> Undefined /\ o <> Terminated /\
  forall u, ((exists v, o = Returned u v) \/ (exists e, o = Raised u e)) ->
    n <= next u /\ level_at (memory u) c r /\ gives (memory u) a (enc_of_term t) /\
    truth_height (memory u) a = truth_height N a /\
    (forall p, root p <> c -> fetch (memory u) p = fetch N p).
Proof.
  intros * Input Exit. destruct o as [u v|u e| |]; try contradiction.
  all: split; [discriminate|]; split; [discriminate|]; intros w [[x R]|[x R]]; try discriminate;
    injection R as <-; destruct Exit as [Clean _]; split; [exact (proj1 Clean)|];
    split; [exact (proj1 (proj2 Clean))|]; exact (restored_argument _ _ _ _ _ _ _ _ _ _ _ Input Clean).
Qed.

Theorem condition_result_unique : forall ds L G St t h A B,
  eventually (translated ds L G St t h) A -> eventually (translated ds L G St t h) B -> A = B.
Proof.
  intros * [i X] [j Y]. specialize (X (i+j) ltac:(lia)). rewrite Y in X by lia. congruence.
Qed.

Lemma translated_suffix : forall ds L G St t h u k S2,
  strip_not t h = (u,k) ->
  (eventually (translated ds L G St t h) S2 <-> eventually (translated ds L G St u k) S2).
Proof.
  intros * Strip. unfold translated. split; intros [i Run].
  - exists i. intros j Large. specialize (Run (j+negation_count t) ltac:(lia)).
    rewrite truth_prefix_fuel, Strip, Nat.add_sub in Run. exact Run.
  - exists (i+negation_count t). intros j Large. rewrite truth_prefix_fuel, Strip. apply Run. lia.
Qed.

Theorem impossible_condition : forall ds L G N n c r St t h u,
  (forall fuel, translated ds L G St t h fuel = None) ->
  ~ truth_outcome ds L G N n c r St t h (Returned u truth_unit).
Proof.
  intros * Impossible Exit.
  destruct (condition_success _ _ _ _ _ _ _ _ _ _ _ Exit) as (S2 & _ & i & Run).
  specialize (Run i (le_n i)). rewrite Impossible in Run. discriminate.
Qed.
