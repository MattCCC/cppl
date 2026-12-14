(* Executable successful-return semantics of the certificate control flow.
   This evaluates the existing NativeCertificateExecution relation, rather
   than introducing another mathematical certificate specification.
   None denotes no successful return (including resource refusal). Allocation
   success and the abstract standard-library operations are modeled here;
   actual C++ object and compiler semantics are outside this module. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Certificate NativeArithmeticCertificate NativeExecution
  NativeContainers NativeCertificateExecution NativeMapCertificate NativeCertificateLoops.
Import ListNotations.
Local Open Scope nat_scope.

Definition depth_can_descend (depth : nat) : bool :=
  (Z.of_nat depth <? 2^32-1)%Z.

(* The C++ descend method pushes one new constraint, calls check at depth+1,
   then pops, with the cumulative node count retained across both siblings.
   The chosen capacity is sufficient for a successful allocation. The relation
   already allows any successful capacity choice. *)
Definition run_descend
    (run : nat -> certificate_state -> certificate -> option certificate_state)
    (depth : nat) (s : certificate_state) (row : constraint) (cert : certificate)
    : option certificate_state :=
  if depth_can_descend depth then
    match vector_push row (S (vector_size (certificate_active s))) None (certificate_active s) with
    | Returned pushed _ =>
        match run (S depth) (change_active s pushed) cert with
        | Some child =>
            match vector_pop (certificate_active child) with
            | Returned popped _ => Some (change_active child popped)
            | _ => None
            end
        | None => None
        end
    | _ => None
    end
  else None.

Lemma run_descend_refines : forall sys limits run,
  (forall d s cert t, run d s cert = Some t -> certificate_returns sys limits d s cert t) ->
  forall d s row cert t, run_descend run d s row cert = Some t ->
    certificate_descends sys limits d s row cert t.
Proof.
  intros sys limits run IH d s row cert t E. unfold run_descend in E.
  destruct (depth_can_descend d) eqn:B; [|discriminate E].
  unfold depth_can_descend in B. apply Z.ltb_lt in B.
  destruct (vector_push row (S (vector_size (certificate_active s))) None (certificate_active s))
    as [pushed u|raised err| | ] eqn:Push; try discriminate E.
  destruct u.
  destruct (run (S d) (change_active s pushed) cert) as [child|] eqn:Run; [|discriminate E].
  destruct (vector_pop (certificate_active child)) as [popped u|raised err| | ] eqn:Pop; try discriminate E.
  destruct u. inversion E; subst t.
  eapply RunDescend; eauto.
Qed.

Fixpoint run_certificate (sys : system) (limits : certificate_limits) (fuel depth : nat)
    (s : certificate_state) (cert : certificate) {struct fuel} : option certificate_state :=
  match fuel with
  | O => None
  | S remaining =>
      match run_certificate_entry limits depth s with
      | None => None
      | Some entered =>
          let descend := run_descend (run_certificate sys limits remaining) depth in
          match cert with
          | FarkasSum ms => if run_contradiction (active_constraints entered) ms then Some entered else None
          | IntegerSplit ts k below above =>
              match run_split_form sys ts k with
              | Some form =>
                match descend entered form below with
                | Some mid => descend mid (negate_plus_one form) above
                | None => None
                end
              | None => None
              end
          | DisjunctionCases i first second =>
              match nth_error (disjunctions sys) i with
              | Some (a,b) =>
                  match descend entered a first with
                  | Some mid => descend mid b second
                  | None => None
                  end
              | None => None
              end
          end
      end
  end.

Theorem run_certificate_refines : forall sys limits fuel depth s cert t,
  run_certificate sys limits fuel depth s cert = Some t ->
  certificate_returns sys limits depth s cert t.
Proof.
  intros sys limits fuel. induction fuel as [|fuel IH]; intros depth s cert t E;
    cbn [run_certificate] in E; [discriminate E|].
  destruct (run_certificate_entry limits depth s) as [entered|] eqn:Enter; [|discriminate E].
  rewrite run_entry_exact in Enter.
  destruct cert as [ms|ts k below above|i first second].
  - destruct (run_contradiction (active_constraints entered) ms) eqn:M; [|discriminate E].
    inversion E; subst t. eapply RunSum; [exact Enter|now apply run_contradiction_refines].
  - destruct (run_split_form sys ts k) as [form|] eqn:B; [|discriminate E].
    destruct (run_split_form_refines _ _ _ _ B) as [-> [Order [K Fields]]].
    destruct (run_descend (run_certificate sys limits fuel) depth entered
      {| terms := ts; constant := k |} below) as [mid|] eqn:First; [|discriminate E].
    eapply RunSplit; [exact Enter|exact Order|exact K|exact Fields| |].
    + eapply run_descend_refines; [exact IH|exact First].
    + eapply run_descend_refines; [exact IH|exact E].
  - destruct (nth_error (disjunctions sys) i) as [[a b]|] eqn:N; [|discriminate E].
    destruct (run_descend (run_certificate sys limits fuel) depth entered a first)
      as [mid|] eqn:First; [|discriminate E].
    eapply RunDisjunction; [exact Enter|exact N| |].
    + eapply run_descend_refines; [exact IH|exact First].
    + eapply run_descend_refines; [exact IH|exact E].
Qed.

(* Count exactly the visited nodes, not just the height of the proof tree. *)
Fixpoint certificate_node_count (cert : certificate) : nat :=
  match cert with
  | FarkasSum _ => 1
  | IntegerSplit _ _ l r | DisjunctionCases _ l r =>
      S (certificate_node_count l + certificate_node_count r)
  end.

Theorem certificate_execution_count : forall sys limits,
  (forall depth s cert t, certificate_returns sys limits depth s cert t ->
    certificate_nodes t = certificate_nodes s + certificate_node_count cert /\
    certificate_nodes t <= certificate_max_nodes limits /\
    certificate_nodes t <= certificate_size_max limits) /\
  (forall depth s row cert t, certificate_descends sys limits depth s row cert t ->
    certificate_nodes t = certificate_nodes s + certificate_node_count cert /\
    certificate_nodes t <= certificate_max_nodes limits /\
    certificate_nodes t <= certificate_size_max limits).
Proof.
  intros sys limits. apply certificate_mutual_ind.
  - intros depth s entered ms E M.
    destruct (enter_budget_exact _ _ _ _ E) as [N [B [C D]]].
    cbn [certificate_node_count]. repeat split; lia.
  - intros depth s entered mid finish ts k low high E I K T D1 [C1 [B1 S1]] D2 [C2 [B2 S2]].
    destruct (enter_budget_exact _ _ _ _ E) as [N [B [C D]]].
    cbn [certificate_node_count]. repeat split; lia.
  - intros depth s entered mid finish i a b left right E N D1 [C1 [B1 S1]] D2 [C2 [B2 S2]].
    destruct (enter_budget_exact _ _ _ _ E) as [Count [B [C D]]].
    cbn [certificate_node_count]. repeat split; lia.
  - intros depth s row cert cap pushed child popped B Push D [C [M N]] Pop.
    cbn [change_active certificate_nodes] in *. auto.
Qed.

Theorem run_certificate_count : forall sys limits fuel depth s cert t,
  run_certificate sys limits fuel depth s cert = Some t ->
  certificate_nodes t = certificate_nodes s + certificate_node_count cert /\
  certificate_nodes t <= certificate_max_nodes limits /\
  certificate_nodes t <= certificate_size_max limits.
Proof.
  intros sys limits fuel depth s cert t E.
  exact (proj1 (certificate_execution_count sys limits) _ _ _ _
    (run_certificate_refines _ _ _ _ _ _ _ E)).
Qed.

Theorem run_certificate_exact : forall sys limits fuel depth s cert t,
  run_certificate sys limits fuel depth s cert = Some t ->
  refutes sys (active_constraints s) cert = true /\ active_constraints t = active_constraints s.
Proof.
  intros sys limits fuel depth s cert t E.
  pose proof (run_certificate_refines _ _ _ _ _ _ _ E) as R.
  split.
  - eapply certificate_returns_exact; exact R.
  - exact (proj2 (proj1 (certificate_execution_refinement sys limits) _ _ _ _ R)).
Qed.

(* Construct a fresh vector with the system's initial constraints, stamps in
   insertion order, and a sufficient buffer. Addresses are not observed. *)
Definition initial_certificate_state (sys : system) : certificate_state :=
  let rows := constraints sys in
  {| certificate_active := {| vector_identity := 0; vector_epoch := 0;
       vector_capacity := length rows; vector_next_stamp := length rows;
       vector_entries := combine (seq 0 (length rows)) rows |};
     certificate_nodes := 0 |}.
Lemma map_snd_combine_equal_length : forall A B (xs : list A) (ys : list B),
  length xs = length ys -> map snd (combine xs ys) = ys.
Proof.
  intros A B xs. induction xs as [|x xs IH]; intros [|y ys] L; cbn in *;
    try discriminate; [reflexivity|]. f_equal. apply IH. lia.
Qed.
Lemma initial_active_exact : forall sys, active_constraints (initial_certificate_state sys) = constraints sys.
Proof.
  intros. unfold initial_certificate_state, active_constraints, vector_values. cbn.
  apply map_snd_combine_equal_length. apply length_seq.
Qed.
Definition run_refutes sys limits fuel cert := run_certificate sys limits fuel 0 (initial_certificate_state sys) cert.
Theorem run_refutes_exact : forall sys limits fuel cert t,
  run_refutes sys limits fuel cert = Some t -> check_certificate sys cert = true.
Proof.
  intros sys limits fuel cert t E. unfold run_refutes in E.
  apply run_certificate_exact in E as [R _]. rewrite initial_active_exact in R. exact R.
Qed.
Theorem run_refutes_sound : forall sys limits fuel cert t sg,
  run_refutes sys limits fuel cert = Some t -> Forall (sat sg) (constraints sys) ->
  (forall a b, In (a,b) (disjunctions sys) -> sat sg a \/ sat sg b) -> False.
Proof.
  intros sys limits fuel cert t sg E H D. eapply refutes_sound; [|exact H|exact D].
  exact (run_refutes_exact _ _ _ _ _ E).
Qed.

(* Split fields are int64_t in the real proof header. Their widening,
   negation and addition of one are representable even at both endpoints. *)
Theorem split_negation_wide : forall z,
  fits_i64 z = true -> checked_wide (-z)%Z = Some (-z)%Z /\
    checked_madd (-z)%Z 1%Z 1%Z = Some (1-z)%Z.
Proof.
  intros z E. unfold fits_i64 in E. apply andb_true_iff in E as [L U].
  apply Z.leb_le in L. apply Z.ltb_lt in U.
  assert (W : forall x : Z, (-(2^127) <= x < 2^127)%Z -> checked_wide x = Some x).
  { intros x H. unfold checked_wide, fits_wide, ReplayLimits.wide.
    assert (B : ((-(2^127) <=? x) && (x <? 2^127))%Z = true).
    { apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
    now rewrite B. }
  split.
  - apply W. lia.
  - unfold checked_madd. change (match checked_wide 1%Z with Some v => checked_wide (-z+v)%Z | None => None end = Some (1-z)%Z).
    rewrite (W 1%Z) by lia. rewrite (W (-z+1)%Z) by lia. f_equal. lia.
Qed.

Definition runner_limits := {| certificate_max_nodes := 3; certificate_max_depth := 1;
  certificate_size_max := 3 |}.
Definition runner_system := {| nvars := 0; constraints := [];
  disjunctions := [({| terms := []; constant := 1%Z |}, {| terms := []; constant := 2%Z |})] |}.
Definition runner_leaf := FarkasSum [(0,1%Z)].
Definition runner_cases := DisjunctionCases 0 runner_leaf runner_leaf.
Example runner_both_branches :
  option_map certificate_nodes (run_refutes runner_system runner_limits 2 runner_cases) = Some 3.
Proof. vm_compute. reflexivity. Qed.
Example runner_uses_shared_budget :
  run_refutes runner_system {| certificate_max_nodes := 2; certificate_max_depth := 1;
    certificate_size_max := 3 |} 2 runner_cases = None.
Proof. vm_compute. reflexivity. Qed.
Example runner_requires_both_branches :
  run_refutes {| nvars := 0; constraints := [];
    disjunctions := [({| terms := []; constant := 1%Z |}, {| terms := []; constant := 0%Z |})] |}
    runner_limits 2 runner_cases = None.
Proof. vm_compute. reflexivity. Qed.

(* One successful-return adapter for all callers, including extracted replay.
   None includes resource exhaustion; it must never become acceptance. *)
Definition certificate_runner_accept sys limits fuel cert : bool :=
  match run_refutes sys limits fuel cert with
  | Some _ => true | None => false end.

Theorem certificate_runner_accept_iff : forall sys limits fuel cert,
  certificate_runner_accept sys limits fuel cert = true <->
  exists out, run_refutes sys limits fuel cert = Some out.
Proof.
  intros sys limits fuel cert. unfold certificate_runner_accept.
  destruct (run_refutes sys limits fuel cert) as [out|] eqn:E.
  - split; [intros _; exists out; reflexivity|intros _; reflexivity].
  - split; [discriminate|intros [out H]; discriminate H].
Qed.
Theorem certificate_runner_accept_exact : forall sys limits fuel cert,
  certificate_runner_accept sys limits fuel cert = true ->
  check_certificate sys cert = true.
Proof.
  intros sys limits fuel cert E.
  apply certificate_runner_accept_iff in E as [out E].
  exact (run_refutes_exact sys limits fuel cert out E).
Qed.
Example certificate_adapter_accepts_both_branches :
  certificate_runner_accept runner_system runner_limits 2 runner_cases = true.
Proof. vm_compute. reflexivity. Qed.
Example certificate_adapter_refuses_exhaustion :
  certificate_runner_accept runner_system runner_limits 0 runner_cases = false.
Proof. vm_compute. reflexivity. Qed.
