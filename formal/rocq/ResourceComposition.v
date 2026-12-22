(* Composition (docs/SPEC.md MEM-016, MEM-019, MEM-021, MEM-023): a
   certificate whose node rules are sound, whose owed propositions hold
   wherever their context holds, and whose edges reach each target's input by
   ghost steps and arrival, or are infeasible, keeps every finite prefix of
   the function's execution memory-safe: at every node reached the state is
   valid with the frame, the context holds and the operation is
   memory-defined.

   Which edges the certificate proves is fixed by the program, not chosen by
   the producer: the theorem asks for ResourceCertificateCoverage's
   structurally_covered, so every edge of the program has its edge proof.

   The owed propositions are kernel propositions; that they hold wherever the
   context holds is what a discharge FromContext states, and what a discharge
   FromEvidence takes from the trusted solver (docs/TRUST.md). *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceJudgment ResourceUpdate ResourceGhostSound ResourceLocalSound
  ResourceCertificateCoverage.

Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* Every edge of the program is an expected edge.                            *)

Lemma in_enumerate_from : forall (A : Type) (xs : list A) i k x,
  nth_error xs k = Some x -> In (i + k, x)%nat (enumerate_from i xs).
Proof.
  induction xs as [|y xs IH]; intros i k x H; [destruct k; discriminate|].
  destruct k as [|k]; cbn in H.
  - injection H as <-. left. f_equal. lia.
  - right. replace (i + S k)%nat with (S i + k)%nat by lia. apply IH. exact H.
Qed.

Lemma in_enumerate : forall (A : Type) (xs : list A) k x, nth_error xs k = Some x -> In (k, x) (enumerate xs).
Proof. intros A xs k x H. exact (in_enumerate_from A xs 0 k x H). Qed.

Lemma edge_expected : forall p n nd j ed,
  nth_error (fn_nodes p) n = Some nd -> nth_error (n_edges nd) j = Some ed -> In (n, j) (expected_edges p).
Proof.
  intros p n nd j ed Hn Hj. unfold expected_edges. apply in_flat_map.
  exists (n, nd). split; [exact (in_enumerate _ _ _ _ Hn)|].
  apply in_map_iff. exists (j, ed). split; [reflexivity|exact (in_enumerate _ _ _ _ Hj)].
Qed.

Lemma covered_edge_proof : forall fc n nd j ed,
  structurally_covered fc = true ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (n_edges nd) j = Some ed ->
  exists ep, In ep (fc_edges fc) /\ ep_node ep = n /\ ep_edge ep = j.
Proof.
  intros fc n nd j ed C Hn Hj.
  pose proof (complete_certificate_never_skips_an_edge fc n j C (edge_expected _ _ _ _ _ Hn Hj)) as H.
  unfold covered_edges in H. apply in_map_iff in H as (ep & E & In). injection E as E1 E2.
  exists ep. auto.
Qed.

Lemma covered_node_proof : forall fc n nd,
  structurally_covered fc = true -> nth_error (fn_nodes (fc_program fc)) n = Some nd ->
  exists np, nth_error (fc_nodes fc) n = Some np.
Proof.
  intros fc n nd C Hn. pose proof (complete_certificate_has_all_nodes fc C) as L.
  destruct (nth_error (fc_nodes fc) n) as [np|] eqn:E; [exists np; reflexivity|].
  apply nth_error_None in E. assert (n < List.length (fn_nodes (fc_program fc)))%nat
    by (apply nth_error_Some; congruence). lia.
Qed.

Section Composition.
Context {Abs : Type} (I : interp Abs).
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* Entailment: wherever the context holds. *)
Definition entails (G : list prop) (P : list (val Abs) -> Prop) : Prop :=
  forall rho, sat I rho G -> P rho.

(* An edge proof, for an outcome state s and a target: infeasible (its
   context holds nowhere), or ghost steps whose owed propositions the context
   entails, reaching a state that arrives at the target's input (MEM-018,
   MEM-019; arrive of check_steps.cpp). *)
Definition edge_proof_sound (fc : function_certificate) (ep : edge_proof) (s : node_state) (t : nat) : Prop :=
  if ep_infeasible ep then entails (ns_context s) (fun _ => False)
  else exists ow R' np, ghost_rules (fn_contents (fc_program fc)) (ns_resources s) (ep_steps ep) ow R' /\
         nth_error (fc_nodes fc) t = Some np /\
         entails (ns_context s) (fun rho => owed_all I rho ow /\ sat I rho (ns_context (np_input np))) /\
         same_linear R' (ns_resources (np_input np)) /\ facts_within (ns_resources (np_input np)) R'.

(* Every node's rule is sound with the outcomes it leaves, what it owes is
   entailed by its input context, and each of its edges has a sound edge proof
   for the outcome of the edge's kind. *)
Definition certificate_sound (fc : function_certificate) : Prop :=
  forall n nd np, nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
    exists ow outs,
      rule_sound I call_defined call_step (ns_context (np_input np)) (ns_resources (np_input np)) (n_op nd) ow outs /\
      entails (ns_context (np_input np)) (fun rho => owed_all I rho ow) /\
      forall j ed, nth_error (n_edges nd) j = Some ed ->
        exists s, out_for outs (e_kind ed) = Some s /\
          forall ep, In ep (fc_edges fc) -> ep_node ep = n -> ep_edge ep = j ->
            edge_proof_sound fc ep s (e_target ed).

(* A finite execution prefix: from node to node along the edge of the kind
   each transition takes. Each write, or initializing lifetime start, at a
   version the function's contents table names stores the naming variable's
   value (stores_named: the lowering's correspondence, TCB-RES-008); with an
   empty table that is no condition. *)
Inductive exec (p : function) : nat -> list (val Abs) -> machine -> nat -> list (val Abs) -> machine -> Prop :=
| ExecRefl : forall n rho M, exec p n rho M n rho M
| ExecStep : forall n rho M nd j ed rho1 M1 n2 rho2 M2,
    nth_error (fn_nodes p) n = Some nd -> nth_error (n_edges nd) j = Some ed ->
    step I call_step rho M (n_op nd) (e_kind ed) rho1 M1 ->
    stores_named (fn_contents p) rho M (n_op nd) M1 ->
    exec p (e_target ed) rho1 M1 n2 rho2 M2 -> exec p n rho M n2 rho2 M2.

(* What holds at every node an execution reaches. *)
Definition invariant (fc : function_certificate) (F : frame) (n : nat) (rho : list (val Abs)) (M : machine) : Prop :=
  exists np, nth_error (fc_nodes fc) n = Some np /\ machine_ok M /\
    (exists iota, valid_in I iota rho M (ns_resources (np_input np)) F) /\ sat I rho (ns_context (np_input np)).

Lemma invariant_step : forall fc F n rho M nd j ed rho1 M1,
  structurally_covered fc = true -> certificate_sound fc -> invariant fc F n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (n_edges nd) j = Some ed ->
  step I call_step rho M (n_op nd) (e_kind ed) rho1 M1 ->
  invariant fc F (e_target ed) rho1 M1.
Proof.
  intros fc F n rho M nd j ed rho1 M1 C S (np & Hnp & Ok & (iota & V) & SG) Hn Hj St.
  destruct (S n nd np Hn Hnp) as (ow & outs & RS & D & Edges).
  destruct (RS iota rho M F Ok V SG (D rho SG)) as [_ Next].
  destruct (Next _ _ _ St) as (s & Hs & SG1 & Ok1 & iota1 & V1).
  destruct (Edges j ed Hj) as (s' & Hs' & Eps). rewrite Hs in Hs'. injection Hs' as <-.
  destruct (covered_edge_proof fc n nd j ed C Hn Hj) as (ep & Inep & En & Ej).
  pose proof (Eps ep Inep En Ej) as E. unfold edge_proof_sound in E.
  destruct (ep_infeasible ep).
  - exfalso. exact (E rho1 SG1).
  - destruct E as (ow' & R' & npt & Gs & Ht & Ent & Same & Within).
    destruct (Ent rho1 SG1) as [Ow' SGt].
    exists npt. split; [exact Ht|]. split; [exact Ok1|]. split; [|exact SGt].
    exists iota1. apply (valid_in_arrive I iota1 rho1 M1 R' _ F Same Within).
    exact (ghosts_sound I _ _ _ _ _ Gs iota1 rho1 M1 F V1 Ow').
Qed.

(* MEM-023: every finite prefix of execution from a valid entry state is
   memory-safe and keeps the certificate's invariant. *)
Theorem prefix_sound : forall fc F n0 rho0 M0 n rho M,
  structurally_covered fc = true -> certificate_sound fc -> invariant fc F n0 rho0 M0 ->
  exec (fc_program fc) n0 rho0 M0 n rho M ->
  invariant fc F n rho M /\
  forall nd, nth_error (fn_nodes (fc_program fc)) n = Some nd -> defined I call_defined rho M (n_op nd).
Proof.
  intros fc F n0 rho0 M0 n rho M C S Inv0 X. induction X as [n rho M|n rho M nd j ed rho1 M1 n2 rho2 M2 Hn Hj St _ X IH].
  - split; [exact Inv0|]. intros nd Hn.
    destruct Inv0 as (np & Hnp & Ok & (iota & V) & SG).
    destruct (S n nd np Hn Hnp) as (ow & outs & RS & D & _).
    exact (proj1 (RS iota rho M F Ok V SG (D rho SG))).
  - apply IH. exact (invariant_step fc F n rho M nd j ed rho1 M1 C S Inv0 Hn Hj St).
Qed.

(* No execution prefix reaches an operation that is not memory-defined. *)
Corollary no_undefined_prefix : forall fc F n0 rho0 M0 n rho M nd,
  structurally_covered fc = true -> certificate_sound fc -> invariant fc F n0 rho0 M0 ->
  exec (fc_program fc) n0 rho0 M0 n rho M -> nth_error (fn_nodes (fc_program fc)) n = Some nd ->
  defined I call_defined rho M (n_op nd).
Proof.
  intros fc F n0 rho0 M0 n rho M nd C S Inv0 X Hn. exact (proj2 (prefix_sound fc F n0 rho0 M0 n rho M C S Inv0 X) nd Hn).
Qed.

(* A node justified by a rule of ResourceJudgment.rule is sound; Return and
   Unwind have no transition, so memory safety asks nothing of them. What a
   callee establishes for its caller is the hypothesis `meets` of the call
   rule (ResourceCall.v). *)
Lemma rule_node_sound : forall G R op ow outs, rule [] G R op ow outs ->
  (forall granted boundary, op = OAssume granted boundary -> boundary_holds I R granted) ->
  rule_sound I call_defined call_step G R op ow outs.
Proof. intros. apply rules_sound; assumption. Qed.

Lemma exit_sound : forall G R op, ((exists ts ps, op = OReturn ts ps) \/ op = OUnwind) ->
  rule_sound I call_defined call_step G R op [] [].
Proof.
  intros G R op H iota rho M F Ok V SG _. split.
  - destruct H as [(ts & ps & ->)| ->]; exact Logic.I.
  - intros e rho' M' St. destruct H as [(ts & ps & ->)| ->]; inversion St.
Qed.

End Composition.
