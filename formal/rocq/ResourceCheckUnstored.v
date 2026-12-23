(* What the checking procedure says of a program that stores no pointer
   (docs/SPEC.md MEM-023, MEM-062, MEM-070).

   The conclusions of ResourceCheckProgram are stated over states that may
   hold stored leaves (ResourceStored.valid_s, ResourceStoredProgram). Where
   no state of a certificate holds one (program_unstored), they hold over
   ResourceValid.valid_in, from ResourceProgram's trust assumption on
   imports: the theorems here are ResourceProgram's four conclusions, of a
   program the procedure accepts. So the extension to stored pointers takes
   nothing from what the procedure proved without it. *)

From Stdlib Require Import ZArith List Bool.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceJudgment ResourceComposition ResourceCall ResourceExit ResourceContents ResourceContentsSound
  ResourceProgram ResourceStored ResourceStoredRules ResourceStoredCall ResourceStoredProgram
  ResourceCheckProgram.

Local Open Scope nat_scope.

Definition unstored (R : rstate) : bool := match rs_stored R with [] => true | _ :: _ => false end.

Definition summary_unstored (sm : summary) : bool :=
  unstored (sm_pre sm) && unstored (oc_state (sm_normal sm)) &&
  match sm_exceptional sm with Some oc => unstored (oc_state oc) | None => true end.

Definition function_unstored (fc : function_certificate) : bool :=
  summary_unstored (contract_of fc) && forallb (fun np => unstored (ns_resources (np_input np))) (fc_nodes fc).

(* A call resolves to a function or an import of the program (resolve_in), so
   these are all the states a certificate has. *)
Definition program_unstored (P : program) : bool :=
  forallb function_unstored (pg_functions P) && forallb summary_unstored (pg_imports P).

Lemma unstored_ok : forall R, unstored R = true -> rs_stored R = [].
Proof. intros R H. unfold unstored in H. destruct (rs_stored R); [reflexivity|discriminate H]. Qed.

Lemma summary_unstored_ok : forall sm, summary_unstored sm = true -> stores_nothing sm.
Proof.
  intros sm H. unfold summary_unstored in H. rewrite !andb_true_iff in H. destruct H as [[H1 H2] H3].
  split; [exact (unstored_ok _ H1)|]. split; [exact (unstored_ok _ H2)|].
  intros oc E. rewrite E in H3. exact (unstored_ok _ H3).
Qed.

Section Unstored.
Context {Abs : Type} (I : interp Abs) (P : program).
Context (imp_defined : summary -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (imp_step : summary -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                    edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

Lemma imports_unstored : program_unstored P = true ->
  imports_meet I P imp_defined imp_step -> imports_meet_s I P imp_defined imp_step.
Proof.
  intros U. unfold program_unstored in U. apply andb_true_iff in U as [_ U]. rewrite forallb_forall in U.
  apply imports_meet_s_none. intros sm Hin. exact (summary_unstored_ok sm (U sm Hin)).
Qed.

Lemma contract_unstored : forall fc, program_unstored P = true -> In fc (pg_functions P) ->
  rs_stored (sm_pre (contract_of fc)) = [].
Proof.
  intros fc U Hin. unfold program_unstored in U. apply andb_true_iff in U as [U _]. rewrite forallb_forall in U.
  specialize (U fc Hin). unfold function_unstored in U. apply andb_true_iff in U as [U _].
  exact (proj1 (summary_unstored_ok _ U)).
Qed.

Lemma invariant_unstored : forall fc F n rho M, program_unstored P = true -> In fc (pg_functions P) ->
  (invariant_s I fc F n rho M <-> invariant_c I fc F n rho M).
Proof.
  intros fc F n rho M U Hin. apply invariant_s_none. intros np Hnp.
  unfold program_unstored in U. apply andb_true_iff in U as [U _]. rewrite forallb_forall in U.
  specialize (U fc Hin). unfold function_unstored in U. apply andb_true_iff in U as [_ U].
  rewrite forallb_forall in U. exact (unstored_ok _ (U np (nth_error_In _ _ Hnp))).
Qed.

(* ResourceProgram.program_prefix_sound. *)
Theorem checked_prefix_sound_unstored : forall sig oracle, oracle_sound I oracle ->
  check_program sig oracle P = true -> program_unstored P = true -> imports_meet I P imp_defined imp_step ->
  forall fc F n0 rho0 M0 n rho M, In fc (pg_functions P) -> invariant_c I fc F n0 rho0 M0 ->
  exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  invariant_c I fc F n rho M /\ frame_keeps F (mc_mem M0) (mc_mem M) /\
  forall nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
    defined I (pdef I P imp_defined imp_step (fc_program fc)) rho M (n_op nd).
Proof.
  intros sig oracle Ok H U Imp fc F n0 rho0 M0 n rho M Hin Inv X.
  destruct (checked_prefix_sound I P imp_defined imp_step sig oracle Ok H (imports_unstored U Imp) fc F n0 rho0 M0
              n rho M Hin (proj2 (invariant_unstored fc F n0 rho0 M0 U Hin) Inv) X) as (Inv1 & Fk & D).
  split; [exact (proj1 (invariant_unstored fc F n rho M U Hin) Inv1)|]. split; [exact Fk|exact D].
Qed.

(* ResourceProgram.entry_prefix_defined. *)
Theorem checked_entry_defined_unstored : forall sig oracle, oracle_sound I oracle ->
  check_program sig oracle P = true -> program_unstored P = true -> imports_meet I P imp_defined imp_step ->
  forall fc (vals gh : list (val Abs)) ps mem next iota F, In fc (pg_functions P) ->
  List.length vals = List.length (sm_logical (contract_of fc)) ->
  List.length gh = List.length (sm_ghosts (contract_of fc)) ->
  List.length ps = sm_pointers (contract_of fc) -> machine_ok (cmach ps mem next) ->
  valid_in I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  forall m rho M nd, exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) 0 vals (cmach ps mem next) m rho M ->
  nth_error (fn_nodes (fc_program fc)) m = Some nd ->
  defined I (pdef I P imp_defined imp_step (fc_program fc)) rho M (n_op nd).
Proof.
  intros sig oracle Ok H U Imp fc vals gh ps mem next iota F Hin La Lg Lp Mk V.
  apply (valid_s_none I iota (vals ++ gh) _ _ F (contract_unstored fc U Hin)) in V.
  exact (checked_entry_defined I P imp_defined imp_step sig oracle Ok H (imports_unstored U Imp) fc vals gh ps mem
           next iota F Hin La Lg Lp Mk V).
Qed.

(* ResourceProgram.program_read_fact. *)
Theorem checked_read_fact_unstored : forall sig oracle, oracle_sound I oracle ->
  check_program sig oracle P = true -> program_unstored P = true -> imports_meet I P imp_defined imp_step ->
  forall fc F n0 rho0 M0 n rho M nd np t sv p nl v rho1 M1, In fc (pg_functions P) ->
  invariant_c I fc F n0 rho0 M0 -> exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
  n_op nd = ORead t sv p nl v -> step I (pstep I P imp_step (fc_program fc)) rho M (n_op nd) ENormal rho1 M1 ->
  exists kc f c, prov_for (ns_resources (np_input np)) p f /\ through (ns_resources (np_input np)) kc f true c /\
    forall x0 T, contents_of (fn_contents (fc_program fc)) (ch_version c) = Some x0 -> nl = 1 ->
      holds Abs I rho1 (PEq T (Var t) (Var x0)).
Proof.
  intros sig oracle Ok H U Imp fc F n0 rho0 M0 n rho M nd np t sv p nl v rho1 M1 Hin Inv.
  exact (checked_read_fact I P imp_defined imp_step sig oracle Ok H (imports_unstored U Imp) fc F n0 rho0 M0 n rho M
           nd np t sv p nl v rho1 M1 Hin (proj2 (invariant_unstored fc F n0 rho0 M0 U Hin) Inv)).
Qed.

(* ResourceProgram.program_step_has_edge. *)
Theorem checked_step_has_edge_unstored : forall sig oracle, oracle_sound I oracle ->
  check_program sig oracle P = true -> program_unstored P = true -> imports_meet I P imp_defined imp_step ->
  forall fc F n0 rho0 M0 n rho M nd e rho1 M1, In fc (pg_functions P) ->
  invariant_c I fc F n0 rho0 M0 -> exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd ->
  step I (pstep I P imp_step (fc_program fc)) rho M (n_op nd) e rho1 M1 ->
  exists j ed, nth_error (n_edges nd) j = Some ed /\ e_kind ed = e.
Proof.
  intros sig oracle Ok H U Imp fc F n0 rho0 M0 n rho M nd e rho1 M1 Hin Inv.
  exact (checked_step_has_edge I P imp_defined imp_step sig oracle Ok H (imports_unstored U Imp) fc F n0 rho0 M0
           n rho M nd e rho1 M1 Hin (proj2 (invariant_unstored fc F n0 rho0 M0 U Hin) Inv)).
Qed.

End Unstored.
