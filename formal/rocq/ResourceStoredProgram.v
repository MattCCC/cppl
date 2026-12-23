(* A checked function meets its own summary, where the program stores
   pointers (docs/SPEC.md MEM-019, MEM-023, MEM-070, MEM-071).

   This is the theory of ResourceProgram over states that hold stored leaves.
   The program, how a callee is resolved, and the behaviour of a body as a
   callee (cstep, cdef, pstep, pdef) are ResourceProgram's; what changes is
   the meaning of a state (ResourceStored.valid_s), so that a node may be
   derived by the stored-pointer rules, an edge may take the ghost steps
   Close, Weaken and Unhold, and the stored leaves are compared wherever two
   states are: at the entry, on arrival, at a call's hand-over and at the
   exits.

   - function_wf_s: a function certificate well formed in the program;
   - program_callees_meet_s: every callee, recursive ones included, meets the
     summary it resolves to (meets_s), with the trust assumption on imports
     only (imports_meet_s);
   - program_prefix_sound_s: every finite prefix of an execution keeps the
     certificate's invariant (invariant_s), what each stored leaf owns
     included, and reaches no undefined operation; entry_prefix_defined_s and
     entry_prefix_sound_s state it from the contract's precondition;
   - program_read_fact_s and program_step_has_edge_s, as in ResourceProgram.

   Where no state holds a stored leaf, invariant_s and imports_meet_s are
   ResourceContentsSound.invariant_c and ResourceProgram.imports_meet
   (invariant_s_none, imports_meet_s_none): the statements here say the same
   as ResourceProgram's of a program that stores no pointer. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename ResourceJudgment ResourceUpdate ResourceLocalSound
  ResourceCertificateCoverage ResourceComposition ResourceInstance ResourceCall ResourceExit ResourceErasure
  ResourceContents ResourceContentsSound ResourceProgram ResourceStored ResourceStoredOwned ResourceStoredRules
  ResourceStoredCall.

Local Open Scope nat_scope.

Section Program.
Context {Abs : Type} (I : interp Abs) (P : program).
Context (imp_defined : summary -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (imp_step : summary -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                    edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* ------------------------------------------------------------------------ *)
(* A function certificate well formed in the program.                        *)

(* What derives a node: a rule of the base calculus that leaves the stored
   leaves alone, with ResourceProgram.node_rule's conditions on Assume and
   Acquire; Store or ReadStored; ReadStored of a leaf that owns storage,
   which opens above the contract's regions; a call; an exit. *)
Inductive node_rule_s (fc : function_certificate) (G : list prop) (R : rstate) (op : operation)
    (ow : list (option prop)) (outs : list (edge_kind * node_state)) : Prop :=
| NSBase : rule (fn_contents (fc_program fc)) G R op ow outs -> stored_apart R op ->
    (forall granted boundary, op = OAssume granted boundary ->
       boundary_keeps I (fun r => (r < sm_regions (contract_of fc) \/ stored_region R r) \/ region_held R r) R granted) ->
    (forall res r st f d n s mn, op = OAcquire res r st f d n s mn -> sm_regions (contract_of fc) <= r) ->
    node_rule_s fc G R op ow outs
| NSStored : stored_rule (fn_contents (fc_program fc)) G R op ow outs -> node_rule_s fc G R op ow outs
| NSOwned : owned_rule (fn_contents (fc_program fc)) G R op ow outs ->
    (forall t p lf r v, op = OReadStored t p lf r v -> sm_regions (contract_of fc) <= r) ->
    node_rule_s fc G R op ow outs
| NSCall : forall k t fresh, resolve P (fc_program fc) k = Some t ->
    call_rule_s (fn_contents (fc_program fc)) fresh k (target_summary t) G R op ow outs ->
    (forall r, In r fresh -> sm_regions (contract_of fc) <= r) -> node_rule_s fc G R op ow outs
| NSExit : exit_rule_s (contract_of fc) R op ow -> outs = [] -> node_rule_s fc G R op ow outs.

(* ResourceProgram.function_wf, the contract's outcomes holding closed leaves
   only, the entry holding the precondition's stored leaves, the nodes derived
   by node_rule_s and the edges proven by edge_proof_sound_s. *)
Definition function_wf_s (fc : function_certificate) : Prop :=
  structurally_covered fc = true /\
  (guarded_wf (oc_state (sm_normal (contract_of fc))) /\
   ptrs_in (fun i => i < sm_pointers (contract_of fc) + sm_pointer_results (contract_of fc))
     (oc_state (sm_normal (contract_of fc))) /\
   closed_leaves (oc_state (sm_normal (contract_of fc)))) /\
  (forall oc, sm_exceptional (contract_of fc) = Some oc ->
     guarded_wf (oc_state oc) /\ ptrs_in (fun i => i < sm_pointers (contract_of fc)) (oc_state oc) /\
     closed_leaves (oc_state oc)) /\
  (exists np0, nth_error (fc_nodes fc) 0 = Some np0 /\
     incl (ns_context (np_input np0)) (sm_preconditions (contract_of fc)) /\
     same_linear (sm_pre (contract_of fc)) (ns_resources (np_input np0)) /\
     facts_within (ns_resources (np_input np0)) (sm_pre (contract_of fc)) /\
     Permutation (rs_stored (sm_pre (contract_of fc))) (rs_stored (ns_resources (np_input np0)))) /\
  (forall ch, In ch (held_chunks (sm_pre (contract_of fc))) ->
     contents_of (fn_contents (fc_program fc)) (ch_version ch) = None) /\
  (forall w c, contents_of (fn_contents (fc_program fc)) w = Some c -> sm_params (contract_of fc) <= c) /\
  (forall n nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
     own_writes (sm_params (contract_of fc)) (sm_pointers (contract_of fc)) (n_op nd) /\
     op_ghost_free (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) (n_op nd)) /\
  (forall n nd np, nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
     exists ow outs,
       node_rule_s fc (ns_context (np_input np)) (ns_resources (np_input np)) (n_op nd) ow outs /\
       entails I (ns_context (np_input np)) (fun rho => owed_all I rho ow) /\
       forall j ed, nth_error (n_edges nd) j = Some ed ->
         exists s, out_for outs (e_kind ed) = Some s /\
           forall ep, In ep (fc_edges fc) -> ep_node ep = n -> ep_edge ep = j ->
             edge_proof_sound_s I fc ep s (e_target ed)).

(* What function_wf_s asks besides its nodes' rules and edges. None of it
   speaks of a valuation. *)
Definition function_shape (fc : function_certificate) : Prop :=
  structurally_covered fc = true /\
  (guarded_wf (oc_state (sm_normal (contract_of fc))) /\
   ptrs_in (fun i => i < sm_pointers (contract_of fc) + sm_pointer_results (contract_of fc))
     (oc_state (sm_normal (contract_of fc))) /\
   closed_leaves (oc_state (sm_normal (contract_of fc)))) /\
  (forall oc, sm_exceptional (contract_of fc) = Some oc ->
     guarded_wf (oc_state oc) /\ ptrs_in (fun i => i < sm_pointers (contract_of fc)) (oc_state oc) /\
     closed_leaves (oc_state oc)) /\
  (exists np0, nth_error (fc_nodes fc) 0 = Some np0 /\
     incl (ns_context (np_input np0)) (sm_preconditions (contract_of fc)) /\
     same_linear (sm_pre (contract_of fc)) (ns_resources (np_input np0)) /\
     facts_within (ns_resources (np_input np0)) (sm_pre (contract_of fc)) /\
     Permutation (rs_stored (sm_pre (contract_of fc))) (rs_stored (ns_resources (np_input np0)))) /\
  (forall ch, In ch (held_chunks (sm_pre (contract_of fc))) ->
     contents_of (fn_contents (fc_program fc)) (ch_version ch) = None) /\
  (forall w c, contents_of (fn_contents (fc_program fc)) w = Some c -> sm_params (contract_of fc) <= c) /\
  (forall n nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
     own_writes (sm_params (contract_of fc)) (sm_pointers (contract_of fc)) (n_op nd) /\
     op_ghost_free (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) (n_op nd)).

Lemma function_wf_shape : forall fc, function_wf_s fc -> function_shape fc.
Proof.
  intros fc (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _).
  split; [exact C1|split; [exact C2|split; [exact C3|split; [exact C4|split; [exact C5|split; [exact C6|exact C7]]]]]].
Qed.

Definition program_wf_s : Prop := forall fc, In fc (pg_functions P) -> function_wf_s fc.

(* The trust assumption on imported and asserted summaries, whose states may
   hold stored leaves. *)
Definition imports_meet_s : Prop :=
  forall sm, In sm (pg_imports P) -> meets_s I (fun _ => imp_defined sm) (fun _ => imp_step sm) 0 sm.

(* Where no import's summary holds a stored leaf it is the assumption of
   ResourceProgram. *)
Theorem imports_meet_s_none : (forall sm, In sm (pg_imports P) -> stores_nothing sm) ->
  (imports_meet_s <-> imports_meet I P imp_defined imp_step).
Proof.
  intros N. unfold imports_meet_s, imports_meet. split; intros H sm Hin.
  - exact (proj1 (meets_s_none I _ _ 0 sm (N sm Hin)) (H sm Hin)).
  - exact (proj2 (meets_s_none I _ _ 0 sm (N sm Hin)) (H sm Hin)).
Qed.

(* What holds at every node an execution reaches. *)
Definition invariant_s (fc : function_certificate) (F : frame) (n : nat) (rho : list (val Abs)) (M : machine) : Prop :=
  exists np, nth_error (fc_nodes fc) n = Some np /\ machine_ok M /\
    (exists iota, valid_s I iota rho M (ns_resources (np_input np)) F /\
                  contents_ok I (fn_contents (fc_program fc)) iota rho M (ns_resources (np_input np))) /\
    sat I rho (ns_context (np_input np)).

Theorem invariant_s_none : forall fc F n rho M,
  (forall np, nth_error (fc_nodes fc) n = Some np -> rs_stored (ns_resources (np_input np)) = []) ->
  (invariant_s fc F n rho M <-> invariant_c I fc F n rho M).
Proof.
  intros fc F n rho M N. split; intros (np & Hnp & Ok & (iota & V & Cn) & SG); exists np;
    (split; [exact Hnp|split; [exact Ok|split; [|exact SG]]]); exists iota; (split; [|exact Cn]);
    apply (valid_s_none I iota rho M _ F (N np Hnp)); exact V.
Qed.

(* ------------------------------------------------------------------------ *)
(* One body, for any behaviour of its callees that meets their summaries.    *)

Section Body.
Context (cd : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (cs : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
              edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

Definition callees_meet_s (fc : function_certificate) : Prop :=
  forall k t, resolve P (fc_program fc) k = Some t -> meets_s I cd cs k (target_summary t).

(* Only an exit ends a body. *)
Lemma node_exit_s : forall fc G R op ow outs rho M e vs ps' mem' next',
  node_rule_s fc G R op ow outs -> exit_result I rho M op e vs ps' mem' next' -> exit_rule_s (contract_of fc) R op ow.
Proof.
  intros fc G R op ow outs rho M e vs ps' mem' next' H X. destruct H as [H _ _ _|H|H _|k t fresh _ H _|H _].
  - exfalso. exact (rule_not_exit I _ _ _ _ _ _ _ _ _ _ _ _ _ H X).
  - exfalso. destruct H; exact X.
  - exfalso. destruct H; exact X.
  - exfalso. destruct (call_rule_s_op _ _ _ _ _ _ _ _ _ H) as (args & ptrs & rs & svs & prs & ->). exact X.
  - exact H.
Qed.

(* MEM-016, MEM-019, MEM-062, MEM-070 and MEM-071 for a node: its rule is
   sound, the contract's regions interpreted as before. Only a call asks
   anything of the callees. *)
Lemma node_rule_sound_if : forall fc G R op ow outs, (is_call op -> callees_meet_s fc) ->
  node_rule_s fc G R op ow outs ->
  rule_sound_s I cd cs (fn_contents (fc_program fc)) (fun r => r < sm_regions (contract_of fc)) G R op ow outs.
Proof.
  intros fc G R op ow outs Mt H. destruct H as [H Ap B A|H|H Fr|k t fresh Rs H Fr|H ->].
  - apply base_rule_sound_s; [exact H|exact Ap|exact B|]. intros res r st f d n s mn E Lt. cbv beta in Lt.
    pose proof (A res r st f d n s mn E). lia.
  - exact (stored_rules_sound_s I cd cs _ _ G R op ow outs H).
  - apply owned_rules_sound_s; [exact H|]. intros t p lf r v E Lt. cbv beta in Lt. pose proof (Fr t p lf r v E). lia.
  - apply (rule_sound_s_mono I cd cs _ (fun r => ~ In r fresh)).
    + intros r Lt Hin. cbv beta in Lt. pose proof (Fr r Hin). lia.
    + assert (Ic : is_call op).
      { destruct (call_rule_s_op _ _ _ _ _ _ _ _ _ H) as (args & ptrs & rs & svs & prs & ->). exact Logic.I. }
      exact (call_sound_s I cd cs _ fresh k _ G R op ow outs (Mt Ic k t Rs) H).
  - apply exit_sound_s. exact (exit_rule_s_op _ _ _ _ H).
Qed.

Lemma node_rule_sound_s : forall fc G R op ow outs, callees_meet_s fc -> node_rule_s fc G R op ow outs ->
  rule_sound_s I cd cs (fn_contents (fc_program fc)) (fun r => r < sm_regions (contract_of fc)) G R op ow outs.
Proof. intros fc G R op ow outs Mt. exact (node_rule_sound_if fc G R op ow outs (fun _ => Mt)). Qed.

(* What a node's certificate gives at every valuation T holds of: its rule
   sound there with the outcomes it leaves, what it owes entailed there by its
   input context, and each of its edges arriving there from the outcome of the
   edge's kind. *)
Definition node_sound_over (T : list (val Abs) -> Prop) (fc : function_certificate) (n : nat) (nd : node)
    (np : node_proof) : Prop :=
  exists ow outs,
    (forall rho, T rho ->
       sound_at I cd cs (fn_contents (fc_program fc)) (fun r => r < sm_regions (contract_of fc))
         (ns_context (np_input np)) (ns_resources (np_input np)) (n_op nd) ow outs rho /\
       (sat I rho (ns_context (np_input np)) -> owed_all I rho ow)) /\
    forall j ed, nth_error (n_edges nd) j = Some ed ->
      exists s, out_for outs (e_kind ed) = Some s /\
        forall ep, In ep (fc_edges fc) -> ep_node ep = n -> ep_edge ep = j ->
          forall rho, T rho -> edge_sound_at I fc ep s (e_target ed) rho.

(* A well-formed certificate gives it at every valuation there is. *)
Lemma wf_node_sound : forall fc n nd np, function_wf_s fc -> callees_meet_s fc ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
  node_sound_over (fun _ => True) fc n nd np.
Proof.
  intros fc n nd np (_ & _ & _ & _ & _ & _ & _ & Nodes) Mt Hn Hnp.
  destruct (Nodes n nd np Hn Hnp) as (ow & outs & Nr & D & Edges). exists ow, outs. split.
  - intros rho _.
    split; [exact (proj1 (rule_sound_s_iff_at I cd cs _ _ _ _ _ _ _) (node_rule_sound_s fc _ _ _ ow outs Mt Nr) rho)|].
    exact (D rho).
  - intros j ed Hj. destruct (Edges j ed Hj) as (s & Hs & Eps). exists s. split; [exact Hs|].
    intros ep Hep En Ej rho _. apply edge_sound_here. exact (Eps ep Hep En Ej).
Qed.

(* A transition from a valid state, between two such valuations, arrives at a
   valid state of the target's input, the contract's regions interpreted as
   before. *)
Lemma node_next : forall T fc n nd np j ed iota rho M F rho1 M1,
  structurally_covered fc = true -> node_sound_over T fc n nd np -> T rho -> T rho1 ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (n_edges nd) j = Some ed ->
  machine_ok M -> valid_s I iota rho M (ns_resources (np_input np)) F ->
  contents_ok I (fn_contents (fc_program fc)) iota rho M (ns_resources (np_input np)) ->
  sat I rho (ns_context (np_input np)) ->
  step I cs rho M (n_op nd) (e_kind ed) rho1 M1 -> stores_named (fn_contents (fc_program fc)) rho M (n_op nd) M1 ->
  mem_keeps (mc_mem M) (mc_mem M1) /\ frame_keeps F (mc_mem M) (mc_mem M1) /\ machine_ok M1 /\
  exists npt iota1, nth_error (fc_nodes fc) (e_target ed) = Some npt /\
    (forall r, r < sm_regions (contract_of fc) -> iota1 r = iota r) /\
    valid_s I iota1 rho1 M1 (ns_resources (np_input npt)) F /\
    contents_ok I (fn_contents (fc_program fc)) iota1 rho1 M1 (ns_resources (np_input npt)) /\
    sat I rho1 (ns_context (np_input npt)).
Proof.
  intros T fc n nd np j ed iota rho M F rho1 M1 C (ow & outs & Rs & Edges) T0 T1 Hn Hj Ok V Cn SG St Sn.
  destruct (Rs rho T0) as [R0 D]. destruct (R0 iota M F Ok V Cn SG (D SG)) as [_ Next].
  destruct (Next _ _ _ St Sn) as (K1 & Fk1 & s & Hs & SG1 & Ok1 & iota1 & Kp & V1 & C1).
  destruct (Edges j ed Hj) as (s' & Hs' & Eps). rewrite Hs in Hs'. injection Hs' as <-.
  destruct (covered_edge_proof fc n nd j ed C Hn Hj) as (ep & Inep & En & Ej).
  destruct (edge_arrives_at I fc ep s (e_target ed) iota1 rho1 M1 F (Eps ep Inep En Ej rho1 T1) SG1 V1 C1)
    as (npt & Ht & Vt & Ct & SGt).
  split; [exact K1|]. split; [exact Fk1|]. split; [exact Ok1|]. exists npt, iota1.
  split; [exact Ht|]. split; [exact Kp|]. split; [exact Vt|]. split; [exact Ct|exact SGt].
Qed.

(* And its operation is defined at such a valuation. *)
Lemma node_defined : forall T fc n nd np iota rho M F, node_sound_over T fc n nd np -> T rho ->
  machine_ok M -> valid_s I iota rho M (ns_resources (np_input np)) F ->
  contents_ok I (fn_contents (fc_program fc)) iota rho M (ns_resources (np_input np)) ->
  sat I rho (ns_context (np_input np)) -> defined I cd rho M (n_op nd).
Proof.
  intros T fc n nd np iota rho M F (ow & outs & Rs & _) T0 Ok V Cn SG. destruct (Rs rho T0) as [R0 D].
  exact (proj1 (R0 iota M F Ok V Cn SG (D SG))).
Qed.

(* ResourceProgram.binv over valid_s. *)
Definition binv_s (fc : function_certificate) (vals gh : list (val Abs)) (ps : list pval)
    (mem : nat -> option allocation) (iota : rinterp) (F : frame) (n : nat) (rho : list (val Abs)) (M : machine) : Prop :=
  exists np, nth_error (fc_nodes fc) n = Some np /\ machine_ok M /\
    (exists iota', (forall r, r < sm_regions (contract_of fc) -> iota' r = iota r) /\
                   valid_s I iota' rho M (ns_resources (np_input np)) F /\
                   contents_ok I (fn_contents (fc_program fc)) iota' rho M (ns_resources (np_input np))) /\
    sat I rho (ns_context (np_input np)) /\
    (forall i, i < sm_params (contract_of fc) -> nth i rho dflt = nth i (vals ++ gh) dflt) /\
    (forall i, i < sm_pointers (contract_of fc) -> mc_ptr M i = nth i ps PNull) /\
    mem_keeps mem (mc_mem M) /\ frame_keeps F mem (mc_mem M).

Lemma binv_s_step_over : forall T fc vals gh ps mem iota F n rho M nd j ed rho1 M1, function_shape fc ->
  (forall np, nth_error (fc_nodes fc) n = Some np -> node_sound_over T fc n nd np) -> T rho -> T rho1 ->
  binv_s fc vals gh ps mem iota F n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (n_edges nd) j = Some ed ->
  step I cs rho M (n_op nd) (e_kind ed) rho1 M1 -> stores_named (fn_contents (fc_program fc)) rho M (n_op nd) M1 ->
  binv_s fc vals gh ps mem iota F (e_target ed) rho1 M1.
Proof.
  intros T fc vals gh ps mem iota F n rho M nd j ed rho1 M1 Sh Nd T0 T1
    (np & Hnp & Ok & (iota' & Ki & V & Cn) & SG & Pa & Pp & Km & Fm) Hn Hj St Sn.
  destruct Sh as (C & _ & _ & _ & _ & _ & Rt).
  destruct (node_next T fc n nd np j ed iota' rho M F rho1 M1 C (Nd np Hnp) T0 T1 Hn Hj Ok V Cn SG St Sn)
    as (K1 & Fk1 & Ok1 & npt & iota1 & Ht & K1' & Vt & Ct & SGt).
  destruct (Rt n nd Hn) as [[Wl Wp] _].
  exists npt. split; [exact Ht|]. split; [exact Ok1|]. split; [|split; [exact SGt|split; [|split; [|split]]]].
  - exists iota1. split; [intros r Hr; rewrite (K1' r Hr); exact (Ki r Hr)|]. split; [exact Vt|exact Ct].
  - intros i Hi. rewrite (step_rho_frame I cs rho M (n_op nd) (e_kind ed) rho1 M1 St i).
    + exact (Pa i Hi).
    + intros Hin. pose proof (Wl i Hin). lia.
  - intros i Hi. rewrite (step_ptr_frame I cs rho M (n_op nd) (e_kind ed) rho1 M1 St i).
    + exact (Pp i Hi).
    + intros Hin. pose proof (Wp i Hin). lia.
  - exact (mem_keeps_trans _ _ _ Km K1).
  - exact (frame_keeps_trans _ _ _ _ Fm Fk1).
Qed.

Lemma binv_s_step : forall fc vals gh ps mem iota F n rho M nd j ed rho1 M1,
  function_wf_s fc -> callees_meet_s fc -> binv_s fc vals gh ps mem iota F n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (n_edges nd) j = Some ed ->
  step I cs rho M (n_op nd) (e_kind ed) rho1 M1 -> stores_named (fn_contents (fc_program fc)) rho M (n_op nd) M1 ->
  binv_s fc vals gh ps mem iota F (e_target ed) rho1 M1.
Proof.
  intros fc vals gh ps mem iota F n rho M nd j ed rho1 M1 Wf Mt Inv Hn.
  exact (binv_s_step_over (fun _ => True) fc vals gh ps mem iota F n rho M nd j ed rho1 M1 (function_wf_shape fc Wf)
           (fun np Hnp => wf_node_sound fc n nd np Wf Mt Hn Hnp) Logic.I Logic.I Inv Hn).
Qed.

Lemma binv_s_defined : forall T fc vals gh ps mem iota F n rho M nd,
  (forall np, nth_error (fc_nodes fc) n = Some np -> node_sound_over T fc n nd np) -> T rho ->
  binv_s fc vals gh ps mem iota F n rho M -> defined I cd rho M (n_op nd).
Proof.
  intros T fc vals gh ps mem iota F n rho M nd Nd T0 (np & Hnp & Ok & (iota' & _ & V & Cn) & SG & _).
  exact (node_defined T fc n nd np iota' rho M F (Nd np Hnp) T0 Ok V Cn SG).
Qed.

(* The entry: a valuation that gives the parameters the values vals and gh, at
   which the contract's precondition is valid, what its stored leaves own
   included. *)
Lemma binv_s_entry : forall fc (vals gh rho : list (val Abs)) ps mem next iota F, function_shape fc ->
  (forall i, i < sm_params (contract_of fc) -> nth i rho dflt = nth i (vals ++ gh) dflt) ->
  machine_ok (cmach ps mem next) -> valid_s I iota rho (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I rho (sm_preconditions (contract_of fc)) ->
  binv_s fc vals gh ps mem iota F 0 rho (cmach ps mem next).
Proof.
  intros fc vals gh rho ps mem next iota F (_ & _ & _ & (np0 & H0 & Inc & Same & Within & Pst) & Pre & _ & _) Pa Ok V SG.
  exists np0. split; [exact H0|]. split; [exact Ok|]. split; [|split; [|split; [|split; [|split]]]].
  - exists iota. split; [intros; reflexivity|]. split.
    + exact (stored_arrive I iota _ _ _ _ F Same Within Pst V).
    + apply contents_unnamed. intros ch Hch. exact (Pre ch (held_same_linear _ _ ch Same Hch)).
  - unfold sat in *. rewrite Forall_forall in *. intros Q HQ. exact (SG Q (Inc Q HQ)).
  - exact Pa.
  - intros i _. reflexivity.
  - apply mem_keeps_refl.
  - apply frame_keeps_refl.
Qed.

(* An exit the body reaches in such a state leaves what the contract states. *)
Lemma binv_s_exit : forall fc vals gh ps mem iota F m rho M nd e vs ps' mem' next', function_shape fc ->
  List.length vals = List.length (sm_logical (contract_of fc)) ->
  List.length gh = List.length (sm_ghosts (contract_of fc)) -> List.length ps = sm_pointers (contract_of fc) ->
  (forall np, nth_error (fc_nodes fc) m = Some np ->
     exists ow, exit_rule_s (contract_of fc) (ns_resources (np_input np)) (n_op nd) ow /\
                (sat I rho (ns_context (np_input np)) -> owed_all I rho ow)) ->
  binv_s fc vals gh ps mem iota F m rho M -> exit_result I rho M (n_op nd) e vs ps' mem' next' ->
  leaves_s I (contract_of fc) vals gh ps mem iota F e vs ps' mem' next'.
Proof.
  intros fc vals gh ps mem iota F m rho M nd e vs ps' mem' next' (_ & (Gn & Pn & Cn) & Ex & _) Lv Lg Lp Er
    (np & Hnp & OkM & (iota' & Ki & VM & _) & SGM & Pa & Pp & Km & Fm) Res.
  destruct (Er np Hnp) as (ow & X & D).
  destruct (exit_post_s I (contract_of fc) vals gh ps iota iota' rho M F _ (n_op nd) ow e vs ps' mem' next'
              Lv Lg Lp Gn Pn Cn Ex Pa Pp Ki VM (D SGM) X Res) as (-> & -> & Post).
  split; [exact Km|]. split; [exact Fm|]. split; [exact OkM|exact Post].
Qed.

(* Every prefix of the body run from an entry state where the contract's
   precondition is valid, what its stored leaves own included. *)
Lemma body_sound_s : forall fc (vals gh : list (val Abs)) ps mem next iota F,
  function_wf_s fc -> callees_meet_s fc -> machine_ok (cmach ps mem next) ->
  valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  forall m rho M, exec I cs (fc_program fc) 0 (vals ++ gh) (cmach ps mem next) m rho M ->
  binv_s fc vals gh ps mem iota F m rho M /\
  forall nd, nth_error (fn_nodes (fc_program fc)) m = Some nd -> defined I cd rho M (n_op nd).
Proof.
  intros fc vals gh ps mem next iota F Wf Mt Ok V SG.
  pose proof (binv_s_entry fc vals gh (vals ++ gh) ps mem next iota F (function_wf_shape fc Wf)
                (fun i _ => eq_refl) Ok V SG) as Inv0.
  assert (Gen : forall n r0 M0 m rho M, exec I cs (fc_program fc) n r0 M0 m rho M ->
            binv_s fc vals gh ps mem iota F n r0 M0 ->
            binv_s fc vals gh ps mem iota F m rho M /\
            forall nd, nth_error (fn_nodes (fc_program fc)) m = Some nd -> defined I cd rho M (n_op nd)).
  { intros n r0 M0 m rho M X. induction X as [n r0 M0|n r0 M0 nd j ed r1 M1 n2 r2 M2 Hn Hj St Sn X IH]; intros Inv.
    - split; [exact Inv|]. intros nd Hn.
      exact (binv_s_defined (fun _ => True) fc vals gh ps mem iota F n r0 M0 nd
               (fun np Hnp => wf_node_sound fc n nd np Wf Mt Hn Hnp) Logic.I Inv).
    - apply IH. exact (binv_s_step fc vals gh ps mem iota F n r0 M0 nd j ed r1 M1 Wf Mt Inv Hn Hj St Sn). }
  intros m rho M X. exact (Gen 0 _ _ m rho M X Inv0).
Qed.

(* ResourceProgram.lift_exec: a run from the runtime arguments is a run from
   the arguments and any ghosts. *)
Lemma lift_exec_s : forall fc (vals gh : list (val Abs)) ps mem next,
  function_wf_s fc -> List.length vals = List.length (sm_logical (contract_of fc)) ->
  List.length gh = List.length (sm_ghosts (contract_of fc)) ->
  forall m rho M, exec I cs (fc_program fc) 0 vals (cmach ps mem next) m rho M ->
  exists rho_g, exec I cs (fc_program fc) 0 (vals ++ gh) (cmach ps mem next) m rho_g M /\
    outside (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) rho rho_g.
Proof.
  intros fc vals gh ps mem next Wf Lv Lg m rho M X.
  pose proof Wf as (_ & _ & _ & _ & _ & Nm & Rt & _).
  assert (Out0 : outside (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) vals (vals ++ gh)).
  { intros i Hi. unfold sm_params in Hi. destruct Hi as [Hi|Hi].
    - rewrite app_nth1 by lia. reflexivity.
    - rewrite (nth_overflow vals) by lia. rewrite nth_overflow; [reflexivity|]. rewrite length_app. lia. }
  assert (Gr : forall n nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
            op_ghost_free (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) (n_op nd) /\
            forall x, In x (op_writes (n_op nd)) -> sm_params (contract_of fc) <= x).
  { intros n nd Hn. destruct (Rt n nd Hn) as [[Wl _] Gf]. split; [exact Gf|exact Wl]. }
  exact (exec_outside I cs (fc_program fc) _ _ 0 vals _ m rho M Gr (fun w c H => or_intror (Nm w c H)) X
           (vals ++ gh) Out0).
Qed.

(* MEM-019 for one checked function (ResourceProgram.function_meets). *)
Theorem function_meets_s : forall fc
    (cd' : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop)
    (cs' : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
           edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop) k,
  function_wf_s fc -> callees_meet_s fc ->
  (forall vals ps mem next, body_defined I cd cs (fc_program fc) vals ps mem next -> cd' k vals ps mem next) ->
  (forall vals ps mem next e vs ps' mem' next', cs' k vals ps mem next e vs ps' mem' next' ->
     body_ends I cs (fc_program fc) vals ps mem next e vs ps' mem' next') ->
  meets_s I cd' cs' k (contract_of fc).
Proof.
  intros fc cd' cs' k Wf Mt Hd Hs vals gh ps mem next iota F Lv Lg Lp Ok V SG.
  pose proof Wf as (_ & _ & _ & _ & _ & _ & Rt & Nodes).
  assert (Gr : forall n nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
            op_ghost_free (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) (n_op nd)).
  { intros n nd Hn. exact (proj2 (Rt n nd Hn)). }
  pose proof (lift_exec_s fc vals gh ps mem next Wf Lv Lg) as Lift.
  split.
  - apply Hd. intros m rho M nd X Hn. destruct (Lift m rho M X) as (rg & Xg & Og).
    destruct (body_sound_s fc vals gh ps mem next iota F Wf Mt Ok V SG m rg M Xg) as [_ D].
    exact (defined_outside I cd _ _ rg rho M (n_op nd) (outside_sym _ _ _ _ Og) (Gr m nd Hn) (D nd Hn)).
  - intros e vs ps' mem' next' Cs. apply Hs in Cs as (m & rho & M & nd & X & Hn & Res).
    destruct (Lift m rho M X) as (rg & Xg & Og).
    destruct (body_sound_s fc vals gh ps mem next iota F Wf Mt Ok V SG m rg M Xg) as [Inv _].
    pose proof (exit_result_outside I _ _ rho rg M (n_op nd) e vs ps' mem' next' Og (Gr m nd Hn) Res) as Resg.
    refine (binv_s_exit fc vals gh ps mem iota F m rg M nd e vs ps' mem' next' (function_wf_shape fc Wf) Lv Lg Lp _
              Inv Resg).
    intros np Hnp. destruct (Nodes m nd np Hn Hnp) as (ow & outs & Nr & D & _). exists ow.
    split; [exact (node_exit_s fc _ _ _ _ _ _ _ _ _ _ _ _ Nr Resg)|exact (D rg)].
Qed.

(* The invariant of the states an execution reaches, between two valuations T
   holds of. *)
Lemma invariant_s_step_over : forall T fc F n rho M nd j ed rho1 M1, structurally_covered fc = true ->
  (forall np, nth_error (fc_nodes fc) n = Some np -> node_sound_over T fc n nd np) -> T rho -> T rho1 ->
  invariant_s fc F n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (n_edges nd) j = Some ed ->
  step I cs rho M (n_op nd) (e_kind ed) rho1 M1 -> stores_named (fn_contents (fc_program fc)) rho M (n_op nd) M1 ->
  invariant_s fc F (e_target ed) rho1 M1 /\ frame_keeps F (mc_mem M) (mc_mem M1).
Proof.
  intros T fc F n rho M nd j ed rho1 M1 C Nd T0 T1 (np & Hnp & Ok & (iota & V & Cn) & SG) Hn Hj St Sn.
  destruct (node_next T fc n nd np j ed iota rho M F rho1 M1 C (Nd np Hnp) T0 T1 Hn Hj Ok V Cn SG St Sn)
    as (_ & Fk & Ok1 & npt & iota1 & Ht & _ & Vt & Ct & SGt).
  split; [|exact Fk]. exists npt. split; [exact Ht|]. split; [exact Ok1|]. split; [|exact SGt].
  exists iota1. split; [exact Vt|exact Ct].
Qed.

Lemma invariant_s_defined : forall T fc F n rho M nd,
  (forall np, nth_error (fc_nodes fc) n = Some np -> node_sound_over T fc n nd np) -> T rho ->
  invariant_s fc F n rho M -> defined I cd rho M (n_op nd).
Proof.
  intros T fc F n rho M nd Nd T0 (np & Hnp & Ok & (iota & V & Cn) & SG).
  exact (node_defined T fc n nd np iota rho M F (Nd np Hnp) T0 Ok V Cn SG).
Qed.

(* MEM-023 with MEM-062: every finite prefix of an execution of a well-formed
   function from a state satisfying the invariant keeps it and the leaf values
   of the frame's initialized chunks, and reaches no undefined operation. *)
Theorem prefix_sound_s : forall fc F n0 rho0 M0 n rho M, function_wf_s fc -> callees_meet_s fc ->
  invariant_s fc F n0 rho0 M0 -> exec I cs (fc_program fc) n0 rho0 M0 n rho M ->
  invariant_s fc F n rho M /\ frame_keeps F (mc_mem M0) (mc_mem M) /\
  forall nd, nth_error (fn_nodes (fc_program fc)) n = Some nd -> defined I cd rho M (n_op nd).
Proof.
  intros fc F n0 rho0 M0 n rho M Wf Mt Inv0 X.
  induction X as [n rho M|n rho M nd j ed rho1 M1 n2 rho2 M2 Hn Hj St Sn X IH].
  - split; [exact Inv0|]. split; [apply frame_keeps_refl|]. intros nd Hn.
    exact (invariant_s_defined (fun _ => True) fc F n rho M nd (fun np Hnp => wf_node_sound fc n nd np Wf Mt Hn Hnp)
             Logic.I Inv0).
  - destruct (invariant_s_step_over (fun _ => True) fc F n rho M nd j ed rho1 M1 (proj1 Wf)
                (fun np Hnp => wf_node_sound fc n nd np Wf Mt Hn Hnp) Logic.I Logic.I Inv0 Hn Hj St Sn) as [Inv1 Fk].
    destruct (IH Inv1) as (Inv2 & Fk2 & D2). split; [exact Inv2|]. split; [|exact D2].
    exact (frame_keeps_trans F _ _ _ Fk Fk2).
Qed.

End Body.

(* ------------------------------------------------------------------------ *)
(* Every depth, then the program.                                            *)

Definition level_meets_s (n : nat) : Prop :=
  forall f k t, resolve P f k = Some t ->
    meets_s I (cdef I P imp_defined imp_step n f) (cstep I P imp_step n f) k (target_summary t).

Lemma level_zero_s : level_meets_s 0.
Proof.
  intros f k t _ vals gh ps mem next iota F _ _ _ _ _ _. split; [exact Logic.I|].
  intros e vs ps' mem' next' C. simpl in C. destruct C.
Qed.

Lemma level_succ_s : program_wf_s -> imports_meet_s -> forall n, level_meets_s n -> level_meets_s (S n).
Proof.
  intros Wf Imp n Lv f k t Rs. destruct (resolve_in P f k t Rs) as [Inf Ini].
  destruct t as [fc|sm].
  - apply (function_meets_s (cdef I P imp_defined imp_step n (fc_program fc)) (cstep I P imp_step n (fc_program fc)) fc
             (cdef I P imp_defined imp_step (S n) f) (cstep I P imp_step (S n) f) k).
    + exact (Wf fc (Inf fc eq_refl)).
    + intros k' t' Rs'. exact (Lv (fc_program fc) k' t' Rs').
    + intros vals ps mem next D. cbn [cdef]. rewrite Rs. exact D.
    + intros vals ps mem next e vs ps' mem' next' C. cbn [cstep] in C. rewrite Rs in C. exact C.
  - intros vals gh ps mem next iota F La Lg Lp Ok V SG.
    destruct (Imp sm (Ini sm eq_refl) vals gh ps mem next iota F La Lg Lp Ok V SG) as [D S0]. split.
    + cbn [cdef]. rewrite Rs. exact D.
    + intros e vs ps' mem' next' C. cbn [cstep] in C. rewrite Rs in C. exact (S0 e vs ps' mem' next' C).
Qed.

Lemma all_levels_s : program_wf_s -> imports_meet_s -> forall n, level_meets_s n.
Proof. intros Wf Imp n. induction n as [|n IH]; [exact level_zero_s|exact (level_succ_s Wf Imp n IH)]. Qed.

(* Every callee, by the program's behaviour, meets the summary it resolves
   to: a function of the program its own contract, recursion included, an
   import its summary under imports_meet_s. *)
Theorem program_callees_meet_s : program_wf_s -> imports_meet_s ->
  forall f k t, resolve P f k = Some t ->
    meets_s I (pdef I P imp_defined imp_step f) (pstep I P imp_step f) k (target_summary t).
Proof.
  intros Wf Imp f k t Rs vals gh ps mem next iota F La Lg Lp Ok V SG. split.
  - intros n. exact (proj1 (all_levels_s Wf Imp n f k t Rs vals gh ps mem next iota F La Lg Lp Ok V SG)).
  - intros e vs ps' mem' next' (n & C).
    exact (proj2 (all_levels_s Wf Imp n f k t Rs vals gh ps mem next iota F La Lg Lp Ok V SG) e vs ps' mem' next' C).
Qed.

Lemma program_callees_s : program_wf_s -> imports_meet_s ->
  forall fc, callees_meet_s (pdef I P imp_defined imp_step (fc_program fc)) (pstep I P imp_step (fc_program fc)) fc.
Proof. intros Wf Imp fc k t Rs. exact (program_callees_meet_s Wf Imp _ k t Rs). Qed.

(* MEM-023 for the program: every finite prefix of a function's execution,
   calls included, from any state satisfying the certificate's invariant,
   keeps that invariant and the leaf values of the frame's initialized chunks,
   and reaches no undefined operation. *)
Theorem program_prefix_sound_s : program_wf_s -> imports_meet_s ->
  forall fc F n0 rho0 M0 n rho M, In fc (pg_functions P) -> invariant_s fc F n0 rho0 M0 ->
  exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  invariant_s fc F n rho M /\ frame_keeps F (mc_mem M0) (mc_mem M) /\
  forall nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
    defined I (pdef I P imp_defined imp_step (fc_program fc)) rho M (n_op nd).
Proof.
  intros Wf Imp fc F n0 rho0 M0 n rho M Hin Inv X.
  exact (prefix_sound_s _ _ fc F n0 rho0 M0 n rho M (Wf fc Hin) (program_callees_s Wf Imp fc) Inv X).
Qed.

(* ResourceProgram.program_read_fact: after a Read of one leaf the variable
   read equals the variable that names the version of the chunk read. *)
Theorem program_read_fact_s : program_wf_s -> imports_meet_s ->
  forall fc F n0 rho0 M0 n rho M nd np t sv p nl v rho1 M1, In fc (pg_functions P) ->
  invariant_s fc F n0 rho0 M0 -> exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
  n_op nd = ORead t sv p nl v -> step I (pstep I P imp_step (fc_program fc)) rho M (n_op nd) ENormal rho1 M1 ->
  exists kc f c, prov_for (ns_resources (np_input np)) p f /\ through (ns_resources (np_input np)) kc f true c /\
    forall x0 T, contents_of (fn_contents (fc_program fc)) (ch_version c) = Some x0 -> nl = 1 ->
      holds Abs I rho1 (PEq T (Var t) (Var x0)).
Proof.
  intros Wf Imp fc F n0 rho0 M0 n rho M nd np t sv p nl v rho1 M1 Hin Inv X Hn Hnp Op St.
  destruct (program_prefix_sound_s Wf Imp fc F n0 rho0 M0 n rho M Hin Inv X) as [(np' & Hnp' & Ok & (iota & V & Cn) & SG) _].
  rewrite Hnp in Hnp'. injection Hnp' as <-. destruct V as (cs & ts & _ & V).
  pose proof (Wf fc Hin) as (_ & _ & _ & _ & _ & _ & _ & Nodes).
  destruct (Nodes n nd np Hn Hnp) as (ow & outs & Nr & D & _).
  rewrite Op in Nr, St. destruct Nr as [H _ _ _|H|H _|k t' fresh _ H _|H _].
  - destruct (rule_read_inv _ _ _ _ _ _ _ _ _ _ H) as (kc & f & c & Pf & Th & Si & Ut & Us & Eo).
    exists kc, f, c. split; [exact Pf|]. split; [exact Th|].
    intros x0 T Nm N. pose proof (D rho SG) as OW. cbv beta in OW. rewrite Eo in OW.
    apply (read_contents_at I (pstep I P imp_step (fc_program fc)) (fn_contents (fc_program fc))
             (ns_resources (np_input np)) t sv p nl v kc f c x0 T iota rho M _ rho1 M1 V Cn Pf Th Si N Nm);
      [| |exact OW|exact St].
    + intros E. subst x0. exact (Ut _ Nm).
    + intros E. subst x0. exact (Us _ Nm).
  - inversion H.
  - inversion H.
  - destruct H as [gh H]. inversion H.
  - cbn [exit_rule_s] in H. contradiction.
Qed.

(* ResourceProgram.program_step_has_edge: no run ends silently at a missing
   edge. *)
Theorem program_step_has_edge_s : program_wf_s -> imports_meet_s ->
  forall fc F n0 rho0 M0 n rho M nd e rho1 M1, In fc (pg_functions P) -> edges_wf P fc ->
  invariant_s fc F n0 rho0 M0 -> exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd ->
  step I (pstep I P imp_step (fc_program fc)) rho M (n_op nd) e rho1 M1 ->
  exists j ed, nth_error (n_edges nd) j = Some ed /\ e_kind ed = e.
Proof.
  intros Wf Imp fc F n0 rho0 M0 n rho M nd e rho1 M1 Hin Ew Inv X Hn St.
  apply (Ew n nd e Hn).
  destruct (program_prefix_sound_s Wf Imp fc F n0 rho0 M0 n rho M Hin Inv X) as [(np & Hnp & Ok & (iota & V & _) & SG) _].
  pose proof (Wf fc Hin) as (_ & _ & _ & _ & _ & _ & _ & Nodes).
  destruct (Nodes n nd np Hn Hnp) as (ow & outs & Nr & D & _).
  destruct Nr as [H _ _ _|H|H _|k t fresh Rs H _|H _].
  - apply (step_kind_required I P _ _ _ _ _ _ _ _ St). intros k args ptrs rs svs prs E. rewrite E in H. inversion H.
  - apply (step_kind_required I P _ _ _ _ _ _ _ _ St). intros k args ptrs rs svs prs E. rewrite E in H. inversion H.
  - apply (step_kind_required I P _ _ _ _ _ _ _ _ St). intros k args ptrs rs svs prs E. rewrite E in H. inversion H.
  - pose proof (program_callees_meet_s Wf Imp _ k t Rs) as Mt.
    destruct (call_rule_s_op _ _ _ _ _ _ _ _ _ H) as (args & ptrs & rs & svs & prs & Eop).
    destruct (call_kind_s I _ _ _ _ _ _ _ _ _ _ _ Mt H iota rho M F Ok V SG (D rho SG) e rho1 M1 St)
      as [->|(-> & oc & Eoc)]; rewrite Eop; cbn [kind_required].
    + left. reflexivity.
    + right. split; [reflexivity|]. exists t, oc. split; [exact Rs|exact Eoc].
  - destruct (exit_rule_s_op _ _ _ _ H) as [(ts & qs & E)|E]; rewrite E in St; inversion St.
Qed.

(* And from an entry state: every operation the body reaches at run time,
   from its runtime arguments only, is memory-defined. *)
Theorem entry_prefix_defined_s : program_wf_s -> imports_meet_s ->
  forall fc (vals gh : list (val Abs)) ps mem next iota F, In fc (pg_functions P) ->
  List.length vals = List.length (sm_logical (contract_of fc)) ->
  List.length gh = List.length (sm_ghosts (contract_of fc)) ->
  List.length ps = sm_pointers (contract_of fc) -> machine_ok (cmach ps mem next) ->
  valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  forall m rho M nd, exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) 0 vals (cmach ps mem next) m rho M ->
  nth_error (fn_nodes (fc_program fc)) m = Some nd ->
  defined I (pdef I P imp_defined imp_step (fc_program fc)) rho M (n_op nd).
Proof.
  intros Wf Imp fc vals gh ps mem next iota F Hin La Lg Lp Ok V SG.
  pose proof (function_meets_s (pdef I P imp_defined imp_step (fc_program fc)) (pstep I P imp_step (fc_program fc)) fc
                (fun _ => body_defined I (pdef I P imp_defined imp_step (fc_program fc))
                            (pstep I P imp_step (fc_program fc)) (fc_program fc))
                (fun _ => body_ends I (pstep I P imp_step (fc_program fc)) (fc_program fc)) 0
                (Wf fc Hin) (program_callees_s Wf Imp fc)
                (fun vals ps mem next D => D) (fun vals ps mem next e vs ps' mem' next' C => C)) as Mf.
  exact (proj1 (Mf vals gh ps mem next iota F La Lg Lp Ok V SG)).
Qed.

(* And the invariant along that run, at a valuation that agrees with the
   run's but at the ghosts. *)
Theorem entry_prefix_sound_s : program_wf_s -> imports_meet_s ->
  forall fc (vals gh : list (val Abs)) ps mem next iota F, In fc (pg_functions P) ->
  List.length vals = List.length (sm_logical (contract_of fc)) ->
  List.length gh = List.length (sm_ghosts (contract_of fc)) -> machine_ok (cmach ps mem next) ->
  valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  forall m rho M, exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) 0 vals (cmach ps mem next) m rho M ->
  exists rho_g, outside (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) rho rho_g /\
    invariant_s fc F m rho_g M /\ mem_keeps mem (mc_mem M) /\ frame_keeps F mem (mc_mem M).
Proof.
  intros Wf Imp fc vals gh ps mem next iota F Hin La Lg Ok V SG m rho M X.
  destruct (lift_exec_s (pstep I P imp_step (fc_program fc)) fc vals gh ps mem next (Wf fc Hin) La Lg m rho M X)
    as (rg & Xg & Og).
  destruct (body_sound_s (pdef I P imp_defined imp_step (fc_program fc)) (pstep I P imp_step (fc_program fc)) fc
              vals gh ps mem next iota F (Wf fc Hin) (program_callees_s Wf Imp fc) Ok V SG m rg M Xg)
    as [(np & Hnp & OkM & (iota' & _ & VM & CM) & SGM & _ & _ & Km & Fm) _].
  exists rg. split; [exact Og|]. split; [|split; [exact Km|exact Fm]].
  exists np. split; [exact Hnp|]. split; [exact OkM|]. split; [|exact SGM]. exists iota'. split; [exact VM|exact CM].
Qed.

End Program.
