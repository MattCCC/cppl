(* A checked function meets its own summary over values of its variables' types
   (docs/SPEC.md MEM-019, MEM-020, MEM-023; docs/TRUST.md TCB-RES-005).

   The theorems of ResourceStoredProgram ask that what a certificate owes
   follows from its contexts at every valuation. Evidence gives it at the
   valuations of the function's logical types only. Here the same conclusions
   follow from that, for the executions of ResourceTyped.exec_t:

   - function_wf_t: a certificate well formed in the program, what each node
     and edge owes asked at the typed valuations alone, the terms and the
     variables of each operation of the types the checker tests;
   - body_ends_t, body_defined_t, cstep_t, cdef_t, pstep_t, pdef_t: the
     behaviour of a body as a callee, as in ResourceProgram, but that it starts
     at its arguments followed by any values of the types of its other
     variables, and runs by exec_t;
   - meets_t: ResourceStoredCall.meets_s for arguments and ghosts of the
     summary's types, with results of the summary's types;
   - imports_meet_t: the trust assumption on imported and asserted summaries.
     It asks for less than imports_meet_s where the arguments are not of their
     types, and for more where they are: results of the summary's types
     (imports_meet_s_typed);
   - step_typed: PRESERVATION. A step of a well-formed node from a typed
     valuation where the node's input is valid ends in a typed valuation: an
     Assign by the kernel's typing, a Call by what the callee meets, a Read by
     ResourceTyped.read_step_typed; no other operation writes a logical
     variable;
   - program_callees_meet_t, program_prefix_sound_t, program_read_fact_t,
     program_step_has_edge_t, entry_prefix_defined_t, entry_prefix_sound_t: the
     theorems of ResourceStoredProgram for these executions, with the valuation
     an execution reaches typed.

   The start gives a value to every variable of the function. In a model where
   a type of one of them has no value there is no typed start, and the
   statements speak of no execution of that function there. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename ResourceJudgment ResourceUpdate ResourceCertificateCoverage ResourceComposition
  ResourceInstance ResourceCall ResourceExit ResourceErasure ResourceContents ResourceProgram ResourceStored
  ResourceStoredRules ResourceStoredCall ResourceStoredProgram ResourceTyped.

Local Open Scope nat_scope.

(* The version a Read names is the version of the chunk its rule reads through
   (ResourceCheckScope.reads_version; ResourceProgram.rule_read_inv). *)
Definition read_held (tbl : list (version * lvar)) (R : rstate) (op : operation) (ow : list (option prop)) : Prop :=
  match op with
  | ORead t sv p n v =>
      exists kc f c, prov_for R p f /\ through R kc f true c /\ ch_state c = Initialized /\ ch_version c = v /\
        unnamed tbl t /\ unnamed tbl sv /\ ow = owe_access c f n
  | _ => True
  end.

(* The types of the variables a body is given no argument for: its ghosts and
   its locals. *)
Definition other_types (g : function) : list ty := skipn (List.length (sm_logical (fn_contract g))) (fn_logical g).

Section Program.
Context {Abs : Type} (I : interp Abs) (sig : nat -> option (list ty * ty)) (P : program).
Context (imp_defined : summary -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (imp_step : summary -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                    edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* A valuation of the function's logical types. *)
Definition vars_typed (fc : function_certificate) (rho : list (val Abs)) : Prop :=
  of_types I (fn_logical (fc_program fc)) rho.

(* ------------------------------------------------------------------------ *)
(* A function certificate well formed over the values of its types.          *)

(* ResourceStoredProgram.node_rule_s, a call with its ghost arguments and the
   types of what it passes and receives. *)
Inductive node_rule_t (fc : function_certificate) (G : list prop) (R : rstate) (op : operation)
    (ow : list (option prop)) (outs : list (edge_kind * node_state)) : Prop :=
| NTOther : ~ is_call op -> node_rule_s I P fc G R op ow outs -> node_rule_t fc G R op ow outs
| NTCall : forall k t fresh gh, resolve P (fc_program fc) k = Some t ->
    call_rule_g (fn_contents (fc_program fc)) fresh k (target_summary t) gh G R op ow outs ->
    (forall r, In r fresh -> sm_regions (contract_of fc) <= r) ->
    call_typed sig (fn_logical (fc_program fc)) (target_summary t) gh op -> node_rule_t fc G R op ow outs.

(* It is that rule. *)
Lemma node_rule_t_s : forall fc G R op ow outs, node_rule_t fc G R op ow outs -> node_rule_s I P fc G R op ow outs.
Proof.
  intros fc G R op ow outs [_ H|k t fresh gh Rs H Fr _]; [exact H|].
  exact (NSCall I P fc G R op ow outs k t fresh Rs (ex_intro _ gh H) Fr).
Qed.

(* ResourceStoredProgram.function_wf_s with what is owed asked of the typed
   valuations alone; and what the typing of the certificate gives: the
   parameters and the ghosts are the function's first variables, the
   precondition speaks of these alone, and each operation is typed. *)
Definition function_wf_t (fc : function_certificate) : Prop :=
  function_shape fc /\
  (exists rest, fn_logical (fc_program fc) = sm_logical (contract_of fc) ++ sm_ghosts (contract_of fc) ++ rest) /\
  (forall x, state_mentions (sm_pre (contract_of fc)) x = true \/ holders_mention (sm_pre (contract_of fc)) x = true \/
     context_mentions (sm_preconditions (contract_of fc)) x = true -> x < sm_params (contract_of fc)) /\
  forall n nd np, nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
    op_typed sig (fc_program fc) (n_op nd) /\
    exists ow outs,
      node_rule_t fc (ns_context (np_input np)) (ns_resources (np_input np)) (n_op nd) ow outs /\
      read_held (fn_contents (fc_program fc)) (ns_resources (np_input np)) (n_op nd) ow /\
      (forall rho, vars_typed fc rho -> sat I rho (ns_context (np_input np)) -> owed_all I rho ow) /\
      forall j ed, nth_error (n_edges nd) j = Some ed ->
        exists s, out_for outs (e_kind ed) = Some s /\
          forall ep, In ep (fc_edges fc) -> ep_node ep = n -> ep_edge ep = j ->
            forall rho, vars_typed fc rho -> edge_sound_at I fc ep s (e_target ed) rho.

Definition program_wf_t : Prop := forall fc, In fc (pg_functions P) -> function_wf_t fc.

(* ------------------------------------------------------------------------ *)
(* The behaviour of a body as a callee, from typed starts.                   *)

Definition body_ends_t
    (cs : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
          edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop)
    (g : function) (vals : list (val Abs)) (ps : list pval) (mem : nat -> option allocation) (next : nat)
    (e : edge_kind) (vs : list (val Abs)) (ps' : list pval) (mem' : nat -> option allocation) (next' : nat) : Prop :=
  exists ls m rho M nd, of_types I (other_types g) ls /\ exec_t I cs g 0 (vals ++ ls) (cmach ps mem next) m rho M /\
    nth_error (fn_nodes g) m = Some nd /\ exit_result I rho M (n_op nd) e vs ps' mem' next'.

Definition body_defined_t
    (cd : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop)
    (cs : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
          edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop)
    (g : function) (vals : list (val Abs)) (ps : list pval) (mem : nat -> option allocation) (next : nat) : Prop :=
  forall ls m rho M nd, of_types I (other_types g) ls -> exec_t I cs g 0 (vals ++ ls) (cmach ps mem next) m rho M ->
    nth_error (fn_nodes g) m = Some nd -> defined I cd rho M (n_op nd).

Fixpoint cstep_t (n : nat) (f : function) (k : nat) (vals : list (val Abs)) (ps : list pval)
    (mem : nat -> option allocation) (next : nat) (e : edge_kind) (vs : list (val Abs)) (ps' : list pval)
    (mem' : nat -> option allocation) (next' : nat) {struct n} : Prop :=
  match n with
  | O => False
  | S n' =>
      match resolve P f k with
      | Some (TFunction fc) => body_ends_t (cstep_t n' (fc_program fc)) (fc_program fc) vals ps mem next e vs ps' mem' next'
      | Some (TImport sm) => imp_step sm vals ps mem next e vs ps' mem' next'
      | None => False
      end
  end.

Fixpoint cdef_t (n : nat) (f : function) (k : nat) (vals : list (val Abs)) (ps : list pval)
    (mem : nat -> option allocation) (next : nat) {struct n} : Prop :=
  match n with
  | O => True
  | S n' =>
      match resolve P f k with
      | Some (TFunction fc) =>
          body_defined_t (cdef_t n' (fc_program fc)) (cstep_t n' (fc_program fc)) (fc_program fc) vals ps mem next
      | Some (TImport sm) => imp_defined sm vals ps mem next
      | None => False
      end
  end.

Definition pstep_t (f : function) (k : nat) (vals : list (val Abs)) (ps : list pval) (mem : nat -> option allocation)
    (next : nat) (e : edge_kind) (vs : list (val Abs)) (ps' : list pval) (mem' : nat -> option allocation)
    (next' : nat) : Prop :=
  exists n, cstep_t n f k vals ps mem next e vs ps' mem' next'.

Definition pdef_t (f : function) (k : nat) (vals : list (val Abs)) (ps : list pval) (mem : nat -> option allocation)
    (next : nat) : Prop :=
  forall n, cdef_t n f k vals ps mem next.

(* ------------------------------------------------------------------------ *)
(* One body, for any behaviour of its callees that meets their summaries at  *)
(* values of their types.                                                    *)

Section Body.
Context (cd : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (cs : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
              edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

Definition meets_t (k : nat) (sm : summary) : Prop :=
  forall vals gh ps mem next iota F,
    of_types I (sm_logical sm) vals -> of_types I (sm_ghosts sm) gh ->
    List.length ps = sm_pointers sm -> machine_ok (cmach ps mem next) ->
    valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre sm) F ->
    sat I (vals ++ gh) (sm_preconditions sm) ->
    cd k vals ps mem next /\
    forall e vs ps' mem' next', cs k vals ps mem next e vs ps' mem' next' ->
      leaves_s I sm vals gh ps mem iota F e vs ps' mem' next' /\
      (e = ENormal -> of_types I (sm_logical_results sm) vs).

Definition callees_meet_t (fc : function_certificate) : Prop :=
  forall k t, resolve P (fc_program fc) k = Some t -> meets_t k (target_summary t).

Context (Re : respects I sig).

(* Such a callee meets its summary at the arguments a typed call passes. *)
Lemma meets_t_callee_at : forall k sm tys gh op rho, meets_t k sm -> of_types I tys rho ->
  call_typed sig tys sm gh op -> callee_at I cd cs k sm gh op rho.
Proof.
  intros k sm tys gh op rho Mt T Ty M args ptrs rs svs prs E iota F Lp Ok V SG. subst op.
  destruct Ty as (Ta & Tg & _ & _).
  destruct (Mt _ _ _ _ _ iota F (of_types_map I sig tys rho args _ Re T Ta) (of_types_map I sig tys rho gh _ Re T Tg)
              Lp Ok V SG) as [D N].
  split; [exact D|]. intros e vs ps' mem' next' C. exact (proj1 (N e vs ps' mem' next' C)).
Qed.

(* What a well-formed node gives at every typed valuation. *)
Lemma node_sound_t : forall fc n nd np, function_wf_t fc -> callees_meet_t fc ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
  node_sound_over I cd cs (vars_typed fc) fc n nd np.
Proof.
  intros fc n nd np (_ & _ & _ & Nodes) Mt Hn Hnp.
  destruct (Nodes n nd np Hn Hnp) as (_ & ow & outs & Nr & _ & D & Edges). exists ow, outs. split; [|exact Edges].
  intros rho T. split; [|exact (D rho T)]. destruct Nr as [Nc H|k t fresh gh Rs H Fr Ty].
  - exact (proj1 (rule_sound_s_iff_at I cd cs _ _ _ _ _ _ _)
             (node_rule_sound_if I P cd cs fc _ _ _ ow outs (fun C => False_ind _ (Nc C)) H) rho).
  - apply (sound_at_mono I cd cs _ (fun r => ~ In r fresh)).
    + intros r Lt Hin. cbv beta in Lt. pose proof (Fr r Hin). lia.
    + exact (call_sound_at I cd cs _ fresh k _ gh _ _ _ ow outs rho
               (meets_t_callee_at k _ _ gh _ rho (Mt k t Rs) T Ty) H).
Qed.

(* PRESERVATION: from a typed valuation where the node's input is valid, a step
   whose Read is typed ends in a typed valuation. *)
Theorem step_typed : forall fc n nd np iota rho M F e rho1 M1, function_wf_t fc -> callees_meet_t fc ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
  vars_typed fc rho -> machine_ok M -> valid_s I iota rho M (ns_resources (np_input np)) F ->
  contents_ok I (fn_contents (fc_program fc)) iota rho M (ns_resources (np_input np)) ->
  sat I rho (ns_context (np_input np)) ->
  step I cs rho M (n_op nd) e rho1 M1 ->
  read_typed I (fn_contents (fc_program fc)) (fn_logical (fc_program fc)) (n_op nd) rho1 -> vars_typed fc rho1.
Proof.
  intros fc n nd np iota rho M F e rho1 M1 Wf Mt Hn Hnp T Ok V Cn SG St Rt.
  pose proof (node_defined I cd cs (vars_typed fc) fc n nd np iota rho M F (node_sound_t fc n nd np Wf Mt Hn Hnp) T Ok V
                Cn SG) as Def.
  destruct Wf as (_ & _ & _ & Nodes). destruct (Nodes n nd np Hn Hnp) as (Ot & ow & outs & Nr & Rh & D & _).
  pose proof (D rho T SG) as OW. clear Nodes D.
  destruct (n_op nd) as [t v s|c|p|res r st f d m s mn|res p m s est v|t sv p nl v|t p v|p m v|p m v|p f d|res p m s
                        |res p i|res p o m s|res src|res|k args ptrs rs svs prs|granted boundary|ts qs| | |Q
                        |p lf src v|t p lf r v] eqn:Op;
    try (rewrite (step_rho_same I cs _ _ _ _ _ _ St eq_refl); exact T).
  - destruct Ot as [(T1 & Nt & Ns) (T2 & Nt' & Tv)]. rewrite Nt in Nt'. injection Nt' as <-.
    inversion St; subst.
    exact (of_types_rebind I _ rho t s T1 _ T Nt Ns (of_types_eval I sig _ rho v T1 Re T Tv)).
  - destruct Rh as (kc & f & c & Pf & Th & Si & Ev & Ut & Us & Eo). destruct V as (cs0 & ts0 & _ & V).
    rewrite Eo in OW.
    exact (read_step_typed I cs _ _ _ t sv p nl v kc f c iota rho M _ e rho1 M1 T Ot V Cn Pf Th Si Ev Ut Us OW Def St Rt).
  - destruct Nr as [Nc _|k' t fresh gh Rs H _ Ty]; [contradiction (Nc Logic.I)|].
    destruct (proj2 (call_rule_g_shape _ _ _ _ _ _ _ _ _ _ H) _ _ _ _ _ _ eq_refl) as (-> & _ & Lp).
    destruct (callee_entered I _ _ _ _ _ _ _ _ _ _ H iota rho M F V OW _ _ _ _ _ eq_refl) as (iota' & F' & VC & Sp).
    destruct Ty as (Ta & Tg & Tr & Ts).
    destruct (step_call_inv I cs rho M k' args ptrs rs svs prs e rho1 M1 St) as (vs & ps' & mem' & next' & Cs & End).
    destruct (Mt k' t Rs _ _ (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M) iota' F'
                (of_types_map I sig _ rho args _ Re T Ta) (of_types_map I sig _ rho gh _ Re T Tg)
                ltac:(rewrite length_map; exact Lp) Ok VC Sp) as [_ N].
    pose proof (of_types_save_all I _ rs svs rho T Ts) as Sv.
    destruct End as [(-> & _ & _ & -> & _)|(_ & -> & _)]; [|exact Sv].
    exact (of_types_assign_all I _ rs _ Tr vs _ Sv (proj2 (N _ vs ps' mem' next' Cs) eq_refl)).
Qed.

(* Every prefix of a body from a typed valuation in the invariant of the entry
   keeps both. *)
Lemma body_prefix_t : forall fc vals gh ps mem iota F n r0 M0 m rho M, function_wf_t fc -> callees_meet_t fc ->
  exec_t I cs (fc_program fc) n r0 M0 m rho M -> vars_typed fc r0 -> binv_s I fc vals gh ps mem iota F n r0 M0 ->
  vars_typed fc rho /\ binv_s I fc vals gh ps mem iota F m rho M.
Proof.
  intros fc vals gh ps mem iota F n r0 M0 m rho M Wf Mt X.
  induction X as [n rho M|n rho M nd j ed rho1 M1 n2 rho2 M2 Hn Hj St Sn Rt X IH]; intros T Inv; [split; assumption|].
  pose proof Inv as (np & Hnp & Ok & (iota' & _ & V & Cn) & SG & _).
  pose proof (step_typed fc n nd np iota' rho M F _ rho1 M1 Wf Mt Hn Hnp T Ok V Cn SG St Rt) as T1.
  apply IH; [exact T1|].
  exact (binv_s_step_over I cd cs (vars_typed fc) fc vals gh ps mem iota F n rho M nd j ed rho1 M1 (proj1 Wf)
           (fun np' Hnp' => node_sound_t fc n nd np' Wf Mt Hn Hnp') T T1 Inv Hn Hj St Sn).
Qed.

(* ------------------------------------------------------------------------ *)
(* A run from the arguments.                                                 *)

Lemma types_split : forall Ts Us vs, of_types I (Ts ++ Us) vs ->
  exists vs1 vs2, vs = vs1 ++ vs2 /\ of_types I Ts vs1 /\ of_types I Us vs2.
Proof.
  intros Ts Us vs H. apply Forall2_app_inv_l in H as (vs1 & vs2 & H1 & H2 & E). exists vs1, vs2.
  split; [exact E|split; [exact H1|exact H2]].
Qed.

Lemma types_length : forall Ts vs, of_types I Ts vs -> List.length vs = List.length Ts.
Proof. intros Ts vs H. symmetry. exact (Forall2_length H). Qed.

(* A run from the arguments vals and typed values ls of the other variables is
   one from vals, any typed ghosts gh and the same locals: the runs agree but
   at the ghosts. *)
Lemma lift_exec_t : forall fc vals gh ls ps mem next m rho M, function_wf_t fc ->
  of_types I (sm_logical (contract_of fc)) vals -> of_types I (sm_ghosts (contract_of fc)) gh ->
  of_types I (other_types (fc_program fc)) ls ->
  exec_t I cs (fc_program fc) 0 (vals ++ ls) (cmach ps mem next) m rho M ->
  exists ll rho_g, vars_typed fc (vals ++ gh ++ ll) /\
    exec_t I cs (fc_program fc) 0 (vals ++ gh ++ ll) (cmach ps mem next) m rho_g M /\
    outside (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) rho rho_g.
Proof.
  intros fc vals gh ls ps mem next m rho M ((_ & _ & _ & _ & _ & Nm & Rt) & (rest & El) & _) Tv Tg Tl X.
  pose proof (types_length _ _ Tv) as Lv. pose proof (types_length _ _ Tg) as Lg.
  assert (Eo : other_types (fc_program fc) = sm_ghosts (contract_of fc) ++ rest).
  { unfold other_types. rewrite El. change (fn_contract (fc_program fc)) with (contract_of fc).
    rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  rewrite Eo in Tl. destruct (types_split _ _ _ Tl) as (lg & ll & -> & T1 & T2).
  pose proof (types_length _ _ T1) as Ll.
  assert (Out0 : outside (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc))
                   (vals ++ lg ++ ll) (vals ++ gh ++ ll)).
  { intros i Hi. unfold sm_params in Hi. destruct Hi as [Hi|Hi].
    - rewrite !app_nth1 by lia. reflexivity.
    - rewrite !app_nth2 by lia. rewrite Ll, Lg. reflexivity. }
  assert (Gr : forall n nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
            op_ghost_free (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) (n_op nd) /\
            forall x, In x (op_writes (n_op nd)) -> sm_params (contract_of fc) <= x).
  { intros n nd Hn. destruct (Rt n nd Hn) as [[Wl _] Gf]. split; [exact Gf|exact Wl]. }
  destruct (exec_t_outside I cs (fc_program fc) _ _ 0 _ _ m rho M Gr (fun w c H => or_intror (Nm w c H)) X _ Out0)
    as (rg & Xg & Og).
  exists ll, rg. split; [|split; [exact Xg|exact Og]].
  unfold vars_typed, of_types. rewrite El. apply Forall2_app; [exact Tv|]. apply Forall2_app; [exact Tg|exact T2].
Qed.

(* Such a run, from a state where the precondition holds at the ghosts gh:
   every node it reaches satisfies the invariant, at a typed valuation that
   agrees with the run's but at the ghosts, and its operation is
   memory-defined. *)
Lemma entry_run_t : forall fc vals gh ls ps mem next iota F m rho M, function_wf_t fc -> callees_meet_t fc ->
  of_types I (sm_logical (contract_of fc)) vals -> of_types I (sm_ghosts (contract_of fc)) gh ->
  machine_ok (cmach ps mem next) -> valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) -> of_types I (other_types (fc_program fc)) ls ->
  exec_t I cs (fc_program fc) 0 (vals ++ ls) (cmach ps mem next) m rho M ->
  exists rho_g, outside (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) rho rho_g /\
    vars_typed fc rho_g /\ binv_s I fc vals gh ps mem iota F m rho_g M /\
    forall nd, nth_error (fn_nodes (fc_program fc)) m = Some nd -> defined I cd rho M (n_op nd).
Proof.
  intros fc vals gh ls ps mem next iota F m rho M Wf Mt Tv Tg Ok V SG Tl X.
  destruct (lift_exec_t fc vals gh ls ps mem next m rho M Wf Tv Tg Tl X) as (ll & rg & T0 & Xg & Og).
  pose proof Wf as (Sh & _ & Sc & _).
  assert (Pa : forall i, i < sm_params (contract_of fc) -> nth i (vals ++ gh ++ ll) dflt = nth i (vals ++ gh) dflt).
  { intros i Hi. rewrite app_assoc. apply app_nth1. rewrite length_app, (types_length _ _ Tv), (types_length _ _ Tg).
    exact Hi. }
  assert (Inv0 : binv_s I fc vals gh ps mem iota F 0 (vals ++ gh ++ ll) (cmach ps mem next)).
  { apply binv_s_entry; [exact Sh|exact Pa|exact Ok| |].
    - refine (valid_s_mentions I iota (vals ++ gh) _ _ _ F _ V). intros x Mx. apply Pa. apply Sc.
      destruct Mx as [Mx|Mx]; [left; exact Mx|right; left; exact Mx].
    - refine (sat_mentions I (vals ++ gh) _ _ _ SG). intros x Mx. apply Pa. apply Sc. right. right. exact Mx. }
  destruct (body_prefix_t fc vals gh ps mem iota F 0 _ _ m rg M Wf Mt Xg T0 Inv0) as [Trg Inv].
  exists rg. split; [exact Og|]. split; [exact Trg|]. split; [exact Inv|]. intros nd Hn.
  destruct Sh as (_ & _ & _ & _ & _ & _ & Rt).
  refine (defined_outside I cd _ _ rg rho M (n_op nd) (outside_sym _ _ _ _ Og) (proj2 (Rt m nd Hn)) _).
  exact (binv_s_defined I cd cs (vars_typed fc) fc vals gh ps mem iota F m rg M nd
           (fun np Hnp => node_sound_t fc m nd np Wf Mt Hn Hnp) Trg Inv).
Qed.

(* MEM-019 for one checked function (ResourceStoredProgram.function_meets_s). *)
Theorem function_meets_t : forall fc
    (cd' : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop)
    (cs' : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
           edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop) k vals gh ps mem next
    iota F, function_wf_t fc -> callees_meet_t fc ->
  (body_defined_t cd cs (fc_program fc) vals ps mem next -> cd' k vals ps mem next) ->
  (forall e vs ps' mem' next', cs' k vals ps mem next e vs ps' mem' next' ->
     body_ends_t cs (fc_program fc) vals ps mem next e vs ps' mem' next') ->
  of_types I (sm_logical (contract_of fc)) vals -> of_types I (sm_ghosts (contract_of fc)) gh ->
  List.length ps = sm_pointers (contract_of fc) -> machine_ok (cmach ps mem next) ->
  valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  cd' k vals ps mem next /\
  forall e vs ps' mem' next', cs' k vals ps mem next e vs ps' mem' next' ->
    leaves_s I (contract_of fc) vals gh ps mem iota F e vs ps' mem' next' /\
    (e = ENormal -> of_types I (sm_logical_results (contract_of fc)) vs).
Proof.
  intros fc cd' cs' k vals gh ps mem next iota F Wf Mt Hd Hs Tv Tg Lp Ok V SG. split.
  - apply Hd. intros ls m rho M nd Tl X Hn.
    destruct (entry_run_t fc vals gh ls ps mem next iota F m rho M Wf Mt Tv Tg Ok V SG Tl X) as (rg & _ & _ & _ & D).
    exact (D nd Hn).
  - intros e vs ps' mem' next' Cs. apply Hs in Cs as (ls & m & rho & M & nd & Tl & X & Hn & Res).
    destruct (entry_run_t fc vals gh ls ps mem next iota F m rho M Wf Mt Tv Tg Ok V SG Tl X)
      as (rg & Og & Trg & Inv & _).
    pose proof Wf as (Sh & _ & _ & Nodes). pose proof Sh as (_ & _ & _ & _ & _ & _ & Rt).
    pose proof (exit_result_outside I _ _ rho rg M (n_op nd) e vs ps' mem' next' Og (proj2 (Rt m nd Hn)) Res) as Resg.
    split.
    + refine (binv_s_exit I fc vals gh ps mem iota F m rg M nd e vs ps' mem' next' Sh (types_length _ _ Tv)
                (types_length _ _ Tg) Lp _ Inv Resg).
      intros np Hnp. destruct (Nodes m nd np Hn Hnp) as (_ & ow & outs & Nr & _ & D & _). exists ow.
      split; [exact (node_exit_s I P fc _ _ _ _ _ _ _ _ _ _ _ _ (node_rule_t_s fc _ _ _ _ _ Nr) Resg)|exact (D rg Trg)].
    + intros ->. destruct Inv as (np & Hnp & _). destruct (Nodes m nd np Hn Hnp) as (Ot & _).
      destruct (n_op nd); cbn [exit_result] in Resg; try contradiction Resg.
      * destruct Resg as (_ & -> & _). exact (of_types_map I sig _ rg _ _ Re Trg Ot).
      * destruct Resg as (E & _). discriminate E.
Qed.

(* ------------------------------------------------------------------------ *)
(* Any prefix, from a typed valuation in the certificate's invariant.        *)

Theorem prefix_sound_t : forall fc F n0 rho0 M0 n rho M, function_wf_t fc -> callees_meet_t fc ->
  vars_typed fc rho0 -> invariant_s I fc F n0 rho0 M0 -> exec_t I cs (fc_program fc) n0 rho0 M0 n rho M ->
  vars_typed fc rho /\ invariant_s I fc F n rho M /\ frame_keeps F (mc_mem M0) (mc_mem M) /\
  forall nd, nth_error (fn_nodes (fc_program fc)) n = Some nd -> defined I cd rho M (n_op nd).
Proof.
  intros fc F n0 rho0 M0 n rho M Wf Mt T0 Inv0 X.
  induction X as [n rho M|n rho M nd j ed rho1 M1 n2 rho2 M2 Hn Hj St Sn Rt X IH].
  - split; [exact T0|]. split; [exact Inv0|]. split; [apply frame_keeps_refl|]. intros nd Hn.
    exact (invariant_s_defined I cd cs (vars_typed fc) fc F n rho M nd
             (fun np Hnp => node_sound_t fc n nd np Wf Mt Hn Hnp) T0 Inv0).
  - pose proof Inv0 as (np & Hnp & Ok & (iota & V & Cn) & SG).
    pose proof (step_typed fc n nd np iota rho M F _ rho1 M1 Wf Mt Hn Hnp T0 Ok V Cn SG St Rt) as T1.
    destruct (invariant_s_step_over I cd cs (vars_typed fc) fc F n rho M nd j ed rho1 M1 (proj1 (proj1 Wf))
                (fun np' Hnp' => node_sound_t fc n nd np' Wf Mt Hn Hnp') T0 T1 Inv0 Hn Hj St Sn) as [Inv1 Fk].
    destruct (IH T1 Inv1) as (T2 & Inv2 & Fk2 & D2). split; [exact T2|]. split; [exact Inv2|]. split; [|exact D2].
    exact (frame_keeps_trans F _ _ _ Fk Fk2).
Qed.

End Body.

(* ------------------------------------------------------------------------ *)
(* The trust assumption on imported and asserted summaries.                  *)

Definition imports_meet_t : Prop :=
  forall sm, In sm (pg_imports P) -> meets_t (fun _ => imp_defined sm) (fun _ => imp_step sm) 0 sm.

(* The assumption of ResourceStoredProgram gives it where an import returns
   results of its summary's types to a caller that passes arguments of them. *)
Theorem imports_meet_s_typed : imports_meet_s I P imp_defined imp_step ->
  (forall sm vals ps mem next vs ps' mem' next', In sm (pg_imports P) -> of_types I (sm_logical sm) vals ->
     imp_step sm vals ps mem next ENormal vs ps' mem' next' -> of_types I (sm_logical_results sm) vs) ->
  imports_meet_t.
Proof.
  intros Imp Res sm Hin vals gh ps mem next iota F Tv Tg Lp Ok V SG.
  destruct (Imp sm Hin vals gh ps mem next iota F (types_length _ _ Tv) (types_length _ _ Tg) Lp Ok V SG) as [D N].
  split; [exact D|]. intros e vs ps' mem' next' C. split; [exact (N e vs ps' mem' next' C)|].
  intros ->. exact (Res sm vals ps mem next vs ps' mem' next' Hin Tv C).
Qed.

(* ------------------------------------------------------------------------ *)
(* Every depth, then the program.                                            *)

Context (Re : respects I sig).

Definition level_meets_t (n : nat) : Prop :=
  forall f k t, resolve P f k = Some t -> meets_t (cdef_t n f) (cstep_t n f) k (target_summary t).

Lemma level_zero_t : level_meets_t 0.
Proof.
  intros f k t _ vals gh ps mem next iota F _ _ _ _ _ _. split; [exact Logic.I|].
  intros e vs ps' mem' next' C. simpl in C. destruct C.
Qed.

Lemma level_succ_t : program_wf_t -> imports_meet_t -> forall n, level_meets_t n -> level_meets_t (S n).
Proof.
  intros Wf Imp n Lv f k t Rs vals gh ps mem next iota F. destruct (resolve_in P f k t Rs) as [Inf Ini].
  destruct t as [fc|sm].
  - apply (function_meets_t (cdef_t n (fc_program fc)) (cstep_t n (fc_program fc)) Re fc (cdef_t (S n) f)
             (cstep_t (S n) f) k vals gh ps mem next iota F).
    + exact (Wf fc (Inf fc eq_refl)).
    + intros k' t' Rs'. exact (Lv (fc_program fc) k' t' Rs').
    + intros D. cbn [cdef_t]. rewrite Rs. exact D.
    + intros e vs ps' mem' next' C. cbn [cstep_t] in C. rewrite Rs in C. exact C.
  - intros Tv Tg Lp Ok V SG.
    destruct (Imp sm (Ini sm eq_refl) vals gh ps mem next iota F Tv Tg Lp Ok V SG) as [D S0]. split.
    + cbn [cdef_t]. rewrite Rs. exact D.
    + intros e vs ps' mem' next' C. cbn [cstep_t] in C. rewrite Rs in C. exact (S0 e vs ps' mem' next' C).
Qed.

Lemma all_levels_t : program_wf_t -> imports_meet_t -> forall n, level_meets_t n.
Proof. intros Wf Imp n. induction n as [|n IH]; [exact level_zero_t|exact (level_succ_t Wf Imp n IH)]. Qed.

(* Every callee, by the program's behaviour, meets the summary it resolves to
   at values of its types, recursion included. *)
Theorem program_callees_meet_t : program_wf_t -> imports_meet_t ->
  forall f k t, resolve P f k = Some t -> meets_t (pdef_t f) (pstep_t f) k (target_summary t).
Proof.
  intros Wf Imp f k t Rs vals gh ps mem next iota F Tv Tg Lp Ok V SG. split.
  - intros n. exact (proj1 (all_levels_t Wf Imp n f k t Rs vals gh ps mem next iota F Tv Tg Lp Ok V SG)).
  - intros e vs ps' mem' next' (n & C).
    exact (proj2 (all_levels_t Wf Imp n f k t Rs vals gh ps mem next iota F Tv Tg Lp Ok V SG) e vs ps' mem' next' C).
Qed.

Lemma program_callees_t : program_wf_t -> imports_meet_t ->
  forall fc, callees_meet_t (pdef_t (fc_program fc)) (pstep_t (fc_program fc)) fc.
Proof. intros Wf Imp fc k t Rs. exact (program_callees_meet_t Wf Imp _ k t Rs). Qed.

(* ResourceStoredProgram.program_prefix_sound_s from a typed valuation: every
   valuation the execution reaches is typed. *)
Theorem program_prefix_sound_t : program_wf_t -> imports_meet_t ->
  forall fc F n0 rho0 M0 n rho M, In fc (pg_functions P) -> vars_typed fc rho0 -> invariant_s I fc F n0 rho0 M0 ->
  exec_t I (pstep_t (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  vars_typed fc rho /\ invariant_s I fc F n rho M /\ frame_keeps F (mc_mem M0) (mc_mem M) /\
  forall nd, nth_error (fn_nodes (fc_program fc)) n = Some nd -> defined I (pdef_t (fc_program fc)) rho M (n_op nd).
Proof.
  intros Wf Imp fc F n0 rho0 M0 n rho M Hin T0 Inv X.
  exact (prefix_sound_t _ _ Re fc F n0 rho0 M0 n rho M (Wf fc Hin) (program_callees_t Wf Imp fc) T0 Inv X).
Qed.

(* ResourceStoredProgram.program_read_fact_s; the chunk read through is at the
   version the operation names. *)
Theorem program_read_fact_t : program_wf_t -> imports_meet_t ->
  forall fc F n0 rho0 M0 n rho M nd np t sv p nl v rho1 M1, In fc (pg_functions P) ->
  vars_typed fc rho0 -> invariant_s I fc F n0 rho0 M0 ->
  exec_t I (pstep_t (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
  n_op nd = ORead t sv p nl v -> step I (pstep_t (fc_program fc)) rho M (n_op nd) ENormal rho1 M1 ->
  exists kc f c, prov_for (ns_resources (np_input np)) p f /\ through (ns_resources (np_input np)) kc f true c /\
    ch_version c = v /\
    forall x0 T, contents_of (fn_contents (fc_program fc)) (ch_version c) = Some x0 -> nl = 1 ->
      holds Abs I rho1 (PEq T (Var t) (Var x0)).
Proof.
  intros Wf Imp fc F n0 rho0 M0 n rho M nd np t sv p nl v rho1 M1 Hin T0 Inv X Hn Hnp Op St.
  destruct (program_prefix_sound_t Wf Imp fc F n0 rho0 M0 n rho M Hin T0 Inv X)
    as (T1 & (np' & Hnp' & _ & (iota & V & Cn) & SG) & _).
  rewrite Hnp in Hnp'. injection Hnp' as <-. destruct V as (cs & ts & _ & V).
  destruct (Wf fc Hin) as (_ & _ & _ & Nodes).
  destruct (Nodes n nd np Hn Hnp) as (_ & ow & outs & _ & Rh & D & _).
  pose proof (D rho T1 SG) as OW. rewrite Op in Rh, St. destruct Rh as (kc & f & c & Pf & Th & Si & Ev & Ut & Us & Eo).
  exists kc, f, c. split; [exact Pf|]. split; [exact Th|]. split; [exact Ev|]. intros x0 T Nm N. rewrite Eo in OW.
  apply (read_contents_at I (pstep_t (fc_program fc)) (fn_contents (fc_program fc)) (ns_resources (np_input np))
           t sv p nl v kc f c x0 T iota rho M _ rho1 M1 V Cn Pf Th Si N Nm); [| |exact OW|exact St].
  - intros E. subst x0. exact (Ut _ Nm).
  - intros E. subst x0. exact (Us _ Nm).
Qed.

(* ResourceStoredProgram.program_step_has_edge_s. *)
Theorem program_step_has_edge_t : program_wf_t -> imports_meet_t ->
  forall fc F n0 rho0 M0 n rho M nd e rho1 M1, In fc (pg_functions P) -> edges_wf P fc ->
  vars_typed fc rho0 -> invariant_s I fc F n0 rho0 M0 ->
  exec_t I (pstep_t (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> step I (pstep_t (fc_program fc)) rho M (n_op nd) e rho1 M1 ->
  exists j ed, nth_error (n_edges nd) j = Some ed /\ e_kind ed = e.
Proof.
  intros Wf Imp fc F n0 rho0 M0 n rho M nd e rho1 M1 Hin Ew T0 Inv X Hn St.
  apply (Ew n nd e Hn).
  destruct (program_prefix_sound_t Wf Imp fc F n0 rho0 M0 n rho M Hin T0 Inv X)
    as (T1 & (np & Hnp & Ok & (iota & V & _) & SG) & _).
  destruct (Wf fc Hin) as (_ & _ & _ & Nodes).
  destruct (Nodes n nd np Hn Hnp) as (_ & ow & outs & Nr & _ & D & _).
  destruct Nr as [Nc _|k t fresh gh Rs H _ Ty].
  - apply (step_kind_required I P _ _ _ _ _ _ _ _ St). intros k args ptrs rs svs prs E. apply Nc. rewrite E.
    exact Logic.I.
  - destruct (call_kind_at I _ _ _ _ _ _ gh _ _ _ _ _ rho
                (meets_t_callee_at _ _ Re k _ _ gh _ rho (program_callees_meet_t Wf Imp _ k t Rs) T1 Ty) H
                iota M F Ok V (D rho T1 SG) e rho1 M1 St) as [->|(-> & oc & Eoc)];
      destruct (call_rule_s_op _ _ _ _ _ _ _ _ _ (ex_intro _ gh H)) as (args & ptrs & rs & svs & prs & Eop);
      rewrite Eop; cbn [kind_required].
    + left. reflexivity.
    + right. split; [reflexivity|]. exists t, oc. split; [exact Rs|exact Eoc].
Qed.

(* ResourceStoredProgram.entry_prefix_defined_s and entry_prefix_sound_s: from
   the arguments, of their types, and any typed values of the other variables,
   where the precondition holds at some ghosts of their types. *)
Theorem entry_prefix_defined_t : program_wf_t -> imports_meet_t ->
  forall fc (vals gh ls : list (val Abs)) ps mem next iota F, In fc (pg_functions P) ->
  of_types I (sm_logical (contract_of fc)) vals -> of_types I (sm_ghosts (contract_of fc)) gh ->
  of_types I (other_types (fc_program fc)) ls -> machine_ok (cmach ps mem next) ->
  valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  forall m rho M nd,
  exec_t I (pstep_t (fc_program fc)) (fc_program fc) 0 (vals ++ ls) (cmach ps mem next) m rho M ->
  nth_error (fn_nodes (fc_program fc)) m = Some nd -> defined I (pdef_t (fc_program fc)) rho M (n_op nd).
Proof.
  intros Wf Imp fc vals gh ls ps mem next iota F Hin Tv Tg Tl Ok V SG m rho M nd X Hn.
  destruct (entry_run_t _ _ Re fc vals gh ls ps mem next iota F m rho M (Wf fc Hin) (program_callees_t Wf Imp fc)
              Tv Tg Ok V SG Tl X) as (rg & _ & _ & _ & D).
  exact (D nd Hn).
Qed.

Theorem entry_prefix_sound_t : program_wf_t -> imports_meet_t ->
  forall fc (vals gh ls : list (val Abs)) ps mem next iota F, In fc (pg_functions P) ->
  of_types I (sm_logical (contract_of fc)) vals -> of_types I (sm_ghosts (contract_of fc)) gh ->
  of_types I (other_types (fc_program fc)) ls -> machine_ok (cmach ps mem next) ->
  valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  forall m rho M,
  exec_t I (pstep_t (fc_program fc)) (fc_program fc) 0 (vals ++ ls) (cmach ps mem next) m rho M ->
  exists rho_g, outside (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) rho rho_g /\
    vars_typed fc rho_g /\ invariant_s I fc F m rho_g M /\ mem_keeps mem (mc_mem M) /\ frame_keeps F mem (mc_mem M).
Proof.
  intros Wf Imp fc vals gh ls ps mem next iota F Hin Tv Tg Tl Ok V SG m rho M X.
  destruct (entry_run_t _ _ Re fc vals gh ls ps mem next iota F m rho M (Wf fc Hin) (program_callees_t Wf Imp fc)
              Tv Tg Ok V SG Tl X) as (rg & Og & Tr & (np & Hnp & OkM & (iota' & _ & VM & CM) & SGM & _ & _ & Km & Fm) & _).
  exists rg. split; [exact Og|]. split; [exact Tr|]. split; [|split; [exact Km|exact Fm]].
  exists np. split; [exact Hnp|]. split; [exact OkM|]. split; [|exact SGM]. exists iota'. split; [exact VM|exact CM].
Qed.

End Program.
