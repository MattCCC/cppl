(* The checking procedure with the oracle from the logical evidence
   (docs/SPEC.md MEM-020, MEM-021, MEM-023; docs/TRUST.md TCB-RES-005).

   ResourceCheckProgram proves its conclusions for an oracle that answers true
   only for a proposition that holds at every valuation satisfying the context
   (oracle_sound). The answers from evidence are not such: a closure is about
   the values of the function's logical types
   (ResourceEvidenceOracle.typed_closure_not_total). This module proves the
   same conclusions from what evidence does give, for the executions whose
   variables have values of their types (ResourceTyped.exec_t):

     oracle_sound_typed           what is asked of the oracle: the proposition
                                  at the valuations of the using function's
                                  logical types that satisfy the context, for
                                  the evidence that function's proofs name;
     oracle_sound_is_typed        an oracle sound as ResourceCheckProgram asks
                                  is sound so;
     evidence_oracle_sound_typed  the oracle from the logical evidence is, in
                                  every model of the kernel's context, where
                                  each obligation is used by functions of one
                                  list of logical types (owners_exact);
     check_program_wf_t           a program the procedure accepts is well
                                  formed over the values of its types;
     checked_prefix_sound_typed,
     checked_entry_defined_typed,
     checked_entry_sound_typed,
     checked_read_fact_typed,
     checked_step_has_edge_typed  the conclusions of ResourceCheckProgram.

   These rest on check_program, the tests of ResourceCheckScope included, and
   not on its core alone: that an Assign's value is of its target's type, that
   an old value is saved in a variable of its type, that a call's arguments and
   results are of the summary's types and a return's of the contract's, that a
   Read is at the version its chunk is at, and that a precondition speaks of
   the parameters and ghosts are what keeps an execution in the types. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing Certificate Linear ReplayExecution Resource ResourceTerms ResourceModel
  ResourceValid ResourceStep ResourceRename ResourceJudgment ResourceUpdate ResourceCertificateCoverage
  ResourceComposition ResourceCall ResourceExit ResourceErasure ResourceContents ResourceProgram ResourceStored
  ResourceStoredRules ResourceStoredCall ResourceStoredProgram ResourceCheck ResourceCheckState ResourceCheckStored
  ResourceCheckCall ResourceCheckScope ResourceCheckProgram ResourceCheckImplied ResourceEvidenceOracle ResourceTyped
  ResourceTypedProgram.

Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* What is in scope mentions the scope's variables alone.                    *)

Lemma term_scope_mentions : forall n t x, term_in_scope n t = true -> term_mentions x t = true -> x < n.
Proof.
  intros n t.
  assert (Ops : forall ts x, Forall (fun u => forall y, term_in_scope n u = true -> term_mentions y u = true -> y < n) ts ->
             forallb (term_in_scope n) ts = true -> existsb (term_mentions x) ts = true -> x < n).
  { intros ts x F Sc Mx. apply existsb_exists in Mx as (u & Hu & Mu). rewrite forallb_forall in Sc.
    rewrite Forall_forall in F. exact (F u Hu x (Sc u Hu) Mu). }
  induction t using term_ind'; intros x Sc Mx; cbn [term_in_scope term_mentions] in Sc, Mx; try discriminate Mx.
  - apply Nat.eqb_eq in Mx. subst i. apply Nat.ltb_lt. exact Sc.
  - exact (Ops ts x H Sc Mx).
  - exact (Ops ts x H Sc Mx).
  - exact (IHt x Sc Mx).
  - apply andb_true_iff in Sc as [S1 S2]. apply orb_true_iff in Mx as [Mx|Mx]; [exact (IHt1 x S1 Mx)|exact (IHt2 x S2 Mx)].
  - exact (Ops tsf x H Sc Mx).
Qed.

Lemma prop_scope_mentions : forall Q n x, prop_in_scope n Q = true -> prop_mentions x Q = true -> x < n.
Proof.
  induction Q as [T a b|T Q IH|T Q IH|A IHA B IHB|A IHA B IHB|A IHA B IHB|]; intros n x Sc Mx;
    cbn [prop_in_scope prop_mentions] in Sc, Mx; try discriminate Mx;
    try (apply andb_true_iff in Sc as [S1 S2]; apply orb_true_iff in Mx as [Mx|Mx];
         [exact (IHA n x S1 Mx)|exact (IHB n x S2 Mx)]);
    try (pose proof (IH (S n) (S x) Sc Mx); lia).
  apply andb_true_iff in Sc as [S1 S2].
  apply orb_true_iff in Mx as [Mx|Mx]; [exact (term_scope_mentions n a x S1 Mx)|exact (term_scope_mentions n b x S2 Mx)].
Qed.

Lemma state_scope_mentions : forall sc R x, passes (state_tests sc R) = true ->
  state_mentions R x = true \/ holders_mention R x = true -> x < sc_logical sc.
Proof.
  intros sc R x H Mx. unfold passes, state_tests in H. cbn [forallb snd] in H. rewrite !andb_true_iff in H.
  destruct H as (Hc & _ & Hg & Hp & Hx & _ & Hs & _). rewrite forallb_forall in Hc, Hg, Hp, Hx, Hs.
  assert (Ct : forall c, chunk_in_scope sc c = true -> chunk_mentions x c = true -> x < sc_logical sc).
  { intros c E M. unfold chunk_in_scope, footprint_in_scope in E. rewrite !andb_true_iff in E.
    destruct E as [[[_ E1] E2] _]. unfold chunk_mentions in M. apply orb_true_iff in M as [M|M];
      [exact (term_scope_mentions _ _ x E1 M)|exact (term_scope_mentions _ _ x E2 M)]. }
  assert (Pt : forall f, prov_in_scope sc f = true -> prov_mentions x f = true -> x < sc_logical sc).
  { intros f E M. unfold prov_in_scope in E. rewrite !andb_true_iff in E. destruct E as [[[_ E1] E2] E3].
    unfold prov_mentions in M. rewrite !orb_true_iff in M. destruct M as [[M|M]|M];
      [exact (term_scope_mentions _ _ x E1 M)|exact (term_scope_mentions _ _ x E2 M)
      |exact (term_scope_mentions _ _ x E3 M)]. }
  assert (Xt : forall e, extent_in_scope sc e = true -> extent_mentions x e = true -> x < sc_logical sc).
  { intros e E M. unfold extent_in_scope in E. apply andb_true_iff in E as [_ E].
    exact (term_scope_mentions _ _ x E M). }
  destruct Mx as [Mx|Mx].
  - unfold state_mentions in Mx. rewrite !orb_true_iff in Mx. destruct Mx as [[[Mx|Mx]|Mx]|Mx];
      apply existsb_exists in Mx as (y & Hy & My).
    + exact (Ct y (Hc y Hy) My).
    + exact (Pt y (Hp y Hy) My).
    + exact (Xt y (Hx y Hy) My).
    + specialize (Hg y Hy). unfold guarded_in_scope in Hg. rewrite !andb_true_iff in Hg.
      destruct Hg as [[[[_ E1] E2] _] E3]. rewrite forallb_forall in E2, E3.
      unfold guarded_mentions in My. rewrite !orb_true_iff in My. destruct My as [[My|My]|My].
      * exact (Pt _ E1 My).
      * apply existsb_exists in My as (c & Hin & Mc). exact (Ct c (E2 c Hin) Mc).
      * apply existsb_exists in My as (e & Hin & Me). exact (Xt e (E3 e Hin) Me).
  - unfold holders_mention in Mx. apply existsb_exists in Mx as (s & Hin & Ms). specialize (Hs s Hin).
    unfold stored_in_scope in Hs. rewrite !andb_true_iff in Hs. exact (Ct _ (proj1 (proj1 (proj1 Hs))) Ms).
Qed.

(* ------------------------------------------------------------------------ *)
(* The tests of types.                                                       *)

Lemma starts_with_app : forall xs ys, starts_with xs ys = true -> exists zs, ys = xs ++ zs.
Proof.
  induction xs as [|x xs IH]; intros ys H; [exists ys; reflexivity|]. destruct ys as [|y ys]; [discriminate H|].
  cbn [starts_with] in H. apply andb_true_iff in H as [E H]. apply ty_eqb_eq in E. subst y.
  destruct (IH ys H) as [zs ->]. exists zs. reflexivity.
Qed.

Lemma both_ok : forall (A B : Type) (p : A -> B -> bool) (Q : A -> B -> Prop),
  (forall x y, p x y = true -> Q x y) -> forall xs ys, both p xs ys = true -> Forall2 Q xs ys.
Proof.
  intros A B p Q Ok. induction xs as [|x xs IH]; intros [|y ys] H; try discriminate H; constructor;
    cbn [both] in H; apply andb_true_iff in H as [H1 H2]; [exact (Ok x y H1)|exact (IH ys H2)].
Qed.

Lemma same_type_ok : forall tys x y, same_type tys x y = true -> x < List.length tys -> y < List.length tys ->
  same_typed tys x y.
Proof.
  intros tys x y H Lx Ly. unfold same_type in H.
  destruct (nth_error tys x) as [T|] eqn:Ex; [|apply nth_error_None in Ex; lia].
  destruct (nth_error tys y) as [U|] eqn:Ey; [|apply nth_error_None in Ey; lia].
  apply ty_eqb_eq in H. subst U. exists T. split; [exact Ex|exact Ey].
Qed.

(* A Read the procedure derives is through the chunk the certificate names,
   which is at the version the operation reads. *)
Lemma check_base_read : forall tbl tys np t sv p n v ow outs,
  check_base tbl tys np (ORead t sv p n v) = Some (ow, outs) ->
  reads_version (ns_resources (np_input np)) (np_chunk np) v = true ->
  read_held tbl (ns_resources (np_input np)) (ORead t sv p n v) ow.
Proof.
  intros tbl tys np t sv p n v ow outs H Rv. unfold check_base in H. split_if H B0. cbn [check_rule] in H.
  destruct (access (ns_resources (np_input np)) (np_chunk np) p) as [[[k f] c]|] eqn:Ac; [|discriminate H].
  split_if H B. injection H as <- _. rewrite !andb_true_iff in B. destruct B as [[[[[[_ Bi] _] _] _] Bt] Bs].
  destruct (access_ok _ _ _ _ _ _ Ac) as [Pf Th].
  assert (Ek : np_chunk np = Some k).
  { unfold access, access_g in Ac. destruct (find_prov (ns_resources (np_input np)) p); [|discriminate Ac].
    destruct (np_chunk np) as [k0|]; [|discriminate Ac].
    destruct (through_b (ns_resources (np_input np)) k0 _ true); [|discriminate Ac]. injection Ac as <- _ _. reflexivity. }
  exists k, f, c. split; [exact Pf|]. split; [exact Th|]. split; [exact (is_initialized_ok _ Bi)|].
  split; [|split; [exact (unnamed_b_unnamed _ _ Bt)|split; [exact (unnamed_b_unnamed _ _ Bs)|reflexivity]]].
  unfold reads_version in Rv. rewrite Ek, (proj1 Th) in Rv. apply Nat.eqb_eq. exact Rv.
Qed.

(* ------------------------------------------------------------------------ *)
(* The oracle.                                                               *)

(* An answer for evidence that the proofs of a function of the program name
   gives the proposition at the valuations of that function's logical types
   that satisfy the context. *)
Definition oracle_sound_typed {Abs : Type} (I : interp Abs) (P : program) (oracle : nat -> list prop -> prop -> bool)
    : Prop :=
  forall fc n G Q, In fc (pg_functions P) -> In n (evidence_uses fc) -> oracle n G Q = true ->
  forall rho, of_types I (fn_logical (fc_program fc)) rho -> sat I rho G -> holds Abs I rho Q.

Theorem oracle_sound_is_typed : forall (Abs : Type) (I : interp Abs) P oracle,
  oracle_sound I oracle -> oracle_sound_typed I P oracle.
Proof. intros Abs I P oracle Ok fc n G Q _ _ H rho _. exact (Ok n G Q H rho). Qed.

Theorem evidence_oracle_sound_typed : forall (C : context) (M : model C) os P, owners_exact (pg_functions P) = true ->
  oracle_sound_typed (m_interp C M) P (evidence_oracle (replay_execution_check C) os (evidence_owner (pg_functions P))).
Proof.
  intros C M os P Ex fc n G Q Hfc Hn H. exact (evidence_uses_typed C M os _ fc n G Q Ex Hfc Hn H).
Qed.

Lemma discharge_named : forall n ds, In (FromEvidence n) ds -> In n (discharge_ids ds).
Proof. intros n ds H. unfold discharge_ids. apply in_flat_map. exists (FromEvidence n). split; [exact H|left; reflexivity]. Qed.

Section Checked.
Context {Abs : Type} (I : interp Abs) (sig : nat -> option (list ty * ty)) (oracle : nat -> list prop -> prop -> bool)
  (P : program).
Hypothesis Oracle_ok : oracle_sound_typed I P oracle.
Hypothesis Accepted : check_program sig oracle P = true.

Lemma node_answers : forall fc np rho, In fc (pg_functions P) -> In np (fc_nodes fc) -> vars_typed I fc rho ->
  answers_at I oracle rho (np_discharges np).
Proof.
  intros fc np rho Hfc Hnp T n G Q Hin H SG. refine (Oracle_ok fc n G Q Hfc _ H rho T SG).
  unfold evidence_uses. apply in_or_app. left. apply in_flat_map. exists np.
  split; [exact Hnp|exact (discharge_named n _ Hin)].
Qed.

Lemma edge_answers : forall fc ep rho, In fc (pg_functions P) -> In ep (fc_edges fc) -> vars_typed I fc rho ->
  answers_at I oracle rho (ep_discharges ep).
Proof.
  intros fc ep rho Hfc Hep T n G Q Hin H SG. refine (Oracle_ok fc n G Q Hfc _ H rho T SG).
  unfold evidence_uses. apply in_or_app. right. apply in_flat_map. exists ep.
  split; [exact Hep|exact (discharge_named n _ Hin)].
Qed.

(* The tests of a node of the program, with what its derivation is. *)
Lemma node_facts : forall fc n nd np ow outs, In fc (pg_functions P) ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
  check_node P fc (n_op nd) np = Some (ow, outs) ->
  op_typed sig (fc_program fc) (n_op nd) /\
  node_rule_t I sig P fc (ns_context (np_input np)) (ns_resources (np_input np)) (n_op nd) ow outs /\
  read_held (fn_contents (fc_program fc)) (ns_resources (np_input np)) (n_op nd) ow.
Proof.
  intros fc n nd np ow outs Hfc Hn Hnp Ec.
  pose proof (checked_tests sig oracle P fc Accepted Hfc) as T. unfold certificate_tests in T.
  rewrite !passes_app, !andb_true_iff in T. destruct T as (_ & Tn & _).
  specialize (passes_flat_map _ _ _ (nd, np) Tn (in_combine_at _ _ _ _ _ _ _ Hn Hnp)) as Tp. cbn [fst snd] in Tp.
  clear Tn. unfold proof_tests in Tp. rewrite !passes_app, !andb_true_iff in Tp. destruct Tp as (Tn & _ & Tp).
  unfold node_tests in Tn. rewrite !passes_app, !andb_true_iff in Tn. destruct Tn as (_ & Tw & To).
  unfold passes in Tw. cbn [forallb snd] in Tw. rewrite !andb_true_iff in Tw. destruct Tw as (_ & _ & _ & Tw & _).
  rewrite forallb_forall in Tw.
  assert (Lt : forall x, In x (op_writes (n_op nd)) -> x < List.length (fn_logical (fc_program fc)))
    by (intros x Hx; apply Nat.ltb_lt; exact (Tw x Hx)). clear Tw.
  pose proof (check_node_sound I P fc _ _ _ _ Ec) as Ns.
  assert (Ty : forall u U, typed sig (fn_logical (fc_program fc)) u U = true ->
                 type_of sig (fn_logical (fc_program fc)) u = Some U) by (intros u U; exact (teq_true _ _)).
  destruct (n_op nd) as [t v s|c|p|res r st f d m s mn|res p m s est v|t sv p nl v|t p v|p m v|p m v|p f d|res p m s
                        |res p i|res p o m s|res src|res|k args ptrs rs svs prs|granted boundary|ts qs| | |Q
                        |p lf src v|t p lf r v] eqn:Op;
    try (split; [exact Logic.I|split; [apply NTOther; [exact (fun C => C)|exact Ns]|exact Logic.I]]).
  - unfold passes in To. cbn [op_tests forallb snd] in To. rewrite !andb_true_iff in To. destruct To as (Tv & Ts & _).
    split; [|split; [apply NTOther; [exact (fun C => C)|exact Ns]|exact Logic.I]].
    split; [exact (same_type_ok _ t s Ts (Lt t (or_introl eq_refl)) (Lt s (or_intror (or_introl eq_refl))))|].
    destruct (nth_error (fn_logical (fc_program fc)) t) as [U|] eqn:Et; [|discriminate Tv].
    exists U. split; [first [reflexivity|exact Et]|exact (Ty v U Tv)].
  - unfold passes in To. cbn [op_tests forallb snd] in To. rewrite !andb_true_iff in To. destruct To as (Tv & Ts & _).
    split; [exact (same_type_ok _ t sv Ts (Lt t (or_introl eq_refl)) (Lt sv (or_intror (or_introl eq_refl))))|].
    split; [apply NTOther; [exact (fun C => C)|exact Ns]|].
    exact (check_base_read _ _ np t sv p nl v ow outs Ec Tv).
  - split; [exact Logic.I|]. split; [|exact Logic.I]. cbn [check_node] in Ec.
    destruct (resolve P (fc_program fc) k) as [t|] eqn:Rs; [|discriminate Ec].
    destruct (check_call_given _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ec) as (ins & Ei & Rule & Fr).
    rewrite Ei in Tp. unfold call_tests, passes in Tp. cbn [forallb snd] in Tp. rewrite !andb_true_iff in Tp.
    destruct Tp as (Ta & Tg & _ & _ & _ & _ & _ & _ & Tr & Ts & _).
    apply (NTCall _ _ _ _ _ _ _ _ _ k t (in_fresh ins) (in_logical ins) Rs Rule Fr).
    split; [exact (both_ok _ _ _ _ Ty _ _ Ta)|]. split; [exact (both_ok _ _ _ _ Ty _ _ Tg)|].
    split; [exact (both_ok _ _ _ _ (fun r U => teq_true _ _) _ _ Tr)|].
    intros x y Hin. rewrite forallb_forall in Ts.
    refine (same_type_ok _ x y (Ts (x, y) Hin) (Lt x _) (Lt y _)); cbn [op_writes]; apply in_or_app.
    + left. exact (in_combine_l _ _ _ _ Hin).
    + right. exact (in_combine_r _ _ _ _ Hin).
  - split; [|split; [apply NTOther; [exact (fun C => C)|exact Ns]|exact Logic.I]].
    unfold return_tests in Tp. rewrite passes_app, andb_true_iff in Tp. destruct Tp as [_ Tp].
    unfold passes in Tp. cbn [forallb snd] in Tp. rewrite !andb_true_iff in Tp.
    exact (both_ok _ _ _ _ Ty _ _ (proj1 Tp)).
Qed.

(* THE THEOREM: a program the procedure accepts, its discharges by evidence
   answered by an oracle sound at the values of the types, is well formed over
   these values. *)
Theorem check_program_wf_t : program_wf_t I sig P.
Proof.
  intros fc Hfc. pose proof (check_program_core sig oracle P Accepted) as Core. unfold check_core in Core.
  apply andb_true_iff in Core as [_ Core]. rewrite forallb_forall in Core. specialize (Core fc Hfc).
  pose proof (checked_tests sig oracle P fc Accepted Hfc) as T. unfold certificate_tests in T.
  rewrite !passes_app, !andb_true_iff in T. destruct T as (Tf & _). unfold function_tests in Tf.
  rewrite !passes_app, !andb_true_iff in Tf. destruct Tf as (Ts & Tp & _).
  split; [exact (check_function_shape oracle P fc Core)|]. split; [|split].
  - unfold passes in Tp. cbn [forallb snd] in Tp. rewrite !andb_true_iff in Tp. destruct Tp as (Tp & _).
    destruct (starts_with_app _ _ Tp) as [rest E]. exists rest. rewrite E, <- app_assoc. reflexivity.
  - unfold summary_tests in Ts. rewrite !passes_app, !andb_true_iff in Ts. destruct Ts as (_ & Sp & Pp & _).
    unfold summary_state_tests in Sp. rewrite passes_app, andb_true_iff in Sp. destruct Sp as [Sp _].
    unfold passes in Pp. cbn [forallb snd] in Pp. rewrite !andb_true_iff in Pp. destruct Pp as (Pp & _).
    intros x [Mx|[Mx|Mx]].
    + exact (state_scope_mentions _ _ x Sp (or_introl Mx)).
    + exact (state_scope_mentions _ _ x Sp (or_intror Mx)).
    + unfold context_mentions in Mx. apply existsb_exists in Mx as (Q & HQ & MQ). rewrite forallb_forall in Pp.
      exact (prop_scope_mentions Q _ x (Pp Q HQ) MQ).
  - intros n nd np Hn Hnp.
    destruct (check_function_nodes oracle P fc Core n nd np Hn Hnp) as (ow & outs & Ec & D & Edges).
    destruct (node_facts fc n nd np ow outs Hfc Hn Hnp Ec) as (Ot & Nr & Rh). split; [exact Ot|]. exists ow, outs.
    split; [exact Nr|]. split; [exact Rh|]. split.
    + intros rho Tr SG. apply owed_props_all.
      exact (discharges_at I oracle rho _ _ _ (node_answers fc np rho Hfc (nth_error_In _ _ Hnp) Tr) D SG).
    + intros j ed Hj. destruct (Edges j ed Hj) as (s & Es & Eps). exists s. split; [exact Es|].
      intros ep Hep En Ej rho Tr.
      exact (check_edge_body_at I oracle fc ep s (e_target ed) rho (Eps ep Hep En Ej) (edge_answers fc ep rho Hfc Hep Tr)).
Qed.

End Checked.

(* ------------------------------------------------------------------------ *)
(* The conclusions, from the procedure's acceptance.                         *)

Section Conclusions.
Context {Abs : Type} (I : interp Abs) (P : program).
Context (imp_defined : summary -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (imp_step : summary -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                    edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* What each conclusion rests on, all of it in its statement: the program the
   procedure accepted; an interpretation that respects the signatures the
   certificate's terms are typed over (ResourceTyped.model_respects); the
   oracle's soundness at values of the types; the imported and asserted
   summaries at values of theirs (imports_meet_t); and of the execution that it
   starts at values of the types and that its Reads give values of the types
   where ResourceTyped does not prove it (exec_t).

   ResourceCheckProgram.checked_prefix_sound from a typed valuation: every
   valuation the execution reaches is typed. *)
Theorem checked_prefix_sound_typed : forall sig oracle, respects I sig -> oracle_sound_typed I P oracle ->
  check_program sig oracle P = true -> imports_meet_t I P imp_defined imp_step ->
  forall fc F n0 rho0 M0 n rho M, In fc (pg_functions P) -> vars_typed I fc rho0 -> invariant_s I fc F n0 rho0 M0 ->
  exec_t I (pstep_t I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  vars_typed I fc rho /\ invariant_s I fc F n rho M /\ frame_keeps F (mc_mem M0) (mc_mem M) /\
  forall nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
    defined I (pdef_t I P imp_defined imp_step (fc_program fc)) rho M (n_op nd).
Proof.
  intros sig oracle Re Ok H Imp.
  exact (program_prefix_sound_t I sig P imp_defined imp_step Re (check_program_wf_t I sig oracle P Ok H) Imp).
Qed.

(* checked_entry_defined: from the arguments and any typed values of the other
   variables. *)
Theorem checked_entry_defined_typed : forall sig oracle, respects I sig -> oracle_sound_typed I P oracle ->
  check_program sig oracle P = true -> imports_meet_t I P imp_defined imp_step ->
  forall fc (vals gh ls : list (val Abs)) ps mem next iota F, In fc (pg_functions P) ->
  of_types I (sm_logical (contract_of fc)) vals -> of_types I (sm_ghosts (contract_of fc)) gh ->
  of_types I (other_types (fc_program fc)) ls -> machine_ok (cmach ps mem next) ->
  valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  forall m rho M nd,
  exec_t I (pstep_t I P imp_step (fc_program fc)) (fc_program fc) 0 (vals ++ ls) (cmach ps mem next) m rho M ->
  nth_error (fn_nodes (fc_program fc)) m = Some nd ->
  defined I (pdef_t I P imp_defined imp_step (fc_program fc)) rho M (n_op nd).
Proof.
  intros sig oracle Re Ok H Imp.
  exact (entry_prefix_defined_t I sig P imp_defined imp_step Re (check_program_wf_t I sig oracle P Ok H) Imp).
Qed.

(* checked_entry_sound. *)
Theorem checked_entry_sound_typed : forall sig oracle, respects I sig -> oracle_sound_typed I P oracle ->
  check_program sig oracle P = true -> imports_meet_t I P imp_defined imp_step ->
  forall fc (vals gh ls : list (val Abs)) ps mem next iota F, In fc (pg_functions P) ->
  of_types I (sm_logical (contract_of fc)) vals -> of_types I (sm_ghosts (contract_of fc)) gh ->
  of_types I (other_types (fc_program fc)) ls -> machine_ok (cmach ps mem next) ->
  valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  forall m rho M,
  exec_t I (pstep_t I P imp_step (fc_program fc)) (fc_program fc) 0 (vals ++ ls) (cmach ps mem next) m rho M ->
  exists rho_g, outside (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) rho rho_g /\
    vars_typed I fc rho_g /\ invariant_s I fc F m rho_g M /\ mem_keeps mem (mc_mem M) /\
    frame_keeps F mem (mc_mem M).
Proof.
  intros sig oracle Re Ok H Imp.
  exact (entry_prefix_sound_t I sig P imp_defined imp_step Re (check_program_wf_t I sig oracle P Ok H) Imp).
Qed.

(* checked_read_fact, with the version the Read names. *)
Theorem checked_read_fact_typed : forall sig oracle, respects I sig -> oracle_sound_typed I P oracle ->
  check_program sig oracle P = true -> imports_meet_t I P imp_defined imp_step ->
  forall fc F n0 rho0 M0 n rho M nd np t sv p nl v rho1 M1, In fc (pg_functions P) ->
  vars_typed I fc rho0 -> invariant_s I fc F n0 rho0 M0 ->
  exec_t I (pstep_t I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
  n_op nd = ORead t sv p nl v -> step I (pstep_t I P imp_step (fc_program fc)) rho M (n_op nd) ENormal rho1 M1 ->
  exists kc f c, prov_for (ns_resources (np_input np)) p f /\ through (ns_resources (np_input np)) kc f true c /\
    ch_version c = v /\
    forall x0 T, contents_of (fn_contents (fc_program fc)) (ch_version c) = Some x0 -> nl = 1 ->
      holds Abs I rho1 (PEq T (Var t) (Var x0)).
Proof.
  intros sig oracle Re Ok H Imp.
  exact (program_read_fact_t I sig P imp_defined imp_step Re (check_program_wf_t I sig oracle P Ok H) Imp).
Qed.

(* checked_step_has_edge. *)
Theorem checked_step_has_edge_typed : forall sig oracle, respects I sig -> oracle_sound_typed I P oracle ->
  check_program sig oracle P = true -> imports_meet_t I P imp_defined imp_step ->
  forall fc F n0 rho0 M0 n rho M nd e rho1 M1, In fc (pg_functions P) ->
  vars_typed I fc rho0 -> invariant_s I fc F n0 rho0 M0 ->
  exec_t I (pstep_t I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd ->
  step I (pstep_t I P imp_step (fc_program fc)) rho M (n_op nd) e rho1 M1 ->
  exists j ed, nth_error (n_edges nd) j = Some ed /\ e_kind ed = e.
Proof.
  intros sig oracle Re Ok H Imp fc F n0 rho0 M0 n rho M nd e rho1 M1 Hfc.
  exact (program_step_has_edge_t I sig P imp_defined imp_step Re (check_program_wf_t I sig oracle P Ok H) Imp
           fc F n0 rho0 M0 n rho M nd e rho1 M1 Hfc (check_program_edges sig oracle P fc H Hfc)).
Qed.

End Conclusions.
