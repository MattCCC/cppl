(* The checking procedure of a function certificate and of a program
   (docs/SPEC.md MEM-016 to MEM-022, MEM-070, MEM-071; resource/src/check.cpp
   check_function, check_edge, discharge), and THE THEOREM: a program the
   procedure accepts is well formed (ResourceStoredProgram.program_wf_s), so
   every finite prefix of its execution is memory-defined
   (program_prefix_sound_s) and a read of one leaf at a named version returns
   the value of the variable naming it (program_read_fact_s).

   The procedure computes each node's derivation from the certificate
   (check_rule, check_stored_rule, check_call, check_exit), checks that the
   node's discharges discharge what the derivation owes, that every edge of
   the node has an outcome, and for every edge proof that the ghost steps
   apply to the outcome of the edge's kind (check_ghosts_s) and arrive at the
   target's input (same linear resources, stored leaves included, the
   target's facts known, its context either in the arrived context or
   discharged: check_steps.cpp arrive).
   Then the contract's shape, the entry (check.cpp: the first node's input
   from the contract), the contents table (check_contents.cpp
   name_contents), what each node writes (renames, assignable) and that no
   operation the run executes mentions a ghost (check_erasure.cpp), and the
   certificate's structural coverage (ResourceCertificateCoverage), and that
   every node has an edge of each kind its operation's transitions take
   (check_edges), so that every transition of a checked program is along an
   edge (checked_step_has_edge).

   That is check_core, on which alone every theorem below rests.
   check_program asks besides it the C++ checker's tests of scopes, types and
   freshness (ResourceCheckScope, scope_tests), so that it refuses what the
   C++ checker refuses. No theorem below needs them; the conclusions over
   values of the variables' types (ResourceCheckTyped) rest on those of
   types.

   A state may hold stored leaves (MEM-070, MEM-071). They are compared as
   the C++ compares them (check_state.cpp same_linear) at the entry, on
   arrival and at the exits, and consumed exactly at a call's hand-over; what
   each owns is part of what a state means (ResourceStored.valid_s). Of a
   program that stores no pointer the conclusions hold as they did over
   ResourceValid.valid_in (ResourceCheckUnstored).

   Discharges are not checked here: a discharge by evidence is put to an
   oracle, as check.cpp `discharge` puts it to the kernel's evidence
   status. The theorem holds for any oracle that answers true only for
   propositions true at every valuation satisfying the context
   (oracle_sound). The kernel's evidence is about the values of the variables'
   types only and gives no such oracle
   (ResourceEvidenceOracle.typed_closure_not_total); for it the conclusions
   are ResourceCheckTyped's. One trust assumption remains besides the oracle:
   imported or asserted summaries (ResourceStoredProgram.imports_meet_s;
   ImportedSummary and AssertedSummary in the C++ verdict).

   One thing the C++ checker accepts is refused here, so that no theorem
   below rests on what cannot be established: an Assume (check_node). The C++
   accepts one with the assumption TrustedBoundary and a conditional verdict.
   Its rule is sound only for a boundary that keeps
   (ResourceLocalSound.boundary_keeps), which no boundary granting storage
   does; a hypothesis that every boundary keeps was false for those programs
   and is gone from every statement. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceRename ResourceJudgment ResourceGhostSound ResourceLocalSound ResourceCertificateCoverage
  ResourceComposition ResourceInstance ResourceCall ResourceExit ResourceErasure ResourceContents
  ResourceContentsSound ResourceHandOver ResourceProgram ResourceStored ResourceStoredRules ResourceStoredCall
  ResourceStoredProgram ResourceCheck ResourceCheckState ResourceCheckGhost ResourceCheckStored ResourceCheckCall
  ResourceCheckScope.

Local Open Scope nat_scope.

Ltac split_if H B := lazymatch type of H with (if ?b then _ else _) = _ => destruct b eqn:B; [|discriminate H] end.

(* ------------------------------------------------------------------------ *)
(* A node's derivation (check.cpp check_function: derive).                   *)

(* An operation of the base calculus: its rule, where it leaves the stored
   leaves alone. *)
Definition check_base (tbl : list (version * lvar)) (tys : list ty) (np : node_proof) (op : operation)
    : option (list (option prop) * list (edge_kind * node_state)) :=
  if stored_apart_b (ns_resources (np_input np)) op
  then check_rule tbl tys (ns_context (np_input np)) (ns_resources (np_input np)) (np_chunk np) op
  else None.

Definition check_node (P : program) (fc : function_certificate) (op : operation) (np : node_proof)
    : option (list (option prop) * list (edge_kind * node_state)) :=
  let f := fc_program fc in
  let G := ns_context (np_input np) in
  let R := ns_resources (np_input np) in
  match op with
  | OCall k _ _ _ _ _ =>
      match resolve P f k with
      | Some t => check_call (fn_contents f) (sm_regions (contract_of fc)) (target_summary t) G R
                    (np_instantiation np) op
      | None => None
      end
  | OReturn _ _ | OUnwind =>
      match check_exit (contract_of fc) R (np_instantiation np) op with
      | Some ow => Some (ow, [])
      | None => None
      end
  | OAcquire _ r _ _ _ _ _ _ =>
      if sm_regions (contract_of fc) <=? r then check_base (fn_contents f) (fn_logical f) np op else None
  | OStore _ _ _ _ => check_stored_rule (fn_contents f) G R (np_chunk np) op
  (* A closed leaf that may own storage opens it in the operation's region,
     which is never the contract's; the region of another read is not used
     (check_stored.cpp open_owned). *)
  | OReadStored _ _ _ r _ =>
      if negb (opens_storage R (np_chunk np)) || (sm_regions (contract_of fc) <=? r)
      then check_stored_rule (fn_contents f) G R (np_chunk np) op else None
  (* A trusted boundary is never evidence (MEM-022). The rule of an Assume
     is sound only for a boundary that keeps (ResourceLocalSound.boundary_keeps),
     and no boundary keeps a grant of storage: where the state before it is
     empty, the machine with no allocation and the empty frame are valid and
     no interpretation of regions makes a granted chunk valid in them. So the
     procedure refuses every Assume, as the strict policy refuses the
     conditional verdict the C++ gives one (TrustedBoundary). *)
  | OAssume _ _ => None
  | _ => check_base (fn_contents f) (fn_logical f) np op
  end.

Section Node.
Context {Abs : Type} (I : interp Abs).

Lemma check_base_sound : forall P fc tys op np ow outs,
  check_base (fn_contents (fc_program fc)) tys np op = Some (ow, outs) ->
  (forall granted boundary, op <> OAssume granted boundary) ->
  (forall res r st f d n s mn, op = OAcquire res r st f d n s mn -> sm_regions (contract_of fc) <= r) ->
  node_rule_s I P fc (ns_context (np_input np)) (ns_resources (np_input np)) op ow outs.
Proof.
  intros P fc tys op np ow outs H Na Aq. unfold check_base in H. split_if H B.
  apply NSBase.
  - exact (check_rule_sound _ _ _ _ _ _ _ _ H).
  - exact (stored_apart_b_ok _ _ B).
  - intros granted boundary E. contradiction (Na granted boundary E).
  - exact Aq.
Qed.

Lemma check_stored_sound : forall P fc op np ow outs,
  check_stored_rule (fn_contents (fc_program fc)) (ns_context (np_input np)) (ns_resources (np_input np))
    (np_chunk np) op = Some (ow, outs) ->
  (forall t p lf r v, op = OReadStored t p lf r v -> opens_storage (ns_resources (np_input np)) (np_chunk np) = true ->
     sm_regions (contract_of fc) <= r) ->
  node_rule_s I P fc (ns_context (np_input np)) (ns_resources (np_input np)) op ow outs.
Proof.
  intros P fc op np ow outs H Rg. destruct (check_stored_rule_cases _ _ _ _ _ _ _ H) as [S|[S Op]].
  - exact (NSStored I P fc _ _ op ow outs S).
  - apply NSOwned; [exact S|]. intros t p lf r v E. exact (Rg t p lf r v E Op).
Qed.

Theorem check_node_sound : forall P fc op np ow outs, check_node P fc op np = Some (ow, outs) ->
  node_rule_s I P fc (ns_context (np_input np)) (ns_resources (np_input np)) op ow outs.
Proof.
  intros P fc op np ow outs H. unfold check_node in H.
  destruct op; cbv beta iota zeta in H; try discriminate H;
    try solve [exact (check_base_sound P fc _ _ _ _ _ H ltac:(discriminate) ltac:(discriminate))].
  - split_if H B. apply (check_base_sound P fc _ _ _ _ _ H); [discriminate|].
    intros res' r' st' f' d' n' s' mn' E. injection E as <- <- <- <- <- <- <- <-. apply Nat.leb_le. exact B.
  - lazymatch type of H with context [resolve ?P' ?f' ?k] =>
      destruct (resolve P' f' k) as [t|] eqn:Rs; [|discriminate H];
      destruct (check_call_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (fresh & Hc & Fr);
      exact (NSCall I P fc _ _ _ _ _ k t fresh Rs Hc Fr)
    end.
  - lazymatch type of H with context [check_exit ?a ?b ?c ?d] =>
      destruct (check_exit a b c d) as [ow'|] eqn:E; [|discriminate H]
    end.
    injection H as <- <-. exact (NSExit I P fc _ _ _ _ _ (check_exit_sound _ _ _ _ _ E) eq_refl).
  - lazymatch type of H with context [check_exit ?a ?b ?c ?d] =>
      destruct (check_exit a b c d) as [ow'|] eqn:E; [|discriminate H]
    end.
    injection H as <- <-. exact (NSExit I P fc _ _ _ _ _ (check_exit_sound _ _ _ _ _ E) eq_refl).
  - apply (check_stored_sound P fc _ _ _ _ H). intros t' p' lf' r' v' E. discriminate E.
  - split_if H B. apply (check_stored_sound P fc _ _ _ _ H). intros t' p' lf' r' v' E Op.
    injection E as <- <- <- <- <-. rewrite Op in B. apply Nat.leb_le. exact B.
Qed.

End Node.

(* ------------------------------------------------------------------------ *)
(* Discharges (check.cpp discharge).                                         *)

(* The propositions a derivation owes (a None is met by the spelling). *)
Definition owed_props (ow : list (option prop)) : list prop :=
  flat_map (fun o => match o with Some P => [P] | None => [] end) ow.

(* FromContext i: the context's i-th proposition is the one owed; FromEvidence
   n: the oracle answers for evidence n, the context and the proposition. *)
Definition discharge_ok (oracle : nat -> list prop -> prop -> bool) (G : list prop) (d : discharge) (P : prop)
    : bool :=
  match d with
  | FromContext i => match nth_error G i with Some Q => prop_eqb Q P | None => false end
  | FromEvidence n => oracle n G P
  end.

Fixpoint discharges_ok (oracle : nat -> list prop -> prop -> bool) (G : list prop) (ds : list discharge)
    (Ps : list prop) : bool :=
  match ds, Ps with
  | [], [] => true
  | d :: ds', P :: Ps' => discharge_ok oracle G d P && discharges_ok oracle G ds' Ps'
  | _, _ => false
  end.

(* What arrival at a target owes: the target's context not in the arrived
   context (check_steps.cpp arrive). *)
Definition arrive_owed (Gs Gt : list prop) : list prop := filter (fun Q => negb (existsb (prop_eqb Q) Gs)) Gt.

(* The oracle's soundness: true only for a proposition that holds at every
   valuation satisfying the context. *)
Definition oracle_sound {Abs : Type} (I : interp Abs) (oracle : nat -> list prop -> prop -> bool) : Prop :=
  forall n G P, oracle n G P = true -> forall rho, sat I rho G -> holds Abs I rho P.

(* The oracle's answers that the discharges ds take hold at one valuation. *)
Definition answers_at {Abs : Type} (I : interp Abs) (oracle : nat -> list prop -> prop -> bool)
    (rho : list (val Abs)) (ds : list discharge) : Prop :=
  forall n G P, In (FromEvidence n) ds -> oracle n G P = true -> sat I rho G -> holds Abs I rho P.

Section Discharge.
Context {Abs : Type} (I : interp Abs) (oracle : nat -> list prop -> prop -> bool).

Lemma oracle_answers_at : oracle_sound I oracle -> forall rho ds, answers_at I oracle rho ds.
Proof. intros Ok rho ds n G P _ H. exact (Ok n G P H rho). Qed.

Lemma discharges_at : forall rho G ds Ps, answers_at I oracle rho ds -> discharges_ok oracle G ds Ps = true ->
  sat I rho G -> Forall (holds Abs I rho) Ps.
Proof.
  intros rho G ds. induction ds as [|d ds IH]; intros Ps An H SG; destruct Ps as [|P Ps]; cbn [discharges_ok] in H;
    try discriminate H.
  - constructor.
  - apply andb_true_iff in H as [H1 H2]. constructor.
    + destruct d as [i|n]; cbn [discharge_ok] in H1; [|exact (An n G P (or_introl eq_refl) H1 SG)].
      destruct (nth_error G i) as [Q|] eqn:E; [|discriminate H1]. apply prop_eqb_eq in H1. subst Q.
      unfold sat in SG. rewrite Forall_forall in SG. exact (SG P (nth_error_In _ _ E)).
    + apply (IH Ps); [|exact H2|exact SG]. intros n G' Q Hin. exact (An n G' Q (or_intror Hin)).
Qed.

Hypothesis oracle_ok : oracle_sound I oracle.

Lemma discharges_sound : forall G ds Ps, discharges_ok oracle G ds Ps = true ->
  forall rho, sat I rho G -> Forall (holds Abs I rho) Ps.
Proof. intros G ds Ps H rho. exact (discharges_at rho G ds Ps (oracle_answers_at oracle_ok rho ds) H). Qed.

Lemma owed_props_all : forall rho ow, Forall (holds Abs I rho) (owed_props ow) -> owed_all I rho ow.
Proof.
  intros rho ow. unfold owed_all, owed_props. induction ow as [|[P|] ow IH]; intros H; cbn [flat_map app] in H.
  - constructor.
  - constructor; [exact (Forall_inv H)|exact (IH (Forall_inv_tail H))].
  - constructor; [exact Logic.I|exact (IH H)].
Qed.

Lemma arrive_sound : forall rho Gs Gt, sat I rho Gs -> Forall (holds Abs I rho) (arrive_owed Gs Gt) -> sat I rho Gt.
Proof.
  intros rho Gs Gt SG H. unfold sat in *. rewrite Forall_forall in *. intros Q HQ.
  destruct (existsb (prop_eqb Q) Gs) eqn:E.
  - apply existsb_exists in E as (Q' & HQ' & Eq). apply prop_eqb_eq in Eq. subst Q'. exact (SG Q HQ').
  - apply H. unfold arrive_owed. apply filter_In. split; [exact HQ|]. rewrite E. reflexivity.
Qed.

End Discharge.

(* ------------------------------------------------------------------------ *)
(* An edge proof (check.cpp check_edge).                                     *)

Definition check_edge_body (oracle : nat -> list prop -> prop -> bool) (fc : function_certificate) (ep : edge_proof)
    (s : node_state) (t : nat) : bool :=
  if ep_infeasible ep then
    match ep_steps ep with
    | [] => discharges_ok oracle (ns_context s) (ep_discharges ep) [PFalse]
    | _ => false
    end
  else
    match check_ghosts_s (fn_contents (fc_program fc)) (fn_logical (fc_program fc)) (ns_resources s) (ep_steps ep),
          nth_error (fc_nodes fc) t with
    | Some (ow, R'), Some np =>
        same_linear_b R' (ns_resources (np_input np)) && facts_within_b (ns_resources (np_input np)) R' &&
        same_stored_b R' (ns_resources (np_input np)) &&
        discharges_ok oracle (ns_context s) (ep_discharges ep)
          (owed_props ow ++ arrive_owed (ns_context s) (ns_context (np_input np)))
    | _, _ => false
    end.

(* What an accepted edge proof is, but for what its discharges mean. *)
Lemma check_edge_body_parts : forall oracle fc ep s t, check_edge_body oracle fc ep s t = true ->
  if ep_infeasible ep then discharges_ok oracle (ns_context s) (ep_discharges ep) [PFalse] = true
  else exists ow R' np, ghost_rules_s (fn_contents (fc_program fc)) (ns_resources s) (ep_steps ep) ow R' /\
         nth_error (fc_nodes fc) t = Some np /\
         discharges_ok oracle (ns_context s) (ep_discharges ep)
           (owed_props ow ++ arrive_owed (ns_context s) (ns_context (np_input np))) = true /\
         same_linear R' (ns_resources (np_input np)) /\ facts_within (ns_resources (np_input np)) R' /\
         Permutation (rs_stored R') (rs_stored (ns_resources (np_input np))).
Proof.
  intros oracle fc ep s t H. unfold check_edge_body in H.
  destruct (ep_infeasible ep); [destruct (ep_steps ep); [exact H|discriminate H]|].
  destruct (check_ghosts_s (fn_contents (fc_program fc)) (fn_logical (fc_program fc)) (ns_resources s) (ep_steps ep))
    as [[ow R']|] eqn:Eg; [|discriminate H].
  destruct (nth_error (fc_nodes fc) t) as [np|] eqn:Et; [|discriminate H].
  rewrite !andb_true_iff in H. destruct H as [[[H1 H2] Hs] H3].
  exists ow, R', np. split; [exact (check_ghosts_s_sound _ _ _ _ _ _ Eg)|]. split; [first [reflexivity|exact Et]|].
  split; [exact H3|]. split; [exact (same_linear_b_ok _ _ H1)|]. split; [exact (facts_within_b_ok _ _ H2)|].
  exact (same_stored_b_ok _ _ Hs).
Qed.

Section Edge.
Context {Abs : Type} (I : interp Abs) (oracle : nat -> list prop -> prop -> bool).

(* Discharges of what a feasible edge owes give it at one valuation. *)
Lemma edge_owed_at : forall rho G ds ow Gt, answers_at I oracle rho ds ->
  discharges_ok oracle G ds (owed_props ow ++ arrive_owed G Gt) = true -> sat I rho G ->
  owed_all I rho ow /\ sat I rho Gt.
Proof.
  intros rho G ds ow Gt An H SG. pose proof (discharges_at I oracle rho G ds _ An H SG) as F.
  apply Forall_app in F as [F1 F2]. split; [exact (owed_props_all I rho ow F1)|exact (arrive_sound I rho _ _ SG F2)].
Qed.

Theorem check_edge_body_at : forall fc ep s t rho, check_edge_body oracle fc ep s t = true ->
  answers_at I oracle rho (ep_discharges ep) -> edge_sound_at I fc ep s t rho.
Proof.
  intros fc ep s t rho H An. apply check_edge_body_parts in H. unfold edge_sound_at. destruct (ep_infeasible ep).
  - intros SG. exact (Forall_inv (discharges_at I oracle rho _ _ _ An H SG)).
  - destruct H as (ow & R' & np & Gs & Ht & D & Rest). exists ow, R', np. split; [exact Gs|]. split; [exact Ht|].
    split; [exact (edge_owed_at rho _ _ ow _ An D)|exact Rest].
Qed.

Hypothesis oracle_ok : oracle_sound I oracle.

Theorem check_edge_body_sound : forall fc ep s t, check_edge_body oracle fc ep s t = true ->
  edge_proof_sound_s I fc ep s t.
Proof.
  intros fc ep s t H. apply check_edge_body_parts in H. unfold edge_proof_sound_s. destruct (ep_infeasible ep).
  - intros rho SG. exact (Forall_inv (discharges_sound I oracle oracle_ok _ _ _ H rho SG)).
  - destruct H as (ow & R' & np & Gs & Ht & D & Rest). exists ow, R', np. split; [exact Gs|]. split; [exact Ht|].
    split; [|exact Rest]. intros rho. exact (edge_owed_at rho _ _ ow _ (oracle_answers_at I oracle oracle_ok rho _) D).
Qed.

End Edge.

(* ------------------------------------------------------------------------ *)
(* What a node writes and mentions (check_rules.cpp renames, assignable;     *)
(* check_erasure.cpp).                                                       *)

Definition own_writes_b (np pp : nat) (op : operation) : bool :=
  forallb (fun x => np <=? x) (op_writes op) && forallb (fun p => pp <=? p) (op_pwrites op).

Lemma own_writes_b_ok : forall np pp op, own_writes_b np pp op = true -> own_writes np pp op.
Proof.
  intros np pp op H. unfold own_writes_b in H. apply andb_true_iff in H as [H1 H2]. rewrite forallb_forall in H1, H2.
  split; [intros x Hx; apply Nat.leb_le; exact (H1 x Hx)|intros p Hp; apply Nat.leb_le; exact (H2 p Hp)].
Qed.

Definition tfree_b (lo hi : nat) (t : term) : bool := forallb (fun i => negb (term_mentions i t)) (seq lo (hi - lo)).
Definition pfree_b (lo hi : nat) (P : prop) : bool := forallb (fun i => negb (prop_mentions i P)) (seq lo (hi - lo)).

Lemma tfree_b_ok : forall lo hi t, tfree_b lo hi t = true -> tfree lo hi t.
Proof.
  intros lo hi t H i Hi. unfold tfree_b in H. rewrite forallb_forall in H. apply negb_true_iff. apply H.
  apply in_seq. lia.
Qed.

Lemma pfree_b_ok : forall lo hi P, pfree_b lo hi P = true -> pfree lo hi P.
Proof.
  intros lo hi P H i Hi. unfold pfree_b in H. rewrite forallb_forall in H. apply negb_true_iff. apply H.
  apply in_seq. lia.
Qed.

Definition op_ghost_free_b (lo hi : nat) (op : operation) : bool :=
  match op with
  | OAssign _ v _ => tfree_b lo hi v
  | OBranch c => pfree_b lo hi c
  | OAcquire _ _ _ _ _ n _ _ => tfree_b lo hi n
  | OOffset _ _ k => tfree_b lo hi k
  | OCall _ args _ _ _ _ => forallb (tfree_b lo hi) args
  | OReturn ts _ => forallb (tfree_b lo hi) ts
  | ORequire P => pfree_b lo hi P
  | _ => true
  end.

Lemma op_ghost_free_b_ok : forall lo hi op, op_ghost_free_b lo hi op = true -> op_ghost_free lo hi op.
Proof.
  intros lo hi op H. destruct op; cbn [op_ghost_free_b] in H; cbn [op_ghost_free];
    first [ exact Logic.I | exact (tfree_b_ok _ _ _ H) | exact (pfree_b_ok _ _ _ H)
          | exact (forallb_Forall _ _ _ _ (tfree_b_ok lo hi) H) ].
Qed.

Lemma contents_of_bound : forall (p : nat -> Prop) tbl w c, (forall e, In e tbl -> p (snd e)) ->
  contents_of tbl w = Some c -> p c.
Proof.
  intros p tbl. induction tbl as [|[w' c'] rest IH]; intros w c Hp H; cbn [contents_of] in H; [discriminate H|].
  destruct (Nat.eqb w' w).
  - injection H as <-. exact (Hp (w', c') (or_introl eq_refl)).
  - apply (IH w c); [|exact H]. intros e He. exact (Hp e (or_intror He)).
Qed.

(* ------------------------------------------------------------------------ *)
(* A function certificate and a program.                                     *)

(* The entry: the first node's input from the contract (check.cpp). *)
Definition check_entry (fc : function_certificate) : bool :=
  match nth_error (fc_nodes fc) 0 with
  | Some np0 =>
      incl_b prop_eqb (ns_context (np_input np0)) (sm_preconditions (contract_of fc)) &&
      same_linear_b (sm_pre (contract_of fc)) (ns_resources (np_input np0)) &&
      facts_within_b (ns_resources (np_input np0)) (sm_pre (contract_of fc)) &&
      same_stored_b (sm_pre (contract_of fc)) (ns_resources (np_input np0))
  | None => false
  end.

(* A node: what it writes and mentions, its derivation, its discharges, an
   outcome for each of its edges. *)
Definition check_node_full (oracle : nat -> list prop -> prop -> bool) (P : program) (fc : function_certificate)
    (n : nat) : bool :=
  match nth_error (fn_nodes (fc_program fc)) n, nth_error (fc_nodes fc) n with
  | Some nd, Some np =>
      own_writes_b (sm_params (contract_of fc)) (sm_pointers (contract_of fc)) (n_op nd) &&
      op_ghost_free_b (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) (n_op nd) &&
      match check_node P fc (n_op nd) np with
      | Some (ow, outs) =>
          discharges_ok oracle (ns_context (np_input np)) (np_discharges np) (owed_props ow) &&
          forallb (fun ed => is_some (out_for outs (e_kind ed))) (n_edges nd)
      | None => false
      end
  | Some _, None => false
  | None, _ => true
  end.

(* An edge proof: for the outcome of its edge's kind at its node. *)
Definition check_edge_proof (oracle : nat -> list prop -> prop -> bool) (P : program) (fc : function_certificate)
    (ep : edge_proof) : bool :=
  match nth_error (fn_nodes (fc_program fc)) (ep_node ep), nth_error (fc_nodes fc) (ep_node ep) with
  | Some nd, Some np =>
      match check_node P fc (n_op nd) np, nth_error (n_edges nd) (ep_edge ep) with
      | Some (_, outs), Some ed =>
          match out_for outs (e_kind ed) with
          | Some s => check_edge_body oracle fc ep s (e_target ed)
          | None => false
          end
      | _, _ => false
      end
  | _, _ => false
  end.

Definition check_function (oracle : nat -> list prop -> prop -> bool) (P : program) (fc : function_certificate)
    : bool :=
  structurally_covered fc &&
  (guarded_wf_b (oc_state (sm_normal (contract_of fc))) &&
   ptrs_in_b (fun i => i <? sm_pointers (contract_of fc) + sm_pointer_results (contract_of fc))
     (oc_state (sm_normal (contract_of fc))) &&
   closed_leaves_b (oc_state (sm_normal (contract_of fc)))) &&
  match sm_exceptional (contract_of fc) with
  | Some oc => guarded_wf_b (oc_state oc) && ptrs_in_b (fun i => i <? sm_pointers (contract_of fc)) (oc_state oc) &&
               closed_leaves_b (oc_state oc)
  | None => true
  end &&
  check_entry fc &&
  forallb (fun ch => is_none (contents_of (fn_contents (fc_program fc)) (ch_version ch)))
    (held_chunks (sm_pre (contract_of fc))) &&
  forallb (fun e => sm_params (contract_of fc) <=? snd e) (fn_contents (fc_program fc)) &&
  forallb (check_node_full oracle P fc) (seq 0 (List.length (fn_nodes (fc_program fc)))) &&
  forallb (check_edge_proof oracle P fc) (fc_edges fc).

(* The kinds of edge every node must have: those its operation may leave by
   (MEM-016; check_rules.cpp edges_are), a call's exceptional one where its
   callee's summary has an exceptional outcome (MEM-019; check_call.cpp
   edges). ResourceProgram.kind_required, as a list. *)
Definition required_kinds (P : program) (f : function) (op : operation) : list edge_kind :=
  match op with
  | OBranch _ => [ETrue; EFalse]
  | OTestNull _ => [ENotNull; ENull]
  | OAcquire _ _ st fm _ _ _ mn => if acquire_throws st fm mn then [ENormal; EExceptional] else [ENormal]
  | OCall k _ _ _ _ _ =>
      match resolve P f k with
      | Some t =>
          match sm_exceptional (target_summary t) with
          | Some _ => [ENormal; EExceptional]
          | None => [ENormal]
          end
      | None => [ENormal]
      end
  | OReturn _ _ | OUnwind | OTerminate => []
  | _ => [ENormal]
  end.

Definition edge_of_kind (nd : node) (e : edge_kind) : bool :=
  existsb (fun ed => edge_kind_eqb (e_kind ed) e) (n_edges nd).

Definition check_edges (P : program) (fc : function_certificate) : bool :=
  forallb (fun nd => forallb (edge_of_kind nd) (required_kinds P (fc_program fc) (n_op nd)))
    (fn_nodes (fc_program fc)).

Lemma in_at : forall (A : Type) (l : list A) x, In x l -> exists j, nth_error l j = Some x.
Proof.
  intros A l x. induction l as [|y rest IH]; intros H; cbn [In] in H.
  - contradiction.
  - destruct H as [E|H].
    + exists 0. rewrite E. reflexivity.
    + destruct (IH H) as [j Hj]. exists (S j). exact Hj.
Qed.

Lemma edge_of_kind_ok : forall nd e, edge_of_kind nd e = true ->
  exists j ed, nth_error (n_edges nd) j = Some ed /\ e_kind ed = e.
Proof.
  intros nd e H. unfold edge_of_kind in H. apply existsb_exists in H. destruct H as (ed & Hin & Ek).
  cbv beta in Ek. destruct (in_at _ _ _ Hin) as [j Hj]. exists j, ed. split; [exact Hj|].
  exact (proj1 (edge_kind_eqb_eq _ _) Ek).
Qed.

Lemma required_kinds_ok : forall P f op e, kind_required P f op e -> In e (required_kinds P f op).
Proof.
  intros P f op e H.
  destruct op as [t v s|c|p|res r st fm d n s mn|res p n s est v|t sv p n v|t p v|p n v|p n v|p fm d|res p n s
                 |res p i|res p o n s|res src|res|k args ptrs rs svs prs|granted boundary|ts qs| | |Q
                 |p lf src v|t p lf r v];
    cbn [kind_required] in H; cbn [required_kinds]; try contradiction; try (subst e; left; reflexivity).
  - destruct H as [E|E]; subst e; [left; reflexivity|right; left; reflexivity].
  - destruct H as [E|E]; subst e; [left; reflexivity|right; left; reflexivity].
  - destruct H as [E|[E Th]]; subst e.
    + destruct (acquire_throws st fm mn); left; reflexivity.
    + rewrite Th. right. left. reflexivity.
  - destruct H as [E|[E (t & oc & Rs & Eo)]]; subst e.
    + destruct (resolve P f k) as [t|]; cbv beta iota.
      * destruct (sm_exceptional (target_summary t)); left; reflexivity.
      * left. reflexivity.
    + rewrite Rs. cbv beta iota. rewrite Eo. right. left. reflexivity.
Qed.

Theorem check_edges_wf : forall P fc, check_edges P fc = true -> edges_wf P fc.
Proof.
  intros P fc H n nd e Hn K. unfold check_edges in H. rewrite forallb_forall in H.
  specialize (H nd (nth_error_In _ _ Hn)). cbv beta in H. rewrite forallb_forall in H.
  exact (edge_of_kind_ok nd e (H e (required_kinds_ok P (fc_program fc) (n_op nd) e K))).
Qed.

(* What the theorems below rest on. *)
Definition check_core (oracle : nat -> list prop -> prop -> bool) (P : program) : bool :=
  forallb (check_edges P) (pg_functions P) && forallb (check_function oracle P) (pg_functions P).

(* ------------------------------------------------------------------------ *)
(* What the C++ checker asks of a program besides (ResourceCheckScope).      *)

(* apply(const Acquire&) and CallRule::edges: an allocation that does not
   throw, and a call whose callee does not, may have an exceptional edge. *)
Definition optional_kinds (op : operation) : list edge_kind :=
  match op with
  | OAcquire _ _ Dynamic _ _ _ _ _ | OCall _ _ _ _ _ _ => [EExceptional]
  | _ => []
  end.

(* edges_are: no edge of a kind the operation cannot leave by, and none twice.
   Those it must have are check_edges's. *)
Definition edges_exact (P : program) (f : function) (nd : node) : bool :=
  distinct_b edge_kind_eqb (map e_kind (n_edges nd)) &&
  incl_b edge_kind_eqb (map e_kind (n_edges nd)) (required_kinds P f (n_op nd) ++ optional_kinds (n_op nd)).

(* A node with its proof (check_rules.cpp derive). *)
Definition proof_tests (sig : nat -> option (list ty * ty)) (P : program) (f : function) (nd : node) (np : node_proof)
    : tests :=
  node_tests sig f np (n_op nd) ++
  ask "edges of the kinds an operation leaves by, each once" (edges_exact P f nd) ++
  match n_op nd with
  | OCall k args ptrs rs svs _ =>
      match resolve P f k, np_instantiation np with
      | Some t, Some ins => call_tests sig f (target_summary t) (ns_resources (np_input np)) ins args ptrs rs svs
      | _, _ => []
      end
  | OReturn ts qs => return_tests sig f np ts qs
  | OUnwind => unwind_tests f np
  | _ => []
  end.

(* The ghost steps of a feasible edge, from the outcome of its kind
   (check_steps.cpp apply_steps). *)
Definition edge_proof_tests (P : program) (fc : function_certificate) (ep : edge_proof) : tests :=
  if ep_infeasible ep then []
  else
    match nth_error (fn_nodes (fc_program fc)) (ep_node ep), nth_error (fc_nodes fc) (ep_node ep) with
    | Some nd, Some np =>
        match check_node P fc (n_op nd) np, nth_error (n_edges nd) (ep_edge ep) with
        | Some (_, outs), Some ed =>
            match out_for outs (e_kind ed) with
            | Some s => steps_tests (fc_program fc) (ns_resources s) (ep_steps ep)
            | None => []
            end
        | _, _ => []
        end
    | _, _ => []
    end.

Definition certificate_tests (sig : nat -> option (list ty * ty)) (P : program) (fc : function_certificate) : tests :=
  function_tests (fc_program fc) ++
  flat_map (fun x => proof_tests sig P (fc_program fc) (fst x) (snd x))
    (combine (fn_nodes (fc_program fc)) (fc_nodes fc)) ++
  flat_map (edge_proof_tests P fc) (fc_edges fc).

(* sig gives the signatures of the definitions the evidence is about, which
   type the certificate's terms (check.hpp Evidence). *)
Definition scope_tests (sig : nat -> option (list ty * ty)) (P : program) : tests :=
  index_tests P ++ flat_map summary_tests (pg_imports P) ++ flat_map (certificate_tests sig P) (pg_functions P).

(* ------------------------------------------------------------------------ *)
(* The procedure (check.cpp check).                                          *)

Definition check_program (sig : nat -> option (list ty * ty)) (oracle : nat -> list prop -> prop -> bool)
    (P : program) : bool :=
  check_core oracle P && passes (scope_tests sig P).

Lemma check_program_core : forall sig oracle P, check_program sig oracle P = true -> check_core oracle P = true.
Proof. intros sig oracle P H. exact (proj1 (andb_prop _ _ H)). Qed.

(* A program is refused by the tests of ResourceCheckScope alone exactly where
   the core accepts it and one of them fails, which failing names. *)
Theorem check_program_failing : forall sig oracle P, check_core oracle P = true ->
  (check_program sig oracle P = false <-> failing (scope_tests sig P) <> []).
Proof.
  intros sig oracle P H. unfold check_program. rewrite H. cbn [andb].
  rewrite <- (passes_failing (scope_tests sig P)). destruct (passes (scope_tests sig P)); split; intros E.
  - discriminate E.
  - contradiction (E eq_refl).
  - discriminate.
  - reflexivity.
Qed.

Theorem check_program_edges : forall sig oracle P fc, check_program sig oracle P = true ->
  In fc (pg_functions P) -> edges_wf P fc.
Proof.
  intros sig oracle P fc H Hfc. apply check_program_core in H. unfold check_core in H.
  apply andb_true_iff in H as [H _]. rewrite forallb_forall in H. exact (check_edges_wf P fc (H fc Hfc)).
Qed.

Lemma check_function_node : forall oracle P fc n nd, check_function oracle P fc = true ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> check_node_full oracle P fc n = true.
Proof.
  intros oracle P fc n nd H Hn. unfold check_function in H. rewrite !andb_true_iff in H. destruct H as [[_ C8] _].
  rewrite forallb_forall in C8. apply C8. apply in_seq.
  assert (n < List.length (fn_nodes (fc_program fc))) by (apply nth_error_Some; rewrite Hn; discriminate). lia.
Qed.

(* What an accepted function certificate is besides its nodes' rules and
   edges. *)
Theorem check_function_shape : forall oracle P fc, check_function oracle P fc = true -> function_shape fc.
Proof.
  intros oracle P fc H. pose proof (fun n nd => check_function_node oracle P fc n nd H) as Nd.
  unfold check_function in H. rewrite !andb_true_iff in H.
  destruct H as [[[[[[[C1 [[C2 C3] C2s]] C4] C5] C6] C7] _] _].
  unfold function_shape. split; [exact C1|].
  split; [split; [exact (guarded_wf_b_ok _ C2)|split; [exact (ptrs_in_lt _ _ C3)|exact (closed_leaves_b_ok _ C2s)]]|].
  split.
  { intros oc E. rewrite E in C4. cbv beta iota in C4. rewrite !andb_true_iff in C4. destruct C4 as [[C41 C42] C43].
    split; [exact (guarded_wf_b_ok _ C41)|split; [exact (ptrs_in_lt _ _ C42)|exact (closed_leaves_b_ok _ C43)]]. }
  split.
  { unfold check_entry in C5. destruct (nth_error (fc_nodes fc) 0) as [np0|] eqn:E0; [|discriminate C5].
    rewrite !andb_true_iff in C5. destruct C5 as [[[E1 E2] E3] E4]. exists np0.
    split; [first [reflexivity|exact E0]|].
    split; [exact (incl_b_incl _ prop_eqb_eq _ _ E1)|]. split; [exact (same_linear_b_ok _ _ E2)|].
    split; [exact (facts_within_b_ok _ _ E3)|exact (same_stored_b_ok _ _ E4)]. }
  split.
  { intros ch Hch. rewrite forallb_forall in C6. exact (is_none_ok _ _ (C6 ch Hch)). }
  split.
  { intros w c Hw. rewrite forallb_forall in C7.
    exact (contents_of_bound (fun c => sm_params (contract_of fc) <= c) _ w c
             (fun e He => proj1 (Nat.leb_le _ _) (C7 e He)) Hw). }
  intros n nd Hn. pose proof (Nd n nd Hn) as K. unfold check_node_full in K. rewrite Hn in K.
  destruct (nth_error (fc_nodes fc) n) as [np|]; [|discriminate K]. cbv beta iota in K.
  rewrite !andb_true_iff in K. destruct K as [[W Gf] _].
  split; [exact (own_writes_b_ok _ _ _ W)|exact (op_ghost_free_b_ok _ _ _ Gf)].
Qed.

(* And of its nodes: the derivation the procedure computed, its discharges
   accepted, and each of its edges proven from the outcome of its kind. *)
Theorem check_function_nodes : forall oracle P fc, check_function oracle P fc = true ->
  forall n nd np, nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
  exists ow outs, check_node P fc (n_op nd) np = Some (ow, outs) /\
    discharges_ok oracle (ns_context (np_input np)) (np_discharges np) (owed_props ow) = true /\
    forall j ed, nth_error (n_edges nd) j = Some ed ->
      exists s, out_for outs (e_kind ed) = Some s /\
        forall ep, In ep (fc_edges fc) -> ep_node ep = n -> ep_edge ep = j ->
          check_edge_body oracle fc ep s (e_target ed) = true.
Proof.
  intros oracle P fc H n nd np Hn Hnp. pose proof (check_function_node oracle P fc n nd H Hn) as K.
  unfold check_function in H. rewrite !andb_true_iff in H. destruct H as [_ C9]. rewrite forallb_forall in C9.
  unfold check_node_full in K. rewrite Hn, Hnp in K.
  cbv beta iota in K. rewrite !andb_true_iff in K. destruct K as [_ K].
  destruct (check_node P fc (n_op nd) np) as [[ow outs]|] eqn:Ec; [|discriminate K]. cbv beta iota in K.
  apply andb_true_iff in K as [D Ks]. rewrite forallb_forall in Ks.
  exists ow, outs. split; [reflexivity|]. split; [exact D|].
  intros j ed Hj. destruct (is_some_ok _ _ (Ks ed (nth_error_In _ _ Hj))) as [s Es].
  exists s. split; [exact Es|]. intros ep Hep En Ej.
  pose proof (C9 ep Hep) as X. unfold check_edge_proof in X. rewrite En, Hn, Hnp in X. cbv beta iota in X.
  rewrite Ec, Ej, Hj in X. cbv beta iota in X. rewrite Es in X. exact X.
Qed.

Section Function.
Context {Abs : Type} (I : interp Abs) (oracle : nat -> list prop -> prop -> bool).
Hypothesis oracle_ok : oracle_sound I oracle.

Theorem check_function_wf : forall P fc, check_function oracle P fc = true -> function_wf_s I P fc.
Proof.
  intros P fc H. destruct (check_function_shape oracle P fc H) as (C1 & C2 & C3 & C4 & C5 & C6 & C7).
  split; [exact C1|split; [exact C2|split; [exact C3|split; [exact C4|split; [exact C5|split; [exact C6|split;
    [exact C7|]]]]]]].
  intros n nd np Hn Hnp. destruct (check_function_nodes oracle P fc H n nd np Hn Hnp) as (ow & outs & Ec & D & Edges).
  exists ow, outs. split; [exact (check_node_sound I P fc (n_op nd) np ow outs Ec)|]. split.
  - intros rho SG. apply owed_props_all. exact (discharges_sound I oracle oracle_ok _ _ _ D rho SG).
  - intros j ed Hj. destruct (Edges j ed Hj) as (s & Es & Eps). exists s. split; [exact Es|]. intros ep Hep En Ej.
    exact (check_edge_body_sound I oracle oracle_ok fc ep s (e_target ed) (Eps ep Hep En Ej)).
Qed.

(* THE THEOREM (MEM-023 from the checking procedure): a program the
   procedure accepts, its discharges by evidence answered by a sound oracle,
   is well formed. No boundary is trusted: the procedure accepts no Assume.
   The core gives it, without any test of ResourceCheckScope. *)
Theorem check_core_wf : forall P, check_core oracle P = true -> program_wf_s I P.
Proof.
  intros P H fc Hfc. unfold check_core in H. apply andb_true_iff in H as [_ H].
  rewrite forallb_forall in H. exact (check_function_wf P fc (H fc Hfc)).
Qed.

Theorem check_program_wf : forall sig P, check_program sig oracle P = true -> program_wf_s I P.
Proof. intros sig P H. exact (check_core_wf P (check_program_core sig oracle P H)). Qed.

End Function.

(* ------------------------------------------------------------------------ *)
(* The conclusions, from the procedure's acceptance.                         *)

Section Conclusions.
Context {Abs : Type} (I : interp Abs) (P : program).
Context (imp_defined : summary -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (imp_step : summary -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                    edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* What each conclusion rests on, all of it in its statement: the program P
   the procedure accepted, the oracle's soundness for the discharges by
   evidence (oracle_sound), and the imported and asserted summaries
   (imports_meet_s). Nothing else: the procedure accepts no Assume, so no
   boundary is trusted.

   MEM-023, MEM-071: every finite prefix of an execution of a function of a
   program the procedure accepts is memory-defined and keeps the invariant,
   what each stored leaf owns included, for any sound oracle, the imported
   summaries trusted. *)
Theorem checked_prefix_sound : forall sig oracle, oracle_sound I oracle -> check_program sig oracle P = true ->
  imports_meet_s I P imp_defined imp_step ->
  forall fc F n0 rho0 M0 n rho M, In fc (pg_functions P) -> invariant_s I fc F n0 rho0 M0 ->
  exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  invariant_s I fc F n rho M /\ frame_keeps F (mc_mem M0) (mc_mem M) /\
  forall nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
    defined I (pdef I P imp_defined imp_step (fc_program fc)) rho M (n_op nd).
Proof.
  intros sig oracle Ok H Imp.
  exact (program_prefix_sound_s I P imp_defined imp_step (check_program_wf I oracle Ok sig P H) Imp).
Qed.

(* From an entry state: every operation the body reaches is memory-defined. *)
Theorem checked_entry_defined : forall sig oracle, oracle_sound I oracle -> check_program sig oracle P = true ->
  imports_meet_s I P imp_defined imp_step ->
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
  intros sig oracle Ok H Imp.
  exact (entry_prefix_defined_s I P imp_defined imp_step (check_program_wf I oracle Ok sig P H) Imp).
Qed.

(* And the invariant holds along that run, at a valuation that agrees with the
   run's but at the ghosts. *)
Theorem checked_entry_sound : forall sig oracle, oracle_sound I oracle -> check_program sig oracle P = true ->
  imports_meet_s I P imp_defined imp_step ->
  forall fc (vals gh : list (val Abs)) ps mem next iota F, In fc (pg_functions P) ->
  List.length vals = List.length (sm_logical (contract_of fc)) ->
  List.length gh = List.length (sm_ghosts (contract_of fc)) -> machine_ok (cmach ps mem next) ->
  valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  forall m rho M, exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) 0 vals (cmach ps mem next) m rho M ->
  exists rho_g, outside (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) rho rho_g /\
    invariant_s I fc F m rho_g M /\ mem_keeps mem (mc_mem M) /\ frame_keeps F mem (mc_mem M).
Proof.
  intros sig oracle Ok H Imp.
  exact (entry_prefix_sound_s I P imp_defined imp_step (check_program_wf I oracle Ok sig P H) Imp).
Qed.

(* MEM-062: the value identity a Read establishes. After a Read of one leaf
   at a node an execution reaches, through the chunk c the node's input holds
   for the pointer, the variable read equals every variable that names the
   version of c, whatever type the equality is stated at. *)
Theorem checked_read_fact : forall sig oracle, oracle_sound I oracle -> check_program sig oracle P = true ->
  imports_meet_s I P imp_defined imp_step ->
  forall fc F n0 rho0 M0 n rho M nd np t sv p nl v rho1 M1, In fc (pg_functions P) ->
  invariant_s I fc F n0 rho0 M0 -> exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
  n_op nd = ORead t sv p nl v -> step I (pstep I P imp_step (fc_program fc)) rho M (n_op nd) ENormal rho1 M1 ->
  exists kc f c, prov_for (ns_resources (np_input np)) p f /\ through (ns_resources (np_input np)) kc f true c /\
    forall x0 T, contents_of (fn_contents (fc_program fc)) (ch_version c) = Some x0 -> nl = 1 ->
      holds Abs I rho1 (PEq T (Var t) (Var x0)).
Proof.
  intros sig oracle Ok H Imp.
  exact (program_read_fact_s I P imp_defined imp_step (check_program_wf I oracle Ok sig P H) Imp).
Qed.

(* MEM-016: every transition an execution takes from a node it reaches is
   along an edge of that node. The procedure tests that each node has an
   edge of every kind its operation may leave by (check_edges). *)
Theorem checked_step_has_edge : forall sig oracle, oracle_sound I oracle -> check_program sig oracle P = true ->
  imports_meet_s I P imp_defined imp_step ->
  forall fc F n0 rho0 M0 n rho M nd e rho1 M1, In fc (pg_functions P) ->
  invariant_s I fc F n0 rho0 M0 -> exec I (pstep I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd ->
  step I (pstep I P imp_step (fc_program fc)) rho M (n_op nd) e rho1 M1 ->
  exists j ed, nth_error (n_edges nd) j = Some ed /\ e_kind ed = e.
Proof.
  intros sig oracle Ok H Imp fc F n0 rho0 M0 n rho M nd e rho1 M1 Hfc.
  exact (program_step_has_edge_s I P imp_defined imp_step (check_program_wf I oracle Ok sig P H) Imp
           fc F n0 rho0 M0 n rho M nd e rho1 M1 Hfc (check_program_edges sig oracle P fc H Hfc)).
Qed.

End Conclusions.
