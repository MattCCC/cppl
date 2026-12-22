(* A checked function meets its own summary (docs/SPEC.md MEM-019, MEM-023).

   A program is a list of function certificates and a list of imported
   summaries. A call of callee k in function f resolves, by the symbol and
   implementation of f's callee k, to a function of the program (its contract
   is a checked summary) or to an import (index_summaries of
   resource/src/check_summary.cpp keeps them apart and unique).

   The behaviour of a callee is defined, not assumed. A function body runs as
   a callee from its runtime arguments: the logical parameters `vals` and the
   pointer parameters `ps`; its ghosts and locals have no runtime value (the
   valuation is `vals`, read with the default beyond it). It ends at a Return,
   with the values of the result terms and the values of the result pointers,
   or at an Unwind. Calls inside it run their callees the same way; an
   import's behaviour is the parameter `imp_step`/`imp_defined`, and that each
   import meets its summary (`imports_meet`) is the trust assumption on
   imported and asserted summaries, visible in every statement below.

   Recursion: `cstep n` runs bodies with calls nested less than n deep and
   `cdef n` asks that they are memory-defined; the program's behaviour is
   `pstep` (some depth) and `pdef` (every depth). By induction on the depth,
   every function whose certificate is well formed in the program
   (`function_wf`) meets its summary at every depth, hence for `pstep` and
   `pdef` (checked_meets), recursive calls included: no `meets` hypothesis
   on a checked summary remains. Every finite prefix of a function's
   execution, calls included, keeps the certificate's invariant and reaches no
   undefined operation (program_prefix_sound, entry_prefix_defined).

   The rules carry the contents of a version (MEM-062): node_rule uses the
   function's contents table, the invariant carries contents_ok (every
   initialized chunk at a named version holds its variable's value) and the
   frame's leaf values (frame_keeps), and a Read's equality with the variable
   naming its version is true after the Read (program_read_fact). An import's
   summary is trusted (imports_meet) for its frame clause too: the callee keeps
   the leaf values of the caller's initialized chunks it was not given.

   `function_wf` is what the checker establishes for one function, with two
   additions the checker does not check (see tmp/memsafe/lane13/NOTES.md,
   RULE DEFECT): the runtime terms of every node mention no ghost parameter
   (`op_ghost_free`); the ghost-independence is needed because a caller's
   ghost instantiation does not exist at run time. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename ResourceJudgment ResourceUpdate ResourceGhostSound ResourceLocalSound
  ResourceCertificateCoverage ResourceComposition ResourceInstance ResourceCall ResourceExit ResourceErasure
  ResourceContents ResourceContentsSound ResourceCallContents ResourceHandOver.

Local Open Scope nat_scope.

Record program : Type := { pg_functions : list function_certificate; pg_imports : list summary }.

Inductive target : Type :=
| TFunction : function_certificate -> target
| TImport : summary -> target.

Definition contract_of (fc : function_certificate) : summary := fn_contract (fc_program fc).

Definition target_summary (t : target) : summary :=
  match t with TFunction fc => contract_of fc | TImport sm => sm end.

Definition names (cl : callee) (sm : summary) : bool :=
  String.eqb (cl_symbol cl) (sm_symbol sm) && String.eqb (cl_implementation cl) (sm_implementation sm).

Definition resolve (P : program) (f : function) (k : nat) : option target :=
  match nth_error (fn_callees f) k with
  | None => None
  | Some cl =>
      match find (fun fc => names cl (contract_of fc)) (pg_functions P) with
      | Some fc => Some (TFunction fc)
      | None => option_map TImport (find (names cl) (pg_imports P))
      end
  end.

Lemma resolve_in : forall P f k t, resolve P f k = Some t ->
  (forall fc, t = TFunction fc -> In fc (pg_functions P)) /\ (forall sm, t = TImport sm -> In sm (pg_imports P)).
Proof.
  intros P f k t H. unfold resolve in H. destruct (nth_error (fn_callees f) k) as [cl|]; [|discriminate].
  destruct (find (fun fc => names cl (contract_of fc)) (pg_functions P)) as [fc|] eqn:Ef.
  - injection H as <-. split; intros x Ex; [|discriminate].
    injection Ex as <-. exact (proj1 (find_some _ _ Ef)).
  - destruct (find (names cl) (pg_imports P)) as [sm|] eqn:Ei; cbn [option_map] in H; [|discriminate].
    injection H as <-. split; intros x Ex; [discriminate|].
    injection Ex as <-. exact (proj1 (find_some _ _ Ei)).
Qed.

(* What a function writes: logical variables at or above its parameters and
   ghosts, pointer variables at or above its pointer parameters
   (check_rules.cpp: renames and assignable). *)
Definition own_writes (np pp : nat) (op : operation) : Prop :=
  (forall x, In x (op_writes op) -> np <= x) /\ (forall p, In p (op_pwrites op) -> pp <= p).

Section Program.
Context {Abs : Type} (I : interp Abs) (P : program).
Context (imp_defined : summary -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (imp_step : summary -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                    edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* ------------------------------------------------------------------------ *)
(* The behaviour of a body as a callee.                                      *)

Definition body_ends
    (cs : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
          edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop)
    (g : function) (vals : list (val Abs)) (ps : list pval) (mem : nat -> option allocation) (next : nat)
    (e : edge_kind) (vs : list (val Abs)) (ps' : list pval) (mem' : nat -> option allocation) (next' : nat) : Prop :=
  exists m rho M nd, exec I cs g 0 vals (cmach ps mem next) m rho M /\ nth_error (fn_nodes g) m = Some nd /\
    exit_result I rho M (n_op nd) e vs ps' mem' next'.

Definition body_defined
    (cd : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop)
    (cs : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
          edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop)
    (g : function) (vals : list (val Abs)) (ps : list pval) (mem : nat -> option allocation) (next : nat) : Prop :=
  forall m rho M nd, exec I cs g 0 vals (cmach ps mem next) m rho M -> nth_error (fn_nodes g) m = Some nd ->
    defined I cd rho M (n_op nd).

Fixpoint cstep (n : nat) (f : function) (k : nat) (vals : list (val Abs)) (ps : list pval)
    (mem : nat -> option allocation) (next : nat) (e : edge_kind) (vs : list (val Abs)) (ps' : list pval)
    (mem' : nat -> option allocation) (next' : nat) {struct n} : Prop :=
  match n with
  | O => False
  | S n' =>
      match resolve P f k with
      | Some (TFunction fc) => body_ends (cstep n' (fc_program fc)) (fc_program fc) vals ps mem next e vs ps' mem' next'
      | Some (TImport sm) => imp_step sm vals ps mem next e vs ps' mem' next'
      | None => False
      end
  end.

Fixpoint cdef (n : nat) (f : function) (k : nat) (vals : list (val Abs)) (ps : list pval)
    (mem : nat -> option allocation) (next : nat) {struct n} : Prop :=
  match n with
  | O => True
  | S n' =>
      match resolve P f k with
      | Some (TFunction fc) =>
          body_defined (cdef n' (fc_program fc)) (cstep n' (fc_program fc)) (fc_program fc) vals ps mem next
      | Some (TImport sm) => imp_defined sm vals ps mem next
      | None => False
      end
  end.

(* The program's behaviour: a call ends as a body with calls nested to some
   finite depth ends; it is memory-defined when it is at every depth. *)
Definition pstep (f : function) (k : nat) (vals : list (val Abs)) (ps : list pval) (mem : nat -> option allocation)
    (next : nat) (e : edge_kind) (vs : list (val Abs)) (ps' : list pval) (mem' : nat -> option allocation)
    (next' : nat) : Prop :=
  exists n, cstep n f k vals ps mem next e vs ps' mem' next'.

Definition pdef (f : function) (k : nat) (vals : list (val Abs)) (ps : list pval) (mem : nat -> option allocation)
    (next : nat) : Prop :=
  forall n, cdef n f k vals ps mem next.

(* ------------------------------------------------------------------------ *)
(* A function certificate well formed in the program.                        *)

(* Each node, with the function's contents table: a rule (an Assume's
   boundary keeping the contract's regions and the regions of the chunks held,
   an Acquire binding a region above them), a call by the summary its callee
   resolves to (fresh regions above the contract's), with the hand-over
   alternatives of call_rule_hand (ResourceHandOver.v), or an exit. *)
Definition node_rule (fc : function_certificate) (G : list prop) (R : rstate) (op : operation)
    (ow : list (option prop)) (outs : list (edge_kind * node_state)) : Prop :=
  (rule (fn_contents (fc_program fc)) G R op ow outs /\
     (forall granted boundary, op = OAssume granted boundary ->
        boundary_keeps I (fun r => r < sm_regions (contract_of fc) \/ region_held R r) R granted) /\
     (forall res r st f d n s mn, op = OAcquire res r st f d n s mn -> sm_regions (contract_of fc) <= r)) \/
  (exists k t fresh, resolve P (fc_program fc) k = Some t /\
     call_rule_hand (fn_contents (fc_program fc)) fresh k (target_summary t) G R op ow outs /\
     (forall r, In r fresh -> sm_regions (contract_of fc) <= r)) \/
  (exit_rule (contract_of fc) R op ow /\ outs = []).

Definition function_wf (fc : function_certificate) : Prop :=
  structurally_covered fc = true /\
  guarded_wf (oc_state (sm_normal (contract_of fc))) /\
  ptrs_in (fun i => i < sm_pointers (contract_of fc) + sm_pointer_results (contract_of fc))
    (oc_state (sm_normal (contract_of fc))) /\
  (forall oc, sm_exceptional (contract_of fc) = Some oc ->
     guarded_wf (oc_state oc) /\ ptrs_in (fun i => i < sm_pointers (contract_of fc)) (oc_state oc)) /\
  (exists np0, nth_error (fc_nodes fc) 0 = Some np0 /\
     incl (ns_context (np_input np0)) (sm_preconditions (contract_of fc)) /\
     same_linear (sm_pre (contract_of fc)) (ns_resources (np_input np0)) /\
     facts_within (ns_resources (np_input np0)) (sm_pre (contract_of fc))) /\
  (* check_contents.cpp, name_contents: the contract's precondition holds no
     named version, and no parameter names one. *)
  (forall ch, In ch (held_chunks (sm_pre (contract_of fc))) ->
     contents_of (fn_contents (fc_program fc)) (ch_version ch) = None) /\
  (forall w c, contents_of (fn_contents (fc_program fc)) w = Some c -> sm_params (contract_of fc) <= c) /\
  (forall n nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
     own_writes (sm_params (contract_of fc)) (sm_pointers (contract_of fc)) (n_op nd) /\
     op_ghost_free (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) (n_op nd)) /\
  (forall n nd np, nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
     exists ow outs,
       node_rule fc (ns_context (np_input np)) (ns_resources (np_input np)) (n_op nd) ow outs /\
       entails I (ns_context (np_input np)) (fun rho => owed_all I rho ow) /\
       forall j ed, nth_error (n_edges nd) j = Some ed ->
         exists s, out_for outs (e_kind ed) = Some s /\
           forall ep, In ep (fc_edges fc) -> ep_node ep = n -> ep_edge ep = j ->
             edge_proof_sound I fc ep s (e_target ed)).

Definition program_wf : Prop := forall fc, In fc (pg_functions P) -> function_wf fc.

(* The edges the checker requires of a node (check_rules.cpp `edges_are`,
   check_call.cpp `edges`): one of each kind its operation may leave by. A
   call may leave exceptionally only where the summary its callee resolves to
   has an exceptional outcome; an Acquire only where it throws. *)
Definition kind_required (f : function) (op : operation) (e : edge_kind) : Prop :=
  match op with
  | OBranch _ => e = ETrue \/ e = EFalse
  | OTestNull _ => e = ENotNull \/ e = ENull
  | OAcquire _ _ st fm _ _ _ mn => e = ENormal \/ (e = EExceptional /\ acquire_throws st fm mn = true)
  | OCall k _ _ _ _ _ =>
      e = ENormal \/
      (e = EExceptional /\ exists t oc, resolve P f k = Some t /\ sm_exceptional (target_summary t) = Some oc)
  | OReturn _ _ | OUnwind | OTerminate => False
  | _ => e = ENormal
  end.

Definition edges_wf (fc : function_certificate) : Prop :=
  forall n nd e, nth_error (fn_nodes (fc_program fc)) n = Some nd -> kind_required (fc_program fc) (n_op nd) e ->
    exists j ed, nth_error (n_edges nd) j = Some ed /\ e_kind ed = e.

(* Every transition but a call's is by a kind the checker requires an edge
   of. *)
Lemma step_kind_required : forall cs f rho M op e rho' M', step I cs rho M op e rho' M' ->
  (forall k args ptrs rs svs prs, op <> OCall k args ptrs rs svs prs) -> kind_required f op e.
Proof.
  intros cs f rho M op e rho' M' St Nc. destruct St; cbn [kind_required];
    first [ reflexivity | (left; reflexivity) | (right; reflexivity)
          | (right; split; [reflexivity|assumption]) | (exfalso; eapply Nc; reflexivity) ].
Qed.

(* The trust assumption on imported and asserted summaries. *)
Definition imports_meet : Prop :=
  forall sm, In sm (pg_imports P) -> meets I (fun _ => imp_defined sm) (fun _ => imp_step sm) 0 sm.

(* ------------------------------------------------------------------------ *)
(* One body, for any behaviour of its callees that meets their summaries.    *)

Section Body.
Context (cd : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (cs : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
              edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

Definition callees_meet (fc : function_certificate) : Prop :=
  forall k t, resolve P (fc_program fc) k = Some t -> meets I cd cs k (target_summary t).

Lemma rule_not_exit : forall tbl G R op ow outs rho M e vs ps' mem' next',
  rule tbl G R op ow outs -> exit_result I rho M op e vs ps' mem' next' -> False.
Proof. intros tbl G R op ow outs rho M e vs ps' mem' next' H. destruct H; cbn [exit_result]; intros C; exact C. Qed.

Lemma call_not_exit : forall tbl fresh k sm G R op ow outs rho M e vs ps' mem' next',
  call_rule_hand tbl fresh k sm G R op ow outs -> exit_result I rho M op e vs ps' mem' next' -> False.
Proof.
  intros tbl fresh k sm G R op ow outs rho M e vs ps' mem' next' H. destruct H; cbn [exit_result]; intros C; exact C.
Qed.

Lemma exit_sound_c : forall tbl keep G R op ow, ((exists ts ps, op = OReturn ts ps) \/ op = OUnwind) ->
  rule_sound_c I cd cs tbl keep G R op ow [].
Proof.
  intros tbl keep G R op ow H iota rho M F Ok V Cn SG _. split.
  - destruct H as [(ts & ps & ->)| ->]; exact Logic.I.
  - intros e rho' M' St. destruct H as [(ts & ps & ->)| ->]; inversion St.
Qed.

(* MEM-016, MEM-019 and MEM-062 for a node: its rule is sound with contents,
   the contract's regions interpreted as before. *)
Lemma node_rule_sound_c : forall fc G R op ow outs, callees_meet fc -> node_rule fc G R op ow outs ->
  rule_sound_c I cd cs (fn_contents (fc_program fc)) (fun r => r < sm_regions (contract_of fc)) G R op ow outs.
Proof.
  intros fc G R op ow outs Mt [(H & B & A)|[(k & t & fresh & Rs & H & Fr)|(H & ->)]].
  - apply rules_sound_c; [exact H|exact B|]. intros res r st f d n s mn E Lt. cbv beta in Lt.
    pose proof (A res r st f d n s mn E). lia.
  - apply (rule_sound_c_mono I cd cs _ (fun r => ~ In r fresh)).
    + intros r Lt Hin. cbv beta in Lt. pose proof (Fr r Hin). lia.
    + exact (call_sound_hand_c I cd cs _ fresh k _ G R op ow outs (Mt k t Rs) H).
  - apply exit_sound_c. exact (exit_rule_op _ _ _ _ H).
Qed.

(* A state that holds no named version has its contents. *)
Lemma contents_unnamed : forall tbl iota (rho : list (val Abs)) M R,
  (forall ch, In ch (held_chunks R) -> contents_of tbl (ch_version ch) = None) -> contents_ok I tbl iota rho M R.
Proof. intros tbl iota rho M R H ch c Hin _ Nm. rewrite (H ch (open_in_held M R ch Hin)) in Nm. discriminate. Qed.

Lemma held_same_linear : forall A B ch, same_linear A B -> In ch (held_chunks B) -> In ch (held_chunks A).
Proof.
  intros A B ch (Pc & _ & Pg) H. unfold held_chunks in *. apply in_app_or in H as [H|H]; apply in_or_app.
  - left. exact (Permutation_in _ (Permutation_sym Pc) H).
  - right. apply in_flat_map in H as (g & Hg & Hc). apply in_flat_map. exists g.
    split; [exact (Permutation_in _ (Permutation_sym Pg) Hg)|exact Hc].
Qed.

(* The invariant of a body run from an entry state: the certificate's
   invariant with contents, the contract's regions interpreted as at entry,
   the parameters and ghosts and the pointer parameters unchanged, every block
   kept, the leaf values of the frame's initialized chunks kept. *)
Definition binv (fc : function_certificate) (vals gh : list (val Abs)) (ps : list pval) (mem : nat -> option allocation)
    (iota : rinterp) (F : frame) (n : nat) (rho : list (val Abs)) (M : machine) : Prop :=
  exists np, nth_error (fc_nodes fc) n = Some np /\ machine_ok M /\
    (exists iota', (forall r, r < sm_regions (contract_of fc) -> iota' r = iota r) /\
                   valid_in I iota' rho M (ns_resources (np_input np)) F /\
                   contents_ok I (fn_contents (fc_program fc)) iota' rho M (ns_resources (np_input np))) /\
    sat I rho (ns_context (np_input np)) /\
    (forall i, i < sm_params (contract_of fc) -> nth i rho dflt = nth i (vals ++ gh) dflt) /\
    (forall i, i < sm_pointers (contract_of fc) -> mc_ptr M i = nth i ps PNull) /\
    mem_keeps mem (mc_mem M) /\ frame_keeps F mem (mc_mem M).

Lemma binv_step : forall fc vals gh ps mem iota F n rho M nd j ed rho1 M1,
  function_wf fc -> callees_meet fc -> binv fc vals gh ps mem iota F n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (n_edges nd) j = Some ed ->
  step I cs rho M (n_op nd) (e_kind ed) rho1 M1 -> stores_named (fn_contents (fc_program fc)) rho M (n_op nd) M1 ->
  binv fc vals gh ps mem iota F (e_target ed) rho1 M1.
Proof.
  intros fc vals gh ps mem iota F n rho M nd j ed rho1 M1 Wf Mt
    (np & Hnp & Ok & (iota' & Ki & V & Cn) & SG & Pa & Pp & Km & Fm) Hn Hj St Sn.
  destruct Wf as (C & _ & _ & _ & _ & _ & _ & Rt & Nodes).
  destruct (Nodes n nd np Hn Hnp) as (ow & outs & Nr & D & Edges).
  pose proof (node_rule_sound_c fc _ _ _ ow outs Mt Nr) as RS.
  destruct (RS iota' rho M F Ok V Cn SG (D rho SG)) as [_ Next].
  destruct (Next _ _ _ St Sn) as (K1 & Fk1 & s & Hs & SG1 & Ok1 & iota1 & K1' & V1 & C1).
  destruct (Edges j ed Hj) as (s' & Hs' & Eps). rewrite Hs in Hs'. injection Hs' as <-.
  destruct (covered_edge_proof fc n nd j ed C Hn Hj) as (ep & Inep & En & Ej).
  pose proof (Eps ep Inep En Ej) as E.
  destruct (ep_infeasible ep) eqn:Inf.
  - exfalso. unfold edge_proof_sound in E. rewrite Inf in E. cbv iota in E. exact (E rho1 SG1).
  - destruct (edge_contents I fc ep s (e_target ed) _ iota1 rho1 M1 E eq_refl Inf SG1 C1) as (npc & Hc & Cc).
    unfold edge_proof_sound in E. rewrite Inf in E. cbv iota in E.
    destruct E as (ow' & R' & npt & Gs & Ht & Ent & Same & Within).
    rewrite Ht in Hc. injection Hc as <-.
    destruct (Ent rho1 SG1) as [Ow' SGt].
    destruct (Rt n nd Hn) as [[Wl Wp] _].
    exists npt. split; [exact Ht|]. split; [exact Ok1|]. split; [|split; [exact SGt|split; [|split; [|split]]]].
    + exists iota1. split; [intros r Hr; rewrite (K1' r Hr); exact (Ki r Hr)|]. split; [|exact Cc].
      apply (valid_in_arrive I iota1 rho1 M1 R' _ F Same Within).
      exact (ghosts_sound I _ _ _ _ _ Gs iota1 rho1 M1 F V1 Ow').
    + intros i Hi. rewrite (step_rho_frame I cs rho M (n_op nd) (e_kind ed) rho1 M1 St i).
      * exact (Pa i Hi).
      * intros Hin. pose proof (Wl i Hin). lia.
    + intros i Hi. rewrite (step_ptr_frame I cs rho M (n_op nd) (e_kind ed) rho1 M1 St i).
      * exact (Pp i Hi).
      * intros Hin. pose proof (Wp i Hin). lia.
    + exact (mem_keeps_trans _ _ _ Km K1).
    + exact (frame_keeps_trans _ _ _ _ Fm Fk1).
Qed.

(* Every prefix of the body run from an entry state where the contract's
   precondition is valid and its preconditions hold, with the ghosts at the
   caller's values: the invariant, and a memory-defined operation. *)
Lemma body_sound : forall fc (vals gh : list (val Abs)) ps mem next iota F,
  function_wf fc -> callees_meet fc -> machine_ok (cmach ps mem next) ->
  valid_in I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  forall m rho M, exec I cs (fc_program fc) 0 (vals ++ gh) (cmach ps mem next) m rho M ->
  binv fc vals gh ps mem iota F m rho M /\
  forall nd, nth_error (fn_nodes (fc_program fc)) m = Some nd -> defined I cd rho M (n_op nd).
Proof.
  intros fc vals gh ps mem next iota F Wf Mt Ok V SG.
  assert (Inv0 : binv fc vals gh ps mem iota F 0 (vals ++ gh) (cmach ps mem next)).
  { destruct Wf as (_ & _ & _ & _ & (np0 & H0 & Inc & Same & Within) & Pre & _ & _ & _).
    exists np0. split; [exact H0|]. split; [exact Ok|]. split; [|split; [|split; [|split; [|split]]]].
    - exists iota. split; [intros; reflexivity|]. split.
      + exact (valid_in_arrive I iota _ _ _ _ F Same Within V).
      + apply contents_unnamed. intros ch Hch. exact (Pre ch (held_same_linear _ _ ch Same Hch)).
    - unfold sat in *. rewrite Forall_forall in *. intros Q HQ. exact (SG Q (Inc Q HQ)).
    - intros i _. reflexivity.
    - intros i _. reflexivity.
    - apply mem_keeps_refl.
    - apply frame_keeps_refl. }
  assert (Gen : forall n r0 M0 m rho M, exec I cs (fc_program fc) n r0 M0 m rho M ->
            binv fc vals gh ps mem iota F n r0 M0 ->
            binv fc vals gh ps mem iota F m rho M /\
            forall nd, nth_error (fn_nodes (fc_program fc)) m = Some nd -> defined I cd rho M (n_op nd)).
  { intros n r0 M0 m rho M X. induction X as [n r0 M0|n r0 M0 nd j ed r1 M1 n2 r2 M2 Hn Hj St Sn X IH]; intros Inv.
    - split; [exact Inv|]. intros nd Hn.
      destruct Inv as (np & Hnp & Ok0 & (iota' & _ & V0 & C0) & SG0 & _).
      destruct Wf as (_ & _ & _ & _ & _ & _ & _ & _ & Nodes).
      destruct (Nodes n nd np Hn Hnp) as (ow & outs & Nr & D & _).
      exact (proj1 (node_rule_sound_c fc _ _ _ ow outs Mt Nr iota' r0 M0 F Ok0 V0 C0 SG0 (D r0 SG0))).
    - apply IH. exact (binv_step fc vals gh ps mem iota F n r0 M0 nd j ed r1 M1 Wf Mt Inv Hn Hj St Sn). }
  intros m rho M X. exact (Gen 0 _ _ m rho M X Inv0).
Qed.

(* A run from the runtime arguments is a run from the arguments and any
   ghosts, at valuations that agree but at the ghosts. *)
Lemma lift_exec : forall fc (vals gh : list (val Abs)) ps mem next,
  function_wf fc -> List.length vals = List.length (sm_logical (contract_of fc)) ->
  List.length gh = List.length (sm_ghosts (contract_of fc)) ->
  forall m rho M, exec I cs (fc_program fc) 0 vals (cmach ps mem next) m rho M ->
  exists rho_g, exec I cs (fc_program fc) 0 (vals ++ gh) (cmach ps mem next) m rho_g M /\
    outside (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) rho rho_g.
Proof.
  intros fc vals gh ps mem next Wf Lv Lg m rho M X.
  pose proof Wf as (_ & _ & _ & _ & _ & _ & Nm & Rt & _).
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

(* MEM-019 for one checked function: a behaviour that ends only as the body
   ends, and is defined wherever the body is, meets the function's contract,
   when every callee of the body meets its summary. *)
Theorem function_meets : forall fc
    (cd' : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop)
    (cs' : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
           edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop) k,
  function_wf fc -> callees_meet fc ->
  (forall vals ps mem next, body_defined cd cs (fc_program fc) vals ps mem next -> cd' k vals ps mem next) ->
  (forall vals ps mem next e vs ps' mem' next', cs' k vals ps mem next e vs ps' mem' next' ->
     body_ends cs (fc_program fc) vals ps mem next e vs ps' mem' next') ->
  meets I cd' cs' k (contract_of fc).
Proof.
  intros fc cd' cs' k Wf Mt Hd Hs vals gh ps mem next iota F Lv Lg Lp Ok V SG.
  pose proof Wf as (_ & Gn & Pn & Ex & _ & _ & _ & Rt & Nodes).
  assert (Gr : forall n nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
            op_ghost_free (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) (n_op nd)).
  { intros n nd Hn. exact (proj2 (Rt n nd Hn)). }
  pose proof (lift_exec fc vals gh ps mem next Wf Lv Lg) as Lift.
  split.
  - apply Hd. intros m rho M nd X Hn. destruct (Lift m rho M X) as (rg & Xg & Og).
    destruct (body_sound fc vals gh ps mem next iota F Wf Mt Ok V SG m rg M Xg) as [_ D].
    pose proof (Gr m nd Hn) as Gf.
    exact (defined_outside I cd _ _ rg rho M (n_op nd) (outside_sym _ _ _ _ Og) Gf (D nd Hn)).
  - intros e vs ps' mem' next' Cs. apply Hs in Cs as (m & rho & M & nd & X & Hn & Res).
    destruct (Lift m rho M X) as (rg & Xg & Og).
    destruct (body_sound fc vals gh ps mem next iota F Wf Mt Ok V SG m rg M Xg)
      as [(np' & Hnp & OkM & (iota' & Ki & VM & _) & SGM & Pa & Pp & Km & Fm) _].
    destruct (Nodes m nd np' Hn Hnp) as (ow & outs & Nr & D & _).
    pose proof (Gr m nd Hn) as Gf.
    pose proof (exit_result_outside I _ _ rho rg M (n_op nd) e vs ps' mem' next' Og Gf Res) as Resg.
    destruct Nr as [(Hr & _)|[(k' & t & fresh & _ & Hc & _)|(Xr & _)]].
    + exfalso. exact (rule_not_exit _ _ _ _ _ _ _ _ _ _ _ _ _ Hr Resg).
    + exfalso. exact (call_not_exit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Resg).
    + destruct (exit_post I (contract_of fc) vals gh ps iota iota' rg M F _ (n_op nd) ow e vs ps' mem' next'
                  Lv Lg Lp Gn Pn Ex Pa Pp Ki VM (D rg SGM) Xr Resg) as (-> & -> & Post).
      split; [exact Km|]. split; [exact Fm|]. split; [exact OkM|exact Post].
Qed.

(* The certificate of a well-formed function is sound with contents
   (ResourceContentsSound.certificate_sound_c) for such callees. *)
Lemma wf_certificate_sound : forall fc, function_wf fc -> callees_meet fc -> certificate_sound_c I cd cs fc.
Proof.
  intros fc Wf Mt n nd np Hn Hnp. destruct Wf as (_ & _ & _ & _ & _ & _ & _ & _ & Nodes).
  destruct (Nodes n nd np Hn Hnp) as (ow & outs & Nr & D & Edges).
  exists ow, outs. split; [|split; [exact D|exact Edges]].
  exact (rule_sound_c_mono I cd cs _ _ (fun _ => False) _ _ _ _ _ (fun r Hr => False_ind _ Hr)
           (node_rule_sound_c fc _ _ _ ow outs Mt Nr)).
Qed.

End Body.

(* ------------------------------------------------------------------------ *)
(* Every depth, then the program.                                            *)

Definition level_meets (n : nat) : Prop :=
  forall f k t, resolve P f k = Some t -> meets I (cdef n f) (cstep n f) k (target_summary t).

Lemma level_zero : level_meets 0.
Proof.
  intros f k t _ vals gh ps mem next iota F _ _ _ _ _ _. split; [exact Logic.I|].
  intros e vs ps' mem' next' C. simpl in C. destruct C.
Qed.

Lemma level_succ : program_wf -> imports_meet -> forall n, level_meets n -> level_meets (S n).
Proof.
  intros Wf Imp n Lv f k t Rs. destruct (resolve_in P f k t Rs) as [Inf Ini].
  destruct t as [fc|sm].
  - apply (function_meets (cdef n (fc_program fc)) (cstep n (fc_program fc)) fc (cdef (S n) f) (cstep (S n) f) k).
    + exact (Wf fc (Inf fc eq_refl)).
    + intros k' t' Rs'. exact (Lv (fc_program fc) k' t' Rs').
    + intros vals ps mem next D. cbn [cdef]. rewrite Rs. exact D.
    + intros vals ps mem next e vs ps' mem' next' C. cbn [cstep] in C. rewrite Rs in C. exact C.
  - intros vals gh ps mem next iota F La Lg Lp Ok V SG.
    destruct (Imp sm (Ini sm eq_refl) vals gh ps mem next iota F La Lg Lp Ok V SG) as [D S0]. split.
    + cbn [cdef]. rewrite Rs. exact D.
    + intros e vs ps' mem' next' C. cbn [cstep] in C. rewrite Rs in C. exact (S0 e vs ps' mem' next' C).
Qed.

Lemma all_levels : program_wf -> imports_meet -> forall n, level_meets n.
Proof. intros Wf Imp n. induction n as [|n IH]; [exact level_zero|exact (level_succ Wf Imp n IH)]. Qed.

(* Every callee, by the program's behaviour, meets the summary it resolves
   to: a function of the program its own contract, an import its summary
   under imports_meet. *)
Theorem program_callees_meet : program_wf -> imports_meet ->
  forall f k t, resolve P f k = Some t -> meets I (pdef f) (pstep f) k (target_summary t).
Proof.
  intros Wf Imp f k t Rs vals gh ps mem next iota F La Lg Lp Ok V SG. split.
  - intros n. exact (proj1 (all_levels Wf Imp n f k t Rs vals gh ps mem next iota F La Lg Lp Ok V SG)).
  - intros e vs ps' mem' next' (n & C).
    exact (proj2 (all_levels Wf Imp n f k t Rs vals gh ps mem next iota F La Lg Lp Ok V SG) e vs ps' mem' next' C).
Qed.

(* MEM-019: a checked function meets its own summary, recursion included. *)
Corollary checked_meets : program_wf -> imports_meet ->
  forall f k fc, resolve P f k = Some (TFunction fc) -> meets I (pdef f) (pstep f) k (contract_of fc).
Proof. intros Wf Imp f k fc Rs. exact (program_callees_meet Wf Imp f k (TFunction fc) Rs). Qed.

(* MEM-023 for the program: every finite prefix of a function's execution,
   calls included, from any state satisfying the certificate's invariant with
   contents (MEM-062), keeps that invariant and the leaf values of the frame's
   initialized chunks, and reaches no undefined operation. *)
Theorem program_prefix_sound : program_wf -> imports_meet ->
  forall fc F n0 rho0 M0 n rho M, In fc (pg_functions P) -> invariant_c I fc F n0 rho0 M0 ->
  exec I (pstep (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  invariant_c I fc F n rho M /\ frame_keeps F (mc_mem M0) (mc_mem M) /\
  forall nd, nth_error (fn_nodes (fc_program fc)) n = Some nd -> defined I (pdef (fc_program fc)) rho M (n_op nd).
Proof.
  intros Wf Imp fc F n0 rho0 M0 n rho M Hin Inv X. pose proof (Wf fc Hin) as Wfc.
  apply (prefix_sound_c I (pdef (fc_program fc)) (pstep (fc_program fc)) fc F n0 rho0 M0 n rho M);
    [exact (proj1 Wfc)| |exact Inv|exact X].
  apply wf_certificate_sound; [exact Wfc|]. intros k t Rs. exact (program_callees_meet Wf Imp _ k t Rs).
Qed.

(* What the rule of a Read rests on: the provenance and the chunk the read
   goes through, the chunk initialized, the result and the saved variable
   naming no version, and the access owed. *)
Lemma rule_read_inv : forall tbl G R t sv p nl v ow outs, rule tbl G R (ORead t sv p nl v) ow outs ->
  exists kc f c, prov_for R p f /\ through R kc f true c /\ ch_state c = Initialized /\
    unnamed tbl t /\ unnamed tbl sv /\ ow = owe_access c f nl.
Proof.
  intros tbl G R t sv p nl v ow outs H. inversion H; subst.
  do 3 eexists. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [eassumption|]. split; [eassumption|reflexivity].
Qed.

(* MEM-062: the value identity a Read establishes. After a Read of one leaf
   at a node an execution of a checked function reaches, through the chunk c
   the node's input holds for the pointer, the variable read equals every
   variable x0 that names the version of c: the two have one value in the
   valuation after the Read, at whatever type T the equality is stated
   (Semantics.holds of PEq compares the two values).

   The statement this replaces concluded `sat I rho1 (read_fact tbl ot t
   (ch_version c) nl)` for some `ot`. That is no value property: `ot := None`
   makes `read_fact` the empty list, which every valuation satisfies. *)
Theorem program_read_fact : program_wf -> imports_meet ->
  forall fc F n0 rho0 M0 n rho M nd np t sv p nl v rho1 M1, In fc (pg_functions P) ->
  invariant_c I fc F n0 rho0 M0 -> exec I (pstep (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> nth_error (fc_nodes fc) n = Some np ->
  n_op nd = ORead t sv p nl v -> step I (pstep (fc_program fc)) rho M (n_op nd) ENormal rho1 M1 ->
  exists kc f c, prov_for (ns_resources (np_input np)) p f /\ through (ns_resources (np_input np)) kc f true c /\
    forall x0 T, contents_of (fn_contents (fc_program fc)) (ch_version c) = Some x0 -> nl = 1 ->
      holds Abs I rho1 (PEq T (Var t) (Var x0)).
Proof.
  intros Wf Imp fc F n0 rho0 M0 n rho M nd np t sv p nl v rho1 M1 Hin Inv X Hn Hnp Op St.
  destruct (program_prefix_sound Wf Imp fc F n0 rho0 M0 n rho M Hin Inv X) as [(np' & Hnp' & Ok & (iota & V & Cn) & SG) _].
  rewrite Hnp in Hnp'. injection Hnp' as <-.
  pose proof (Wf fc Hin) as (_ & _ & _ & _ & _ & _ & _ & _ & Nodes).
  destruct (Nodes n nd np Hn Hnp) as (ow & outs & Nr & D & _).
  rewrite Op in Nr, St. destruct Nr as [(H & _)|[(k' & t' & fresh & _ & Hc & _)|(Xr & _)]].
  - destruct (rule_read_inv _ _ _ _ _ _ _ _ _ _ H) as (kc & f & c & Pf & Th & Si & Ut & Us & Eo).
    exists kc, f, c. split; [exact Pf|]. split; [exact Th|].
    intros x0 T Nm N. pose proof (D rho SG) as OW. cbv beta in OW. rewrite Eo in OW.
    apply (read_contents_at I (pstep (fc_program fc)) (fn_contents (fc_program fc)) (ns_resources (np_input np))
             t sv p nl v kc f c x0 T iota rho M F rho1 M1 V Cn Pf Th Si N Nm); [| |exact OW|exact St].
    + intros E. subst x0. exact (Ut _ Nm).
    + intros E. subst x0. exact (Us _ Nm).
  - inversion Hc.
  - cbn [exit_rule] in Xr. contradiction.
Qed.

(* Model gap (a) closed: in a function whose nodes have the edges the checker
   requires (edges_wf), every transition an execution of a checked function
   takes from a node it reaches is by the kind of one of the node's edges, so
   no run of the semantics ends silently at a missing edge. *)
Theorem program_step_has_edge : program_wf -> imports_meet ->
  forall fc F n0 rho0 M0 n rho M nd e rho1 M1, In fc (pg_functions P) -> edges_wf fc ->
  invariant_c I fc F n0 rho0 M0 -> exec I (pstep (fc_program fc)) (fc_program fc) n0 rho0 M0 n rho M ->
  nth_error (fn_nodes (fc_program fc)) n = Some nd -> step I (pstep (fc_program fc)) rho M (n_op nd) e rho1 M1 ->
  exists j ed, nth_error (n_edges nd) j = Some ed /\ e_kind ed = e.
Proof.
  intros Wf Imp fc F n0 rho0 M0 n rho M nd e rho1 M1 Hin Ew Inv X Hn St.
  apply (Ew n nd e Hn).
  destruct (program_prefix_sound Wf Imp fc F n0 rho0 M0 n rho M Hin Inv X) as [(np & Hnp & Ok & (iota & V & _) & SG) _].
  pose proof (Wf fc Hin) as (_ & _ & _ & _ & _ & _ & _ & _ & Nodes).
  destruct (Nodes n nd np Hn Hnp) as (ow & outs & Nr & D & _).
  destruct Nr as [(H & _)|[(k & t & fresh & Rs & H & _)|(H & _)]].
  - apply (step_kind_required _ _ _ _ _ _ _ _ St). intros k args ptrs rs svs prs E. rewrite E in H. inversion H.
  - pose proof (program_callees_meet Wf Imp _ k t Rs) as Mt.
    destruct (call_rule_hand_op _ _ _ _ _ _ _ _ _ H) as (args & ptrs & rs & svs & prs & Eop).
    destruct (call_kind_hand I _ _ _ _ _ _ _ _ _ _ _ Mt H iota rho M F Ok V SG (D rho SG) e rho1 M1 St)
      as [->|(-> & oc & Eoc)]; rewrite Eop; cbn [kind_required].
    + left. reflexivity.
    + right. split; [reflexivity|]. exists t, oc. split; [exact Rs|exact Eoc].
  - destruct (exit_rule_op _ _ _ _ H) as [(ts & qs & E)|E]; rewrite E in St; inversion St.
Qed.

(* And from an entry state (the contract's precondition valid with a frame,
   its preconditions holding, the ghosts at any values): every operation the
   body reaches at run time, from its runtime arguments only, is
   memory-defined. *)
Theorem entry_prefix_defined : program_wf -> imports_meet ->
  forall fc (vals gh : list (val Abs)) ps mem next iota F, In fc (pg_functions P) ->
  List.length vals = List.length (sm_logical (contract_of fc)) ->
  List.length gh = List.length (sm_ghosts (contract_of fc)) ->
  List.length ps = sm_pointers (contract_of fc) -> machine_ok (cmach ps mem next) ->
  valid_in I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  forall m rho M nd, exec I (pstep (fc_program fc)) (fc_program fc) 0 vals (cmach ps mem next) m rho M ->
  nth_error (fn_nodes (fc_program fc)) m = Some nd -> defined I (pdef (fc_program fc)) rho M (n_op nd).
Proof.
  intros Wf Imp fc vals gh ps mem next iota F Hin La Lg Lp Ok V SG.
  assert (Mt : callees_meet (pdef (fc_program fc)) (pstep (fc_program fc)) fc)
    by (intros k t Rs; exact (program_callees_meet Wf Imp _ k t Rs)).
  pose proof (function_meets (pdef (fc_program fc)) (pstep (fc_program fc)) fc
                (fun _ => body_defined (pdef (fc_program fc)) (pstep (fc_program fc)) (fc_program fc))
                (fun _ => body_ends (pstep (fc_program fc)) (fc_program fc)) 0
                (Wf fc Hin) Mt (fun vals ps mem next D => D) (fun vals ps mem next e vs ps' mem' next' C => C)) as Mf.
  exact (proj1 (Mf vals gh ps mem next iota F La Lg Lp Ok V SG)).
Qed.

(* And the invariant with contents (MEM-062) along that run: at the valuation
   with the ghosts at the caller's values, which agrees with the run's but at
   the ghosts, every reached node's invariant holds, every block and the leaf
   values of the frame's initialized chunks kept. *)
Theorem entry_prefix_sound : program_wf -> imports_meet ->
  forall fc (vals gh : list (val Abs)) ps mem next iota F, In fc (pg_functions P) ->
  List.length vals = List.length (sm_logical (contract_of fc)) ->
  List.length gh = List.length (sm_ghosts (contract_of fc)) -> machine_ok (cmach ps mem next) ->
  valid_in I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
  sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
  forall m rho M, exec I (pstep (fc_program fc)) (fc_program fc) 0 vals (cmach ps mem next) m rho M ->
  exists rho_g, outside (List.length (sm_logical (contract_of fc))) (sm_params (contract_of fc)) rho rho_g /\
    invariant_c I fc F m rho_g M /\ mem_keeps mem (mc_mem M) /\ frame_keeps F mem (mc_mem M).
Proof.
  intros Wf Imp fc vals gh ps mem next iota F Hin La Lg Ok V SG m rho M X.
  assert (Mt : callees_meet (pdef (fc_program fc)) (pstep (fc_program fc)) fc)
    by (intros k t Rs; exact (program_callees_meet Wf Imp _ k t Rs)).
  destruct (lift_exec (pstep (fc_program fc)) fc vals gh ps mem next (Wf fc Hin) La Lg m rho M X) as (rg & Xg & Og).
  destruct (body_sound (pdef (fc_program fc)) (pstep (fc_program fc)) fc vals gh ps mem next iota F (Wf fc Hin) Mt
              Ok V SG m rg M Xg) as [(np & Hnp & OkM & (iota' & _ & VM & CM) & SGM & _ & _ & Km & Fm) _].
  exists rg. split; [exact Og|]. split; [|split; [exact Km|exact Fm]].
  exists np. split; [exact Hnp|]. split; [exact OkM|]. split; [|exact SGM]. exists iota'. split; [exact VM|exact CM].
Qed.

End Program.
