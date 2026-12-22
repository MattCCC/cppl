(* Ghost erasure and the variables an operation writes (docs/SPEC.md MEM-019,
   MEM-020).

   A callee runs from its runtime arguments: the logical parameters and the
   pointer parameters. Its ghost parameters, which the caller instantiates in
   the certificate only, have no runtime value. A checked function's
   contract is verified with the ghosts at the values the caller chose, so its
   execution must not depend on them: no runtime term (an Assign's value, a
   Branch's condition, an Acquire's leaves, an Offset's index, a Call's
   arguments, a Return's results, a Require's proposition, on which the
   program's definedness depends) may mention a ghost parameter, and no
   operation may write one. Under that condition an execution from valuations
   that differ only at the ghost parameters takes the same steps with the
   same memory (exec_outside), and is memory-defined at the same nodes
   (defined_outside).

   step_rho_frame and step_ptr_frame name the logical and pointer variables
   each operation may change. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename ResourceJudgment ResourceUpdate ResourceCall ResourceComposition ResourceExit.

Local Open Scope nat_scope.

(* The logical and pointer variables an operation's transition may change. *)
Definition op_writes (op : operation) : list lvar :=
  match op with
  | OAssign t _ s => [t; s]
  | ORead t sv _ _ _ => [t; sv]
  | OCall _ _ _ rs svs _ => rs ++ svs
  | _ => []
  end.

Definition op_pwrites (op : operation) : list pvar :=
  match op with
  | OAcquire res _ _ _ _ _ _ _ | OBegin res _ _ _ _ _ | OReadPointer res _ _ | OLaunder res _ _ _
  | OOffset res _ _ | OMember res _ _ _ _ | OCopy res _ | ONull res | OReadStored res _ _ _ _ => [res]
  | OCall _ _ _ _ _ prs => prs
  | _ => []
  end.

(* No logical variable in [lo, hi) is mentioned. *)
Definition tfree (lo hi : nat) (t : term) : Prop := forall i, lo <= i < hi -> term_mentions i t = false.
Definition pfree (lo hi : nat) (P : prop) : Prop := forall i, lo <= i < hi -> prop_mentions i P = false.

Definition op_ghost_free (lo hi : nat) (op : operation) : Prop :=
  match op with
  | OAssign _ v _ => tfree lo hi v
  | OBranch c => pfree lo hi c
  | OAcquire _ _ _ _ _ n _ _ => tfree lo hi n
  | OOffset _ _ k => tfree lo hi k
  | OCall _ args _ _ _ _ => Forall (tfree lo hi) args
  | OReturn ts _ => Forall (tfree lo hi) ts
  | ORequire P => pfree lo hi P
  | _ => True
  end.

Lemma map_id_in : forall (A : Type) (f : A -> A) l, (forall x, In x l -> f x = x) -> map f l = l.
Proof.
  intros A f l H. induction l as [|x l IH]; cbn [map]; [reflexivity|].
  rewrite (H x (or_introl eq_refl)). f_equal. apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma rename_term_nil : forall t depth, rename_term_at [] depth t = t.
Proof.
  intros t. induction t using term_ind'; intros depth; cbn [rename_term_at];
    first [ reflexivity
          | (unfold rename_index; cbn [lookup]; destruct (Nat.ltb i depth); reflexivity)
          | (f_equal; apply map_id_in; rewrite Forall_forall in H; intros u Hu; exact (H u Hu depth))
          | (f_equal; [apply IHt1|apply IHt2])
          | (f_equal; apply IHt) ].
Qed.

Lemma rename_prop_nil : forall P depth, rename_prop_at [] depth P = P.
Proof. intros P. induction P; intros depth; cbn [rename_prop_at]; f_equal; auto using rename_term_nil. Qed.

Section Erasure.
Context {Abs : Type} (I : interp Abs).

(* Two valuations that agree outside [lo, hi). *)
Definition outside (lo hi : nat) (rho1 rho2 : list (val Abs)) : Prop :=
  forall i, (i < lo \/ hi <= i)%nat -> nth i rho1 dflt = nth i rho2 dflt.

Lemma outside_sym : forall lo hi rho1 rho2, outside lo hi rho1 rho2 -> outside lo hi rho2 rho1.
Proof. intros lo hi rho1 rho2 O i Hi. symmetry. exact (O i Hi). Qed.

Lemma outside_update : forall lo hi rho1 rho2 i v,
  outside lo hi rho1 rho2 -> outside lo hi (update dflt rho1 i v) (update dflt rho2 i v).
Proof. intros lo hi rho1 rho2 i v O j Hj. rewrite !nth_update. destruct (Nat.eqb j i); [reflexivity|exact (O j Hj)]. Qed.

Lemma outside_save_all : forall rs svs lo hi rho1 rho2, outside lo hi rho1 rho2 -> (forall x, In x rs -> hi <= x) ->
  outside lo hi (save_all rho1 rs svs) (save_all rho2 rs svs).
Proof.
  induction rs as [|t rs IH]; intros [|s svs] lo hi rho1 rho2 O H; cbn [save_all]; try exact O.
  apply IH; [|intros x Hx; apply H; right; exact Hx].
  rewrite (O t (or_intror (H t (or_introl eq_refl)))). apply outside_update. exact O.
Qed.

Lemma outside_assign_all : forall rs vs lo hi rho1 rho2, outside lo hi rho1 rho2 ->
  outside lo hi (assign_all rho1 rs vs) (assign_all rho2 rs vs).
Proof.
  induction rs as [|t rs IH]; intros [|v vs] lo hi rho1 rho2 O; cbn [assign_all]; try exact O.
  apply IH. apply outside_update. exact O.
Qed.

Lemma eval_outside : forall lo hi rho1 rho2 t, outside lo hi rho1 rho2 -> tfree lo hi t ->
  eval Abs I rho1 t = eval Abs I rho2 t.
Proof.
  intros lo hi rho1 rho2 t O Fr. pose proof (eval_rename I [] rho2 rho1 t) as E.
  unfold rename_term in E. rewrite rename_term_nil in E. apply E.
  intros x Mx. cbv beta in Mx. unfold target. cbn [lookup]. apply O.
  destruct (Nat.lt_ge_cases x lo) as [L|L]; [left; exact L|right].
  destruct (Nat.lt_ge_cases x hi) as [H|H]; [|exact H]. rewrite (Fr x (conj L H)) in Mx. discriminate.
Qed.

Lemma map_eval_outside : forall lo hi rho1 rho2 ts, outside lo hi rho1 rho2 -> Forall (tfree lo hi) ts ->
  map (eval Abs I rho1) ts = map (eval Abs I rho2) ts.
Proof.
  intros lo hi rho1 rho2 ts O Fr. apply map_ext_in. intros u Hu. rewrite Forall_forall in Fr.
  exact (eval_outside lo hi rho1 rho2 u O (Fr u Hu)).
Qed.

Lemma value_outside : forall lo hi rho1 rho2 t, outside lo hi rho1 rho2 -> tfree lo hi t ->
  value Abs I rho1 t = value Abs I rho2 t.
Proof. intros lo hi rho1 rho2 t O Fr. unfold value. rewrite (eval_outside lo hi rho1 rho2 t O Fr). reflexivity. Qed.

Lemma holds_outside : forall lo hi rho1 rho2 P, outside lo hi rho1 rho2 -> pfree lo hi P ->
  (holds Abs I rho1 P <-> holds Abs I rho2 P).
Proof.
  intros lo hi rho1 rho2 P O Fr. pose proof (holds_rename I [] rho2 rho1 P) as E.
  unfold rename_prop in E. rewrite rename_prop_nil in E. apply E.
  intros x Mx. cbv beta in Mx. unfold target. cbn [lookup]. apply O.
  destruct (Nat.lt_ge_cases x lo) as [L|L]; [left; exact L|right].
  destruct (Nat.lt_ge_cases x hi) as [H|H]; [|exact H]. rewrite (Fr x (conj L H)) in Mx. discriminate.
Qed.

Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* The variables an operation may change. *)
Lemma step_rho_frame : forall rho M op e rho' M', step I call_step rho M op e rho' M' ->
  forall i, ~ In i (op_writes op) -> nth i rho' dflt = nth i rho dflt.
Proof.
  intros rho M op e rho' M' St i. revert i.
  destruct St as [r0 M0 t v s | r0 M0 c Hc | r0 M0 c Hc | r0 M0 p Hq | r0 M0 p Hq
                 | r0 M0 res r st f d n s mn | r0 M0 res r st f d n s | r0 M0 res r st f d n s mn Ht
                 | r0 M0 res p n s est v b g off l h sp a vals Hq Ha | r0 M0 t sv p n v x Hx | r0 M0 t p v x
                 | r0 M0 p n v b g off l h sp a vals Hq Ha | r0 M0 p n v b g off l h sp a Hq Ha
                 | r0 M0 p f d b g off l h sp a Hq Ha | r0 M0 res p n s b g off l h sp a Hq Ha
                 | r0 M0 res p k b g off l h sp Hq | r0 M0 res p lofs n s b g off l h sp Hq
                 | r0 M0 res src | r0 M0 res | r0 M0 k args ptrs rs svs prs vs ps mem' next' Hc Hl1 Hl2
                 | r0 M0 k args ptrs rs svs prs vs ps mem' next' Hc | r0 M0 R b | r0 M0 P
                 | r0 M0 p lf src v b g off l h sp a Hq Ha | r0 M0 t p lf r v x Hx];
    intros i Hi; cbn [op_writes In] in Hi; try reflexivity.
  - unfold rebind. rewrite !nth_update.
    destruct (Nat.eqb_spec i t) as [E1|N1]; [exfalso; apply Hi; left; symmetry; exact E1|].
    destruct (Nat.eqb_spec i s) as [E2|N2]; [exfalso; apply Hi; right; left; symmetry; exact E2|reflexivity].
  - unfold rebind. rewrite !nth_update.
    destruct (Nat.eqb_spec i t) as [E1|N1]; [exfalso; apply Hi; left; symmetry; exact E1|].
    destruct (Nat.eqb_spec i sv) as [E2|N2]; [exfalso; apply Hi; right; left; symmetry; exact E2|reflexivity].
  - rewrite assign_all_other by (intros H; apply Hi; apply in_or_app; left; exact H).
    apply save_all_other. intros H; apply Hi; apply in_or_app; right; exact H.
  - apply save_all_other. intros H; apply Hi; apply in_or_app; right; exact H.
Qed.

Lemma step_ptr_frame : forall rho M op e rho' M', step I call_step rho M op e rho' M' ->
  forall p, ~ In p (op_pwrites op) -> mc_ptr M' p = mc_ptr M p.
Proof.
  intros rho M op e rho' M' St q. revert q.
  destruct St as [r0 M0 t v s | r0 M0 c Hc | r0 M0 c Hc | r0 M0 p Hp | r0 M0 p Hp
                 | r0 M0 res r st f d n s mn | r0 M0 res r st f d n s | r0 M0 res r st f d n s mn Ht
                 | r0 M0 res p n s est v b g off l h sp a vals Hp Ha | r0 M0 t sv p n v x Hx | r0 M0 t p v x
                 | r0 M0 p n v b g off l h sp a vals Hp Ha | r0 M0 p n v b g off l h sp a Hp Ha
                 | r0 M0 p f d b g off l h sp a Hp Ha | r0 M0 res p n s b g off l h sp a Hp Ha
                 | r0 M0 res p k b g off l h sp Hp | r0 M0 res p lofs n s b g off l h sp Hp
                 | r0 M0 res src | r0 M0 res | r0 M0 k args ptrs rs svs prs vs ps mem' next' Hc Hl1 Hl2
                 | r0 M0 k args ptrs rs svs prs vs ps mem' next' Hc | r0 M0 R b | r0 M0 P
                 | r0 M0 p lf src v b g off l h sp a Hp Ha | r0 M0 t p lf r v x Hx];
    intros q Hq; cbn [op_pwrites In] in Hq;
    first [ reflexivity
          | (rewrite set_ptr_other; [reflexivity|intros E; apply Hq; left; symmetry; exact E])
          | (rewrite set_ptrs_other by exact Hq; reflexivity) ].
Qed.

(* One step from valuations that agree outside [lo, hi), for an operation
   whose runtime terms mention nothing there and which writes nothing below
   hi: the same edge, the same machine, valuations that still agree. *)
Lemma step_outside : forall lo hi rho1 rho2 M op e rho1' M',
  outside lo hi rho1 rho2 -> op_ghost_free lo hi op -> (forall x, In x (op_writes op) -> hi <= x) ->
  step I call_step rho1 M op e rho1' M' ->
  exists rho2', step I call_step rho2 M op e rho2' M' /\ outside lo hi rho1' rho2'.
Proof.
  intros lo hi rho1 rho2 M op e rho1' M' O Gf Wr St. revert O Gf Wr.
  destruct St as [r0 M0 t v s | r0 M0 c Hc | r0 M0 c Hc | r0 M0 p Hp | r0 M0 p Hp
                 | r0 M0 res r st f d n s mn | r0 M0 res r st f d n s | r0 M0 res r st f d n s mn Ht
                 | r0 M0 res p n s est v b g off l h sp a vals Hp Ha | r0 M0 t sv p n v x Hx | r0 M0 t p v x
                 | r0 M0 p n v b g off l h sp a vals Hp Ha | r0 M0 p n v b g off l h sp a Hp Ha
                 | r0 M0 p f d b g off l h sp a Hp Ha | r0 M0 res p n s b g off l h sp a Hp Ha
                 | r0 M0 res p k b g off l h sp Hp | r0 M0 res p lofs n s b g off l h sp Hp
                 | r0 M0 res src | r0 M0 res | r0 M0 k args ptrs rs svs prs vs ps mem' next' Hc Hl1 Hl2
                 | r0 M0 k args ptrs rs svs prs vs ps mem' next' Hc | r0 M0 R b | r0 M0 P
                 | r0 M0 p lf src v b g off l h sp a Hp Ha | r0 M0 t p lf r v x Hx];
    intros O Gf Wr; cbn [op_ghost_free op_writes] in Gf, Wr.
  - exists (rebind rho2 t s (eval Abs I rho2 v)). split; [apply StepAssign|].
    unfold rebind. rewrite (eval_outside lo hi r0 rho2 v O Gf).
    rewrite (O t (or_intror (Wr t (or_introl eq_refl)))). apply outside_update, outside_update, O.
  - exists rho2. split; [apply StepBranchTrue; exact (proj1 (holds_outside lo hi r0 rho2 c O Gf) Hc)|exact O].
  - exists rho2. split; [|exact O]. apply StepBranchFalse. intros H2. apply Hc.
    exact (proj2 (holds_outside lo hi r0 rho2 c O Gf) H2).
  - exists rho2. split; [apply StepTestNotNull; exact Hp|exact O].
  - exists rho2. split; [apply StepTestNull; exact Hp|exact O].
  - exists rho2. split; [|exact O]. rewrite (value_outside lo hi r0 rho2 n O Gf). apply StepAcquire.
  - exists rho2. split; [apply StepAcquireNull|exact O].
  - exists rho2. split; [apply StepAcquireThrow; exact Ht|exact O].
  - exists rho2. split; [eapply StepBegin; eassumption|exact O].
  - exists (rebind rho2 t sv x). split; [apply StepRead; exact Hx|]. unfold rebind.
    rewrite (O t (or_intror (Wr t (or_introl eq_refl)))). apply outside_update, outside_update, O.
  - exists rho2. split; [apply StepReadPointer|exact O].
  - exists rho2. split; [eapply StepWrite; eassumption|exact O].
  - exists rho2. split; [eapply StepEnd; eassumption|exact O].
  - exists rho2. split; [eapply StepRelease; eassumption|exact O].
  - exists rho2. split; [eapply StepLaunder; eassumption|exact O].
  - exists rho2. split; [|exact O]. rewrite (value_outside lo hi r0 rho2 k O Gf). eapply StepOffset; eassumption.
  - exists rho2. split; [eapply StepMember; eassumption|exact O].
  - exists rho2. split; [apply StepCopy|exact O].
  - exists rho2. split; [apply StepNull|exact O].
  - exists (assign_all (save_all rho2 rs svs) rs vs). split.
    + apply StepCallNormal; [|exact Hl1|exact Hl2]. rewrite <- (map_eval_outside lo hi r0 rho2 args O Gf). exact Hc.
    + apply outside_assign_all, outside_save_all; [exact O|]. intros x Hx. apply Wr. apply in_or_app. left. exact Hx.
  - exists (save_all rho2 rs svs). split.
    + apply StepCallExceptional with (vs := vs) (ps := ps). rewrite <- (map_eval_outside lo hi r0 rho2 args O Gf). exact Hc.
    + apply outside_save_all; [exact O|]. intros x Hx. apply Wr. apply in_or_app. left. exact Hx.
  - exists rho2. split; [apply StepAssume|exact O].
  - exists rho2. split; [apply StepRequire|exact O].
  - exists rho2. split; [eapply StepStore; eassumption|exact O].
  - exists rho2. split; [apply StepReadStored; exact Hx|exact O].
Qed.

Lemma defined_outside : forall lo hi rho1 rho2 M op, outside lo hi rho1 rho2 -> op_ghost_free lo hi op ->
  defined I call_defined rho1 M op -> defined I call_defined rho2 M op.
Proof.
  intros lo hi rho1 rho2 M op O Gf D. destruct op; cbn [defined op_ghost_free] in *; try exact D;
    first [ match goal with |- context [value Abs I rho2 ?t] =>
              rewrite <- (value_outside lo hi rho1 rho2 t O Gf); exact D end
          | match goal with |- context [map (eval Abs I rho2) ?a] =>
              rewrite <- (map_eval_outside lo hi rho1 rho2 a O Gf); exact D end
          | exact (proj1 (holds_outside lo hi rho1 rho2 _ O Gf) D) ].
Qed.

Lemma exit_result_outside : forall lo hi rho1 rho2 M op e vs ps' mem' next',
  outside lo hi rho1 rho2 -> op_ghost_free lo hi op ->
  exit_result I rho1 M op e vs ps' mem' next' -> exit_result I rho2 M op e vs ps' mem' next'.
Proof.
  intros lo hi rho1 rho2 M op e vs ps' mem' next' O Gf X.
  destruct op; cbn [exit_result op_ghost_free] in *; try exact X.
  destruct X as (E1 & E2 & E3). split; [exact E1|]. split; [|exact E3].
  rewrite E2. apply (map_eval_outside lo hi rho1 rho2); assumption.
Qed.

(* A store at a named version stores the same value from valuations that
   agree outside [lo, hi) when no variable there names contents. *)
Lemma stores_named_outside : forall tbl lo hi rho1 rho2 M op M', outside lo hi rho1 rho2 ->
  (forall w c, contents_of tbl w = Some c -> c < lo \/ hi <= c) ->
  stores_named tbl rho1 M op M' -> stores_named tbl rho2 M op M'.
Proof.
  intros tbl lo hi rho1 rho2 M op M' O Hn S.
  destruct op; cbn [stores_named] in *; try exact S;
    try (match goal with |- context [match ?st with _ => _ end] => destruct st end; try exact S);
    intros c Hc; rewrite <- (O c (Hn _ _ Hc)); exact (S c Hc).
Qed.

(* A whole execution prefix: from valuations that agree outside [lo, hi),
   in a function whose every node is ghost-free and writes nothing below hi,
   and none of whose named variables (MEM-062) is in [lo, hi), the same nodes
   are reached with the same machines. *)
Lemma exec_outside : forall g lo hi n rho1 M m rho1' M',
  (forall n nd, nth_error (fn_nodes g) n = Some nd ->
     op_ghost_free lo hi (n_op nd) /\ forall x, In x (op_writes (n_op nd)) -> hi <= x) ->
  (forall w c, contents_of (fn_contents g) w = Some c -> c < lo \/ hi <= c) ->
  exec I call_step g n rho1 M m rho1' M' -> forall rho2, outside lo hi rho1 rho2 ->
  exists rho2', exec I call_step g n rho2 M m rho2' M' /\ outside lo hi rho1' rho2'.
Proof.
  intros g lo hi n rho1 M m rho1' M' Hg Hc X.
  induction X as [n0 r0 M0|n0 r0 M0 nd j ed r1 M1 n2 r2 M2 Hn Hj St Sn X IH]; intros rr O.
  - exists rr. split; [apply ExecRefl|exact O].
  - destruct (Hg n0 nd Hn) as [Gf Wr].
    destruct (step_outside lo hi r0 rr M0 (n_op nd) (e_kind ed) r1 M1 O Gf Wr St) as (r1' & St' & O1).
    destruct (IH r1' O1) as (r3 & X' & O3). exists r3. split; [|exact O3].
    eapply ExecStep; [exact Hn|exact Hj|exact St'|exact (stores_named_outside _ lo hi r0 rr M0 _ M1 O Hc Sn)|exact X'].
Qed.

End Erasure.
