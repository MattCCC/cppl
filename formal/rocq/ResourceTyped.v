(* Executions over values of the variables' types (docs/SPEC.md MEM-020,
   MEM-023, MEM-062; docs/TRUST.md TCB-RES-005, TCB-RES-010).

   A proof that discharges what an operation owes is about the values of the
   function's logical types (ResourceEvidenceOracle.closure_holds_iff). It says
   nothing of a valuation outside them, so its answer may be used only where an
   execution reaches valuations of the types. This module says which executions
   do, and proves that a step keeps the types:

     of_types            values of a list of types, one each;
     respects            what the kernel's typing asks of an interpretation;
                         every model of the kernel's context gives it
                         (model_respects);
     op_typed,           the types of the terms an operation evaluates and of
     call_typed          the variables it writes, as the checker tests them;
     read_typed          the one thing a step is asked for: a Read whose value's
                         type is not proven here gives a value of the type of
                         the variable it reads into;
     exec_t              ResourceComposition.exec with read_typed at each step.

   What read_typed is. Memory holds an integer at each leaf and the calculus
   gives an object no type, so ResourceStep lets a Read of a machine integer
   give a value outside its range and a Read of several leaves give any value.
   In C++ a Read gives a value of the object's type ([basic.fundamental],
   [conv.lval]), and the lowering reads into a variable of that type; that the
   program's Reads are such is the condition, part of the correspondence of
   docs/TRUST.md TCB-RES-010. It is not asked where the model proves it
   (read_tied, read_step_typed): of one leaf read into an unbounded integer,
   and of one leaf at a version named by a variable of the type read into
   (MEM-062), whose value the leaf holds. For any other single leaf of an
   integer type it asks the range of the integer the leaf holds and nothing
   else (read_typed_range). Where every Read is one of the first two, exec_t is
   exec (exec_tied).

   A valuation of the types gives every variable a value, the locals included
   before they are assigned; so a body starts at its arguments followed by any
   values of the types of its other variables (ResourceTypedProgram), and not
   at the integer 0 for each, which is no value of some types. Where every
   other variable is of an integer type that holds 0 the start of
   ResourceProgram is one of these (exec_t_zeros). *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing Linear Resource ResourceTerms ResourceModel ResourceValid
  ResourceStep ResourceRename ResourceJudgment ResourceComposition ResourceErasure ResourceContents ResourceStored
  ResourceStoredRules.

Local Open Scope nat_scope.

(* Two variables of one type. *)
Definition same_typed (tys : list ty) (x y : lvar) : Prop :=
  exists T, nth_error tys x = Some T /\ nth_error tys y = Some T.

(* The types of what an operation of the function f evaluates and writes
   (ResourceCheckScope.op_tests, return_tests): an Assign's value is of its
   target's type, an old value is saved in a variable of its type, a Return's
   results are of the contract's. *)
Definition op_typed (sig : nat -> option (list ty * ty)) (f : function) (op : operation) : Prop :=
  match op with
  | OAssign t v s =>
      same_typed (fn_logical f) t s /\
      exists T, nth_error (fn_logical f) t = Some T /\ type_of sig (fn_logical f) v = Some T
  | ORead t s _ _ _ => same_typed (fn_logical f) t s
  | OReturn ts _ =>
      Forall2 (fun u T => type_of sig (fn_logical f) u = Some T) ts (sm_logical_results (fn_contract f))
  | _ => True
  end.

(* And of a call by the summary sm at the ghost arguments gh
   (ResourceCheckScope.call_tests). *)
Definition call_typed (sig : nat -> option (list ty * ty)) (tys : list ty) (sm : summary) (gh : list term)
    (op : operation) : Prop :=
  match op with
  | OCall _ args _ rs svs _ =>
      Forall2 (fun u T => type_of sig tys u = Some T) args (sm_logical sm) /\
      Forall2 (fun u T => type_of sig tys u = Some T) gh (sm_ghosts sm) /\
      Forall2 (fun r T => nth_error tys r = Some T) rs (sm_logical_results sm) /\
      (forall x y, In (x, y) (combine rs svs) -> same_typed tys x y)
  | _ => True
  end.

(* A Read of n leaves at version v into t whose value's type is proven
   (read_step_typed): of one leaf, into an unbounded integer or at a version
   that a variable of t's type names. *)
Definition read_tied (tbl : list (version * lvar)) (tys : list ty) (t : lvar) (n : nat) (v : version) : bool :=
  Nat.eqb n 1 &&
  (teq (nth_error tys t) (TInt 0 true) ||
   match contents_of tbl v, nth_error tys t with
   | Some x, Some T => teq (nth_error tys x) T
   | _, _ => false
   end).

Section Typed.
Context {Abs : Type} (I : interp Abs).

Definition of_types (tys : list ty) (vs : list (val Abs)) : Prop := Forall2 (dom Abs I) tys vs.

(* Typing.type_sound's hypotheses: an observation, an element and a
   definition's result are of the types the kernel gives them. *)
Definition respects (sig : nat -> option (list ty * ty)) : Prop :=
  (forall id obs i v T, ty_ok (TValue id obs) = true -> dom Abs I (TValue id obs) v -> nth_error obs i = Some T ->
     dom Abs I T (i_proj Abs I (TValue id obs) i v)) /\
  (forall D X U v x, ty_ok D = true -> element_result D X = Some U -> dom Abs I D v -> dom Abs I X x ->
     dom Abs I U (i_elem Abs I D v x)) /\
  (forall d ps R args, sig d = Some (ps, R) -> Forall2 (dom Abs I) ps args -> dom Abs I R (i_call Abs I d args)).

Lemma of_types_nth : forall tys rho i T, of_types tys rho -> nth_error tys i = Some T -> dom Abs I T (nth i rho dflt).
Proof. intros tys rho i T H N. exact (env_nth Abs I tys rho i T H N). Qed.

Lemma of_types_eval : forall sig tys rho t T, respects sig -> of_types tys rho -> type_of sig tys t = Some T ->
  dom Abs I T (eval Abs I rho t).
Proof.
  intros sig tys rho t T (Pr & El & Ca) H E. exact (type_sound sig Abs I Pr El Ca t tys rho T H E).
Qed.

Lemma of_types_map : forall sig tys rho ts Ts, respects sig -> of_types tys rho ->
  Forall2 (fun u T => type_of sig tys u = Some T) ts Ts -> of_types Ts (map (eval Abs I rho) ts).
Proof.
  intros sig tys rho ts Ts Re H F. unfold of_types. induction F as [|u T ts Ts E F IH]; cbn [map]; constructor.
  - exact (of_types_eval sig tys rho u T Re H E).
  - exact IH.
Qed.

(* ------------------------------------------------------------------------ *)
(* What a step writes, of the types.                                         *)

Lemma of_types_update : forall tys rho i T v, of_types tys rho -> nth_error tys i = Some T -> dom Abs I T v ->
  of_types tys (update dflt rho i v).
Proof.
  unfold of_types. induction tys as [|U tys IH]; intros rho i T v H N D.
  - destruct i; discriminate N.
  - inversion H as [|U' x tys' rho' Dx Hr]; subst. destruct i as [|i]; cbn [nth_error] in N; cbn [update].
    + injection N as ->. constructor; [exact D|exact Hr].
    + constructor; [exact Dx|exact (IH rho' i T v Hr N D)].
Qed.

Lemma of_types_rebind : forall tys rho t s T v, of_types tys rho -> nth_error tys t = Some T ->
  nth_error tys s = Some T -> dom Abs I T v -> of_types tys (rebind rho t s v).
Proof.
  intros tys rho t s T v H Nt Ns D. unfold rebind. apply (of_types_update tys _ t T v); [|exact Nt|exact D].
  exact (of_types_update tys rho s T _ H Ns (of_types_nth tys rho t T H Nt)).
Qed.

Lemma of_types_save_all : forall tys ts ss rho, of_types tys rho ->
  (forall x y, In (x, y) (combine ts ss) -> same_typed tys x y) -> of_types tys (save_all rho ts ss).
Proof.
  intros tys ts. induction ts as [|t ts IH]; intros ss rho H S; [exact H|]. destruct ss as [|s ss]; [exact H|].
  cbn [save_all]. destruct (S t s (or_introl eq_refl)) as (T & Tt & Ts). apply IH.
  - exact (of_types_update tys rho s T _ H Ts (of_types_nth tys rho t T H Tt)).
  - intros x y Hin. exact (S x y (or_intror Hin)).
Qed.

Lemma of_types_assign_all : forall tys ts Ts, Forall2 (fun t T => nth_error tys t = Some T) ts Ts ->
  forall vs rho, of_types tys rho -> of_types Ts vs -> of_types tys (assign_all rho ts vs).
Proof.
  intros tys ts Ts F. induction F as [|t T ts Ts Nt F IH]; intros vs rho H V.
  - inversion V; subst. exact H.
  - inversion V as [|T' v Ts' vs' Dv Vs]; subst. cbn [assign_all]. apply IH; [|exact Vs].
    exact (of_types_update tys rho t T v H Nt Dv).
Qed.

(* ------------------------------------------------------------------------ *)
(* The type of a value read.                                                 *)

Definition read_typed (tbl : list (version * lvar)) (tys : list ty) (op : operation) (rho' : list (val Abs)) : Prop :=
  match op with
  | ORead t _ _ n v =>
      read_tied tbl tys t n v = false -> forall T, nth_error tys t = Some T -> dom Abs I T (nth t rho' dflt)
  | _ => True
  end.

Section Steps.
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* Of one leaf read into a variable of an integer type, what read_typed asks is
   the range of the integer the leaf holds. *)
Theorem read_typed_range : forall rho M t sv p v e rho' M' w s b g off lo hi st a,
  step I call_step rho M (ORead t sv p 1 v) e rho' M' ->
  mc_ptr M p = PAddr b g off lo hi st -> mc_mem M b = Some a ->
  (dom Abs I (TInt w s) (nth t rho' dflt) <-> tin_range w s (lf_value (al_leaf a off))).
Proof.
  intros rho M t sv p v e rho' M' w s b g off lo hi st a St Hp Ha.
  destruct (step_read_value_inv I call_step _ _ _ _ _ _ _ _ _ _ St) as (_ & _ & x & Rx & ->).
  rewrite nth_rebind_target, (Rx eq_refl b g off lo hi st a Hp Ha). split.
  - intros (z & E & Rz). injection E as ->. exact Rz.
  - intros Rz. exists (lf_value (al_leaf a off)). split; [reflexivity|exact Rz].
Qed.

(* A Read keeps the types, through the chunk c the state holds at the version
   read. *)
Theorem read_step_typed : forall tbl tys R t sv p n v kc f c iota rho M F e rho' M',
  of_types tys rho -> same_typed tys t sv ->
  valid_in I iota rho M R F -> contents_ok I tbl iota rho M R ->
  prov_for R p f -> through R kc f true c -> ch_state c = Initialized -> ch_version c = v ->
  unnamed tbl t -> unnamed tbl sv -> owed_all I rho (owe_access c f n) ->
  access_ok M p (Z.of_nat n) (fun s => s = Initialized) ->
  step I call_step rho M (ORead t sv p n v) e rho' M' -> read_typed tbl tys (ORead t sv p n v) rho' ->
  of_types tys rho'.
Proof.
  intros tbl tys R t sv p n v kc f c iota rho M F e rho' M' H (T & Nt & Ns) V Cn Pf Th Si Ev Ut Us OW Ac St Rt.
  pose proof St as St0. destruct (step_read_value_inv I call_step _ _ _ _ _ _ _ _ _ _ St) as (-> & _ & x & Rx & E).
  assert (Ex : nth t rho' dflt = x) by (rewrite E; apply nth_rebind_target).
  assert (Dx : dom Abs I T x).
  { cbn [read_typed] in Rt. destruct (read_tied tbl tys t n v) eqn:Ti; [|rewrite <- Ex; exact (Rt eq_refl T Nt)].
    unfold read_tied in Ti. apply andb_true_iff in Ti as [N1 Ti]. apply Nat.eqb_eq in N1.
    apply orb_true_iff in Ti as [Ti|Ti].
    - apply teq_true in Ti. rewrite Nt in Ti. injection Ti as ->.
      destruct Ac as (b & g & off & lo & hi & s & a & Hp & Ha & _).
      rewrite (Rx N1 b g off lo hi s a Hp Ha). exists (lf_value (al_leaf a off)). split; [reflexivity|exact Logic.I].
    - destruct (contents_of tbl v) as [x0|] eqn:Nm; [|discriminate Ti]. rewrite Nt in Ti. apply teq_true in Ti.
      assert (Xt : x0 <> t) by (intros ->; exact (Ut v Nm)).
      assert (Xs : x0 <> sv) by (intros ->; exact (Us v Nm)). rewrite <- Ev in Nm.
      pose proof (read_contents_at I call_step tbl R t sv p n v kc f c x0 T iota rho M F rho' M' V Cn Pf Th Si N1 Nm
                    Xt Xs OW St0) as Q.
      cbn [holds eval] in Q. rewrite Ex, E in Q. rewrite nth_rebind_other in Q by assumption. rewrite Q.
      exact (of_types_nth tys rho x0 T H Ti). }
  rewrite E. exact (of_types_rebind tys rho t sv T x H Nt Ns Dx).
Qed.

(* ------------------------------------------------------------------------ *)
(* Executions whose Reads give values of the types.                          *)

Inductive exec_t (g : function) : nat -> list (val Abs) -> machine -> nat -> list (val Abs) -> machine -> Prop :=
| ExecTRefl : forall n rho M, exec_t g n rho M n rho M
| ExecTStep : forall n rho M nd j ed rho1 M1 n2 rho2 M2,
    nth_error (fn_nodes g) n = Some nd -> nth_error (n_edges nd) j = Some ed ->
    step I call_step rho M (n_op nd) (e_kind ed) rho1 M1 ->
    stores_named (fn_contents g) rho M (n_op nd) M1 ->
    read_typed (fn_contents g) (fn_logical g) (n_op nd) rho1 ->
    exec_t g (e_target ed) rho1 M1 n2 rho2 M2 -> exec_t g n rho M n2 rho2 M2.

(* Each is an execution of ResourceComposition, *)
Lemma exec_t_exec : forall g n rho M m rho' M', exec_t g n rho M m rho' M' -> exec I call_step g n rho M m rho' M'.
Proof.
  intros g n rho M m rho' M' X. induction X as [n rho M|n rho M nd j ed rho1 M1 n2 rho2 M2 Hn Hj St Sn _ _ IH].
  - apply ExecRefl.
  - exact (ExecStep I call_step g n rho M nd j ed rho1 M1 n2 rho2 M2 Hn Hj St Sn IH).
Qed.

(* and the other way round where the type of every value read is proven. *)
Theorem exec_tied : forall g,
  (forall n nd t sv p nl v, nth_error (fn_nodes g) n = Some nd -> n_op nd = ORead t sv p nl v ->
     read_tied (fn_contents g) (fn_logical g) t nl v = true) ->
  forall n rho M m rho' M', exec I call_step g n rho M m rho' M' -> exec_t g n rho M m rho' M'.
Proof.
  intros g Ti n rho M m rho' M' X. induction X as [n rho M|n rho M nd j ed rho1 M1 n2 rho2 M2 Hn Hj St Sn _ IH].
  - apply ExecTRefl.
  - refine (ExecTStep g n rho M nd j ed rho1 M1 n2 rho2 M2 Hn Hj St Sn _ IH).
    destruct (n_op nd) as [| | | | |t sv p nl v| | | | | | | | | | | | | | | | |] eqn:Op; try exact Logic.I.
    intros E. rewrite (Ti n nd t sv p nl v Hn Op) in E. discriminate E.
Qed.

(* ResourceErasure.exec_outside: valuations that agree outside [lo, hi) take
   the same steps, where nothing there is evaluated, written or named. *)
Lemma exec_t_outside : forall g lo hi n rho1 M m rho1' M',
  (forall n nd, nth_error (fn_nodes g) n = Some nd ->
     op_ghost_free lo hi (n_op nd) /\ forall x, In x (op_writes (n_op nd)) -> hi <= x) ->
  (forall w c, contents_of (fn_contents g) w = Some c -> c < lo \/ hi <= c) ->
  exec_t g n rho1 M m rho1' M' -> forall rho2, outside lo hi rho1 rho2 ->
  exists rho2', exec_t g n rho2 M m rho2' M' /\ outside lo hi rho1' rho2'.
Proof.
  intros g lo hi n rho1 M m rho1' M' Hg Hc X.
  induction X as [n0 r0 M0|n0 r0 M0 nd j ed r1 M1 n2 r2 M2 Hn Hj St Sn Rt X IH]; intros rr O.
  - exists rr. split; [apply ExecTRefl|exact O].
  - destruct (Hg n0 nd Hn) as [Gf Wr].
    destruct (step_outside I call_step lo hi r0 rr M0 (n_op nd) (e_kind ed) r1 M1 O Gf Wr St) as (r1' & St' & O1).
    destruct (IH r1' O1) as (r3 & X' & O3). exists r3. split; [|exact O3].
    refine (ExecTStep g n0 rr M0 nd j ed r1' M1 n2 r3 M2 Hn Hj St' _ _ X').
    + exact (stores_named_outside _ lo hi r0 rr M0 _ M1 O Hc Sn).
    + destruct (n_op nd) as [| | | | |t sv p nl v| | | | | | | | | | | | | | | | |] eqn:Op; try exact Logic.I.
      intros Ti T Nt. rewrite <- (O1 t (or_intror (Wr t (or_introl eq_refl)))). exact (Rt Ti T Nt).
Qed.

(* ------------------------------------------------------------------------ *)
(* The start of ResourceProgram: the arguments, and 0 for every other        *)
(* variable.                                                                 *)

Definition holds_zero (T : ty) : bool := match T with TInt w s => tin_rangeb w s 0 | _ => false end.

Lemma of_types_zeros : forall tys, forallb holds_zero tys = true -> of_types tys (repeat dflt (List.length tys)).
Proof.
  unfold of_types. induction tys as [|T tys IH]; intros H; cbn [List.length repeat]; constructor.
  - cbn [forallb] in H. apply andb_true_iff in H as [H _]. destruct T as [w s| | |]; try discriminate H.
    exists 0%Z. split; [reflexivity|exact (proj1 (tin_rangeb_iff w s 0) H)].
  - cbn [forallb] in H. apply andb_true_iff in H as [_ H]. exact (IH H).
Qed.

Lemma op_ghost_free_none : forall lo op, op_ghost_free lo lo op.
Proof.
  intros lo op.
  assert (T : forall t, tfree lo lo t) by (intros t i Hi; lia).
  assert (Q : forall P, pfree lo lo P) by (intros P i Hi; lia).
  destruct op; cbn [op_ghost_free]; auto; apply Forall_forall; intros t _; exact (T t).
Qed.

Theorem exec_t_zeros : forall g vals k n M m rho M', exec_t g n vals M m rho M' ->
  exists rho', exec_t g n (vals ++ repeat dflt k) M m rho' M' /\ forall i, nth i rho' dflt = nth i rho dflt.
Proof.
  intros g vals k n M m rho M' X.
  assert (O : outside 0 0 vals (vals ++ repeat dflt k)).
  { intros i _. destruct (Nat.lt_ge_cases i (List.length vals)) as [L|L].
    - rewrite app_nth1 by exact L. reflexivity.
    - rewrite app_nth2 by exact L. rewrite nth_repeat. apply nth_overflow. exact L. }
  destruct (exec_t_outside g 0 0 n vals M m rho M'
              (fun n' nd _ => conj (op_ghost_free_none 0 (n_op nd)) (fun x _ => Nat.le_0_l x))
              (fun w c _ => or_intror (Nat.le_0_l c)) X _ O) as (rho' & X' & O').
  exists rho'. split; [exact X'|]. intros i. symmetry. exact (O' i (or_intror (Nat.le_0_l i))).
Qed.

End Steps.

(* ------------------------------------------------------------------------ *)
(* A state means the same at valuations that agree on what it mentions.      *)

Lemma rename_chunk_nil : forall c, rename_chunk [] c = c.
Proof.
  intros [[r g lo hi] q st v]. unfold rename_chunk, rename_term.
  cbn [ch_fp fp_region fp_gen fp_lo fp_hi ch_perm ch_state ch_version]. rewrite !rename_term_nil. reflexivity.
Qed.

Lemma rename_prov_nil : forall p, rename_prov [] p = p.
Proof.
  intros [q r g off lo hi st]. unfold rename_prov, rename_term.
  cbn [pv_ptr pv_region pv_gen pv_off pv_lo pv_hi pv_stride]. rewrite !rename_term_nil. reflexivity.
Qed.

Lemma rename_extent_nil : forall e, rename_extent [] e = e.
Proof.
  intros [r n st]. unfold rename_extent, rename_term. cbn [ex_region ex_leaves ex_storage].
  rewrite rename_term_nil. reflexivity.
Qed.

Lemma map_same : forall (A : Type) (f : A -> A) l, (forall x, f x = x) -> map f l = l.
Proof. intros A f l H. exact (map_id_in A f l (fun x _ => H x)). Qed.

Lemma rename_guarded_nil : forall g, rename_guarded [] g = g.
Proof.
  intros [p pv cs ts xs]. unfold rename_guarded. cbn [gd_ptr gd_prov gd_chunks gd_releases gd_extents].
  rewrite rename_prov_nil, (map_same _ _ cs rename_chunk_nil), (map_same _ _ xs rename_extent_nil). reflexivity.
Qed.

Lemma rename_stored_nil : forall s, rename_stored [] s = s.
Proof.
  intros [h o n w]. unfold rename_stored. cbn [sd_holder sd_opened sd_nullness sd_owns].
  rewrite rename_chunk_nil. reflexivity.
Qed.

Lemma rename_state_nil : forall R, rename_state [] R = R.
Proof.
  intros [cs ts gs ps xs ns ss]. unfold rename_state.
  cbn [rs_chunks rs_releases rs_guarded rs_provs rs_extents rs_null rs_stored].
  rewrite (map_same _ _ cs rename_chunk_nil), (map_same _ _ gs rename_guarded_nil), (map_same _ _ ps rename_prov_nil),
    (map_same _ _ xs rename_extent_nil), (map_same _ _ ss rename_stored_nil). reflexivity.
Qed.

Lemma rename_context_nil : forall G, rename_context [] G = G.
Proof. intros G. exact (map_same _ _ G (fun Q => rename_prop_nil Q 0)). Qed.

Lemma valid_s_mentions : forall iota rho rho' M R F,
  (forall x, state_mentions R x = true \/ holders_mention R x = true -> nth x rho' dflt = nth x rho dflt) ->
  valid_s I iota rho M R F -> valid_s I iota rho' M R F.
Proof.
  intros iota rho rho' M R F Ag (cs & ts & So & V). exists cs, ts. split.
  - rewrite <- (map_id (rs_stored R)) in So |- *.
    refine (stored_ok_maps I (fun s => s) (fun s => s) iota rho M iota rho' M (rs_stored R) cs ts So _ _ _).
    + intros s Hs. rewrite <- (rename_chunk_nil (sd_holder s)) at 1. apply ichunk_rename. intros x Mx.
      apply Ag. right. exact (existsb_in _ (fun s0 => chunk_mentions x (sd_holder s0)) _ _ Hs Mx).
    + intros s v hc ht _ Hp. exact Hp.
    + intros c _ _ i _ a Ha. exists a. split; [exact Ha|reflexivity].
  - rewrite <- (rename_state_nil R). apply (valid_in_rename I iota [] rho rho' M R _); [|exact V].
    intros x Mx. exact (Ag x (or_introl Mx)).
Qed.

Lemma sat_mentions : forall rho rho' G,
  (forall x, context_mentions G x = true -> nth x rho' dflt = nth x rho dflt) -> sat I rho G -> sat I rho' G.
Proof.
  intros rho rho' G Ag SG. rewrite <- (rename_context_nil G). apply (proj2 (sat_rename I [] rho rho' G Ag)). exact SG.
Qed.

End Typed.

(* A model of the kernel's context respects the context's signatures. *)
Theorem model_respects : forall (C : context) (M : model C), respects (m_interp C M) (c_sig C).
Proof. intros C M. split; [exact (m_proj_ok C M)|split; [exact (m_elem_ok C M)|exact (m_call_ok C M)]]. Qed.
