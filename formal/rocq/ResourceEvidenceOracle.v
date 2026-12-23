(* The oracle of the resource checker, from the logical evidence (SPEC.md 32.7,
   MEM-020; RFC 0031 MSP-035, MSP-049; TRUST.md TCB-RES-005).

   ResourceCheckProgram.check_program takes the discharges by evidence from an
   oracle. The checker of resource/src/check.cpp answers for one: evidence
   obligation n discharges a proposition P owed under a context G in a function
   whose logical variables have the types tys exactly when the obligation
   states the closure

       forall x_{k-1} : T_{k-1}. ... forall x_0 : T_0. G_0 -> (G_1 -> ... -> P)

   (check.cpp closure, is_closure), rests on no premise, and the kernel accepts
   its proof. This module states that oracle over the model's kernel
   (ReplayExecution.replay_execution_check, the procedure the extracted evidence
   checker runs) and proves what its answer gives:

     closure_holds_iff     the closure holds at the empty valuation exactly when
                           P holds at every valuation of the types tys that
                           satisfies G;
     evidence_oracle_typed a true answer gives P at every such valuation, in
                           every model of the kernel's context;
     evidence_uses_typed   and where each obligation is used by functions of one
                           list of logical types (owners_exact), that list is
                           the using function's.

   What it does NOT give is ResourceCheckProgram.oracle_sound, which asks for P
   at every valuation satisfying G, of the types or not. A closure quantifies
   over the values of its types only, and typed_closure_not_total exhibits one
   that holds in every interpretation while its proposition fails at a
   valuation outside the type. The conclusions of ResourceCheckProgram
   (checked_prefix_sound and the others) are stated for every valuation and so
   do not follow for this oracle. ResourceCheckTyped proves them for it over
   the executions whose variables have values of their types, and that a step
   keeps the types where a Read gives a value of the type it is read at
   (TRUST.md TCB-RES-010). *)
From Stdlib Require Import ZArith List Bool String.
Import ListNotations.
From CppL Require Import Syntax Semantics Certificate Checker Linear ReplayExecution Resource ResourceValid
  ResourceCheckState.

(* check.cpp closure: the context's members as premises, the first outermost,
   then one binder for each logical variable, the last outermost. *)
Definition closure (tys : list ty) (G : list prop) (P : prop) : prop :=
  fold_left (fun Q T => PAll T Q) tys (fold_right PImp P G).

Section Closure.
Context {Abs : Type} (I : interp Abs).

Lemma premises_hold : forall rho G P,
  holds Abs I rho (fold_right PImp P G) <-> (sat I rho G -> holds Abs I rho P).
Proof.
  intros rho G P. unfold sat. induction G as [|Q G IH]; cbn [fold_right holds].
  - split; [intros H _; exact H|intros H; apply H; constructor].
  - split.
    + intros H S. apply IH; [apply H; exact (Forall_inv S)|exact (Forall_inv_tail S)].
    + intros H HQ. apply IH. intro HG. apply H. constructor; assumption.
Qed.

Lemma binders_hold : forall tys rho0 Q,
  holds Abs I rho0 (fold_left (fun Q T => PAll T Q) tys Q) <->
  forall vs, Forall2 (dom Abs I) tys vs -> holds Abs I (vs ++ rho0) Q.
Proof.
  induction tys as [|T tys IH]; intros rho0 Q; cbn [fold_left].
  - split; [intros H vs F; inversion F; subst; exact H|intros H; exact (H [] (Forall2_nil _))].
  - rewrite IH. split.
    + intros H vs F. inversion F as [|T' v tys' ws Dv Fw]; subst. cbn [app]. exact (H ws Fw v Dv).
    + intros H ws Fw v Dv. exact (H (v :: ws) (Forall2_cons _ _ Dv Fw)).
Qed.

(* The closure holds exactly when the proposition holds at every valuation of
   the types that satisfies the context. *)
Theorem closure_holds_iff : forall tys G P,
  holds Abs I [] (closure tys G P) <->
  forall rho, Forall2 (dom Abs I) tys rho -> sat I rho G -> holds Abs I rho P.
Proof.
  intros tys G P. unfold closure. rewrite binders_hold. split.
  - intros H rho F S. specialize (H rho F). rewrite app_nil_r in H. exact (proj1 (premises_hold _ _ _) H S).
  - intros H rho F. rewrite app_nil_r. apply premises_hold. exact (H rho F).
Qed.

End Closure.

(* A closure that holds in every interpretation while its proposition fails at
   a valuation satisfying the (empty) context: x = convert_z(x) over an
   eight-bit x, at a float. An oracle that accepts every proven closure is
   therefore not sound at every valuation. *)
Lemma typed_closure_not_total :
  let P := PEq (TInt 0 true) (Var 0) (Prim OConvert 0 true [Var 0]) in
  forall (Abs : Type) (I : interp Abs),
    holds Abs I [] (closure [TInt 8 false] [] P) /\
    exists rho, sat I rho [] /\ ~ holds Abs I rho P.
Proof.
  intros P Abs I. split.
  - intros v [z [E _]]. subst v. reflexivity.
  - exists [VF Binary32 FloatOps.FNaN]. split; [constructor|]. cbn. discriminate.
Qed.

(* ------------------------------------------------------------------------ *)
(* The oracle.                                                               *)

(* What the evidence holds for an obligation: its goal and its proof where it
   rests on no premise and carries a proof, None otherwise (an assumption, or
   an obligation proven relative to premises, discharges nothing here). *)
Definition evidence_entries : Type := list (option (prop * evid Certificate.certificate)).

(* decide is the kernel's check of a proof against a proposition; owner gives
   the logical types of the function that uses an obligation. *)
Definition evidence_oracle (decide : prop -> evid Certificate.certificate -> bool) (os : evidence_entries)
    (owner : nat -> option (list ty)) (n : nat) (G : list prop) (P : prop) : bool :=
  match owner n, nth_error os n with
  | Some tys, Some (Some (Q, e)) => prop_eqb Q (closure tys G P) && decide Q e
  | _, _ => false
  end.

Theorem evidence_oracle_typed : forall (C : context) (M : model C) os owner n G P,
  evidence_oracle (replay_execution_check C) os owner n G P = true ->
  exists tys, owner n = Some tys /\
    forall rho, Forall2 (dom (m_carrier C M) (m_interp C M)) tys rho -> sat (m_interp C M) rho G ->
      holds (m_carrier C M) (m_interp C M) rho P.
Proof.
  intros C M os owner n G P H. unfold evidence_oracle in H.
  destruct (owner n) as [tys|]; [|discriminate H].
  destruct (nth_error os n) as [[[Q e]|]|]; try discriminate H.
  apply andb_true_iff in H as [E K]. apply prop_eqb_eq in E. subst Q.
  exists tys. split; [reflexivity|].
  apply closure_holds_iff. exact (replay_execution_check_sound C M _ e K).
Qed.

(* ------------------------------------------------------------------------ *)
(* Which function uses an obligation.                                        *)

Definition discharge_ids (ds : list discharge) : list nat :=
  flat_map (fun d => match d with FromEvidence n => [n] | FromContext _ => [] end) ds.

(* The obligations a function's node proofs and edge proofs name. *)
Definition evidence_uses (fc : function_certificate) : list nat :=
  flat_map (fun np => discharge_ids (np_discharges np)) (fc_nodes fc) ++
  flat_map (fun ep => discharge_ids (ep_discharges ep)) (fc_edges fc).

(* The logical types of the first function that names obligation n. *)
Fixpoint evidence_owner (fs : list function_certificate) (n : nat) : option (list ty) :=
  match fs with
  | [] => None
  | fc :: rest =>
      if existsb (Nat.eqb n) (evidence_uses fc) then Some (fn_logical (fc_program fc)) else evidence_owner rest n
  end.

(* Every function that names an obligation has the logical types of its owner. *)
Definition owners_exact (fs : list function_certificate) : bool :=
  forallb (fun fc =>
    forallb (fun n => match evidence_owner fs n with
                      | Some tys => list_eqb ty_eqb tys (fn_logical (fc_program fc))
                      | None => false
                      end) (evidence_uses fc)) fs.

Lemma owners_exact_use : forall fs fc n, owners_exact fs = true -> In fc fs -> In n (evidence_uses fc) ->
  evidence_owner fs n = Some (fn_logical (fc_program fc)).
Proof.
  intros fs fc n H Hfc Hn. unfold owners_exact in H. rewrite forallb_forall in H.
  specialize (H fc Hfc). rewrite forallb_forall in H. specialize (H n Hn).
  destruct (evidence_owner fs n) as [tys|]; [|discriminate H].
  apply (list_eqb_eq ty ty_eqb ty_eqb_eq) in H. subst tys. reflexivity.
Qed.

(* A discharge by evidence in a function gives the proposition at every
   valuation of that function's logical types that satisfies the context. *)
Theorem evidence_uses_typed : forall (C : context) (M : model C) os fs fc n G P,
  owners_exact fs = true -> In fc fs -> In n (evidence_uses fc) ->
  evidence_oracle (replay_execution_check C) os (evidence_owner fs) n G P = true ->
  forall rho, Forall2 (dom (m_carrier C M) (m_interp C M)) (fn_logical (fc_program fc)) rho ->
    sat (m_interp C M) rho G -> holds (m_carrier C M) (m_interp C M) rho P.
Proof.
  intros C M os fs fc n G P Ex Hfc Hn H.
  destruct (evidence_oracle_typed C M os _ n G P H) as (tys & O & S).
  rewrite (owners_exact_use fs fc n Ex Hfc Hn) in O. inversion O; subst tys. exact S.
Qed.
