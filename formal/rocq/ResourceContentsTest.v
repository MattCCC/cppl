(* Non-vacuity of ResourceContents (docs/SPEC.md MEM-062): one block of one
   initialized leaf holding 7, a whole chunk over it at version 0, a pointer
   to it, and a valuation in which variable 1 holds 7. With the table naming
   version 0 by variable 1, read_contents applies to a read of that leaf; with
   the table naming version 1 by variable 1, write_contents applies to a
   write of that leaf at version 1. *)

From Stdlib Require Import ZArith List Bool Lia String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceRename ResourceJudgment ResourceUpdate ResourceAccessSound ResourceContents.

Open Scope Z_scope.

Definition a7 : allocation :=
  {| al_live := true; al_storage := Automatic; al_form := ScopeEnd; al_dealloc := ""%string; al_size := 1;
     al_leaf := fun _ => {| lf_gen := 0%nat; lf_state := Initialized; lf_value := 7 |} |}.

Definition M0 : machine :=
  {| mc_ptr := fun _ => PAddr 0%nat 0%nat 0 0 1 1%nat;
     mc_mem := fun b => if Nat.eqb b 0 then Some a7 else None; mc_next := 1%nat |}.

Definition ch0 (v : version) : chunk :=
  {| ch_fp := {| fp_region := 0%nat; fp_gen := 0%nat; fp_lo := integer 0; fp_hi := integer 1 |};
     ch_perm := whole; ch_state := Initialized; ch_version := v |}.

Definition f0 : provenance :=
  {| pv_ptr := 0%nat; pv_region := 0%nat; pv_gen := 0%nat; pv_off := integer 0; pv_lo := integer 0;
     pv_hi := integer 1; pv_stride := 1%nat |}.

Definition R0 (v : version) : rstate :=
  {| rs_chunks := [ch0 v]; rs_releases := []; rs_guarded := []; rs_provs := [f0]; rs_extents := [];
     rs_null := []; rs_stored := [] |}.

Definition iota0 : rinterp := fun _ => (0%nat, 0%nat).

Local Open Scope nat_scope.

Section ContentsTest.
Context {Abs : Type} (I : interp Abs).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

Definition rho0 : list (val Abs) := [VZ 0%Z; VZ 7%Z].

Lemma valid0 : forall v, valid_in I iota0 rho0 M0 (R0 v) no_frame.
Proof.
  intros v. split.
  - split; [|split; [|split]].
    + constructor; [|constructor]. exists a7. cbn.
      split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [intros; reflexivity|].
      split; [exact perm_ok_whole|]. intros i Hi. split; reflexivity.
    + intros b i. pose proof (pvalue_pos whole perm_ok_whole) as P. rewrite pvalue_whole in P.
      cbn [eff_chunks rs_chunks rs_guarded R0 open_chunks flat_map map app fr_chunks no_frame load ichunk cc_perm ch_perm ch0].
      destruct (coversb _ _ _); rewrite ?pvalue_whole; lia.
    + constructor.
    + constructor.
  - split; [|split; [|split]]; [|constructor|constructor|constructor].
    constructor; [|constructor]. unfold prov_holds. split; [reflexivity|]. cbn [f0 pv_lo pv_off pv_hi]. rewrite !value_integer'. lia.
Qed.

Lemma prov0 : prov_for (R0 0) 0 f0.
Proof. split; [left; reflexivity|reflexivity]. Qed.

Lemma through0 : forall v gen, through (R0 v) 0 f0 gen (ch0 v).
Proof. intros v gen. split; [reflexivity|split; [reflexivity|intros _; reflexivity]]. Qed.

Lemma access0 : forall v, owed_all I rho0 (owe_access (ch0 v) f0 1).
Proof. intros v. unfold owed_all. cbn. repeat constructor. Qed.

(* Version 0 named by variable 1, which holds 7: the chunk's leaf holds 7. *)
Lemma contents0 : contents_ok I [(0%nat, 1%nat)] iota0 rho0 M0 (R0 0).
Proof.
  intros ch c Hin St Nm i Hi. cbn in Hin. destruct Hin as [<-|[]]. cbn in Nm. injection Nm as <-.
  exists a7. split; reflexivity.
Qed.

(* A read of that leaf into variable 2, saving into 3, gives 2 = 1. *)
Theorem read_instance : forall T,
  step I call_step rho0 M0 (ORead 2 3 0 1 0) ENormal (rebind rho0 2 3 (VZ 7%Z)) M0 /\
  holds Abs I (rebind rho0 2 3 (VZ 7%Z)) (PEq T (Var 2) (Var 1)).
Proof.
  intros T.
  assert (S : step I call_step rho0 M0 (ORead 2 3 0 1 0) ENormal (rebind rho0 2 3 (VZ 7%Z)) M0).
  { apply StepRead. intros _ b g off lo hi s a P A. cbn in P. injection P as <- <- <- <- <- <-.
    cbn in A. injection A as <-. reflexivity. }
  split; [exact S|].
  exact (read_contents I call_step [(0%nat, 1%nat)] (R0 0) 2 3 0 1 0 0 f0 (ch0 0) 1 T iota0 rho0 M0 no_frame _ _
           (valid0 0) contents0 prov0 (through0 0 true) eq_refl eq_refl eq_refl eq_refl
           ltac:(discriminate) ltac:(discriminate) (access0 0) S).
Qed.

(* Version 1 named by variable 1: the unnamed chunk at version 0 has no
   contents to keep, and a write of 7 at version 1 establishes them. *)
Lemma contents1 : contents_ok I [(1%nat, 1%nat)] iota0 rho0 M0 (R0 0).
Proof. intros ch c Hin St Nm i Hi. cbn in Hin. destruct Hin as [<-|[]]. cbn in Nm. discriminate. Qed.

Theorem write_instance :
  contents_ok I [(1%nat, 1%nat)] iota0 rho0
    (update_mem M0 0 (write_leaves a7 0%Z (0 + Z.of_nat 1)%Z Initialized (fun _ => 7%Z)))
    (replace_taken (R0 0) 0 (restate (ch0 0) (written (ch0 0) f0 1) 1)).
Proof.
  apply (write_contents I call_step [(1%nat, 1%nat)] (R0 0) 0 1 1 0 f0 (ch0 0) iota0 rho0 M0 no_frame rho0
           _ (valid0 0) contents1 prov0 (through0 0 true) eq_refl (access0 0)).
  - intros x0 _. split; [reflexivity|]. unfold owed_all. cbn. repeat constructor.
  - eapply StepWrite; reflexivity.
  - cbn [stores_named]. intros c Hc. cbn in Hc. injection Hc as <-.
    intros b g off lo hi s a' P A. cbn in P. injection P as <- <- <- <- <- <-.
    cbn in A. injection A as <-. reflexivity.
Qed.

End ContentsTest.
