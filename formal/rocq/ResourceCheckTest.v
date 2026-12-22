(* The checking procedure (ResourceCheckProgram) is not vacuous: it accepts,
   by computation, the callee-writes/caller-reads program of
   ResourceProgramTest (poke and keep, its certificates with the chunk
   indices, the call's instantiation and the Require's discharge filled in)
   and a program whose call hands over an unspecified authority with the
   caller's DeleteScalar one and gets it back in that form (MEM-012,
   MEM-014); it refuses a mutant of each with a forged version and one with
   an edge proof missing. With a sound oracle and no Assume, acceptance gives
   program_wf, hence the conclusions of ResourceProgram for these programs. *)

From Stdlib Require Import ZArith List Bool String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceValid ResourceJudgment ResourceProgram
  ResourceCertificateCoverage ResourceCheck ResourceCheckState ResourceCheckCall ResourceCheckProgram
  ResourceProgramTest.

Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* A sound oracle: a proposition of the context, an equality of a term with  *)
(* itself, or an equality through one middle term of two in the context.    *)

Definition chain (G : list prop) (a b : term) : bool :=
  existsb (fun Q => match Q with
                    | PEq _ x c => term_eqb x a &&
                        existsb (fun Q' => match Q' with
                                           | PEq _ c' y => term_eqb c' c && term_eqb y b
                                           | _ => false
                                           end) G
                    | _ => false
                    end) G.

Definition test_oracle (n : nat) (G : list prop) (P : prop) : bool :=
  existsb (prop_eqb P) G || match P with PEq _ a b => term_eqb a b || chain G a b | _ => false end.

Lemma test_oracle_sound : forall {Abs : Type} (I : interp Abs), oracle_sound I test_oracle.
Proof.
  intros Abs I n G P H rho SG. unfold sat in SG. rewrite Forall_forall in SG. unfold test_oracle in H.
  apply orb_true_iff in H as [H|H].
  - apply existsb_exists in H as (Q & HQ & E). apply prop_eqb_eq in E. subst Q. exact (SG P HQ).
  - destruct P as [T a b| | | | | |]; try discriminate H. cbn [holds]. apply orb_true_iff in H as [H|H].
    + apply term_eqb_eq in H. subst b. reflexivity.
    + unfold chain in H. apply existsb_exists in H as (Q & HQ & E).
      destruct Q as [T1 x c| | | | | |]; try discriminate E.
      apply andb_true_iff in E as [E1 E2]. apply term_eqb_eq in E1. subst x.
      apply existsb_exists in E2 as (Q' & HQ' & E'). destruct Q' as [T2 c' y| | | | | |]; try discriminate E'.
      apply andb_true_iff in E' as [E3 E4]. apply term_eqb_eq in E3, E4. subst c' y.
      pose proof (SG _ HQ) as H1. pose proof (SG _ HQ') as H2. cbn [holds] in H1, H2. rewrite H1. exact H2.
Qed.

Definition at_node (s : node_state) (kc : option nat) (ds : list discharge) (inst : option instantiation)
    : node_proof :=
  {| np_input := s; np_discharges := ds; np_chunk := kc; np_instantiation := inst |}.

(* ------------------------------------------------------------------------ *)
(* poke and keep (ResourceProgramTest), checked.                             *)

Definition keep_inst : instantiation :=
  {| in_regions := [1]; in_generations := [0]; in_fresh := []; in_versions := []; in_logical := [] |}.

Definition poke_checked_cert : function_certificate := {|
  fc_program := poke_fn;
  fc_nodes := [at_node (nstate [] (held [leaf_chunk 0 0] [leaf_prov 0 0])) None [] None;
               at_node (nstate [PEq zint (Var 0) seven] (held [leaf_chunk 0 0] [leaf_prov 0 0])) (Some 0) [] None;
               at_node (nstate [] (held [leaf_chunk 0 2] [])) None [] None];
  fc_edges := [edge_at 0 []; edge_at 1 [GRevise 0 2]] |}.

(* keep's nodes; `after_call` the input of the Read, the state poke leaves. *)
Definition keep_nodes (after_call : rstate) : list node_proof :=
  [at_node (nstate [] (held [leaf_chunk 0 0; leaf_chunk 1 0] [leaf_prov 0 0; leaf_prov 1 1])) None [] None;
   at_node (nstate [PEq zint (Var 0) five]
              (held [leaf_chunk 0 0; leaf_chunk 1 0] [leaf_prov 0 0; leaf_prov 1 1])) (Some 0) [] None;
   at_node (nstate [PEq zint (Var 0) five]
              (held [leaf_chunk 1 0; leaf_chunk 0 1] [leaf_prov 0 0; leaf_prov 1 1])) None [] (Some keep_inst);
   at_node (nstate [PEq zint (Var 0) five] after_call) (Some 1) [] None;
   at_node (nstate [PEq zint (Var 0) five; PEq zint (Var 2) (Var 0)]
              (held [leaf_chunk 1 2; leaf_chunk 0 1] [leaf_prov 0 0])) None [FromEvidence 0] None;
   at_node (nstate [] (held [leaf_chunk 1 2; leaf_chunk 0 3] [])) None [] None].

Definition keep_edge_proofs : list edge_proof := [edge_at 0 []; edge_at 1 []; edge_at 2 []; edge_at 3 []; edge_at 4 [GRevise 1 3]].

Definition keep_checked_cert : function_certificate := {|
  fc_program := keep_fn; fc_nodes := keep_nodes (held [leaf_chunk 1 2; leaf_chunk 0 1] [leaf_prov 0 0]);
  fc_edges := keep_edge_proofs |}.

Definition keep_checked_program : program :=
  {| pg_functions := [poke_checked_cert; keep_checked_cert]; pg_imports := [] |}.

Theorem keep_program_checked : check_program test_oracle keep_checked_program = true.
Proof. vm_compute. reflexivity. Qed.

(* Mutant: the Read's input claims the leaf poke wrote still at version 0. *)
Definition keep_forged_program : program :=
  {| pg_functions := [poke_checked_cert;
                      {| fc_program := keep_fn;
                         fc_nodes := keep_nodes (held [leaf_chunk 1 0; leaf_chunk 0 1] [leaf_prov 0 0]);
                         fc_edges := keep_edge_proofs |}];
     pg_imports := [] |}.

Theorem keep_forged_refused : check_program test_oracle keep_forged_program = false.
Proof. vm_compute. reflexivity. Qed.

(* Mutant: the edge proof of the call's edge is missing. *)
Definition keep_missing_edge_program : program :=
  {| pg_functions := [poke_checked_cert;
                      {| fc_program := keep_fn;
                         fc_nodes := keep_nodes (held [leaf_chunk 1 2; leaf_chunk 0 1] [leaf_prov 0 0]);
                         fc_edges := [edge_at 0 []; edge_at 1 []; edge_at 3 []; edge_at 4 [GRevise 1 3]] |}];
     pg_imports := [] |}.

Theorem keep_missing_edge_refused : check_program test_oracle keep_missing_edge_program = false.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* A call that hands over an unspecified authority (hand-over alternatives). *)

Definition take_pre : rstate :=
  {| rs_chunks := [leaf_chunk 0 0]; rs_releases := [tk_any]; rs_guarded := []; rs_provs := [leaf_prov 0 0];
     rs_extents := []; rs_null := [] |}.
Definition take_post : rstate :=
  {| rs_chunks := [leaf_chunk 0 0]; rs_releases := [tk_any]; rs_guarded := []; rs_provs := [];
     rs_extents := []; rs_null := [] |}.

Definition take_contract : summary := {|
  sm_symbol := "take"%string; sm_implementation := "take"%string; sm_origin := SChecked;
  sm_logical := []; sm_ghosts := []; sm_pointers := 1; sm_regions := 1;
  sm_logical_results := []; sm_pointer_results := 0; sm_fresh := 0;
  sm_pre := take_pre; sm_preconditions := []; sm_live := [];
  sm_normal := {| oc_state := take_post; oc_facts := [] |}; sm_exceptional := None |}.

Definition take_fn : function := {|
  fn_contract := take_contract; fn_logical := []; fn_pointers := 1; fn_regions := 1; fn_versions := 1;
  fn_callees := []; fn_nodes := [{| n_op := OReturn [] []; n_edges := [] |}]; fn_contents := [] |}.

Definition take_cert : function_certificate := {|
  fc_program := take_fn; fc_nodes := [at_node (nstate [] take_pre) None [] None]; fc_edges := [] |}.

(* own holds its leaf and a DeleteScalar authority for its region, hands both
   to take, which requires an authority of unspecified form, and gets the
   authority back in the DeleteScalar form. *)
Definition own_pre : rstate :=
  {| rs_chunks := [leaf_chunk 0 0]; rs_releases := [tk_del]; rs_guarded := []; rs_provs := [leaf_prov 0 0];
     rs_extents := []; rs_null := [] |}.
Definition own_post (v : version) : rstate :=
  {| rs_chunks := [leaf_chunk 0 v]; rs_releases := [tk_del]; rs_guarded := []; rs_provs := [];
     rs_extents := []; rs_null := [] |}.

Definition own_contract : summary := {|
  sm_symbol := "own"%string; sm_implementation := "own"%string; sm_origin := SChecked;
  sm_logical := []; sm_ghosts := []; sm_pointers := 1; sm_regions := 1;
  sm_logical_results := []; sm_pointer_results := 0; sm_fresh := 0;
  sm_pre := own_pre; sm_preconditions := []; sm_live := [];
  sm_normal := {| oc_state := own_post 0; oc_facts := [] |}; sm_exceptional := None |}.

Definition own_fn : function := {|
  fn_contract := own_contract; fn_logical := []; fn_pointers := 1; fn_regions := 1; fn_versions := 1;
  fn_callees := [{| cl_symbol := "take"%string; cl_implementation := "take"%string |}];
  fn_nodes := [{| n_op := OCall 0 [] [0] [] [] []; n_edges := goto 1 |};
               {| n_op := OReturn [] []; n_edges := [] |}];
  fn_contents := [] |}.

Definition own_inst : instantiation :=
  {| in_regions := [0]; in_generations := [0]; in_fresh := []; in_versions := []; in_logical := [] |}.

Definition own_cert (v : version) (edges : list edge_proof) : function_certificate := {|
  fc_program := own_fn;
  fc_nodes := [at_node (nstate [] own_pre) None [] (Some own_inst); at_node (nstate [] (own_post v)) None [] None];
  fc_edges := edges |}.

Definition hand_program : program := {| pg_functions := [take_cert; own_cert 0 [edge_at 0 []]]; pg_imports := [] |}.

Theorem hand_program_checked : check_program test_oracle hand_program = true.
Proof. vm_compute. reflexivity. Qed.

(* Mutant: the state after the call claims the leaf at version 1. *)
Definition hand_forged_program : program :=
  {| pg_functions := [take_cert; own_cert 1 [edge_at 0 []]]; pg_imports := [] |}.

Theorem hand_forged_refused : check_program test_oracle hand_forged_program = false.
Proof. vm_compute. reflexivity. Qed.

(* Mutant: the call's edge proof is missing. *)
Definition hand_missing_edge_program : program :=
  {| pg_functions := [take_cert; own_cert 0 []]; pg_imports := [] |}.

Theorem hand_missing_edge_refused : check_program test_oracle hand_missing_edge_program = false.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* Acceptance gives the program theorems' premise.                           *)

Theorem keep_checked_wf : forall {Abs : Type} (I : interp Abs), program_wf I keep_checked_program.
Proof.
  intros Abs I. apply (check_program_wf I test_oracle (test_oracle_sound I) _ keep_program_checked).
  apply no_assume_trusted. vm_compute. reflexivity.
Qed.

Theorem hand_checked_wf : forall {Abs : Type} (I : interp Abs), program_wf I hand_program.
Proof.
  intros Abs I. apply (check_program_wf I test_oracle (test_oracle_sound I) _ hand_program_checked).
  apply no_assume_trusted. vm_compute. reflexivity.
Qed.
