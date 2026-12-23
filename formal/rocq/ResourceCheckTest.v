(* The checking procedure (ResourceCheckProgram) is not vacuous: it accepts,
   by computation, the callee-writes/caller-reads program of
   ResourceProgramTest (poke and keep, its certificates with the chunk
   indices, the call's instantiation and the Require's discharge filled in)
   and a program whose call hands over an unspecified authority with the
   caller's DeleteScalar one and gets it back in that form (MEM-012,
   MEM-014); it refuses a mutant of each with a forged version and one with
   an edge proof missing. It also accepts a call that unwinds where its callee
   throws, and refuses that call without its exceptional edge and a Write
   without an edge, which check_edges alone finds. The mutants pass every test
   of ResourceCheckScope, so it is the core that refuses them. With a sound
   oracle and no Assume, acceptance gives program_wf_s, hence the conclusions
   of ResourceStoredProgram for these programs, and those of ResourceProgram,
   as they store no pointer (ResourceCheckUnstored).

   ResourceCheckStoredTest has the programs that store pointers, and
   ResourceCheckScopeTest a program refused by each test of
   ResourceCheckScope alone. *)

From Stdlib Require Import ZArith List Bool String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceValid ResourceJudgment ResourceProgram
  ResourceCertificateCoverage ResourceStoredProgram ResourceCheck ResourceCheckState ResourceCheckCall
  ResourceCheckScope ResourceCheckProgram ResourceCheckUnstored ResourceProgramTest.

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

(* The signatures of the definitions the terms may apply: none. *)
Definition no_definitions (d : nat) : option (list ty * ty) := None.

Definition accepted (P : program) : bool := check_program no_definitions test_oracle P.

(* Refused, though every test of ResourceCheckScope passes. *)
Definition refused_by_core (P : program) : Prop :=
  accepted P = false /\ failing (scope_tests no_definitions P) = [].

(* ------------------------------------------------------------------------ *)
(* poke and keep (ResourceProgramTest), checked.                             *)

Definition keep_inst : instantiation :=
  {| in_regions := [1]; in_generations := [0]; in_fresh := []; in_versions := [0; 1; 2]; in_logical := [] |}.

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

Definition keep_edge_proofs : list edge_proof :=
  [edge_at 0 []; edge_at 1 []; edge_at 2 []; edge_at 3 []; edge_at 4 [GRevise 1 3]].

Definition keep_checked_cert : function_certificate := {|
  fc_program := keep_fn; fc_nodes := keep_nodes (held [leaf_chunk 1 2; leaf_chunk 0 1] [leaf_prov 0 0]);
  fc_edges := keep_edge_proofs |}.

Definition keep_checked_program : program :=
  {| pg_functions := [poke_checked_cert; keep_checked_cert]; pg_imports := [] |}.

Theorem keep_program_checked : accepted keep_checked_program = true.
Proof. vm_compute. reflexivity. Qed.

(* Mutant: the Read's input claims the leaf poke wrote still at version 0. *)
Definition keep_forged_program : program :=
  {| pg_functions := [poke_checked_cert;
                      {| fc_program := keep_fn;
                         fc_nodes := keep_nodes (held [leaf_chunk 1 0; leaf_chunk 0 1] [leaf_prov 0 0]);
                         fc_edges := keep_edge_proofs |}];
     pg_imports := [] |}.

Theorem keep_forged_refused : refused_by_core keep_forged_program.
Proof. split; vm_compute; reflexivity. Qed.

(* Mutant: the edge proof of the call's edge is missing. *)
Definition keep_missing_edge_program : program :=
  {| pg_functions := [poke_checked_cert;
                      {| fc_program := keep_fn;
                         fc_nodes := keep_nodes (held [leaf_chunk 1 2; leaf_chunk 0 1] [leaf_prov 0 0]);
                         fc_edges := [edge_at 0 []; edge_at 1 []; edge_at 3 []; edge_at 4 [GRevise 1 3]] |}];
     pg_imports := [] |}.

Theorem keep_missing_edge_refused : refused_by_core keep_missing_edge_program.
Proof. split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* A call that hands over an unspecified authority (hand-over alternatives). *)

Definition take_pre : rstate :=
  {| rs_chunks := [leaf_chunk 0 0]; rs_releases := [tk_any]; rs_guarded := []; rs_provs := [leaf_prov 0 0];
     rs_extents := []; rs_null := []; rs_stored := [] |}.
Definition take_post : rstate :=
  {| rs_chunks := [leaf_chunk 0 0]; rs_releases := [tk_any]; rs_guarded := []; rs_provs := [];
     rs_extents := []; rs_null := []; rs_stored := [] |}.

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
   authority back in the DeleteScalar form. Only a custom release names a
   deallocator (ResourceCheckScope.dealloc_wf). *)
Definition tk_delete : release :=
  {| rl_region := 0; rl_form := DeleteScalar; rl_dealloc := ""%string; rl_owned := false |}.

Definition own_pre : rstate :=
  {| rs_chunks := [leaf_chunk 0 0]; rs_releases := [tk_delete]; rs_guarded := []; rs_provs := [leaf_prov 0 0];
     rs_extents := []; rs_null := []; rs_stored := [] |}.
Definition own_post (v : version) : rstate :=
  {| rs_chunks := [leaf_chunk 0 v]; rs_releases := [tk_delete]; rs_guarded := []; rs_provs := [];
     rs_extents := []; rs_null := []; rs_stored := [] |}.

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
  {| in_regions := [0]; in_generations := [0]; in_fresh := []; in_versions := [0]; in_logical := [] |}.

Definition own_cert (v : version) (edges : list edge_proof) : function_certificate := {|
  fc_program := own_fn;
  fc_nodes := [at_node (nstate [] own_pre) None [] (Some own_inst); at_node (nstate [] (own_post v)) None [] None];
  fc_edges := edges |}.

Definition hand_program : program := {| pg_functions := [take_cert; own_cert 0 [edge_at 0 []]]; pg_imports := [] |}.

Theorem hand_program_checked : accepted hand_program = true.
Proof. vm_compute. reflexivity. Qed.

(* Mutant: the state after the call claims the leaf at version 1. *)
Definition hand_forged_program : program :=
  {| pg_functions := [take_cert; own_cert 1 [edge_at 0 []]]; pg_imports := [] |}.

Theorem hand_forged_refused : refused_by_core hand_forged_program.
Proof. split; vm_compute; reflexivity. Qed.

(* Mutant: the call's edge proof is missing. *)
Definition hand_missing_edge_program : program :=
  {| pg_functions := [take_cert; own_cert 0 []]; pg_imports := [] |}.

Theorem hand_missing_edge_refused : refused_by_core hand_missing_edge_program.
Proof. split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* A node without an edge its operation leaves by (check_edges; MEM-016,     *)
(* MEM-019). The certificate of each mutant proves every edge its program    *)
(* has, so check_function accepts all its functions.                         *)

(* Mutant: poke's Write has no edge. *)
Definition stuck_cert : function_certificate := {|
  fc_program := {|
    fn_contract := poke_contract; fn_logical := [zint; zint]; fn_pointers := 1; fn_regions := 1; fn_versions := 3;
    fn_callees := [];
    fn_nodes := [{| n_op := OAssign 0 seven 1; n_edges := goto 1 |};
                 {| n_op := OWrite 0 1 1; n_edges := [] |};
                 {| n_op := OReturn [] []; n_edges := [] |}];
    fn_contents := [(1, 0)] |};
  fc_nodes := fc_nodes poke_checked_cert; fc_edges := [edge_at 0 []] |}.

Definition stuck_program : program := {| pg_functions := [stuck_cert]; pg_imports := [] |}.

Theorem stuck_refused :
  forallb (check_function test_oracle stuck_program) (pg_functions stuck_program) = true /\
  refused_by_core stuck_program.
Proof. split; [|split]; vm_compute; reflexivity. Qed.

(* A contract whose function may also leave by an exception, in the state it
   returns in. *)
Definition throwing (sm : summary) : summary := {|
  sm_symbol := sm_symbol sm; sm_implementation := sm_implementation sm; sm_origin := sm_origin sm;
  sm_logical := sm_logical sm; sm_ghosts := sm_ghosts sm; sm_pointers := sm_pointers sm;
  sm_regions := sm_regions sm; sm_logical_results := sm_logical_results sm;
  sm_pointer_results := sm_pointer_results sm; sm_fresh := sm_fresh sm; sm_pre := sm_pre sm;
  sm_preconditions := sm_preconditions sm; sm_live := sm_live sm; sm_normal := sm_normal sm;
  sm_exceptional := Some (sm_normal sm) |}.

Definition throwing_take_cert : function_certificate := {|
  fc_program := {|
    fn_contract := throwing take_contract; fn_logical := []; fn_pointers := 1; fn_regions := 1; fn_versions := 1;
    fn_callees := []; fn_nodes := [{| n_op := OReturn [] []; n_edges := [] |}]; fn_contents := [] |};
  fc_nodes := [at_node (nstate [] take_pre) None [] None]; fc_edges := [] |}.

(* own, its call leaving by es: node 1 returns, node 2 unwinds. *)
Definition throwing_own_cert (es : list edge) (edges : list edge_proof) : function_certificate := {|
  fc_program := {|
    fn_contract := throwing own_contract; fn_logical := []; fn_pointers := 1; fn_regions := 1; fn_versions := 1;
    fn_callees := [{| cl_symbol := "take"%string; cl_implementation := "take"%string |}];
    fn_nodes := [{| n_op := OCall 0 [] [0] [] [] []; n_edges := es |};
                 {| n_op := OReturn [] []; n_edges := [] |};
                 {| n_op := OUnwind; n_edges := [] |}];
    fn_contents := [] |};
  fc_nodes := [at_node (nstate [] own_pre) None [] (Some own_inst); at_node (nstate [] (own_post 0)) None [] None;
               at_node (nstate [] (own_post 0)) None [] None];
  fc_edges := edges |}.

Definition throwing_program (es : list edge) (edges : list edge_proof) : program :=
  {| pg_functions := [throwing_take_cert; throwing_own_cert es edges]; pg_imports := [] |}.

Definition unwinding_program : program :=
  throwing_program [{| e_kind := ENormal; e_target := 1 |}; {| e_kind := EExceptional; e_target := 2 |}]
    [edge_at 0 []; {| ep_node := 0; ep_edge := 1; ep_infeasible := false; ep_steps := []; ep_discharges := [] |}].

Theorem unwinding_program_checked : accepted unwinding_program = true.
Proof. vm_compute. reflexivity. Qed.

(* Mutant: the call has no exceptional edge. *)
Definition no_unwind_program : program := throwing_program (goto 1) [edge_at 0 []].

Theorem no_unwind_refused :
  forallb (check_function test_oracle no_unwind_program) (pg_functions no_unwind_program) = true /\
  refused_by_core no_unwind_program.
Proof. split; [|split]; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* Acceptance gives the program theorems' premise, and these programs store   *)
(* no pointer.                                                               *)

Theorem keep_checked_wf : forall {Abs : Type} (I : interp Abs), program_wf_s I keep_checked_program.
Proof.
  intros Abs I. exact (check_program_wf I test_oracle (test_oracle_sound I) no_definitions _ keep_program_checked).
Qed.

Theorem hand_checked_wf : forall {Abs : Type} (I : interp Abs), program_wf_s I hand_program.
Proof.
  intros Abs I. exact (check_program_wf I test_oracle (test_oracle_sound I) no_definitions _ hand_program_checked).
Qed.

Theorem checked_programs_unstored :
  forallb program_unstored [keep_checked_program; hand_program; unwinding_program] = true.
Proof. vm_compute. reflexivity. Qed.
