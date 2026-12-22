(* Non-vacuity of ResourceProgram (docs/SPEC.md MEM-019, MEM-023): a
   concrete program of two checked functions whose certificates are well
   formed, so checked_meets applies to it, and executions that its behaviour
   actually has.

   `ident` returns its argument: contract  x : z  |-  result = x. `main` calls
   `ident` with 5 into a result variable (saving it in a second variable) and
   returns. Every node is derived: main's call by the call rule against
   ident's contract, both Returns by the exit rule; the call's normal edge
   arrives at the next node's input. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceRename ResourceJudgment ResourceUpdate ResourceLocalSound ResourceCertificateCoverage ResourceComposition
  ResourceInstance ResourceCall ResourceExit ResourceErasure ResourceProgram ResourceCheck ResourceHandOver.

Local Open Scope nat_scope.

Definition zint : ty := TInt 0 true.

Definition ident_contract : summary := {|
  sm_symbol := "ident"%string; sm_implementation := "ident"%string; sm_origin := SChecked;
  sm_logical := [zint]; sm_ghosts := []; sm_pointers := 0; sm_regions := 0;
  sm_logical_results := [zint]; sm_pointer_results := 0; sm_fresh := 0;
  sm_pre := empty_state; sm_preconditions := []; sm_live := [];
  sm_normal := {| oc_state := empty_state; oc_facts := [PEq zint (Var 1) (Var 0)] |};
  sm_exceptional := None |}.

Definition ident_return : node := {| n_op := OReturn [Var 0] []; n_edges := [] |}.

Definition ident_fn : function := {|
  fn_contract := ident_contract; fn_logical := [zint]; fn_pointers := 0; fn_regions := 0; fn_versions := 0;
  fn_callees := []; fn_nodes := [ident_return]; fn_contents := [] |}.

Definition ident_node0 : node_proof :=
  {| np_input := nstate [] empty_state; np_discharges := []; np_chunk := None; np_instantiation := None |}.

Definition ident_cert : function_certificate := {| fc_program := ident_fn; fc_nodes := [ident_node0]; fc_edges := [] |}.

Definition main_contract : summary := {|
  sm_symbol := "main"%string; sm_implementation := "main"%string; sm_origin := SChecked;
  sm_logical := []; sm_ghosts := []; sm_pointers := 0; sm_regions := 0;
  sm_logical_results := []; sm_pointer_results := 0; sm_fresh := 0;
  sm_pre := empty_state; sm_preconditions := []; sm_live := [];
  sm_normal := {| oc_state := empty_state; oc_facts := [] |};
  sm_exceptional := None |}.

Definition five : term := Lit 0 true 5.

Definition main_call : operation := OCall 0 [five] [] [0] [1] [].

Definition main_fn : function := {|
  fn_contract := main_contract; fn_logical := [zint; zint]; fn_pointers := 0; fn_regions := 0; fn_versions := 0;
  fn_callees := [{| cl_symbol := "ident"%string; cl_implementation := "ident"%string |}];
  fn_nodes := [{| n_op := main_call; n_edges := [{| e_kind := ENormal; e_target := 1 |}] |};
               {| n_op := OReturn [] []; n_edges := [] |}]; fn_contents := [] |}.

Definition after_call : node_state :=
  call_normal ident_contract [] ([five] ++ []) [] [0] [1] [] [] [] [] empty_state.

Definition main_node0 : node_proof :=
  {| np_input := nstate [] empty_state; np_discharges := []; np_chunk := None; np_instantiation := None |}.
Definition main_node1 : node_proof :=
  {| np_input := after_call; np_discharges := []; np_chunk := None; np_instantiation := None |}.
Definition main_edge : edge_proof :=
  {| ep_node := 0; ep_edge := 0; ep_infeasible := false; ep_steps := []; ep_discharges := [] |}.

Definition main_cert : function_certificate :=
  {| fc_program := main_fn; fc_nodes := [main_node0; main_node1]; fc_edges := [main_edge] |}.

Definition test_program : program := {| pg_functions := [ident_cert; main_cert]; pg_imports := [] |}.

Lemma resolve_ident : resolve test_program main_fn 0 = Some (TFunction ident_cert).
Proof. reflexivity. Qed.

Section Test.
Context {Abs : Type} (I : interp Abs).

Definition no_defined (sm : summary) (vals : list (val Abs)) (ps : list pval) (mem : nat -> option allocation)
    (next : nat) : Prop := True.
Definition no_step (sm : summary) (vals : list (val Abs)) (ps : list pval) (mem : nat -> option allocation)
    (next : nat) (e : edge_kind) (vs : list (val Abs)) (ps' : list pval) (mem' : nat -> option allocation)
    (next' : nat) : Prop := False.

Lemma ident_wf : function_wf I test_program ident_cert.
Proof.
  split; [reflexivity|]. split; [constructor|]. split; [repeat split; constructor|].
  split; [intros oc H; discriminate|].
  split.
  { exists ident_node0. split; [reflexivity|]. split; [intros x Hx; destruct Hx|].
    split; [repeat split; constructor|repeat split; intros x Hx; destruct Hx]. }
  split; [intros ch Hch; cbn in Hch; destruct Hch|].
  split; [intros w c H; discriminate H|].
  split.
  - intros n nd Hn. destruct n as [|n]; [|destruct n; cbn in Hn; discriminate].
    cbn in Hn. injection Hn as <-. split; [split; intros x Hx; destruct Hx|].
    cbn. constructor; [|constructor]. intros i Hi. lia.
  - intros n nd np Hn Hnp. destruct n as [|n]; [|destruct n; cbn in Hn; discriminate].
    cbn in Hn, Hnp. injection Hn as <-. injection Hnp as <-.
    exists (map (fun P => Some (subst_prop (params_ml (sm_params ident_contract) ++ [Var 0]) 0 P))
              (oc_facts (sm_normal ident_contract))), [].
    split; [right; right; split; [|reflexivity]|split].
    + exists []. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [repeat split; constructor|]. split; [repeat split; intros x Hx; destruct Hx|reflexivity].
    + intros rho _. unfold owed_all. constructor; [cbn; reflexivity|constructor].
    + intros j ed Hj. destruct j; cbn in Hj; discriminate.
Qed.

Lemma main_wf : function_wf I test_program main_cert.
Proof.
  split; [reflexivity|]. split; [constructor|]. split; [repeat split; constructor|].
  split; [intros oc H; discriminate|].
  split.
  { exists main_node0. split; [reflexivity|]. split; [intros x Hx; destruct Hx|].
    split; [repeat split; constructor|repeat split; intros x Hx; destruct Hx]. }
  split; [intros ch Hch; cbn in Hch; destruct Hch|].
  split; [intros w c H; discriminate H|].
  split.
  - intros n nd Hn. destruct n as [|[|n]]; cbn in Hn; [| |destruct n; cbn in Hn; discriminate]; injection Hn as <-.
    + split; [split; intros x _; cbn; lia|]. cbn. constructor; [|constructor]. intros i Hi. lia.
    + split; [split; intros x Hx; destruct Hx|]. cbn. constructor.
  - intros n nd np Hn Hnp. destruct n as [|[|n]]; cbn in Hn, Hnp; [| |destruct n; cbn in Hn; discriminate];
      injection Hn as <-; injection Hnp as <-.
    + exists [], [(ENormal, after_call);
                  (EExceptional, call_thrown ident_contract [] ([five] ++ []) [] [0] [1] [] [] [] [] empty_state)].
      split; [|split].
      * right. left. exists 0, (TFunction ident_cert), []. split; [reflexivity|]. split; [|intros r []].
        apply call_rule_with_hand; [|cbn; constructor|cbn; constructor].
        apply (RCallWith [] [] 0 ident_contract [] empty_state [five] [] [0] [1] [] [] [] [] empty_state);
          try reflexivity.
        -- constructor.
        -- repeat split; constructor.
        -- repeat split; constructor.
        -- repeat split; constructor.
        -- intros oc H; discriminate.
        -- constructor; [intros H; destruct H|constructor].
        -- constructor; [intros H; destruct H|constructor].
        -- constructor.
        -- constructor.
        -- intros s [<-|[]]. split; [intros [H|[]]; discriminate|]. repeat split.
        -- intros p [].
        -- intros f [].
        -- repeat split; constructor.
        -- repeat split; cbn; constructor.
        -- repeat split; intros x Hx; cbn in Hx; destruct Hx.
        -- apply call_contents_nil.
      * intros rho _. constructor.
      * intros j ed Hj. destruct j as [|j]; cbn in Hj; [|destruct j; cbn in Hj; discriminate]. injection Hj as <-.
        exists after_call. split; [reflexivity|]. intros ep [<-|[]] _ _.
        unfold edge_proof_sound. cbn [ep_infeasible main_edge].
        exists [], (ns_resources after_call), main_node1. split; [apply GRNil|].
        split; [reflexivity|]. split; [intros rho H; split; [constructor|exact H]|].
        split; [repeat split; apply Permutation_refl|repeat split; apply incl_refl].
    + exists [], []. split; [|split].
      * right. right. split; [|reflexivity]. exists [].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [repeat split; cbn; constructor|]. split; [repeat split; intros x Hx; cbn in Hx; destruct Hx|reflexivity].
      * intros rho _. constructor.
      * intros j ed Hj. destruct j; cbn in Hj; discriminate.
Qed.

Theorem test_program_wf : program_wf I test_program.
Proof. intros fc [<-|[<-|[]]]; [exact ident_wf|exact main_wf]. Qed.

Theorem test_imports_meet : imports_meet I test_program no_defined no_step.
Proof. intros sm []. Qed.

(* ident meets its contract for main's call, from the program's behaviour. *)
Theorem ident_meets :
  meets I (pdef I test_program no_defined no_step main_fn) (pstep I test_program no_step main_fn) 0 ident_contract.
Proof. exact (checked_meets I test_program no_defined no_step test_program_wf test_imports_meet main_fn 0 ident_cert resolve_ident). Qed.

(* The behaviour is not empty: ident returns its argument, ... *)
Theorem ident_returns : forall v mem next,
  pstep I test_program no_step main_fn 0 [v] [] mem next ENormal [v] [] mem next.
Proof.
  intros v mem next. exists 1. cbn [cstep]. rewrite resolve_ident.
  exists 0, [v], (cmach [] mem next), ident_return. split; [apply ExecRefl|]. split; [reflexivity|].
  cbn. repeat split.
Qed.

(* ... and main's call takes its normal edge to the Return. *)
Theorem main_calls : forall mem next, exists rho M,
  exec I (pstep I test_program no_step main_fn) main_fn 0 [] (cmach [] mem next) 1 rho M.
Proof.
  intros mem next. do 2 eexists. eapply ExecStep with (j := 0); [reflexivity|reflexivity| |exact Logic.I|apply ExecRefl].
  eapply StepCallNormal.
  - exists 1. cbn [cstep]. rewrite resolve_ident.
    exists 0. do 3 eexists. split; [apply ExecRefl|]. split; [reflexivity|].
    cbn. repeat split.
  - reflexivity.
  - reflexivity.
Qed.

End Test.

(* Require (lane 11's operation): `need` takes x with the precondition x = 5,
   requires x = 5 and returns. The Require owes its proposition, which the
   precondition discharges, and the proposition joins the context. *)
Definition need_P : prop := PEq zint (Var 0) five.

Definition need_contract : summary := {|
  sm_symbol := "need"%string; sm_implementation := "need"%string; sm_origin := SChecked;
  sm_logical := [zint]; sm_ghosts := []; sm_pointers := 0; sm_regions := 0;
  sm_logical_results := []; sm_pointer_results := 0; sm_fresh := 0;
  sm_pre := empty_state; sm_preconditions := [need_P]; sm_live := [];
  sm_normal := {| oc_state := empty_state; oc_facts := [] |};
  sm_exceptional := None |}.

Definition need_fn : function := {|
  fn_contract := need_contract; fn_logical := [zint]; fn_pointers := 0; fn_regions := 0; fn_versions := 0;
  fn_callees := [];
  fn_nodes := [{| n_op := ORequire need_P; n_edges := [{| e_kind := ENormal; e_target := 1 |}] |};
               {| n_op := OReturn [] []; n_edges := [] |}]; fn_contents := [] |}.

Definition need_node0 : node_proof :=
  {| np_input := nstate [need_P] empty_state; np_discharges := []; np_chunk := None; np_instantiation := None |}.
Definition need_node1 : node_proof :=
  {| np_input := nstate ([need_P] ++ [need_P]) empty_state; np_discharges := []; np_chunk := None;
     np_instantiation := None |}.
Definition need_edge : edge_proof :=
  {| ep_node := 0; ep_edge := 0; ep_infeasible := false; ep_steps := []; ep_discharges := [] |}.

Definition need_cert : function_certificate :=
  {| fc_program := need_fn; fc_nodes := [need_node0; need_node1]; fc_edges := [need_edge] |}.

Definition need_program : program := {| pg_functions := [need_cert]; pg_imports := [] |}.

Section RequireTest.
Context {Abs : Type} (I : interp Abs).

Lemma need_wf : function_wf I need_program need_cert.
Proof.
  split; [reflexivity|]. split; [constructor|]. split; [repeat split; constructor|].
  split; [intros oc H; discriminate|].
  split.
  { exists need_node0. split; [reflexivity|]. split; [intros x Hx; exact Hx|].
    split; [repeat split; constructor|repeat split; intros x Hx; destruct Hx]. }
  split; [intros ch Hch; cbn in Hch; destruct Hch|].
  split; [intros w c H; discriminate H|].
  split.
  - intros n nd Hn. destruct n as [|[|n]]; cbn in Hn; [| |destruct n; cbn in Hn; discriminate]; injection Hn as <-.
    + split; [split; intros x Hx; destruct Hx|]. cbn. intros i Hi. lia.
    + split; [split; intros x Hx; destruct Hx|]. cbn. constructor.
  - intros n nd np Hn Hnp. destruct n as [|[|n]]; cbn in Hn, Hnp; [| |destruct n; cbn in Hn; discriminate];
      injection Hn as <-; injection Hnp as <-.
    + exists [Some need_P], [(ENormal, nstate ([need_P] ++ [need_P]) empty_state)].
      split; [|split].
      * left. split; [apply RRequire|]. split; [intros g b H; discriminate|intros res r st f d n s mn H; discriminate].
      * intros rho H. constructor; [exact (Forall_inv H)|constructor].
      * intros j ed Hj. destruct j as [|j]; cbn in Hj; [|destruct j; cbn in Hj; discriminate]. injection Hj as <-.
        exists (nstate ([need_P] ++ [need_P]) empty_state). split; [reflexivity|]. intros ep [<-|[]] _ _.
        unfold edge_proof_sound. cbn [ep_infeasible need_edge].
        exists [], empty_state, need_node1. split; [apply GRNil|].
        split; [reflexivity|]. split; [intros rho H; split; [constructor|exact H]|].
        split; [repeat split; apply Permutation_refl|repeat split; apply incl_refl].
    + exists [], []. split; [|split].
      * right. right. split; [|reflexivity]. exists [].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [repeat split; cbn; constructor|]. split; [repeat split; intros x Hx; cbn in Hx; destruct Hx|reflexivity].
      * intros rho _. constructor.
      * intros j ed Hj. destruct j; cbn in Hj; discriminate.
Qed.

Theorem need_program_wf : program_wf I need_program.
Proof. intros fc [<-|[]]. exact need_wf. Qed.

(* The Require node is memory-defined exactly where x = 5. *)
Theorem need_defined : forall cd (v : val Abs) M,
  defined I cd [v] M (ORequire need_P) <-> holds Abs I [v] need_P.
Proof. intros. reflexivity. Qed.

End RequireTest.

(* ------------------------------------------------------------------------ *)
(* The contents of a version across a call (MEM-062 with MEM-019).          *)

(* `poke` takes a pointer to one initialized leaf, sets c := 7, writes the
   leaf at version 1, which c names in poke's table, and returns the leaf at
   the unnamed version 2. `keep` holds two leaves, its own (pointer 0) and
   the one it hands to poke (pointer 1). It sets c := 5, writes its own leaf
   at version 1, which its c names, calls poke with the other leaf (its own
   leaf stays in the frame), reads its own leaf into x (the read rule adds
   x = c), requires x = 5 (entailed through that equality), revises its leaf
   to the unnamed version 3 and returns. Both certificates are well formed
   with non-empty contents tables, and an execution of keep, poke's body run
   as its callee, reaches the Require with x = 5. *)

Definition seven : term := Lit 0 true 7.

Definition leaf_chunk (r : region) (v : version) : chunk :=
  {| ch_fp := {| fp_region := r; fp_gen := 0; fp_lo := integer 0%Z; fp_hi := integer 1%Z |};
     ch_perm := whole; ch_state := Initialized; ch_version := v |}.

Definition leaf_prov (p : pvar) (r : region) : provenance :=
  {| pv_ptr := p; pv_region := r; pv_gen := 0; pv_off := integer 0%Z; pv_lo := integer 0%Z;
     pv_hi := integer 1%Z; pv_stride := 1 |}.

Definition held (cs : list chunk) (fs : list provenance) : rstate :=
  {| rs_chunks := cs; rs_releases := []; rs_guarded := []; rs_provs := fs; rs_extents := []; rs_null := []; rs_stored := [] |}.

Definition goto (n : nat) : list edge := [{| e_kind := ENormal; e_target := n |}].

Definition edge_at (n : nat) (steps : list ghost) : edge_proof :=
  {| ep_node := n; ep_edge := 0; ep_infeasible := false; ep_steps := steps; ep_discharges := [] |}.

Definition node_at (s : node_state) : node_proof :=
  {| np_input := s; np_discharges := []; np_chunk := None; np_instantiation := None |}.

Definition poke_contract : summary := {|
  sm_symbol := "poke"%string; sm_implementation := "poke"%string; sm_origin := SChecked;
  sm_logical := []; sm_ghosts := []; sm_pointers := 1; sm_regions := 1;
  sm_logical_results := []; sm_pointer_results := 0; sm_fresh := 0;
  sm_pre := held [leaf_chunk 0 0] [leaf_prov 0 0]; sm_preconditions := []; sm_live := [];
  sm_normal := {| oc_state := held [leaf_chunk 0 2] []; oc_facts := [] |};
  sm_exceptional := None |}.

Definition poke_fn : function := {|
  fn_contract := poke_contract; fn_logical := [zint; zint]; fn_pointers := 1; fn_regions := 1; fn_versions := 3;
  fn_callees := [];
  fn_nodes := [{| n_op := OAssign 0 seven 1; n_edges := goto 1 |};
               {| n_op := OWrite 0 1 1; n_edges := goto 2 |};
               {| n_op := OReturn [] []; n_edges := [] |}];
  fn_contents := [(1, 0)] |}.

Definition poke_cert : function_certificate := {|
  fc_program := poke_fn;
  fc_nodes := [node_at (nstate [] (held [leaf_chunk 0 0] [leaf_prov 0 0]));
               node_at (nstate [PEq zint (Var 0) seven] (held [leaf_chunk 0 0] [leaf_prov 0 0]));
               node_at (nstate [] (held [leaf_chunk 0 2] []))];
  fc_edges := [edge_at 0 []; edge_at 1 [GRevise 0 2]] |}.

Definition keep_need : prop := PEq zint (Var 2) five.

Definition keep_contract : summary := {|
  sm_symbol := "keep"%string; sm_implementation := "keep"%string; sm_origin := SChecked;
  sm_logical := []; sm_ghosts := []; sm_pointers := 2; sm_regions := 2;
  sm_logical_results := []; sm_pointer_results := 0; sm_fresh := 0;
  sm_pre := held [leaf_chunk 0 0; leaf_chunk 1 0] [leaf_prov 0 0; leaf_prov 1 1]; sm_preconditions := [];
  sm_live := [];
  sm_normal := {| oc_state := held [leaf_chunk 1 2; leaf_chunk 0 3] []; oc_facts := [] |};
  sm_exceptional := None |}.

Definition keep_fn : function := {|
  fn_contract := keep_contract; fn_logical := [zint; zint; zint; zint]; fn_pointers := 2; fn_regions := 2;
  fn_versions := 4; fn_callees := [{| cl_symbol := "poke"%string; cl_implementation := "poke"%string |}];
  fn_nodes := [{| n_op := OAssign 0 five 1; n_edges := goto 1 |};
               {| n_op := OWrite 0 1 1; n_edges := goto 2 |};
               {| n_op := OCall 0 [] [1] [] [] []; n_edges := goto 3 |};
               {| n_op := ORead 2 3 0 1 1; n_edges := goto 4 |};
               {| n_op := ORequire keep_need; n_edges := goto 5 |};
               {| n_op := OReturn [] []; n_edges := [] |}];
  fn_contents := [(1, 0)] |}.

Definition keep_cert : function_certificate := {|
  fc_program := keep_fn;
  fc_nodes := [node_at (nstate [] (held [leaf_chunk 0 0; leaf_chunk 1 0] [leaf_prov 0 0; leaf_prov 1 1]));
               node_at (nstate [PEq zint (Var 0) five]
                          (held [leaf_chunk 0 0; leaf_chunk 1 0] [leaf_prov 0 0; leaf_prov 1 1]));
               node_at (nstate [PEq zint (Var 0) five]
                          (held [leaf_chunk 1 0; leaf_chunk 0 1] [leaf_prov 0 0; leaf_prov 1 1]));
               node_at (nstate [PEq zint (Var 0) five] (held [leaf_chunk 1 2; leaf_chunk 0 1] [leaf_prov 0 0]));
               node_at (nstate [PEq zint (Var 0) five; PEq zint (Var 2) (Var 0)]
                          (held [leaf_chunk 1 2; leaf_chunk 0 1] [leaf_prov 0 0]));
               node_at (nstate [] (held [leaf_chunk 1 2; leaf_chunk 0 3] []))];
  fc_edges := [edge_at 0 []; edge_at 1 []; edge_at 2 []; edge_at 3 []; edge_at 4 [GRevise 1 3]] |}.

Definition keep_program : program := {| pg_functions := [poke_cert; keep_cert]; pg_imports := [] |}.

Lemma resolve_poke : resolve keep_program keep_fn 0 = Some (TFunction poke_cert).
Proof. reflexivity. Qed.

Ltac unnamed_tac := let w := fresh "w" in let H := fresh "H" in
  intros w H; destruct w as [|[|w]]; cbn in H; discriminate H.

Ltac held_tac := let ch := fresh "ch" in let Hch := fresh "Hch" in
  intros ch Hch; cbn in Hch;
  repeat (destruct Hch as [<-|Hch]; [first [reflexivity|(cbn; discriminate)]|]); try destruct Hch.

Ltac forall_tac := repeat split; repeat (apply Forall_cons || apply Forall_nil); try (cbn; lia); try (intros []).

Ltac pick_edge := let ep := fresh "ep" in let Hep := fresh "Hep" in let En := fresh "En" in
  intros ep Hep En _; cbn [fc_edges poke_cert keep_cert] in Hep;
  repeat (destruct Hep as [<-|Hep]; [try (cbn in En; discriminate En)|]); try destruct Hep;
  unfold edge_proof_sound; cbn [ep_infeasible ep_steps edge_at].

Ltac arrive_plain := eexists [], _, _; split; [apply GRNil|]; split; [reflexivity|];
  split; [intros rho H; split; [constructor|exact H]|];
  split; [repeat split; apply Permutation_refl|repeat split; first [apply incl_refl|(intros x Hx; destruct Hx)]].

Ltac arrive_revise := eexists _, _, _;
  split; [eapply GRCons; [eapply GRRevise; [reflexivity|left; split; reflexivity]|apply GRNil]|];
  split; [reflexivity|]; split; [intros rho _; split; constructor|];
  split; [repeat split; apply Permutation_refl|repeat split; first [apply incl_refl|(intros x Hx; destruct Hx)]].

Ltac exit_tac := right; right; split; [|reflexivity]; exists [];
  split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
  split; [repeat split; apply Permutation_refl|];
  split; [repeat split; first [apply incl_refl|(intros x Hx; destruct Hx)]|reflexivity].

Ltac no_assume := split; [intros g b H; discriminate H|intros res r st f d n s mn H; discriminate H].

Ltac one_edge := let j := fresh "j" in let ed := fresh "ed" in let Hj := fresh "Hj" in
  intros j ed Hj; destruct j as [|j]; cbn in Hj; [|destruct j; cbn in Hj; discriminate]; injection Hj as <-;
  eexists; split; [reflexivity|].

Ltac writes_tac := let x := fresh "x" in let p := fresh "p" in let Hp := fresh "Hp" in
  split; [split; [intros x _; cbn; lia|intros p Hp; cbn in Hp; destruct Hp]|];
  cbn; first [exact Logic.I|constructor|(intros ? ?; lia)].

Section KeepTest.
Context {Abs : Type} (I : interp Abs).

Lemma poke_wf : function_wf I keep_program poke_cert.
Proof.
  split; [reflexivity|]. split; [constructor|]. split; [forall_tac|].
  split; [intros oc H; discriminate|].
  split.
  { exists (node_at (nstate [] (held [leaf_chunk 0 0] [leaf_prov 0 0]))). split; [reflexivity|].
    split; [intros x Hx; destruct Hx|].
    split; [repeat split; apply Permutation_refl|repeat split; apply incl_refl]. }
  split; [held_tac|].
  split; [intros w c _; cbn; lia|].
  split.
  - intros n nd Hn. destruct n as [|[|[|n]]]; cbn in Hn; [| | |destruct n; cbn in Hn; discriminate];
      injection Hn as <-; writes_tac.
  - intros n nd np Hn Hnp. destruct n as [|[|[|n]]]; cbn in Hn, Hnp; [| | |destruct n; cbn in Hn; discriminate];
      injection Hn as <-; injection Hnp as <-.
    + eexists [], _. split; [|split].
      * left. split; [|no_assume].
        apply (RAssign _ _ _ 0 seven 1 zint); [discriminate|reflexivity|reflexivity|reflexivity|unnamed_tac|held_tac].
      * intros rho _. constructor.
      * one_edge. pick_edge. arrive_plain.
    + eexists _, _. split; [|split].
      * left. split; [|no_assume].
        apply (RWrite _ _ _ 0 1 1 0 (leaf_prov 0 0) (leaf_chunk 0 0)).
        -- split; [left; reflexivity|reflexivity].
        -- split; [reflexivity|split; [reflexivity|intros _; reflexivity]].
        -- lia.
        -- reflexivity.
        -- discriminate.
        -- intros; reflexivity.
      * intros rho _. unfold owed_all. cbn. repeat constructor.
      * one_edge. pick_edge. arrive_revise.
    + exists [], []. split; [|split].
      * exit_tac.
      * intros rho _. constructor.
      * intros j ed Hj. destruct j; cbn in Hj; discriminate.
Qed.

Lemma keep_wf : function_wf I keep_program keep_cert.
Proof.
  split; [reflexivity|]. split; [constructor|]. split; [forall_tac|].
  split; [intros oc H; discriminate|].
  split.
  { exists (node_at (nstate [] (held [leaf_chunk 0 0; leaf_chunk 1 0] [leaf_prov 0 0; leaf_prov 1 1]))).
    split; [reflexivity|]. split; [intros x Hx; destruct Hx|].
    split; [repeat split; apply Permutation_refl|repeat split; apply incl_refl]. }
  split; [held_tac|].
  split; [intros w c _; cbn; lia|].
  split.
  - intros n nd Hn. destruct n as [|[|[|[|[|[|n]]]]]]; cbn in Hn; [| | | | | |destruct n; cbn in Hn; discriminate];
      injection Hn as <-; writes_tac.
  - intros n nd np Hn Hnp.
    destruct n as [|[|[|[|[|[|n]]]]]]; cbn in Hn, Hnp; [| | | | | |destruct n; cbn in Hn; discriminate];
      injection Hn as <-; injection Hnp as <-.
    + (* c := 5 *)
      eexists [], _. split; [|split].
      * left. split; [|no_assume].
        apply (RAssign _ _ _ 0 five 1 zint); [discriminate|reflexivity|reflexivity|reflexivity|unnamed_tac|held_tac].
      * intros rho _. constructor.
      * one_edge. pick_edge. arrive_plain.
    + (* the write at version 1, which c names *)
      eexists _, _. split; [|split].
      * left. split; [|no_assume].
        apply (RWrite _ _ _ 0 1 1 0 (leaf_prov 0 0) (leaf_chunk 0 0)).
        -- split; [left; reflexivity|reflexivity].
        -- split; [reflexivity|split; [reflexivity|intros _; reflexivity]].
        -- lia.
        -- reflexivity.
        -- discriminate.
        -- intros; reflexivity.
      * intros rho _. unfold owed_all. cbn. repeat constructor.
      * one_edge. pick_edge. arrive_plain.
    + (* the call of poke with the other leaf; keep's own leaf is the frame *)
      eexists [], _. split; [|split].
      * right. left. exists 0, (TFunction poke_cert), []. split; [reflexivity|]. split; [|intros r []].
        apply call_rule_with_hand; [|cbn; constructor|cbn; constructor].
        apply (RCallWith _ [] 0 poke_contract _ _ [] [1] [] [] [] [] [(1, 0)] []
                 (held [leaf_chunk 0 1] [leaf_prov 0 0])); try reflexivity.
        -- constructor.
        -- forall_tac.
        -- forall_tac.
        -- forall_tac.
        -- intros oc H; discriminate H.
        -- constructor.
        -- constructor.
        -- constructor.
        -- constructor.
        -- intros s [].
        -- intros p [].
        -- intros f [].
        -- forall_tac.
        -- repeat split; apply Permutation_refl.
        -- split; [|split; intros x Hx; destruct Hx].
           intros x Hx. cbn in Hx. destruct Hx as [<-|[<-|[]]]; [right; left|left]; reflexivity.
        -- split; [intros x []|split; [intros x []|split]].
           ++ intros ch Hch. cbn in Hch. destruct Hch as [<-|[]]. reflexivity.
           ++ intros oc H; discriminate H.
      * intros rho _. constructor.
      * one_edge. pick_edge. arrive_plain.
    + (* the read of keep's own leaf after the call: x = c *)
      eexists _, _. split; [|split].
      * left. split; [|no_assume].
        apply (RRead _ _ _ 2 3 0 1 1 1 (leaf_prov 0 0) (leaf_chunk 0 1) (Some zint)).
        -- split; [left; reflexivity|reflexivity].
        -- split; [reflexivity|split; [reflexivity|intros _; reflexivity]].
        -- lia.
        -- reflexivity.
        -- discriminate.
        -- reflexivity.
        -- reflexivity.
        -- unnamed_tac.
        -- unnamed_tac.
      * intros rho _. unfold owed_all. cbn. repeat constructor.
      * one_edge. pick_edge. arrive_plain.
    + (* x = 5, from c = 5 and the read's x = c *)
      eexists _, _. split; [|split].
      * left. split; [apply RRequire|no_assume].
      * intros rho H. pose proof (Forall_inv H) as H0. pose proof (Forall_inv (Forall_inv_tail H)) as H1.
        cbn in H0, H1. constructor; [cbn; congruence|constructor].
      * one_edge. pick_edge. arrive_revise.
    + exists [], []. split; [|split].
      * exit_tac.
      * intros rho _. constructor.
      * intros j ed Hj. destruct j; cbn in Hj; discriminate.
Qed.

Theorem keep_program_wf : program_wf I keep_program.
Proof. intros fc [<-|[<-|[]]]; [exact poke_wf|exact keep_wf]. Qed.

Theorem keep_imports_meet : imports_meet I keep_program no_defined no_step.
Proof. intros sm []. Qed.

(* poke meets its contract, frame clause included, for keep's call. *)
Theorem poke_meets :
  meets I (pdef I keep_program no_defined no_step keep_fn) (pstep I keep_program no_step keep_fn) 0 poke_contract.
Proof.
  exact (checked_meets I keep_program no_defined no_step keep_program_wf keep_imports_meet keep_fn 0 poke_cert
           resolve_poke).
Qed.

(* keep and poke have the edges the checker requires (model gap (a)). *)
Ltac edge_kind_tac Hk :=
  try contradiction;
  first [ (subst; exists 0; eexists; split; reflexivity)
        | (let Rs := fresh "Rs" in let Eoc := fresh "Eoc" in
           destruct Hk as [->|(_ & ? & ? & Rs & Eoc)];
           [exists 0; eexists; split; reflexivity|cbn in Rs; injection Rs as <-; cbn in Eoc; discriminate Eoc]) ].

Lemma keep_edges : edges_wf keep_program keep_cert.
Proof.
  intros n nd e Hn Hk. destruct n as [|[|[|[|[|[|n]]]]]]; cbn in Hn; [| | | | | |destruct n; cbn in Hn; discriminate];
    injection Hn as <-; cbn in Hk; edge_kind_tac Hk.
Qed.

Lemma poke_edges : edges_wf keep_program poke_cert.
Proof.
  intros n nd e Hn Hk. destruct n as [|[|[|n]]]; cbn in Hn; [| | |destruct n; cbn in Hn; discriminate];
    injection Hn as <-; cbn in Hk; edge_kind_tac Hk.
Qed.

Definition keep_leaf (z : Z) : allocation :=
  {| al_live := true; al_storage := Automatic; al_form := ScopeEnd; al_dealloc := ""%string; al_size := 1%Z;
     al_leaf := fun _ => {| lf_gen := 0; lf_state := Initialized; lf_value := z |} |}.

Definition keep_mem : nat -> option allocation := fun b => if Nat.leb b 1 then Some (keep_leaf 0%Z) else None.

Definition keep_ptrs : list pval := [PAddr 0 0 0%Z 0%Z 1%Z 1; PAddr 1 0 0%Z 0%Z 1%Z 1].

Ltac stores_tac := let c := fresh "c" in let Hc := fresh "Hc" in let P := fresh "P" in let A := fresh "A" in
  cbn [stores_named n_op]; intros c Hc; cbn in Hc; injection Hc as <-;
  intros ? ? ? ? ? ? ? P A; cbn in P; injection P as <- <- <- <- <- <-; cbn in A; injection A as <-; reflexivity.

(* An execution of keep, poke's body run as its callee, reaches the Require,
   where x = 5 holds. *)
Theorem keep_reaches_require : exists rho M,
  exec I (pstep I keep_program no_step keep_fn) keep_fn 0 [] (cmach keep_ptrs keep_mem 2) 4 rho M /\
  holds Abs I rho keep_need.
Proof.
  do 2 eexists. split.
  - eapply ExecStep with (j := 0); [reflexivity|reflexivity|apply StepAssign|exact Logic.I|].
    eapply ExecStep with (j := 0);
      [reflexivity|reflexivity|eapply StepWrite with (vals := fun _ => 5%Z); reflexivity|stores_tac|].
    eapply ExecStep with (j := 0); [reflexivity|reflexivity| |exact Logic.I|].
    { eapply StepCallNormal with (vs := []) (ps := []); [|reflexivity|reflexivity].
      exists 1. cbn [cstep]. rewrite resolve_poke.
      exists 2. do 3 eexists. split; [|split; [reflexivity|cbn; repeat split]].
      eapply ExecStep with (j := 0); [reflexivity|reflexivity|apply StepAssign|exact Logic.I|].
      eapply ExecStep with (j := 0);
        [reflexivity|reflexivity|eapply StepWrite with (vals := fun _ => 7%Z); reflexivity|stores_tac|].
      apply ExecRefl. }
    eapply ExecStep with (j := 0); [reflexivity|reflexivity| |exact Logic.I|apply ExecRefl].
    apply StepRead with (x := VZ 5%Z).
    intros _ ? ? ? ? ? ? ? P A. cbn in P. injection P as <- <- <- <- <- <-. cbn in A. injection A as <-.
    reflexivity.
  - reflexivity.
Qed.

End KeepTest.

(* The checking procedure (ResourceCheck, MEM-021/MEM-022) accepts keep's
   named Write and its Read after the call. *)
Lemma keep_write_checked : exists ow outs,
  check_rule [(1, 0)] [zint; zint; zint; zint] [PEq zint (Var 0) five]
    (held [leaf_chunk 0 0; leaf_chunk 1 0] [leaf_prov 0 0; leaf_prov 1 1]) (Some 0) (OWrite 0 1 1) = Some (ow, outs).
Proof. do 2 eexists. reflexivity. Qed.

Lemma keep_read_checked : exists ow outs,
  check_rule [(1, 0)] [zint; zint; zint; zint] [PEq zint (Var 0) five]
    (held [leaf_chunk 1 2; leaf_chunk 0 1] [leaf_prov 0 0]) (Some 1) (ORead 2 3 0 1 1) = Some (ow, outs).
Proof. do 2 eexists. reflexivity. Qed.

(* The hand-over alternatives (ResourceHandOver, MEM-012, MEM-014) are not
   vacuous: a required unspecified authority is met by the caller's
   DeleteScalar one, a guarded requirement by a null fact for its pointer and
   another by its provenance with its chunk held unguarded; the outcome's
   unspecified authority comes back in the DeleteScalar form. *)
Definition tk_del : release := {| rl_region := 0; rl_form := DeleteScalar; rl_dealloc := "delete"%string; rl_owned := false |}.
Definition tk_any : release := {| rl_region := 0; rl_form := Unspecified; rl_dealloc := ""%string; rl_owned := false |}.

Definition g_null : guarded :=
  {| gd_ptr := 2; gd_prov := leaf_prov 2 1; gd_chunks := [leaf_chunk 1 0]; gd_releases := []; gd_extents := [] |}.
Definition g_prov : guarded :=
  {| gd_ptr := 1; gd_prov := leaf_prov 1 0; gd_chunks := [leaf_chunk 0 0]; gd_releases := []; gd_extents := [] |}.

Definition hand_caller : rstate :=
  {| rs_chunks := [leaf_chunk 0 0]; rs_releases := [tk_del]; rs_guarded := []; rs_provs := [leaf_prov 1 0];
     rs_extents := []; rs_null := [2]; rs_stored := [] |}.
Definition hand_required : rstate :=
  {| rs_chunks := []; rs_releases := [tk_any]; rs_guarded := [g_null; g_prov]; rs_provs := []; rs_extents := [];
     rs_null := []; rs_stored := [] |}.

Lemma hand_alternatives : hands_over hand_caller hand_required [tk_del] empty_state.
Proof.
  exists [leaf_chunk 0 0], [], []. split; [|split; [|split; [|split; [|split; [|split]]]]].
  - apply GMNull; [cbn; auto|]. apply (GMProv _ g_prov [] [] [] [] []).
    + cbn; auto.
    + intros x Hx; destruct Hx.
    + constructor.
    + constructor.
  - constructor; [|constructor]. split; [reflexivity|left; reflexivity].
  - apply Permutation_refl.
  - apply Permutation_refl.
  - apply Permutation_refl.
  - repeat split; intros x Hx; destruct Hx.
  - repeat split; intros x Hx; destruct Hx.
Qed.

Lemma give_back_recorded :
  give_back (recorded [tk_del] (rs_releases hand_required))
    {| rs_chunks := []; rs_releases := [tk_any]; rs_guarded := []; rs_provs := []; rs_extents := []; rs_null := []; rs_stored := [] |} =
  {| rs_chunks := []; rs_releases := [tk_del]; rs_guarded := []; rs_provs := []; rs_extents := []; rs_null := []; rs_stored := [] |}.
Proof. reflexivity. Qed.
