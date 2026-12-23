(* What the types of the variables are asked for (docs/SPEC.md MEM-020,
   MEM-023; ResourceTyped, ResourceTypedProgram, ResourceCheckTyped), by
   examples.

   - reads_tied_decided: which Reads the condition on a step leaves out;
   - untyped_read_leaves_types: without it a step does not keep the types. The
     model has a Read of a leaf that holds 256 into an eight-bit variable;
   - converting_checked, converting_defined, converting_runs: a program that the
     procedure accepts with an oracle that answers as a proven closure does.
     Every premise of ResourceCheckTyped.checked_entry_defined_typed is met,
     and its conclusion is about executions that exist;
   - closed_answer_not_sound, converting_undefined_outside: that oracle is not
     sound as ResourceCheckProgram asks, and what ResourceCheckProgram's
     theorems conclude is false of this program at an argument that is no
     value of the parameter's type. So the types are needed. *)

From Stdlib Require Import ZArith List Bool Lia String.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceJudgment ResourceComposition ResourceCall ResourceExit ResourceProgram ResourceStored ResourceCheckState
  ResourceCheckProgram ResourceEvidenceOracle ResourceProgramTest ResourceCheckTest ResourceTestCertificate
  ResourceCheckStoredTest ResourceTyped ResourceTypedProgram ResourceCheckTyped.

Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition byte : ty := TInt 8 false.

(* ------------------------------------------------------------------------ *)
(* Reads.                                                                    *)

(* Of one leaf into an unbounded integer; into a byte, whose range memory does
   not give; at a version that a byte names, that an unbounded integer names,
   that nothing names; of two leaves. *)
Theorem reads_tied_decided :
  read_tied [] [zint] 0 1 0 = true /\ read_tied [] [byte] 0 1 0 = false /\
  read_tied [(0, 1)] [byte; byte] 0 1 0 = true /\ read_tied [(0, 1)] [byte; zint] 0 1 0 = false /\
  read_tied [(0, 1)] [byte; byte] 0 1 1 = false /\ read_tied [(0, 1)] [byte; byte] 0 2 0 = false.
Proof. repeat split. Qed.

(* A machine whose pointers are at a live leaf that holds z. *)
Definition leaf_of (z : Z) : machine :=
  {| mc_ptr := fun _ => PAddr 0 0 0 0 1 1;
     mc_mem := fun b => if Nat.eqb b 0
                        then Some {| al_live := true; al_storage := Automatic; al_form := ScopeEnd; al_dealloc := "";
                                     al_size := 1;
                                     al_leaf := fun _ => {| lf_gen := 0; lf_state := Initialized; lf_value := z |} |}
                        else None;
     mc_next := 1 |}.

Theorem untyped_read_leaves_types : forall (Abs : Type) (I : interp Abs) call_defined call_step,
  let op := ORead 0 1 0 1 0 in let tys := [byte; byte] in
  exists rho rho', of_types I tys rho /\ defined I call_defined rho (leaf_of 256) op /\
    step I call_step rho (leaf_of 256) op ENormal rho' (leaf_of 256) /\ ~ of_types I tys rho' /\
    ~ read_typed I [] tys op rho'.
Proof.
  intros Abs I call_defined call_step op tys.
  assert (N : ~ dom Abs I byte (VZ 256)).
  { intros (z & E & Rz). injection E as <-. apply tin_rangeb_iff in Rz. discriminate Rz. }
  exists [VZ 0; VZ 0], (rebind [VZ 0; VZ 0] 0 1 (VZ 256)). split; [|split; [|split; [|split]]].
  - exact (of_types_zeros I tys eq_refl).
  - do 7 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [al_size].
    split; [lia|]. split; [cbn; lia|]. split; [lia|]. split; [cbn; lia|]. intros i _. split; reflexivity.
  - apply StepRead. intros _ b g off lo hi s a Hp Ha. injection Hp as <- _ <- _ _ _. injection Ha as <-. reflexivity.
  - intros H. exact (N (of_types_nth I tys _ 0 byte H eq_refl)).
  - intros H. exact (N (H eq_refl byte eq_refl)).
Qed.

(* ------------------------------------------------------------------------ *)
(* A program whose evidence is about values of the types.                    *)

(* x = convert_z(x): what typed_closure_not_total's closure states. *)
Definition converted : prop := PEq zint (Var 0) (Prim OConvert 0 true [Var 0]).

(* Evidence 0 is the proof of that closure over the functions whose first
   variable is a byte. *)
Definition closed_answer (n : nat) (G : list prop) (Q : prop) : bool := prop_eqb Q converted.

(* A function of one byte x that requires it, sets y to its conversion and
   returns; its last variable keeps y's old value. *)
Definition converting : function := {|
  fn_contract := {|
    sm_symbol := "converting"; sm_implementation := "converting"; sm_origin := SChecked; sm_logical := [byte];
    sm_ghosts := []; sm_pointers := 0; sm_regions := 0; sm_logical_results := [zint]; sm_pointer_results := 0;
    sm_fresh := 0; sm_pre := empty_state; sm_preconditions := []; sm_live := [];
    sm_normal := {| oc_state := empty_state; oc_facts := [] |}; sm_exceptional := None |};
  fn_logical := [byte; zint; zint]; fn_pointers := 0; fn_regions := 0; fn_versions := 0; fn_callees := [];
  fn_nodes := [does (ORequire converted) (goto 1); does (OAssign 1 (Prim OConvert 0 true [Var 0]) 2) (goto 2);
               does (OReturn [Var 1] []) []];
  fn_contents := [] |}.

Definition converting_program : program := produced [(converting, [plain; plain; plain])] [].

Theorem converting_checked : check_program no_definitions closed_answer converting_program = true.
Proof. vm_compute. reflexivity. Qed.

Theorem closed_answer_not_sound : forall (Abs : Type) (I : interp Abs), ~ oracle_sound I closed_answer.
Proof.
  intros Abs I Ok. destruct (proj2 (typed_closure_not_total Abs I)) as (rho & S & N).
  exact (N (Ok 0 [] converted eq_refl rho S)).
Qed.

Lemma converting_functions : forall fc, In fc (pg_functions converting_program) -> fc_program fc = converting.
Proof. intros fc [<-|[]]. reflexivity. Qed.

Lemma closed_answer_typed : forall (Abs : Type) (I : interp Abs), oracle_sound_typed I converting_program closed_answer.
Proof.
  intros Abs I fc n G Q Hfc _ H rho T _. apply prop_eqb_eq in H. subst Q. rewrite (converting_functions fc Hfc) in T.
  destruct (of_types_nth I _ rho 0 byte T eq_refl) as (z & E & _). cbn [converted holds eval map]. rewrite E. reflexivity.
Qed.

(* An interpretation that respects the (empty) signatures. *)
Definition no_values : interp unit :=
  {| i_call := fun _ _ => VZ 0; i_proj := fun _ _ v => v; i_elem := fun _ v _ => v; i_dom := fun _ _ => False |}.

Lemma no_values_respects : respects no_values no_definitions.
Proof.
  split; [|split].
  - intros id obs i v T _ D _. contradiction D.
  - intros D X U v x _ E Dv _. destruct D; try discriminate E; contradiction Dv.
  - intros d ps R args E. discriminate E.
Qed.

Section Run.
Context {Abs : Type} (I : interp Abs).

Let start : machine := cmach [] (fun _ => None) 0.

(* The theorem at this program: from any byte and any typed values of the other
   variables, every operation reached is memory-defined, the Require's
   proposition included. *)
Theorem converting_defined : respects I no_definitions ->
  forall fc, nth_error (pg_functions converting_program) 0 = Some fc ->
  forall z ls, tin_range 8 false z -> of_types I [zint; zint] ls ->
  forall m rho M nd,
  exec_t I (pstep_t I converting_program no_import_step (fc_program fc)) (fc_program fc) 0 ([VZ z] ++ ls) start m rho M ->
  nth_error (fn_nodes (fc_program fc)) m = Some nd ->
  defined I (pdef_t I converting_program no_import_defined no_import_step (fc_program fc)) rho M (n_op nd).
Proof.
  intros Re fc Hfc z ls Hz Tl. pose proof (nth_error_In _ _ Hfc) as Hin. pose proof (converting_functions fc Hin) as E.
  assert (Ec : contract_of fc = fn_contract converting) by (unfold contract_of; rewrite E; reflexivity).
  apply (checked_entry_defined_typed I converting_program no_import_defined no_import_step no_definitions closed_answer
           Re (closed_answer_typed Abs I) converting_checked (fun sm => False_ind _) fc [VZ z] [] ls [] (fun _ => None) 0
           (fun _ => (0, 0)) {| fr_chunks := []; fr_tokens := [] |} Hin); rewrite ?Ec.
  - constructor; [exists z; split; [reflexivity|exact Hz]|constructor].
  - constructor.
  - rewrite E. exact Tl.
  - intros b _. reflexivity.
  - exact (nothing_valid I _).
  - constructor.
Qed.

(* And the run goes through to the Return, which gives the byte. *)
Theorem converting_runs : forall fc, nth_error (pg_functions converting_program) 0 = Some fc ->
  forall z, exists rho M,
  exec_t I (pstep_t I converting_program no_import_step (fc_program fc)) (fc_program fc) 0
    ([VZ z] ++ [VZ 0; VZ 0]) start 2 rho M /\
  exit_result I rho M (OReturn [Var 1] []) ENormal [VZ z] [] (fun _ => None) 0.
Proof.
  intros fc Hfc z. rewrite (converting_functions fc (nth_error_In _ _ Hfc)). do 2 eexists. split.
  - refine (ExecTStep I _ converting 0 _ _ (does (ORequire converted) (goto 1)) 0 (to ENormal 1) _ _ _ _ _ eq_refl
              eq_refl (StepRequire I _ _ _ _) Logic.I Logic.I _).
    refine (ExecTStep I _ converting 1 _ _ (does (OAssign 1 (Prim OConvert 0 true [Var 0]) 2) (goto 2)) 0 (to ENormal 2)
              _ _ _ _ _ eq_refl eq_refl (StepAssign I _ _ _ _ _ _) Logic.I Logic.I _).
    apply ExecTRefl.
  - repeat split.
Qed.

(* From an argument that is no byte, a float, the first operation is not
   defined: the conclusion of ResourceCheckProgram.checked_entry_defined is
   false of this accepted program. *)
Theorem converting_undefined_outside : forall fc, nth_error (pg_functions converting_program) 0 = Some fc ->
  exists rho nd, List.length rho = List.length (sm_logical (contract_of fc)) /\
    exec I (pstep I converting_program no_import_step (fc_program fc)) (fc_program fc) 0 rho start 0 rho start /\
    nth_error (fn_nodes (fc_program fc)) 0 = Some nd /\
    ~ defined I (pdef I converting_program no_import_defined no_import_step (fc_program fc)) rho start (n_op nd).
Proof.
  intros fc Hfc. unfold contract_of. rewrite (converting_functions fc (nth_error_In _ _ Hfc)).
  exists [VF Binary32 FloatOps.FNaN], (does (ORequire converted) (goto 1)).
  split; [reflexivity|]. split; [apply ExecRefl|]. split; [reflexivity|]. cbn. discriminate.
Qed.

End Run.
