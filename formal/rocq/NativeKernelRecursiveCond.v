(* Recursive argument orders for conditional elimination. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelFrameCalls NativeKernelFrameWalks NativeKernelChildDrive NativeKernelBranchOrder NativeKernelCheckCond NativeKernelEvidenceQueries NativeKernelQueryFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

#[local] Opaque walk_target NativeKernelRangePredicate.predicate_target type_target.
#[local] Opaque validation_target.
#[local] Ltac enter_seven ::= enter_query_frame.
#[local] Ltac validate_ih IH ds L H pl pa ::= query_ih IH ds L H pl pa.
#[local] Ltac fgo ::=
  repeat (repeat (first [branch_step | fstep | lazymatch goal with |- wp (_ (spent _)) _ _ _ => progress cbn [spent] end]);
    try (split_if; try (exfalso; congruence))).
#[local] Ltac under_ih IH ds L pl pa ::= child_ih IH ds L pl pa.
#[local] Ltac advance_under IH VIH ds L H pl pa next_case ::=
  advance_queries IH VIH ds L H pl pa next_case.
#[local] Ltac lia ::=
  first [frame_order |
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker].
#[local] Unset Lia Cache.

Section Cases.
Hypothesis type_of_ok : type_of_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Hypothesis describe_in_context_ok : describe_in_context_refines.
Let type_of_rule := rule type_of_ok.
Let describe_kind_rule := rule describe_kind_ok.
Let describe_in_context_rule := rule describe_in_context_ok.
Let validate_ok := validate_spec type_of_ok describe_kind_ok.
#[local] Hint Resolve type_of_rule describe_kind_rule describe_in_context_rule is_supported_type_spec : kernel_specs.
#[local] Hint Resolve box_get_rooted box_star_rooted | 0 : kernel_specs.
#[local] Hint Extern 1 (locals_at _ _ _) => eapply locals_here; [lookup_tac | assumption | assumption] : kernel_specs.
#[local] Hint Extern 1 (context_at _ _ _) => split; [eassumption | eexists; gives_tac] : kernel_specs.
#[local] Hint Extern 1 (limits_at _ _ _) => split; [eassumption | gives_tac] : kernel_specs.
#[local] Hint Extern 1 (fits_term (NPrim 8 _ _ _)) => apply select_fits; assumption : kernel_specs.
#[local] Hint Resolve ty_compares_any : comparisons.
(* A fact about the store before a buffer changed, carried past newer cells
   and then the same cells to the store after. *)
Ltac transfer_cells F :=
  lazymatch goal with
  | |- fetch ((?a, ?c) :: ?M') ?p = Some ?v =>
      lazymatch type of F with
      | fetch ((a, c) :: ?M) p = Some v =>
          refine (fetch_cons_transfer a c M M' p v _ F); let F1 := fresh "F" in intros F1; transfer_cells F1
      | fetch ?M0 p = Some v =>
          match goal with Bk : below ?k M0 |- _ =>
            rewrite fetch_there by (pose proof (fetch_root _ _ _ _ F Bk); cbn [root at_cell member] in *; lia) end;
          transfer_cells F
      end
  | |- fetch (update _ _ _) _ = Some _ =>
      rewrite !fetch_update_away by (cbn [root at_cell member] in *; first [lia | congruence]);
      rewrite !fetch_update_away in F by (cbn [root at_cell member] in *; first [lia | congruence]); exact F
  end.
(* rebase, also for facts about the store before a buffer changed. *)
#[local] Ltac rebase ::=
  rewrite ?update_cons by lia; rewrite ?update_frames, ?update_frames_premises, ?update_frames_locals, ?update_update by congruence;
  lazymatch goal with |- wp _ _ _ (State ?Mem _) =>
    let Mn := base_of Mem in
    lazymatch Mn with
    | update _ _ _ =>
        let Mo := lazymatch Mn with update _ _ (update _ _ ?Mo) => Mo | update _ _ ?Mo => Mo end in
        repeat match goal with
        | Bo : below ?k Mo |- _ => lazymatch goal with _ : below k Mn |- _ => fail | _ => idtac end;
            assert (below k Mn) by (repeat apply below_update; exact Bo)
        end;
        repeat match goal with
        | F : fetch ?M0 ?p = Some ?v |- _ =>
            lazymatch M0 with Mn => fail | Mem => fail | _ => idtac end;
            first [ let F' := fresh "F" in
                    assert (F' : fetch Mn p = Some v) by
                      (rewrite !fetch_update_away by (cbn [root at_cell member] in *; first [lia | congruence]);
                       first [exact F | refine (fetch_extends M0 _ p _ F _); extends_tac]);
                    clear F
                  | let F' := fresh "F" in assert (F' : fetch Mem p = Some v) by (refine (fetch_extends M0 _ p _ F _); extends_tac); clear F
                  | let F' := fresh "F" in assert (F' : fetch Mem p = Some v) by transfer_cells F; clear F
                  | clear F ]
        end
    | _ => idtac
    end
  | _ => idtac
  end.
(* proof_state_tac, also for the binder the rule pushed. *)
#[local] Ltac proof_state_tac ::=
  unfold proof_state; repeat match goal with |- _ /\ _ => split end;
  first [ below_tac | (split; [assumption | eexists; gives_tac]) | (split; [assumption | gives_tac]) | lia | assumption
        | (eexists; lookup_tac) | (cbn [away]; split; cbn [root at_cell member] in *; first [assumption | congruence | lia])
        | (cbn [every premise_fits fst snd]; repeat split; first [assumption | fits_tac])
        | (cbn [List.length]; rewrite ?length_rev in *; first [assumption | fits_tac])
        | (cbn [every]; split; [assumption | assumption]) ].
(* The type the rule pushed is the one type_of gave: the locals now hold it as their last binder. *)
Ltac push_selected_type G :=
  match goal with
  | D1 : (?b0 = true <-> encode_native_type ?a = RawInt ?w ?s), D2 : ?b0 = true |- _ =>
      let E := fresh "E" in pose proof (proj1 D1 D2) as E;
      replace (VObj C_Type [(F_node, VAlt 0 (enc_int w s))]) with (enc_ty a) in * by (unfold enc_ty; rewrite E; reflexivity);
      replace (map enc_ty (rev G) ++ [enc_ty a]) with (map enc_ty (rev (a :: G))) in * by (cbn [rev]; rewrite map_app; reflexivity);
      replace (VVec (RClass C_Type) (map enc_ty (rev (a :: G)))) with (locals_value (a :: G)) in * by reflexivity
  end.
(* A selected term that decodes has parts that decode. *)
(* The selected term type_of read back stands for the model's term from now on. *)
Ltac decode_selected :=
  match goal with Eu : term_of_native (NPrim 8 ?w ?s [?c; ?t; ?f]) = Some ?u |- _ =>
    let Fu := fresh "Fu" in let c1 := fresh "c" in let t1 := fresh "t" in let f1 := fresh "f" in
    let Ec := fresh "Ec" in let Et := fresh "Et" in let Ef := fresh "Ef" in
    destruct (select_decodes _ _ _ _ _ _ Eu) as (c1 & t1 & f1 & Ec & Et & Ef);
    assert (Fu : term_fits u) by (apply term_fits_iff; rewrite (encoded_term _ _ Eu); apply select_fits; assumption);
    apply encoded_term in Eu; rewrite <- Eu in * end.
(* The selected term in its new cell, read as an encoding. *)
Ltac fold_selected w s c t f :=
  lazymatch goal with |- wp _ _ _ (State ((?a, {| generation := ?g; contents := ?v |}) :: _) _) =>
    change v with (enc_term (NPrim 8 w s [c; t; f])) end.

(* Both branches use the same motive. Their bounds on the linear solver
   need only hold together from the larger of the two bounds onwards. *)

Lemma query_case_cond : forall pick refuse child float_target int_target traversal orders queries j, child_cases child j ->
  forall T0 c0 t0 f0 M0 e1 e2, native_evid_size (NECond T0 c0 t0 f0 M0 e1 e2) <= j -> frame_case (query_frame refuse pick child float_target int_target traversal orders queries) (NECond T0 c0 t0 f0 M0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal orders queries j IH T0 c0 t0 f0 M0 e1 e2 Z. under_prefix.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: destruct T0 as [w s | | | |]; cbn [form] in *; try discriminate.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: fold_selected w s c0 t0 f0; udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: eapply wp_part_at; [cbn [memory root at_cell]; lookup_tac | reflexivity |].
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: push_selected_type G; udrive IH validate_ok ds L H pl pa. Optimize Proof.
  Optimize Heap.
  all: decode_selected; use_decodes.
  Ltac next_branch check :=
    lazymatch goal with
    | |- wp (check _) _ _ _ => fail
    | |- wp (chain (ret _) _) _ _ _ => apply wp_chain_ret; head_reduce
    | |- wp (ret _) _ _ _ => apply wp_ret; head_reduce
    | HK : forall t a, _ -> ?K t a |- ?K _ _ => apply HK; clear HK K; head_reduce
    | |- wp (chain _ _) _ _ _ => apply wp_chain_later; let K := fresh "K" in let HK := fresh "HK" in intros K HK
    | Y : rooted _ _ _ _ |- _ =>
        let q := fresh "q" in let F := fresh "F" in let R := fresh "R" in destruct Y as (q & -> & F & R)
    | |- wp (bind_reference _ _ _ _ _) _ _ _ => fstep
    | _ => first [branch_step | step | fstep]
    end.
  all: let check := constr:(child) in
    repeat (repeat (next_branch check); try (split_if; try (exfalso; congruence))); try solve [close_disturbed | close_rejected]. Optimize Proof.
  under_ih IH ds L pl pa. Optimize Proof.
  2: { fgo. rewrite ?update_cons by lia.
       rewrite ?update_frames, ?update_frames_locals, ?update_update by congruence.
       close_disturbed. }
  (* Only the context, limits and branch node are read again. *)
  repeat match goal with F : fetch _ ?r = Some _ |- _ =>
      lazymatch r with p => fail | p2 => fail | q => fail | _ => clear F end
  end.
  reframe.
  fstep.
  rebase.
  lazymatch goal with V : checked_under _ _ _ _ _ _ ?r |- _ =>
    destruct V as [[[wcond Econd] (kcond & Ekcond & Kcond)] | (vcond & Evcond & Rvcond)]; subst r end.
  Optimize Proof.
  2: { fgo. rewrite ?update_cons by lia. rewrite ?update_frames, ?update_frames_locals, ?update_update by congruence. close_rejected. }
  (* These calls do not change either of the buffers. The member places
     remain in the same store until the recursive check. *)
  let check := constr:(child) in repeat (next_branch check). Optimize Proof.
  all: rewrite ?update_cons by lia; rewrite ?update_frames, ?update_frames_locals, ?update_update by congruence;
    try solve [close_disturbed].
  rewrite ?update_cons in * by lia.
  rewrite ?update_frames, ?update_frames_locals, ?update_update in * by congruence.
  under_ih IH ds L pl pa. Optimize Proof.
  2: { fgo. rewrite ?update_cons by lia.
       rewrite ?update_frames, ?update_frames_locals, ?update_update by congruence.
       close_disturbed. }
  lazymatch goal with V : checked_under _ _ _ _ _ _ ?r |- _ =>
    destruct V as [[[wfalse Efalse] (kfalse & Ekfalse & Kfalse)] | (vfalse & Evfalse & Rvfalse)]; subst r end.
  all: fgo; rewrite ?update_cons by lia; rewrite ?update_frames, ?update_frames_locals, ?update_update by congruence;
    try solve [close_disturbed | close_rejected].
  Optimize Proof.
  use_decisions.
  close_framed; left; split; [eexists; reflexivity|].
  eapply (conditional_checks ds L G H w s c1 t f A u a e1 e2 kcond kfalse); assumption.
Qed.

Lemma branch_case_cond : forall pick refuse child float_target int_target traversal orders j, child_cases child j ->
  forall T0 c0 t0 f0 M0 e1 e2, native_evid_size (NECond T0 c0 t0 f0 M0 e1 e2) <= j -> frame_case (branch_frame refuse pick child float_target int_target traversal orders) (NECond T0 c0 t0 f0 M0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal orders.
  rewrite <- original_query_frame. apply query_case_cond.
Qed.

Lemma routed_frame_cond : forall pick refuse child float_target int_target traversal j, child_cases child j ->
  forall T0 c0 t0 f0 M0 e1 e2, native_evid_size (NECond T0 c0 t0 f0 M0 e1 e2) <= j -> frame_case (routed_frame refuse pick child float_target int_target traversal) (NECond T0 c0 t0 f0 M0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal.
  rewrite <- original_branch. apply branch_case_cond.
Qed.

Lemma open_frame_cond : forall pick refuse child float_target int_target j, child_cases child j ->
  forall T0 c0 t0 f0 M0 e1 e2, native_evid_size (NECond T0 c0 t0 f0 M0 e1 e2) <= j -> frame_case (open_frame refuse pick child float_target int_target) (NECond T0 c0 t0 f0 M0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target. rewrite <- recover_open_frame. apply routed_frame_cond.
Qed.

Lemma frame_cond : forall pick refuse child j, child_cases child j ->
  forall T0 c0 t0 f0 M0 e1 e2, native_evid_size (NECond T0 c0 t0 f0 M0 e1 e2) <= j -> frame_case (check_frame refuse pick child) (NECond T0 c0 t0 f0 M0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child. rewrite <- recover_frame. apply open_frame_cond.
Qed.
End Cases.
