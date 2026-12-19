(* Recursive argument orders for equality transport. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelFrameCalls NativeKernelFrameWalks NativeKernelChildDrive NativeKernelCheckTransport NativeKernelBranchOrder NativeKernelEvidenceQueries NativeKernelQueryFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

#[local] Opaque walk_target.
#[local] Opaque validation_target.
#[local] Ltac enter_seven ::= enter_query_frame.
#[local] Ltac validate_ih IH ds L H pl pa ::= query_ih IH ds L H pl pa.
#[local] Ltac fgo ::= branch_go.
#[local] Ltac under_ih IH ds L pl pa ::= child_ih IH ds L pl pa.
#[local] Ltac advance_under IH VIH ds L H pl pa next_case ::=
  advance_queries IH VIH ds L H pl pa next_case.
#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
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

(* The equality the rule builds from the evidence, read back as an encoding. *)
Ltac fold_built_eq T x y :=
  repeat match goal with |- context [VObj ?c [(?f, enc_type_node T)]] => change (VObj c [(f, enc_type_node T)]) with (enc_type T) end;
  repeat match goal with |- context [VObj ?c [(?f, enc_term_node x)]] => change (VObj c [(f, enc_term_node x)]) with (enc_term x) end;
  repeat match goal with |- context [VObj ?c [(?f, enc_term_node y)]] => change (VObj c [(f, enc_term_node y)]) with (enc_term y) end;
  match goal with |- context [VObj ?c [(?f, VAlt ?i (VObj ?d [(?g, enc_type T); (?h, enc_term x); (?k, enc_term y)]))]] =>
    change (VObj c [(f, VAlt i (VObj d [(g, enc_type T); (h, enc_term x); (k, enc_term y)]))]) with (enc_prop (NEq T x y)) end.
(* The validated equality decodes, and with it the parts of the evidence. *)
Ltac decode_built :=
  repeat match goal with E : prop_of_native (NEq ?T ?x ?y) = Some ?Y |- _ =>
    apply encoded_prop in E; destruct Y; cbn [native_of_prop] in E; try discriminate E; injection E; intros; subst end;
  use_decodes;
  repeat match goal with |- context [NEq (encode_native_type ?T) (native_of_term ?x) (native_of_term ?y)] =>
    change (NEq (encode_native_type T) (native_of_term x) (native_of_term y)) with (native_of_prop (PEq T x y)) in * end;
  repeat match goal with |- context [enc_prop (native_of_prop ?X)] => change (enc_prop (native_of_prop X)) with (enc_of_prop X) in * end.
(* The fit of a proposition the rule built from fitting parts. *)
#[local] Ltac prop_fits_tac ::=
  first [ lazymatch goal with |- term_fits _ => apply term_fits_iff; assumption end
        | lazymatch goal with |- ty_fits _ => apply ty_fits_iff; assumption end
        | lazymatch goal with |- prop_fits _ => apply prop_fits_iff; assumption end
        | match goal with F : fits_prop (native_of_prop ?X) |- _ =>
            let F' := fresh "F" in pose proof (proj1 (prop_fits_iff X) F) as F'; cbn [prop_fits] in F' |- *; tauto end
        | lazymatch goal with |- prop_fits (PEq _ _ _) =>
            cbn [prop_fits]; repeat split; first [apply ty_fits_iff; assumption | apply term_fits_iff; assumption | assumption] end ].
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
(* proof_state_tac, also for a binder the rule pushed. *)
#[local] Ltac proof_state_tac ::=
  unfold proof_state; repeat match goal with |- _ /\ _ => split end;
  first [ below_tac | (split; [assumption | eexists; gives_tac]) | (split; [assumption | gives_tac]) | lia | assumption
        | (eexists; lookup_tac) | (cbn [away]; split; cbn [root at_cell member] in *; first [assumption | congruence | lia])
        | (cbn [every premise_fits fst snd]; repeat split; first [assumption | fits_tac])
        | (cbn [List.length]; rewrite ?length_rev in *; first [assumption | fits_tac])
        | (cbn [every]; split; [apply ty_fits_iff; assumption | assumption]) ].
#[local] Hint Extern 2 (fits_prop (NEq _ _ _)) => cbn [fits_prop]; repeat split; first [assumption | fits_tac] : comparisons kernel_specs.
Lemma query_case_equality_elim : forall pick refuse child float_target int_target traversal orders queries j, child_cases child j ->
  forall T0 x y C0 e1 e2, native_evid_size (NEEqE T0 x y C0 e1 e2) <= j -> frame_case (query_frame refuse pick child float_target int_target traversal orders queries) (NEEqE T0 x y C0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal orders queries j IH T0 x y C0 e1 e2 Z. under_prefix.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  all: fold_built_eq T0 x y; udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  all: decode_built; udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
Qed.

Lemma routed_frame_equality_elim : forall pick refuse child float_target int_target traversal j, child_cases child j ->
  forall T0 x y C0 e1 e2, native_evid_size (NEEqE T0 x y C0 e1 e2) <= j -> frame_case (routed_frame refuse pick child float_target int_target traversal) (NEEqE T0 x y C0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal.
  rewrite <- original_branch.
  rewrite <- original_query_frame. apply query_case_equality_elim.
Qed.

Lemma open_frame_equality_elim : forall pick refuse child float_target int_target j, child_cases child j ->
  forall T0 x y C0 e1 e2, native_evid_size (NEEqE T0 x y C0 e1 e2) <= j -> frame_case (open_frame refuse pick child float_target int_target) (NEEqE T0 x y C0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target. rewrite <- recover_open_frame. apply routed_frame_equality_elim.
Qed.

Lemma frame_equality_elim : forall pick refuse child j, child_cases child j ->
  forall T0 x y C0 e1 e2, native_evid_size (NEEqE T0 x y C0 e1 e2) <= j -> frame_case (check_frame refuse pick child) (NEEqE T0 x y C0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child. rewrite <- recover_frame. apply open_frame_equality_elim.
Qed.
End Cases.
