(* Recursive argument orders for the linear certificate. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear LinearCanonical Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelFrameCalls NativeKernelFrameWalks NativeKernelChildDrive NativeKernelCheckLin NativeKernelBranchOrder NativeKernelEvidenceQueries NativeKernelQueryFrame
  NativeKernelSystemFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

#[local] Opaque validation_target system_target.
#[local] Ltac enter_seven ::=
  lazymatch goal with
  | |- wp (system_frame ?E ?pick ?child ?fp ?ip ?t ?orders ?queries ?order ?args) ?Q ?X ?s =>
    let term := eval lazy beta iota zeta delta [system_frame system_body branch_group]
      in (system_frame E pick child fp ip t orders queries order args) in
    lazymatch term with context [system_target E order _] => change (wp term Q X s) end
  end.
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
                       first [exact F | refine (fetch_extends M0 _ p _ F _); extends_tac
                             | lazymatch M0 with update _ _ (update _ _ Mo) =>
                                 rewrite !fetch_update_away in F by (cbn [root at_cell member] in *; first [lia | congruence]); exact F end]);
                    clear F
                  | let F' := fresh "F" in assert (F' : fetch Mem p = Some v) by (refine (fetch_extends M0 _ p _ F _); extends_tac); clear F
                  | clear F ]
        end
    | _ => idtac
    end
  | _ => idtac
  end.

Section Cases.
Hypothesis type_of_ok : type_of_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Hypothesis describe_in_context_ok : describe_in_context_refines.
Hypothesis arithmetic_system_ok : arithmetic_system_refines.
Hypothesis refutes_ok : refutes_refines.
Let type_of_rule := rule type_of_ok.
Let describe_kind_rule := rule describe_kind_ok.
Let describe_in_context_rule := rule describe_in_context_ok.
Let arithmetic_system_rule := rule arithmetic_system_ok.
Let refutes_rule := rule refutes_ok.
Let validate_ok := validate_spec type_of_ok describe_kind_ok.
#[local] Hint Resolve type_of_rule describe_kind_rule describe_in_context_rule is_supported_type_spec : kernel_specs.
#[local] Hint Resolve arithmetic_system_rule refutes_rule : kernel_specs.
#[local] Hint Resolve box_get_rooted box_star_rooted | 0 : kernel_specs.
#[local] Hint Extern 1 (locals_at _ _ _) => eapply locals_here; [lookup_tac | assumption | assumption] : kernel_specs.
#[local] Hint Extern 1 (context_at _ _ _) => split; [eassumption | eexists; gives_tac] : kernel_specs.
#[local] Hint Extern 1 (limits_at _ _ _) => split; [eassumption | gives_tac] : kernel_specs.

Ltac lin_loop ds L G H fs pl pa :=
  lazymatch goal with
  | |- wp (ps <- elements (RLoc (member ?q ?f)); for_each ps _) _ _
          {| memory := (?c5, {| generation := _; contents := VVec ?t [] |}) :: (?c4, ?C4) :: (?c3, ?C3) :: ?M2; next := ?n0 |} =>
      lazymatch goal with F : fetch ?M1 q = Some (VObj _ ((f, VVec _ _) :: _)) |- _ =>
        eapply (wp_vec_each (lin_inv ds L G H fs pl pa M2 [(c4, C4); (c3, C3)] c5 t n0) M1);
        [ eapply fetch_member; [exact F | reflexivity] | cbn [memory]; extends_tac | | | ] end
  end.

Lemma system_case_lin : forall pick refuse child float_target int_target traversal orders queries order j, child_cases child j ->
  forall fs k, native_evid_size (NELin fs k) <= j ->
  frame_case (system_frame refuse pick child float_target int_target traversal orders queries order) (NELin fs k).
Proof using type_of_ok describe_kind_ok describe_in_context_ok arithmetic_system_ok refutes_ok.
  intros pick refuse child float_target int_target traversal orders queries order j IH fs k Z. under_prefix. Optimize Proof.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: try (unfold limits_fit, fits_index, fits_word in *; lia).
  all: lin_loop ds L G H fs pl pa. Optimize Proof. Optimize Heap.
  (* The loop body: one fact. *)
  all: lazymatch goal with |- forall (_ : nat) (_ : value), _ => idtac | _ => shelve end.
  all: intros i x qf sf Nx Fx Rq (Fs & gf & gl' & ga' & Li & MF & PFs & OKs & Ln & Bs & EM);
     destruct sf as [Ms ns]; cbn [memory next List.app] in *; subst Ms;
     rewrite nth_error_map in Nx; destruct (nth_error fs i) as [[Fn en]|] eqn:Ni; [|discriminate]; injection Nx as <-;
     pose proof (lin_fact_size fs k i Fn en Ni) as Sz; pose proof (every_nth _ _ _ _ _ H19 Ni) as [FFn Fen]; cbn [fst snd] in *.
  all: assert (root qf <> pl /\ root qf <> pa) as [Rql Rqa] by (cbn [root member at_cell] in *; split; congruence).
  all: rebase.
  all: match goal with Fq : fetch ?Mq ?q0 = Some (VObj _ [(?f1, ?a1); (?f2, ?a2)]) |- _ => is_var q0;
         lazymatch a1 with enc_prop _ => idtac end;
         pose proof (fetch_member Mq q0 f1 _ a1 Fq eq_refl);
         pose proof (fetch_member Mq q0 f2 _ a2 Fq eq_refl) end.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  Optimize Heap.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: match goal with W : checks _ _ _ _ ?A ?ka |- _ =>
    exists (Fs ++ [A]), (S gf), gl1, ga1;
    split; [rewrite length_app, Li; cbn [List.length]; lia|];
    rewrite (lin_firstn _ _ _ _ Ni); split; [rewrite !map_app, MF; reflexivity|];
    split; [apply every_app; [exact PFs | apply prop_fits_iff; exact FFn]|];
    split; [apply Forall_app; split; [exact OKs|]; constructor; [exists A, ka; cbn [fst snd]; repeat split; first [apply prop_of_encoded | assumption] | constructor]|];
    cbn [memory next]; split; [lia|]; split; [below_tac | rewrite map_app; reflexivity]
  end.
  Optimize Proof.
  Optimize Heap.
  Unshelve.
  1,3: exists [], 1; eexists _, _; cbn [memory next map firstn every List.length app];
    split; [reflexivity|]; split; [reflexivity|]; split; [exact I|]; split; [apply Forall_nil|];
    split; [lia|]; split; [below_tac|]; rewrite (update_self pa) by lookup_tac; rewrite (update_self pl) by lookup_tac; reflexivity.
  all: intros [Ms ns] (Fs & gf & gl' & ga' & Li & MF & PFs & OKs & Ln & Bs & EM);
    cbn [memory next List.app] in *; subst Ms;
    rewrite length_map in Li, MF, OKs; rewrite firstn_all in MF, OKs.
  Optimize Heap.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: eapply wp_part_at; [cbn [memory root at_cell]; lookup_tac | reflexivity |].
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: rebase.
  all: lazymatch goal with |- wp (system_target _ _ [_; _; ?b; _; _]) _ _ _ => let X := value_at b in let X := prop_of_value X in
    eapply wp_pure;
    [ eapply (target_system arithmetic_system_ok refuse order _ _ _ _ _ ds Fs X L G);
      [ below_tac | split; [assumption | eexists; gives_tac]
      | eapply shows_view; unfold fetch; cbn [memory root at_cell path version lookup current generation contents path_get];
        rewrite !Nat.eqb_refl; reflexivity
      | gives_tac
      | split; [assumption|gives_tac]
      | cbn [root at_cell generation version path]; eapply locals_current_span; [lookup_tac | assumption | assumption]
      | rewrite Li; assumption | exact PFs | first [prop_fits_tac | fits_tac]]
    | intros mSys rSys LSys [(sys & obj & -> & So & Sf & lSys & ADefs) | (vcore & -> & Ce)]
    | intros mSys xSys LSys XS ] end.
  Optimize Proof.
  all: fgo; try solve [close_disturbed | close_rejected].
  Optimize Heap.
  (* The automatic call rule for refutes leaves the checked certificate. *)
  all: destruct Y as [(wc & -> & Ck) | (text & ->)].
  all: fgo; try solve [close_disturbed | close_rejected].
  Optimize Proof.
  all: close_framed; left; split; [eexists; reflexivity|];
    eapply (lin_checks ds L G H _ fs k Fs); [exact OKs | exact MF | reflexivity | ];
    exists lSys; intros l' Hl; unfold linear_at, lin_ok_at_normal; rewrite (ADefs l' Hl); apply check_certificate_canonical, Ck.
Qed.

Lemma query_case_lin : forall pick refuse child float_target int_target traversal orders queries j, child_cases child j ->
  forall fs k, native_evid_size (NELin fs k) <= j -> frame_case (query_frame refuse pick child float_target int_target traversal orders queries) (NELin fs k).
Proof using type_of_ok describe_kind_ok describe_in_context_ok arithmetic_system_ok refutes_ok.
  intros pick refuse child float_target int_target traversal orders queries.
  rewrite <- original_system_frame. apply system_case_lin.
Qed.

Lemma routed_frame_lin : forall pick refuse child float_target int_target traversal j, child_cases child j ->
  forall fs k, native_evid_size (NELin fs k) <= j -> frame_case (routed_frame refuse pick child float_target int_target traversal) (NELin fs k).
Proof using type_of_ok describe_kind_ok describe_in_context_ok arithmetic_system_ok refutes_ok.
  intros pick refuse child float_target int_target traversal.
  rewrite <- original_branch.
  rewrite <- original_query_frame. apply query_case_lin.
Qed.

Lemma open_frame_lin : forall pick refuse child float_target int_target j, child_cases child j ->
  forall fs k, native_evid_size (NELin fs k) <= j -> frame_case (open_frame refuse pick child float_target int_target) (NELin fs k).
Proof using type_of_ok describe_kind_ok describe_in_context_ok arithmetic_system_ok refutes_ok.
  intros pick refuse child float_target int_target. rewrite <- recover_open_frame. apply routed_frame_lin.
Qed.

Lemma frame_lin : forall pick refuse child j, child_cases child j ->
  forall fs k, native_evid_size (NELin fs k) <= j -> frame_case (check_frame refuse pick child) (NELin fs k).
Proof using type_of_ok describe_kind_ok describe_in_context_ok arithmetic_system_ok refutes_ok.
  intros pick refuse child. rewrite <- recover_frame. apply open_frame_lin.
Qed.
End Cases.
