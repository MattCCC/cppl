(* check_under on conditional elimination, from check.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.
(* lia without the continuations of the code, which zify would walk through on every call. *)
#[local] Ltac lia ::= repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X end; Zify.zify; xlia zchecker.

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
(* The selected term the rule builds fits when its parts do. *)
Lemma select_fits : forall w s c t f, fits_type (RawInt w s) -> fits_term c -> fits_term t -> fits_term f ->
  fits_term (NPrim 8 w s [c; t; f]).
Proof.
  intros w s c t f T Fc Ft Ff. cbn [fits_type] in T. cbn [fits_term every List.length].
  unfold fits_byte, fits_size in *. repeat split; try tauto; lia.
Qed.
#[local] Hint Extern 1 (fits_term (NPrim 8 _ _ _)) => apply select_fits; assumption : kernel_specs.
#[local] Hint Resolve ty_compares_any : comparisons.
Lemma fetch_cons_transfer : forall a c M M' p v,
  (fetch M p = Some v -> fetch M' p = Some v) -> fetch ((a, c) :: M) p = Some v -> fetch ((a, c) :: M') p = Some v.
Proof. intros a c M M' p v T F. unfold fetch in *. cbn [lookup] in *. destruct (Nat.eqb (root p) a); [exact F | exact (T F)]. Qed.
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
Lemma select_decodes : forall w s c t f u, term_of_native (NPrim 8 w s [c; t; f]) = Some u ->
  exists c' t' f', term_of_native c = Some c' /\ term_of_native t = Some t' /\ term_of_native f = Some f'.
Proof.
  intros w s c t f u E. cbn [term_of_native map collect] in E.
  destruct (term_of_native c), (term_of_native t), (term_of_native f); try solve [do 3 eexists; repeat split]; cbn in E;
    destruct (sign_of s); discriminate.
Qed.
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

(* UNFINISHED (see NOTES-Cond.md): under_cond stops at the first recursive check_under call.

Lemma under_cond : forall refuse j, under_below refuse j ->
  forall T0 c0 t0 f0 M0 e1 e2, native_evid_size (NECond T0 c0 t0 f0 M0 e1 e2) <= j -> under_case refuse (NECond T0 c0 t0 f0 M0 e1 e2).
Proof.
  intros refuse j IH T0 c0 t0 f0 M0 e1 e2 Z. under_prefix.
  all: udrive IH validate_ok ds L H pl pa.
  all: destruct T0 as [w s | | | |]; cbn [form] in *; try discriminate.
  all: udrive IH validate_ok ds L H pl pa.
  all: fold_selected w s c0 t0 f0; udrive IH validate_ok ds L H pl pa.
  all: push_selected_type G; udrive IH validate_ok ds L H pl pa.
  all: decode_selected; udrive IH validate_ok ds L H pl pa.
  all: idtac "REMAINING".
  Set Printing Width 250. Set Printing Depth 8. all: report.
Qed. *)
End Cases.
