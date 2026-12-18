(* Recursive argument orders for a hypothesis. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelFrameCalls NativeKernelFrameWalks NativeKernelChildDrive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

#[local] Opaque walk_target.
#[local] Ltac enter_seven ::= enter_routed_frame.
#[local] Ltac fgo ::= routed_go.
#[local] Ltac under_ih IH ds L pl pa ::= child_ih IH ds L pl pa.
#[local] Ltac advance_under IH VIH ds L H pl pa next_case ::=
  advance_frame IH VIH ds L H pl pa next_case.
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

Lemma routed_frame_hyp : forall pick refuse child float_target int_target traversal k, frame_case (routed_frame refuse pick child float_target int_target traversal) (NEHyp k).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal k. under_prefix.
  all: udrive (I) validate_ok ds L H pl pa.
  all: try solve [numerals; rewrite ?length_rev in *; lia].
  rewrite length_rev in *.
  replace (((Z.of_nat (List.length H) - 1) mod 18446744073709551616 - Z.of_nat k) mod 18446744073709551616)%Z
    with (Z.of_nat (List.length H - 1 - k)) by (numerals; rewrite (Z.mod_small (Z.of_nat (List.length H) - 1)) by lia; rewrite Z.mod_small by lia; lia).
  rewrite index_value_unsigned. cbv iota.
  destruct (nth_error H k) as [[A bk]|] eqn:Nk; [|apply nth_error_None in Nk; lia].
  assert (Nj : nth_error (map enc_assumption (rev H)) (List.length H - 1 - k) = Some (enc_assumption (A, bk))).
  { rewrite nth_error_map, nth_error_rev. replace (List.length H - S (List.length H - 1 - k)) with k by lia.
    rewrite Nk, (proj2 (Nat.ltb_lt _ _)) by lia. reflexivity. }
  fgo.
  all: try (lazymatch goal with |- wp (fun _ _ => Some Undefined) _ _ _ => exfalso; rewrite ?length_map, ?length_rev in *; lia end).
  lazymatch goal with |- wp (part (at_cell ?a) (PIdx ?j)) _ _ (State ?Mem _) =>
    eapply (wp_part Mem (at_cell a)); [eapply fetch_cell; lookup_tac | apply extends_refl | unfold premises_value; cbn [step_get]; exact Nj |
      let q := fresh "q" in let F := fresh "F" in let R := fresh "R" in intros q F R; cbv beta iota] end.
  assert (Fb : premise_fits (A, bk)) by (eapply every_nth; eassumption). destruct Fb as [FA Fbk]; cbn [fst snd] in *.
  unfold enc_assumption in *; cbn [fst snd] in *. fgo. all: cbn [fst snd] in *.
  all: try solve [numerals; rewrite ?length_rev in *; lia].
  all: try solve [close_framed; refused_tac | close_disturbed].
  all: rewrite ?length_rev in *.
  all: repeat match goal with D : context [(?x mod 18446744073709551616)%Z] |- _ =>
    rewrite (Z.mod_small x) in D by (cbn [fst snd] in *; numerals; lia) end.
  all: try replace ((Z.of_nat (List.length G) - Z.of_nat bk) mod 18446744073709551616)%Z with (Z.of_nat (List.length G - bk))
    by (numerals; rewrite Z.mod_small by lia; lia).
  all: udrive (I) validate_ok ds L H pl pa.
Qed.

Lemma open_frame_hyp : forall pick refuse child float_target int_target k, frame_case (open_frame refuse pick child float_target int_target) (NEHyp k).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target. rewrite <- recover_open_frame. apply routed_frame_hyp.
Qed.

Lemma frame_hyp : forall pick refuse child k, frame_case (check_frame refuse pick child) (NEHyp k).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child. rewrite <- recover_frame. apply open_frame_hyp.
Qed.
End Cases.
