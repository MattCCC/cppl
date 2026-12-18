From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions NativeKernelEvidence NativeTypeAdmission
  NativeKernelChecker NativeKernelSizes NativeKernelValidation NativeCxxPlatform NativeKernelFrameBufferContext NativeKernelValidationSpace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Local Ltac measured_ih IH ds L pl :=
  lazymatch goal with |- wp (kernel _ _ [_; _; _; _; RVal (VInt (KU 32) (Z.of_nat ?d + 1)%Z)]) _ _ _ =>
    replace (Z.of_nat d + 1)%Z with (Z.of_nat (S d)) by lia end;
  let X := lazymatch goal with |- wp (kernel _ _ [_; _; RLoc ?q; _; _]) _ _ _ =>
    lazymatch goal with _ : fetch _ q = Some (VObj _ [(_, enc_prop_node ?X)]) |- _ => X end end in
  eapply (call_measured _ _ IH ds L _ _ pl _ _ _ X); [cbn [native_prop_size] in *; lia | alone_state_tac | cbn [length]; first [assumption | cbn [binders] in *; assumption] | gives_tac | fits_tac | away_tac | lia | |];
  [ let gl := fresh "gl" in let m := fresh "m" in let r := fresh "r" in
    let Lm := fresh "Lm" in let V := fresh "V" in intros gl m r Lm V
  | let gl := fresh "gl" in let vl := fresh "vl" in let m := fresh "m" in
    let x := fresh "x" in let Lm := fresh "Lm" in let V := fresh "V" in intros gl vl m x Lm V ].
(* Keep the byte bound supplied by an actual successful append. *)
Local Ltac space_step :=
  lazymatch goal with
  | |- wp (acquire _ [Append _ _]) _ _ _ =>
      apply wp_append_space;
      [ let Fits := fresh "Fits" in let Room := fresh "Room" in
        intros Fits Room; rewrite ?length_map, ?length_rev in Fits, Room
      | failing ]; cbv beta
  | _ => fstep
  end.
Local Ltac space_go := repeat (repeat space_step; try (split_if; try (exfalso; congruence))).

Local Ltac close_space :=
  close_framed; left; split; [eexists; reflexivity|];
  cbn [binder_peak]; first [eapply room_inside; eassumption | apply room_both; assumption].

Local Ltac space_drive IH ds L pl :=
  space_go; open_results; space_go;
  try solve [close_disturbed | close_rejected | close_space];
  lazymatch goal with
  | |- wp (kernel _ _ _) _ _ _ =>
    measured_ih IH ds L pl;
    [ fstep; rebase;
      lazymatch goal with V : measured _ _ _ ?r |- _ =>
        let w := fresh "w" in let R := fresh "R" in let v := fresh "v" in let Bad := fresh "Bad" in
        destruct V as [[[w ->] R] | (v & -> & Bad)]
      end; space_drive IH ds L pl
    | exc_tac ]
  end.

Local Ltac space_prefix :=
  intros ds L G pc pl b pd depth N n St Fit Gb FP Ab Dp;
  destruct St as (B & [Fds [revision Gc]] & [FL Gd] & Dmax & [gl Ll] & FG & LG & Ac & Ad);
  assert (pl < n) by (eapply B; eassumption);
  pose proof FP as FPs; cbn [fits_prop] in FPs; repeat match type of FPs with _ /\ _ => let F := fresh "FP" in destruct FPs as [F FPs] end;
  enter; bind_framed; space_go;
  try solve [close_framed; refused_tac | close_disturbed].

#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
#[local] Unset Lia Cache.
#[local] Set Default Proof Using "All".

Section Peak.
Hypothesis type_of_ok : type_of_refines.
Hypothesis describe_kind_ok : describe_kind_refines.

Let type_of_rule := rule type_of_ok.
Let describe_kind_rule := rule describe_kind_ok.

#[local] Hint Resolve type_of_rule describe_kind_rule is_supported_type_spec : kernel_specs.
#[local] Hint Resolve box_get_rooted box_star_rooted | 0 : kernel_specs.
#[local] Hint Resolve ty_type_compares : comparisons.
#[local] Hint Extern 1 (locals_at _ _ _) => eapply locals_here; [lookup_tac | assumption | assumption] : kernel_specs.
#[local] Hint Extern 1 (context_at _ _ _) => split; [eassumption | eexists; gives_tac] : kernel_specs.
#[local] Hint Extern 1 (limits_at _ _ _) => split; [eassumption | gives_tac] : kernel_specs.

Lemma measure_next : forall E j, measured_below E j ->
  forall P, native_prop_size P <= j -> measured_case E P.
Proof.
  intros E j IH P Z. destruct P as [T x y|T P|P R|P R|P R| |T P];
    try solve [apply leaf_space; [reflexivity|exact (validate_alone type_of_ok describe_kind_ok _ _)]];
    space_prefix; space_drive IH ds L pl.
Qed.

Theorem validate_space : forall E P, measured_case E P.
Proof.
  intros E P. apply (measure_next E (native_prop_size P)); [|lia]. generalize (native_prop_size P) as j.
  induction j as [|j IH]; intros Q Z; [lia|]. apply (measure_next E j IH). lia.
Qed.
End Peak.
