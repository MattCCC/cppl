From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder NativeCxxPlatform NativeKernelFrameBufferContext
  NativeKernelFrameBufferLayers NativeKernelFrameBufferNested NativeKernelValidationClock NativeKernelEvidenceClock.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.
Lemma introduction_interval : forall ts E h n m, introduction_ticks E ts h n m ->
  forall l r, l <= n -> m <= r -> introduction_ticks E ts h l r.
Proof.
  intros ts E h n m Run l r Lo Hi.
  pose proof (introductions_later _ _ _ _ _ Run r Hi) as Wider.
  destruct ts; cbn [introduction_ticks] in *; [lia|].
  destruct Wider as [i [j [Before Tail]]]. exists i, j. split; [lia|exact Tail].
Qed.

(* lia without what it would only walk through: the continuations of the code,
   and the disequalities, on each of which it splits. Only a disequality can
   follow from another one. *)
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

Local Ltac stamp_step :=
  lazymatch goal with
  | |- wp (acquire _ [Append _ _]) _ _ _ =>
      apply wp_paid_append;
      [ let Fits := fresh "Fits" in let Pay := fresh "Pay" in
        intros Fits Pay; rewrite ?length_map, ?length_rev in Fits, Pay
      | failing ]; cbv beta
  | |- wp (copy _ ?v) _ _ _ =>
      lazymatch eval lazy in (is_scalar v) with
      | true => fstep
      | _ => let m := fresh "m" in let L := fresh "L" in let CP := fresh "CP" in
             apply wp_paid_copy; [copying_tac | intros m L CP | failing]; cbv beta iota
      end
  | _ => fstep
  end.
Local Ltac stamp_go := repeat (repeat stamp_step; try (split_if; try (exfalso; congruence))).

Local Ltac intro_ih IH ds L pl pa :=
  lazymatch goal with |- wp (kernel _ _ [_; _; _; _; _; _; RVal (VInt (KU 32) (Z.of_nat ?d + 1)%Z)]) _ _ _ =>
    replace (Z.of_nat d + 1)%Z with (Z.of_nat (S d)) by lia end;
  lazymatch goal with |- wp _ _ _ (State ?N ?k) =>
    let B := fresh "B" in assert (B : below k N) by below_tac end;
  eapply (call_introduction _ _ _ _ IH ds L _ _ _ pl pa);
  [proof_state_tac
  |lazymatch goal with F : fetch ?M ?z = Some _ |- fetch ?N ?z = _ =>
      refine (fetch_extends M N z _ F _); extends_tac end
  |assumption|away_tac
  |lazymatch goal with F : fetch ?M ?z = Some _ |- fetch ?N ?z = _ =>
      refine (fetch_extends M N z _ F _); extends_tac end
  |assumption|away_tac|lia| |];
  [ let gl := fresh "gl" in let ga := fresh "ga" in let m := fresh "m" in let r := fresh "r" in
    let Lm := fresh "Lm" in let V := fresh "V" in intros gl ga m r Lm V
  | let gl := fresh "gl" in let ga := fresh "ga" in let vl := fresh "vl" in let va := fresh "va" in let m := fresh "m" in
    let x := fresh "x" in let Lm := fresh "Lm" in let V := fresh "V" in intros gl vl ga va m x Lm V ].

Local Ltac paid_intro :=
  close_framed; left; split; [eexists; reflexivity|]; cbn [introduction_ticks];
  eexists _, _; split; [idtac|split; [split; [eassumption|eassumption]
    |eapply introduction_interval; [eassumption|lia|lia]]]; lia.

Lemma intro_step : forall E T ts Q e, intro_case E ts Q e -> intro_case E (T :: ts) Q e.
Proof.
  intros E T ts Q e IH ds L G H ctx pl pa q k lim depth N n St Gb FP Ab Gc Fc Ac Dp.
  destruct St as (B & [Fds [revision Gx]] & [FL Gd] & Dmax & Npa & [gl Ll] & [ga La] & FG & LG & FH & LH & Ax & Ad).
  assert (pl < n) by (eapply B; eassumption). assert (pa < n) by (eapply B; eassumption).
  destruct Ax as [Xl Xa]. destruct Ad as [Dl Da]. destruct Ab as [Bl Ba]. destruct Ac as [Cl Ca].
  cbn [gives] in Gx, Gd. cbn [quantified introductions] in Gb, FP, Gc, Fc.
  destruct FP as [FT Body]. destruct Fc as [FC ProofBody].
  enter_seven; stamp_go; try solve [close_rejected | close_disturbed].
  all: intro_ih IH ds L pl pa; [reframe; fstep; rebase|
    exc_tac].
  all: match goal with V : timed_intro _ _ _ _ _ ?r |- _ =>
         destruct V as [[[w ->] Tail]|(v & -> & Bad)] end;
    stamp_go; try solve [close_disturbed | close_rejected | paid_intro].
Qed.

Theorem intro_ticks : forall E, check_under_at E -> forall ts Q e, intro_case E ts Q e.
Proof.
  intros E Under ts. induction ts; intros Q e.
  - exact (intro_nil _ Under Q e).
  - apply intro_step. apply IHts.
Qed.
End Cases.
