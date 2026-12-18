(* Symbolically execute validate_proposition on borrowed arguments.
   Each accepted branch supplies the exact final binder generation and
   the allocator counters at which its appends and copies succeeded. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions NativeKernelEvidence NativeTypeAdmission
  NativeKernelChecker NativeKernelSizes NativeKernelValidation NativeCxxPlatform NativeKernelFrameBufferContext NativeKernelValidationSpace
  NativeCxxHeap NativeCxxHeapLogic NativeKernelFrameBuffer NativeKernelFrameBufferAppend NativeKernelValidationClock.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Local Ltac stamped_ih IH ds L pl :=
  lazymatch goal with |- wp (kernel _ _ [_; _; _; _; RVal (VInt (KU 32) (Z.of_nat ?d + 1)%Z)]) _ _ _ =>
    replace (Z.of_nat d + 1)%Z with (Z.of_nat (S d)) by lia end;
  let X := lazymatch goal with |- wp (kernel _ _ [_; _; RLoc ?q; _; _]) _ _ _ =>
    lazymatch goal with _ : fetch _ q = Some (VObj _ [(_, enc_prop_node ?X)]) |- _ => X end end in
  eapply (call_stamped _ _ IH ds L _ _ pl _ _ _ X); [cbn [native_prop_size] in *; lia | alone_state_tac | lookup_tac
  | lazymatch goal with F : fetch ?M ?z = Some _ |- fetch ?N ?z = _ =>
      refine (fetch_extends M N z _ F _); extends_tac end | fits_tac | away_tac | lia | |];
  [ let gl := fresh "gl" in let m := fresh "m" in let r := fresh "r" in
    let Lm := fresh "Lm" in let V := fresh "V" in intros gl m r Lm V
  | let gl := fresh "gl" in let vl := fresh "vl" in let m := fresh "m" in
    let x := fresh "x" in let Lm := fresh "Lm" in let V := fresh "V" in intros gl vl m x Lm V ].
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

Local Ltac close_store :=
  cbn [memory next]; split; [lia|]; eexists; split;
  [first [reflexivity | symmetry; eapply update_self; lookup_tac]|].

Local Ltac accepted_stamp :=
  close_store; left; split; [eexists; reflexivity|]; split; [cbn [binder_changes]; lia|];
  cbn [issued]; first
    [ lia
    | eexists _, _; split; [idtac|split;
      [split; [eassumption|eassumption]| eapply issued_wider; [eassumption|cbn [length]; lia|lia]]]; lia
    | lazymatch goal with
      | |- exists i, issued ?E ?A ?h ?start i /\ _ =>
        match goal with First : issued E A h _ ?z |- _ => exists z; split;
          [eapply issued_wider; [exact First|lia|lia] |eapply issued_wider; [eassumption|lia|lia]] end end ].

Local Ltac stamp_drive IH ds L pl :=
  stamp_go; open_results; stamp_go;
  try solve [close_disturbed | close_store; refused_tac | accepted_stamp];
  lazymatch goal with
  | |- wp (kernel _ _ _) _ _ _ =>
    stamped_ih IH ds L pl;
    [ fstep; rebase;
      lazymatch goal with V : stamped _ _ _ _ _ _ _ ?r |- _ =>
        let w := fresh "w" in let R := fresh "R" in let v := fresh "v" in let Bad := fresh "Bad" in
        let Gen := fresh "Gen" in destruct V as [[[w ->] [Gen R]] | (v & -> & Bad)]
      end; stamp_drive IH ds L pl
    | exc_tac ]
  end.

Local Ltac stamp_prefix :=
  intros ds L G c pl b d depth N n g St Ll Gb FP Ab Dp;
  destruct St as (B & [Fds [revision Gc]] & [FL Gd] & Dmax & _ & FG & LG & Ac & Ad);
  cbn [gives] in Gc, Gd;
  destruct Ac as [Rc _]; destruct Ad as [Rd _]; destruct Ab as [Rb _];
  assert (pl < n) by (eapply B; eassumption);
  pose proof FP as FPs; cbn [fits_prop] in FPs; repeat match type of FPs with _ /\ _ => let F := fresh "FP" in destruct FPs as [F FPs] end;
  enter; stamp_go;
  try solve [close_store; refused_tac | close_disturbed].
#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
#[local] Unset Lia Cache.
#[local] Set Default Proof Using "All".

Section Ticks.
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

Lemma stamp_next : forall E j, stamped_below E j ->
  forall P, native_prop_size P <= j -> stamped_case E P.
Proof.
  intros E j IH P Z. destruct P as [T x y|T P|P R|P R|P R| |T P];
    stamp_prefix; stamp_drive IH ds L pl.
Qed.

Theorem validate_ticks : forall E P, stamped_case E P.
Proof.
  intros E P. apply (stamp_next E (native_prop_size P)); [|lia]. generalize (native_prop_size P) as j.
  induction j as [|j IH]; intros Q Z; [lia|]. apply (stamp_next E j IH). lia.
Qed.
End Ticks.
