(* validate_proposition of check.cpp where there are no premises yet: the
   public check calls it before it makes the buffer of the premises, so the
   buffer of the types is the only object that changes. The posts are those of
   a proof context whose two buffers are that one. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions NativeKernelEvidence NativeTypeAdmission
  NativeKernelChecker NativeKernelSizes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition alone_state (ds : list definition) (L : core_limits) (G : list ty) (pc pd : rv) (pl : nat) (N : heap) (n : nat) : Prop :=
  below n N /\ context_at N pc ds /\ limits_at N pd L /\ (Z.of_nat (max_term_depth L) < 4294967295)%Z /\
  (exists g, lookup pl N = Some (Cell g (locals_value G))) /\ every ty_fits G /\ fits_size (List.length G) /\
  away pc pl pl /\ away pd pl pl.
Definition alone_case (refuse : nat -> nat -> bool) (P : native_prop) : Prop :=
  forall ds L G pc pl b pd depth N n,
  alone_state ds L G pc pd pl N n -> gives N b (enc_prop P) -> fits_prop P -> away b pl pl -> (Z.of_nat depth < 4294967296)%Z ->
  wp (kernel refuse (check_function "validate_proposition" 0)
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))])
    (framed_post N n pl pl (locals_value G) (locals_value G) (validated ds G P))
    (disturbed_post N n pl pl (fun x => x = AllocationFailure)) (State N n).
Definition alone_below (refuse : nat -> nat -> bool) (j : nat) : Prop :=
  forall P, native_prop_size P < j -> alone_case refuse P.

Lemma call_alone : forall refuse j, alone_below refuse j ->
  forall ds L G pc pl b pd depth P N n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  native_prop_size P < j ->
  alone_state ds L G pc pd pl N n -> gives N b (enc_prop P) -> fits_prop P -> away b pl pl ->
  (Z.of_nat depth < 4294967296)%Z ->
  (forall gl m r, n <= m -> validated ds G P r -> Q (State (update pl (Cell gl (locals_value G)) N) m) r) ->
  (forall gl vl m x, n <= m -> x = AllocationFailure -> E (State (update pl (Cell gl vl) N) m) x) ->
  wp (kernel refuse (check_function "validate_proposition" 0)
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))]) Q E (State N n).
Proof.
  intros refuse j V ds L G pc pl b pd depth P N n Q E Z S Gb Fb Ab D KQ KE.
  eapply wp_mono; [exact (V P Z ds L G pc pl b pd depth N n S Gb Fb Ab D) | |].
  - intros [M m] r [Hm [(gl & ga & EM) R]]. cbn [memory next] in *. subst M. rewrite update_update. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) R]]. cbn [memory next] in *. subst M. rewrite update_update. auto.
Qed.

Ltac alone_state_tac :=
  unfold alone_state; repeat match goal with |- _ /\ _ => split end;
  first [ below_tac | (split; [assumption | eexists; gives_tac]) | (split; [assumption | gives_tac]) | lia | assumption
        | (eexists; lookup_tac) | (cbn [away]; split; cbn [root at_cell member] in *; first [assumption | congruence | lia])
        | (cbn [every]; split; assumption) | (cbn [List.length]; rewrite ?length_rev in *; assumption) ].
Local Ltac validate_ih IH ds L H pl pa ::=
  lazymatch goal with |- wp (kernel _ _ [_; _; _; _; RVal (VInt (KU 32) (Z.of_nat ?d + 1)%Z)]) _ _ _ =>
    replace (Z.of_nat d + 1)%Z with (Z.of_nat (S d)) by lia end;
  let X := lazymatch goal with |- wp (kernel _ _ [_; _; RLoc ?q; _; _]) _ _ _ =>
    lazymatch goal with _ : fetch _ q = Some (VObj _ [(_, enc_prop_node ?X)]) |- _ => X end end in
  eapply (call_alone _ _ IH ds L _ _ pl _ _ _ X); [cbn [native_prop_size] in *; lia | alone_state_tac | gives_tac | fits_tac | away_tac | lia | |];
  [ let gl := fresh "gl" in let m := fresh "m" in let r := fresh "r" in
    let Lm := fresh "Lm" in let V := fresh "V" in intros gl m r Lm V
  | let gl := fresh "gl" in let vl := fresh "vl" in let m := fresh "m" in
    let x := fresh "x" in let Lm := fresh "Lm" in let V := fresh "V" in intros gl vl m x Lm V ].
Ltac alone_prefix :=
  intros ds L G pc pl b pd depth N n St Gb FP Ab Dp;
  destruct St as (B & [Fds [revision Gc]] & [FL Gd] & Dmax & [gl Ll] & FG & LG & Ac & Ad);
  assert (pl < n) by (eapply B; eassumption);
  pose proof FP as FPs; cbn [fits_prop] in FPs; repeat match type of FPs with _ /\ _ => let F := fresh "FP" in destruct FPs as [F FPs] end;
  enter; bind_framed; fgo;
  try solve [close_framed; refused_tac | close_disturbed].

#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
#[local] Unset Lia Cache.
#[local] Set Default Proof Using "All".

Section Validation.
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

Lemma alone_next : forall refuse j, alone_below refuse j -> forall P, native_prop_size P <= j -> alone_case refuse P.
Proof.
  intros refuse j IH P Z. destruct P as [T x y|T P|P R|P R|P R| |T P]; alone_prefix; vdrive IH ds L (@nil (prop * nat)) pl pl.
Qed.
Theorem validate_alone : forall refuse P, alone_case refuse P.
Proof.
  intros refuse P. apply (alone_next refuse (native_prop_size P)); [|lia]. generalize (native_prop_size P) as j.
  induction j as [|j IH]; intros Q Z; [lia|]. apply (alone_next refuse j IH). lia.
Qed.
End Validation.
