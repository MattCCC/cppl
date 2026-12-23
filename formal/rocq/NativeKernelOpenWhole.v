(* The guarded `check` on whole arguments: the last statement of
   NativeKernelOpenCoverage, proved.

   Both walks answer true, and the statements after the guard are those of the
   pinned text. They are run here as NativeKernelAcceptance runs the pinned
   text, with the closed specifications of the functions they call
   (NativeKernelCheckRefinement), so the guarantee is the same: the proposition
   given is published only if the model accepts it on the same evidence, memory
   is as it was, and only a failure to get storage escapes
   (`kernel_keeps_whole`). With the refusal of gaps, every call ends, whatever
   object the caller built (`guarded_check_terminates`). *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution KernelFuel EvidenceReplay
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeCxxRepresentation NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes
  NativeKernelUnder NativeKernelValidation NativeKernelRefutes NativeKernelContextAgreement NativeKernelRepresentation KernelEntry NativeObligations
  NativeKernelSoundness NativeKernelAcceptance NativeKernelCheckRefinement NativeKernelVerdict NativeKernelOpenObjects NativeKernelGuardText
  NativeKernelOpenCoverage NativeKernelGuardRun NativeKernelGuardWalks NativeKernelGuardEntry NativeKernelOpenRefusal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.
#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
#[local] Unset Lia Cache.

Local Ltac public_state :=
  unfold alone_state, proof_state; repeat match goal with |- _ /\ _ => split end;
  first [ below_tac | (split; [assumption | eexists; gives_tac]) | (split; [assumption | gives_tac]) | lia | assumption
        | (eexists; lookup_tac) | away_tac | exact I | (cbn [List.length]; unfold fits_size; numerals; lia) ].
Local Ltac forget_unused :=
  repeat match goal with K : state -> control -> Prop, HK : forall t c, _ -> ?K t c |- _ =>
    lazymatch goal with |- context [K] => fail | _ => idtac end; clear HK K end.
(* The lemmas of NativeKernelAcceptance, of the closed checker. *)
Local Abbreviation validate_zero := (validate_from_zero type_of_ok describe_kind_holds check_under_holds).
Local Abbreviation under_zero := (under_from_zero type_of_ok describe_kind_holds check_under_holds).
Local Abbreviation acceptance := (acceptance_made type_of_ok describe_kind_holds check_under_holds).

Lemma guarded_replayable : forall refuse a b c d ds revision P e L M n,
  below n M -> context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  pure (guarded refuse guarded_check_point [a; b; c; d]) M n (replayable ds revision L P e) only_allocation.
Proof.
  intros refuse a b c d ds revision P e L M n B Fds FP Fe FL Ga Gb Gc Gd.
  destruct (prop_is_open P FP) as [WP EP]. destruct (evid_is_open e Fe) as [We Ee]. rewrite <- EP in Gb. rewrite <- Ee in Gc.
  apply (guarded_check_run refuse a b c d ds revision (any_of_prop P) (any_of_evid e) L M n _ _ B Ga Gb Gc Gd).
  intros T t W k0 E p0 p1 p2 p3 M3 n3 B3 L3 X3 F0 F1 F2 F3 HW HE. clear Ga Gb Gc Gd.
  specialize (HW (any_of_prop P)). specialize (HE (any_of_evid e)). unfold walks_one in HW, HE.
  rewrite EP, WP in HW. rewrite EP in F1. rewrite Ee, We in HE. rewrite Ee in F2. clear WP EP We Ee. run_check. fgo.
  1: unfold limits_fit, fits_index in FL; lia.
  1: leave; right; eexists; reflexivity.
  all: try solve [uncaught_storage; leave; reflexivity].
  walk_call HW. fgo. walk_call HE. fgo. clear HW HE.
  assert (Dmax : (Z.of_nat (max_term_depth L) < 4294967295)%Z) by (apply Z.le_neq; split; [unfold limits_fit in FL; numerals; lia | exact D]).
  pose proof (fetch_root _ _ _ _ F0 B3) as R0. pose proof (fetch_root _ _ _ _ F1 B3) as R1.
  pose proof (fetch_root _ _ _ _ F2 B3) as R2. pose proof (fetch_root _ _ _ _ F3 B3) as R3.
  apply (wp_alike _ _ _ _ _ _ _ (validate_zero refuse _ _ _ _)).
  eapply (call_alone refuse (S (native_prop_size P)) (fun Q _ => validate_alone type_of_ok describe_kind_holds refuse Q) ds L [] (RLoc p0) n1 (RLoc p1) (RLoc p3) 0 P);
    [lia | public_state | gives_tac | exact FP | away_tac | lia | |].
  2: { intros gl vl m x Lm Ax. cbn [update]; rewrite ?Nat.eqb_refl. destruct x; try discriminate Ax; fgo. }
  intros gl m r Lm V. cbn [update]; rewrite ?Nat.eqb_refl. destruct V as [[[w ->] (Q & EQ & VQ)] | (v & -> & (k & text & _ & ->))].
  2: { fgo; try solve [uncaught_storage; leave; reflexivity]. leave. right. eexists. reflexivity. }
  apply encoded_prop in EQ. subst P. fgo.
  apply (wp_alike _ _ _ _ _ _ _ (under_zero refuse _ _ _ _ _ _)).
  eapply (call_under refuse (check_under_holds refuse) ds L [] [] (RLoc p0) n1 (S m) (RLoc p1) (RLoc p2) (RLoc p3) 0 Q e);
    [public_state | gives_tac | apply prop_fits_iff; exact FP | away_tac | gives_tac | exact Fe | away_tac | lia | |].
  2: { intros gl' vl ga va m' x Lm' Hx. cbn [update]; rewrite ?Nat.eqb_refl, update_cons by lia; cbn [update]; rewrite ?Nat.eqb_refl.
       destruct Hx as [Hx|Hx]; [destruct x; try discriminate Hx | subst x]; forget_unused; fgo.
       all: try solve [uncaught_storage; leave; reflexivity].
       all: leave; first [reflexivity | right; eexists; reflexivity]. }
  intros gl' ga m' r Lm' V. cbn [update]; rewrite ?Nat.eqb_refl, update_cons by lia; cbn [update]; rewrite ?Nat.eqb_refl.
  destruct V as [[[w' ->] (k & Ek & Ck)] | (v & -> & (k & text & _ & ->))].
  2: { fgo; try solve [uncaught_storage; leave; reflexivity]. leave. right. eexists. reflexivity. }
  fgo.
  eapply wp_mono; [eapply acceptance; [below_tac | | | exact F0 | exact F1 | exact FP]; extends_tac | |].
  2: { intros [M' m''] x [EM [Lm2 Hx]]. cbn [memory next] in EM, Lm2. subst M'. destruct x; try discriminate Hx; fgo. }
  intros [M' m''] r [EM [Lm2 Hr]]. cbn [memory next] in EM, Lm2. subst M'. rewrite Hr. fgo; try solve [uncaught_storage; leave; reflexivity]. leave. left.
  exists (VObj C_Acceptance [(F_proposition_, enc_of_prop Q); (F_revision, VShared revision); (F_valid, VBool true)]), Q, k.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exact (conj Ek (conj VQ (conj Ck Dmax))).
Qed.

Lemma guarded_decides : forall refuse a b c d ds revision P e L M n,
  below n M -> context_fits ds -> fits_prop P -> fits_evid e -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_prop P) b ->
  argument_is (State M n) (enc_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  pure (guarded refuse guarded_check_point [a; b; c; d]) M n (decided ds revision L P e) only_allocation.
Proof.
  intros refuse a b c d ds revision P e L M n B Fds FP Fe FL Ga Gb Gc Gd.
  eapply pure_weaken; [exact (guarded_replayable refuse a b c d ds revision P e L M n B Fds FP Fe FL Ga Gb Gc Gd) | | auto].
  intros r [(v & Q & k & R & A & Goal & Ek & VQ & Ck & _)|Reject]; [|now right].
  left. exists v, Q, k. split; [exact R|]. split; [exact A|]. split; [exact Goal|].
  split; [rewrite <- evidence_entry; symmetry; apply encoded_evid; exact Ek | exact (checked_in_context ds L Q k VQ Ck)].
Qed.

Lemma whole_ends : forall c, open_callable c -> walk_prop (open_goal c) = true -> walk_evid (open_evidence c) = true -> exists o,
  ends (guarded (open_machine c) guarded_check_point (open_arguments c)) (open_before c) o /\
  match o with
  | Returned t r => memory t = memory (open_before c) /\ next (open_before c) <= next t /\
      decided (open_definitions c) (open_revision c) (open_limits c) (filled_prop (open_goal c)) (filled_evid (open_evidence c)) r
  | Raised t x => memory t = memory (open_before c) /\ next (open_before c) <= next t /\ only_allocation x
  | Undefined | Terminated => False
  end.
Proof.
  intros c Hc WP We. pose proof (whole_call_callable c Hc WP We) as (B & _ & A1 & A2 & A3 & A4 & R1 & R2 & R3 & R4). clear Hc WP We.
  apply lies_representable, context_member_fits in R1. apply lies_representable, prop_fits' in R2.
  apply lies_representable, evidence_fits in R3. apply lies_representable, limits_member_fit in R4.
  destruct c as [refuse low dep [M n] ds rev C P e L a b cv dv]. unfold whole_call, open_arguments in *.
  cbn [open_machine open_low_byte_first open_depth open_before open_definitions open_revision open_model open_goal open_evidence open_limits
    open_context_argument open_goal_argument open_evidence_argument open_limits_argument machine low_byte_first depth before definitions revision
    model_context goal evidence limits context_argument goal_argument evidence_argument limits_argument memory next] in *.
  exact (guarded_decides refuse a b cv dv ds rev (filled_prop P) (filled_evid e) L M n B R1 R2 R3 R4 A1 A2 A3 A4).
Qed.

Theorem kernel_keeps_whole : native_kernel_keeps_whole.
Proof.
  intros c Hc WP We. pose proof (whole_call_callable c Hc WP We) as Hw. pose proof Hw as (_ & Ctx & _).
  unfold open_run. fold (open_arguments c). destruct (guarded _ _ _ _ _) as [o'|] eqn:E; [|exact I].
  destruct (whole_ends c Hc WP We) as [o [[N R] H]].
  pose proof (guarded_deeper _ _ _ _ _ (Nat.max (open_depth c) N) _ (Nat.le_max_l _ _) E) as E'.
  rewrite (R (Nat.max (open_depth c) N) (Nat.le_max_r _ _)) in E'. injection E' as ->.
  destruct o' as [t r|t x| |]; try contradiction; cbn [ends_exactly].
  - destruct H as (HM & HN & D). split; [|exact (left_from (whole_call c) t Hw HM HN)].
    destruct D as [(v & Q & k & -> & HA & HP & He & K) | (v & ->)]; [left | right; exists v; reflexivity].
    exists Q. unfold accepted in HA. subst v. split; [reflexivity|].
    split; [exact HP|]. destruct (K _ Ctx) as [l Kl]. exists k, (S (max_term_depth (limits (whole_call c)))), l.
    split; [exact He | exact (Kl l (le_n l))].
  - destruct H as (HM & HN & A). split; [exact (left_from (whole_call c) t Hw HM HN)|]. split; [exact A|].
    destruct (guarded_refused _ _ _ _ _ _ _ E A) as (op & i & ds & S). split; [exists op, i, ds; exact S | exact (serve_failure _ op ds i x S)].
Qed.

(* The guarded text ends on every object, whole or not. *)
Theorem guarded_check_terminates : forall c, open_callable c -> exists d, forall more,
  guarded (open_machine c) guarded_check_point [open_context_argument c; open_goal_argument c; open_evidence_argument c; open_limits_argument c]
    (d + more) (open_before c) <> None.
Proof.
  intros c Hc. destruct (walk_prop (open_goal c)) eqn:WP; [|exact (kernel_terminates_on_gaps c Hc (or_introl WP))].
  destruct (walk_evid (open_evidence c)) eqn:We; [|exact (kernel_terminates_on_gaps c Hc (or_intror We))].
  destruct (whole_ends c Hc WP We) as [o [[N R] _]]. exists N. intros more. fold (open_arguments c). rewrite (R (N + more) ltac:(lia)). discriminate.
Qed.
