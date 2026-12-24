(* What `check` does with an object that has a gap: the first three statements
   of NativeKernelOpenCoverage, proved.

   A call whose proposition or evidence holds a variant without a value or an
   empty Box ends, with a Rejection or without storage for one, and memory is
   as it was (`kernel_refuses_gaps`, `kernel_terminates_on_gaps`). The Rejection
   has the kind and the text RFC 0069 gives it (`gap_refusal_is`). Four runs
   show that such refusals are reached, of a gap at the root and of one below
   it, in the proposition and in the evidence (`each_gap_refused_somewhere`,
   `gap_refused_somewhere`). *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Certificate KernelFuel NativeExecution NativeTypeAdmission NativeKernelObjects NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic
  NativeCxxRepresentation NativeKernelProgram NativeKernelDepth NativeKernelEncoding NativeKernelRepresentation NativeKernelLogic NativeKernelInterface KernelEntry NativeObligations NativeKernelSoundness
  NativeKernelBoxes NativeKernelOpenObjects NativeKernelOpenCoverage NativeKernelGuardWalks NativeKernelGuardEntry NativeKernelAcceptance.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The Rejection a gap gets: the depth limit is tested first, then the
   proposition is walked, then the evidence. *)
Definition gap_rejection (P : any_prop) (L : core_limits) : value :=
  if (Z.of_nat (max_term_depth L) =? 2 ^ 32 - 1)%Z then rejection 4 "depth limit leaves no room for a checked successor"
  else if walk_prop P then rejection 1 "proof term holds a valueless variant or an empty Box"
  else rejection 0 "proposition holds a valueless variant or an empty Box".
Lemma gap_answered : forall P e L r, walk_prop P = false \/ walk_evid e = false -> entry_answer P e L = CReturn r -> r = rejected (gap_rejection P L).
Proof.
  intros P e L r Gap H. unfold entry_answer, guard_answer, full_depth in H. unfold gap_rejection.
  destruct (_ =? _)%Z; [injection H as <-; reflexivity|]. destruct (walk_prop P); [|injection H as <-; reflexivity].
  destruct (walk_evid e); [destruct Gap as [X|X]; discriminate X | injection H as <-; reflexivity].
Qed.
Theorem gap_refused : forall refuse a b c d ds revision P e L M n, below n M -> limits_fit L ->
  argument_is (State M n) (enc_context ds revision) a -> argument_is (State M n) (enc_any_prop P) b ->
  argument_is (State M n) (enc_any_evid e) c -> argument_is (State M n) (enc_limits L) d ->
  walk_prop P = false \/ walk_evid e = false ->
  pure (kernel refuse entry_point [a; b; c; d]) M n (fun r => r = rejected (gap_rejection P L)) only_allocation.
Proof.
  intros refuse a b c d ds revision P e L M n B FL Ga Gb Gc Gd Gap. apply pure_enter. rewrite check_body_binds.
  eapply pure_argument; [exact B | exact Ga | reflexivity | right; reflexivity |]. intros M0 p0 n0 B0 L0 X0 F0.
  eapply pure_argument; [exact B0 | eapply argument_later; [exact Gb | extends_tac] | reflexivity | right; reflexivity |]. intros M1 p1 n1 B1 L1 X1 F1.
  eapply pure_argument; [exact B1 | eapply argument_later; [exact Gc | extends_tac] | reflexivity | right; reflexivity |]. intros M2 p2 n2 B2 L2 X2 F2.
  eapply pure_argument; [exact B2 | eapply argument_later; [exact Gd | extends_tac] | reflexivity | right; reflexivity |]. intros M3 p3 n3 B3 L3 X3 F3.
  clear Ga Gb Gc Gd. unfold pure.
  apply (check_enters refuse (kernel refuse) (kernel_beside_itself refuse) p0 p1 p2 p3 P e L M3 n3);
    [exact B3 | exact FL | fetch_tac | fetch_tac | exact F3 | | |].
  - intros m x Lm Ox. split; [reflexivity | split; [exact Lm | exact Ox]].
  - intros m r Lm Answer. split; [reflexivity | split; [exact Lm | exact (gap_answered P e L r Gap Answer)]].
  - intros w Answer. exfalso. unfold entry_answer, guard_answer in Answer. destruct (full_depth L); [discriminate Answer|].
    destruct Gap as [W|W]; rewrite W in Answer; [discriminate Answer|]. destruct (walk_prop P); discriminate Answer.
Qed.

Definition open_arguments (c : open_call) : list rv := [open_context_argument c; open_goal_argument c; open_evidence_argument c; open_limits_argument c].
Lemma open_representable : forall c v, open_lies c v -> representable (open_machine c) kernel_underlying v.
Proof. intros c v H. pose proof (native_representable _ _ _ _ H) as R. exact (Forall_inv R). Qed.

Lemma gap_ends : forall c, open_callable c -> has_gap c -> exists o,
  ends (kernel (open_machine c) entry_point (open_arguments c)) (open_before c) o /\
  match o with
  | Returned t r => memory t = memory (open_before c) /\ r = rejected (gap_rejection (open_goal c) (open_limits c))
  | Raised t x => memory t = memory (open_before c) /\ only_allocation x
  | Undefined | Terminated => False
  end.
Proof.
  intros c (B & _ & A1 & A2 & A3 & A4 & _ & _ & _ & R4) Gap. apply open_representable, limits_member_fit in R4.
  destruct c as [refuse low dep [M n] ds rev C P e L a b cv dv]. unfold open_arguments, has_gap in *.
  cbn [open_machine open_low_byte_first open_depth open_before open_definitions open_revision open_model open_goal open_evidence open_limits
    open_context_argument open_goal_argument open_evidence_argument open_limits_argument memory next] in *.
  destruct (gap_refused refuse a b cv dv ds rev P e L M n B R4 A1 A2 A3 A4 Gap) as [o [R H]].
  exists o. split; [exact R|]. destruct o as [t r|t x| |]; try exact H; destruct H as (HM & _ & H); auto.
Qed.

Lemma gap_run : forall c o, open_callable c -> has_gap c -> open_run c = Some o ->
  match o with
  | Returned t r => memory t = memory (open_before c) /\ r = rejected (gap_rejection (open_goal c) (open_limits c))
  | Raised t x => memory t = memory (open_before c) /\ storage_failure x = true /\ failure_of (open_machine c) x
  | Undefined | Terminated => False
  end.
Proof.
  intros c o' Hc Gap E. unfold open_run in E. fold (open_arguments c) in E. destruct (gap_ends c Hc Gap) as [o [[N R] H]].
  pose proof (kernel_deeper _ _ _ _ _ (Nat.max (open_depth c) N) _ (Nat.le_max_l _ _) E) as E'.
  rewrite (R (Nat.max (open_depth c) N) (Nat.le_max_r _ _)) in E'. injection E' as ->.
  destruct o' as [t r|t x| |]; try exact H. destruct H as [HM H]. split; [exact HM|]. split; [exact H|].
  destruct (kernel_refused _ _ _ _ _ _ _ E H) as (op & i & ds & S). exact (serve_failure _ op ds i x S).
Qed.
Theorem kernel_refuses_gaps : native_kernel_refuses_gaps.
Proof.
  intros c Hc Gap. pose proof (gap_run c) as H. destruct (open_run c) as [o|]; [|exact I]. specialize (H o Hc Gap eq_refl).
  destruct o as [t r|t x| |]; try exact H. destruct H as [HM ->]. split; [eexists; reflexivity | exact HM].
Qed.
(* The Rejection is the one RFC 0069 names, in kind and text. *)
Theorem gap_refusal_is : forall c after r, open_callable c -> has_gap c -> open_run c = Some (Returned after r) ->
  r = rejected (gap_rejection (open_goal c) (open_limits c)).
Proof. intros c after r Hc Gap E. exact (proj2 (gap_run c _ Hc Gap E)). Qed.

Theorem kernel_terminates_on_gaps : native_kernel_terminates_on_gaps.
Proof.
  intros c Hc Gap. destruct (gap_ends c Hc Gap) as [o [[N R] _]]. exists N. intros more. fold (open_arguments c).
  rewrite (R (N + more) ltac:(lia)). discriminate.
Qed.

(* A call that hands all four objects over as values, with nothing defined. *)
Definition plain_open_call (P : any_prop) (e : any_evid) : open_call :=
  OpenCall plain_platform true (Z.to_nat 20000) (State [] 0) [] None empty_context P e declared_limits
    (RVal (enc_context [] None)) (RVal (enc_any_prop P)) (RVal (enc_any_evid e)) (RVal (enc_limits declared_limits)).
Lemma plain_open_callable : forall P e,
  laid_out plain_platform kernel_underlying [enc_any_prop P] = true -> laid_out plain_platform kernel_underlying [enc_any_evid e] = true ->
  open_callable (plain_open_call P e).
Proof.
  intros P e HP He. split; [intros a c H; discriminate H|]. split; [split; reflexivity|]. do 4 (split; [intros d; reflexivity|]).
  split; [apply laid_out_native; vm_compute; reflexivity|]. split; [apply laid_out_native, HP|]. split; [apply laid_out_native, He|].
  apply laid_out_native. vm_compute. reflexivity.
Qed.
Definition refused_as (kind : Z) (c : open_call) : Prop := open_callable c /\ has_gap c /\ exists after detail,
  open_run c = Some (Returned after (RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false
    (VObj C_Rejection [(F_kind, VEnum E_RejectionKind kind); (F_detail, VStr detail)])))).
Ltac refused_now :=
  split; [apply plain_open_callable; vm_compute; reflexivity | split; [first [left; reflexivity | right; reflexivity] | eexists _, _; vm_compute; reflexivity]].
(* Both gaps, in the proposition (RejectionKind::MalformedProposition) and in
   the evidence (RejectionKind::MalformedProofTerm). *)
Theorem each_gap_refused_somewhere :
  refused_as 0 (plain_open_call NoProp AnyRefl) /\ refused_as 0 (plain_open_call (AnyAll (RawInt 8 0) None) AnyRefl) /\
  refused_as 1 (plain_open_call AnyFalse NoEvid) /\ refused_as 1 (plain_open_call AnyFalse (AnyAndI (Some AnyRefl) None)).
Proof. split; [refused_now | split; [refused_now | split; refused_now]]. Qed.
Theorem gap_refused_somewhere : gap_refusal_reachable.
Proof.
  destruct each_gap_refused_somewhere as [(Hc & Gap & after & detail & R) _]. eexists _, after, _. exact (conj Hc (conj Gap R)).
Qed.

(* Calls that meet the premises of the statements, with a gap and without. *)
Theorem a_call_with_a_gap : exists (c : open_call) (_ : open_callable c) (_ : has_gap c), True.
Proof. destruct gap_refused_somewhere as (c & _ & _ & Hc & Gap & _). exists c, Hc, Gap. exact I. Qed.
Theorem a_whole_call : exists (c : open_call) (_ : open_callable c) (_ : walk_prop (open_goal c) = true)
  (_ : walk_evid (open_evidence c) = true), True.
Proof.
  assert (Hc : open_callable (plain_open_call AnyFalse AnyRefl)) by (apply plain_open_callable; vm_compute; reflexivity).
  exists (plain_open_call AnyFalse AnyRefl), Hc, eq_refl, eq_refl. exact I.
Qed.
