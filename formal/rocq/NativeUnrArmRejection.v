(* The successful diagnostic allocation. The block ends at 0x838,
   before the stack guard and return sequence. The byte image and
   the logical check exit are separate conclusions. *)
From Stdlib Require Import List String ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine
  NativeCxxPlatform NativeCxxRepresentation NativeKernelEncoding NativeKernelObjects
  NativeKernelChecker NativeKernelDiagnosticText NativeKernelPublicStack
  KernelEntry NativeObligations NativeUnrTarget NativeUnrLimits NativeUnrCheck
  NativeUnrOutcomes NativeUnrCleanup NativeUnrArmDiagnostic NativeUnrArmStores.
Import ListNotations.
Local Open Scope Z_scope.

Definition refusal k s := RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) false
  (VObj C_Rejection [(F_kind,VEnum E_RejectionKind k);(F_detail,VStr s)])).

(* Decode the active union alternative, payload, pointer, size, capacity,
   long-string bit, characters and terminator. Require no reads of padding. *)
Definition error_image ptr (text obj : buffer) r :=
  exists k s, r = refusal k s /\ 0 <= k < 5 /\
    nth_error obj 401 = Some (Some 0) /\ nth_error obj 0 = Some (Some k) /\
    firstn 8 (skipn 8 obj) = map Some (digits 8 ptr) /\
    firstn 8 (skipn 16 obj) = map Some (digits 8 (Z.of_nat (String.length s))) /\
    firstn 8 (skipn 24 obj) = map Some (digits 8 (2^63 + Z.of_nat (span X0))) /\
    (String.length s < span X0)%nat /\
    firstn (S (String.length s)) text = map Some (message_bytes s).

Definition transfer ptr out :=
  exists ws h r,
    stores store_words literal ptr = Some (ws,0x838) /\
    replay ws (blank X0) (blank X19) = Some (h,r) /\
    error_image ptr h r (refusal 4 diagnostic_text) /\
    spelled (digits 8 ptr) = ptr /\
    forall w i, In w ws -> (i < List.length (data w))%nat ->
      let a := target ptr out (dst w) + Z.of_nat (displacement w + i) in
      0 < a < 2^64 /\ covers ptr out (dst w) a /\
      forall other, other <> dst w -> ~ covers ptr out other a.

Theorem transfers_error : forall ptr out, separated ptr out -> transfer ptr out.
Proof.
  intros * Apart.
  pose proof (readback_exact ptr) as Read. unfold readback in Read.
  destruct (stores _ _ _) as [[ws pc]|] eqn:Code;[|discriminate].
  destruct (replay _ _ _) as [[h r]|] eqn:Run;[|discriminate].
  pose proof (confined _ _ _ _ _ _ _ _ Apart Code Run) as Bounds.
  injection Read as -> Message Unused Kind Pointer Size Cap Side.
  exists ws,h,r. split;[exact Code|]. split;[exact Run|]. split;[|exact Bounds].
  exists 4,diagnostic_text. split;[reflexivity|]. split;[lia|].
  split;[exact Side|]. split;[exact Kind|]. split;[exact Pointer|].
  split;[exact Size|]. split;[exact Cap|]. split;[change (50 < 56)%nat;lia|exact Message].
Qed.

Definition granted_trace c bs :=
  [Tick; DepthRead bs true; RequestAt (S (next (before c))) 0 [text_need]; Action Construct].
Definition after_diagnostic c := State (memory (before c)) (S (S (next (before c)))).

Theorem diagnostic_return : forall c im b p ptr out,
  represented (Check c im) -> low_byte_first c = true -> decode true b p = Some (limits c) ->
  Z.of_nat (max_term_depth (limits c)) = 4294967295 ->
  policy (machine c) (S (next (before c))) ->
  refuses (machine c) (S (next (before c))) 0 (Request 56 1) = false ->
  separated ptr out ->
  exists bs, diagnostic_request b p = Some (bs,4294967295,(56,0x374)) /\
    transfer ptr out /\
    check_cut c (granted_trace c bs) (Returned (after_diagnostic c) (refusal 4 diagnostic_text)) /\
    post (Check c im) (granted_trace c bs) (Returned (after_diagnostic c) (refusal 4 diagnostic_text)).
Proof.
  intros * Ready Little Read Max Policy GrantOK Apart.
  destruct (proj1 (reaches_new c b p Little Read) Max) as (bs & Call & Guard).
  exists bs. split;[exact Call|]. split;[now apply transfers_error|].
  pose proof (proj2 (request_policy _ _ Policy)) as Granted. rewrite GrantOK in Granted.
  assert (Clean : cleaned c (granted_trace c bs) (after_diagnostic c) None).
  { split;[|reflexivity]. econstructor;[apply Advance|]. econstructor;[apply Observed|].
    econstructor;[apply Grant;exact Granted|]. econstructor;[apply Other|]. constructor. }
  split.
  - left. split;[exact Clean|]. eexists;reflexivity.
  - apply returned_check;[exact Ready| |right;eexists;reflexivity].
    exact (proj1 (cleanup_restores _ _ _ _ (proj1 (proj1 (caller_exact c im) (proj1 Ready))) Clean)).
Qed.
