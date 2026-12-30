(* The unrestricted caller of Adequacy need only account for Contexts.
   Even a start that completes on the captured host can carry the very
   revision define is about to issue. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic
  NativeKernelEncoding NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrCompose NativeUnrHost NativeUnrCalls NativeUnrClosed NativeUnrScenarios.
From CppL Require NativeKernelDefinitionWitnesses NativeKernelReachedTokens NativeUnrAdequacy NativeUnrLent.
Import ListNotations.
Local Open Scope nat_scope.

Local Definition injected k :=
  Extension plain_platform true 0
    (State [(1, Cell 0 (VShared (Some k))); (0, Cell 0 (enc_context [] None))] 2)
    0 [] [] None (given_id offer) (given_name offer) (given_parameters offer)
    (given_result offer) (given_body offer) (definition_argument offer).

Local Definition minted := Eval vm_compute in
  match fetch (memory (store_after 400 (Define (injected 0)))) (context_place (injected 0)) with
  | Some (VObj _ [_; (_, VShared (Some k))]) => k
  | _ => 0
  end.

Theorem unrestricted_caller_can_preempt : exists x token s es u t r a c,
  NativeUnrAdequacy.reached (store_before x) /\
  ~ NativeKernelReachedTokens.reached (store_before x) /\
  start source_host source_octets define_point s /\
  observe_arguments source_host s = Some (Define x) /\
  NativeUnrTarget.path source_host s es u /\
  observe_exit source_host u = Some (Returned t r) /\
  fetch (memory t) (context_place x) = Some (enc_context [NativeKernelDefinitionWitnesses.five] (Some token)) /\
  lookup a (memory (store_before x)) = Some c /\ carries token (contents c) = true.
Proof.
  set (x := injected minted).
  assert (O : owed (Define x)).
  { split; [|split; [intros p E; discriminate E|]].
    - intros [|[|a]] c L; cbn in *; try lia; discriminate.
    - apply (offered_image plain_platform true _ 0 0); [reflexivity | vm_compute; reflexivity]. }
  destruct (store_after_ends 400 (Define x)) as (es & r & F); [vm_compute; reflexivity|].
  destruct (runs_drawn _ _ _ _ _ _ F 0 (fun _ => 0)) as (sigma & _ & D).
  exists x, minted, (before_call (Define x) sigma), (Action Control :: es),
    (At captured (NativeUnrTarget.environment (Define x)) sigma (length es)
      (Stopped (Returned (store_after 400 (Define x)) r))),
    (store_after 400 (Define x)), r, 1, (Cell 0 (VShared (Some minted))).
  split.
  - apply (NativeUnrAdequacy.Acts _ _ NativeUnrAdequacy.Nothing_yet).
    intros ds token ([[|[|a]] g q] & G); unfold fetch in G; cbn in G; try discriminate G;
      destruct g as [[|j]|]; cbn in G; try discriminate G.
    all: try solve [destruct q as [|st q]; [discriminate G|destruct st; discriminate G]].
    all: pose proof (NativeUnrLent.context_within _ _ _ _ _ G) as ->;
      cbn [path_get] in G; replace (enc_context ds token) with (enc_context [] None) by congruence; constructor.
  - split.
    + intro R. pose proof (NativeKernelReachedTokens.reached_below _ R 1
        (Cell 0 (VShared (Some minted))) eq_refl minted eq_refl) as L.
      apply Nat.ltb_lt in L. vm_compute in L. discriminate.
    + split; [exact (may_begin (Define x) sigma O (Empty captured))|].
      split; [reflexivity|]. split; [exact (whole_path (Define x) sigma _ _ D)|].
      split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; reflexivity.
Qed.
