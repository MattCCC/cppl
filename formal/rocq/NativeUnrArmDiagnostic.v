(* The taken edge of the guard reaches the allocation for the
   50-character diagnostic. Mach-O has BR26 __Znwm at 0x370. The
   object has a zero immediate there, not a loaded allocator address.
   This proof stops at the call and treats service outcomes separately. *)
From Stdlib Require Import List String ZArith Bool Lia.
From CppL Require Import NativeCxxRepresentation NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelEncoding NativeKernelPublicStack NativeObligations NativeUnrTarget
  NativeUnrLimits NativeUnrCheck NativeUnrArmGuard NativeUnrCleanup NativeUnrOutcomes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition diagnostic_text := "depth limit leaves no room for a checked successor".
Definition allocation_text : list Z := [0x00;0x07;0x80;0x52;0x00;0x00;0x00;0x94].

(* MOVZ W0,#imm16 then the unrelocated BL. Record X0 and the
   return offset X30. *)
Definition allocation_block code pc :=
  match code with
  | [a;b;c;d;e;f;g;h] =>
      let mov := spelled [a;b;c;d] in
      if forallb (fun z => (0 <=? z) && (z <? 256)) code &&
         (Z.land mov 0xffe0001f =? 0x52800000) && (spelled [e;f;g;h] =? 0x94000000)
      then Some (Z.land (Z.shiftr mov 5) 65535, pc + 8)
      else None
  | _ => None
  end.

Definition diagnostic_request b p :=
  match execute_guard guard_text (octet b) (address b + offset p) 0x21c with
  | Some (bs,w,pc) =>
      if pc =? 0x36c then
        option_map (fun args => (bs,w,args)) (allocation_block allocation_text pc)
      else None
  | None => None
  end.

Theorem reaches_new : forall c b p,
  low_byte_first c = true -> decode true b p = Some (limits c) ->
  (Z.of_nat (max_term_depth (limits c)) = 4294967295 <->
    exists bs, diagnostic_request b p = Some (bs,4294967295,(56,0x374)) /\ guard c bs true).
Proof.
  intros * Little Read.
  destruct (instruction_guard _ _ _ Little Read) as (bs & flag & Hit & Test & _).
  unfold diagnostic_request. rewrite Hit.
  destruct flag.
  - assert (Max : Z.of_nat (max_term_depth (limits c)) = 4294967295).
    { destruct Test as [[_ [_ Spelling]] Eq]. symmetry in Eq. apply Z.eqb_eq in Eq.
      exact (eq_trans Spelling Eq). }
    split;[|intros;exact Max]. intros ->. exists bs. now split.
  - pose proof (successor_room _ _ Test).
    split;[lia|]. intros (data & Run & _). discriminate.
Qed.

Definition text_need := Text (String.length diagnostic_text).
Definition policy E op :=
  inline_text E < 50 /\ 55 <= text_limit E /\ grown E op 50 = 55.

(* With this growth policy, the distinction between an invalid count
   and refusal of a valid request follows by executing demand_of. *)
Theorem request_policy : forall E op, policy E op ->
  demand_of E op text_need = Ask (Request 56 1) /\
  serve E op 0 [text_need] =
    if refuses E op 0 (Request 56 1) then Some AllocationFailure else None.
Proof.
  intros E op [Small [Limit Growth]].
  assert (Demand : demand_of E op text_need = Ask (Request 56 1)).
  { change (
      (if text_limit E <? 50 then Invalid 50 (text_limit E)
       else if 50 <=? inline_text E then Enough else Ask (characters (capacity_for E op (text_limit E) 50)))
        = Ask (Request 56 1)).
    unfold capacity_for. rewrite (proj2 (Z.ltb_ge (text_limit E) 50) ltac:(lia)), (proj2 (Z.leb_gt _ _) Small).
    rewrite Growth,Z.min_l by lia. reflexivity. }
  split;[exact Demand|]. cbn [serve]. rewrite Demand.
  destruct (refuses E op 0 (Request 56 1));reflexivity.
Qed.

(* For four borrowed arguments the comparison advances the clock
   before diagnostic construction. This is the modeled service edge,
   not an execution of operator new or of the exception runtime. *)
Definition failure_trace c bs :=
  [Tick; DepthRead bs true; RequestAt (S (next (before c))) 0 [text_need]; Action Unwind].
Definition after_failure c := State (memory (before c)) (S (S (next (before c)))).

Theorem diagnostic_failure : forall c im b p,
  represented (Check c im) -> low_byte_first c = true -> decode true b p = Some (limits c) ->
  Z.of_nat (max_term_depth (limits c)) = 4294967295 ->
  policy (machine c) (S (next (before c))) ->
  refuses (machine c) (S (next (before c))) 0 (Request 56 1) = true ->
  exists bs, diagnostic_request b p = Some (bs,4294967295,(56,0x374)) /\
    post (Check c im) (failure_trace c bs) (Raised (after_failure c) AllocationFailure).
Proof.
  intros * Ready Little Read Max Policy Refusal.
  destruct (proj1 (reaches_new c b p Little Read) Max) as (bs & Call & Guard).
  exists bs. split;[exact Call|].
  pose proof (proj2 (request_policy _ _ Policy)) as Fail. rewrite Refusal in Fail.
  assert (Run : cleaned c (failure_trace c bs) (after_failure c) (Some AllocationFailure)).
  { split;[|reflexivity]. econstructor;[apply Advance|]. econstructor;[apply Observed|].
    econstructor;[apply FailRequest;exact Fail|]. econstructor;[apply Other|]. constructor. }
  destruct (cleanup_restores _ _ _ _ (proj1 (proj1 (caller_exact c im) (proj1 Ready))) Run)
    as [Store Cause].
  exact (raised_check _ _ _ _ _ Ready Store (Cause _ eq_refl)).
Qed.
