From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Registers NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation NativeWideExact.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival.
From CppL Require Import NativeKernelSysvTargets NativeKernelSysvExit NativeKernelSysvInvocation NativeKernelSysvOperands NativeKernelSysvExact.
From CppL Require Import NativeKernelSysvBytes NativeKernelSysvEffects NativeKernelSysvObservation.
From CppL Require Import NativeKernelSysvFrameProof NativeKernelSysvIsolation.
From CppL Require Import NativeKernelSysvReadout.
From CppL Require Import NativeKernelSysvLayout NativeKernelSysvEncoding NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelSysvCompleteInputs NativeKernelSysvWrap.
From CppL Require Import NativeKernelSysvDifference NativeKernelSysvPayload.
From CppL Require Import NativeKernelSysvDirect.
From CppL Require Import NativeKernelSysvReplayEntry NativeKernelSysvFront NativeKernelSysvFollow.
From CppL Require Import NativeKernelSysvSimulator.
From CppL Require Import NativeKernelSysvDispatchKinds NativeKernelSysvInvocationReplay.
From CppL Require Import NativeKernelSysvRecorded NativeKernelSysvEndpoints NativeKernelSysvReachable NativeKernelSysvRelocation.
From CppL Require Import NativeKernelSysvCanonical NativeKernelSysvInverse NativeKernelSysvOctets NativeKernelSysvShape.
From CppL Require Import NativeKernelSysvVacancy NativeKernelSysvFeasible NativeKernelSysvSourceBytes.
From CppL Require Import NativeKernelSysvClassification NativeKernelSysvReplayExact.
From CppL Require Import NativeKernelSysvByteReplay.
From CppL Require Import NativeKernelSysvByteIsolation NativeKernelSysvResultMemory.
From CppL Require Import NativeKernelSysvRepeatBytes NativeKernelSysvCuts NativeKernelSysvByteFields.
From CppL Require Import NativeKernelSysvRepeatSite.
From CppL Require Import NativeKernelSysvReturnSite.
Import ListNotations.
Local Open Scope Z_scope.

(* Continue only after a normal return. A taken overflow records
   the final observation and stops before the diagnostic handler. *)
Fixpoint replay_sites p q b (sites : list call_site) : option (list field_snapshot * bank) :=
  match sites with
  | [] => Some ([],b)
  | site::tail =>
      match call_at_site p q b site with
      | Some (CompletedBlock e) =>
        let f := snapshot_at site e in
        let next := next_bytes e in
        match e with
        | TakenOverflow _ _ => Some ([f],next)
        | StoredExit _ _ (GuardFailure _) => None
        | StoredExit _ _ (Back _ _) =>
          match replay_sites p q next tail with
          | Some (fs,last) => Some (f::fs,last)
          | None => None
          end
        end
      | _ => None
      end
  end.

Local Opaque call_at_site snapshot_at next_bytes replay_machine.

Theorem sites_return_step : forall p q b site tail pc out ip r,
  let e := StoredExit pc out (Back ip r) in
  call_at_site p q b site = Some (CompletedBlock e) ->
  forall fields last,
  replay_sites p q (next_bytes e) tail = Some (fields,last) ->
  replay_sites p q b (site::tail) = Some (snapshot_at site e::fields,last).
Proof. intros p q b site tail pc out ip r e E fields last H. unfold e in *. cbn [replay_sites]. now rewrite E,H. Qed.

Theorem sites_overflow_step : forall p q b site tail pc v,
  let e := TakenOverflow pc v in
  call_at_site p q b site = Some (CompletedBlock e) ->
  replay_sites p q b (site::tail) = Some ([snapshot_at site e],next_bytes e).
Proof. intros p q b site tail pc v e E. unfold e in *. cbn [replay_sites]. now rewrite E. Qed.

Theorem sites_normal : forall p q x y sites b, Forall (usable_site p q) sites ->
  stable_inputs p q b x y -> fits_i128 (x-y) ->
  exists last, replay_sites p q b sites = Some (List.repeat (encode_snapshot (x-y)) (length sites),last) /\
    preserved_bytes p q b last /\ stable_inputs p q last x y.
Proof.
  intros p q x y sites b U. revert b. induction U as [|site tail Good Use IH];intros b I F.
  - exists b. split;[reflexivity|]. split;[|exact I].
    exact (conj (proj1 I) (conj eq_refl eq_refl)).
  - destruct (returned_site _ _ _ _ _ _ Good I F) as (out & r & E & _).
    pose proof (stable_after_site _ _ _ _ _ _ _ Good I E) as Next.
    destruct (IH _ Next F) as (last & H & Keep & End).
    exists last. split.
    + pose proof (sites_return_step _ _ _ _ _ _ _ _ _ E _ _ H) as Run.
      rewrite (site_value _ _ _ _ _ _ _ Good I E) in Run. exact Run.
    + exact (conj (preserved_transitive _ _ _ _ _
        (site_preserved _ _ _ _ _ Good (proj1 I) E) Keep) End).
Qed.

Theorem sites_error : forall p q x y site tail b, usable_site p q site ->
  stable_inputs p q b x y -> ~fits_i128 (x-y) ->
  exists last, replay_sites p q b (site::tail) = Some ([encode_snapshot (x-y)],last) /\
    preserved_bytes p q b last /\ stable_inputs p q last x y.
Proof.
  intros * U I F. destruct (error_site _ _ _ _ _ _ U I F) as (v & E & _).
  pose proof (sites_overflow_step _ _ _ _ tail _ _ E) as Run.
  rewrite (site_value _ _ _ _ _ _ _ U I E) in Run.
  exists (next_bytes (TakenOverflow 246 v)).
  exact (conj Run (conj (site_preserved _ _ _ _ _ U (proj1 I) E)
    (stable_after_site _ _ _ _ _ _ _ U I E))).
Qed.
