(* Reverse direction at the public cut points of check.cpp. No evaluation
   of check, proof of its postcondition or logical acceptance is an input.
   The two calls can finish at unrelated interpreter depths. *)
From Stdlib Require Import List String ZArith Arith Lia.
From CppL Require Import Syntax Typing Checker Certificate Linear KernelFuel
  NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxFrames NativeCxxOrder NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelTrees NativeKernelLogic NativeKernelInterface
  NativeKernelEvidence NativeKernelChecker NativeKernelValidation NativeKernelRepresentation
  NativeKernelAcceptance NativeKernelPublicTrace
  NativeKernelArgumentOwners NativeKernelSoundness KernelEntry NativeObligations.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque kernel.

(* On a returned call recover both its value and its real post-store. *)
Lemma returned_wp : forall A (m : exec A) Q X s t r,
  wp m Q X s -> ends m s (Returned t r) -> Q t r.
Proof.
  intros * [o [Stop H]] Run. rewrite (ends_unique _ _ _ _ _ Stop Run) in H. exact H.
Qed.

(* The if-initializer temporarily owns the result and releases it.
   clear changes the locals generation. Only now is assumptions live. *)
Definition start_second l s : option state :=
  match lookup l (memory s) with
  | None => None
  | Some cell =>
      Some (State ((S (next s), Cell 0 (premises_value [])) ::
        update l (Cell (S (generation cell)) (locals_value [])) (memory s))
        (S (S (next s))))
  end.

Definition successful_calls E N l ctx q k lim payload h final :=
  exists t r u s a,
    ends (kernel E (check_function "validate_proposition" 0)
      [RLoc ctx; RLoc (at_cell l); RLoc q; RLoc lim; RVal (VInt (KI 32) 0)])
      (State (local_frame N l 0) (S l)) (Returned t r) /\
    passed r /\ start_second l t = Some u /\ h = S (next t) /\
    ends (kernel E (check_function "check_under" 0)
      [RLoc ctx; RLoc (at_cell l); RLoc (at_cell (S (next t))); RLoc q;
       RLoc k; RLoc lim; RVal (VInt (KI 32) 0)]) u (Returned s a) /\
    passed a /\
    ends (kernel E (acceptance_function "Acceptance::constructor" 1) [RLoc ctx; RLoc q])
      (State (memory s) (S (next s))) (Returned final (RVal payload)).

Section Subcalls.
Variable type_of_ok : type_of_refines.
Variable describe_kind_holds : describe_kind_refines.
Variable check_under_holds : forall E, check_under_at E.

Lemma validation_cut : forall E N l ctx q lim ds rev P L t r,
  below l N -> context_fits ds -> limits_fit L ->
  (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  fetch N ctx = Some (enc_context ds rev) -> fetch N q = Some (enc_prop P) ->
  fetch N lim = Some (enc_limits L) -> fits_prop P ->
  ends (kernel E (check_function "validate_proposition" 0)
    [RLoc ctx; RLoc (at_cell l); RLoc q; RLoc lim; RVal (VInt (KI 32) 0)])
    (State (local_frame N l 0) (S l)) (Returned t r) -> passed r ->
  (exists Q, native_of_prop Q = P /\ valid (signature_of ds) [] Q = true) /\
  S l <= next t /\ exists g,
    start_second l t = Some (State (evidence_frame N l (S g) (S (next t)) 0) (S (S (next t)))).
Proof.
  intros * B C D Limit A G H Fit Run Pass.
  pose proof (fetch_root _ _ _ _ A B) as RC.
  pose proof (fetch_root _ _ _ _ G B) as RQ.
  pose proof (fetch_root _ _ _ _ H B) as RD.
  assert (Ext : extends N (local_frame N l 0)).
  { unfold local_frame. eapply extends_cons; [apply extends_refl | exact B | lia]. }
  assert (Start : alone_state ds L [] (RLoc ctx) (RLoc lim) l (local_frame N l 0) (S l)).
  { split; [apply below_cons; [eapply below_later; [exact B|lia]|lia]|].
    split; [split; [exact C|exists rev; exact (fetch_extends _ _ _ _ A Ext)]|].
    split; [split; [exact D|exact (fetch_extends _ _ _ _ H Ext)]|].
    split; [exact Limit|]. split; [exists 0; cbn [local_frame lookup]; now rewrite Nat.eqb_refl|].
    split; [exact I|]. split; [unfold fits_size; cbn; lia|]. cbn [away]. lia. }
  pose proof (validate_alone type_of_ok describe_kind_holds E P ds L [] (RLoc ctx) l
    (RLoc q) (RLoc lim) 0 _ _ Start (fetch_extends _ _ _ _ G Ext) Fit
    ltac:(cbn [away]; lia) ltac:(cbn; lia)) as V.
  destruct (returned_wp _ _ _ _ _ _ _ (wp_alike E _ _ _ _ _ _
    (validate_from_zero type_of_ok describe_kind_holds check_under_holds E ctx (at_cell l) q lim) V) Run)
    as [Time [(gl & ga & Store) Result]].
  split.
  - destruct Result as [[_ (Q & Decode & Good)]|(w & No & _)].
    + exists Q. split; [now apply encoded_prop|exact Good].
    + destruct Pass as [v Yes]. congruence.
  - split;[exact Time|]. exists gl. unfold start_second. rewrite Store.
    rewrite update_update. cbn [local_frame update]. rewrite Nat.eqb_refl.
    cbn [lookup]. rewrite Nat.eqb_refl. cbn [update]. now rewrite Nat.eqb_refl.
Qed.

Lemma second_cut : forall E N l ctx q k lim ds rev Q e L m g s a,
  below l N -> context_fits ds -> limits_fit L ->
  (Z.of_nat (max_term_depth L) < 4294967295)%Z ->
  fetch N ctx = Some (enc_context ds rev) -> fetch N q = Some (enc_of_prop Q) ->
  fetch N k = Some (enc_evid e) -> fetch N lim = Some (enc_limits L) ->
  prop_fits Q -> fits_evid e -> S l <= m ->
  ends (kernel E (check_function "check_under" 0)
    [RLoc ctx; RLoc (at_cell l); RLoc (at_cell (S m)); RLoc q; RLoc k;
     RLoc lim; RVal (VInt (KI 32) 0)])
    (State (evidence_frame N l (S g) (S m) 0) (S (S m))) (Returned s a) -> passed a ->
  (exists z, evid_of_native e = Some z /\ checks ds L [] [] Q z) /\
  below (S (next s)) (memory s) /\ extends N (memory s) /\ S (S m) <= next s /\
  exists gl ga, memory s = evidence_frame N l gl (S m) ga.
Proof.
  intros * B C D Limit A G K H F T Time Run Pass.
  pose proof (fetch_root _ _ _ _ A B). pose proof (fetch_root _ _ _ _ G B).
  pose proof (fetch_root _ _ _ _ K B). pose proof (fetch_root _ _ _ _ H B).
  assert (Ext : extends N (evidence_frame N l (S g) (S m) 0)).
  { unfold evidence_frame, local_frame.
    eapply extends_cons; [|exact B|lia]. eapply extends_cons; [apply extends_refl|exact B|lia]. }
  assert (Ready : proof_state ds L [] [] (RLoc ctx) (RLoc lim) l (S m)
    (evidence_frame N l (S g) (S m) 0) (S (S m))).
  { split.
    - apply below_cons; [apply below_cons; [eapply below_later; [exact B|lia]|lia]|lia].
    - split; [split; [exact C|exists rev; exact (fetch_extends _ _ _ _ A Ext)]|].
      split; [split; [exact D|exact (fetch_extends _ _ _ _ H Ext)]|].
      split; [exact Limit|]. split; [lia|].
      split; [exists (S g); apply lookup_there; [apply lookup_cons_eq|lia]|].
      split; [exists 0; apply lookup_cons_eq|]. split; [exact I|]. split; [unfold fits_size; cbn; lia|].
      split; [exact I|]. split; [unfold fits_size; cbn; lia|]. cbn [away]. lia. }
  pose proof (check_under_holds E ds L [] [] (RLoc ctx) l (S m) (RLoc q) (RLoc k)
    (RLoc lim) 0 Q e _ _ Ready (fetch_extends _ _ _ _ G Ext) F ltac:(cbn [away];lia)
    (fetch_extends _ _ _ _ K Ext) T ltac:(cbn [away];lia) ltac:(cbn;lia)) as W.
  destruct (returned_wp _ _ _ _ _ _ _ (wp_alike E _ _ _ _ _ _
    (under_from_zero type_of_ok describe_kind_holds check_under_holds E ctx (at_cell l)
      (at_cell (S m)) q k lim) W) Run) as [Later [(gl & ga & Store) Result]].
  split.
  - destruct Result as [[_ Good]|(w & No & _)]; [exact Good|].
    destruct Pass as [v Yes]. congruence.
  - rewrite Store. unfold evidence_frame, local_frame.
    cbn [update]. rewrite Nat.eqb_refl. rewrite update_cons by lia.
    cbn [update]. rewrite Nat.eqb_refl.
    split.
    { apply below_cons; [apply below_cons; [eapply below_later; [exact B|lia]|lia]|lia]. }
    split.
    { eapply extends_cons; [|exact B|lia]. eapply extends_cons; [apply extends_refl|exact B|lia]. }
    split;[exact Later|]. now exists gl,ga.
Qed.

(* The final result is obtained from the constructor, not supplied by
   the trace as a pre-validated Acceptance. *)
Theorem calls_replay : forall c N l ctx q k lim v h final,
  supplied c -> below l N ->
  fetch N ctx = Some (enc_context (definitions c) (revision c)) ->
  fetch N q = Some (enc_prop (goal c)) -> fetch N k = Some (enc_evid (evidence c)) ->
  fetch N lim = Some (enc_limits (limits c)) ->
  (Z.of_nat (max_term_depth (limits c)) < 4294967295)%Z ->
  successful_calls (machine c) N l ctx q k lim v h final ->
  (l <= next final /\ exists mid, release h final = Some mid /\
    release l mid = Some (State N (next final))) /\
  replayable (definitions c) (revision c) (limits c) (goal c) (evidence c)
    (RVal (VExp (RClass C_Acceptance) (RClass C_Rejection) true v)).
Proof.
  intros c N l ctx q k lim v h final (_ & _ & _ & _ & _ & C & F & T & D) B A G K H Limit
    (t & r & u & s & a & First & Pass & Init & -> & Second & Good & Copy).
  apply lies_representable, context_member_fits in C. apply lies_representable, prop_fits' in F.
  apply lies_representable, evidence_fits in T. apply lies_representable, limits_member_fit in D.
  destruct (validation_cut _ _ _ _ _ _ _ _ _ _ _ _ B C D Limit A G H F First Pass)
    as [(Q & EQ & Valid) [Time [g Start]]].
  rewrite Start in Init. injection Init as <-. rewrite <- EQ in G,F.
  destruct (second_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B C D Limit A G K H
    (proj1 (prop_fits_iff Q) F) T Time Second Good)
    as [(z & Decode & Test) (Below & Ext & Later & gl & ga & Store)].
  pose proof (acceptance_made type_of_ok describe_kind_holds check_under_holds
    (machine c) ctx q _ _ _ _ _ _ _ Below Ext Ext A G F) as Made.
  destruct (returned_wp _ _ _ _ _ _ _ Made Copy) as [Mem [Clock Value]].
  split.
  { split;[lia|]. exists (State (local_frame N l gl) (next final)).
    unfold release. rewrite Mem, Store. cbn [evidence_frame local_frame memory next].
    now rewrite !Nat.eqb_refl. }
  unfold yields in Value. injection Value as ->.
  left. exists (VObj C_Acceptance [(F_proposition_, enc_of_prop Q);
    (F_revision, VShared (revision c)); (F_valid, VBool true)]),Q,z.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact (eq_sym EQ)|].
  exact (conj Decode (conj Valid (conj Test Limit))).
Qed.
End Subcalls.
