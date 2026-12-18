From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax Typing Certificate Checker Linear LinearCanonical CheckedSubstitution
  NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory
  NativeKernelFactRange NativeKernelFactReplay NativeKernelEvidence NativeKernelChecker NativeKernelCheckLin.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Invert a successful check of a linear node. The same threshold works
   for every row, and all rows are checked in the same context. *)
Lemma checked_rows : forall ds L G H fs rows,
  decode_facts fs = Some rows ->
  (exists l, forall l', l <= l' ->
    facts_check (signature_of ds) (normal_of ds L) (linear_at ds L l') G H rows = true) ->
  Forall (fact_ok ds L G H) fs.
Proof.
  intros ds L G H fs. induction fs as [|[p e] fs IH]; intros rows Decode [l OK]; [constructor|].
  cbn [decode_facts] in Decode.
  destruct (prop_of_native p) as [P|] eqn:DecP; [|discriminate].
  destruct (evid_of_native e) as [a|] eqn:DecE; [|discriminate].
  destruct (decode_facts fs) as [tail|] eqn:Tail; [|discriminate]. injection Decode as <-.
  cbn [facts_check] in OK.
  pose proof (OK l (le_n _)) as Head.
  repeat rewrite Bool.andb_true_iff in Head. destruct Head as [[[Valid Shape] _] _].
  constructor.
  - exists P, a. split; [exact DecP|]. split; [exact DecE|].
    split; [exact Valid|]. split; [exact Shape|]. exists l. intros i Le.
    specialize (OK i Le). repeat rewrite Bool.andb_true_iff in OK. tauto.
  - apply (IH tail eq_refl). exists l. intros i Le.
    exact (proj2 (proj1 (Bool.andb_true_iff _ _) (OK i Le))).
Qed.

Lemma checked_linear : forall ds L G H P fs k a,
  evid_of_native (NELin fs k) = Some a -> checks ds L G H P a ->
  is_eq_or_false P = true /\ Forall (fact_ok ds L G H) fs.
Proof.
  intros ds L G H P fs k a Dec [l Test]. rewrite evid_of_lin in Dec.
  destruct (decode_facts fs) as [rows|] eqn:Rows; [|discriminate]. injection Dec as <-.
  pose proof (Test l (le_n _)) as First. rewrite chk_lin, !Bool.andb_true_iff in First.
  split; [tauto|]. eapply checked_rows; [exact Rows|]. exists l.
  intros i Le. specialize (Test i Le). rewrite chk_lin, !Bool.andb_true_iff in Test. tauto.
Qed.

Lemma rows_fit : forall fs Fs,
  every (fun f : native_prop * native_evid => fits_prop (fst f) /\ fits_evid (snd f)) fs ->
  map native_of_prop Fs = map fst fs -> every prop_fits Fs.
Proof.
  intros fs. induction fs as [|[p e] fs IH]; intros [|P Fs] Fit Eq;
    try discriminate; [exact I|].
  injection Eq as Head Tail. destruct Fit as [[Fp _] More]. split.
  - apply prop_fits_iff. rewrite Head. exact Fp.
  - now apply IH.
Qed.

Lemma decoded_rows : forall ds L G H fs k,
  fits_evid (NELin fs k) -> Forall (fact_ok ds L G H) fs ->
  exists Fs, map native_of_prop Fs = map fst fs /\
    statements fs = map enc_of_prop Fs /\ fits_size (length Fs) /\ every prop_fits Fs.
Proof.
  intros ds L G H fs k [Len [Fit _]] Good.
  destruct (facts_ok _ _ _ _ _ Good) as [rows [_ [Eq _]]].
  exists (map fst rows). split; [now symmetry|].
  split; [unfold statements; rewrite Eq, map_map; reflexivity|]. split.
  - apply (f_equal (@length native_prop)) in Eq. rewrite !length_map in Eq.
    rewrite length_map, <- Eq. exact Len.
  - eapply rows_fit; [exact Fit|now symmetry].
Qed.

Definition certificate_at := Place 1 (Some 0) [PField F_node; PAlt 8; PField F_certificate].
Lemma read_certificate : forall V fs k, input_proof V fs k ->
  fetch V certificate_at = Some (enc_certificate k).
Proof.
  intros V fs k Inp. unfold input_proof in Inp. unfold fetch, certificate_at.
  cbn [root]. rewrite Inp. reflexivity.
Qed.
