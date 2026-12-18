From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The storage projection of check_under's linear arithmetic loop.
   Cell 0 is the local facts buffer and cell 1 is the input proof.
   The argument is a subobject of the proof, never a copy in a new cell. *)
Definition propositions := RClass C_Proposition.
Definition fact_rows (fs : list (native_prop * native_evid)) :=
  map (fun f => VObj C_ArithmeticFact
    [(F_proposition, enc_prop (fst f)); (F_evidence, box (enc_evid (snd f)))]) fs.
Definition statements (fs : list (native_prop * native_evid)) := map enc_prop (map fst fs).
Definition fact_path := [PField F_node; PAlt 8; PField F_facts].
Definition fact_vector := Place 1 (Some 0) fact_path.
Definition fact_row_at i := Place 1 (Some 0) (fact_path ++ [PIdx i]).
Definition proposition_at i := member (fact_row_at i) F_proposition.
Definition input_proof M fs k := lookup 1 M = Some (Cell 0 (enc_evid (NELin fs k))).

Lemma facts_range : forall M n fs k, input_proof M fs k ->
  fetch M fact_vector = Some (VVec (RClass C_ArithmeticFact) (fact_rows fs)) /\
  wp (NativeCxxMachine.elements (RLoc fact_vector))
    (fun s ps => s = State M n /\ ps = map fact_row_at (seq 0 (length fs)))
    (fun _ _ => False) (State M n).
Proof.
  intros M n fs k Inp. unfold input_proof in Inp.
  assert (F : fetch M fact_vector = Some (VVec (RClass C_ArithmeticFact) (fact_rows fs))).
  { unfold fetch, fact_vector. cbn [root]. rewrite Inp. reflexivity. }
  split; [exact F|]. unfold NativeCxxMachine.elements. apply wp_chain.
  eapply wp_load; [exact F|reflexivity|]. apply wp_chain.
  eapply wp_part_at; [exact Inp|reflexivity|]. apply wp_ret. split; [reflexivity|].
  unfold fact_rows. rewrite length_map. reflexivity.
Qed.

Lemma read_fact : forall M fs k i x, input_proof M fs k ->
  nth_error (statements fs) i = Some x -> fetch M (proposition_at i) = Some x.
Proof.
  intros M fs k i x Inp N. unfold statements in N. rewrite !nth_error_map in N.
  destruct (nth_error fs i) as [[p e]|] eqn:At; [|discriminate]. injection N as <-.
  unfold input_proof in Inp. unfold fetch, proposition_at, member, fact_row_at.
  cbn [root]. rewrite Inp.
  change (match nth_error (fact_rows fs) i with
          | Some r => path_get [PField F_proposition] r | None => None end = Some (enc_prop p)).
  unfold fact_rows. rewrite nth_error_map, At. reflexivity.
Qed.

Lemma copyable_fact : forall fs k i x, fits_evid (NELin fs k) ->
  nth_error (statements fs) i = Some x ->
  copying x <> CopyMoved /\ settled kernel_layout propositions x.
Proof.
  intros fs k i x [_ [Fits _]] N. unfold statements in N. rewrite !nth_error_map in N.
  destruct (nth_error fs i) as [[p e]|] eqn:At; [|discriminate]. injection N as <-.
  apply every_forall in Fits.
  apply Forall_forall with (x := (p,e)) in Fits; [|eapply nth_error_In; exact At].
  destruct Fits as [Fp _]. cbn [fst] in Fp |- *.
  split; [rewrite (prop_copies p Fp); discriminate|].
  unfold settled. repeat split; try discriminate; reflexivity.
Qed.

Definition collected E fs k s u xs cap :=
  below (next s) (memory s) /\ below (next u) (memory u) /\
  input_proof (memory s) fs k /\ input_proof (memory u) fs k /\
  buffer_rep E propositions 0 0 s u xs cap.

Definition only_facts xs cap : buffers :=
  fun i => match i with 0 => Some (Buffer 0 propositions xs cap) | _ => None end.

Lemma singleton_buffer : forall E s u xs cap,
  buffer_rep E propositions 0 0 s u xs cap -> together E s u (only_facts xs cap).
Proof.
  intros E s u xs cap Rep. split.
  - intros [|i] b I; [injection I as <-; exact Rep|discriminate].
  - intros [|i] b [|j] d I J Ne; try discriminate; contradiction.
Qed.

Lemma keep_proof : forall E M n N fs k xs cap u, input_proof M fs k ->
  buffer_rep E propositions 0 0 (State M n) u xs cap ->
  confined M n 0 N -> input_proof N fs k.
Proof.
  intros E M n N fs k xs cap u Inp [_ [[d H] _]] [old [new [O [_ [_ Keep]]]]].
  unfold input_proof in *. apply Keep; [exact Inp|discriminate|].
  rewrite <- (points_unique _ _ _ _ (owner _ _ _ _ _ _ _ H) O).
  intros Eq. subst d. destruct (holds_storage _ _ _ _ _ _ _ H) as [_ [g L]].
  cbn [memory] in L. rewrite Inp in L. discriminate.
Qed.

Lemma next_collection : forall E fs k M n V m s W l xs cap ys size,
  collected E fs k (State M n) (State V m) xs cap ->
  below (next s) (memory s) -> confined M n 0 (memory s) ->
  (forall z, z <> 0 -> lookup z W = lookup z V) ->
  buffer_rep E propositions 0 0 s (State W (m + l)) ys size ->
  collected E fs k s (State W (m + l)) ys size.
Proof.
  intros E fs k M n V m s W l xs cap ys size [_ [B [I [J R]]]] S C Keep T.
  cbn [memory next] in B, I, J. split; [exact S|]. split.
  - intros z v L. cbn [memory next] in *. destruct z.
    + pose proof (B _ _ J). lia.
    + rewrite Keep in L by discriminate. specialize (B _ _ L). lia.
  - split; [exact (keep_proof E M n _ fs k _ _ _ I R C)|].
    split; [unfold input_proof; cbn [memory]; rewrite Keep by discriminate; exact J|exact T].
Qed.
