From Stdlib Require Import List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelInterface NativeKernelFrameBuffer
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory NativeKernelFrameBufferIsolation
  NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence NativeKernelFrameBufferShared
  NativeKernelFrameBufferContext NativeKernelFrameBufferExternal NativeKernelFrameBufferViews
  NativeKernelFactObjects NativeKernelFactActions NativeKernelFactSequence NativeKernelFactHistory.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Execute the range-for over the proof object's vector after reserve.
   The projected body contains just the storage operation following a
   successful validation and recursive check. *)
Definition copy_rows (push : place -> exec rv) rows :=
  for_each rows (fun p => push (member p F_proposition) ;; ret CNext) ;; ret tt.

Definition gather (reserve : exec rv) (push : place -> exec rv) :=
  reserve ;; ps <- NativeCxxMachine.elements (RLoc fact_vector) ; copy_rows push ps.

Lemma indexed_rows : forall (push : place -> exec rv) (call : fact_action -> exec rv),
  (forall i, call (CopyFact i) = push (proposition_at i)) ->
  forall indices d s, copy_rows push (map fact_row_at indices) d s =
    run_edits call (map CopyFact indices) d s.
Proof.
  intros push call Eq indices. induction indices as [|i indices IH]; intros d s; [reflexivity|].
  cbn [map run_edits]. rewrite Eq. unfold copy_rows in *. cbn [for_each].
  unfold chain. cbv beta iota. unfold proposition_at.
  destruct (push (member (fact_row_at i) F_proposition) d s) as [[t r| | |]|];
    try reflexivity. apply IH.
Qed.

Lemma range_projection : forall fs k reserve push call Q X s,
  call ReserveFacts = reserve ->
  (forall i, call (CopyFact i) = push (proposition_at i)) ->
  wp reserve (fun t _ => input_proof (memory t) fs k) (fun _ _ => True) s ->
  wp (run_edits call (actions (length fs))) Q X s ->
  wp (gather reserve push) Q X s.
Proof.
  intros fs k reserve push call Q X s Req Eq [first [[i First] Good]] [out [[j Run] Post]].
  exists out. split; [|exact Post]. unfold gather. unfold actions in Run.
  cbn [run_edits] in Run. rewrite Req in Run.
  destruct first as [[M n] r|u e| |]; try contradiction.
  - destruct (proj2 (facts_range M n fs k Good)) as [[v ps| | |] [[l Rows] Ok]]; try contradiction.
    destruct Ok as [-> ->]. exists (i + j + l). intros d Large.
    specialize (Run d ltac:(lia)). unfold chain at 1 in Run. rewrite First in Run by lia.
    unfold chain at 1 2. rewrite First by lia. cbv beta iota.
    rewrite Rows by lia. cbv beta iota. rewrite (indexed_rows push call Eq). exact Run.
  - exists (i + j). intros d Large. specialize (Run d ltac:(lia)).
    unfold chain at 1 in Run. rewrite First in Run by lia.
    unfold chain at 1. rewrite First by lia. exact Run.
Qed.

Definition gather_source E size :=
  gather (source_reserve E propositions 0 size) (external_source E propositions 0).
Definition gather_checker E size f :=
  gather (checker_reserve E f 0 size) (external_checker (scheduled E f) 0).

Lemma checker_projection : forall E fs k M n V m f Q X,
  fits_evid (NELin fs k) -> collected E fs k (State M n) (State V m) [] 0 ->
  wp (run_edits (checker_action E (length fs) f) (actions (length fs))) Q X (State V m) ->
  wp (gather_checker E (length fs) f) Q X (State V m).
Proof.
  intros E fs k M n V m f Q X [Len _] [_ [_ [_ [J [_ [_ [g L]]]]]]] Run.
  eapply range_projection with (k := k); [| | |exact Run]; try reflexivity.
  assert (W : word (length fs)) by (unfold fits_size, word in *; lia).
  eapply reserve_method; [exact L|reflexivity|exact W|].
  destruct (serve _ _ _ _); [exact I|].
  unfold input_proof. cbn [memory]. rewrite lookup_update_other by discriminate. exact J.
Qed.

Theorem gather_history : forall E fs k M n V m,
  fits_evid (NELin fs k) -> collected E fs k (State M n) (State V m) [] 0 ->
  wp (gather_source E (length fs))
    (fun s _ => complete_collection E fs k (actions (length fs)) (statements fs) (length fs) n V m s)
    (short_collection E fs k [] 0 (actions (length fs)) (statements fs) (length fs) M n V m)
    (State M n).
Proof.
  intros E fs k M n V m Fit All. eapply range_projection with (k := k);
    [| | |exact (fact_history E fs k _ _ _ _ _ Fit (collection_path fs) _ _ _ _ All)]; try reflexivity.
  eapply wp_mono; [exact (reserve_collection _ _ _ _ _ _ _ Fit All)| |auto].
  intros s r [_ (es & W & _ & [_ [_ [Inp _]]] & _)]. exact Inp.
Qed.
