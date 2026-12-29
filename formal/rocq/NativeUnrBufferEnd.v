(* On return from the destructor the client sees the same sequence at
   the same generation until it releases the cell. The header's storage
   is gone, and the other buffers still have all of theirs. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferLogic NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferCalls NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferReturn NativeUnrBufferSize.
From CppL Require Import NativeUnrBufferClient NativeUnrBufferSimple.
From Stdlib Require Import ListDec.
From CppL Require Import NativeCxxHeapLogic NativeUnrBufferAnswers NativeUnrBufferIndex NativeUnrBufferBuild.
From CppL Require NativeUnrRun NativeUnrBufferBound NativeUnrSource NativeUnrLibrary.
From CppL Require Import NativeUnrBufferTags.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition death := Marks.Mark "FrameBuffer" Marks.Destroys [].
Lemma death_marked : Marks.mark_at marks 88 = Some death.
Proof. vm_compute. reflexivity. Qed.

Lemma without_old : forall own a x, without own a x = true -> x <> a /\ own x = true.
Proof.
  intros own a x. unfold without. destruct (Nat.eqb_spec x a); [discriminate|auto].
Qed.
Lemma without_unique : forall own a xs, NoDup (filter own xs) -> NoDup (filter (without own a) xs).
Proof.
  intros own a xs. induction xs as [|x xs IH]; [constructor|].
  cbn [filter]. unfold without at 1. destruct (own x) eqn:Ox.
  - intros ND. inversion ND as [|? ? Nin Tail]; subst. destruct (Nat.eqb x a); [exact (IH Tail)|].
    constructor; [|exact (IH Tail)]. intros I. apply filter_In in I as [I _]. apply Nin, filter_In. auto.
  - rewrite andb_false_r. exact IH.
Qed.

Lemma discard : forall E own t a g data xs cap M c A B m op q,
  kept E own (HStore (State M c) A (State B m) op q) -> own a = true ->
  buffer_at E t a g data xs cap (HStore (State M c) A (State B m) op q) ->
  kept E (without own a) (HStore (State M c) A
    (State (match data with Some b => drop b B | None => B end) m) op q).
Proof.
  intros E own t a g data xs cap M c A B m op q K Ow H. pose proof K as (ND & Bel & Rep & Dis & Sp).
  split; [apply without_unique; exact ND|]. split; [exact Bel|]. split.
  - intros x cl I O. destruct (without_old _ _ _ O) as [Ne Ox].
    destruct (Rep x cl I Ox) as (tx & dx & ys & k & R). exists tx,dx,ys,k.
    pose proof (kept_content E own _ _ _ _ _ _ _ _ K Ox I R) as Eq.
    destruct R as (L & Le & Fit & Sx & Hd). split; [exact L|]. split; [exact Le|]. split; [exact Fit|].
    split; [exact Sx|]. destruct dx as [b|]; [|exact Hd].
    destruct Hd as (Lt & gb & Hb). split; [exact Lt|]. exists gb. destruct data as [d|]; [|exact Hb].
    cbn [blocks memory]. rewrite lookup_drop_other; [exact Hb|].
    intros ->. apply Ne. exact (Dis x a cl _ tx t d _ _ k cap I (lookup_in _ _ _ (proj1 H)) Ox Ow Eq eq_refl).
  - split.
    + intros x y cx cy tx ty b n n' k k' Ix Iy X Y.
      exact (Dis x y cx cy tx ty b n n' k k' Ix Iy (proj2 (without_old _ _ _ X)) (proj2 (without_old _ _ _ Y))).
    + intros x cl tx dx n k I X. exact (Sp x cl tx dx n k I (proj2 (without_old _ _ _ X))).
Qed.

Lemma destroyed : forall E own t a g data xs cap M c A B m op q,
  let h := HStore (State M c) A (State B m) op q in
  tidy E own h -> own a = true -> buffer_at E t a g data xs cap h ->
  let h' := HStore (State (put a (header F t data 0 cap) M) c) A
    (State (match data with Some b => drop b B | None => B end) m) op q in
  let restored := replaced a (shown F B (header F t data (List.length xs) cap)) h' in
  tidy E (without own a) restored /\ view F (without own a) restored = view F own h.
Proof.
  intros E own t a g data xs cap M c A B m op q h [K Names] Ow H.
  pose proof (view_buffer E own _ _ _ _ _ _ _ Ow H) as V.
  destruct (kept_apart E own _ _ _ _ _ _ _ K Ow H) as [One Apart].
  pose proof (proj1 H) as L. unfold h in *. cbn [client blocks memory] in One,Apart,L.
  assert (Show : shown F B (header F t data (List.length xs) cap) = VVec t xs).
  { pose proof V as Eq. rewrite view_cells in Eq. cbn [memory client blocks] in Eq.
    rewrite lookup_cells, L in Eq. unfold seen in Eq. rewrite Ow in Eq. injection Eq as Out. exact Out. }
  assert (No : without own a a = false) by (unfold without; rewrite Nat.eqb_refl; reflexivity).
  cbv zeta. unfold replaced. cbn [memory next client blocks operation asked autos].
  rewrite put_put, Show, <- (update_put _ _ _ _ _ L).
  split.
  - split.
    + apply kept_other; [exact No|]. exact (discard _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K Ow H).
    + intros x X. exact (Names x (proj2 (without_old _ _ _ X))).
  - rewrite !view_cells. cbn [client memory blocks next]. f_equal.
    rewrite (cells_updated (seen own B) (seen (without own a) _) a _ _ One).
    + unfold seen at 1. rewrite No. apply update_same. exact V.
    + intros x cl I Ne. unfold seen at 1. unfold without.
      rewrite (proj2 (Nat.eqb_neq _ _) Ne). cbn [negb andb].
      apply (Apart x cl I Ne). intros b Nb _. destruct data as [d|]; [|reflexivity].
      apply lookup_drop_other. congruence.
Qed.

(* The abstract destructor never reads p. In particular a missing cell
   cannot be dismissed as an abstract load fault. The source preservation
   proof must show that release has not already happened at such a call. *)
Definition live_at_end := forall i sigma G p k K s, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke 88 [RLoc p] k) K s) -> object_place G p ->
  exists cl, lookup (root p) (memory s) = Some cl.

Lemma end_back : forall i pi p s, comes_back i pi 88 [RLoc p] s (Returned s (RVal VUnit)).
Proof.
  intros i pi p s.
  refine (meets_back i pi 88 _ (operation_of i pi DDestroy p) _ s _
    (entered_member 88 death _ death_marked) _ eq_refl).
  unfold NativeUnrSource.member_program, death. cbn [Marks.mark_role]. apply meets_ret.
Qed.

Theorem end_frame : live_at_end -> handles_frame 88.
Proof.
  intros Live own args Shape. inversion Shape as [|p Wh| | | | ]; subst.
  intros i sigma k K [[M c] A [B u] op q] G Owed Fit T Le Ac Tags.
  set (h := HStore (State M c) A (State B u) op q).
  set (m := Pending 88 [RLoc p] k K own h). set (E := allocator (environment i)).
  destruct (Live i sigma G p k K (view F own h) Owed Fit Le
    (object_held own G p (fun a X => proj1 (Ac a X)) Wh)) as [cl L].
  rewrite view_cells in L. cbn [memory] in L. rewrite lookup_cells in L.
  destruct (lookup (root p) (memory (client h))) as [[g v]|] eqn:Look; [|discriminate L].
  pose proof (proj1 (andb_prop _ _ Wh)) as Ow.
  destruct (proj1 (proj2 (proj2 (proj1 T))) _ _ (lookup_in _ _ _ Look) Ow)
    as (t & data & xs & cap & H). cbn [generation] in H.
  pose proof (destroyed E own t (root p) g data xs cap M c A B u op q T Ow H) as [T' View].
  destruct (NativeUnrBufferBound.ends _ _ _ _ _
    (destructor_contract E t (root p) g data xs cap M c A B u op q H))
    as (gs & ns & h' & res & Run & Safe & -> & -> & Eq).
  set (v0 := header F t data (List.length xs) cap).
  assert (Joint : joint_of (member E) m =
    Joint (member_call F 88 false false false (at_cell (root p)) [] BReturn) (room_of v0)
      (fun h' _ => Some (RVal VUnit, without own (root p), replaced (root p) (shown F B v0) h'))).
  { unfold joint_of, m. cbn [p_held p_store p_index p_args]. unfold member.
    rewrite death_marked. unfold h. rewrite (proj1 H). cbn [death Marks.mark_role].
    rewrite header_parts_header. reflexivity. }
  rewrite Eq in Run. refine (normal_frame i sigma m gs [] _ (HVal VUnit) (RVal VUnit) (without own (root p)) _
    _ Safe _ T' _ _ _).
  - unfold started_at. fold E. rewrite Joint. exact Run.
  - fold E. rewrite Joint. reflexivity.
  - rewrite View. split;[|apply retains_same]. intros a cl' I X. exact (Tags a cl' I (proj2 (without_old _ _ _ X))).
  - destruct (unchanged_grants i sigma m G Le Ac (ltac:(vm_compute; reflexivity))) as (G' & Le' & A').
    exists G'. split; [exact Le'|]. intros x X. exact (A' x (proj2 (without_old _ _ _ X))).
  - rewrite View. apply end_back.
Qed.

Theorem end_certified : live_at_end -> handles 88.
Proof.
  intro Live. exact (handles_certificate 88 (end_frame Live)).
Qed.

Theorem after_end : live_at_end -> handles 95 -> handles 96 -> handles 97 -> stays -> m7 host.
Proof. intros Live. exact (after_build (end_certified Live)). Qed.
