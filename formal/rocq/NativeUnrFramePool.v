(* A single heap for all the caller's live buffers. Backing names and
   their generations are unchanged. The fixed offset embeds the header
   names of the other arena, erasing only the allocator type marker. *)
From Stdlib Require Import List Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferShared
  NativeUnrBufferMachine NativeUnrBufferSource NativeUnrBufferContracts NativeUnrBufferAgreement.
From CppL Require NativeUnrFrameRepresentation.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition erase (cl : cell) :=
  match contents cl with
  | VObj c ((k,_) :: fs) => Cell (generation cl) (VObj c ((k,VUnit) :: fs))
  | _ => cl
  end.

Fixpoint objects (offset : nat) (own : nat -> bool) (M : heap) :=
  match M with
  | [] => []
  | (a,cl) :: tail =>
      let rest := objects offset own tail in
      if own a then (offset + a, erase cl) :: rest else rest
  end.

Definition pool offset own h :=
  State (objects offset own (memory (client h)) ++ memory (blocks h)) (offset + next (client h)).

Local Abbreviation vectors own h := (NativeUnrBufferMachine.view kernel_anatomy own h).

Definition entries offset (own : nat -> bool) h : buffers :=
  fun i =>
    if offset <=? i then
      let a := i - offset in
      if own a then
        match lookup a (memory (client h)), lookup a (memory (vectors own h)) with
        | Some (Cell _ (VObj _ [ _; _; _; (_,VInt _ cap)])), Some (Cell _ (VVec t xs)) =>
            Some (Buffer a t xs (Z.to_nat cap))
        | _,_ => None end
      else None
    else None.

Local Lemma backing : forall offset own h b, b < offset ->
  lookup b (memory (pool offset own h)) = lookup b (memory (blocks h)).
Proof.
  intros * Below. unfold pool. cbn [memory]. apply lookup_app_new.
  induction (memory (client h)) as [|[a cl] M IH]; [reflexivity|].
  cbn [objects]. destruct (own a); [rewrite lookup_cons_ne by lia|]; exact IH.
Qed.

Local Lemma embedded : forall offset own M a cl,
  own a = true -> lookup a M = Some cl -> lookup (offset+a) (objects offset own M) = Some (erase cl).
Proof.
  intros offset own M a cl Own. induction M as [|[b v] M IH]; [discriminate|].
  cbn [objects lookup]. destruct (Nat.eqb_spec a b) as [->|Other].
  - rewrite Own. intros Eq. injection Eq as <-. apply lookup_cons_eq.
  - destruct (own b); [rewrite lookup_cons_ne by lia|]; exact IH.
Qed.

Local Lemma object_at : forall offset E own h a g t data xs cap,
  next (blocks h) <= offset -> own a = true -> buffer_at E t a g data xs cap h ->
  holds t (object_size E t) (memory (pool offset own h)) (offset+a) data xs cap.
Proof.
  intros * Room Own At. pose proof (NativeUnrFrameRepresentation.projected_holds _ _ _ _ _ _ _ _ At)
    as [_ Size Limit Good _].
  constructor; [|exact Size|exact Limit|exact Good|].
  - exists g. unfold pool. cbn [memory]. apply lookup_app_old.
    exact (embedded offset own _ _ _ Own (proj1 At)).
  - destruct At as (_ & _ & _ & _ & Array). destruct data as [b|]; [|exact Array].
    destruct Array as (Old & stamp & Data). split; [lia|].
    exists stamp. rewrite backing by lia. exact Data.
Qed.

Local Lemma entry : forall offset E own h a g t data xs cap,
  own a = true -> buffer_at E t a g data xs cap h ->
  entries offset own h (offset+a) = Some (Buffer a t xs cap).
Proof.
  intros * Own At. unfold entries.
  rewrite (proj2 (Nat.leb_le _ _) (Nat.le_add_r _ _)).
  replace (offset + a - offset) with a by lia.
  rewrite Own,(proj1 At),(view_buffer E own _ _ _ _ _ _ _ Own At).
  change (Some (Buffer a t xs (Z.to_nat (Z.of_nat cap))) = Some (Buffer a t xs cap)). now rewrite Nat2Z.id.
Qed.

Local Lemma recover : forall offset E own h i d, kept E own h ->
  entries offset own h i = Some d ->
  exists a g t data xs cap, i = offset+a /\ own a = true /\
    d = Buffer a t xs cap /\ buffer_at E t a g data xs cap h.
Proof.
  intros * (_ & _ & Holds & _) Read. pose proof Read as Test.
  unfold entries in Test. destruct (Nat.leb_spec offset i) as [Bound|]; [|discriminate].
  set (a := i-offset) in *. destruct (own a) eqn:Own; [|discriminate].
  destruct (lookup a (memory (client h))) as [cl|] eqn:Cell; [|discriminate].
  destruct (Holds _ _ (lookup_in _ _ _ Cell) Own) as (t & data & xs & cap & At).
  assert (Eq : i = offset+a) by (unfold a; lia).
  rewrite Eq,(entry offset _ _ _ _ _ _ _ _ _ Own At) in Read. injection Read as <-.
  exists a,(generation cl),t,data,xs,cap. exact (conj Eq (conj Own (conj eq_refl At))).
Qed.

Definition shared offset E own h :=
  let M := pool offset own h in
  let bs := entries offset own h in
  let V := vectors own h in
  (forall b, b < offset -> lookup b (memory M) = lookup b (memory (blocks h))) /\
  together E M V bs /\
  (forall i d, bs i = Some d -> i = offset + vector_cell d /\ own (vector_cell d) = true) /\
  forall a cl, lookup a (memory (client h)) = Some cl -> own a = true ->
    exists t data xs cap,
      buffer_at E t a (generation cl) data xs cap h /\
      bs (offset+a) = Some (Buffer a t xs cap) /\
      lookup (offset+a) (memory M) = Some (Cell (generation cl) (frame data (length xs) cap)) /\
      holds t (object_size E t) (memory M) (offset+a) data xs cap.

Lemma coexist : forall offset E own h,
  next (blocks h) <= offset -> kept E own h -> shared offset E own h.
Proof.
  intros offset E own h Room Kept. unfold shared.
  pose proof (recover offset E own h) as Read.
  split; [exact (backing offset own h)|]. split.
  - split.
    + intros i d Here.
      destruct (Read i d Kept Here) as (a & g & t & data & xs & cap & -> & Own & -> & At).
      split; [exact (proj1 (proj2 (proj2 At)))|]. split.
      * exists data. exact (object_at _ _ _ _ _ _ _ _ _ _ Room Own At).
      * exists g. exact (view_buffer E own _ _ _ _ _ _ _ Own At).
    + intros i d j v Left Right Ne.
      destruct (Read i d Kept Left) as (a & g & t & data & xs & cap & -> & Own & -> & At).
      destruct (Read j v Kept Right) as (b & g' & t' & data' & ys & k & -> & Held & -> & Has).
      split; [cbn [vector_cell]; lia|].
      intros z A B.
      pose proof (object_at _ _ _ _ _ _ _ _ _ _ Room Own At) as One.
      pose proof (object_at _ _ _ _ _ _ _ _ _ _ Room Held Has) as Two.
      pose proof (points_unique _ _ _ _ (owner _ _ _ _ _ _ _ One) A) as Eq.
      pose proof (points_unique _ _ _ _ (owner _ _ _ _ _ _ _ Two) B) as Eq'.
      subst data data'.
      destruct Kept as (_ & _ & _ & Apart & _).
      pose proof (Apart _ _ _ _ t t' z (length xs) (length ys) cap k
        (lookup_in _ _ _ (proj1 At)) (lookup_in _ _ _ (proj1 Has)) Own Held eq_refl eq_refl).
      congruence.
  - split.
    + intros i d Here. destruct (Read i d Kept Here) as (a & g & t & data & xs & cap & -> & Own & -> & _).
      exact (conj eq_refl Own).
    + intros a cl Get Own. destruct Kept as (_ & _ & All & _).
      destruct (All _ _ (lookup_in _ _ _ Get) Own) as (t & data & xs & cap & At).
      exists t,data,xs,cap. split; [exact At|]. split; [exact (entry offset _ _ _ _ _ _ _ _ _ Own At)|].
      split; [|exact (object_at _ _ _ _ _ _ _ _ _ _ Room Own At)].
      unfold pool. cbn [memory]. apply lookup_app_old.
      exact (embedded offset own _ _ _ Own (proj1 At)).
Qed.
