(* Accesses made inside a member use the same allocation names, array
   extents and addresses as the caller, including during relocation. *)
From Stdlib Require Import List ZArith Arith Permutation.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxValue NativeCxxMachine NativeCxxOperands NativeCxxLogic
  NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation NativeX86Linear NativeKernelAllocationCoverage
  NativeKernelBufferPointers NativeKernelBufferRange NativeKernelProjectionApart
  NativeUnrBufferMachine NativeUnrFrameSpots NativeUnrFrameBlocks.
From CppL Require NativeUnrSpecialStores NativeUnrMemberStorage NativeUnrTableLibrary
  NativeKernelCallerInstruction NativeKernelAssignProjection NativeKernelPathReplacement
  NativeUnrFrameRanges NativeUnrFrameMapped NativeUnrFrameHistory NativeUnrFramePlacement
  NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module S := NativeUnrSpecialStores.
Module A := NativeUnrMemberStorage.
Module P := NativeKernelAssignProjection.
Local Abbreviation location := NativeUnrTableLibrary.spot_place.
Local Abbreviation heap h := (memory (blocks h)).
Local Abbreviation route := NativeCxxValue.path.
Local Abbreviation regions := NativeUnrFramePlacement.regions.

Definition bounded E t p cap other i :=
  let a := element_at E t p i in
  i < cap /\ (p <= a /\ a + object_size E t <= element_at E t p cap)%Z /\
  (object_alignment E t | a)%Z /\
  forall b, In b other -> forall u, (a <= u < a + object_size E t)%Z ->
    (u < base b \/ base b + extent b <= u)%Z.

Definition addressed bs f E h q v (more : cell -> rty -> list value -> Prop) :=
  exists c t xs p rest,
    lookup (root q) (heap h) = Some c /\ current q c = true /\ contents c = VVec t xs /\
    f (root q) = array_region E t p (length xs) /\
    Permutation (regions bs f h) (f (root q) :: rest) /\
    array_check E t p (length xs) rest = true /\ more c t xs /\
    (route q = [] /\ v = VVec t xs \/
     exists i tail x, route q = PIdx i :: tail /\ nth_error xs i = Some x /\
       path_get tail x = Some v /\ bounded E t p (length xs) rest i).

Local Lemma address : forall bs f E h l v (more : cell -> rty -> list value -> Prop), backed E f h -> disjoint (regions bs f h) ->
  S.kind l = S.Blocks -> A.reads h l v ->
  (forall c t xs, lookup (root (location l)) (heap h) = Some c -> contents c = VVec t xs ->
    more c t xs) -> addressed bs f E h (location l) v more.
Proof.
  intros * Fits Clear Part (_ & _ & c & Read & Current & Path) Post.
  rewrite Part in Read. cbn [S.heap_of] in Read.
  destruct (Fits _ _ Read) as (t & xs & Vec & p & Addr & Live).
  assert (Member : In (f (root (location l))) (regions bs f h)).
  { apply in_or_app. left. apply in_map. apply in_map_iff. eexists. split;
      [|exact (NativeUnrBufferAgreement.lookup_in _ _ _ Read)]. reflexivity. }
  destruct (NativeUnrFrameMapped.pull _ _ _ Member) as (rest & Perm).
  pose proof (disjoint_transport _ _ Clear Perm) as Apart. rewrite Addr in Apart.
  pose proof (proj2 (array_check_exact _ _ _ _ _) (conj Live Apart)) as Check.
  exists c,t,xs,p,rest. refine (conj Read (conj Current (conj Vec (conj Addr
    (conj Perm (conj Check (conj (Post _ _ _ Read Vec) _))))))).
  rewrite Vec in Path. destruct (route (location l)) as [|s tail].
  - left. injection Path as <-. now split.
  - right. destruct s; try discriminate Path. cbn [path_get step_get] in Path.
    match type of Path with context [nth_error xs ?i] =>
      destruct (nth_error xs i) as [x|] eqn:At; [|discriminate];
      exists i,tail,x; refine (conj eq_refl (conj At (conj Path _)));
      assert (InRange : i < length xs) by (apply nth_error_Some; congruence)
    end.
    destruct (element_span _ _ _ _ Live _ InRange) as (Low & High & Align).
    refine (conj InRange (conj (conj Low High) (conj Align _))).
    intros b B u Byte. exact (array_byte_ownership _ _ _ _ _ _ _ _ Check B InRange Byte).
Qed.

Local Lemma index : forall l, S.kind l = S.Blocks -> object l -> route (location l) <> [].
Proof.
  induction l as [|p| |l IH]; intros Part H; try discriminate; [|now apply IH].
  change (route p <> []). cbn [object] in H. intro Nil. rewrite Nil in H. contradiction.
Qed.

Definition changed h g q (b : bool) v c t (xs : list value) :=
  exists ys, length ys = length xs /\
    heap g = update (root q) (Cell (if b then S (generation c) else generation c) (VVec t ys)) (heap h) /\
    fetch (heap g) (P.refreshed q b) = Some (NativeKernelPathReplacement.path_written (route q) v) /\
    forall i tail, route q = PIdx i :: tail ->
      forall j, i <> j -> fetch (heap g) (slot (root q) j) = fetch (heap h) (slot (root q) j).

Definition access bs f E x :=
  match x with
  | BRunning c _ h =>
    match c with
    | BLoad l _ => S.kind l = S.Blocks ->
        route (location l) <> [] /\ exists v, proper v = true /\ v <> vacant /\
          addressed bs f E h (location l) v (fun _ _ _ => True)
    | BPeek l _ => S.kind l = S.Blocks ->
        exists v, addressed bs f E h (location l) v (fun _ _ _ => True)
    | BWrite b l v _ => S.kind l = S.Blocks ->
        route (location l) <> [] /\
        exists g old, spot_assign b h l v = Some g /\
          addressed bs f E h (location l) old (changed h g (location l) b v)
    | _ => True
    end
  | _ => True
  end.

Local Lemma write : forall h g l b v, S.kind l = S.Blocks -> route (location l) <> [] ->
  spot_assign b h l v = Some g -> A.writes b h l v g ->
  forall c t xs, lookup (root (location l)) (heap h) = Some c ->
    contents c = VVec t xs -> changed h g (location l) b v c t xs.
Proof.
  intros * Part Sub Put W c t xs Read Vec.
  pose proof (proj1 (A.write_step _ _ _ _ _ Put)) as Act.
  rewrite Part in Act. cbn [A.region NativeKernelCallerInstruction.caller_step] in Act.
  match type of Act with context [assign ?s ?M ?q ?w] =>
    destruct (assign s M q w) eqn:Update; [|discriminate] end.
  destruct (array_edit _ _ _ _ _ _ _ _ Read Vec Sub Update) as (ys & Size & Same).
  destruct W as (_ & _ & Back & _ & Other). rewrite Part in Back.
  exists ys. split; [exact Size|]. split.
  { injection Act as Eq. now rewrite <- Eq. }
  split; [exact Back|]. intros i tail Eq j Ne.
  apply (Other (Slot (slot (root (location l)) j))). right.
  unfold P.misses_place. cbn [slot NativeUnrTableLibrary.spot_place root P.moves_version version route].
  rewrite Nat.eqb_refl, Eq. cbn [divergent step_same].
  now rewrite (proj2 (Nat.eqb_neq _ _) Ne).
Qed.

Lemma checked : forall bs f E x, NativeUnrFrameRanges.current_store E f x ->
  A.permitted x ->
  (forall c K h, x = BRunning c K h -> disjoint (regions bs f h)) -> access bs f E x.
Proof.
  intros bs f E [c K h| |] [Code Fits] Permit Clear; try exact I.
  specialize (Clear c K h eq_refl). destruct Code as [Cmd Rest].
  destruct c; try exact I; intro Part.
  - destruct Permit as (v & Read & Proper). split; [exact (index _ Part (proj1 Cmd))|].
    exists v. split; [exact Proper|]. split; [intro Nil; subst v; discriminate|].
    eapply address; [exact Fits|exact Clear|exact Part|exact Read|intros; exact I].
  - destruct Permit as (v & Read). exists v.
    eapply address; [exact Fits|exact Clear|exact Part|exact Read|intros; exact I].
  - destruct Permit as (g & Put & W). pose proof (index _ Part (proj1 Cmd)) as Sub.
    destruct (proj1 W) as (old & Read). split; [exact Sub|]. exists g,old. split; [exact Put|].
    eapply address; [exact Fits|exact Clear|exact Part|exact Read|exact (write _ _ _ _ _ Part Sub Put W)].
Qed.
