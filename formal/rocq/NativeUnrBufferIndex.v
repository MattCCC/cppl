(* Indexing uses the evaluator's original integer. Only an in-bounds
   index must survive conversion to the member's size_t parameter. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrPlatforms
  NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferLogic NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferHost
  NativeUnrBufferJoin NativeUnrKernelMembers NativeUnrBufferCalls NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferReturn NativeUnrBufferSize.
From CppL Require Import NativeUnrBufferClient NativeUnrBufferSimple NativeCxxHeapLogic.
From CppL Require NativeUnrRun NativeUnrBufferBound NativeUnrSource NativeUnrLibrary.
From CppL Require Import NativeUnrBufferTags.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition index_mark := Marks.Mark "FrameBuffer" Marks.Index [false].
Lemma index_marked : Marks.mark_at marks 93 = Some index_mark.
Proof. vm_compute. reflexivity. Qed.

(* This also covers a count borrowed from a buffer element. Reading a
   whole buffer in the view can never supply an integer. *)
Lemma count_read : forall E own h n l z, tidy E own h ->
  X.read n 0 (view F own h) = Some (Returned (view F own h) (VInt l z)) ->
  count_at own h n = count_of z.
Proof.
  intros E own h n l z T.
  assert (Loc : forall p, X.load p 0 (view F own h) = Some (Returned (view F own h) (VInt l z)) ->
      read_at own h (RLoc p) = Some (VInt l z)).
  { intros p R. unfold X.load in R. destruct (whole own p) eqn:Wh.
    - destruct (held_cell E own h p T Wh) as [Miss|(? & ? & ? & ? & ? & _ & Vec)];
        [rewrite Miss in R|rewrite Vec in R]; discriminate.
    - cbn [read_at]. destruct (resolve F own h p) as [a|] eqn:At.
      + rewrite (resolve_reads own h p a At (whole_false _ _ Wh)) in R.
        destruct (spot_fetch h a) as [v|]; [destruct v|]; congruence.
      + rewrite (resolve_none own h p At) in R. discriminate. }
  intros R. unfold count_at. destruct n as [v|p|p].
  - injection R as ->. reflexivity.
  - rewrite (Loc p R). reflexivity.
  - change (read_at own h (RMove p)) with (read_at own h (RLoc p)). rewrite (Loc p R). reflexivity.
Qed.

Lemma read_outcome : forall n s,
  X.read n 0 s = Some Undefined \/ exists v, X.read n 0 s = Some (Returned s v).
Proof.
  intros [v|p|p] s; [right; eexists; reflexivity| |]; cbn [X.read]; unfold X.load;
    destruct (fetch (memory s) p) as [v|]; [destruct v| |destruct v|];
    first [left; reflexivity | right; eexists; reflexivity].
Qed.

Lemma index_missing : forall i pi p n s, fetch (memory s) p = None ->
  comes_back i pi 93 [RLoc p;n] s Undefined.
Proof.
  intros i pi p n s Miss.
  refine (meets_back i pi 93 _ (operation_of i pi (DIndex n) p) _ s Undefined
    (entered_member 93 index_mark _ index_marked) _ _).
  - cbn [operation_of]. unfold NativeUnrSource.member_program, index_mark.
    cbn [Marks.mark_role]. unfold NativeUnrSource.index_any.
    apply meets_at_sequel; [apply meets_load|]. intros t v R. unfold X.load in R. rewrite Miss in R. discriminate.
  - cbn [operation_of]. unfold X.chain, X.load. rewrite Miss. reflexivity.
Qed.

Lemma subscript_whole : forall p s t g xs v,
  NativeCxxValue.path p = [] -> lookup (root p) (memory s) = Some (Cell g (VVec t xs)) ->
  fetch (memory s) p = Some (VVec t xs) ->
  X.subscript (RLoc p) v 0 s =
    Some (match X.index_value v with
          | Some j => if j <? List.length xs then Returned s (RLoc (Place (root p) (Some g) [PIdx j])) else Undefined
          | None => Undefined
          end).
Proof.
  intros p s t g xs v Wh L Vec. unfold X.subscript, X.chain, X.of_option.
  destruct (X.index_value v) as [j|]; [|reflexivity]. unfold X.ret, X.load. rewrite Vec.
  cbv beta iota. destruct (j <? List.length xs); [|reflexivity].
  unfold X.part. rewrite L. unfold fetch in Vec. rewrite L in Vec.
  destruct (current p (Cell g (VVec t xs))) eqn:Cur; [|discriminate].
  unfold extend. rewrite Wh. unfold current in Cur.
  destruct (version p) as [g'|]; [|reflexivity]. apply Nat.eqb_eq in Cur. subst g'. reflexivity.
Qed.

Lemma in_bounds_count : forall E own h n v j t a g data xs cap,
  tidy E own h -> buffer_at E t a g data xs cap h ->
  X.read n 0 (view F own h) = Some (Returned (view F own h) v) ->
  X.index_value v = Some j -> j < List.length xs -> count_at own h n = j /\ word j.
Proof.
  intros E own h n v j t a g data xs cap T (_ & Le & Fit & _) R Idx Lt.
  assert (W : word j) by (pose proof (fits_word E t cap Fit); unfold word in *; lia).
  split; [|exact W]. destruct v as [l z| | | | | | | | | | | | | | | | | | | | ]; try discriminate Idx.
  rewrite (count_read E own h n l z T R). destruct l; try discriminate Idx;
    cbn [X.index_value] in Idx; destruct (0 <=? z)%Z eqn:N; try discriminate Idx;
    injection Idx as <-; apply Z.leb_le in N; rewrite <- (Z2Nat.id z N) at 1; apply count_size; exact W.
Qed.

Theorem index_frame : forall i sigma p n k K own h G,
  tidy (allocator (environment i)) own h -> led i G (sigma,Running (Invoke 93 [RLoc p;n] k) K (view F own h)) ->
  accounts own G -> tagged own (memory (view F own h)) -> whole own p = true -> framed_member i sigma (Pending 93 [RLoc p;n] k K own h).
Proof.
  intros i sigma p n k K own h G T Le A Tags W.
  set (m := Pending 93 [RLoc p;n] k K own h). set (E := allocator (environment i)).
  destruct (held_cell E own h p T W) as [Missing|(t & g & data & xs & cap & B & Vec)].
  { apply lost_frame. exact (index_missing i _ _ _ _ Missing). }
  apply andb_prop in W as [Ow Wh].
  assert (Path : NativeCxxValue.path p = []) by (destruct (NativeCxxValue.path p); [reflexivity | discriminate Wh]).
  assert (Back : forall pi o, X.chain (X.read n) (X.subscript (RLoc p)) 0 (view F own h) = Some o ->
                   comes_back i pi 93 [RLoc p;n] (view F own h) o).
  { intros pi o Ev. refine (deed_back i pi 93 index_mark [n] (DIndex n) p _ _ index_marked eq_refl
        (ex_intro _ t (ex_intro _ xs Vec)) _).
    cbn [operation_of]. unfold X.chain, X.load. rewrite Vec. exact Ev. }
  destruct (read_outcome n (view F own h)) as [Bad|(v & R)].
  { apply lost_frame. apply Back. unfold X.chain. rewrite Bad. reflexivity. }
  specialize (subscript_whole p _ _ _ _ v Path (view_buffer E own _ _ _ _ _ _ _ Ow B) Vec) as Sub.
  unfold X.chain in Back. rewrite R in Back. cbv beta iota in Back. rewrite Sub in Back.
  destruct (X.index_value v) as [j|] eqn:Idx; [|apply lost_frame; apply Back; reflexivity].
  destruct (Nat.ltb_spec j (List.length xs)) as [Lt|Ge]; [|apply lost_frame; apply Back; reflexivity].
  destruct (in_bounds_count E own h _ _ _ _ _ _ _ _ _ T B R Idx Lt) as [Count Word].
  destruct (NativeUnrBufferBound.ends _ _ _ _ _ (index_agrees E own _ _ _ _ _ _ _ _ Ow B Word))
    as (gs & ns & h' & res & Run & Safe & Same & Out).
  rewrite (proj2 (Nat.ltb_lt _ _) Lt) in Out. destruct Out as (r & -> & Hand & _).
  assert (Joint : joint_of (member E) m =
    Joint (member_call F 93 true false false (at_cell (root p)) [HVal (VSize j)] BReturn)
      (room_of (header F t data (List.length xs) cap))
      (fun h' r => option_map (fun v => (v,own,h')) (handed (root p) g data (List.length xs) r))).
  { unfold joint_of, m. cbn [p_held p_store p_index p_args]. unfold member.
    rewrite index_marked, (proj1 B). cbn [index_mark Marks.mark_role].
    rewrite header_parts_header, Nat2Z.id, <- Count. reflexivity. }
  refine (normal_frame i sigma m gs ns h' r (RLoc (Place (root p) (Some g) [PIdx j])) own h' _ Safe _ _ _ _ _).
  - unfold started_at. fold E. rewrite Joint. exact Run.
  - fold E. rewrite Joint. cbn [j_back]. rewrite Hand. reflexivity.
  - split; [exact (kept_seen E own _ _ Same (proj1 T))|]. rewrite (proj1 Same). exact (proj2 T).
  - rewrite (view_same own h h' Same). exact (conj Tags (retains_same _)).
  - apply (unchanged_grants i sigma m G Le A). vm_compute. reflexivity.
  - rewrite (view_same own h h' Same). apply Back. reflexivity.
Qed.

Theorem index_certified : forall i sigma p n k K own h G,
  tidy (allocator (environment i)) own h -> led i G (sigma,Running (Invoke 93 [RLoc p;n] k) K (view F own h)) ->
  accounts own G -> tagged own (memory (view F own h)) -> whole own p = true -> certified i sigma (Pending 93 [RLoc p;n] k K own h).
Proof.
  intros * T Le A Tags W. apply frame_certificate.
  exact (index_frame _ _ _ _ _ _ _ _ _ T Le A Tags W).
Qed.

(* Split the remaining proof at the five actual entry points. *)
Definition handles_with (result : invocation -> (nat -> nat) -> pending -> Prop) (j : positive) := forall own args, remaining own j args ->
  forall i sigma k K h G, owed i -> fit (environment i) -> tidy (allocator (environment i)) own h ->
  led i G (sigma,Running (Invoke j args k) K (view F own h)) -> accounts own G ->
  tagged own (memory (view F own h)) -> result i sigma (Pending j args k K own h).
Definition handles := handles_with certified.
Definition handles_frame := handles_with framed_member.

Lemma handles_certificate : forall j, handles_frame j -> handles j.
Proof.
  intros j Done own args Shape i sigma k K h G Owed Fit T Le A Tags.
  exact (frame_certificate _ _ _ (Done own args Shape i sigma k K h G Owed Fit T Le A Tags)).
Qed.

Theorem after_index : handles 83 -> handles 88 -> handles 95 -> handles 96 -> handles 97 ->
  stays -> m7 host.
Proof.
  intros BuildIt EndIt ReserveIt CopyIt MoveIt. apply after_simple.
  intros i sigma [j args k K own h] G R Owed Fit T Le A Tags.
  cbn [p_held p_index p_args] in R. destruct R.
  - exact (BuildIt _ _ (Build _ _ H H0) i sigma k K h G Owed Fit T Le A Tags).
  - exact (EndIt _ _ (DestroyBuffer _ _ H) i sigma k K h G Owed Fit T Le A Tags).
  - exact (index_certified i sigma p n k K own h G T Le A Tags H).
  - exact (ReserveIt _ _ (ReserveBuffer _ _ _ H) i sigma k K h G Owed Fit T Le A Tags).
  - exact (CopyIt _ _ (PushCopy _ _ _ H H0) i sigma k K h G Owed Fit T Le A Tags).
  - exact (MoveIt _ _ (PushMove _ _ _ H) i sigma k K h G Owed Fit T Le A Tags).
Qed.
