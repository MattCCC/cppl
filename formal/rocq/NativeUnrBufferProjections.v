(* The dynamic projections returned to clients by operator[] and std::span
   name the generation at the actual Part. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxSemantics NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferWorld NativeUnrBufferLinks NativeUnrBufferOrigins NativeUnrBufferDirect
  NativeUnrBufferTags NativeUnrBufferCalls NativeUnrBufferIndex NativeUnrBufferSimple NativeUnrBufferEmplace.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation enter := (NativeUnrHost.entered captured).


Lemma dynamic_projection : forall i G sigma K s p st k,
  checking i -> owed i -> is_dynamic st = true ->
  led i G (sigma,Running (Part p st k) K s) ->
  exists cl, lookup (root p) (memory s) = Some cl /\
    (version p = None \/ version p = Some (generation cl)) /\
    led i G (sigma,Running (k (Place (root p) (Some (generation cl))
      (NativeCxxValue.path p ++ [st]))) K s).
Proof.
  intros * Check Ow Dyn Run.
  pose proof (checking_fault _ _ _ _ _ _ Access Check Ow Run) as No.
  cbn [perform] in No. destruct (lookup _ _) as [cl|] eqn:Look; [|contradiction].
  destruct (current _ _) eqn:Cur; [|contradiction].
  assert (Step : stepping i (reply_at (environment i) 0) (sigma,Running (Part p st k) K s) =
      Some (Action Access,(sigma,Running (k (extend (generation cl) p st)) K s))).
  { unfold stepping, pace. cbn [fst snd NativeUnrMachine.step perform]. rewrite Look, Cur. reflexivity. }
  exists cl. split; [reflexivity|].
  pose proof (LedNext i _ _ _ _ _ Run Step) as Out.
  unfold extend in Out. rewrite Dyn in Out. unfold current in Cur.
  destruct (version p) as [g|]; [|exact (conj (or_introl eq_refl) Out)].
  apply Nat.eqb_eq in Cur. subst g. exact (conj (or_intror eq_refl) Out).
Qed.

(* The index can be supplied by value or by a location. *)
Definition read_operand M r v :=
  match r with RVal w => v = w | RLoc p | RMove p => fetch M p = Some v end.
Lemma operand_next : forall i G sigma K s r k,
  checking i -> owed i -> led i G (sigma,Running (L.read r k) K s) ->
  exists v, read_operand (memory s) r v /\ led i G (sigma,Running (k v) K s).
Proof.
  intros * Check Ow Run. destruct r.
  - exists v. exact (conj eq_refl Run).
  - exact (read_next _ _ _ _ _ _ _ Check Ow Run).
  - exact (read_next _ _ _ _ _ _ _ Check Ow Run).
Qed.

Lemma loaded_held : forall i G sigma K s p k H, checking i -> owed i ->
  tagged (listed H) (memory s) -> object_place H p ->
  led i G (sigma,Running (Load p k) K s) ->
  exists g t xs,
    lookup (root p) (memory s) = Some (Cell g (VVec (RClass t) xs)) /\
    fetch (memory s) p = Some (VVec (RClass t) xs) /\
    led i G (sigma,Running (k (VVec (RClass t) xs)) K s).
Proof.
  intros * Check Ow Tag [Whole Held] Run.
  destruct (read_next _ _ _ _ _ _ _ Check Ow Run) as (v & Found & End).
  pose proof Found as Read. unfold fetch in Read.
  destruct (lookup _ _) as [[g u]|] eqn:Look; [|discriminate].
  destruct (Tag _ _ (O.lookup_in _ _ _ Look) (proj2 (listed_in _ _) Held)) as (t & xs & Eq).
  cbn [contents] in Eq. subst u.
  destruct (current _ _); [|discriminate]. rewrite Whole in Read. injection Read as <-.
  exists g,t,xs. exact (conj eq_refl (conj Found End)).
Qed.

Lemma returned_member : forall i G sigma K s j args k r,
  mark_begins marks j = false ->
  led i (ghosted G (Running (Invoke j args k) K s))
    (sigma,Running (Return r) (Caller k :: K) s) ->
  led i G (sigma,Running (k r) K s).
Proof.
  intros * Ordinary Given.
  pose proof (LedNext i _ _ (reply_at (environment i) 0) (Action Control)
    (sigma,Running (k r) K s) Given eq_refl) as End.
  unfold ghosted, O.after in End. rewrite Ordinary in End.
  destruct G. exact End.
Qed.

(* In the marked call the source executes its own member with a grant.
   Returning the projection restores the caller's exact ghost and store. *)
Theorem index_return : forall i G sigma K s p r k,
  checking i -> owed i -> tagged (listed G) (memory s) -> object_place G p ->
  led i G (sigma,Running (Invoke 93 [RLoc p;r] k) K s) ->
  exists g t xs v n,
    lookup (root p) (memory s) = Some (Cell g (VVec (RClass t) xs)) /\
    read_operand (memory s) r v /\ index_value v = Some n /\ n < List.length xs /\
    led i G (sigma,Running (k (RLoc (Place (root p) (Some g) [PIdx n]))) K s).
Proof.
  intros * Check Ow Tag Whole Run.
  pose proof (LedNext i _ _ (reply_at (environment i) 0) (Action Control)
    (sigma,Running (enter 93 [RLoc p;r]) (Caller k :: K) s) Run eq_refl) as Body.
  rewrite (entered_member 93 index_mark _ index_marked) in Body.
  unfold Text.member_program, Text.index_any, index_mark in Body.
  cbn [mark_role L.read L.sequel L.load] in Body.
  destruct (loaded_held _ _ _ _ _ _ _ _ Check Ow Tag Whole Body) as (g & t & xs & Look & Read & A).
  cbv beta iota in A.
  destruct (operand_next _ _ _ _ _ r _ Check Ow A) as (v & Arg & B).
  unfold L.subscript, L.given, L.sequel in B.
  destruct (index_value v) as [n|] eqn:Idx;
    [|exact (False_rect _ (checking_fault _ _ _ _ _ _ Library Check Ow B eq_refl))].
  destruct (read_next _ _ _ _ _ _ _ Check Ow B) as (w & Fetch & C).
  rewrite Read in Fetch. injection Fetch as <-. cbv beta iota in C.
  destruct (Nat.ltb n (List.length xs)) eqn:Inside;
    [|exact (False_rect _ (checking_fault _ _ _ _ _ _ Access Check Ow C eq_refl))].
  destruct (dynamic_projection i _ sigma _ s p (PIdx n) _ Check Ow eq_refl C)
    as (cl & Actual & _ & D).
  rewrite Look in Actual. injection Actual as <-. rewrite (proj1 Whole) in D.
  exists g,t,xs,v,n. refine (conj Look (conj Arg (conj Idx (conj (proj1 (Nat.ltb_lt _ _) Inside) _)))).
  exact (returned_member _ _ _ _ _ 93 _ _ _ (proj1 (marked_role _ _ index_marked)) D).
Qed.

Theorem span_return : forall i G sigma K s p k,
  checking i -> owed i -> tagged (listed G) (memory s) -> object_place G p ->
  led i G (sigma,Running (Invoke 92 [RLoc p] k) K s) ->
  exists g t xs,
    lookup (root p) (memory s) = Some (Cell g (VVec (RClass t) xs)) /\
    led i G (sigma,Running (k (RVal (VSpan (Place (root p) (Some g) [])
      0 (List.length xs)))) K s).
Proof.
  intros * Check Ow Tag Whole Run.
  pose proof (LedNext i _ _ (reply_at (environment i) 0) (Action Control)
    (sigma,Running (enter 92 [RLoc p]) (Caller k :: K) s) Run eq_refl) as Body.
  destruct (simple_marked _ _ _ Span) as [Mark [_ Ordinary]].
  rewrite (entered_member _ _ _ Mark) in Body.
  unfold Text.member_program in Body. cbn [mark_role L.into L.sequel L.load] in Body.
  destruct (loaded_held _ _ _ _ _ _ _ _ Check Ow Tag Whole Body) as (g & t & xs & Look & _ & A).
  destruct (dynamic_projection i _ sigma _ s p (PIdx 0) _ Check Ow eq_refl A)
    as (cl & Actual & _ & End).
  rewrite Look in Actual. injection Actual as <-. rewrite (proj1 Whole) in End.
  exists g,t,xs. split; [exact Look|].
  exact (returned_member _ _ _ _ _ 92 _ _ _ Ordinary End).
Qed.

Lemma read_known : forall i G sigma K s r v k, checking i -> owed i ->
  read_operand (memory s) r v ->
  led i G (sigma,Running (L.read r k) K s) ->
  led i G (sigma,Running (k v) K s).
Proof.
  intros * Check Ow Read Run.
  destruct (operand_next _ _ _ _ _ _ _ Check Ow Run) as (w & Fetch & End).
  destruct r; cbn [read_operand] in Read, Fetch; congruence.
Qed.

(* An index selected through a span keeps the generation of the span.
   It cannot be silently re-anchored to a newer vector. The indexed span
   can be a prvalue or the contents of a parameter or local. *)
Theorem span_element : forall i G sigma K s r p f count j k,
  checking i -> owed i ->
  read_operand (memory s) r (VSpan p f count) ->
  led i G (sigma,Running (Text.index_any kernel_layout (functors kernel_tables) r j k) K s) ->
  exists v, read_operand (memory s) j v /\ exists n cl,
    index_value v = Some n /\ n < count /\
    lookup (root p) (memory s) = Some cl /\
    (version p = None \/ version p = Some (generation cl)) /\
    led i G (sigma,Running (k (RLoc (Place (root p) (Some (generation cl))
      (NativeCxxValue.path p ++ [PIdx (f+n)])))) K s).
Proof.
  intros * Check Ow Read Run.
  unfold Text.index_any, L.sequel in Run.
  pose proof (read_known _ _ _ _ _ _ _ _ Check Ow Read Run) as First.
  assert (Go : led i G (sigma,Running (L.read j (fun v => L.subscript r v k)) K s))
    by (destruct r; exact First).
  destruct (operand_next _ _ _ _ _ _ _ Check Ow Go) as (v & Arg & Accessed).
  exists v. split; [exact Arg|].
  unfold L.subscript, L.given, L.sequel in Accessed.
  destruct (index_value v) as [n|] eqn:Idx;
    [|exact (False_rect _ (checking_fault _ _ _ _ _ _ Library Check Ow Accessed eq_refl))].
  assert (Projected : led i G (sigma,Running
      (if Nat.ltb n count then Part p (PIdx (f+n)) (fun q => k (RLoc q)) else Stuck Access) K s)).
  { destruct r as [w|a|a].
    - cbn [read_operand] in Read. subst w. unfold L.done in Accessed.
      destruct (Nat.ltb n count); exact Accessed.
    - pose proof (read_known _ _ _ _ _ (RLoc a) _ _ Check Ow Read Accessed) as Bound.
      cbv beta iota in Bound. destruct (Nat.ltb n count); exact Bound.
    - pose proof (read_known _ _ _ _ _ (RMove a) _ _ Check Ow Read Accessed) as Bound.
      cbv beta iota in Bound. destruct (Nat.ltb n count); exact Bound. }
  destruct (Nat.ltb n count) eqn:Inside;
    [|exact (False_rect _ (checking_fault _ _ _ _ _ _ Access Check Ow Projected eq_refl))].
  destruct (dynamic_projection i _ sigma _ s p (PIdx (f+n)) _ Check Ow eq_refl Projected)
    as (cl & Actual & Cur & End).
  exists n,cl. exact (conj eq_refl (conj (proj1 (Nat.ltb_lt _ _) Inside)
    (conj Actual (conj Cur End)))).
Qed.

Definition iterator_step M p n st :=
  match st with
  | PIdx m => m = n /\ exists t xs, fetch M p = Some (VVec t xs) /\ n < List.length xs
  | PRow m => m = n /\ exists o t u rows, fetch M p = Some (VMap o t u rows)
  | _ => False
  end.

(* Both container kinds carry an actual generation, regardless of how
   the iterator itself was passed. A map at end can yield a PRow without
   the row being readable, so only the vector alternative asserts bounds. *)
Theorem iterator_element : forall i G sigma K s r p n k,
  checking i -> owed i -> read_operand (memory s) r (VIter p n) ->
  led i G (sigma,Running (L.pointee r k) K s) ->
  exists cl st, lookup (root p) (memory s) = Some cl /\
    (version p = None \/ version p = Some (generation cl)) /\
    iterator_step (memory s) p n st /\
    led i G (sigma,Running (k (Place (root p) (Some (generation cl))
      (NativeCxxValue.path p ++ [st]))) K s).
Proof.
  intros * Check Ow Read Run.
  unfold L.pointee, L.sequel in Run.
  pose proof (read_known _ _ _ _ _ _ _ _ Check Ow Read Run) as First.
  cbv beta iota in First.
  destruct (read_next _ _ _ _ _ _ _ Check Ow First) as (v & Fetch & Next).
  destruct v; cbv beta iota in Next;
    try solve [exact (False_rect _ (checking_fault _ _ _ _ _ _ Access Check Ow Next eq_refl))].
  - destruct (Nat.ltb n (List.length xs)) eqn:Bound;
      [|exact (False_rect _ (checking_fault _ _ _ _ _ _ Access Check Ow Next eq_refl))].
    destruct (dynamic_projection i _ sigma _ s p (PIdx n) _ Check Ow eq_refl Next)
      as (cl & Look & Cur & End).
    exists cl,(PIdx n). refine (conj Look (conj Cur (conj (conj eq_refl _) End))).
    eexists _,_. exact (conj Fetch (proj1 (Nat.ltb_lt _ _) Bound)).
  - destruct (dynamic_projection i _ sigma _ s p (PRow n) _ Check Ow eq_refl Next)
      as (cl & Look & Cur & End).
    exists cl,(PRow n). refine (conj Look (conj Cur (conj (conj eq_refl _) End))).
    eexists _,_,_,_. exact Fetch.
Qed.

(* Both range-for loops on facts materialize a list of positions before
   the first iteration. The generation used for all of them is that of
   the buffer, including when a separate automatic holds the span. *)
Theorem span_range : forall i G sigma K s r a g f count body k,
  checking i -> owed i ->
  read_operand (memory s) r (VSpan (Place a g []) f count) ->
  led i G (sigma,Running (Text.range_over r body k) K s) ->
  exists cl, lookup a (memory s) = Some cl /\ (g = None \/ g = Some (generation cl)) /\
    led i G (sigma,Running (L.for_each
      (map (fun n => Place a (Some (generation cl)) [PIdx n]) (seq f count)) body k) K s).
Proof.
  intros * Check Ow Read Run. set (p := Place a g []) in *.
  assert (Go : led i G (sigma,Running (L.span_places p f count
      (fun ps => L.for_each ps body k)) K s)).
  { destruct r as [v|q|q].
    - cbn [read_operand] in Read. subst v. exact Run.
    - cbn [Text.range_over L.elements] in Run. unfold L.sequel in Run.
      pose proof (read_known _ _ _ _ _ (RLoc q) _ _ Check Ow Read Run) as First.
      destruct (part_next i _ sigma q (PIdx 0) _ _ _ Check Ow First) as [_ End]. exact End.
    - cbn [Text.range_over L.elements] in Run. unfold L.sequel in Run.
      pose proof (read_known _ _ _ _ _ (RMove q) _ _ Check Ow Read Run) as First.
      destruct (part_next i _ sigma q (PIdx 0) _ _ _ Check Ow First) as [_ End]. exact End. }
  cbn [L.span_places] in Go. unfold L.sequel in Go.
  destruct (dynamic_projection i _ sigma _ s p (PIdx 0) _ Check Ow eq_refl Go)
    as (cl & Actual & Cur & End).
  exists cl. exact (conj Actual (conj Cur End)).
Qed.

(* A whole map's row, or any of its descendants, cannot be a held
   element. A nested receiver must already start inside the vector.
   The same argument applies to the second field of a returned row. *)
Theorem projected_write : forall i G sigma K s p g st path b w k,
  let q := Place (root p) (Some g) (NativeCxxValue.path p ++ st :: path) in
  checking i -> owed i -> client_target i G sigma (Write b q w k) K s q ->
  (exists d, g = S d) /\
  ((O.whole p /\ exists n, st = PIdx n) \/
    exists m rest, NativeCxxValue.path p = PIdx m :: rest) /\
  (touched k q -> b = false).
Proof.
  intros i G sigma K s p g st path b w k q Check Ow (Run & _ & _ & _ & _ & _ & _ & Hit).
  assert (Reuse : touched k q -> b = false).
  { intros Touch. destruct b; [|reflexivity].
    pose proof (structural_reuse _ _ _ _ _ _ _ _ Check Ow Run Touch) as Bad. discriminate. }
  destruct Hit as [Whole|(d & cl & xs & n & tail & v & _ & _ & Route & _ & [Ver|Ver])].
  - unfold O.whole, q in Whole. cbn [NativeCxxValue.path] in Whole.
    apply app_eq_nil in Whole as [_ Absurd]. discriminate.
  - discriminate.
  - injection Ver as ->. split; [now exists d|]. split; [|exact Reuse].
    unfold q in Route. cbn [NativeCxxValue.path] in Route.
    unfold O.whole. destruct (NativeCxxValue.path p) as [|a rest].
    + injection Route as -> _. left. split; [reflexivity|now exists n].
    + injection Route as -> _. right. now exists n,rest.
Qed.

(* If a later direct write really went through an iterator, a located
   iterator must come from an invisible slot of the original caller.
   Moreover, dereferencing a whole container had to read that same
   held object before the destination was projected. *)
Theorem iterator_write : forall i G sigma K s r p n k H tau b q w h F t,
  let source := Running (L.pointee r k) K s in
  let c := Write b q w h in
  checking i -> owed i -> led i G (sigma,source) ->
  read_operand (memory s) r (VIter p n) ->
  follows i (G,(sigma,source)) (H,(tau,Running c F t)) ->
  root q = root p -> client_target i H tau c F t q ->
  ~ through_link i (now H t) c ->
  (forall src, r = RLoc src \/ r = RMove src ->
    root src < next (store_at i) /\ ~ under_argument i src) /\
  (O.whole p -> object_place G p /\ exists cont, led i G (sigma,Running (Load p cont) K s)).
Proof.
  intros i G sigma K s r p n k H tau b q w h F t source c Check Ow Run Read Walk Root Hit Direct.
  pose proof (proj2 (suffix_later _ _ _ Check Ow Walk Run)) as Later.
  split.
  - assert (No : forall src, fetch (memory s) src = Some (VIter p n) ->
        root src < next (store_at i) /\ ~ under_argument i src).
    { intros src Found.
      assert (Hidden : ~ visible i src).
      { intro Seen. apply Direct.
        eexists G,sigma,_,K,s,src,(VIter p n),(VIter p n).
        exact (conj Run (conj Later (conj Seen (conj Found (conj (O.nodes_self _) Root))))). }
      exact (conj (proj1 (Nat.nle_gt _ _) (fun Le => Hidden (or_introl Le)))
        (fun Arg => Hidden (or_intror Arg))). }
    intros src [Eq|Eq]; subst r; exact (No _ Read).
  - intro Whole.
    destruct (iterator_element _ _ _ _ _ _ _ _ _ Check Ow Read Run) as (cl & st & Look & _).
    destruct (history_ordered _ _ _ (checking_history _ _ _ Check Ow Run))
      as [[_ [_ [Bound _]]] _].
    pose proof (Bound _ (in_map fst _ _ (O.lookup_in _ _ _ Look))) as Small.
    destruct Hit as (_ & _ & _ & _ & [Held _] & _). rewrite Root in Held.
    split.
    + split; [exact Whole|]. destruct r as [v|a|a]; [cbn [read_operand] in Read; subst v| |].
      all: exact (proj1 (O.later_old _ _ _ Later Small) Held).
    + unfold source, L.pointee, L.sequel in Run.
      pose proof (read_known _ _ _ _ _ _ _ _ Check Ow Read Run) as First.
      cbv beta iota in First. eexists. exact First.
Qed.
