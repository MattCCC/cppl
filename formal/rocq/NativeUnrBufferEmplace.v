(* A successful write that immediately reuses an address must respect
   generation changes. A captured map insertion then binds an anchored
   iterator in a fresh automatic, on the same invocation and history. *)
From Stdlib Require Import List String Bool Arith ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxHeapLogic NativeKernelProgram
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferUnwind NativeUnrBufferVisible NativeUnrBufferSlots
  NativeUnrBufferWorld NativeUnrBufferLinks NativeUnrBufferOrigins NativeUnrBufferDirect.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource NativeUnrBufferStored
  NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Agreement := NativeUnrBufferAgreement.

Lemma write_next : forall i G sigma K s b p w k, checking i -> owed i ->
  led i G (sigma,Running (Write b p w k) K s) ->
  exists M, assign b (memory s) p w = Some M /\
    led i G (sigma,Running k K (State M (next s))).
Proof.
  intros * Check Ow Run.
  destruct (actual_access _ _ _ _ _ _ p Check Ow Run eq_refl) as (M & Put).
  exists M. split; [exact Put|].
  assert (Step : stepping i (reply_at (environment i) 0) (sigma,Running (Write b p w k) K s) =
      Some (ChangeCell b p w,(sigma,Running k K (State M (next s))))).
  { unfold stepping, pace. cbn [fst snd NativeUnrMachine.step perform]. now rewrite Put. }
  exact (LedNext i _ _ _ _ _ Run Step).
Qed.

Definition touched c (p : place) :=
  match c with
  | Load q _ | Peek q _ | Anchor q _ | Part q _ _ | Write _ q _ _ =>
      root q = root p /\ version q = version p
  | _ => False
  end.

Lemma touched_current : forall i G sigma c K s p, checking i -> owed i ->
  led i G (sigma,Running c K s) -> touched c p ->
  exists cl, lookup (root p) (memory s) = Some cl /\ current p cl = true.
Proof.
  intros * Check Ow Run Touch.
  pose proof (checking_fault _ _ _ _ _ _ Access Check Ow Run) as No.
  destruct c; try contradiction.
  all: destruct Touch as [Root Gen]; cbn [perform] in No; unfold fetch, assign, current in No;
    rewrite Root, Gen in No;
    destruct (lookup _ _) as [cl|] eqn:Look; [|contradiction];
    exists cl; split; [reflexivity|];
    unfold current;
    destruct (version p) as [g|]; [|reflexivity];
    destruct (Nat.eqb g (generation cl)); [reflexivity|contradiction].
Qed.

(* This includes the Anchor after emplace and the Part after subscript.
   The path of the next operand may differ, only the root and version matter. *)
Theorem structural_reuse : forall i G sigma K s p w k,
  checking i -> owed i -> led i G (sigma,Running (Write true p w k) K s) ->
  touched k p -> version p = None.
Proof.
  intros * Check Ow Run Touch.
  destruct (write_next _ _ _ _ _ _ _ _ _ Check Ow Run) as (M & Write & Next).
  destruct (touched_current _ _ _ _ _ _ _ Check Ow Next Touch) as (cl & Look & Cur).
  cbn [memory] in Look.
  unfold assign in Write.
  destruct (lookup _ _) as [old|] eqn:L; [|discriminate].
  destruct (current p old) eqn:Before; [|discriminate].
  destruct (path_set _ _ _) as [u|]; [|discriminate].
  injection Write as <-.
  rewrite (lookup_update_same _ _ _ _ L) in Look. injection Look as <-.
  unfold current in Cur, Before. destruct (version p) as [v|]; [|reflexivity].
  apply Nat.eqb_eq in Before, Cur. cbn [generation] in Cur.
  subst v. exact (False_rect _ (Nat.neq_succ_diag_r _ Cur)).
Qed.

(* The anchor resolves the actual generation after the write. *)
Lemma anchor_next : forall i G sigma K s p k, checking i -> owed i ->
  led i G (sigma,Running (Anchor p k) K s) ->
  exists g, led i G (sigma,Running (k (Place (root p) (Some g) (NativeCxxValue.path p))) K s).
Proof.
  intros * Check Ow Run.
  pose proof (checking_fault _ _ _ _ _ _ Access Check Ow Run) as No.
  cbn [perform] in No. destruct (lookup _ _) as [old|] eqn:Look; [|contradiction].
  destruct (current _ _) eqn:Cur; [|contradiction].
  set (g := match version p with Some x => x | None => generation old end).
  exists g.
  assert (Step : stepping i (reply_at (environment i) 0) (sigma,Running (Anchor p k) K s) =
      Some (Action Access,(sigma,Running (k (Place (root p) (Some g) (NativeCxxValue.path p))) K s))).
  { unfold stepping, pace. cbn [fst snd NativeUnrMachine.step perform]. now rewrite Look, Cur. }
  exact (LedNext i _ _ _ _ _ Run Step).
Qed.

(* Reader::accumulate binds the prvalue pair by value. References
   denote its two fields in the same automatic object. *)
Definition pair_cont sc env (body : links -> L.prog control) ret (r : rv) :=
  Text.declare_names kernel_layout sc TyAuto ["entry"; "inserted"] r env body ret.
Definition bound_pair sc env body ret it flag :=
  pair_cont sc env body ret (RVal (VPair it (VBool flag))).

Definition first_field a := NativeCxxValue.member (at_cell a) s_first.
Definition pair_names env a :=
  ("inserted", LRef RAny (NativeCxxValue.member (at_cell a) s_second)) ::
  ("entry", LRef RAny (first_field a)) :: env.

Lemma paired_slot : forall i G sigma K s sc env body ret it flag,
  checking i -> owed i ->
  led i G (sigma,Running (bound_pair sc env body ret it flag) K s) ->
  let a := next s in
  let t := born (VPair it (VBool flag)) s in
  let cmd := body (pair_names env a) (fun u => Leave (ret u)) in
  led i (ghosted G (Running (bound_pair sc env body ret it flag) K s))
    (sigma,Running cmd (Automatic a :: K) t) /\
  binding_at (pair_names env a) "entry" (first_field a) /\
  visible i (first_field a) /\ fetch (memory t) (first_field a) = Some it.
Proof.
  intros * Check Ow Run a t cmd.
  set (c := bound_pair sc env body ret it flag) in *.
  set (v := VPair it (VBool flag)) in *.
  assert (Visible : visible i (first_field a)).
  { left. destruct (checking_history _ _ _ Check Ow Run) as [_ [_ [Bad|[Clock _]]]].
    - exact (False_rect _ (checking_safe _ _ _ Check Ow Run Bad)).
    - exact Clock. }
  split.
  - set (k := fun ps => Text.bind_names ["entry"; "inserted"] ps env body (fun u => Leave (ret u))).
    assert (Step : stepping i (reply_at (environment i) 0) (sigma,Running c K s) =
      Some (BeginCell v,(sigma,Running (L.members_of (at_cell a) k) (Automatic a :: K) t))) by reflexivity.
    pose proof (LedNext i _ _ _ _ _ Run Step) as Next.
    unfold L.members_of, L.sequel, L.load in Next.
    destruct (read_next _ _ _ _ _ _ _ Check Ow Next) as (w & Fetch & End).
    unfold t, a, at_cell in Fetch. cbn [born memory] in Fetch.
    rewrite NativeCxxLogic.fetch_here in Fetch. injection Fetch as <-. exact End.
  - split; [exists RAny; now right|]. split; [exact Visible|].
    unfold first_field, t, a, NativeCxxValue.member, at_cell.
    cbn [born memory]. rewrite NativeCxxLogic.fetch_here. reflexivity.
Qed.

Definition into_terms := EMember (EId "into" []) "terms".
Section Accumulator.
Variable moving : bool.
Definition emplace_args :=
  [(if moving then ECall (EId "std::move" []) [EId "factors" []] else EId "factors" []);
    EBraced (TyName "Wide" []) [EInt 0 SufNone]].
Definition emplace_expr := ECall (EMember into_terms "try_emplace") emplace_args.
Definition entry_binding := SBind TyAuto ["entry"; "inserted"] emplace_expr.
Definition reader_bindings (f : func) := match fn_body f with
  | Some b => filter (fun stmt => match stmt with SBind _ _ _ => true | _ => false end) (simple_statements b)
  | None => [] end.

Theorem reader_binding : forall f, kernel_function (accumulate_id moving) = Some f ->
  reader_bindings f = [entry_binding] /\ table_here marks (scope_of f) into_terms = false.
Proof.
  intros f Found.
  assert (Test : option_map (fun f => (reader_bindings f,table_here marks (scope_of f) into_terms))
    (kernel_function (accumulate_id moving)) = Some ([entry_binding],false)).
  { unfold entry_binding,emplace_expr,emplace_args. destruct moving; vm_compute; reflexivity. }
  rewrite Found in Test. split.
  - exact (f_equal (fun o => match o with Some (xs,_) => xs | None => [] end) Test).
  - exact (f_equal (fun o => match o with Some (_,b) => b | None => true end) Test).
Qed.

Lemma entry_continuation : forall sc kind current env body ret,
  Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks
    sc kind current env entry_binding body ret =
  Text.eval kernel_names kernel_global kernel_layout kernel_tables marks
    sc env emplace_expr (pair_cont sc env body ret).
Proof. reflexivity. Qed.
End Accumulator.

(* On a hit and on an insertion the returned pair takes the same route.
   The addressed key in compared_emplace uses no temporary key cell. *)
Definition row_result sc env body ret p j inserted :=
  L.iterator p j (fun it => pair_cont sc env body ret (RVal (VPair it (VBool inserted)))).

Theorem bound_iterator : forall i G sigma K s sc env body ret p j inserted,
  checking i -> owed i ->
  led i G (sigma,Running (row_result sc env body ret p j inserted) K s) ->
  exists g,
    let q := Place (root p) (Some g) (NativeCxxValue.path p) in
    let it := VIter q j in
    let a := next s in
    let H := ghosted G (Running (bound_pair sc env body ret it inserted) K s) in
    let t := born (VPair it (VBool inserted)) s in
    let cmd := body (pair_names env a) (fun u => Leave (ret u)) in
    let x := Running cmd (Automatic a :: K) t in
    led i H (sigma,x) /\ binding_at (pair_names env a) "entry" (first_field a) /\
    visible i (first_field a) /\ fetch (memory t) (first_field a) = Some it /\
    forall J tau b r v k' K' u, root r = root p ->
      follows i (H,(sigma,x)) (J,(tau,Running (Write b r v k') K' u)) ->
      through_link i (now J u) (Write b r v k').
Proof.
  intros * Check Ow Run.
  unfold row_result, L.iterator, L.sequel, L.anchor in Run.
  destruct (anchor_next _ _ _ _ _ _ _ Check Ow Run) as [g Bind].
  exists g.
  set (q := Place (root p) (Some g) (NativeCxxValue.path p)) in *.
  destruct (paired_slot _ _ _ _ _ sc env body ret (VIter q j) inserted Check Ow Bind)
    as (End & Bound & Seen & Read).
  split; [exact End|]. split; [exact Bound|]. split; [exact Seen|]. split; [exact Read|].
  intros J tau b r v k' K' u Root Walk.
  pose proof (proj2 (suffix_later _ _ _ Check Ow Walk End)) as Later.
  eexists _,sigma,_,_,_,(first_field (next s)),(VIter q j),(VIter q j).
  exact (conj End (conj Later (conj Seen (conj Read (conj (O.nodes_self _) Root))))).
Qed.

(* A write followed by the anchored pair must already have been free.
   Neither Write nor Anchor consumes the clock or changes the grant. *)
Theorem emplace_write : @value_sites WriteLinks ->
  forall i G sigma K s sc env body ret p j w,
  let c := Write true p w (row_result sc env body ret p j true) in
  checking i -> owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running c K s) -> operand_rights i (now G s) c.
Proof.
  intros Sites i G sigma K s sc env body ret p j w c Check Ow Fit Run.
  destruct (write_next _ _ _ _ _ _ _ _ _ Check Ow Run) as (M & _ & Next).
  unfold row_result, L.iterator, L.sequel, L.anchor in Next.
  destruct (anchor_next _ _ _ _ _ _ _ Check Ow Next) as [g Bind].
  set (q := Place (root p) (Some g) (NativeCxxValue.path p)) in *.
  refine (NativeUnrBufferStored.stored_right _ _ _ _ _ _ _ (VIter q j) Sites Check Ow Fit Bind _).
  right. left. reflexivity.
Qed.

(* After an address was allocated, future births are strictly above it.
   An invariant on its occurrences need only handle writes, releases
   and allocations at other addresses. *)
Lemma old_suffix : forall i a (P : list (nat * cell) -> Prop),
  (forall M b p w N, P M -> assign b M p w = Some N -> P N) ->
  (forall s v, a < next s -> P (memory s) -> P (memory (born v s))) ->
  (forall b s t, P (memory s) -> release b s = Some t -> P (memory t)) ->
  checking i -> owed i -> forall u v, follows i u v -> prefix_at i u ->
  a < O.bound (world_at u) -> holds_memory P (snd (snd u)) -> holds_memory P (snd (snd v)).
Proof.
  intros i a P Put Create Drop Check Ow u v Walk.
  induction Walk as [u v Edge|u|u w v First F Second S].
  - destruct u as [H [sigma x]], v as [G d].
    unfold advances in Edge. cbn [fst snd] in Edge.
    destruct Edge as [-> (b & e & Step)]. intros Run Earlier Before.
    unfold stepping, pace in Step. cbn [snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as _ <-.
    refine (preserve_supplied _ _ _ _ _ _ _ _ (fun addr _ => a < addr)
      (fun _ _ _ => True) P (fun M f p w N Q A _ => Put M f p w N Q A)
      (fun s v _ Q L => Create s v L Q) (fun b s t _ => Drop b s t)
      Check Ow Run Before _ One).
    destruct x as [c K s| |]; [destruct c| |]; first [exact I|exact Earlier|exact (fun _ _ => I)].
  - intros _ _ Before. exact Before.
  - intros Run Earlier Before.
    destruct (suffix_later _ _ _ Check Ow First Run) as [Middle Later].
    exact (S Middle (Nat.lt_le_trans _ _ _ Earlier (O.later_bound _ _ Later))
      (F Run Earlier Before)).
Qed.

(* Caller memory may shadow other caller cells. The name that was
   granted here was fresh when the marked class was constructed. *)
Lemma held_once : forall i G sigma c K s a cl, checking i -> owed i ->
  led i G (sigma,Running c K s) -> In a (O.held (at_step G (Running c K s))) ->
  lookup a (memory s) = Some cl -> Agreement.once a (memory s).
Proof.
  intros * Check Ow Run Held Live.
  pose proof (proj2 (holds_after _ _ _ (checking_history _ _ _ Check Ow Run)
    (checking_safe _ _ _ Check Ow Run)) a Held) as B.
  destruct (prefix_allocations _ _ _ Check Ow Run a
    (in_map fst _ _ (O.lookup_in _ _ _ Live)) (proj1 B)) as (v & body & Alloc).
  destruct (held_allocation _ _ _ _ _ Check Ow Alloc Held) as (ty & j & r & -> & _).
  destruct Alloc as (H & tau & F & t & Start & Addr & Walk).
  set (init := VVec (RClass ty) []) in *.
  set (x := Running (Begin init body) F t) in *.
  set (y := Running (body (at_cell a)) (Automatic a :: F) (born init t)) in *.
  assert (Step : stepping i (reply_at (environment i) 0) (tau,x) =
      Some (BeginCell init,(tau,y))) by (unfold y; rewrite <- Addr; reflexivity).
  pose proof (LedNext i _ _ _ _ _ Start Step) as Next.
  refine (old_suffix i a (Agreement.once a) _ _ _ Check Ow _ _ Walk Next _ _).
  - intros M f q u N Unique Put. unfold Agreement.once.
    now rewrite (assign_names _ _ _ _ _ Put).
  - intros u z Lt Unique. unfold Agreement.once. cbn [born memory map fst filter].
    rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Lt)). exact Unique.
  - intros addr [M n] u Unique R. unfold release in R. cbn [memory] in R.
    destruct M as [|[a' cell] M]; [discriminate|]. destruct (Nat.eqb addr a'); [|discriminate].
    injection R as <-. exact (Agreement.once_tail _ _ _ _ Unique).
  - change (a < S (next t)). rewrite Addr. apply Nat.lt_succ_diag_r.
  - destruct (history_ordered _ _ _ (checking_history _ _ _ Check Ow Start))
      as [[_ [_ [Bound Prior]]] _].
    change (Agreement.once a (memory (born init t))). rewrite <- Addr.
    exact (proj1 (proj2 (fresh_start H t init (at_cell (next t)) Bound Prior
      (conj eq_refl (ex_intro _ ty eq_refl))))).
Qed.

(* Generation bounds survive calls, assignment, name creation and
   unwinding. The predicate ranges over occurrences to handle release. *)
Definition generation_floor (a g : nat) M := forall cl, In (a,cl) M -> g <= generation cl.

Lemma floor_suffix : forall i a g u v, checking i -> owed i -> follows i u v ->
  prefix_at i u -> a < O.bound (world_at u) ->
  holds_memory (generation_floor a g) (snd (snd u)) ->
  holds_memory (generation_floor a g) (snd (snd v)).
Proof.
  intros * Check Ow.
  refine (old_suffix i a (generation_floor a g) _ _ _ Check Ow u v).
  - intros M b p w N Low Put cl Member.
    unfold assign in Put. destruct (lookup _ _) as [old|] eqn:Look; [|discriminate].
    destruct (current _ _); [|discriminate].
    destruct (path_set _ _ _) as [new|]; [|discriminate].
    injection Put as <-.
    destruct (update_member _ _ _ _ Member) as [Eq|Old]; [|exact (Low _ Old)].
    injection Eq as <- <-. specialize (Low _ (O.lookup_in _ _ _ Look)).
    destruct b; [exact (Nat.le_trans _ _ _ Low (Nat.le_succ_diag_r _))|exact Low].
  - intros s x Earlier Low cl [Eq|Old]; [|exact (Low _ Old)].
    injection Eq as E _. rewrite E in Earlier. exact (False_rect _ (Nat.lt_irrefl _ Earlier)).
  - intros addr [M n] t Low Drop cl Member.
    unfold release in Drop. cbn [memory] in Drop.
    destruct M as [|[a' c] M]; [discriminate|]. destruct (Nat.eqb addr a'); [|discriminate].
    injection Drop as <-. exact (Low cl (or_intror Member)).
Qed.

(* A borrow issued at the first state and used at the last excludes
   a structural write anywhere in between, even through an unversioned
   alias, regardless of which subobject the write targeted. *)
Theorem borrowed_write_excluded : forall i G sigma c K s a cl
    H tau p w k F t M J mu cmd R u route,
  checking i -> owed i -> led i G (sigma,Running c K s) ->
  In a (O.held (at_step G (Running c K s))) -> lookup a (memory s) = Some cl ->
  follows i (G,(sigma,Running c K s)) (H,(tau,Running (Write true p w k) F t)) ->
  root p = a -> assign true (memory t) p w = Some M ->
  follows i (H,(tau,Running k F (State M (next t)))) (J,(mu,Running cmd R u)) ->
  touched cmd (Place a (Some (generation cl)) route) -> False.
Proof.
  intros * Check Ow Run Held Live First Root Put Rest Touch. subst a.
  destruct (suffix_later _ _ _ Check Ow First Run) as [Before Later].
  pose proof (held_once _ _ _ _ _ _ _ _ Check Ow Run Held Live) as Once.
  pose proof (proj1 (sound_step _ _ _ _ Check Ow Run) _ Held) as Bound.
  pose proof (floor_suffix i _ (generation cl) _ _ Check Ow First Run Bound) as Old.
  assert (Floor : generation_floor (root p) (generation cl) (memory t)).
  { apply Old. intros v InV. rewrite (Agreement.in_lookup _ _ _ Once InV) in Live.
    injection Live as ->. apply Nat.le_refl. }
  assert (After : led i H (tau,Running k F (State M (next t)))).
  { destruct (write_next _ _ _ _ _ _ _ _ _ Check Ow Before) as (N & W & A).
    rewrite Put in W. injection W as <-. exact A. }
  assert (Raised : generation_floor (root p) (S (generation cl)) M).
  { unfold assign in Put.
    destruct (lookup (root p) (memory t)) as [old|] eqn:Look; [|discriminate].
    destruct (current p old); [|discriminate].
    destruct (path_set _ _ _) as [v|]; [|discriminate]. injection Put as <-.
    pose proof (held_once _ _ _ _ _ _ _ _ Check Ow Before
      (O.later_held _ _ _ Later Held) Look) as Unique.
    intros x InX. rewrite (Agreement.in_update_same _ _ _ _ Unique InX).
    exact (proj1 (Nat.succ_le_mono _ _) (Floor _ (O.lookup_in _ _ _ Look))). }
  pose proof (floor_suffix _ _ _ _ _ Check Ow Rest After
    (Nat.lt_le_trans _ _ _ Bound (O.later_bound _ _ Later)) Raised) as Final.
  destruct (touched_current _ _ _ _ _ _ _ Check Ow
    (proj1 (suffix_later _ _ _ Check Ow Rest After)) Touch) as (v & Lookup & Current).
  unfold current in Current. cbn [version] in Current. apply Nat.eqb_eq in Current.
  pose proof (Final _ (O.lookup_in _ _ _ Lookup)) as TooLate.
  rewrite <- Current in TooLate. exact (Nat.lt_irrefl _ TooLate).
Qed.
