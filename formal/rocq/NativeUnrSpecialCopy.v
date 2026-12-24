(* Box's accessors and the copy of an object (`access_goal`, `clone_goal`,
   `copy_goal`).

   `cloning h ds c n good` is what a copy in progress leaves, for the needs ds,
   the abstract result c and n new cells: the row of requests of
   NativeUnrSpecialGoals.in_turn and one of three ends. The induction is on the
   relation `lies`: at a Box the program calls the copy constructor of the
   class, whose text asks for the object, copies it into storage of its own and
   gives the storage back where the copy throws; a table goes by the contract
   of its copy constructor (NativeUnrTableClone); the parts of an object follow
   each other, those made before a throw end in reverse (`clone_then`). *)
From Stdlib Require Import ZArith List String Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLogic NativeKernelOrderedTable
  NativeKernelOrderedTableHeights NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require NativeUnrBufferContracts NativeUnrTableGoals NativeUnrTableClone NativeUnrTableCode.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableSource NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues
  NativeUnrSpecialStores NativeUnrSpecialEnd NativeUnrSpecialCode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

(* ------------------------------------------------------------------------ *)
(* Programs. *)
Section Programs.
Variable E : platform.
Variable enter : bool -> instance -> positive -> list hrv -> tcommand.
Lemma twp_mono : forall A (m : tprog A) h (Q Q' : list note -> hstore -> ending A -> Prop), twp E enter m h Q ->
  (forall ns h' x, Q ns h' x -> Q' ns h' x) -> twp E enter m h Q'.
Proof.
  intros A m h Q Q' W Imp k K. apply (reach_mono E enter _ _ _ (W k K)). intros ns y (h' & x & -> & H).
  exists h', x. split; [reflexivity | exact (Imp _ _ _ H)].
Qed.
Lemma twp_done : forall A (a : A) h (Q : list note -> hstore -> ending A -> Prop), Q [] h (Normal a) -> twp E enter (done a) h Q.
Proof. intros A a h Q H k K. apply reach_here. exists h, (Normal a). split; [reflexivity | exact H]. Qed.
Lemma twp_sequel : forall A B (m : tprog A) (f : A -> tprog B) h Q (R : list note -> hstore -> ending B -> Prop),
  twp E enter m h Q ->
  (forall ns h' x, Q ns h' x -> match x with
     | Normal a => twp E enter (f a) h' (fun ms => R (ns ++ ms))
     | Thrown e => R ns h' (Thrown e) end) ->
  twp E enter (sequel m f) h R.
Proof.
  intros A B m f h Q R W Next k K. unfold sequel. apply (reach_twp E enter _ m h Q (fun a => f a k) K _ W).
  intros ns h' [a|e] H; cbn [lands]; specialize (Next _ _ _ H); cbn beta iota in Next.
  - exact (Next k K).
  - apply reach_here. exists h', (Thrown e). split; [reflexivity|]. rewrite app_nil_r. exact Next.
Qed.
(* A run answers its questions as the platform does. *)
Lemma twp_answered : forall A (m : tprog A) h (Q : list note -> hstore -> ending A -> Prop), twp E enter m h Q ->
  twp E enter m h (fun ns h' x => Q ns h' x /\ Forall (tanswered E) ns).
Proof.
  intros A m h Q W k K. destruct (W k K) as (es & ns & y & Run & Def & h' & x & -> & HQ).
  exists es, ns, (lands k K h' x). split; [exact Run|]. split; [exact Def|]. exists h', x. split; [reflexivity|].
  split; [exact HQ | exact (truns_answered _ _ _ _ _ _ Run)].
Qed.
Lemma reach_request : forall ds k K h (R : list note -> tconfig -> Prop),
  (forall e, serve E (next (client h)) 0 ds = Some e ->
     reach E enter (TUnwound e K (ticked h)) (fun ns => R (Acquired (next (client h)) ds (Some e) :: ns))) ->
  (serve E (next (client h)) 0 ds = None ->
     reach E enter (TRunning k K (ticked h)) (fun ns => R (Acquired (next (client h)) ds None :: ns))) ->
  reach E enter (TRunning (TRequest ds k) K h) R.
Proof.
  intros ds k K h R Refused Granted. eapply reach_step; [reflexivity | exact I |]. cbn [tnoted app].
  destruct (serve E (next (client h)) 0 ds) as [e|] eqn:S; [exact (Refused e eq_refl) | exact (Granted eq_refl)].
Qed.
Lemma reach_open : forall k K h (R : list note -> tconfig -> Prop),
  reach E enter (TRunning k K (started h)) (fun ns => R (Acquired (next (client h)) [] None :: ns)) ->
  reach E enter (TRunning (TOpen k) K h) R.
Proof. intros k K h R H. eapply reach_step; [reflexivity | exact I | exact H]. Qed.

(* An automatic object ends when nothing younger is left. *)
Definition bared (h : hstore) (A : list (nat * cell)) : hstore :=
  HStore (client h) (State A (next (autos h))) (blocks h) (operation h) (asked h).
Lemma popped_over : forall n c A h, memory (autos h) = (n, c) :: A -> popped n h = Some (bared h A).
Proof.
  intros n c A [C [M k] B op q] H. cbn [autos memory] in H. subst M. unfold popped, release, bared.
  cbn [autos memory next client blocks operation asked]. rewrite Nat.eqb_refl. reflexivity.
Qed.
Lemma twp_auto : forall A v (m : spot -> tprog A) h (Q R : list note -> hstore -> ending A -> Prop),
  twp E enter (m (newest h)) (pushed v h) Q ->
  (forall ns h1 x, Q ns h1 x -> exists c A', memory (autos h1) = (next (autos h), c) :: A' /\ R ns (bared h1 A') x) ->
  twp E enter (with_auto v m) h R.
Proof.
  intros A v m h Q R W Next k K. unfold with_auto. apply reach_begin.
  apply (reach_twp E enter _ (m (newest h)) _ Q _ _ _ W). intros ns h1 x HQ.
  destruct (Next _ _ _ HQ) as (c & A' & Au & HR). destruct x as [a|e]; cbn [lands].
  - eapply reach_leave_auto; [exact (popped_over _ _ _ _ Au)|]. apply reach_here. exists (bared h1 A'), (Normal a).
    split; [reflexivity | rewrite app_nil_r; exact HR].
  - eapply reach_unwind_auto; [exact (popped_over _ _ _ _ Au)|]. apply reach_here. exists (bared h1 A'), (Thrown e).
    split; [reflexivity | rewrite app_nil_r; exact HR].
Qed.
(* Storage for one object and the object in it. *)
Lemma twp_housed : forall (m : tprog value) h (Q R : list note -> hstore -> ending value -> Prop),
  twp E enter m (placed vacant h) Q ->
  (forall ns h1 x, Q ns h1 x -> match x with
     | Normal w => exists h2, spot_assign false h1 (Slot (at_cell (next (blocks h)))) w = Some h2 /\ R ns h2 (Normal (owner (next (blocks h))))
     | Thrown e => exists h2, dropped (next (blocks h)) h1 = Some h2 /\ R ns h2 (Thrown e) end) ->
  twp E enter (a <- house vacant ; y <- unwinding (unhouse a) m ; store false (Slot (at_cell a)) y ;; done (owner a)) h R.
Proof.
  intros m h Q R W Next k K. unfold sequel, house, unwinding, unhouse, store, done. apply reach_place. apply reach_enter.
  apply (reach_twp E enter _ m _ Q _ _ _ W). intros ns h1 [w|e] HQ; destruct (Next _ _ _ HQ) as (h2 & S & HR); cbn [lands].
  - apply reach_leave_cleanup. eapply reach_write; [exact S|]. cbn [wrote is_seen app]. apply reach_here.
    exists h2, (Normal (owner (next (blocks h)))). split; [reflexivity | rewrite app_nil_r; exact HR].
  - apply reach_unwind_cleanup. eapply reach_drop; [exact S|]. apply reach_resume. apply reach_here.
    exists h2, (Thrown e). split; [reflexivity | rewrite app_nil_r; exact HR].
Qed.
End Programs.

(* ------------------------------------------------------------------------ *)
(* The accessors of a Box. *)
Lemma settled_member : forall h l c fs f v, settled_at h l (VObj c fs) -> field_get f fs = Some v ->
  settled_at h (member_spot l f) v.
Proof. intros h l c fs f v S G. rewrite member_part. exact (settled_part h l (PField f) (VObj c fs) v S G). Qed.
Lemma reach_look : forall E enter l k K h v (R : list note -> tconfig -> Prop), settled_at h l v ->
  reach E enter (TRunning (k v) K h) R -> reach E enter (TRunning (TPeek l k) K h) R.
Proof.
  intros E enter l k K h v R (F & S & _) H. eapply reach_peek; [exact F|]. unfold peeked. rewrite S. exact H.
Qed.
Lemma reach_have : forall E enter l k K h v (R : list note -> tconfig -> Prop), settled_at h l v -> proper v = true ->
  reach E enter (TRunning (k v) K h) R -> reach E enter (TRunning (TLoad l k) K h) R.
Proof.
  intros E enter l k K h v R (F & S & _) P H. eapply reach_load; [exact F | exact P |]. unfold looked. rewrite S. exact H.
Qed.
Lemma reach_put : forall E enter (b : bool) l u o k K h (R : list note -> tconfig -> Prop), settled_at h l o -> fits o u ->
  (forall h', putting (if b then 1 else 0) l u h = Some h' -> spot_fetch h' l = Some u -> reach E enter (TRunning k K h') R) ->
  reach E enter (TRunning (TWrite b l u k) K h) R.
Proof.
  intros E enter b l u o k K h R (F & S & _ & V) Ft H. destruct (putting_ready (if b then 1 else 0) _ _ _ _ F V Ft) as (h' & P & F').
  eapply reach_write; [rewrite assign_is; exact P|]. unfold wrote. rewrite S. exact (H h' P F').
Qed.

(* The pointer a Box holds: none, or the first object of a cell. *)
Definition box_of (p : option value) : value := VObj C_Box [(F_own, VUniq p)].
Definition reference (p : option value) : ending hrv :=
  match p with Some (VPtr (Some q)) => Normal (HLoc (Slot q)) | _ => Thrown InvalidBoxFailure end.
Definition held (p : option value) : Prop := p = None \/ exists q, p = Some (VPtr (Some q)).
Lemma settled_own : forall h l p, settled_at h l (box_of p) -> settled_at h (member_spot l F_own) (VUniq p).
Proof. intros h l p S. exact (settled_member h l C_Box [(F_own, VUniq p)] F_own (VUniq p) S eq_refl). Qed.
Section Access.
Variable E : platform.
Variable batch : bool.
Variable T : instance.
Local Abbreviation does i h l := (twp E kernel_special (special_body batch T i [HLoc l]) h).
(* get(): throws where there is no object. *)
Theorem get_does : forall h l p, settled_at h l (box_of p) -> held p ->
  does 18%positive h l (fun ns h' x => ns = [] /\ h' = h /\ x = reference p).
Proof.
  intros h l p S H. rewrite code_18_eq. intros k K. unfold code_18.
  pose proof (settled_own _ _ _ S) as Sm. eapply reach_have; [exact Sm | reflexivity |]. destruct H as [->|(q & ->)]; cbv beta iota zeta.
  - apply reach_raise. apply reach_here. exists h, (Thrown InvalidBoxFailure). auto.
  - eapply reach_have; [exact Sm | reflexivity |]. apply reach_here. exists h, (Normal (HLoc (Slot q))). auto.
Qed.
Theorem star_does : forall h l p, settled_at h l (box_of p) -> held p ->
  does 15%positive h l (fun ns h' x => ns = [] /\ h' = h /\ x = reference p).
Proof.
  intros h l p S H. rewrite code_15_eq. intros k K. unfold code_15.
  eapply reach_look; [exact S|]. cbv beta iota delta [box_of same_class Pos.eqb].
  eapply special_called; [reflexivity | exact (get_does h l p S H) |]. intros ns h' x (-> & -> & ->).
  destruct H as [->|(q & ->)]; cbv beta iota zeta delta [lands reference]; apply reach_here;
    [exists h, (Thrown InvalidBoxFailure) | exists h, (Normal (HLoc (Slot q)))]; auto.
Qed.
Theorem arrow_does : forall h l p, settled_at h l (box_of p) -> held p ->
  does 16%positive h l (fun ns h' x => ns = [] /\ h' = h /\
    x = match p with Some (VPtr (Some q)) => Normal (HVal (VPtr (Some q))) | _ => Thrown InvalidBoxFailure end).
Proof.
  intros h l p S H. rewrite code_16_eq. intros k K. unfold code_16.
  eapply reach_look; [exact S|]. cbv beta iota delta [box_of same_class Pos.eqb].
  eapply special_called; [reflexivity | exact (get_does h l p S H) |]. intros ns h' x (-> & -> & ->).
  destruct H as [->|(q & ->)]; cbv beta iota zeta delta [lands reference]; apply reach_here;
    [exists h, (Thrown InvalidBoxFailure) | exists h, (Normal (HVal (VPtr (Some q))))]; auto.
Qed.
(* get_if(): the pointer, null where there is no object. *)
Theorem get_if_does : forall h l p, settled_at h l (box_of p) -> held p ->
  does 17%positive h l (fun ns h' x => ns = [] /\ h' = h /\
    x = Normal (HVal (VPtr match p with Some (VPtr (Some q)) => Some q | _ => None end))).
Proof.
  intros h l p S H. rewrite code_17_eq. intros k K. unfold code_17. apply reach_enter.
  eapply reach_have; [exact (settled_own _ _ _ S) | reflexivity |].
  destruct H as [->|(q & ->)]; cbv beta iota zeta; (eapply reach_leave_noexcept); apply reach_here;
    [exists h, (Normal (HVal (VPtr None))) | exists h, (Normal (HVal (VPtr (Some q))))]; auto.
Qed.
End Access.
Theorem access_goal_holds : access_goal.
Proof.
  intros E h batch l p S H. assert (G : held p).
  { destruct H as [->|(a & Eq & _)]; [left; reflexivity|]. injection Eq as ->. right. eexists. reflexivity. }
  assert (R : match match p with Some (VPtr (Some q)) => Some q | _ => None end with
              | Some q => Normal (HLoc (Slot q)) | None => Thrown InvalidBoxFailure end = reference p)
    by (destruct G as [->|(q & ->)]; reflexivity).
  cbv zeta. split; [|split; [|split]].
  - rewrite R. eapply twp_mono; [exact (get_does E batch of_any h l p S G)|]. intros ns h' x (-> & -> & ->).
    split; [reflexivity|]. split; [apply aged_refl | reflexivity].
  - rewrite R. eapply twp_mono; [exact (star_does E batch of_any h l p S G)|]. intros ns h' x (-> & -> & ->).
    split; [reflexivity|]. split; [apply aged_refl | reflexivity].
  - eapply twp_mono; [exact (arrow_does E batch of_any h l p S G)|]. intros ns h' x (-> & -> & ->).
    split; [reflexivity|]. split; [apply aged_refl|]. destruct G as [->|(q & ->)]; reflexivity.
  - eapply twp_mono; [exact (get_if_does E batch of_any h l p S G)|]. intros ns h' x (-> & -> & ->).
    split; [reflexivity|]. split; [apply aged_refl | reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
(* Needs and their requests. *)
Section Requests.
Variable E : platform.
Variable op : nat.
Lemma asks_cons : forall d ds, asks E op (d :: ds) = asks E op [d] + asks E op ds.
Proof. intros d ds. cbn [asks]. destruct (demand_of E op d); reflexivity. Qed.
Lemma asks_app : forall ds es, asks E op (ds ++ es) = asks E op ds + asks E op es.
Proof.
  induction ds as [|d ds IH]; intros es; [reflexivity|]. cbn [app]. rewrite asks_cons, IH, (asks_cons d ds). lia.
Qed.
Lemma serve_app : forall ds es q, serve E op q (ds ++ es) =
  match serve E op q ds with Some e => Some e | None => serve E op (q + asks E op ds) es end.
Proof.
  induction ds as [|d ds IH]; intros es q; [cbn [app serve asks]; rewrite Nat.add_0_r; reflexivity|].
  cbn [app]. rewrite serve_cons, (serve_cons E op q d ds). destruct (serve E op q [d]); [reflexivity|].
  rewrite IH, (asks_cons d ds). destruct (serve E op (q + asks E op [d]) ds); [reflexivity|]. f_equal. lia.
Qed.
Lemma in_turn_app : forall ds es q, serve E op q ds = None ->
  in_turn E op q (ds ++ es) = in_turn E op q ds ++ in_turn E op (q + asks E op ds) es.
Proof.
  induction ds as [|d ds IH]; intros es q S; [cbn [app in_turn asks]; rewrite Nat.add_0_r; reflexivity|].
  rewrite serve_cons in S. cbn [app in_turn]. destruct (serve E op q [d]); [discriminate|].
  rewrite (IH es _ S), (asks_cons d ds), Nat.add_assoc. reflexivity.
Qed.
Lemma in_turn_refused : forall ds es q e, serve E op q ds = Some e -> in_turn E op q (ds ++ es) = in_turn E op q ds.
Proof.
  induction ds as [|d ds IH]; intros es q e S; [discriminate|]. rewrite serve_cons in S. cbn [app in_turn].
  destruct (serve E op q [d]); [reflexivity|]. rewrite (IH es _ _ S). reflexivity.
Qed.
End Requests.

(* What a value demands, by its parts. *)
Definition demands_all := fix all (vs : list value) : list need * bool :=
  match vs with [] => ([], true) | v :: vs => and_then (copy_demands v) (all vs) end.
Definition demands_fields := fix fields (fs : list (sym * value)) : list need * bool :=
  match fs with [] => ([], true) | (_, v) :: fs => and_then (copy_demands v) (fields fs) end.
Definition copying_all := fix all (vs : list value) := match vs with
  | [] => CopyOk | v :: vs => match copying v with CopyOk => all vs | r => r end end.
Definition copying_fields := fix fields (fs : list (sym * value)) := match fs with
  | [] => CopyOk | (_, v) :: fs => match copying v with CopyOk => fields fs | r => r end end.
Definition whole (c : copy_result) : bool := match c with CopyOk => true | _ => false end.
Lemma demands_whole : forall v, copying v <> CopyMoved -> snd (copy_demands v) = whole (copying v).
Proof.
  intros v. revert v. apply (value_nested (fun v => copying v <> CopyMoved -> snd (copy_demands v) = whole (copying v))).
  intros v IH.
  assert (Lists : forall vs, Forall (fun v => copying v <> CopyMoved -> snd (copy_demands v) = whole (copying v)) vs ->
    copying_all vs <> CopyMoved -> snd (demands_all vs) = whole (copying_all vs)).
  { induction vs as [|x vs IHv]; intros F H; [reflexivity|]. inversion F as [|? ? Fx Fs]; subst. cbn [copying_all demands_all] in *.
    unfold and_then. destruct (copying x) eqn:C.
    - rewrite (Fx ltac:(discriminate)). cbn [whole snd]. exact (IHv Fs H).
    - rewrite (Fx ltac:(discriminate)). cbn [whole]. rewrite (Fx ltac:(discriminate)). reflexivity.
    - contradiction H; reflexivity. }
  destruct v as [k z|e z|s|c fs|t xs|t [x|]|t e g x|x|i x|[x|]|o|o k z rs|p|p|p i n|p i|c|xs| | |k]; cbn [children] in IH;
    try reflexivity; try (intros H; contradiction H; reflexivity); try (inversion IH as [|? ? H _]; subst; exact H).
  - intros H. change (snd (demands_fields fs) = whole (copying_fields fs)). change (copying_fields fs <> CopyMoved) in H.
    assert (E1 : forall fs, demands_fields fs = demands_all (map snd fs)).
    { clear. induction fs as [|[f v] fs IH]; [reflexivity|]. cbn [demands_fields map snd demands_all]. rewrite IH. reflexivity. }
    assert (E2 : forall fs, copying_fields fs = copying_all (map snd fs)).
    { clear. induction fs as [|[f v] fs IH]; [reflexivity|]. cbn [copying_fields map snd copying_all]. rewrite IH. reflexivity. }
    rewrite E1, E2 in *. exact (Lists _ IH H).
  - intros H. change (snd (and_then ([Elements t (List.length xs)], true) (demands_all xs)) = whole (copying_all xs)).
    cbn [and_then snd]. exact (Lists _ IH H).
  - intros H. inversion IH as [|? ? Hx _]; subst. destruct x; try (contradiction H; reflexivity);
      cbn [copy_demands and_then snd]; exact (Hx H).
  - (* a map *) intros H. revert H. cbn [copying copy_demands].
    induction rs as [|[a b] rs IHr]; intros H; [reflexivity|]. cbn [flat_map app fst snd] in IH.
    inversion IH as [|? ? Ha Hs]; subst. inversion Hs as [|? ? Hb Hs']; subst. unfold and_then in *. cbn [snd fst].
    destruct (copying a) eqn:Ca; [|rewrite (Ha ltac:(discriminate)); cbn [whole]; rewrite (Ha ltac:(discriminate)); reflexivity
      | contradiction H; reflexivity]. rewrite (Ha ltac:(discriminate)). cbn [whole snd].
    destruct (copying b) eqn:Cb; [|rewrite (Hb ltac:(discriminate)); cbn [whole]; rewrite (Hb ltac:(discriminate)); reflexivity
      | contradiction H; reflexivity]. rewrite (Hb ltac:(discriminate)). cbn [whole snd]. exact (IHr Hs' H).
  - intros H. exact (Lists _ IH H).
Qed.
Lemma needs_then : forall v (rest : list need * bool), copying v <> CopyMoved ->
  fst (and_then (copy_demands v) rest) = copy_needs v ++ (if whole (copying v) then fst rest else []).
Proof.
  intros v rest C. unfold and_then, copy_needs. rewrite (demands_whole v C). destruct (whole (copying v)); [reflexivity|].
  rewrite app_nil_r. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* New cells on the storage. *)
Lemma enlarged_refl : forall h h', blocks h' = blocks h -> enlarged 0 h h'.
Proof. intros h h' E. unfold enlarged. rewrite E. split; [lia|]. exists []. split; reflexivity. Qed.
Lemma enlarged_trans : forall n m h1 h2 h3, enlarged n h1 h2 -> enlarged m h2 h3 -> enlarged (n + m) h1 h3.
Proof.
  intros n m h1 h2 h3 (N1 & L1 & F1 & M1) (N2 & L2 & F2 & M2). split; [lia|]. exists (L2 ++ L1).
  split; [|rewrite M2, M1, app_assoc; reflexivity]. rewrite map_app, F1, F2, N1, <- rev_app_distr, <- seq_app. reflexivity.
Qed.
Lemma enlarged_keeps : forall n h h' a, enlarged n h h' -> a < next (blocks h) ->
  lookup a (memory (blocks h')) = lookup a (memory (blocks h)).
Proof.
  intros n h h' a (_ & L & F & ->) Lt. apply NativeUnrTableClone.lookup_over. rewrite F, <- in_rev, in_seq. lia.
Qed.
Lemma enlarged_restored : forall n h h1 h2, enlarged n h h1 -> restored h1 h2 -> next (blocks h) <= next (blocks h2) /\
  (numbered h -> cleared (seq (next (blocks h)) n) (memory (blocks h2)) = memory (blocks h)).
Proof.
  intros n h h1 h2 (N & L & F & M1) (M2 & Le). split; [lia|]. intros [_ B]. rewrite M2, M1.
  assert (C : forall X Y Z : heap, (forall a, In a (map fst X) -> In a (seq (next (blocks h)) n)) ->
    Y = Z -> cleared (seq (next (blocks h)) n) (X ++ Y) = cleared (seq (next (blocks h)) n) Z).
  { intros X Y Z Inc ->. induction X as [|[a c] X IH]; [reflexivity|]. cbn [app cleared filter fst].
    rewrite (proj2 (in_cells a _) (Inc a (or_introl eq_refl))). cbn [negb]. apply IH. intros b I0. apply Inc. right. exact I0. }
  rewrite (C L _ (memory (blocks h))); [|intros a I0; rewrite F, <- in_rev in I0; exact I0 | reflexivity].
  apply cleared_none. intros a I0. apply in_seq in I0. destruct (lookup a (memory (blocks h))) as [c|] eqn:Lk; [|reflexivity].
  specialize (B a c Lk). lia.
Qed.
Lemma rested_refl : forall h, rested h h.
Proof. intros h. split; [reflexivity|]. split; [reflexivity | lia]. Qed.
Lemma rested_trans : forall h1 h2 h3, rested h1 h2 -> rested h2 h3 -> rested h1 h3.
Proof. intros h1 h2 h3 (A1 & B1 & C1) (A2 & B2 & C2). split; [congruence|]. split; [congruence | lia]. Qed.
Lemma settled_rested : forall h h' l v, rested h h' -> kind l = Autos -> settled_at h l v -> settled_at h' l v.
Proof.
  intros h h' l v (_ & Mem & Le) K (F & S & O & V). rewrite fetch_is, K in F. cbn [heap_of] in F.
  split; [rewrite fetch_is, K; cbn [heap_of]; rewrite Mem; exact F|].
  split; [exact S|]. split; [exact (outer_le _ _ _ Le O) | exact V].
Qed.
Lemma settled_slot : forall h a g v, lookup a (memory (blocks h)) = Some (Cell g v) -> settled_at h (Slot (at_cell a)) v.
Proof.
  intros h a g v L. split; [rewrite fetch_is; exact (fetch_open _ (at_cell a) g v L eq_refl)|].
  split; [reflexivity|]. split; [exact I | reflexivity].
Qed.
Lemma numbered_blocks : forall h h', blocks h' = blocks h -> numbered h -> numbered h'.
Proof. intros h h' E H. unfold numbered. rewrite E. exact H. Qed.
(* An object put into storage of its own, and that storage given back. *)
Lemma update_over : forall a c (L M : list (nat * cell)), ~ In a (map fst L) -> update a c (L ++ M) = L ++ update a c M.
Proof.
  intros a c L M N. induction L as [|[b d] L IH]; [reflexivity|]. cbn [app update map fst] in *.
  destruct (Nat.eqb_spec a b) as [->|_]; [destruct N; left; reflexivity|]. rewrite IH; [reflexivity|].
  intros I0. apply N. right. exact I0.
Qed.
Lemma housed_full : forall h h1 n w, enlarged n (placed vacant h) h1 -> exists h2,
  spot_assign false h1 (Slot (at_cell (next (blocks h)))) w = Some h2 /\ enlarged (S n) h h2 /\
  client h2 = client h1 /\ autos h2 = autos h1 /\ operation h2 = operation h1 /\ asked h2 = asked h1 /\
  lookup (next (blocks h)) (memory (blocks h2)) = Some (Cell 0 w) /\
  forall a, a <> next (blocks h) -> lookup a (memory (blocks h2)) = lookup a (memory (blocks h1)).
Proof.
  intros h h1 n w (Nx & L & F & M1). cbn [placed blocks next memory] in Nx, F, M1.
  assert (Nb : ~ In (next (blocks h)) (map fst L)) by (rewrite F, <- in_rev, in_seq; lia).
  assert (Lb : lookup (next (blocks h)) (memory (blocks h1)) = Some (Cell 0 vacant))
    by (rewrite M1, (NativeUnrTableClone.lookup_over _ _ _ Nb); apply lookup_cons_eq).
  rewrite assign_is. unfold putting. cbn [kind spot_place heap_of].
  rewrite (rewritten_intro 0 (at_cell (next (blocks h))) w _ 0 vacant w Lb eq_refl eq_refl).
  eexists. split; [reflexivity|]. cbn [with_heap client autos operation asked blocks memory next root at_cell Nat.add]. split.
  { split; [cbn [blocks next]; lia|]. exists (L ++ [(next (blocks h), Cell 0 w)]). split.
    - rewrite map_app, F. reflexivity.
    - cbn [memory blocks]. rewrite M1, (update_over _ _ _ _ Nb), update_cons_eq, <- app_assoc. reflexivity. }
  repeat (split; [reflexivity|]). split; [exact (lookup_update_same _ _ _ _ Lb)|].
  intros a Ne. exact (lookup_update_other _ _ _ _ Ne).
Qed.
Lemma housed_empty : forall h h1, restored (placed vacant h) h1 -> exists h2, dropped (next (blocks h)) h1 = Some h2 /\
  restored h h2 /\ client h2 = client h1 /\ autos h2 = autos h1 /\ operation h2 = operation h1 /\ asked h2 = asked h1.
Proof.
  intros h h1 (M1 & Le). cbn [placed blocks memory next] in M1, Le. unfold dropped. rewrite M1. cbn [remove_cell].
  rewrite Nat.eqb_refl. eexists. split; [reflexivity|]. split; [split; [reflexivity | cbn [blocks next]; lia]|]. auto.
Qed.
(* A member of an object, and the object itself, after a write. *)
Lemma putting_member : forall n h l c fs f o u, settled_at h l (VObj c fs) -> field_get f fs = Some o ->
  putting n (member_spot l f) u h = match field_set f u fs with Some gs => putting n l (VObj c gs) h | None => None end.
Proof.
  intros n h l c fs f o u (F & _ & _ & V) G. rewrite member_part, (putting_part n l (PField f) u (VObj c fs) h F V).
  - cbn [step_set]. destruct (field_set f u fs); reflexivity.
  - cbn [step_get]. rewrite G. discriminate.
Qed.
Lemma fits_members : forall c olds news, map fst news = map fst olds -> fits (VObj c olds) (VObj c news).
Proof. intros c olds news E. exists news. split; [reflexivity | exact E]. Qed.
Lemma putting_clocks : forall n l u h h', putting n l u h = Some h' ->
  next (autos h') = next (autos h) /\ next (blocks h') = next (blocks h) /\ next (client h') = next (client h) /\
  operation h' = operation h /\ asked h' = asked h.
Proof.
  intros n l u h h' P. destruct (putting_some _ _ _ _ _ P) as (M & _ & ->). destruct (kind l); repeat split; reflexivity.
Qed.
Lemma settled_put : forall n h l o u h', settled_at h l o -> fits o u -> putting n l u h = Some h' -> settled_at h' l u.
Proof.
  intros n h l o u h' (F & S & O & V) Ft P. split; [exact (putting_fetch _ _ _ _ _ _ P F V Ft)|]. split; [exact S|].
  split; [rewrite (proj1 (putting_clocks _ _ _ _ _ P)); exact O | exact V].
Qed.
Lemma settled_members : forall n h l c olds news h', settled_at h l (VObj c olds) -> putting n l (VObj c news) h = Some h' ->
  map fst news = map fst olds -> settled_at h' l (VObj c news).
Proof. intros n h l c olds news h' S P E. exact (settled_put _ _ _ _ _ _ S (fits_members c olds news E) P). Qed.
(* An object under a younger one. *)
Lemma putting_under : forall k n c g v u A h, memory (autos h) = (S n, c) :: (n, Cell g v) :: A ->
  putting k (Auto (at_cell n)) u h =
    Some (HStore (client h) (State ((S n, c) :: (n, Cell (k + g) u) :: A) (next (autos h))) (blocks h) (operation h) (asked h)).
Proof.
  intros k n c g v u A h M. unfold putting, rewritten. cbn [kind spot_place heap_of at_cell root NativeCxxValue.path version]. rewrite M.
  rewrite lookup_cons_ne by lia. rewrite lookup_cons_eq. cbn [current version path_set contents generation].
  rewrite update_cons_ne by lia. rewrite update_cons_eq. reflexivity.
Qed.
Lemma twp_have : forall E enter B l v (f : value -> tprog B) h R, settled_at h l v -> proper v = true ->
  twp E enter (f v) h R -> twp E enter (sequel (load l) f) h R.
Proof. intros E enter B l v f h R S P W k K. unfold sequel, load. eapply reach_have; [exact S | exact P | exact (W k K)]. Qed.
Lemma twp_look : forall E enter B l v (f : value -> tprog B) h R, settled_at h l v ->
  twp E enter (f v) h R -> twp E enter (sequel (peek l) f) h R.
Proof. intros E enter B l v f h R S W k K. unfold sequel, peek. eapply reach_look; [exact S | exact (W k K)]. Qed.

(* What a copy in progress leaves. *)
Section Clones.
Variable points : place -> place -> Prop.
Variable E : platform.
Definition cloning {X} (h : hstore) (ds : list need) (c : copy_result) (n : nat) (good : heap -> X -> list nat -> Prop)
    (ns : list note) (h' : hstore) (x : ending X) : Prop :=
  ns = in_turn E (operation h) (asked h) ds /\
  rested h h' /\ next (client h') = next (client h) /\ operation h' = operation h /\
  match x, serve E (operation h) (asked h) ds with
  | Normal w, None => c = CopyOk /\ asked h' = asked h + asks E (operation h) ds /\ enlarged n h h' /\
      good (memory (blocks h')) w (seq (next (blocks h)) n)
  | Thrown e, Some e' => e = e' /\ restored h h'
  | Thrown e, None => c = CopyEmptyBox /\ e = InvalidBoxFailure /\ restored h h'
  | Normal _, Some _ => False
  end.
Local Abbreviation does := (twp E kernel_special).

(* A value of which nothing is copied but itself. *)
Lemma clone_same : forall X (x : X) h (good : heap -> X -> list nat -> Prop), good (memory (blocks h)) x [] ->
  does (done x) h (cloning h [] CopyOk 0 good).
Proof.
  intros X x h good G. apply twp_done. split; [reflexivity|]. split; [apply rested_refl|]. split; [reflexivity|].
  split; [reflexivity|]. cbn [serve asks seq]. split; [reflexivity|]. split; [lia|]. split; [apply enlarged_refl; reflexivity | exact G].
Qed.
Lemma clone_wrapped : forall X Y (m : tprog X) (f : X -> Y) h ds c n (good : heap -> X -> list nat -> Prop) (good' : heap -> Y -> list nat -> Prop),
  does m h (cloning h ds c n good) -> (c = CopyOk -> forall M x B, good M x B -> good' M (f x) B) ->
  does (x <- m ; done (f x)) h (cloning h ds c n good').
Proof.
  intros X Y m f h ds c n good good' W Imp. eapply twp_sequel; [exact W|]. intros ns h' [x|e] (Ns & R & Cl & Op & H).
  - apply twp_done. rewrite app_nil_r. split; [exact Ns|]. split; [exact R|]. split; [exact Cl|]. split; [exact Op|].
    destruct (serve _ _ _ _); [exact H|]. destruct H as (C & Q & En & G). auto.
  - split; [exact Ns|]. split; [exact R|]. split; [exact Cl|]. split; [exact Op | exact H].
Qed.
(* A request, and then the rest of the copy. *)
Lemma clone_asked : forall X (d : need) (m : tprog X) h ds c n (good : heap -> X -> list nat -> Prop),
  (forall h1, blocks h1 = blocks h -> does m h1 (cloning h1 ds c n good)) ->
  does (acquire true [d] ;; m) h (cloning h (d :: ds) c n good).
Proof.
  intros X d m h ds c n good W k K. unfold sequel, acquire. set (h1 := more (asks E (operation h) [d]) h).
  assert (Rs : rested h h1) by (split; [reflexivity|]; split; [reflexivity | cbn; lia]).
  apply reach_request_in.
  - intros e S. apply reach_here. exists h1, (Thrown e). split; [reflexivity|]. cbn [app]. split; [|split; [exact Rs|]].
    + cbn [in_turn]. rewrite S. reflexivity.
    + split; [reflexivity|]. split; [reflexivity|]. rewrite serve_cons, S. split; [reflexivity|].
      split; [reflexivity | cbn; lia].
  - intros S. apply (reach_mono E kernel_special _ _ _ (W h1 eq_refl k K)). intros ns y (h' & x & -> & Ns & R & Cl & Op & H).
    exists h', x. split; [reflexivity|]. cbn [operation asked h1 more client] in Ns, Cl, Op, H. unfold h1 in Ns, Cl, Op, H.
    cbn [operation asked more client] in Ns, Cl, Op, H.
    split; [cbn [in_turn]; rewrite S, Ns; reflexivity|]. split; [exact (rested_trans _ _ _ Rs R)|].
    split; [exact Cl|]. split; [exact Op|]. rewrite serve_cons, S, (asks_cons E (operation h) d ds).
    destruct x as [w|e]; destruct (serve E (operation h) (asked h + asks E (operation h) [d]) ds); try exact H.
    destruct H as (C & Q & En & G). split; [exact C|]. split; [rewrite Q; lia|]. split; [exact En | exact G].
Qed.
(* A part, and then the parts after it with the part under a cleanup. *)
Lemma clone_then : forall Y Z (v : value) (m : tprog value) (f : tprog Y) (g : value -> Y -> Z) h ds1 c1 n1 ds2 c2 n2
    (good2 : heap -> Y -> list nat -> Prop) (good : heap -> Z -> list nat -> Prop),
  numbered h -> c1 <> CopyMoved -> does m h (cloning h ds1 c1 n1 (fun M x B => lies points M v x B)) ->
  (c1 = CopyOk -> forall h1, enlarged n1 h h1 -> numbered h1 -> does f h1 (cloning h1 ds2 c2 n2 good2)) ->
  (forall M x y, lies points M v x (seq (next (blocks h)) n1) -> good2 M y (seq (next (blocks h) + n1) n2) ->
     good M (g x y) (seq (next (blocks h)) n1 ++ seq (next (blocks h) + n1) n2)) ->
  does (x <- m ; y <- unwinding (delete x) f ; done (g x y)) h
    (cloning h (ds1 ++ if whole c1 then ds2 else [])
      match c1 with CopyOk => c2 | CopyEmptyBox => CopyEmptyBox | CopyMoved => CopyMoved end (n1 + n2) good).
Proof.
  intros Y Z v m f g h ds1 c1 n1 ds2 c2 n2 good2 good Nu Cm W1 W2 Join.
  apply (twp_sequel E kernel_special _ _ _ _ _ _ _ (numbered_twp E kernel_special _ _ _ _ W1 Nu)).
  intros ns h1 [x|e] ((Ns & R & Cl & Op & H) & Nu1).
  2: { destruct (serve E (operation h) (asked h) ds1) as [e'|] eqn:S.
       - destruct H as [<- Rst]. split; [rewrite Ns; symmetry; exact (in_turn_refused _ _ _ _ _ _ S)|].
         split; [exact R|]. split; [exact Cl|]. split; [exact Op|]. rewrite serve_app, S. split; [reflexivity | exact Rst].
       - destruct H as (-> & -> & Rst). cbn [whole]. rewrite app_nil_r. split; [exact Ns|]. split; [exact R|].
         split; [exact Cl|]. split; [exact Op|]. rewrite S. split; [reflexivity|]. split; [reflexivity | exact Rst]. }
  destruct (serve E (operation h) (asked h) ds1) as [e'|] eqn:S; [contradiction H|]. destruct H as (-> & Q & En & G).
  cbn [whole]. pose proof (numbered_twp E kernel_special _ _ _ _ (W2 eq_refl h1 En Nu1) Nu1) as W. clear W1 W2.
  intros k K. unfold sequel, unwinding, done. apply reach_enter. apply (reach_twp E kernel_special _ _ _ _ _ _ _ W).
  intros ns2 h2 [y|e] ((Ns2 & R2 & Cl2 & Op2 & H2) & Nu2); cbn [lands]; rewrite Op, Q in H2, Ns2.
  - apply reach_leave_cleanup. apply reach_here. exists h2, (Normal (g x y)). split; [reflexivity|]. rewrite app_nil_r.
    split; [rewrite Ns, Ns2; symmetry; exact (in_turn_app _ _ _ _ _ S)|]. split; [exact (rested_trans _ _ _ R R2)|].
    split; [congruence|]. split; [congruence|]. rewrite serve_app, S, asks_app.
    destruct (serve E (operation h) (asked h + asks E (operation h) ds1) ds2); [contradiction H2|].
    destruct H2 as (-> & Q2 & En2 & G2). split; [reflexivity|]. split; [rewrite Q2; lia|].
    split; [exact (enlarged_trans _ _ _ _ _ En En2)|]. rewrite seq_app. apply Join.
    + apply (lies_frame points (memory (blocks h1))); [|exact G]. intros a I0. apply (enlarged_keeps _ _ _ _ En2).
      apply in_seq in I0. destruct En as [-> _]. lia.
    + destruct En as [Nx _]. rewrite Nx in G2. exact G2.
  - assert (Rst : restored h1 h2) by (destruct (serve _ _ _ ds2); [exact (proj2 H2) | exact (proj2 (proj2 H2))]).
    apply reach_unwind_cleanup. cbn [delete].
    apply (lies_deleted E kernel_special points h2 v x (seq (next (blocks h)) n1)).
    + destruct Rst as [-> _]. exact G.
    + apply seq_NoDup.
    + exact Nu2.
    + apply reach_resume. apply reach_here. exists (without (seq (next (blocks h)) n1) h2), (Thrown e). split; [reflexivity|].
      rewrite app_nil_r. destruct (enlarged_restored _ _ _ _ En Rst) as [Le Back]. specialize (Back Nu).
      split; [rewrite Ns, Ns2; symmetry; exact (in_turn_app _ _ _ _ _ S)|]. split; [exact (rested_trans _ _ _ R R2)|].
      cbn [without client operation]. split; [congruence|]. split; [congruence|]. rewrite serve_app, S.
      assert (Rh : restored h (without (seq (next (blocks h)) n1) h2)) by (split; [exact Back | exact Le]).
      destruct (serve E (operation h) (asked h + asks E (operation h) ds1) ds2).
      * split; [exact (proj1 H2) | exact Rh].
      * destruct H2 as (-> & -> & _). split; [reflexivity|]. split; [reflexivity | exact Rh].
Qed.

(* A std::unique_ptr that owns a new object. *)
Definition owns (x : value) (M : heap) (o : value) (C : list nat) : Prop :=
  exists a g w B, o = owner a /\ C = a :: B /\ lookup a M = Some (Cell g w) /\ lies points M x w B.
Lemma clone_housed : forall (m : tprog value) h x ds c n,
  does m (placed vacant h) (cloning (placed vacant h) ds c n (fun M w B => lies points M x w B)) ->
  does (a <- house vacant ; y <- unwinding (unhouse a) m ; store false (Slot (at_cell a)) y ;; done (owner a)) h
    (cloning h ds c (S n) (owns x)).
Proof.
  intros m h x ds c n W. apply (twp_housed E kernel_special _ _ _ _ W). intros ns h1 r (Ns & R & Cl & Op & H).
  cbn [placed operation asked client blocks next] in Ns, Cl, Op, H.
  assert (R' : rested h h1) by exact R. clear R. destruct r as [w|e].
  - destruct (serve E (operation h) (asked h) ds) eqn:S; [contradiction H|]. destruct H as (C & Q & En & G).
    destruct (housed_full h h1 n w En) as (h2 & As & En2 & E1 & E2 & E3 & E4 & L1 & L2). exists h2. split; [exact As|].
    split; [exact Ns|]. split; [unfold rested; rewrite E1, E2; exact R'|].
    split; [congruence|]. split; [congruence|]. rewrite S. split; [exact C|]. split; [congruence|]. split; [exact En2|].
    exists (next (blocks h)), 0, w, (seq (Datatypes.S (next (blocks h))) n). split; [reflexivity|]. split; [reflexivity|].
    split; [exact L1|]. apply (lies_frame points (memory (blocks h1))); [|exact G]. intros a I0. apply L2. apply in_seq in I0. lia.
  - assert (Rst : restored (placed vacant h) h1)
      by (destruct (serve E (operation h) (asked h) ds); [exact (proj2 H) | exact (proj2 (proj2 H))]).
    destruct (housed_empty h h1 Rst) as (h2 & D & R2 & E1 & E2 & E3 & E4). exists h2. split; [exact D|].
    split; [exact Ns|]. split; [unfold rested; rewrite E1, E2; exact R'|]. split; [congruence|]. split; [congruence|].
    destruct (serve E (operation h) (asked h) ds); [split; [exact (proj1 H) | exact R2]|].
    destruct H as (C & -> & _). split; [exact C|]. split; [reflexivity | exact R2].
Qed.
(* std::make_unique<T>(object) inside a copy in progress. *)
Lemma made_clone : forall h a g x y c n, numbered h -> lookup a (memory (blocks h)) = Some (Cell g y) ->
  proper y = true -> object_type y = object_type x ->
  (forall h1, blocks h1 = blocks (placed vacant h) ->
     does (kclone y) h1 (cloning h1 (copy_needs x) c n (fun M w B => lies points M x w B))) ->
  does (make_unique kernel_written kernel_shape true (HLoc (Slot (at_cell a)))) h
    (cloning h (Object (object_type x) :: copy_needs x) c (S n) (owns x)).
Proof.
  intros h a g x y c n Nu L P Ty W. unfold make_unique.
  apply (twp_have E kernel_special _ _ y); [exact (settled_slot _ _ _ _ L) | exact P |]. rewrite Ty.
  apply clone_asked. intros h1 Bl. apply clone_housed. cbn [obtain].
  assert (L1 : lookup a (memory (blocks (placed vacant h1))) = Some (Cell g y)).
  { cbn [placed blocks memory]. rewrite Bl, lookup_cons_ne; [exact L|]. pose proof (proj2 Nu _ _ L). lia. }
  apply (twp_have E kernel_special _ _ y); [exact (settled_slot _ _ _ _ L1) | exact P |].
  apply (W (placed vacant h1)). unfold placed. cbn [blocks]. rewrite Bl. reflexivity.
Qed.
(* Box(const Box& other): value_(std::make_unique<T>(other.get())). *)
Lemma box_copied : forall T h a g x y c n, numbered h -> is_object x -> lookup a (memory (blocks h)) = Some (Cell g y) ->
  proper y = true -> object_type y = object_type x ->
  (forall h1, blocks h1 = blocks (placed vacant h) ->
     does (kclone y) h1 (cloning h1 (copy_needs x) c n (fun M w B => lies points M x w B))) ->
  does (special_body true T 11%positive [HVal (box_at a)]) h
    (cloning h (Object (object_type x) :: copy_needs x) c (S n) (fun M r C => exists w, r = HVal w /\ lies points M (box x) w C)).
Proof.
  intros T h a g x y c n Nu O L P Ty W. rewrite code_11_eq. intros k K. unfold code_11. apply reach_begin. apply reach_begin.
  set (h1 := pushed (VObj 7%positive [(103%positive, VMoved)]) h). set (h2 := pushed (box_at a) h1).
  eapply reach_look; [exact (settled_newest (box_at a) h1)|]. cbv beta iota delta [box_at same_class Pos.eqb].
  eapply special_called;
    [reflexivity | exact (get_does E true of_any h2 (newest h1) (Some (VPtr (Some (at_cell a))))
                            (settled_newest (box_at a) h1) (or_intror (ex_intro _ _ eq_refl))) |].
  intros ns0 h0 r0 (-> & -> & ->). cbn [lands reference app].
  apply (reach_twp E kernel_special _ _ _ _ _ _ _ (made_clone h2 a g x y c n Nu L P Ty W)).
  intros ns h3 r (Ns & R & Cl & Op & H).
  change (operation h2) with (operation h) in *. change (asked h2) with (asked h) in *.
  change (next (client h2)) with (next (client h)) in *. set (ds := Object (object_type x) :: copy_needs x) in *.
  assert (Au : memory (autos h3) = (S (next (autos h)), Cell 0 (box_at a)) ::
      (next (autos h), Cell 0 (VObj 7%positive [(103%positive, VMoved)])) :: memory (autos h)) by exact (proj1 (proj2 R)).
  destruct r as [o|e]; cbn [lands].
  - destruct (serve E (operation h) (asked h) ds) eqn:Sv; [contradiction H|]. destruct H as (C & Q & En & b & gb & w & B & -> & Eb & Lb & G).
    cbn [obtain]. unfold done.
    change (coerce kernel_layout conversion_depth (RUniq RAny) (owner b)) with (Some (owner b)). cbv beta iota.
    assert (St : settled_at h3 (newest h) (VObj 7%positive [(103%positive, VMoved)])).
    { apply (settled_rested h2 h3 (newest h) _ R eq_refl). apply settled_pushed. apply settled_newest. }
    eapply reach_put; [exact (settled_member h3 (newest h) _ _ 103%positive VMoved St eq_refl) | exact I |].
    intros h4 Pt _. cbv beta iota in Pt. change (Auto (at_cell (next (autos h)))) with (newest h) in Pt.
    rewrite (putting_member _ _ _ _ _ 103%positive _ _ St eq_refl) in Pt. cbn [field_set Pos.eqb] in Pt.
    assert (St4 : settled_at h4 (newest h) (box_at b)) by exact (settled_members _ _ _ _ _ _ _ St Pt eq_refl).
    unfold newest in Pt. rewrite (putting_under _ _ _ _ _ _ _ _ Au) in Pt. injection Pt as <-.
    apply reach_enter. eapply reach_look; [exact St4|]. apply reach_leave_cleanup.
    eapply reach_leave_auto; [eapply popped_over; reflexivity|]. eapply reach_leave_auto; [eapply popped_over; reflexivity|].
    apply reach_here. eexists _, (Normal (HVal (box_at b))). split; [reflexivity|]. rewrite app_nil_r.
    split; [exact Ns|]. split.
    { destruct R as (A1 & _ & A3). split; [exact A1|]. split; [reflexivity|]. cbn [bared autos next].
      cbn [h2 h1 pushed autos next] in A3. lia. }
    split; [exact Cl|]. split; [exact Op|]. rewrite Sv. split; [exact C|]. split; [exact Q|]. split; [exact En|].
    exists (box_at b). split; [reflexivity|]. change (next (blocks h)) with (next (blocks h2)). rewrite Eb.
    exact (LBox points _ x w b gb B O Lb G).
  - eapply reach_unwind_auto; [exact (popped_over _ _ _ _ Au)|].
    eapply reach_unwind_auto; [eapply popped_over; reflexivity|]. apply reach_here. eexists _, (Thrown e).
    split; [reflexivity|]. rewrite app_nil_r. split; [exact Ns|]. split.
    { destruct R as (A1 & _ & A3). split; [exact A1|]. split; [reflexivity|]. cbn [bared autos next].
      cbn [h2 h1 pushed autos next] in A3. lia. }
    split; [exact Cl|]. split; [exact Op | exact H].
Qed.
Lemma box_copied_empty : forall T h (good : heap -> hrv -> list nat -> Prop),
  does (special_body true T 11%positive [HVal empty_box]) h (cloning h [] CopyEmptyBox 0 good).
Proof.
  intros T h good. rewrite code_11_eq. intros k K. unfold code_11. apply reach_begin. apply reach_begin.
  set (h1 := pushed (VObj 7%positive [(103%positive, VMoved)]) h).
  eapply reach_look; [exact (settled_newest empty_box h1)|]. cbv beta iota delta [empty_box same_class Pos.eqb].
  eapply special_called;
    [reflexivity | exact (get_does E true of_any (pushed empty_box h1) (newest h1) None (settled_newest empty_box h1) (or_introl eq_refl)) |].
  intros ns0 h0 r0 (-> & -> & ->). cbn [lands reference app].
  eapply reach_unwind_auto; [eapply popped_over; reflexivity|]. eapply reach_unwind_auto; [eapply popped_over; reflexivity|].
  apply reach_here. eexists _, (Thrown InvalidBoxFailure). split; [reflexivity|]. split; [reflexivity|].
  split; [split; [reflexivity|]; split; [reflexivity | cbn; lia]|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity | cbn; lia].
Qed.
(* A special member called for its result. *)
Lemma clone_called : forall b T i args h ds c n (good : heap -> value -> list nat -> Prop), is_special i = true ->
  does (special_body b T i args) h (cloning h ds c n (fun M r C => exists w, r = HVal w /\ good M w C)) ->
  does (r <- call b T i args ; read r) h (cloning h ds c n good).
Proof.
  intros b T i args h ds c n good Sp W k K. unfold sequel, call. eapply special_called; [exact Sp | exact W |].
  intros ns h' [r|e] (Ns & R & Cl & Op & H); cbn [lands].
  - destruct (serve E (operation h) (asked h) ds) eqn:S; [contradiction H|]. destruct H as (C & Q & En & w & -> & G).
    apply reach_here. exists h', (Normal w). split; [reflexivity|]. rewrite app_nil_r. split; [exact Ns|]. split; [exact R|].
    split; [exact Cl|]. split; [exact Op|]. rewrite S. auto.
  - apply reach_here. exists h', (Thrown e). split; [reflexivity|]. rewrite app_nil_r. split; [exact Ns|]. split; [exact R|].
    split; [exact Cl|]. split; [exact Op | exact H].
Qed.

(* A table. *)
Lemma claims_in_turn : forall T op n q, let d := Row (i_key T) (i_value T) in
  Forall (tanswered E) (NativeUnrTableGoals.claims T op q (asks E op [d]) n) ->
  in_turn E op q (List.repeat d n) = NativeUnrTableGoals.claims T op q (asks E op [d]) n /\ serve E op q (List.repeat d n) = None.
Proof.
  intros T op n q d. revert q. induction n as [|n IH]; intros q H; [split; reflexivity|].
  rewrite NativeUnrTableClone.claims_S in H |- *. fold d in H |- *. apply Forall_cons_iff in H. destruct H as [Hd Tl]. cbn [tanswered] in Hd.
  destruct (IH _ Tl) as (I1 & I2). cbn [List.repeat in_turn].
  rewrite (serve_cons E op q d (List.repeat d n)), <- Hd, I1. split; [reflexivity | exact I2].
Qed.
Lemma asks_repeat : forall op d n, asks E op (List.repeat d n) = n * asks E op [d].
Proof.
  intros op d n. induction n as [|n IH]; [reflexivity|]. cbn [List.repeat]. rewrite (asks_cons E op d (List.repeat d n)), IH. reflexivity.
Qed.
Lemma refused_in_turn : forall T op j n q e, let d := Row (i_key T) (i_value T) in let step := asks E op [d] in j < n ->
  Forall (tanswered E) (NativeUnrTableGoals.claims T op q step j ++ [Claimed op (q + j * step) [d] (Some e)]) ->
  in_turn E op q (List.repeat d n) = NativeUnrTableGoals.claims T op q step j ++ [Claimed op (q + j * step) [d] (Some e)] /\
  serve E op q (List.repeat d n) = Some e.
Proof.
  intros T op j n q e d step Lt H. apply Forall_app in H. destruct H as [H1 H2]. apply Forall_cons_iff in H2. destruct H2 as [Hd _].
  cbn [tanswered] in Hd. destruct (claims_in_turn T op j q H1) as (I1 & I2). fold d step in I1, I2.
  replace n with (j + S (n - S j)) by lia. rewrite repeat_app, (in_turn_app _ _ _ _ _ I2), serve_app, I1, I2, asks_repeat.
  fold step. cbn [List.repeat in_turn]. rewrite (serve_cons E op _ d (List.repeat d (n - S j))), <- Hd. split; reflexivity.
Qed.
Lemma integral_rows : forall M k z rs, Forall (fun r => integral k (fst r) /\ integral z (snd r)) rs ->
  entries_of (lies points M) rs rs [].
Proof.
  intros M k z rs H. induction H as [|[a b] rs [((ka & na & Ea) & _) ((kb & nb & Eb) & _)] _ IH]; [constructor|].
  cbn [fst snd] in Ea, Eb. subst a b.
  exact (RMore _ _ _ _ _ rs rs [] [] [] (LPlain points M (VInt ka na) I) (LPlain points M (VInt kb nb) I) IH).
Qed.
Lemma integral_same : forall M k z rs xs B, Forall (fun r => integral k (fst r) /\ integral z (snd r)) rs ->
  entries_of (lies points M) rs xs B -> xs = rs /\ B = [].
Proof.
  intros M k z rs xs B H E1. induction E1 as [|a b x y rs xs B C D Ha Hb E1 IH]; [split; reflexivity|].
  inversion H as [|r rs' [((ka & na & Ea) & _) ((kb & nb & Eb) & _)] Hs]; subst. cbn [fst snd] in Ea, Eb. subst a b.
  destruct (IH Hs) as [-> ->]. inversion Ha; subst. inversion Hb; subst. split; reflexivity.
Qed.
Lemma integral_plain : forall T t, i_key T <> RSpan -> i_value T <> RSpan ->
  Forall (fun r => integral (i_key T) (fst r) /\ integral (i_value T) (snd r)) (rows t) -> NativeUnrTableGoals.plain_rows E T t.
Proof.
  intros T t Kn Zn H. split; [exact Kn|]. split; [exact Zn|]. eapply Forall_impl; [|exact H].
  intros [a b] [((ka & na & Ea) & Sa) ((kb & nb & Eb) & Sb)]. cbn [fst snd] in *. subst a b.
  destruct Sa as (_ & _ & Sa). destruct Sb as (_ & _ & Sb).
  split; [intros k; reflexivity|]. split; [intros k; reflexivity|]. split; [exact Sa|]. split; [exact Sb|].
  split; [reflexivity|]. split; [reflexivity|]. split; intros k K h R H0; exact (reach_delete_int E kernel_table _ _ k K h R H0).
Qed.
Lemma table_copied : forall h o k z t, numbered h -> nodes_in (memory (blocks h)) None t -> heights_ok t ->
  avl_balanced (NativeKernelOrderedTableHeights.shape t) -> (depth t < 2 ^ 31)%Z -> k <> RSpan -> z <> RSpan ->
  Forall (fun r => integral k (fst r) /\ integral z (snd r)) (rows t) ->
  does (kclone (planted o k z (owner_of t))) h
    (cloning h (List.repeat (Row k z) (List.length (rows t))) CopyOk (List.length (preorder t))
      (fun M w B => lies points M (VMap o k z (rows t)) w B)).
Proof.
  intros h o k z t Nu N Hk Av Dp Kn Zn In.
  assert (Len : List.length (cells t) = List.length (rows t)) by apply cells_length.
  assert (Lp : List.length (preorder t) = List.length (rows t)) by (rewrite (Permutation_length (preorder_cells t)); exact Len).
  rewrite Lp. pose (T := Instance k z o).
  pose proof (NativeUnrTableClone.copy_construct_goal_holds E T (pushed (table_object t) h) (newest h) t None
    (proj1 (settled_newest (table_object t) h)) (proj1 (proj2 (proj2 (settled_newest (table_object t) h)))) eq_refl
    N (proj2 Nu) Hk Dp (integral_plain T t Kn Zn In)) as W.
  change (kclone (planted o k z (owner_of t))) with
    (with_auto (table_object t) (fun l => r <- call true T 128%positive [HLoc l] ; x <- read r ;
       match x with VObj _ [(_, fresh)] => done (planted o k z fresh) | _ => fault Construct end)).
  apply (twp_auto E kernel_special _ _ _ _ (fun ns h1 x => exists c, memory (autos h1) = (next (autos h), c) :: memory (autos h) /\
    cloning h (List.repeat (Row k z) (List.length (rows t))) CopyOk (List.length (rows t))
      (fun M w B => lies points M (VMap o k z (rows t)) w B) ns (bared h1 (memory (autos h))) x)).
  2: { intros ns h1 x (c & Au & H). exists c, (memory (autos h)). split; [exact Au | exact H]. }
  intros kk K. unfold sequel, call.
  eapply table_called; [vm_compute; reflexivity | apply NativeUnrTableCode.enters_128 | exact (twp_answered E kernel_table _ _ _ _ W) |].
  intros ns h1 r (Post & Ans). unfold NativeUnrTableGoals.cloned in Post.
  cbn [pushed client operation autos memory next blocks asked] in Post. destruct Post as (E1 & E2 & Au & Le & Post).
  rewrite Len in Post. change (i_key T) with k in *. change (i_value T) with z in *.
  assert (Rs : rested h (bared h1 (memory (autos h)))).
  { split; [cbn [bared client]; rewrite E1; reflexivity|]. split; [reflexivity | cbn [bared autos next]; lia]. }
  destruct r as [r|e]; cbn [lands].
  - destruct Post as (t' & L & -> & Co & -> & Q & Mem & Nm & Pre & Nx & N'). unfold table_object, read, done.
    destruct (claims_in_turn T (operation h) (List.length (rows t)) (asked h) Ans) as (I1 & I2).
    change (i_key T) with k in I1, I2. change (i_value T) with z in I1, I2.
    apply reach_here. exists h1, (Normal (planted o k z (owner_of t'))). split; [reflexivity|]. rewrite app_nil_r.
    eexists. split; [exact Au|]. split; [symmetry; exact I1|]. split; [exact Rs|].
    split; [cbn [bared client]; rewrite E1; reflexivity|]. split; [exact E2|]. rewrite I2. split; [reflexivity|].
    split; [cbn [bared asked]; rewrite Q, asks_repeat; reflexivity|]. split.
    { split; [exact Nx|]. exists L. split; [rewrite Nm, Pre; reflexivity | exact Mem]. }
    destruct (copy_rows t t' Co) as [Rw Sh]. destruct (copy_depth t t' Co Hk) as [Hk' Dp'].
    rewrite <- Pre, <- (app_nil_r (preorder t')).
    apply (LTable points _ o k z (rows t) t' [] N' Hk'); [rewrite Sh; exact Av | rewrite Dp'; exact Dp |].
    rewrite Rw. exact (integral_rows _ _ _ _ In).
  - destruct Post as (j & Lt & -> & Q & Mem & Nx).
    destruct (refused_in_turn T (operation h) j (List.length (rows t)) (asked h) e Lt Ans) as (I1 & I2).
    change (i_key T) with k in I1, I2. change (i_value T) with z in I1, I2.
    apply reach_here. exists h1, (Thrown e). split; [reflexivity|]. rewrite app_nil_r.
    eexists. split; [exact Au|]. split; [symmetry; exact I1|]. split; [exact Rs|].
    split; [cbn [bared client]; rewrite E1; reflexivity|]. split; [exact E2|]. rewrite I2. split; [reflexivity|].
    split; [exact Mem | exact Nx].
Qed.

(* ------------------------------------------------------------------------ *)
(* The copy of any object. *)
Definition clone_elements := fix all (vs : list value) : tprog (list value) := match vs with
  | [] => done []
  | v :: vs => x <- kclone v ; xs <- unwinding (delete x) (all vs) ; done (x :: xs) end.
Definition clone_members := fix fields (fs : list (sym * value)) : tprog (list (sym * value)) := match fs with
  | [] => done []
  | (f, v) :: fs => x <- kclone v ; xs <- unwinding (delete x) (fields fs) ; done ((f, x) :: xs) end.
Lemma copies_nothing_written : forall c, c <> C_Box -> w_copy (kernel_written c) = None.
Proof.
  intros c Ne. destruct (Pos.eq_dec c 12) as [->|N1]; [rewrite kernel_written_acceptance; reflexivity|].
  destruct (Pos.eq_dec c 15) as [->|N2]; [rewrite kernel_written_context; reflexivity|].
  rewrite (kernel_written_other c Ne N1 N2). reflexivity.
Qed.
Lemma clone_object : forall c fs, c <> C_Box -> kclone (VObj c fs) = (gs <- clone_members fs ; done (VObj c gs)).
Proof.
  intros c fs Ne. transitivity (match w_copy (kernel_written c) with
    | Some i => (r <- call true of_any i [HVal (VObj c fs)] ; read r)
    | None => (gs <- clone_members fs ; done (VObj c gs)) end); [reflexivity|].
  rewrite (copies_nothing_written c Ne). reflexivity.
Qed.
Definition plain_elements := fix all (vs : list value) : Prop := match vs with
  | [] => True | v :: vs => plain_tables v /\ all vs end.
Definition plain_members := fix fields (fs : list (sym * value)) : Prop := match fs with
  | [] => True | (_, v) :: fs => plain_tables v /\ fields fs end.

(* The copy of an object has its form. *)
Definition same_form (w w' : value) : Prop :=
  match w with
  | VObj c _ => exists gs, w' = VObj c gs
  | VVec t _ => exists ws, w' = VVec t ws
  | VShared _ | VInt _ _ => w' = w
  | _ => True
  end.
Lemma lies_again : forall M1 M2 v w w' A B, lies points M1 v w A -> lies points M2 v w' B -> copying v = CopyOk -> same_form w w'.
Proof.
  intros M1 M2 v w w' A B H1 H2 Cp. destruct H1 as [w H|v H| |x y a g B1 O L H|c fs gs A Ne D H|t vs ws A H|t|t v w A H
    |t e b v w A H|v w A H|i v w A H|o k z rs t B1 N Hk Av Dp H|p q H|p q H|p q i n H|p q i H]; try exact I; try discriminate Cp.
  - destruct v; try contradiction H; try exact I; inversion H2; subst; reflexivity.
  - inversion H2 as [w0 H0 E1|v0 H0 E1| |x0 y0 a0 g0 B0 O0 L0 H0 E1|c0 fs0 gs0 A0 Ne0 D0 H0 E1| | | | | | | | | | |]; subst;
      try contradiction H0; try (eexists; reflexivity); contradiction Ne0; reflexivity.
  - inversion H2 as [w0 H0 E1|v0 H0 E1| |x0 y0 a0 g0 B0 O0 L0 H0 E1|c0 fs0 gs0 A0 Ne0 D0 H0 E1| | | | | | | | | | |]; subst;
      try contradiction H0; try (eexists; reflexivity); contradiction Ne; reflexivity.
  - inversion H2 as [|v0 H0| | | |t0 vs0 ws0 A0 H0| | | | | | | | | |]; subst; [contradiction H0 | eexists; reflexivity].
Qed.
Lemma falsity_shown : forall i y, enc_of_prop Syntax.PFalse = VObj C_Proposition [(F_node, VAlt i y)] -> y = VObj C_Falsity [].
Proof.
  intros i y H. change (enc_of_prop Syntax.PFalse) with (VObj C_Proposition [(F_node, VAlt 5 (VObj C_Falsity []))]) in H.
  injection H as _ <-. reflexivity.
Qed.
Lemma proposition_again : forall M1 M2 v p p' A B, lies points M1 v p A -> lies points M2 v p' B -> copying v = CopyOk ->
  proposition p -> proposition p'.
Proof.
  intros M1 M2 v p p' A B H1 H2 Cp (i & x & -> & Fal).
  assert (N1 : C_Proposition <> C_Box) by discriminate. assert (N2 : C_Falsity <> C_Box) by discriminate.
  destruct (lies_to_object points M1 v _ _ A N1 ltac:(rewrite Cp; discriminate) H1) as (fs & -> & _ & Ms).
  destruct (lies_of_object points M2 _ fs p' B N1 H2) as (gs' & -> & _ & Ms').
  inversion Ms as [|f v w fs0 gs0 B1 C1 Hv Hn]; subst. inversion Hn; subst.
  inversion Ms' as [|f' v' w' fs0' gs0' B1' C1' Hv' Hn']; subst. inversion Hn'; subst.
  assert (Cv : copying v = CopyOk).
  { change (match copying v with CopyOk => CopyOk | CopyEmptyBox => CopyEmptyBox | CopyMoved => CopyMoved end = CopyOk) in Cp.
    destruct (copying v); [reflexivity | discriminate Cp | discriminate Cp]. }
  destruct (lies_to_alternative points M1 v i x B1 ltac:(rewrite Cv; discriminate) Hv) as (u & -> & Hu).
  destruct (lies_of_alternative points M2 i u w' B1' Hv') as (x' & -> & Hu').
  exists i, x'. split; [reflexivity|]. intros y Ey. rewrite (falsity_shown i y Ey). rewrite (Fal y Ey), (falsity_shown i y Ey) in Hu.
  change (copying (VAlt i u)) with (copying u) in Cv.
  destruct (lies_to_object points M1 u _ _ B1 N2 ltac:(rewrite Cv; discriminate) Hu) as (us & -> & _ & Mu).
  inversion Mu; subst. destruct (lies_of_object points M2 _ [] x' B1' N2 Hu') as (gs & -> & _ & Mu').
  inversion Mu'; subst. reflexivity.
Qed.
Lemma declared_again : forall M1 M2 c fs gs gs' A B, members (lies points M1) fs gs A -> members (lies points M2) fs gs' B ->
  copying_fields fs = CopyOk -> declared c gs -> declared c gs'.
Proof.
  intros M1 M2 c fs gs gs' A B H1 H2 Cp (Nd & Acc & Ctx).
  assert (Forms : Forall2 (fun g g' => fst g' = fst g /\ same_form (snd g) (snd g') /\ (proposition (snd g) -> proposition (snd g'))) gs gs').
  { clear Nd Acc Ctx. revert gs' B H2. induction H1 as [|f v w fs gs B1 C1 Hv H1 IH]; intros gs' B H2; inversion H2; subst; [constructor|].
    cbn [copying_fields] in Cp. destruct (copying v) eqn:Cv; try discriminate Cp.
    constructor; [|eapply IH; eassumption]. split; [reflexivity|]. split; [eapply lies_again; eassumption|].
    cbn [snd]. eapply proposition_again; eassumption. }
  split; [|split].
  - rewrite <- (members_names _ _ _ _ H2), (members_names _ _ _ _ H1). exact Nd.
  - intros Ec. destruct (Acc Ec) as (p & r & b & -> & Pr). unfold acceptance_members in *.
    inversion Forms as [|? [f1 w1] ? ? [N1 [_ S1]] F1]; subst. inversion F1 as [|? [f2 w2] ? ? [N2 [S2 _]] F2]; subst.
    inversion F2 as [|? [f3 w3] ? ? [N3 [S3 _]] F3]; subst. inversion F3; subst. cbn [fst snd same_form] in *. subst.
    change (w3 = VBool b) in S3. subst w3. exists w1, r, b. split; [reflexivity | exact (S1 Pr)].
  - intros Ec. destruct (Ctx Ec) as (ds & r & ->).
    inversion Forms as [|? [f1 w1] ? ? [N1 [S1 _]] F1]; subst. inversion F1 as [|? [f2 w2] ? ? [N2 [S2 _]] F2]; subst.
    inversion F2; subst. cbn [fst snd same_form] in *. subst. destruct S1 as [ds' ->]. exists ds', r. reflexivity.
Qed.

(* The needs and the end of the copy of a Box and of a table of integers. *)
Lemma box_copying : forall x, is_object x -> copying (box x) = copying x.
Proof.
  intros x O. destruct x; try contradiction O.
  change (match copying (VObj c fields) with CopyOk => CopyOk | r => r end = copying (VObj c fields)).
  destruct (copying (VObj c fields)); reflexivity.
Qed.
Lemma box_needs : forall x, copying x <> CopyMoved -> copy_needs (box x) = Object (object_type x) :: copy_needs x.
Proof.
  intros x C. unfold copy_needs.
  change (copy_demands (box x)) with (and_then (and_then ([Object (object_type x)], true) (copy_demands x)) ([], true)).
  unfold and_then. cbn [fst snd app]. rewrite (demands_whole x C). destruct (whole (copying x)); cbn [fst snd app]; [rewrite app_nil_r|]; reflexivity.
Qed.
Lemma table_needs : forall o k z rs, Forall (fun r => integral k (fst r) /\ integral z (snd r)) rs ->
  copy_demands (VMap o k z rs) = (List.repeat (Row k z) (List.length rs), true).
Proof.
  intros o k z rs H. cbn [copy_demands].
  induction H as [|[a b] rs [((ka & na & Ea) & _) ((kb & nb & Eb) & _)] _ IH]; [reflexivity|].
  cbn [fst snd] in Ea, Eb. subst a b. cbn [List.length List.repeat]. rewrite IH. reflexivity.
Qed.
Lemma table_copying : forall o k z rs, Forall (fun r => integral k (fst r) /\ integral z (snd r)) rs ->
  copying (VMap o k z rs) = CopyOk.
Proof.
  intros o k z rs H. cbn [copying].
  induction H as [|[a b] rs [((ka & na & Ea) & _) ((kb & nb & Eb) & _)] _ IH]; [reflexivity|].
  cbn [fst snd] in Ea, Eb. subst a b. exact IH.
Qed.
Lemma lies_proper : forall M v w A, lies points M v w A -> copying v <> CopyMoved -> proper w = true.
Proof.
  intros M v w A L C. destruct L as [w H|v H| | | | | | | | | | | | | |]; try reflexivity; [contradiction C; reflexivity|].
  destruct v; try contradiction H; try reflexivity. contradiction C; reflexivity.
Qed.

Section Whole.
Variable M : heap.
(* The cells A lie in h as in M. *)
Definition there (h : hstore) (A : list nat) : Prop :=
  forall a, In a A -> lookup a (memory (blocks h)) = lookup a M /\ a < next (blocks h).
Lemma there_part : forall h A B, there h A -> incl B A -> there h B.
Proof. intros h A B H I0 a Ia. exact (H a (I0 a Ia)). Qed.
Lemma there_enlarged : forall n h h1 A, enlarged n h h1 -> there h A -> there h1 A.
Proof.
  intros n h h1 A En H a Ia. destruct (H a Ia) as [L Lt]. split; [rewrite (enlarged_keeps _ _ _ _ En Lt); exact L|].
  destruct En as [Nx _]. lia.
Qed.
Definition copied (v w : value) (A : list nat) : Prop := copying v <> CopyMoved -> plain_tables v ->
  forall h, numbered h -> there h A ->
  does (kclone w) h (cloning h (copy_needs v) (copying v) (List.length A) (fun N w' B => lies points N v w' B)).
Lemma elements_copied : forall vs ws A, elements (fun v w A => lies points M v w A /\ copied v w A) vs ws A ->
  copying_all vs <> CopyMoved -> plain_elements vs -> forall h, numbered h -> there h A ->
  does (clone_elements ws) h
    (cloning h (fst (demands_all vs)) (copying_all vs) (List.length A) (fun N xs B => elements (lies points N) vs xs B)).
Proof.
  intros vs ws A H. induction H as [|v w vs ws B C [L Hv] H IH]; intros Cp Pl h Nu Th.
  - apply clone_same. constructor.
  - destruct Pl as [Pv Pl]. cbn [copying_all] in Cp |- *.
    assert (Cv : copying v <> CopyMoved) by (intros E0; rewrite E0 in Cp; apply Cp; reflexivity).
    change (demands_all (v :: vs)) with (and_then (copy_demands v) (demands_all vs)). rewrite (needs_then v _ Cv), length_app.
    apply (clone_then _ _ v (kclone w) (clone_elements ws) (fun x xs => x :: xs) h (copy_needs v) (copying v) (List.length B)
      (fst (demands_all vs)) (copying_all vs) (List.length C) (fun N xs D => elements (lies points N) vs xs D) _ Nu Cv).
    + exact (Hv Cv Pv h Nu (there_part _ _ _ Th (incl_appl _ (incl_refl _)))).
    + intros Eq h1 En Nu1. rewrite Eq in Cp. apply (IH Cp Pl h1 Nu1).
      exact (there_enlarged _ _ _ _ En (there_part _ _ _ Th (incl_appr _ (incl_refl _)))).
    + intros N x xs L1 L2. constructor; assumption.
Qed.
Lemma members_copied : forall fs gs A, members (fun v w A => lies points M v w A /\ copied v w A) fs gs A ->
  copying_fields fs <> CopyMoved -> plain_members fs -> forall h, numbered h -> there h A ->
  does (clone_members gs) h
    (cloning h (fst (demands_fields fs)) (copying_fields fs) (List.length A) (fun N xs B => members (lies points N) fs xs B)).
Proof.
  intros fs gs A H. induction H as [|f v w fs gs B C [L Hv] H IH]; intros Cp Pl h Nu Th.
  - apply clone_same. constructor.
  - destruct Pl as [Pv Pl]. cbn [copying_fields] in Cp |- *.
    assert (Cv : copying v <> CopyMoved) by (intros E0; rewrite E0 in Cp; apply Cp; reflexivity).
    change (demands_fields ((f, v) :: fs)) with (and_then (copy_demands v) (demands_fields fs)). rewrite (needs_then v _ Cv), length_app.
    apply (clone_then _ _ v (kclone w) (clone_members gs) (fun x xs => (f, x) :: xs) h (copy_needs v) (copying v) (List.length B)
      (fst (demands_fields fs)) (copying_fields fs) (List.length C) (fun N xs D => members (lies points N) fs xs D) _ Nu Cv).
    + exact (Hv Cv Pv h Nu (there_part _ _ _ Th (incl_appl _ (incl_refl _)))).
    + intros Eq h1 En Nu1. rewrite Eq in Cp. apply (IH Cp Pl h1 Nu1).
      exact (there_enlarged _ _ _ _ En (there_part _ _ _ Th (incl_appr _ (incl_refl _)))).
    + intros N x xs L1 L2. constructor; assumption.
Qed.
Theorem lies_copied : forall v w A, lies points M v w A -> copied v w A.
Proof.
  apply (lies_nested points M copied); unfold copied.
  - intros w _ C. contradiction C; reflexivity.
  - intros v H C _ h Nu Th. destruct v as [k z|e z|s|c fs|t xs|t o|t e g x|x|i x|o|o|o k z rs|p|p|p i n|p i|c|xs| | |k]; try contradiction H;
      try (apply clone_same; exact (LPlain points _ _ H)).
    + change (kclone (VStr s)) with (acquire true [Text (String.length s)] ;; done (VStr s)).
      apply clone_asked. intros h1 _. apply clone_same. exact (LPlain points _ (VStr s) I).
    + contradiction C; reflexivity.
  - intros _ _ h Nu Th. change (kclone empty_box) with (r <- call true of_any 11%positive [HVal empty_box] ; read r).
    apply clone_called; [reflexivity|]. apply box_copied_empty.
  - intros x y a g B O L [Lx Hx] C Pl h Nu Th.
    rewrite (box_copying x O) in C |- *. rewrite (box_needs x C). cbn [List.length].
    change (kclone (box_at a)) with (r <- call true of_any 11%positive [HVal (box_at a)] ; read r).
    apply clone_called; [reflexivity|]. destruct (Th a (or_introl eq_refl)) as [La _]. rewrite L in La.
    apply (box_copied of_any h a g x y (copying x) (List.length B) Nu O La).
    + exact (lies_proper M x y B Lx C).
    + exact (proj1 (lies_object points M x y B O Lx)).
    + intros h1 Bl. apply (Hx C (proj1 Pl) h1).
      * unfold numbered. rewrite Bl. exact (numbered_placed vacant h Nu).
      * intros b Ib. destruct (Th b (or_intror Ib)) as [Lb Lt]. rewrite Bl. cbn [placed blocks memory next].
        split; [rewrite lookup_cons_ne by lia; exact Lb | lia].
  - intros c fs gs A Ne D H C Pl h Nu Th. rewrite (clone_object c gs Ne).
    apply (clone_wrapped _ _ (clone_members gs) (VObj c) h (copy_needs (VObj c fs)) (copying (VObj c fs)) (List.length A) _ _
      (members_copied fs gs A H C Pl h Nu Th)).
    intros Ok N xs B G. apply (LObject points N c fs xs B Ne); [|exact G].
    apply (declared_again M N c fs gs xs A B); [|exact G | exact Ok | exact D].
    revert H. apply members_mono. intros v w B0 _ [Lv _]. exact Lv.
  - intros t vs ws A H C Pl h Nu Th.
    change (kclone (VVec t ws)) with (acquire true [Elements t (List.length ws)] ;; xs <- clone_elements ws ; done (VVec t xs)).
    rewrite <- (elements_length _ _ _ _ H). change (copy_needs (VVec t vs)) with (Elements t (List.length vs) :: fst (demands_all vs)).
    apply clone_asked. intros h1 Bl.
    apply (clone_wrapped _ _ (clone_elements ws) (VVec t) h1 (fst (demands_all vs)) (copying (VVec t vs)) (List.length A)
      (fun N xs B => elements (lies points N) vs xs B)).
    + apply (elements_copied vs ws A H C Pl h1); [exact (numbered_blocks _ _ Bl Nu)|].
      intros a Ia. rewrite Bl. exact (Th a Ia).
    + intros _ N xs B G. exact (LVector points N t vs xs B G).
  - intros t _ _ h Nu Th. apply clone_same. apply LNone.
  - intros t v w A [_ H] C Pl h Nu Th. apply (clone_wrapped _ _ (kclone w) (fun x => VOpt t (Some x)) h _ _ _ _ _ (H C Pl h Nu Th)).
    intros _ N x B G. exact (LSome points N t v x B G).
  - intros t e b v w A [_ H] C Pl h Nu Th. apply (clone_wrapped _ _ (kclone w) (VExp t e b) h _ _ _ _ _ (H C Pl h Nu Th)).
    intros _ N x B G. exact (LExpected points N t e b v x B G).
  - intros v w A [_ H] C Pl h Nu Th. apply (clone_wrapped _ _ (kclone w) VUnexpected h _ _ _ _ _ (H C Pl h Nu Th)).
    intros _ N x B G. exact (LUnexpected points N v x B G).
  - intros i v w A [_ H] C Pl h Nu Th. apply (clone_wrapped _ _ (kclone w) (VAlt i) h _ _ _ _ _ (H C Pl h Nu Th)).
    intros _ N x B G. exact (LAlternative points N i v x B G).
  - intros o k z rs t B N Hk Av Dp H C (Kn & Zn & In) h Nu Th.
    assert (H' : entries_of (lies points M) rs (rows t) B) by (revert H; apply entries_mono; intros v w B0 _ [Lv _]; exact Lv).
    destruct (integral_same M k z rs (rows t) B In H') as [Er ->]. rewrite app_nil_r. rewrite <- Er in *. rewrite (table_copying o k z _ In).
    unfold copy_needs. rewrite (table_needs o k z _ In). cbn [fst]. rewrite app_nil_r in Th.
    apply table_copied; try assumption. revert N. apply nodes_in_frame. intros c Ic. apply Th.
    exact (Permutation_in _ (Permutation_sym (preorder_cells t)) Ic).
  - intros p q H _ _ h _ _. apply clone_same. exact (LPointer points _ p q H).
  - intros p q H _ _ h _ _. apply clone_same. exact (LReference points _ p q H).
  - intros p q i n H _ _ h _ _. apply clone_same. exact (LSpan points _ p q i n H).
  - intros p q i H _ _ h _ _. apply clone_same. exact (LIterator points _ p q i H).
Qed.
End Whole.
End Clones.

Lemma there_here : forall points h v w A, lies points (memory (blocks h)) v w A -> numbered h -> there (memory (blocks h)) h A.
Proof.
  intros points h v w A L Nu a Ia. split; [reflexivity|]. destruct (lies_owned points _ _ _ _ L a Ia) as [c Lc]. exact (proj2 Nu a c Lc).
Qed.
Theorem clone_goal_holds : clone_goal.
Proof.
  intros points E h v w A S Nu C Pl. apply stands_lies in S.
  eapply twp_mono; [exact (lies_copied points E (memory (blocks h)) v w A S C Pl h Nu (there_here _ _ _ _ _ S Nu))|].
  intros ns h' x (Ns & R & Cl & Op & H). split; [exact Ns|]. split; [exact R|]. split; [exact Cl|]. split; [exact Op|].
  destruct x as [w'|e]; destruct (serve E (operation h) (asked h) (copy_needs v)); try exact H.
  destruct H as (Ok & Q & En & G). split; [exact Ok|]. split; [exact Q|]. split; [exact En | exact (lies_stands _ _ _ _ _ G)].
Qed.

(* ------------------------------------------------------------------------ *)
(* The copy at the client's clock. *)
Definition stores_members := fix fields (fs : list (sym * value)) := match fs with
  | [] => false | (_, v) :: fs => stores v || fields fs end.
Definition owning_members := fix fields (fs : list (sym * value)) := match fs with
  | [] => false | (_, v) :: fs => owns_storage v || fields fs end.
Definition duplicable_members := fix fields (fs : list (sym * value)) := match fs with
  | [] => CopyOk
  | (_, v) :: fs => match duplicable v with CopyOk => fields fs | r => r end end.
(* The two machines agree on which copies are an operation of the library, and
   an object whose copy is none owns no cell. *)
Definition asked_alike (v w : value) (A : list nat) : Prop := copying v <> CopyMoved ->
  stores w = NativeUnrBufferContracts.copy_asks v /\
  (NativeUnrBufferContracts.copy_asks v = false -> A = [] /\ duplicable w = CopyOk).
Lemma members_asked : forall fs gs A, members asked_alike fs gs A -> copying_fields fs <> CopyMoved ->
  let asks := match copying_fields fs with CopyOk => owning_members fs | CopyEmptyBox => true | CopyMoved => false end in
  stores_members gs = asks /\ (asks = false -> A = [] /\ duplicable_members gs = CopyOk).
Proof.
  intros fs gs A H. induction H as [|f v w fs gs B C Hv H IH]; intros Cp; [split; [reflexivity | intros _; split; reflexivity]|].
  cbn [copying_fields stores_members owning_members duplicable_members] in *.
  assert (Cv : copying v <> CopyMoved) by (intros E0; rewrite E0 in Cp; apply Cp; reflexivity).
  destruct (Hv Cv) as [Sv Uv]. unfold NativeUnrBufferContracts.copy_asks in Sv, Uv. rewrite Sv.
  destruct (copying v) eqn:Ev; [|split; [reflexivity | discriminate] | contradiction Cv; reflexivity].
  destruct (IH Cp) as [Ss Us]. cbv zeta in Ss, Us |- *. rewrite Ss.
  destruct (copying_fields fs) eqn:Efs; [| | contradiction Cp; reflexivity].
  - split; [reflexivity|]. intros F. apply orb_false_iff in F. destruct F as [F1 F2]. destruct (Uv F1) as [-> ->]. exact (Us F2).
  - split; [apply orb_true_r | discriminate].
Qed.
Theorem lies_asked : forall points M v w A, lies points M v w A -> asked_alike v w A.
Proof.
  intros points M. apply (lies_nested points M asked_alike).
  - intros w _ C. contradiction C; reflexivity.
  - intros v H C. destruct v as [k z|e z|s|c fs|t xs|t o|t e g x|x|i x|o|o|o k z rs|[p|]|p|p i n|p i|c|xs| | |k]; try contradiction H;
      try (split; [reflexivity | intros _; split; reflexivity]).
    contradiction C; reflexivity.
  - intros _. split; [reflexivity | discriminate].
  - intros x y a g B O _ [L _] C.
    assert (As : NativeUnrBufferContracts.copy_asks (box x) = true).
    { unfold NativeUnrBufferContracts.copy_asks. destruct (copying (box x)); [reflexivity | reflexivity | contradiction C; reflexivity]. }
    rewrite As. split; [reflexivity | discriminate].
  - intros c fs gs A _ _ H C. apply (members_asked fs gs A); [|exact C].
    revert H. apply members_mono. intros v w B _ [_ H]. exact H.
  - intros t vs ws A H C. destruct H as [|v w vs ws B C0 Hv H]; [split; [reflexivity | intros _; split; reflexivity]|].
    assert (As : NativeUnrBufferContracts.copy_asks (VVec t (v :: vs)) = true).
    { unfold NativeUnrBufferContracts.copy_asks. destruct (copying (VVec t (v :: vs))); [reflexivity | reflexivity | contradiction C; reflexivity]. }
    rewrite As. split; [reflexivity | discriminate].
  - intros t _. split; [reflexivity | intros _; split; reflexivity].
  - intros t v w A [_ H] C. exact (H C).
  - intros t e b v w A [_ H] C. exact (H C).
  - intros v w A [_ H] C. exact (H C).
  - intros i v w A [_ H] C. exact (H C).
  - intros o k z rs t B _ _ _ _ H C. destruct t as [|l a kk v n r].
    + cbn [rows] in H. inversion H; subst. split; [reflexivity | intros _; split; reflexivity].
    + destruct rs as [|r0 rs]; [apply entries_length in H; cbn [rows List.length] in H; rewrite length_app in H; cbn in H; lia|].
      assert (As : NativeUnrBufferContracts.copy_asks (VMap o k z (r0 :: rs)) = true).
      { unfold NativeUnrBufferContracts.copy_asks. destruct (copying (VMap o k z (r0 :: rs))); [reflexivity | reflexivity | contradiction C; reflexivity]. }
      rewrite As. split; [reflexivity | discriminate].
  - intros p q _ _. split; [reflexivity | intros _; split; reflexivity].
  - intros p q _ _. split; [reflexivity | intros _; split; reflexivity].
  - intros p q i n _ _. split; [reflexivity | intros _; split; reflexivity].
  - intros p q i _ _. split; [reflexivity | intros _; split; reflexivity].
Qed.
(* The copy of an object that was read, at the client's clock. *)
Theorem copy_does : forall points (E : platform) h v w A, let c := next (client h) in
  lies points (memory (blocks h)) v w A -> numbered h -> copying v <> CopyMoved -> plain_tables v ->
  twp E kernel_special (kcopy false w) h (fun ns h' x =>
    ns = spelled E c v /\ rested h h' /\ next (client h') = NativeUnrBufferContracts.copy_clock c v /\
    exists w', x = gives E c v w' /\
      match x with
      | Normal _ => enlarged (List.length A) h h' /\ lies points (memory (blocks h')) v w' (seq (next (blocks h)) (List.length A))
      | Thrown _ => restored h h'
      end).
Proof.
  intros points E h v w A c S Nu C Pl. destruct (lies_asked _ _ _ _ _ S C) as [St Un].
  unfold spelled, gives, NativeUnrBufferContracts.copy_gives, NativeUnrBufferContracts.copy_clock.
  unfold kcopy, copy. rewrite St. destruct (NativeUnrBufferContracts.copy_asks v) eqn:As.
  - intros k K. apply reach_open.
    apply (reach_twp E kernel_special _ (kclone w) (started h) _ k K _
      (lies_copied points E (memory (blocks h)) v w A S C Pl (started h) Nu (there_here points h v w A S Nu))).
    intros ns h' x (Ns & R & Cl & Op & H). cbn [started operation asked client next] in Ns, Cl, Op, H. fold c in Ns, Cl, Op, H.
    apply reach_here. exists h', x. split; [reflexivity|]. rewrite app_nil_r, Ns. split; [reflexivity|]. split; [exact R|].
    split; [exact Cl|]. destruct (serve E c 0 (copy_needs v)) as [e'|].
    + destruct x as [w'|e]; [contradiction H|]. destruct H as [-> Rst]. exists w. split; [reflexivity | exact Rst].
    + destruct x as [w'|e].
      * destruct H as (Ok & _ & En & G). exists w'. rewrite Ok. split; [reflexivity|]. split; [exact En | exact G].
      * destruct H as (Ok & -> & Rst). exists w. rewrite Ok. split; [reflexivity | exact Rst].
  - destruct (Un eq_refl) as [-> Du]. rewrite Du. apply twp_done. split; [reflexivity|]. split; [apply rested_refl|].
    split; [reflexivity|]. exists w. split; [reflexivity|]. split; [apply enlarged_refl; reflexivity | exact S].
Qed.
Theorem copy_goal_holds : copy_goal.
Proof.
  intros points E h l v w A c F S Nu C Pl. apply stands_lies in S. intros k K. unfold sequel, load.
  eapply reach_load; [exact F | exact (lies_proper points _ v w A S C)|].
  apply (reach_twp E kernel_special _ (kcopy false w) h _ k K _ (copy_does points E h v w A S Nu C Pl)).
  intros ns h' x (Ns & R & Cl & w' & X & H). apply reach_here. exists h', x. split; [reflexivity|]. rewrite app_nil_r, Ns.
  split; [reflexivity|]. split; [exact R|]. split; [exact Cl|]. exists w'. split; [exact X|].
  destruct x; [split; [exact (proj1 H) | exact (lies_stands _ _ _ _ _ (proj2 H))] | exact H].
Qed.
