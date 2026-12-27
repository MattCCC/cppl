(* Move assignment, and the assignment of a new object (`give_goal`,
   `settle_goal`, `self_goal`).

   The induction is on the object that is moved. What the target holds need not
   be known part by part: a part of an object that was moved from was moved
   from too (`here_object`, `here_some` and their like), and all that the
   assignment does with it is to assign to it or to end it, which gives back
   the cells it owns (`handed_does`, `replaced_does`).

   Three texts are run: the move assignments of Acceptance and Context
   (`accepted_given`, `context_given`), which assign their members and then put
   the source in its empty state, and the one of OrderedTable (`table_given`),
   which assigns the root. Each compares `this` with the address of the source
   first; two objects that are not in each other have different addresses
   (`distinct_spots`). *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLogic NativeKernelOrderedTable NativeKernelOrderedTableCopy
  NativeKernelProjectionApart NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require NativeCxxOperands NativeKernelCells.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableSource NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues
  NativeUnrSpecialStores NativeUnrSpecialEnd NativeUnrSpecialCode NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.
Local Abbreviation path := NativeCxxValue.path.

(* ------------------------------------------------------------------------ *)
(* The address of an object. *)
Lemma same_place_is : forall p q, same_place p q =
  Nat.eqb (root p) (root q) && (fix go (a b : list step) := match a, b with
     | [], [] => true | x :: a, y :: b => NativeCxxOperands.step_same x y && go a b | _, _ => false end) (path p) (path q).
Proof. reflexivity. Qed.
Lemma beside_differs : forall p q, beside p q -> same_place p q = false.
Proof.
  intros p q B. rewrite same_place_is. destruct (Nat.eqb_spec (root p) (root q)) as [E|_]; [|reflexivity]. cbn [andb].
  destruct B as [B|B]; [contradiction|]. revert B. generalize (path p) (path q). clear.
  induction l as [|x a IH]; intros [|y b] D; try discriminate D; try reflexivity. cbn [divergent] in D.
  destruct (NativeCxxOperands.step_same x y); [exact (IH b D) | reflexivity].
Qed.
Lemma distinct_spots : forall h l m v w, settled_at h l v -> settled_at h m w -> distinct l m -> same_spot l m = false.
Proof.
  intros h l m v w (_ & Sl & _) (_ & Sm & _) D.
  destruct l as [p|p|p|l]; try discriminate Sl; destruct m as [q|q|q|m]; try discriminate Sm; try reflexivity;
    (destruct D as [D|D]; [contradiction D; reflexivity | exact (beside_differs p q D)]).
Qed.
Lemma same_spot_refl : forall h l v, settled_at h l v -> same_spot l l = true.
Proof.
  intros h l v (_ & S & _). destruct l as [p|p|p|l]; try discriminate S; exact (NativeKernelCells.same_place_refl p).
Qed.
Lemma distinct_member : forall l m f g, distinct l m -> distinct (member_spot l f) (member_spot m g).
Proof. intros l m f g D. rewrite !member_part. apply distinct_part. exact D. Qed.
Lemma aside_member : forall l f X, aside l X -> aside (member_spot l f) X.
Proof. intros l f X A. rewrite member_part, aside_part. exact A. Qed.

(* ------------------------------------------------------------------------ *)
(* What the target of an assignment holds, by its form here. *)
Section Here.
Variable points : place -> place -> Prop.
Variable M : heap.
Local Abbreviation here := (lies points M).
Lemma here_object : forall o c gs B, c <> C_Box -> here o (VObj c gs) B -> declared c gs /\ exists fs, members here fs gs B.
Proof.
  intros o c gs B Ne L. inversion L as [w H| v H| |x y a g B0 O L0 H|c0 fs0 gs0 A0 Ne0 D H| | | | | | | | | | |]; subst;
    try contradiction H; try (contradiction Ne; reflexivity).
  - apply (hollow_object _ _ Ne) in H. destruct H as [D H]. split; [exact D|]. exists (map (fun g => (fst g, VMoved)) gs).
    clear D L Ne. induction H as [|[g w] gs Hw _ IH]; [constructor|]. exact (MMore _ g VMoved w _ gs [] [] (LMoved points M w Hw) IH).
  - split; [exact D|]. exists fs0. exact H.
Qed.
Lemma here_some : forall o t x B, here o (VOpt t (Some x)) B -> exists u, here u x B.
Proof.
  intros o t x B L. inversion L as [w H| v H| | | | | |t0 v w A0 H| | | | | | | |]; subst; try contradiction H.
  - exists VMoved. exact (LMoved points M x H).
  - exists v. exact H.
Qed.
Lemma here_expected : forall o t e b x B, here o (VExp t e b x) B -> exists u, here u x B.
Proof.
  intros o t e b x B L. inversion L as [w H| v H| | | | | | |t0 e0 b0 v w A0 H| | | | | | |]; subst; try contradiction H.
  - exists VMoved. exact (LMoved points M x H).
  - exists v. exact H.
Qed.
Lemma here_alternative : forall o i x B, here o (VAlt i x) B -> exists u, here u x B.
Proof.
  intros o i x B L. inversion L as [w H| v H| | | | | | | | |i0 v w A0 H| | | | |]; subst; try contradiction H.
  - exists VMoved. exact (LMoved points M x H).
  - exists v. exact H.
Qed.
Lemma here_box : forall E enter o gs B, here o (VObj C_Box gs) B -> exists p, gs = [(F_own, VUniq p)] /\ ended E enter M (VUniq p) B.
Proof.
  intros E enter o gs B L. inversion L as [w H| v H| |x y a g B0 O L0 H|c0 fs0 gs0 A0 Ne0 D H| | | | | | | | | | |]; subst.
  - change (gs = [(F_own, VUniq None)]) in H. subst gs. exists None. split; [reflexivity|]. apply simple_ended. exact I.
  - contradiction H.
  - exists None. split; [reflexivity|]. apply simple_ended. exact I.
  - eexists. split; [reflexivity|]. destruct (lies_object points M x y B0 O H) as [_ (c & fs & ->)].
    exact (owner_ended E enter M a g c fs B0 L0 (lies_ended E enter points M x _ B0 H)).
  - contradiction Ne0. reflexivity.
Qed.
Lemma here_table : forall E enter o a k z rs B, here o (VMap a k z rs) B ->
  exists p, VMap a k z rs = planted a k z (VUniq p) /\ ended E enter M (VUniq p) B.
Proof.
  intros E enter o a k z rs B L. inversion L as [w H| v H| | | | | | | | | |a0 k0 z0 rs0 t B0 N Hk Av Dp H| | | |]; subst.
  - change (VMap a k z rs = planted a k z (VUniq None)) in H. exists None. split; [exact H|]. apply simple_ended. exact I.
  - contradiction H.
  - destruct (owner_planted t) as [p Ow]. exists p. rewrite <- Ow. split; [reflexivity|]. apply (tree_ended E enter M t None rs0 B0 N).
    revert H. apply entries_mono. intros v w C _ H. exact (lies_ended E enter points M v w C H).
Qed.
Definition with_parts (w : value) : bool :=
  match w with VObj _ _ | VVec _ _ | VOpt _ _ | VExp _ _ _ _ | VUnexpected _ | VAlt _ _ | VUniq _ | VMap _ _ _ _ => true | _ => false end.
Lemma here_simple : forall o w B, here o w B -> with_parts w = false -> B = [].
Proof. intros o w B L S. destruct L; try reflexivity; discriminate S. Qed.
End Here.
(* What is converted to an integer, a pointer or a place holds one. *)
Lemma coerce_scalar : forall n t w v, is_scalar w = true -> coerce kernel_layout (Datatypes.S n) t w = Some v ->
  match t with RClass _ | RPair _ _ | RVec _ => False | ROpt _ | RExp _ _ => is_scalar v = false | _ => True end.
Proof.
  intros n t w v S C. destruct t; try exact I; destruct w; try discriminate S; cbn [coerce has_type] in C; try discriminate C;
    match type of C with option_map _ ?x = _ => destruct x; [|discriminate C] end; injection C as <-; reflexivity.
Qed.
Lemma adapt_parts : forall o w, with_parts o = true -> is_scalar w = true -> adapt kernel_layout o w =
  match o with
  | VObj c _ => coerce kernel_layout conversion_depth (if Pos.eqb c s_pair then RPair RAny RAny else RClass c) w
  | VVec t _ => coerce kernel_layout conversion_depth (RVec t) w
  | VOpt t _ => coerce kernel_layout conversion_depth (ROpt t) w
  | VExp t e _ _ => coerce kernel_layout conversion_depth (RExp t e) w
  | _ => None end.
Proof.
  intros o w P S. destruct o as [k z|e z|s|c fs|t xs|t o|t e g x|x|i x|o|o|o k z rs|p|p|p i n|p i|c|xs| | |k]; try discriminate P;
    try reflexivity; destruct w; try discriminate S; reflexivity.
Qed.
(* Rewritten, not computed: neither `congruence` nor the kernel ends on the unfolded conversion. *)
Lemma depth_is : conversion_depth = Datatypes.S 11.
Proof. reflexivity. Qed.
Lemma converted_simple : forall o w, is_scalar w = true -> adapt kernel_layout o w = Some w -> with_parts o = false.
Proof.
  intros o w S Ad. destruct (with_parts o) eqn:P; [exfalso|reflexivity]. rewrite (adapt_parts o w P S), depth_is in Ad.
  destruct o as [k z|e z|s|c fs|t xs|t o|t e g x|x|i x|o|o|o k z rs|p|p|p i n|p i|c|xs| | |k]; try discriminate P; try discriminate Ad.
  - destruct (Pos.eqb c s_pair); exact (coerce_scalar 11 _ _ _ S Ad).
  - exact (coerce_scalar 11 _ _ _ S Ad).
  - pose proof (coerce_scalar 11 _ _ _ S Ad) as N. cbv beta iota in N. rewrite S in N. discriminate N.
  - pose proof (coerce_scalar 11 _ _ _ S Ad) as N. cbv beta iota in N. rewrite S in N. discriminate N.
Qed.
Lemma simple_fits : forall o u, with_parts o = false -> fits o u.
Proof. intros o u S. destruct o; try exact I. discriminate S. Qed.

(* ------------------------------------------------------------------------ *)
(* An old value that ends when the new one is in its place, and before. *)
Section Gives.
Variable E : platform.
Local Abbreviation does := (twp E kernel_special).
Definition handed (l m : spot) (w : value) : tprog unit := (x <- ktake m w ; o <- peek l ; store true l x ;; delete o).
Definition replaced (l m : spot) (o w : value) : tprog unit := (delete o ;; x <- ktake m w ; store true l x).
Section Ends.
Variables (h : hstore) (l m : spot) (wo w : value) (B : list nat).
Hypothesis Tk : takes E w.
Hypothesis Ft : fits wo w.
Hypothesis En : ended E kernel_special (memory (blocks h)) wo B.
Hypothesis Nd : NoDup B.
Hypothesis Nu : numbered h.
Hypothesis Sl : settled_at h l wo.
Hypothesis Sm : settled_at h m w.
Hypothesis D : distinct l m.
Hypothesis Al : aside l B.
Hypothesis Am : aside m B.
Let V := proj2 (proj2 (proj2 Sl)) : version (spot_place l) = None.
Let W := proj2 (proj2 (proj2 Sm)) : version (spot_place m) = None.
Theorem handed_does : does (handed l m w) h (fun ns h' x => ns = [] /\ x = Normal tt /\ exchanged l w m (left_by w) B h h').
Proof.
  unfold handed. eapply twp_sequel; [exact (Tk h m Sm)|]. intros ns h1 x (-> & -> & L1).
  pose proof (leaves_other h m l _ _ h1 L1 W (distinct_sym _ _ D) Sl) as Sl1.
  eapply twp_look; [exact Sl1|]. eapply twp_stored; [exact Sl1 | exact Ft |]. intros h2 P2.
  intros k K. unfold delete. apply reach_inner. apply En.
  - intros a I0. rewrite (putting_cells _ _ _ _ _ _ _ P2 V Al I0). exact (leaves_cells _ _ _ _ _ _ L1 W Am I0).
  - exact Nd.
  - exact (numbered_putting _ _ _ _ _ P2 V (leaves_numbered _ _ _ _ L1 W Nu)).
  - apply reach_here. exists (without B h2), (Normal tt). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    destruct L1 as (n & j & a & P1 & ->). rewrite putting_later in P2.
    destruct (putting 1 l w a) as [a2|] eqn:P; [|discriminate]. injection P2 as <-.
    exists n, 1, j, a, a2. split; [exact P1|]. split; [exact P | reflexivity].
Qed.
Theorem replaced_does : does (replaced l m wo w) h (fun ns h' x => ns = [] /\ x = Normal tt /\ exchanged l w m (left_by w) B h h').
Proof.
  unfold replaced. intros k K. unfold sequel at 1, delete. apply reach_inner. apply En; [intros a _; reflexivity | exact Nd | exact Nu|].
  revert k K. change (does (x <- ktake m w ; store true l x) (without B h)
    (fun ns h' x => ns = [] /\ x = Normal tt /\ exchanged l w m (left_by w) B h h')).
  eapply twp_sequel; [exact (Tk _ m (settled_without _ _ _ _ Am Sm))|]. intros ns h1 x (-> & -> & L1).
  pose proof (leaves_other _ m l _ _ h1 L1 W (distinct_sym _ _ D) (settled_without _ _ _ _ Al Sl)) as Sl1.
  intros k K. unfold store. eapply reach_put; [exact Sl1 | exact Ft |]. intros h2 P2 _.
  apply reach_here. exists h2, (Normal tt). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  destruct L1 as (n & j & a & P1 & ->). rewrite (putting_without _ _ _ _ _ Am) in P1.
  destruct (putting n m (left_by w) h) as [a1|] eqn:P; [|discriminate]. injection P1 as <-.
  rewrite putting_later, (putting_without _ _ _ _ _ Al) in P2.
  destruct (putting 1 l w a1) as [a2|] eqn:Q; [|discriminate]. injection P2 as <-.
  exists n, 1, j, a1, a2. split; [exact P|]. split; [exact Q | reflexivity].
Qed.
End Ends.

(* What `give` runs, by the forms of the two objects. *)
Lemma give_shared : forall l m o w, kgive l (VShared o) m (VShared w) = (_ <- peek m ; handed l m (VShared w)).
Proof. reflexivity. Qed.
Lemma give_unique : forall l m o w, kgive l (VUniq o) m (VUniq w) = (_ <- peek m ; handed l m (VUniq w)).
Proof. reflexivity. Qed.
Lemma give_vector : forall l m t xs u ys, same_spot l m = false ->
  kgive l (VVec t xs) m (VVec u ys) = (_ <- peek m ; handed l m (VVec u ys)).
Proof.
  intros l m t xs u ys D. transitivity (_ <- peek m ; if same_spot l m then fault Library else handed l m (VVec u ys)); [reflexivity|].
  rewrite D. reflexivity.
Qed.
Lemma give_string : forall l m s t, same_spot l m = false -> kgive l (VStr s) m (VStr t) = (_ <- peek m ; handed l m (VStr t)).
Proof.
  intros l m s t D. transitivity (_ <- peek m ; if same_spot l m then fault Library else handed l m (VStr t)); [reflexivity|].
  rewrite D. reflexivity.
Qed.
Lemma give_scalar : forall l o m w, is_scalar w = true ->
  kgive l o m w = (_ <- peek m ; x <- given NativeUnrTarget.Construct (adapt kernel_layout o w) ; store false l x).
Proof.
  intros l o m w S.
  destruct w as [k' z'|e' z'|s'|d gs|t' ys|t' o'|t' e' g' y|y|j y|o'|o'|o' k' z' rs'|q|q|q j n'|q j|c'|ys| | |k']; try discriminate S;
    destruct o as [k z|e z|s|c fs|t xs|t [x|]|t e g x|x|i x|o|o|o k z rs|p|p|p i n|p i|c|xs| | |k]; reflexivity.
Qed.
Lemma give_written : forall l m c olds fs i, w_move_assign (kernel_written c) = Some i ->
  kgive l (VObj c olds) m (VObj c fs) = (_ <- peek m ; _ <- call true of_any i [HLoc l; HMove m] ; done tt).
Proof.
  intros l m c olds fs i N. transitivity (_ <- peek m ; if Pos.eqb c c then match w_move_assign (kernel_written c) with
    | Some i => (_ <- call true of_any i [HLoc l; HMove m] ; done tt)
    | None => give_members l m olds fs end else fault NativeUnrTarget.Construct); [reflexivity|].
  rewrite Pos.eqb_refl, N. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* Assignments in the texts. *)
Lemma moved_assigned : forall h l m wo w (Q : hstore -> Prop), settled_at h l wo -> settled_at h m w -> proper w = true ->
  does (kgive l wo m w) h (fun ns h' x => ns = [] /\ x = Normal tt /\ Q h') ->
  does (kassign l (HMove m)) h (fun ns h' x => ns = [] /\ x = Normal (HLoc l) /\ Q h').
Proof.
  intros h l m wo w Q Sl Sm P W. change (kassign l (HMove m)) with (old <- peek l ; v <- load m ; kgive l old m v ;; done (HLoc l)).
  eapply twp_look; [exact Sl|]. eapply twp_have; [exact Sm | exact P |]. eapply twp_sequel; [exact W|].
  intros ns h' x (-> & -> & HQ). apply twp_done. auto.
Qed.
Lemma revision_assigned : forall h l m r0 r, settled_at h l (VShared r0) -> settled_at h m (VShared r) -> distinct l m -> numbered h ->
  does (kassign l (HMove m)) h (fun ns h' x => ns = [] /\ x = Normal (HLoc l) /\ exchanged l (VShared r) m (VShared None) [] h h').
Proof.
  intros h l m r0 r Sl Sm D Nu. apply (moved_assigned h l m (VShared r0) (VShared r) _ Sl Sm eq_refl). rewrite give_shared.
  eapply twp_look; [exact Sm|]. apply (handed_does h l m (VShared r0) (VShared r) []); try assumption; try exact I; try constructor;
    try (exact (aside_nil _)); [exact (takes_shared E r) | apply simple_ended; exact I].
Qed.
Lemma flag_copied_over : forall h l m b0 b, settled_at h l (VBool b0) -> settled_at h m (VBool b) ->
  does (kassign l (HLoc m)) h (fun ns h' x => ns = [] /\ x = Normal (HLoc l) /\ leaves l (VBool b) h h').
Proof.
  intros h l m b0 b Sl Sm.
  assert (Is : kassign l (HLoc m) = (old <- peek l ; v <- load m ; match old, v with
    | VShared _, VShared _ | VInt KBool _, VInt KBool _ => store false l v ;; done (HLoc l) | _, _ => fault NativeUnrTarget.Construct end)) by reflexivity.
  rewrite Is. eapply twp_look; [exact Sl|]. eapply twp_have; [exact Sm | reflexivity |]. eapply twp_stored; [exact Sl | exact I |].
  intros h' P. apply twp_done. split; [reflexivity|]. split; [reflexivity | exact (leaves_put _ _ _ _ _ P)].
Qed.

(* ------------------------------------------------------------------------ *)
(* The three texts. *)
Definition receives (w : value) : Prop := forall points o wo B h l m,
  lies points (memory (blocks h)) o wo B -> alike wo w -> NoDup B -> numbered h ->
  settled_at h l wo -> settled_at h m w -> distinct l m -> aside l B -> aside m B ->
  does (kgive l wo m w) h (fun ns h' x => ns = [] /\ x = Normal tt /\ exchanged l w m (left_by w) B h h').
Theorem accepted_given : forall batch T points h l m o p0 r0 b0 p r b B, receives p -> takeable p -> proposition p -> alike p0 p ->
  lies points (memory (blocks h)) o (VObj C_Acceptance (acceptance_members p0 r0 b0)) B -> NoDup B -> numbered h ->
  settled_at h l (VObj C_Acceptance (acceptance_members p0 r0 b0)) -> settled_at h m (VObj C_Acceptance (acceptance_members p r b)) ->
  distinct l m -> aside l B -> aside m B ->
  does (special_body batch T 34%positive [HLoc l; HMove m]) h (fun ns h' x => ns = [] /\ x = Normal (HLoc l) /\
    exchanged l (VObj C_Acceptance (acceptance_members p r b)) m emptied B h h').
Proof.
  intros batch T points h l m o p0 r0 b0 p r b B Rp Tk Pr Al L Nd Nu Sl Sm D Asl Asm.
  pose proof (proj2 (proj2 (proj2 Sl))) as V. pose proof (proj2 (proj2 (proj2 Sm))) as W.
  destruct (here_object points _ o C_Acceptance _ B ltac:(discriminate) L) as [_ (fs & Ms)].
  inversion Ms as [|f1 v1 w1 fs1 gs1 B1 C1 Lp M1]; subst. inversion M1 as [|f2 v2 w2 fs2 gs2 B2 C2 Lr M2]; subst.
  inversion M2 as [|f3 v3 w3 fs3 gs3 B3 C3 Lb M3]; subst. inversion M3; subst.
  rewrite (here_simple _ _ _ _ _ Lr eq_refl), (here_simple _ _ _ _ _ Lb eq_refl) in *. rewrite !app_nil_r in *.
  rewrite code_34_eq. intros k K. unfold code_34. apply reach_enter. eapply reach_look; [exact Sl|]. eapply reach_look; [exact Sm|].
  rewrite (distinct_spots h l m _ _ Sl Sm D). cbv beta iota.
  (* proposition_ = std::move(other.proposition_); *)
  pose proof (settled_member h l _ _ F_proposition_ _ Sl eq_refl) as Slp. pose proof (settled_member h m _ _ F_proposition_ _ Sm eq_refl) as Smp.
  apply (reach_twp E kernel_special _ (kassign (member_spot l F_proposition_) (HMove (member_spot m F_proposition_))) _ _ _ _ _
    (moved_assigned h _ _ _ _ _ Slp Smp (proposition_proper p Pr)
      (Rp points _ p0 B1 h _ _ Lp Al Nd Nu Slp Smp (distinct_member l m _ _ D) (aside_member l _ _ Asl) (aside_member m _ _ Asm)))).
  intros ns h1 x (-> & -> & X1). cbn [lands app].
  apply (exchanged_member h l m _ _ _ _ F_proposition_ F_proposition_ _ _ _ _ (acceptance_members p r0 b0) (acceptance_members (left_by p) r b)
    B1 h1 Sl Sm D eq_refl eq_refl eq_refl eq_refl) in X1.
  destruct (exchanged_settled h l m _ _ _ _ B1 h1 Sl Sm (fits_members C_Acceptance (acceptance_members p0 r0 b0) (acceptance_members p r0 b0) eq_refl)
    (fits_members C_Acceptance (acceptance_members p r b) (acceptance_members (left_by p) r b) eq_refl) D Asl Asm X1) as [Sl1 Sm1].
  (* revision = std::move(other.revision); *)
  pose proof (settled_member h1 l _ _ F_revision _ Sl1 eq_refl) as Slr. pose proof (settled_member h1 m _ _ F_revision _ Sm1 eq_refl) as Smr.
  apply (reach_twp E kernel_special _ (kassign (member_spot l F_revision) (HMove (member_spot m F_revision))) _ _ _ _ _
    (revision_assigned h1 _ _ r0 r Slr Smr (distinct_member l m _ _ D) (exchanged_numbered _ _ _ _ _ _ _ X1 V W Nu))).
  intros ns h2 x (-> & -> & X2). cbn [lands app].
  apply (exchanged_member h1 l m _ _ _ _ F_revision F_revision _ _ _ _ (acceptance_members p r b0) (acceptance_members (left_by p) None b)
    [] h2 Sl1 Sm1 D eq_refl eq_refl eq_refl eq_refl) in X2.
  destruct (exchanged_settled h1 l m _ _ _ _ [] h2 Sl1 Sm1 (fits_members C_Acceptance (acceptance_members p r0 b0) (acceptance_members p r b0) eq_refl)
    (fits_members C_Acceptance (acceptance_members (left_by p) r b) (acceptance_members (left_by p) None b) eq_refl) D (aside_nil l) (aside_nil m) X2) as [Sl2 Sm2].
  (* valid = other.valid; *)
  pose proof (settled_member h2 l _ _ F_valid _ Sl2 eq_refl) as Slv. pose proof (settled_member h2 m _ _ F_valid _ Sm2 eq_refl) as Smv.
  apply (reach_twp E kernel_special _ (kassign (member_spot l F_valid) (HLoc (member_spot m F_valid))) _ _ _ _ _ (flag_copied_over h2 _ _ b0 b Slv Smv)).
  intros ns h3 x (-> & -> & L3). cbn [lands app].
  apply (leaves_member h2 l _ _ F_valid _ _ (acceptance_members p r b) h3 Sl2 eq_refl eq_refl) in L3.
  pose proof (leaves_members h2 l _ _ _ h3 Sl2 L3 eq_refl) as Sl3. pose proof (leaves_other h2 l m _ _ h3 L3 V D Sm2) as Sm3.
  pose proof (exchanged_right h2 l m _ _ h3 Sm2 L3) as X3.
  (* other.invalidate(); *)
  eapply reach_look; [exact Sm3|]. cbv beta iota delta [same_class Pos.eqb].
  eapply special_called; [reflexivity | exact (invalidate_does E batch of_any _ m _ _ _ Sm3 (proposition_left p Pr) (hollow_left p Tk)) |].
  intros ns h4 x (-> & -> & L4). cbn [lands app]. pose proof (exchanged_left h3 l m _ _ h4 Sl3 W D L4) as X4.
  cbv beta iota. apply reach_leave_noexcept. apply reach_here. exists h4, (Normal (HLoc l)). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  pose proof (exchanged_then _ _ _ _ _ _ _ _ _ _ _ V W D Asl Asm X1 X2) as Y2. rewrite app_nil_r in Y2.
  pose proof (exchanged_then _ _ _ _ _ _ _ _ _ _ _ V W D Asl Asm Y2 X3) as Y3. rewrite app_nil_r in Y3.
  pose proof (exchanged_then _ _ _ _ _ _ _ _ _ _ _ V W D Asl Asm Y3 X4) as Y4. rewrite app_nil_r in Y4. exact Y4.
Qed.
Definition context_members (ds : list value) (r : option nat) : list (sym * value) :=
  [(F_definitions, VVec (RClass C_Definition) ds); (F_revision, VShared r)].
Theorem context_given : forall batch T points h l m o ds0 r0 ds r B,
  lies points (memory (blocks h)) o (VObj C_Context (context_members ds0 r0)) B -> NoDup B -> numbered h ->
  settled_at h l (VObj C_Context (context_members ds0 r0)) -> settled_at h m (VObj C_Context (context_members ds r)) ->
  distinct l m -> aside l B -> aside m B ->
  does (special_body batch T 46%positive [HLoc l; HMove m]) h (fun ns h' x => ns = [] /\ x = Normal (HLoc l) /\
    exchanged l (VObj C_Context (context_members ds r)) m (enc_context [] None) B h h').
Proof.
  intros batch T points h l m o ds0 r0 ds r B L Nd Nu Sl Sm D Asl Asm.
  pose proof (proj2 (proj2 (proj2 Sl))) as V. pose proof (proj2 (proj2 (proj2 Sm))) as W.
  destruct (here_object points _ o C_Context _ B ltac:(discriminate) L) as [_ (fs & Ms)].
  inversion Ms as [|f1 v1 w1 fs1 gs1 B1 C1 Lp M1]; subst. inversion M1 as [|f2 v2 w2 fs2 gs2 B2 C2 Lr M2]; subst.
  inversion M2; subst. rewrite (here_simple _ _ _ _ _ Lr eq_refl) in *. rewrite !app_nil_r in *.
  rewrite code_46_eq. intros k K. unfold code_46. apply reach_enter. eapply reach_look; [exact Sl|]. eapply reach_look; [exact Sm|].
  rewrite (distinct_spots h l m _ _ Sl Sm D). cbv beta iota.
  (* definitions_ = std::move(other.definitions_); *)
  pose proof (settled_member h l _ _ F_definitions _ Sl eq_refl) as Sld. pose proof (settled_member h m _ _ F_definitions _ Sm eq_refl) as Smd.
  pose proof (distinct_member l m F_definitions F_definitions D) as Dd.
  assert (G : does (kgive (member_spot l F_definitions) (VVec (RClass C_Definition) ds0) (member_spot m F_definitions) (VVec (RClass C_Definition) ds)) h
    (fun ns h' x => ns = [] /\ x = Normal tt /\ exchanged (member_spot l F_definitions) (VVec (RClass C_Definition) ds)
       (member_spot m F_definitions) (VVec (RClass C_Definition) []) B1 h h')).
  { rewrite (give_vector _ _ _ _ _ _ (distinct_spots h _ _ _ _ Sld Smd Dd)). eapply twp_look; [exact Smd|].
    apply (handed_does h _ _ (VVec (RClass C_Definition) ds0) (VVec (RClass C_Definition) ds) B1); try assumption; try exact I; try (apply aside_member; assumption).
    - exact (takes_vector E _ ds).
    - exact (lies_ended E kernel_special points _ _ _ _ Lp). }
  apply (reach_twp E kernel_special _ (kassign (member_spot l F_definitions) (HMove (member_spot m F_definitions))) _ _ _ _ _
    (moved_assigned h _ _ _ _ _ Sld Smd eq_refl G)). clear G.
  intros ns h1 x (-> & -> & X1). cbn [lands app].
  apply (exchanged_member h l m _ _ _ _ F_definitions F_definitions _ _ _ _ (context_members ds r0) (context_members [] r)
    B1 h1 Sl Sm D eq_refl eq_refl eq_refl eq_refl) in X1.
  destruct (exchanged_settled h l m _ _ _ _ B1 h1 Sl Sm (fits_members C_Context (context_members ds0 r0) (context_members ds r0) eq_refl)
    (fits_members C_Context (context_members ds r) (context_members [] r) eq_refl) D Asl Asm X1) as [Sl1 Sm1].
  (* revision_ = std::move(other.revision_); *)
  pose proof (settled_member h1 l _ _ F_revision _ Sl1 eq_refl) as Slr. pose proof (settled_member h1 m _ _ F_revision _ Sm1 eq_refl) as Smr.
  apply (reach_twp E kernel_special _ (kassign (member_spot l F_revision) (HMove (member_spot m F_revision))) _ _ _ _ _
    (revision_assigned h1 _ _ r0 r Slr Smr (distinct_member l m _ _ D) (exchanged_numbered _ _ _ _ _ _ _ X1 V W Nu))).
  intros ns h2 x (-> & -> & X2). cbn [lands app].
  apply (exchanged_member h1 l m _ _ _ _ F_revision F_revision _ _ _ _ (context_members ds r) (context_members [] None)
    [] h2 Sl1 Sm1 D eq_refl eq_refl eq_refl eq_refl) in X2.
  destruct (exchanged_settled h1 l m _ _ _ _ [] h2 Sl1 Sm1 (fits_members C_Context (context_members ds r0) (context_members ds r) eq_refl)
    (fits_members C_Context (context_members [] r) (context_members [] None) eq_refl) D (aside_nil l) (aside_nil m) X2) as [Sl2 Sm2].
  (* other.definitions_.clear(); *)
  pose proof (settled_member h2 m _ _ F_definitions _ Sm2 eq_refl) as Smc.
  eapply reach_have; [exact Smc | reflexivity |]. cbv beta iota. eapply reach_put; [exact Smc | exact I |]. intros h3 P3 _.
  pose proof (leaves_member h2 m _ _ F_definitions _ _ (context_members [] None) h3 Sm2 eq_refl eq_refl (leaves_put _ _ _ _ _ P3)) as L3.
  pose proof (exchanged_left h2 l m _ _ h3 Sl2 W D L3) as X3.
  apply (hollow_harmless E kernel_special (VVec (RClass C_Definition) []) I). cbv beta iota. apply reach_leave_noexcept.
  apply reach_here. exists h3, (Normal (HLoc l)). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. rewrite empty_context_is.
  pose proof (exchanged_then _ _ _ _ _ _ _ _ _ _ _ V W D Asl Asm X1 X2) as Y2. rewrite app_nil_r in Y2.
  pose proof (exchanged_then _ _ _ _ _ _ _ _ _ _ _ V W D Asl Asm Y2 X3) as Y3. rewrite app_nil_r in Y3. exact Y3.
Qed.
(* The table: root_ = std::move(other.root_). *)
Lemma settled_root : forall h l a k z u, settled_at h l (planted a k z u) -> settled_at h (root_spot l) u.
Proof.
  intros h l a k z u S. unfold root_spot. apply (settled_part h _ (PField s_first) (VPair u VUnit)); [|reflexivity].
  exact (settled_part h l (PRow 0) (planted a k z u) (VPair u VUnit) S eq_refl).
Qed.
Lemma distinct_root : forall l m, distinct l m -> distinct (root_spot l) (root_spot m).
Proof. intros l m D. unfold root_spot. do 2 apply distinct_part. exact D. Qed.
Lemma aside_root_spot : forall l X, aside l X -> aside (root_spot l) X.
Proof. intros l X A. unfold root_spot. rewrite !aside_part. exact A. Qed.
Lemma takes_unique : forall p, takes E (VUniq p).
Proof. intros p. apply takes_stored; [reflexivity | exact I]. Qed.
Theorem table_given : forall batch T h l m a k z p0 p B, ended E kernel_special (memory (blocks h)) (VUniq p0) B -> NoDup B -> numbered h ->
  settled_at h l (planted a k z (VUniq p0)) -> settled_at h m (planted a k z (VUniq p)) -> distinct l m -> aside l B -> aside m B ->
  does (special_body batch T 131%positive [HLoc l; HMove m]) h (fun ns h' x => ns = [] /\ x = Normal (HLoc l) /\
    exchanged l (planted a k z (VUniq p)) m (planted a k z (VUniq None)) B h h').
Proof.
  intros batch T h l m a k z p0 p B En Nd Nu Sl Sm D Asl Asm. rewrite code_131_eq. intros kk K. unfold code_131. apply reach_enter.
  eapply reach_look; [exact Sl|]. eapply reach_look; [exact Sm|]. rewrite (distinct_spots h l m _ _ Sl Sm D). cbv beta iota.
  pose proof (settled_root h l a k z _ Sl) as Slr. pose proof (settled_root h m a k z _ Sm) as Smr.
  assert (G : does (kgive (root_spot l) (VUniq p0) (root_spot m) (VUniq p)) h (fun ns h' x => ns = [] /\ x = Normal tt /\
    exchanged (root_spot l) (VUniq p) (root_spot m) (VUniq None) B h h')).
  { rewrite give_unique. eapply twp_look; [exact Smr|].
    apply (handed_does h _ _ (VUniq p0) (VUniq p) B); try assumption; try exact I; try (apply aside_root_spot; assumption).
    - exact (takes_unique p).
    - exact (distinct_root l m D). }
  apply (reach_twp E kernel_special _ (kassign (root_spot l) (HMove (root_spot m))) _ _ _ _ _ (moved_assigned h _ _ _ _ _ Slr Smr eq_refl G)).
  intros ns h1 x (-> & -> & X). cbn [lands app]. apply reach_leave_noexcept. apply reach_here. exists h1, (Normal (HLoc l)).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. unfold root_spot in X.
  apply (exchanged_part h _ _ (VPair (VUniq p0) VUnit) (VPair (VUniq p) VUnit) (PField s_first) (PField s_first) (VUniq p0) (VUniq p)
    (VUniq p) (VUniq None) (VPair (VUniq p) VUnit) (VPair (VUniq None) VUnit) B h1) in X;
    [|exact (settled_part h l (PRow 0) _ (VPair (VUniq p0) VUnit) Sl eq_refl) | exact (settled_part h m (PRow 0) _ (VPair (VUniq p) VUnit) Sm eq_refl)
     | apply distinct_part; exact D | reflexivity | reflexivity | reflexivity | reflexivity].
  exact (exchanged_part h l m _ _ (PRow 0) (PRow 0) (VPair (VUniq p0) VUnit) (VPair (VUniq p) VUnit) (VPair (VUniq p) VUnit)
    (VPair (VUniq None) VUnit) (planted a k z (VUniq p)) (planted a k z (VUniq None)) B h1 Sl Sm D eq_refl eq_refl eq_refl eq_refl X).
Qed.

(* ------------------------------------------------------------------------ *)
(* The assignment of any object. *)
Definition alike_members := fix fields (os ws : list (sym * value)) {struct ws} : Prop := match os, ws with
  | [], [] => True
  | (f, o) :: os, (g, w) :: ws => f = g /\ alike o w /\ fields os ws
  | _, _ => False end.
Lemma alike_scalar : forall o w, is_scalar w = true -> alike o w -> adapt kernel_layout o w = Some w.
Proof.
  intros o w S A. destruct w; try discriminate S;
    destruct o as [ | | | | |? [?|]| | | | | | | | | | | | | | | ]; exact (proj2 A).
Qed.
Lemma alike_object : forall c os d ws, alike (VObj c os) (VObj d ws) = (c = d /\ alike_members os ws).
Proof. reflexivity. Qed.
Lemma members_given : forall points c gs olds fs B prel prem h l m,
  Forall (fun g => receives (snd g)) gs -> members (lies points (memory (blocks h))) fs olds B -> alike_members olds gs ->
  NoDup B -> numbered h -> NoDup (map fst (prel ++ olds)) -> NoDup (map fst (prem ++ gs)) ->
  settled_at h l (VObj c (prel ++ olds)) -> settled_at h m (VObj c (prem ++ gs)) -> distinct l m -> aside l B -> aside m B ->
  does (give_members l m olds gs) h (fun ns h' x => ns = [] /\ x = Normal tt /\
    exchanged l (VObj c (prel ++ gs)) m (VObj c (prem ++ left_members gs)) B h h').
Proof.
  intros points c gs. induction gs as [|[g x] gs IH]; intros [|[f o] olds] fs B prel prem h l m Rs Ms Ak Nd Nu Ndl Ndm Sl Sm D Asl Asm;
    try contradiction Ak.
  - inversion Ms; subst. cbn [give_members]. apply twp_done. split; [reflexivity|]. split; [reflexivity|].
    exact (exchanged_left h l m _ _ h Sl (proj2 (proj2 (proj2 Sm))) D (leaves_here h m _ Sm)).
  - destruct Ak as (<- & Ao & Ak). inversion Rs as [|? ? Rx Rs']; subst. cbn [snd] in Rx.
    inversion Ms as [|f0 v w fs0 gs0 B1 B2 Lo Ms']; subst. cbn [give_members]. rewrite Pos.eqb_refl.
    pose proof (proj2 (proj2 (proj2 Sl))) as V. pose proof (proj2 (proj2 (proj2 Sm))) as W.
    pose proof (middle_once f prel olds o Ndl) as Nl. pose proof (middle_once f prem gs x Ndm) as Nm.
    pose proof (settled_member h l c _ f o Sl (field_get_middle f prel olds o Nl)) as Slo.
    pose proof (settled_member h m c _ f x Sm (field_get_middle f prem gs x Nm)) as Smx.
    destruct (aside_split _ _ _ Asl) as [Al1 Al2]. destruct (aside_split _ _ _ Asm) as [Am1 Am2].
    eapply twp_sequel; [exact (Rx points v o B1 h _ _ Lo Ao (nodup_app_left _ _ Nd) Nu Slo Smx (distinct_member l m f f D)
      (aside_member l f _ Al1) (aside_member m f _ Am1))|].
    intros ns h1 r (-> & -> & X1).
    apply (exchanged_member h l m c c _ _ f f o x x (left_by x) (prel ++ (f, x) :: olds) (prem ++ (f, left_by x) :: gs) B1 h1 Sl Sm D
      (field_get_middle f prel olds o Nl) (field_set_middle f prel olds o x Nl)
      (field_get_middle f prem gs x Nm) (field_set_middle f prem gs x (left_by x) Nm)) in X1.
    destruct (exchanged_settled h l m _ _ _ _ B1 h1 Sl Sm (fits_members c _ _ (middle_names f prel olds o x))
      (fits_members c _ _ (middle_names f prem gs x (left_by x))) D Al1 Am1 X1) as [Sl1 Sm1].
    assert (Eq : forall (pre : list (sym * value)) u rest, (pre ++ [(f, u)]) ++ rest = pre ++ (f, u) :: rest)
      by (intros; rewrite <- app_assoc; reflexivity).
    eapply twp_mono; [apply (IH olds fs0 B2 (prel ++ [(f, x)]) (prem ++ [(f, left_by x)]) h1 l m Rs')|].
    + revert Ms'. apply members_mono. intros v0 w0 C I0 Lc. apply (lies_frame points (memory (blocks h))); [|exact Lc].
      intros a Ia. apply (exchanged_cells _ _ _ _ _ _ _ B2 a X1 V W Al2 Am2 (I0 a Ia)).
      intros I1. exact (nodup_apart _ _ a Nd I1 (I0 a Ia)).
    + exact Ak.
    + exact (nodup_app_right _ _ Nd).
    + exact (exchanged_numbered _ _ _ _ _ _ _ X1 V W Nu).
    + rewrite Eq, (middle_names f prel olds o). exact Ndl.
    + rewrite Eq, (middle_names f prem gs x). exact Ndm.
    + rewrite Eq. exact Sl1.
    + rewrite Eq. exact Sm1.
    + exact D.
    + exact Al2.
    + exact Am2.
    + cbv beta. intros ns h2 r (-> & -> & X2). rewrite !Eq in X2. split; [reflexivity|]. split; [reflexivity|].
      exact (exchanged_then _ _ _ _ _ _ _ _ _ _ _ V W D Al1 Am1 X1 X2).
Qed.
Lemma assigns_nothing_written : forall c, c <> C_Acceptance -> c <> C_Context -> w_move_assign (kernel_written c) = None.
Proof.
  intros c Na Nc. destruct (Pos.eq_dec c 7) as [->|N]; [rewrite kernel_written_box; reflexivity|].
  rewrite (kernel_written_other c N Na Nc). reflexivity.
Qed.
(* Two values of different forms are not alike. *)
Local Ltac unlike := match goal with H : alike _ _ |- _ => first [contradiction H | exfalso; discriminate (proj1 H)] end.
Theorem give_does : forall w, takeable w -> receives w.
Proof.
  apply (value_nested (fun w => takeable w -> receives w)). intros w IH H points o wo B h l m L Ak Nd Nu Sl Sm D Asl Asm.
  assert (Ends : ended E kernel_special (memory (blocks h)) wo B) by exact (lies_ended E kernel_special points _ _ _ _ L).
  pose proof (distinct_spots h l m _ _ Sl Sm D) as Dif.
  assert (Handed : fits wo w -> does (handed l m w) h (fun ns h' x => ns = [] /\ x = Normal tt /\ exchanged l w m (left_by w) B h h'))
    by (intros Ft; exact (handed_does h l m wo w B (take_does E w H) Ft Ends Nd Nu Sl Sm D Asl Asm)).
  assert (Replaced : fits wo w -> does (replaced l m wo w) h (fun ns h' x => ns = [] /\ x = Normal tt /\ exchanged l w m (left_by w) B h h'))
    by (intros Ft; exact (replaced_does h l m wo w B (take_does E w H) Ft Ends Nd Nu Sl Sm D Asl Asm)).
  assert (Scalar : is_scalar w = true -> left_by w = w -> adapt kernel_layout wo w = Some w ->
    does (kgive l wo m w) h (fun ns h' x => ns = [] /\ x = Normal tt /\ exchanged l w m (left_by w) B h h')).
  { intros Sc Lf Ad. pose proof (converted_simple wo w Sc Ad) as Si. rewrite (here_simple points _ _ _ _ L Si), Lf.
    rewrite (give_scalar l wo m w Sc), Ad. cbn [given]. intros k K. unfold sequel, peek, done, store. eapply reach_look; [exact Sm|].
    eapply reach_put; [exact Sl | exact (simple_fits wo w Si) |]. intros h' P _. apply reach_here. exists h', (Normal tt).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exact (exchanged_right h l m w w h' Sm (leaves_put _ _ _ _ _ P)). }
  destruct w as [c z|e z|s|c fs|t xs|t ox|t e g x|x|i x|ox|ox|a c z rs|p|p|p i n|p i|c|xs| | |c];
    cbn [children] in IH; try contradiction H;
    try (apply Scalar; [reflexivity | reflexivity | apply alike_scalar; [reflexivity | exact Ak]]).
  - (* a string *)
    destruct wo as [ | |s0| | |? [?|]| | | | | | | | | | | | | | | ]; try unlike.
    rewrite (give_string l m _ _ Dif). eapply twp_look; [exact Sm|]. exact (Handed I).
  - (* an object *)
    destruct wo as [ | | |d olds| |? [?|]| | | | | | | | | | | | | | | ]; try unlike.
    rewrite alike_object in Ak. destruct Ak as [-> Ak].
    destruct (Pos.eq_dec c C_Acceptance) as [->|Na].
    { apply takeable_object in H; [|discriminate]. destruct H as ((_ & Acc & _) & H). destruct (Acc eq_refl) as (p & r & b & -> & Pr).
      cbn [acceptance_members map snd] in IH, H. inversion IH as [|? ? Hp _]; subst. inversion H as [|? ? Tp _]; subst. cbn [snd] in Tp.
      destruct (here_object points _ o C_Acceptance _ B ltac:(discriminate) L) as [(_ & Acc0 & _) _].
      destruct (Acc0 eq_refl) as (p0 & r0 & b0 & -> & _). destruct Ak as (_ & Ap & _).
      rewrite (give_written l m C_Acceptance _ _ 34%positive) by (rewrite kernel_written_acceptance; reflexivity).
      eapply twp_look; [exact Sm|]. rewrite left_acceptance. intros k K. unfold sequel, call.
      eapply special_called; [reflexivity | exact (accepted_given true of_any points h l m o p0 r0 b0 p r b B (Hp Tp) Tp Pr Ap L Nd Nu Sl Sm D Asl Asm)|].
      intros ns h' x (-> & -> & X). cbn [lands app]. apply reach_here. exists h', (Normal tt). auto. }
    destruct (Pos.eq_dec c C_Context) as [->|Nc].
    { apply takeable_object in H; [|discriminate]. destruct H as ((_ & _ & Ctx) & _). destruct (Ctx eq_refl) as (ds & r & ->).
      destruct (here_object points _ o C_Context _ B ltac:(discriminate) L) as [(_ & _ & Ctx0) _].
      destruct (Ctx0 eq_refl) as (ds0 & r0 & ->).
      rewrite (give_written l m C_Context _ _ 46%positive) by (rewrite kernel_written_context; reflexivity).
      eapply twp_look; [exact Sm|]. rewrite left_context. intros k K. unfold sequel, call.
      eapply special_called; [reflexivity | exact (context_given true of_any points h l m o ds0 r0 ds r B L Nd Nu Sl Sm D Asl Asm)|].
      intros ns h' x (-> & -> & X). cbn [lands app]. apply reach_here. exists h', (Normal tt). auto. }
    rewrite (give_object l m c olds fs (assigns_nothing_written c Na Nc)), (left_object c fs Na Nc). eapply twp_look; [exact Sm|].
    destruct (Pos.eq_dec c C_Box) as [->|Nb].
    { (* a Box: the std::unique_ptr *)
      apply takeable_box in H. destruct H as [p ->]. destruct (here_box points _ E kernel_special o olds B L) as (p0 & -> & Ep).
      pose proof (settled_own h l p0 Sl) as Slo. pose proof (settled_own h m p Sm) as Smo.
      cbn [give_members]. rewrite Pos.eqb_refl, give_unique.
      eapply twp_sequel with (Q := fun ns h' x => ns = [] /\ x = Normal tt /\
        exchanged (member_spot l F_own) (VUniq p) (member_spot m F_own) (VUniq None) B h h').
      - eapply twp_look; [exact Smo|]. apply (handed_does h _ _ (VUniq p0) (VUniq p) B); try assumption; try exact I; try (apply aside_member; assumption).
        + exact (takes_unique p).
        + exact (distinct_member l m _ _ D).
      - intros ns h' x (-> & -> & X). apply twp_done. split; [reflexivity|]. split; [reflexivity|].
        exact (exchanged_member h l m _ _ _ _ F_own F_own _ _ _ _ [(F_own, VUniq p)] [(F_own, VUniq None)] B h' Sl Sm D eq_refl eq_refl eq_refl eq_refl X). }
    apply (takeable_object _ _ Nb) in H. destruct H as ((Dm & _) & H).
    destruct (here_object points _ o c olds B Nb L) as [(Dl & _) (os & Ms)].
    apply (members_given points c fs olds os B [] [] h l m); try assumption. apply Forall_map in IH.
    rewrite Forall_forall in *. intros f I0. exact (IH f I0 (H f I0)).
  - (* a vector *)
    destruct wo as [ | | | |t0 xs0|? [?|]| | | | | | | | | | | | | | | ]; try unlike.
    rewrite (give_vector l m _ _ _ _ Dif). eapply twp_look; [exact Sm|]. exact (Handed I).
  - (* a std::optional *)
    destruct wo as [ | | | | |t0 o0| | | | | | | | | | | | | | | ]; try unlike.
    destruct ox as [x|]; destruct o0 as [x0|].
    + destruct Ak as [-> Ak]. inversion IH as [|? ? Hx _]; subst. destruct (here_some points _ _ _ _ _ L) as [u Lu].
      change (kgive l (VOpt t (Some x0)) m (VOpt t (Some x))) with (_ <- peek m ; kgive (part_spot l PSome) x0 (part_spot m PSome) x).
      eapply twp_look; [exact Sm|]. eapply twp_mono; [exact (Hx H points u x0 B h _ _ Lu Ak Nd Nu (settled_part h l PSome _ x0 Sl eq_refl)
        (settled_part h m PSome _ x Sm eq_refl) (distinct_part l m _ _ D) (eq_ind_r (fun P => P) Asl (aside_part l PSome B))
        (eq_ind_r (fun P => P) Asm (aside_part m PSome B)))|].
      cbv beta. intros ns h' r (-> & -> & X). split; [reflexivity|]. split; [reflexivity|].
      exact (exchanged_part h l m _ _ PSome PSome _ _ _ _ _ _ B h' Sl Sm D eq_refl eq_refl eq_refl eq_refl X).
    + change (kgive l (VOpt t0 None) m (VOpt t (Some x))) with (_ <- peek m ; replaced l m (VOpt t0 None) (VOpt t (Some x))).
      eapply twp_look; [exact Sm|]. exact (Replaced I).
    + change (kgive l (VOpt t0 (Some x0)) m (VOpt t None)) with (_ <- peek m ; replaced l m (VOpt t0 (Some x0)) (VOpt t None)).
      eapply twp_look; [exact Sm|]. exact (Replaced I).
    + change (kgive l (VOpt t0 None) m (VOpt t None)) with (_ <- peek m ; replaced l m (VOpt t0 None) (VOpt t None)).
      eapply twp_look; [exact Sm|]. exact (Replaced I).
  - (* a std::expected *)
    destruct wo as [ | | | | |? [?|]|t0 e0 g0 x0| | | | | | | | | | | | | | ]; try unlike.
    cbn [alike] in Ak. inversion IH as [|? ? Hx _]; subst. destruct (here_expected points _ _ _ _ _ _ _ L) as [u Lu].
    destruct (Bool.eqb g0 g) eqn:Eg.
    + apply Bool.eqb_prop in Eg. subst g0. destruct Ak as (-> & -> & Ak). set (st := if g then PSome else PError).
      assert (Is : kgive l (VExp t e g x0) m (VExp t e g x) = (_ <- peek m ; kgive (part_spot l st) x0 (part_spot m st) x)).
      { transitivity (_ <- peek m ; if Bool.eqb g g then kgive (part_spot l st) x0 (part_spot m st) x
          else replaced l m (VExp t e g x0) (VExp t e g x)); [reflexivity|]. rewrite Bool.eqb_reflx. reflexivity. }
      assert (G : forall y, step_get st (VExp t e g y) = Some y) by (intros y; subst st; destruct g; reflexivity).
      assert (P : forall y z, step_set st y (VExp t e g z) = Some (VExp t e g y)) by (intros y z; subst st; destruct g; reflexivity).
      rewrite Is. eapply twp_look; [exact Sm|].
      eapply twp_mono; [exact (Hx H points u x0 B h _ _ Lu Ak Nd Nu (settled_part h l st _ x0 Sl (G x0))
        (settled_part h m st _ x Sm (G x)) (distinct_part l m _ _ D) (eq_ind_r (fun P => P) Asl (aside_part l st B))
        (eq_ind_r (fun P => P) Asm (aside_part m st B)))|].
      cbv beta. intros ns h' r (-> & -> & X). split; [reflexivity|]. split; [reflexivity|].
      exact (exchanged_part h l m _ _ st st _ _ _ _ _ _ B h' Sl Sm D (G x0) (P x x0) (G x) (P (left_by x) x) X).
    + assert (Is : kgive l (VExp t0 e0 g0 x0) m (VExp t e g x) = (_ <- peek m ; replaced l m (VExp t0 e0 g0 x0) (VExp t e g x))).
      { transitivity (_ <- peek m ; if Bool.eqb g0 g then kgive (part_spot l (if g0 then PSome else PError)) x0 (part_spot m (if g0 then PSome else PError)) x
          else replaced l m (VExp t0 e0 g0 x0) (VExp t e g x)); [reflexivity|]. rewrite Eg. reflexivity. }
      rewrite Is. eapply twp_look; [exact Sm|]. exact (Replaced I).
  - (* No scalar adaptation installs an unexpected. *)
    destruct wo as [ | | | | |? [?|]| | | | | | | | | | | | | | | ]; unlike.
  - (* a std::variant *)
    destruct wo as [ | | | | |? [?|]| | |j x0| | | | | | | | | | | | ]; try unlike.
    cbn [alike] in Ak. inversion IH as [|? ? Hx _]; subst. destruct (here_alternative points _ _ _ _ _ L) as [u Lu].
    rewrite give_alternative. eapply twp_look; [exact Sm|]. destruct (Nat.eqb_spec j i) as [->|Ne]; [|exact (Replaced I)].
    assert (G : forall y, step_get (PAlt i) (VAlt i y) = Some y) by (intros y; cbn; rewrite Nat.eqb_refl; reflexivity).
    assert (P : forall y z, step_set (PAlt i) y (VAlt i z) = Some (VAlt i y)) by (intros y z; cbn; rewrite Nat.eqb_refl; reflexivity).
    eapply twp_mono; [exact (Hx H points u x0 B h _ _ Lu Ak Nd Nu (settled_part h l (PAlt i) _ x0 Sl (G x0))
      (settled_part h m (PAlt i) _ x Sm (G x)) (distinct_part l m _ _ D) (eq_ind_r (fun P => P) Asl (aside_part l (PAlt i) B))
      (eq_ind_r (fun P => P) Asm (aside_part m (PAlt i) B)))|].
    cbv beta. intros ns h' r (-> & -> & X). split; [reflexivity|]. split; [reflexivity|].
    exact (exchanged_part h l m _ _ (PAlt i) (PAlt i) _ _ _ _ _ _ B h' Sl Sm D (G x0) (P x x0) (G x) (P (left_by x) x) X).
  - (* a std::shared_ptr *)
    destruct wo as [ | | | | |? [?|]| | | | |o0| | | | | | | | | | ]; try unlike.
    rewrite give_shared. eapply twp_look; [exact Sm|]. exact (Handed I).
  - (* a table *)
    destruct wo as [ | | | | |? [?|]| | | | | |a0 c0 z0 rs0| | | | | | | | | ]; try unlike.
    destruct Ak as (-> & -> & ->). destruct H as [p Is]. destruct (here_table points _ E kernel_special o a c z rs0 B L) as (p0 & Is0 & Ep).
    rewrite Is0, Is in *.
    change (kgive l (planted a c z (VUniq p0)) m (planted a c z (VUniq p))) with
      (_ <- peek m ; _ <- call true (Instance c z a) kernel_table_assignment [HLoc l; HMove m] ; done tt).
    eapply twp_look; [exact Sm|]. intros k K. unfold sequel, call.
    eapply special_called; [reflexivity | exact (table_given true (Instance c z a) h l m a c z p0 p B Ep Nd Nu Sl Sm D Asl Asm)|].
    intros ns h' x (-> & -> & X). cbn [lands app]. apply reach_here. exists h', (Normal tt). auto.
Qed.
(* A new object assigned: the temporary was moved from when it ends. *)
Lemma assigned_from : forall h l wo w B, harmless E kernel_special (left_by w) -> settled_at h l wo ->
  does (kgive l wo (top (next (autos h))) w) (topped 0 w 0 h)
    (fun ns h' x => ns = [] /\ x = Normal tt /\ exchanged l w (top (next (autos h))) (left_by w) B (topped 0 w 0 h) h') ->
  does (kassign l (HVal w)) h (fun ns h' x => ns = [] /\ x = Normal (HLoc l) /\ replaces l w B h h').
Proof.
  intros h l wo w B H Sl W. change (kassign l (HVal w)) with (scoped w (fun m => old <- peek l ; kgive l old m w ;; done (HLoc l))).
  apply (twp_scoped E kernel_special _ _ _ _ (next (autos h)) _ eq_refl). eapply twp_look; [exact (settled_topped 0 w 0 h l wo Sl)|].
  eapply twp_sequel; [exact W|]. intros ns h1 x (-> & -> & X).
  destruct (exchanged_topped 0 w 0 h _ l w (left_by w) B h1 eq_refl (proj1 (proj2 (proj2 Sl))) X) as (j & i & g & h2 & -> & P & N).
  apply twp_done. exists j, (left_by w), g, (without B h2). split; [reflexivity|]. split; [exact N|]. split; [exact H|].
  split; [reflexivity|]. split; [reflexivity|]. exists i, (Datatypes.S j), h2. auto.
Qed.
(* value_ = std::make_unique<T>(...). *)
Theorem pointer_assigned : forall h l p0 p B, settled_at h l (VUniq p0) -> aside l B ->
  ended E kernel_special (memory (blocks h)) (VUniq p0) B -> NoDup B -> numbered h ->
  does (kassign l (HVal (VUniq p))) h (fun ns h' x => ns = [] /\ x = Normal (HLoc l) /\ replaces l (VUniq p) B h h').
Proof.
  intros h l p0 p B Sl Al Ep Nd Nu. pose proof (settled_topped 0 (VUniq p) 0 h l _ Sl) as Sl1.
  apply (assigned_from h l (VUniq p0) (VUniq p) B); [intros k K h0 R G; apply delete_simple; [exact I | exact G] | exact Sl |].
  rewrite give_unique. eapply twp_look; [exact (settled_top _ 0 (VUniq p) 0 h eq_refl)|].
  apply (handed_does (topped 0 (VUniq p) 0 h) l _ (VUniq p0) (VUniq p) B); try assumption; try exact I.
  - exact (takes_unique p).
  - exact (settled_top _ 0 (VUniq p) 0 h eq_refl).
  - exact (distinct_top h l _ eq_refl (proj1 (proj2 (proj2 Sl)))).
Qed.
Theorem assigned_new : forall points h l o wo B w, takeable w -> settled_at h l wo -> aside l B ->
  lies points (memory (blocks h)) o wo B -> NoDup B -> numbered h -> alike wo w ->
  does (kassign l (HVal w)) h (fun ns h' x => ns = [] /\ x = Normal (HLoc l) /\ replaces l w B h h').
Proof.
  intros points h l o wo B w Tk Sl Al Lo Nd Nu Ak. pose proof (settled_topped 0 w 0 h l wo Sl) as Sl1.
  apply (assigned_from h l wo w B (hollow_harmless E kernel_special _ (hollow_left w Tk)) Sl).
  exact (give_does w Tk points o wo B (topped 0 w 0 h) l _ Lo Ak Nd (numbered_blocks h (topped 0 w 0 h) eq_refl Nu) Sl1
    (settled_top _ 0 w 0 h eq_refl) (distinct_top h l _ eq_refl (proj1 (proj2 (proj2 Sl)))) Al I).
Qed.
End Gives.

(* ------------------------------------------------------------------------ *)
(* In the words of the statements. *)
Theorem give_goal_holds : give_goal.
Proof.
  intros points E h l m o wo B v w A Sl Sm Ap Al Am So Sv Nd Nu Mv Ak. apply stands_lies in So, Sv.
  eapply twp_mono; [exact (give_does E w (lies_takeable _ _ _ _ _ Sv Mv) points o wo B h l m So Ak Nd Nu Sl Sm
    (apart_distinct _ _ _ _ _ Sl Sm Ap) Al Am)|].
  intros ns h' x (-> & -> & (n & j & k & h1 & h2 & P & Q & ->)). split; [reflexivity|]. split; [reflexivity|]. exists h1, h2.
  split; [apply (put_at_is m _ _ _ (proj2 (proj2 (proj2 Sm)))); exists n; exact P|].
  split; [apply (put_at_is l _ _ _ (proj2 (proj2 (proj2 Sl)))); exists j; exact Q|]. apply aged_later. exists k. reflexivity.
Qed.
Theorem settle_goal_holds : settle_goal.
Proof.
  intros points E h l o wo B v w A Sl Al So Sv Nd Nu Mv Ak. apply stands_lies in So, Sv.
  eapply twp_mono; [exact (assigned_new E points h l o wo B w (lies_takeable _ _ _ _ _ Sv Mv) Sl Al So Nd Nu Ak)|].
  intros ns h' x (-> & -> & (n & k & h1 & P & ->)). split; [reflexivity|]. split; [reflexivity|]. exists h1.
  split; [apply (put_at_is l _ _ _ (proj2 (proj2 (proj2 Sl)))); exists n; exact P|]. apply aged_later. exists k. reflexivity.
Qed.
(* The four texts compare `this` with the address of the source before they do anything. *)
Theorem self_goal_holds : self_goal.
Proof.
  intros E h batch l c gs i r S H. pose proof (same_spot_refl h l _ S) as Same.
  assert (Cases : ((i = 12 \/ i = 32 \/ i = 44) /\ r = HLoc l \/ (i = 34 \/ i = 46) /\ r = HMove l)%positive).
  { destruct (Pos.eq_dec c 7) as [->|N7]; [rewrite kernel_written_box in H|].
    - destruct H as [[H ->]|[H _]]; [injection H as <-; auto | discriminate H].
    - destruct (Pos.eq_dec c 12) as [->|N12]; [rewrite kernel_written_acceptance in H|].
      + destruct H as [[H ->]|[H ->]]; injection H as <-; auto.
      + destruct (Pos.eq_dec c 15) as [->|N15]; [rewrite kernel_written_context in H|].
        * destruct H as [[H ->]|[H ->]]; injection H as <-; auto 6.
        * rewrite (kernel_written_other c N7 N12 N15) in H. destruct H as [[H _]|[H _]]; discriminate H. }
  assert (Here : twp E kernel_special (_ <- peek l ; _ <- peek l ; done (HLoc l)) h (fun ns h' x => ns = [] /\ aged h h' /\ x = Normal (HLoc l))).
  { eapply twp_look; [exact S|]. eapply twp_look; [exact S|]. apply twp_done. split; [reflexivity|]. split; [apply aged_refl | reflexivity]. }
  assert (Quiet : twp E kernel_special (fun k => TEnter TNoexcept (TPeek l (fun _ => TPeek l (fun _ => TLeave (k (HLoc l)))))) h
    (fun ns h' x => ns = [] /\ aged h h' /\ x = Normal (HLoc l))).
  { intros k K. apply reach_enter. eapply reach_look; [exact S|]. eapply reach_look; [exact S|]. apply reach_leave_noexcept.
    apply reach_here. exists h, (Normal (HLoc l)). split; [reflexivity|]. split; [reflexivity|]. split; [apply aged_refl | reflexivity]. }
  unfold member_run. destruct Cases as [[[->|[->| ->]] ->]|[[->| ->] ->]].
  - rewrite code_12_eq. unfold code_12. rewrite Same. exact Here.
  - rewrite code_32_eq. unfold code_32. rewrite Same. exact Here.
  - rewrite code_44_eq. unfold code_44. rewrite Same. exact Here.
  - rewrite code_34_eq. unfold code_34. rewrite Same. exact Quiet.
  - rewrite code_46_eq. unfold code_46. rewrite Same. exact Quiet.
Qed.
