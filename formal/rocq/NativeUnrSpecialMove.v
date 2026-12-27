(* The move of an object into a new one (`take_goal`).

   What can be moved is a property of the object here alone (`takeable`): each
   part has a value or was moved from. `lies_takeable` gives it for an object
   that stands for a value of the abstract machine, and `hollow_left` says that
   what a move leaves of it owns nothing.

   Acceptance and Context write their move constructors. Their texts are run
   here: the constructor of Acceptance takes the proposition and the revision,
   copies the flag and calls `invalidate` on the source, which assigns the
   proposition Falsity to an object that was moved from; the one of Context
   takes the definitions and the revision and clears the definitions of the
   source. `scoped` is the temporary such an assignment makes (`twp_scoped`):
   it was moved from when its scope ends, so its end gives nothing back. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLogic NativeKernelOrderedTable
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableSource NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues
  NativeUnrSpecialStores NativeUnrSpecialEnd NativeUnrSpecialCode NativeUnrSpecialCopy NativeUnrSpecialEffects.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

(* ------------------------------------------------------------------------ *)
(* Programs, for any table of functions. *)
Section Programs.
Variable E : platform.
Variable enter : bool -> instance -> positive -> list hrv -> tcommand.
(* The end of an object that owns nothing gives nothing back. *)
Definition harmless (w : value) : Prop := forall k K h (R : list note -> tconfig -> Prop),
  reach E enter (TRunning k K h) R -> reach E enter (TRunning (TDelete w k) K h) R.
Lemma harmless_row : forall ws, Forall harmless ws -> forall k K h (R : list note -> tconfig -> Prop),
  reach E enter (TRunning k K h) R -> reach E enter (TRunning (delete_all ws k) K h) R.
Proof.
  intros ws H. induction H as [|w ws Hw _ IH]; intros k K h R G; [exact G|]. cbn [delete_all]. apply Hw. exact (IH _ _ _ _ G).
Qed.
Theorem hollow_harmless : forall w, hollow w -> harmless w.
Proof.
  apply (value_nested (fun w => hollow w -> harmless w)). intros w IH H k K h R G.
  destruct w as [c z|e z|s|c fs|t xs|t [x|]|t e g x|x|i x|[x|]|o|o c z rs|p|p|p i n|p i|c|xs| | |c];
    cbn [children] in IH; try contradiction H; try (apply delete_simple; [exact I | exact G]);
    try (inversion IH as [|y ys F _]; subst; eapply delete_part; [reflexivity | exact (F H _ _ _ _ G)]).
  - apply reach_delete_object. apply harmless_row; [|exact G]. unfold parts. apply Forall_rev.
    destruct (Pos.eq_dec c C_Box) as [->|Ne].
    + change (fs = [(F_own, VUniq None)]) in H. subst fs. constructor; [|constructor].
      intros k0 K0 h0 R0 G0. apply delete_simple; [exact I | exact G0].
    + apply (proj1 (hollow_object _ _ Ne)) in H. destruct H as [_ H]. apply Forall_map in IH. apply Forall_map.
      rewrite Forall_forall in *. intros f I0. exact (IH f I0 (H f I0)).
  - apply delete_vector. apply harmless_row; [|exact G]. apply Forall_rev. apply (proj1 (hollow_vector t xs)) in H.
    rewrite Forall_forall in *. intros x I0. exact (IH x I0 (H x I0)).
  - change (VMap o c z rs = planted o c z (VUniq None)) in H. rewrite H. apply delete_table.
    unfold NativeUnrTableMachine.entries. cbn [flat_map app fst snd rev delete_all].
    apply delete_simple; [exact I|]. apply delete_simple; [exact I | exact G].
Qed.
(* A temporary whose end, when its scope ends, gives nothing back. *)
Lemma twp_scoped : forall A v (m : spot -> tprog A) h n (R : list note -> hstore -> ending A -> Prop), next (autos h) = n ->
  twp E enter (m (top n)) (topped 0 v 0 h) (fun ns h1 x => exists k u g h2, h1 = topped k u g h2 /\ next (autos h2) = n /\
    harmless u /\ R ns (later (S k) h2) x) ->
  twp E enter (scoped v m) h R.
Proof.
  intros A v m h n R <- W k K. unfold scoped, with_auto, destroying. apply reach_begin. apply reach_enter. rewrite pushed_topped.
  change (Auto (at_cell (next (autos h)))) with (top (next (autos h))).
  apply (reach_twp E enter _ _ _ _ _ _ _ W). intros ns h1 x (j & u & g & h2 & -> & N & H & HR).
  destruct x as [a|e]; cbn [lands]; unfold sequel, peek, delete.
  - apply reach_leave_cleanup. eapply reach_look; [exact (settled_top _ _ _ _ _ N)|]. apply H.
    eapply reach_leave_auto; [exact (popped_topped _ _ _ _ _ N)|]. apply reach_here. exists (later (S j) h2), (Normal a).
    split; [reflexivity | rewrite app_nil_r; exact HR].
  - apply reach_unwind_cleanup. eapply reach_look; [exact (settled_top _ _ _ _ _ N)|]. apply H. apply reach_resume.
    eapply reach_unwind_auto; [exact (popped_topped _ _ _ _ _ N)|]. apply reach_here. exists (later (S j) h2), (Thrown e).
    split; [reflexivity | rewrite app_nil_r; exact HR].
Qed.
(* A member of the object that a constructor makes. *)
Lemma reach_fill : forall n c fs f o u gs j g h k K (R : list note -> tconfig -> Prop), next (autos h) = n ->
  field_get f fs = Some o -> field_set f u fs = Some gs ->
  reach E enter (TRunning k K (topped j (VObj c gs) g h)) R ->
  reach E enter (TRunning (TWrite false (member_spot (top n) f) u k) K (topped j (VObj c fs) g h)) R.
Proof.
  intros n c fs f o u gs j g h k K R N G S H. eapply reach_write; [|exact H]. rewrite assign_is.
  exact (putting_top_member n 0 j c fs f o u gs g h N G S).
Qed.
Lemma twp_stored : forall B (b : bool) l o u (f : tprog B) h (Q : list note -> hstore -> ending B -> Prop), settled_at h l o -> fits o u ->
  (forall h', putting (if b then 1 else 0) l u h = Some h' -> twp E enter f h' Q) -> twp E enter (store b l u ;; f) h Q.
Proof.
  intros B b l o u f h Q S Ft W k K. unfold sequel, store. eapply reach_put; [exact S | exact Ft |]. intros h' P _. exact (W h' P k K).
Qed.
Lemma twp_deleted : forall B w (f : tprog B) h (Q : list note -> hstore -> ending B -> Prop), hollow w -> twp E enter f h Q ->
  twp E enter (delete w ;; f) h Q.
Proof. intros B w f h Q H W k K. unfold sequel, delete. apply (hollow_harmless w H). exact (W k K). Qed.
End Programs.

(* ------------------------------------------------------------------------ *)
(* An object that can be moved, as it lies here. *)
Fixpoint takeable (w : value) : Prop :=
  let fields := fix fields (gs : list (sym * value)) : Prop := match gs with
    | [] => True | (_, w) :: gs => takeable w /\ fields gs end in
  match w with
  | VObj c gs => if Pos.eqb c C_Box then exists p, gs = [(F_own, VUniq p)] else declared c gs /\ fields gs
  | VOpt _ (Some w) | VExp _ _ _ w | VUnexpected w | VAlt _ w => takeable w
  | VMap o k z _ => exists p, w = planted o k z (VUniq p)
  | VUniq _ | VInit _ | VMoved | VUninit _ => False
  | _ => True
  end.
Definition takeable_members := fix fields (gs : list (sym * value)) : Prop := match gs with
  | [] => True | (_, w) :: gs => takeable w /\ fields gs end.
Lemma takeable_members_all : forall gs, takeable_members gs <-> Forall (fun g => takeable (snd g)) gs.
Proof.
  induction gs as [|[g w] gs IH]; split; intros H; [constructor | exact I | |].
  - destruct H as [Hw H]. constructor; [exact Hw | exact (proj1 IH H)].
  - inversion H as [|x xs Hw Hs]; subst. split; [exact Hw | exact (proj2 IH Hs)].
Qed.
Lemma takeable_object : forall c gs, c <> C_Box ->
  takeable (VObj c gs) <-> declared c gs /\ Forall (fun g => takeable (snd g)) gs.
Proof.
  intros c gs Ne. transitivity (if Pos.eqb c C_Box then exists p, gs = [(F_own, VUniq p)] else declared c gs /\ takeable_members gs);
    [reflexivity|]. rewrite (proj2 (Pos.eqb_neq c C_Box) Ne), takeable_members_all. reflexivity.
Qed.
Lemma takeable_box : forall gs, takeable (VObj C_Box gs) <-> exists p, gs = [(F_own, VUniq p)].
Proof. intros gs. reflexivity. Qed.
Theorem hollow_takeable : forall w, hollow w -> takeable w.
Proof.
  apply (value_nested (fun w => hollow w -> takeable w)). intros w IH H.
  destruct w as [c z|e z|s|c fs|t xs|t [x|]|t e g x|x|i x|[x|]|o|o c z rs|p|p|p i n|p i|c|xs| | |c];
    cbn [children] in IH; try contradiction H; try exact I; try (inversion IH as [|y ys F _]; subst; exact (F H)).
  - destruct (Pos.eq_dec c C_Box) as [->|Ne].
    + change (fs = [(F_own, VUniq None)]) in H. apply takeable_box. exists None. exact H.
    + apply (hollow_object _ _ Ne) in H. apply (takeable_object _ _ Ne). destruct H as [D H]. split; [exact D|].
      apply Forall_map in IH. rewrite Forall_forall in *. intros f I0. exact (IH f I0 (H f I0)).
  - change (VMap o c z rs = planted o c z (VUniq None)) in H. exists None. exact H.
Qed.
Lemma owner_planted : forall t, exists p, owner_of t = VUniq p.
Proof. intros [|l a k v h r]; eexists; reflexivity. Qed.
Theorem lies_takeable : forall points M v w A, lies points M v w A -> movable v = true -> takeable w.
Proof.
  intros points M. apply (lies_nested points M (fun v w _ => movable v = true -> takeable w));
    try (intros; exact I).
  - intros w H _. exact (hollow_takeable w H).
  - intros v H Mv. destruct v as [k z|e z|s|c fs|t xs|t o|t e g x|x|i x|o|o|o k z rs|[p|]|p|p i n|p i|c|xs| | |k]; try contradiction H;
      try exact I. discriminate Mv.
  - intros _. apply takeable_box. eexists. reflexivity.
  - intros x y a g B _ _ _ _. apply takeable_box. eexists. reflexivity.
  - intros c fs gs A Ne D H Mv. apply (takeable_object _ _ Ne). split; [exact D|]. clear D Ne. cbn [movable] in Mv.
    induction H as [|f v w fs gs B C [_ Hv] H IH]; [constructor|]. cbn [forallb snd] in Mv. apply andb_prop in Mv as [M1 M2].
    constructor; [exact (Hv M1) | exact (IH M2)].
  - intros t v w A [_ H] Mv. exact (H Mv).
  - intros t e b v w A [_ H] Mv. exact (H Mv).
  - intros v w A [_ H] Mv. exact (H Mv).
  - intros i v w A [_ H] Mv. exact (H Mv).
  - intros o k z rs t B _ _ _ _ _ _. destruct (owner_planted t) as [p ->]. exists p. reflexivity.
Qed.
Definition left_members (gs : list (sym * value)) : list (sym * value) := map (fun f => (fst f, left_by (snd f))) gs.
(* What a move leaves owns nothing. *)
Theorem hollow_left : forall w, takeable w -> hollow (left_by w).
Proof.
  apply (value_nested (fun w => takeable w -> hollow (left_by w))). intros w IH H.
  destruct w as [c z|e z|s|c fs|t xs|t [x|]|t e g x|x|i x|[x|]|o|o c z rs|p|p|p i n|p i|c|xs| | |c];
    cbn [children] in IH; try contradiction H; try exact I; try reflexivity; try (inversion IH as [|y ys F _]; subst; exact (F H)).
  destruct (Pos.eq_dec c C_Acceptance) as [->|Na]; [exact emptied_hollow|].
  destruct (Pos.eq_dec c C_Context) as [->|Nc]; [exact empty_context_hollow|].
  rewrite (left_object _ _ Na Nc). destruct (Pos.eq_dec c C_Box) as [->|Nb].
  - apply takeable_box in H. destruct H as [p ->]. reflexivity.
  - apply (takeable_object _ _ Nb) in H. apply (hollow_object _ _ Nb). destruct H as ((D & _) & H). split.
    + split; [rewrite left_names; exact D|]. split; intros ->; contradiction.
    + apply Forall_map in IH. apply Forall_map. cbn [snd]. rewrite Forall_forall in *. intros f I0. exact (IH f I0 (H f I0)).
Qed.
Lemma proposition_left : forall p, proposition p -> proposition (left_by p).
Proof.
  intros p (i & x & -> & Fal). exists i, (left_by x). split; [reflexivity|]. intros y Ey. rewrite (Fal y Ey).
  rewrite (falsity_shown i y Ey). reflexivity.
Qed.
Lemma left_fits : forall w, takeable w -> fits w (left_by w).
Proof.
  intros w H. destruct w as [ | | |c gs| | | | | | | | | | | | | | | | | ]; try exact I.
  destruct (Pos.eq_dec c C_Acceptance) as [->|Na].
  - apply takeable_object in H; [|discriminate]. destruct H as ((_ & Acc & _) & _). destruct (Acc eq_refl) as (p & r & b & -> & _).
    eexists. split; [reflexivity | reflexivity].
  - destruct (Pos.eq_dec c C_Context) as [->|Nc].
    + apply takeable_object in H; [|discriminate]. destruct H as ((_ & _ & Ctx) & _). destruct (Ctx eq_refl) as (ds & r & ->).
      eexists. split; [reflexivity | reflexivity].
    + rewrite (left_object _ _ Na Nc). eexists. split; [reflexivity | apply left_names].
Qed.

(* ------------------------------------------------------------------------ *)
(* Conversions of the texts. *)
Lemma coerce_falsity : coerce kernel_layout conversion_depth (RClass C_Falsity) (VInit []) = Some (VObj C_Falsity []).
Proof. vm_compute. reflexivity. Qed.
Lemma coerce_false : coerce kernel_layout conversion_depth (RClass C_Proposition) (VInit [VObj C_Falsity []]) =
  Some (enc_of_prop Syntax.PFalse).
Proof. vm_compute. reflexivity. Qed.
Lemma coerce_proposition : forall p, proposition p -> coerce kernel_layout conversion_depth (RClass C_Proposition) p = Some p.
Proof. intros p (i & x & -> & _). reflexivity. Qed.
Lemma coerce_shared : forall r, coerce kernel_layout conversion_depth RShared (VShared r) = Some (VShared r).
Proof. reflexivity. Qed.
Lemma coerce_flag : forall b, coerce kernel_layout conversion_depth (RInt KBool) (VBool b) = Some (VBool b).
Proof. intros []; reflexivity. Qed.
Lemma flag_copied : forall batch b, kcopy batch (VBool b) = done (VBool b).
Proof. intros [] []; reflexivity. Qed.
Lemma coerce_definitions : forall ds, coerce kernel_layout conversion_depth (RVec (RClass C_Definition)) (VVec (RClass C_Definition) ds) =
  Some (VVec (RClass C_Definition) ds).
Proof. reflexivity. Qed.
Lemma proposition_proper : forall p, proposition p -> proper p = true.
Proof. intros p (i & x & -> & _). reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* A move out of the object at l. *)
Section Moves.
Variable E : platform.
Local Abbreviation does := (twp E kernel_special).
Definition takes (w : value) : Prop := forall h l, settled_at h l w ->
  does (ktake l w) h (fun ns h' x => ns = [] /\ x = Normal w /\ leaves l (left_by w) h h').
Lemma takes_same : forall w, (forall l, ktake l w = (_ <- peek l ; done w)) -> left_by w = w -> takes w.
Proof.
  intros w Is Lf h l S. rewrite Is, Lf. eapply twp_look; [exact S|]. apply twp_done.
  split; [reflexivity|]. split; [reflexivity | exact (leaves_here h l w S)].
Qed.
Lemma takes_stored : forall w, (forall l, ktake l w = (_ <- peek l ; store false l (left_by w) ;; done w)) -> fits w (left_by w) -> takes w.
Proof.
  intros w Is Ft h l S. rewrite Is. eapply twp_look; [exact S|]. eapply twp_stored; [exact S | exact Ft |]. intros h' P.
  apply twp_done. split; [reflexivity|]. split; [reflexivity | exact (leaves_put _ _ _ _ _ P)].
Qed.
Lemma takes_part : forall w st x (f : value -> value), step_get st w = Some x -> f x = w -> step_set st (left_by x) w = Some (left_by w) ->
  (forall l, ktake l w = (_ <- peek l ; y <- ktake (part_spot l st) x ; done (f y))) -> takes x -> takes w.
Proof.
  intros w st x f G Fx P Is H h l S. rewrite Is. eapply twp_look; [exact S|].
  eapply twp_sequel; [exact (H h _ (settled_part _ _ _ _ _ S G))|]. intros ns h' r (-> & -> & L). apply twp_done.
  split; [reflexivity|]. split; [rewrite Fx; reflexivity | exact (leaves_part _ _ _ _ _ _ _ _ S G P L)].
Qed.
(* The payload temporary has no lifetime beyond the move. Its
   residual goes back into the expression, whose address stays put. *)
Lemma takes_unexpected : forall x, takes x -> takes (VUnexpected x).
Proof.
  intros x Tx h l S. change (ktake l (VUnexpected x)) with
    (_ <- peek l ;
     pair <- with_auto x (fun p => y <- ktake p x ; z <- peek p ; done (y, z)) ;
     store false l (VUnexpected (snd pair)) ;; done (VUnexpected (fst pair))).
  eapply twp_look; [exact S|]. intros k K. unfold sequel, with_auto, peek, done, store.
  apply reach_begin. rewrite pushed_topped. set (n := next (autos h)).
  change (Auto (at_cell n)) with (top n).
  apply (reach_twp E kernel_special _ (ktake (top n) x) _ _ _ _ _
    (Tx _ _ (settled_top n 0 x 0 h eq_refl))).
  intros ns t r (-> & -> & g & j & h1 & P & ->). cbn [lands app].
  rewrite (putting_top n g 0 (left_by x) x 0 h eq_refl) in P. injection P as <-.
  rewrite later_topped.
  eapply reach_look; [exact (settled_top n (j + 0) (left_by x) (g + 0) h eq_refl)|].
  eapply reach_leave_auto; [exact (popped_topped n _ _ _ h eq_refl)|].
  eapply reach_put; [exact (settled_later _ _ _ _ S) | exact I |]. intros h' W _.
  apply reach_here. exists h', (Normal (VUnexpected x)).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  rewrite putting_later in W. destruct (putting _ _ _ h) eqn:Step; [|discriminate].
  injection W as <-. apply leaves_later. exact (leaves_put _ _ _ _ _ Step).
Qed.
(* The members in the order of declaration. *)
Definition take_members (l : spot) := fix fields (fs : list (sym * value)) : tprog (list (sym * value)) := match fs with
  | [] => done []
  | (f, x) :: fs => y <- ktake (member_spot l f) x ; ys <- fields fs ; done ((f, y) :: ys) end.
Lemma take_object : forall l c fs, w_move (kernel_written c) = None ->
  ktake l (VObj c fs) = (_ <- peek l ; ys <- take_members l fs ; done (VObj c ys)).
Proof.
  intros l c fs N. transitivity (_ <- peek l ; match w_move (kernel_written c) with
    | Some i => (r <- call true of_any i [HMove l] ; read r)
    | None => (ys <- take_members l fs ; done (VObj c ys)) end); [reflexivity|].
  rewrite N. reflexivity.
Qed.
Lemma members_taken : forall c gs pre h l, Forall (fun g => takes (snd g)) gs -> NoDup (map fst (pre ++ gs)) ->
  settled_at h l (VObj c (pre ++ gs)) ->
  does (take_members l gs) h (fun ns h' x => ns = [] /\ x = Normal gs /\ leaves l (VObj c (pre ++ left_members gs)) h h').
Proof.
  intros c gs. induction gs as [|[f x] gs IH]; intros pre h l Hs Nd S.
  - apply twp_done. split; [reflexivity|]. split; [reflexivity | exact (leaves_here h l _ S)].
  - inversion Hs as [|? ? Hx Hs']; subst. cbn [snd] in Hx. cbn [take_members].
    pose proof (middle_once f pre gs x Nd) as Nf.
    pose proof (field_get_middle f pre gs x Nf) as G.
    pose proof (field_set_middle f pre gs x (left_by x) Nf) as P.
    eapply twp_sequel; [exact (Hx h _ (settled_member h l c _ f x S G))|]. intros ns h1 r (-> & -> & L1).
    apply (leaves_member h l c _ f x (left_by x) _ h1 S G P) in L1.
    pose proof (leaves_settled h l _ _ h1 S (fits_members c _ _ (middle_names f pre gs x (left_by x))) L1) as S1.
    assert (Eq : forall rest, (pre ++ [(f, left_by x)]) ++ rest = pre ++ (f, left_by x) :: rest) by (intros rest; rewrite <- app_assoc; reflexivity).
    eapply twp_sequel; [apply (IH (pre ++ [(f, left_by x)]) h1 l Hs'); rewrite Eq; [rewrite (middle_names f pre gs x); exact Nd | exact S1]|].
    intros ns h2 r (-> & -> & L2). rewrite Eq in L2. apply twp_done. split; [reflexivity|]. split; [reflexivity|].
    exact (leaves_then _ _ _ _ _ _ (proj2 (proj2 (proj2 S))) L1 L2).
Qed.

(* ------------------------------------------------------------------------ *)
(* Acceptance::invalidate on an object whose proposition was moved from. *)
Lemma flag_given : forall l m b c, kgive l (VBool b) m (VBool c) = (_ <- peek m ; store false l (VBool c)).
Proof. intros l m b []; reflexivity. Qed.
Lemma flag_assigned : forall h l b c, settled_at h l (VBool b) ->
  does (kassign l (HVal (VBool c))) h (fun ns h' x => ns = [] /\ x = Normal (HLoc l) /\ leaves l (VBool c) h h').
Proof.
  intros h l b c S. change (kassign l (HVal (VBool c))) with
    (scoped (VBool c) (fun m => old <- peek l ; kgive l old m (VBool c) ;; done (HLoc l))).
  apply (twp_scoped E kernel_special _ _ _ h _ _ eq_refl). pose proof (settled_topped 0 (VBool c) 0 _ _ _ S) as S1.
  eapply twp_look; [exact S1|]. rewrite flag_given. intros k K. unfold sequel, peek, store, done.
  eapply reach_look; [exact (settled_top _ _ _ _ _ eq_refl)|]. eapply reach_put; [exact S1 | exact I |]. intros h' P _.
  rewrite putting_topped in P by exact (proj1 (proj2 (proj2 S))). destruct (putting _ l (VBool c) h) as [h1|] eqn:P1; [|discriminate].
  injection P as <-. apply reach_here. exists (topped 0 (VBool c) 0 h1), (Normal (HLoc l)). split; [reflexivity|].
  exists 0, (VBool c), 0, h1. split; [reflexivity|]. split; [exact (proj1 (putting_clocks _ _ _ _ _ P1))|].
  split; [apply hollow_harmless; exact I|]. split; [reflexivity|]. split; [reflexivity|]. apply leaves_later. exact (leaves_put _ _ _ _ _ P1).
Qed.
(* give, for two objects whose class writes no move assignment. *)
Definition give_members (l m : spot) := fix fields (olds fs : list (sym * value)) {struct fs} : tprog unit := match fs, olds with
  | [], [] => done tt
  | (g, x) :: fs, (f, o) :: olds =>
      if Pos.eqb f g then kgive (member_spot l f) o (member_spot m g) x ;; fields olds fs else fault Construct
  | _, _ => fault Construct end.
Lemma give_object : forall l m c olds fs, w_move_assign (kernel_written c) = None ->
  kgive l (VObj c olds) m (VObj c fs) = (_ <- peek m ; give_members l m olds fs).
Proof.
  intros l m c olds fs N. transitivity (_ <- peek m ; if Pos.eqb c c then match w_move_assign (kernel_written c) with
    | Some i => (_ <- call true of_any i [HLoc l; HMove m] ; done tt)
    | None => give_members l m olds fs end else fault Construct); [reflexivity|].
  rewrite Pos.eqb_refl, N. reflexivity.
Qed.
Definition falsity : value := VObj C_Falsity [].
Lemma false_is : enc_of_prop Syntax.PFalse = VObj C_Proposition [(F_node, VAlt 5 falsity)].
Proof. reflexivity. Qed.
Lemma false_hollow : hollow (enc_of_prop Syntax.PFalse).
Proof.
  assert (N : C_Acceptance <> C_Box) by discriminate. pose proof (proj2 (proj1 (hollow_object _ _ N) emptied_hollow)) as H.
  inversion H as [|g gs Hp _]; subst. exact Hp.
Qed.
Lemma give_alternative : forall l m i o j x, kgive l (VAlt i o) m (VAlt j x) = (_ <- peek m ;
  if Nat.eqb i j then kgive (part_spot l (PAlt i)) o (part_spot m (PAlt i)) x
  else delete (VAlt i o) ;; w <- ktake m (VAlt j x) ; store true l w).
Proof. reflexivity. Qed.
Lemma take_falsity : forall l, ktake l (VAlt 5 falsity) = (_ <- peek l ; _ <- peek (part_spot l (PAlt 5)) ; done (VAlt 5 falsity)).
Proof. reflexivity. Qed.
Lemma give_false : forall l m i y, kgive l (VObj C_Proposition [(F_node, VAlt i y)]) m (enc_of_prop Syntax.PFalse) =
  (_ <- peek m ; kgive (member_spot l F_node) (VAlt i y) (member_spot m F_node) (VAlt 5 falsity) ;; done tt).
Proof. reflexivity. Qed.
Lemma give_falsity : forall l m, kgive l falsity m falsity = (_ <- peek m ; done tt).
Proof. reflexivity. Qed.
Lemma false_given : forall h l m p, settled_at h l p -> settled_at h m (enc_of_prop Syntax.PFalse) -> proposition p -> hollow p ->
  does (kgive l p m (enc_of_prop Syntax.PFalse)) h (fun ns h' x => ns = [] /\ x = Normal tt /\
    exists n, putting n l (enc_of_prop Syntax.PFalse) h = Some h').
Proof.
  intros h l m p S Sm (i & y & -> & Fal) H. rewrite give_false. eapply twp_look; [exact Sm|].
  pose proof (settled_member h m C_Proposition [(F_node, VAlt 5 falsity)] F_node _ Sm eq_refl) as Smn.
  pose proof (settled_part h _ (PAlt 5) _ falsity Smn eq_refl) as Sma.
  apply (twp_sequel E kernel_special _ _ _ _ _ (fun ns h' x => ns = [] /\ x = Normal tt /\
    exists n, putting n l (enc_of_prop Syntax.PFalse) h = Some h')).
  2: { intros ns h' x (-> & -> & P). apply twp_done. auto. }
  rewrite give_alternative. eapply twp_look; [exact Smn|]. destruct (Nat.eqb_spec i 5) as [->|Ne].
  - (* it holds Falsity already *)
    rewrite (Fal falsity eq_refl) in *. rewrite give_falsity. eapply twp_look; [exact Sma|]. apply twp_done.
    split; [reflexivity|]. split; [reflexivity|]. exists 0. destruct S as (F & _ & _ & V). exact (putting_same _ _ _ F V).
  - (* the old alternative ends, then the new one is there *)
    apply twp_deleted.
    { apply hollow_object in H; [|discriminate]. destruct H as [_ H]. inversion H as [|? ? Hy _]; subst. exact Hy. }
    rewrite take_falsity. intros k K. unfold sequel, peek, done, store. eapply reach_look; [exact Smn|].
    eapply reach_look; [exact Sma|].
    eapply reach_put; [exact (settled_member h l C_Proposition [(F_node, VAlt i y)] F_node _ S eq_refl) | exact I |]. intros h' P _.
    rewrite (putting_member _ _ _ _ _ F_node _ _ S eq_refl) in P. cbn [field_set Pos.eqb] in P.
    apply reach_here. exists h', (Normal tt). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. eexists. exact P.
Qed.
Lemma falsity_assigned : forall h l p, settled_at h l p -> proposition p -> hollow p ->
  does (kassign l (HVal (enc_of_prop Syntax.PFalse))) h
    (fun ns h' x => ns = [] /\ x = Normal (HLoc l) /\ leaves l (enc_of_prop Syntax.PFalse) h h').
Proof.
  intros h l p S Pr H. change (kassign l (HVal (enc_of_prop Syntax.PFalse))) with (scoped (enc_of_prop Syntax.PFalse)
    (fun m => old <- peek l ; kgive l old m (enc_of_prop Syntax.PFalse) ;; done (HLoc l))).
  apply (twp_scoped E kernel_special _ _ _ h _ _ eq_refl). pose proof (settled_topped 0 (enc_of_prop Syntax.PFalse) 0 _ _ _ S) as S1.
  eapply twp_look; [exact S1|].
  eapply twp_sequel; [exact (false_given _ l _ p S1 (settled_top _ 0 _ 0 h eq_refl) Pr H)|].
  intros ns h' r (-> & -> & n & P). rewrite putting_topped in P by exact (proj1 (proj2 (proj2 S))).
  destruct (putting n l _ h) as [h1|] eqn:P1; [|discriminate]. injection P as <-. apply twp_done.
  eexists 0, _, 0, h1. split; [reflexivity|]. split; [exact (proj1 (putting_clocks _ _ _ _ _ P1))|]. split; [exact (hollow_harmless _ _ _ false_hollow)|].
  split; [reflexivity|]. split; [reflexivity|]. apply leaves_later. exact (leaves_put _ _ _ _ _ P1).
Qed.
Theorem invalidate_does : forall batch T h l p r b, settled_at h l (VObj C_Acceptance (acceptance_members p r b)) ->
  proposition p -> hollow p ->
  does (special_body batch T 40%positive [HLoc l]) h (fun ns h' x => ns = [] /\ x = Normal (HVal VUnit) /\ leaves l emptied h h').
Proof.
  intros batch T h l p r b S Pr Hp. pose proof (proj2 (proj2 (proj2 S))) as V.
  rewrite code_40_eq. intros k K. unfold code_40. apply reach_enter.
  pose proof (settled_member h l _ _ F_valid _ S eq_refl) as Sv.
  apply (reach_twp E kernel_special _ _ _ _ _ _ _ (flag_assigned h _ b false Sv)). intros ns h1 x (-> & -> & L1). cbn [lands app].
  apply (leaves_member h l _ _ F_valid _ _ (acceptance_members p r false) h1 S eq_refl eq_refl) in L1.
  pose proof (leaves_members h l _ _ _ h1 S L1 eq_refl) as S1.
  pose proof (settled_member h1 l _ _ F_revision _ S1 eq_refl) as Sr.
  eapply reach_have; [exact Sr | reflexivity |]. cbv beta iota.
  eapply reach_put; [exact Sr | exact I |]. intros h2 P2 _.
  pose proof (leaves_member h1 l _ _ F_revision _ _ (acceptance_members p None false) h2 S1 eq_refl eq_refl (leaves_put _ _ _ _ _ P2)) as L2.
  pose proof (leaves_members h1 l _ _ _ h2 S1 L2 eq_refl) as S2.
  rewrite coerce_falsity. cbv beta iota delta [obtain done]. rewrite coerce_false. cbv beta iota.
  pose proof (settled_member h2 l _ _ F_proposition_ _ S2 eq_refl) as Sp.
  apply (reach_twp E kernel_special _ _ _ _ _ _ _ (falsity_assigned h2 _ p Sp Pr Hp)). intros ns h3 x (-> & -> & L3). cbn [lands app].
  apply (leaves_member h2 l _ _ F_proposition_ _ _ (acceptance_members (enc_of_prop Syntax.PFalse) None false) h3 S2 eq_refl eq_refl) in L3.
  apply reach_leave_noexcept. apply reach_here. exists h3, (Normal (HVal VUnit)). split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. exact (leaves_then _ _ _ _ _ _ V (leaves_then _ _ _ _ _ _ V L1 L2) L3).
Qed.

(* ------------------------------------------------------------------------ *)
(* The move constructors of Acceptance and Context, each making its object in
   the newest automatic place, member by member. *)
Lemma takes_vector : forall t xs, takes (VVec t xs).
Proof. intros t xs. apply takes_stored; [reflexivity | exact I]. Qed.
Lemma takes_shared : forall r, takes (VShared r).
Proof. intros r. apply takes_stored; [reflexivity | exact I]. Qed.
Theorem accepted_moved : forall batch T h m p r b, takes p -> takeable p -> proposition p ->
  settled_at h m (VObj C_Acceptance (acceptance_members p r b)) ->
  does (special_body batch T 33%positive [HMove m]) h (fun ns h' x => ns = [] /\
    x = Normal (HVal (VObj C_Acceptance (acceptance_members p r b))) /\ leaves m emptied h h').
Proof.
  intros batch T h m p r b Tp Tk Pr S. pose proof (proj2 (proj2 (proj2 S))) as V. pose proof (proj1 (proj2 (proj2 S))) as O.
  rewrite code_33_eq. intros k K. unfold code_33. apply reach_enter. apply reach_begin. rewrite pushed_topped.
  change (Auto (at_cell (next (autos h)))) with (top (next (autos h))). set (n := next (autos h)) in *.
  cbv beta iota delta [obtain sequel load].
  (* proposition_(std::move(other.proposition_)) *)
  match goal with |- context [topped 0 ?v 0 h] => set (t0 := v) end.
  pose proof (settled_topped 0 t0 0 _ _ _ S) as S0.
  eapply reach_have; [exact (settled_member _ m _ _ F_proposition_ p S0 eq_refl) | exact (proposition_proper p Pr) |].
  apply (reach_twp E kernel_special _ (ktake (member_spot m F_proposition_) p) _ _ _ _ _
    (Tp _ _ (settled_member _ m _ _ F_proposition_ p S0 eq_refl))). intros ns h1 x (-> & -> & L1). cbn [lands app].
  apply (leaves_member _ m _ _ F_proposition_ _ _ (acceptance_members (left_by p) r b) h1 S0 eq_refl eq_refl) in L1.
  destruct (leaves_topped _ _ _ _ _ _ _ O L1) as (j1 & a1 & -> & La1 & N1). clear L1.
  pose proof (leaves_members h m _ _ _ a1 S La1 eq_refl) as S1.
  rewrite (coerce_proposition p Pr). cbv beta iota. unfold t0.
  eapply reach_fill; [exact N1 | reflexivity | reflexivity |]. apply reach_enter.
  match goal with |- context [topped j1 ?v 0 a1] => set (t1 := v) end.
  (* revision(std::move(other.revision)) *)
  pose proof (settled_topped j1 t1 0 _ _ _ S1) as S1'.
  eapply reach_have; [exact (settled_member _ m _ _ F_revision _ S1' eq_refl) | reflexivity |].
  apply (reach_twp E kernel_special _ (ktake (member_spot m F_revision) (VShared r)) _ _ _ _ _
    (takes_shared r _ _ (settled_member _ m _ _ F_revision _ S1' eq_refl))). intros ns h2 x (-> & -> & L2). cbn [lands app].
  apply (leaves_member _ m _ _ F_revision _ _ (acceptance_members (left_by p) None b) h2 S1' eq_refl eq_refl) in L2.
  destruct (leaves_topped _ _ _ _ _ _ _ (proj1 (proj2 (proj2 S1))) L2) as (j2 & a2 & -> & La2 & N2). clear L2.
  pose proof (leaves_members a1 m _ _ _ a2 S1 La2 eq_refl) as S2. rewrite N1 in N2.
  rewrite coerce_shared. cbv beta iota. unfold t1.
  eapply reach_fill; [exact N2 | reflexivity | reflexivity |]. apply reach_enter.
  match goal with |- context [topped j2 ?v 0 a2] => set (t2 := v) end.
  (* valid(other.valid) *)
  pose proof (settled_topped j2 t2 0 _ _ _ S2) as S2'.
  eapply reach_have; [exact (settled_member _ m _ _ F_valid _ S2' eq_refl) | reflexivity |].
  cbv beta. change (copy kernel_written kernel_shape batch (VBool b)) with (kcopy batch (VBool b)). rewrite flag_copied.
  unfold done at 1. rewrite coerce_flag. cbv beta iota. unfold t2.
  eapply reach_fill; [exact N2 | reflexivity | reflexivity |]. apply reach_enter.
  match goal with |- context [topped j2 ?v 0 a2] => set (t3 := v) end.
  (* other.invalidate(); *)
  pose proof (settled_topped j2 t3 0 _ _ _ S2) as S3.
  eapply reach_look; [exact S3|]. cbv beta iota delta [same_class Pos.eqb].
  eapply special_called; [reflexivity | exact (invalidate_does batch of_any _ m _ _ _ S3 (proposition_left p Pr) (hollow_left p Tk)) |].
  intros ns h3 x (-> & -> & L3). cbn [lands app].
  assert (O2 : outer (next (autos a2)) m) by exact (proj1 (proj2 (proj2 S2))).
  destruct (leaves_topped _ _ _ _ _ _ _ O2 L3) as (j3 & a3 & -> & La3 & N3). rewrite N2 in N3.
  eapply reach_look; [exact (settled_top n j3 t3 0 a3 N3)|]. do 3 apply reach_leave_cleanup.
  eapply reach_leave_auto; [exact (popped_topped n j3 t3 0 a3 N3)|]. apply reach_leave_noexcept. apply reach_here.
  exists (later (Datatypes.S j3) a3), (Normal (HVal t3)). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  apply leaves_later. exact (leaves_then _ _ _ _ _ _ V (leaves_then _ _ _ _ _ _ V La1 La2) La3).
Qed.
Lemma empty_context_is : enc_context [] None = VObj C_Context [(F_definitions, VVec (RClass C_Definition) []); (F_revision, VShared None)].
Proof. reflexivity. Qed.
Theorem context_moved : forall batch T h m ds r,
  settled_at h m (VObj C_Context [(F_definitions, VVec (RClass C_Definition) ds); (F_revision, VShared r)]) ->
  does (special_body batch T 45%positive [HMove m]) h (fun ns h' x => ns = [] /\
    x = Normal (HVal (VObj C_Context [(F_definitions, VVec (RClass C_Definition) ds); (F_revision, VShared r)])) /\
    leaves m (enc_context [] None) h h').
Proof.
  intros batch T h m ds r S. pose proof (proj2 (proj2 (proj2 S))) as V. pose proof (proj1 (proj2 (proj2 S))) as O.
  rewrite code_45_eq. intros k K. unfold code_45. apply reach_enter. apply reach_begin. rewrite pushed_topped.
  change (Auto (at_cell (next (autos h)))) with (top (next (autos h))). set (n := next (autos h)) in *.
  cbv beta iota delta [obtain sequel load].
  (* definitions_(std::move(other.definitions_)) *)
  match goal with |- context [topped 0 ?v 0 h] => set (t0 := v) end.
  pose proof (settled_topped 0 t0 0 _ _ _ S) as S0.
  pose proof (settled_member _ m _ _ F_definitions _ S0 eq_refl) as Sd0. eapply reach_have; [exact Sd0 | reflexivity |].
  apply (reach_twp E kernel_special _ (ktake (member_spot m F_definitions) (VVec (RClass C_Definition) ds)) _ _ _ _ _
    (takes_vector _ _ _ _ Sd0)). intros ns h1 x (-> & -> & L1). cbn [lands app].
  apply (leaves_member _ m _ _ F_definitions _ _ [(F_definitions, VVec (RClass C_Definition) []); (F_revision, VShared r)] h1 S0 eq_refl eq_refl) in L1.
  destruct (leaves_topped _ _ _ _ _ _ _ O L1) as (j1 & a1 & -> & La1 & N1). clear L1.
  pose proof (leaves_members h m _ _ _ a1 S La1 eq_refl) as S1.
  rewrite coerce_definitions. cbv beta iota. unfold t0.
  eapply reach_fill; [exact N1 | reflexivity | reflexivity |]. apply reach_enter.
  match goal with |- context [topped j1 ?v 0 a1] => set (t1 := v) end.
  (* revision_(std::move(other.revision_)) *)
  pose proof (settled_topped j1 t1 0 _ _ _ S1) as S1'.
  pose proof (settled_member _ m _ _ F_revision _ S1' eq_refl) as Sr1. eapply reach_have; [exact Sr1 | reflexivity |].
  apply (reach_twp E kernel_special _ (ktake (member_spot m F_revision) (VShared r)) _ _ _ _ _ (takes_shared r _ _ Sr1)).
  intros ns h2 x (-> & -> & L2). cbn [lands app].
  apply (leaves_member _ m _ _ F_revision _ _ [(F_definitions, VVec (RClass C_Definition) []); (F_revision, VShared None)] h2 S1' eq_refl eq_refl) in L2.
  destruct (leaves_topped _ _ _ _ _ _ _ (proj1 (proj2 (proj2 S1))) L2) as (j2 & a2 & -> & La2 & N2). clear L2.
  pose proof (leaves_members a1 m _ _ _ a2 S1 La2 eq_refl) as S2. rewrite N1 in N2.
  rewrite coerce_shared. cbv beta iota. unfold t1.
  eapply reach_fill; [exact N2 | reflexivity | reflexivity |]. apply reach_enter.
  match goal with |- context [topped j2 ?v 0 a2] => set (t2 := v) end.
  (* other.definitions_.clear(); *)
  pose proof (settled_topped j2 t2 0 _ _ _ S2) as S2'.
  pose proof (settled_member _ m _ _ F_definitions _ S2' eq_refl) as Sd2. eapply reach_have; [exact Sd2 | reflexivity |]. cbv beta iota.
  eapply reach_put; [exact Sd2 | exact I |]. intros h3 P3 _.
  pose proof (leaves_member _ m _ _ F_definitions _ _ [(F_definitions, VVec (RClass C_Definition) []); (F_revision, VShared None)] h3 S2' eq_refl eq_refl
    (leaves_put _ _ _ _ _ P3)) as L3.
  assert (O2 : outer (next (autos a2)) m) by exact (proj1 (proj2 (proj2 S2))).
  destruct (leaves_topped _ _ _ _ _ _ _ O2 L3) as (j3 & a3 & -> & La3 & N3). rewrite N2 in N3.
  apply (hollow_harmless E kernel_special (VVec (RClass C_Definition) []) I). cbv beta.
  eapply reach_look; [exact (settled_top n j3 t2 0 a3 N3)|]. do 2 apply reach_leave_cleanup.
  eapply reach_leave_auto; [exact (popped_topped n j3 t2 0 a3 N3)|]. apply reach_leave_noexcept. apply reach_here.
  exists (later (Datatypes.S j3) a3), (Normal (HVal t2)). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  rewrite empty_context_is. apply leaves_later. exact (leaves_then _ _ _ _ _ _ V (leaves_then _ _ _ _ _ _ V La1 La2) La3).
Qed.

(* ------------------------------------------------------------------------ *)
(* The move of any object. *)
Lemma take_written : forall l c fs i, w_move (kernel_written c) = Some i ->
  ktake l (VObj c fs) = (_ <- peek l ; r <- call true of_any i [HMove l] ; read r).
Proof.
  intros l c fs i N. transitivity (_ <- peek l ; match w_move (kernel_written c) with
    | Some i => (r <- call true of_any i [HMove l] ; read r)
    | None => (ys <- take_members l fs ; done (VObj c ys)) end); [reflexivity|].
  rewrite N. reflexivity.
Qed.
Lemma takes_called : forall c fs i, w_move (kernel_written c) = Some i -> is_special i = true ->
  (forall h l, settled_at h l (VObj c fs) -> does (special_body true of_any i [HMove l]) h
     (fun ns h' x => ns = [] /\ x = Normal (HVal (VObj c fs)) /\ leaves l (left_by (VObj c fs)) h h')) ->
  takes (VObj c fs).
Proof.
  intros c fs i N Sp W h l S. rewrite (take_written l c fs i N). eapply twp_look; [exact S|]. intros k K. unfold sequel, call.
  eapply special_called; [exact Sp | exact (W h l S) |]. intros ns h' x (-> & -> & L). cbn [lands app read]. unfold done.
  apply reach_here. exists h', (Normal (VObj c fs)). auto.
Qed.
Lemma moves_nothing_written : forall c, c <> C_Acceptance -> c <> C_Context -> w_move (kernel_written c) = None.
Proof.
  intros c Na Nc. destruct (Pos.eq_dec c 7) as [->|N]; [rewrite kernel_written_box; reflexivity|].
  rewrite (kernel_written_other c N Na Nc). reflexivity.
Qed.
Theorem take_does : forall w, takeable w -> takes w.
Proof.
  apply (value_nested (fun w => takeable w -> takes w)). intros w IH H.
  destruct w as [c z|e z|s|c fs|t xs|t [x|]|t e g x|x|i x|[x|]|o|o c z rs|p|p|p i n|p i|c|xs| | |c];
    cbn [children] in IH; try contradiction H; try (apply takes_same; reflexivity).
  - apply takes_stored; [reflexivity | exact I].
  - (* an object *)
    destruct (Pos.eq_dec c C_Acceptance) as [->|Na].
    { apply takeable_object in H; [|discriminate]. destruct H as ((_ & Acc & _) & H). destruct (Acc eq_refl) as (p & r & b & -> & Pr).
      cbn [acceptance_members map snd] in IH, H. inversion IH as [|? ? Hp _]; subst. inversion H as [|? ? Tp _]; subst. cbn [snd] in Tp.
      apply (takes_called _ _ 33%positive); [rewrite kernel_written_acceptance; reflexivity | reflexivity |].
      intros h l S. rewrite left_acceptance. exact (accepted_moved true of_any h l p r b (Hp Tp) Tp Pr S). }
    destruct (Pos.eq_dec c C_Context) as [->|Nc].
    { apply takeable_object in H; [|discriminate]. destruct H as ((_ & _ & Ctx) & _). destruct (Ctx eq_refl) as (ds & r & ->).
      apply (takes_called _ _ 45%positive); [rewrite kernel_written_context; reflexivity | reflexivity |].
      intros h l S. rewrite left_context. exact (context_moved true of_any h l ds r S). }
    assert (G : Forall (fun g => takes (snd g)) fs /\ NoDup (map fst fs)).
    { destruct (Pos.eq_dec c C_Box) as [->|Nb].
      - apply takeable_box in H. destruct H as [p ->]. split; [|repeat constructor; intros []]. constructor; [|constructor].
        apply takes_stored; [reflexivity | exact I].
      - apply (takeable_object _ _ Nb) in H. destruct H as ((D & _) & H). split; [|exact D]. apply Forall_map in IH.
        rewrite Forall_forall in *. intros f I0. exact (IH f I0 (H f I0)). }
    destruct G as [G D]. intros h l S. rewrite (take_object l c fs (moves_nothing_written c Na Nc)), (left_object c fs Na Nc).
    eapply twp_look; [exact S|]. eapply twp_sequel; [exact (members_taken c fs [] h l G D S)|].
    intros ns h' x (-> & -> & L). apply twp_done. split; [reflexivity|]. split; [reflexivity | exact L].
  - apply takes_stored; [reflexivity | exact I].
  - inversion IH as [|? ? Hx _]; subst.
    exact (takes_part (VOpt t (Some x)) PSome x (fun y => VOpt t (Some y)) eq_refl eq_refl eq_refl (fun l => eq_refl) (Hx H)).
  - inversion IH as [|? ? Hx _]; subst. destruct g.
    + exact (takes_part (VExp t e true x) PSome x (VExp t e true) eq_refl eq_refl eq_refl (fun l => eq_refl) (Hx H)).
    + exact (takes_part (VExp t e false x) PError x (VExp t e false) eq_refl eq_refl eq_refl (fun l => eq_refl) (Hx H)).
  - inversion IH as [|? ? Hx _]; subst. exact (takes_unexpected x (Hx H)).
  - inversion IH as [|? ? Hx _]; subst.
    refine (takes_part (VAlt i x) (PAlt i) x (VAlt i) _ eq_refl _ (fun l => eq_refl) (Hx H)); cbn; rewrite Nat.eqb_refl; reflexivity.
  - apply takes_stored; [reflexivity | exact I].
  - apply takes_stored; [reflexivity | exact I].
Qed.
End Moves.

Theorem take_goal_holds : take_goal.
Proof.
  intros points E h l v w A S St Mv. apply stands_lies in St.
  eapply twp_mono; [exact (take_does E w (lies_takeable _ _ _ _ _ St Mv) h l S)|]. intros ns h' x (-> & -> & L).
  split; [reflexivity|]. split; [reflexivity|]. exact (leaves_put_at l _ h h' (proj2 (proj2 (proj2 S))) L).
Qed.
