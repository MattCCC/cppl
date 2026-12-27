(* The two copy assignments construct a temporary before replacing any
   member. In Acceptance the temporary holds the proposition only, so the
   revision and the flag are read after the replacement. Context moves
   the whole temporary through its written assignment. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLogic NativeKernelOrderedTable
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableSource NativeUnrTableLogic NativeUnrTableNames
  NativeUnrTableTree.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals
  NativeUnrSpecialValues NativeUnrSpecialStores NativeUnrSpecialEnd NativeUnrSpecialCode
  NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove NativeUnrSpecialGive
  NativeUnrSpecialBoxAssign.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

(* A copy which actually returned can be moved. A failed copy
   may have encountered a null Box before inspecting other fields. *)
Theorem copy_movable : forall points M v w A, lies points M v w A ->
  copying v = CopyOk -> movable v = true.
Proof.
  intros points M. apply (lies_nested points M (fun v _ _ => copying v = CopyOk -> movable v = true));
    try (intros; reflexivity).
  - intros v H C. destruct v as [ | | | | | | | | | | | |[p|]| | | | | | | | ]; try contradiction H;
      try reflexivity; discriminate C.
  - intros c fs gs A _ _ Ms C. change (copying_fields fs = CopyOk) in C.
    cbn [movable]. induction Ms as [|f v w fs gs B A [_ H] Ms IH]; [reflexivity|].
    cbn [copying_fields] in C. destruct (copying v) eqn:Cv; try discriminate C.
    cbn [forallb snd]. rewrite (H eq_refl), (IH C). reflexivity.
  - intros t v w A [_ H] C. exact (H C).
  - intros t e b v w A [_ H] C. exact (H C).
  - intros v w A [_ H] C. exact (H C).
  - intros i v w A [_ H] C. exact (H C).
Qed.

(* A fresh copy may own other cells and the interpretation of a
   pointer need not be unique. Neither changes whether the object
   can be installed by the assignment of this class. *)
Section Compatible.
Variable points : place -> place -> Prop.
Definition compatible (v w : value) : Prop := copying v = CopyOk ->
  forall N w' B, lies points N v w' B -> forall old, alike old w -> alike old w'.
Lemma compatible_members : forall fs gs A, members (fun v w _ => compatible v w) fs gs A ->
  copying_fields fs = CopyOk ->
  forall N gs' B, members (lies points N) fs gs' B ->
  forall os, alike_members os gs -> alike_members os gs'.
Proof.
  intros fs gs A Ms. induction Ms as [|f v w fs gs C D H Ms IH]; intros Cpy N gs' B Ms' os Al.
  - inversion Ms'. exact Al.
  - cbn [copying_fields] in Cpy. destruct (copying v) eqn:Cv; try discriminate Cpy.
    inversion Ms' as [|f' v' w' fs' gs0 C' D' L Rest]; subst.
    destruct os as [|[g old] os]; [contradiction Al|]. destruct Al as (-> & A1 & A2).
    split; [reflexivity|]. split; [exact (H Cv N _ _ L old A1)|exact (IH Cpy N _ _ Rest os A2)].
Qed.

Local Ltac discriminate_scalar Al :=
  let Eq := fresh "Bad" in destruct Al as [Eq _]; discriminate Eq.
Local Ltac scalar_address :=
  match goal with
  | Al : alike ?old ?w |- _ =>
      let S := fresh "Simple" in
      pose proof (converted_simple old w eq_refl (alike_scalar old w eq_refl Al)) as S;
      destruct old as [ | | | | |? [?|]| | | | | | | | | | | | | | | ];
      try discriminate S; destruct Al as [_ Ad]; try discriminate Ad;
      split; reflexivity
  end.
Theorem compatible_copy : forall M v w A, lies points M v w A -> compatible v w.
Proof.
  intros M. apply (lies_nested points M (fun v w _ => compatible v w)).
  - intros w _ C. discriminate C.
  - intros v H C N w' B L old Al.
    destruct v as [ | | | | | | | | | | | |[p|]| | | | | | | | ]; try contradiction H;
      inversion L; subst; exact Al.
  - intro C. discriminate C.
  - intros x y a g A _ _ _ C N w' B L old Al.
    inversion L as [|v' H| |x' y' a' g' A'|c fs gs A0 Ne| | | | | | | | | | |]; subst;
      [contradiction H| |contradiction Ne; reflexivity].
    destruct old as [ | | |c os| |? [?|]| | | | | | | | | | | | | | | ]; try discriminate_scalar Al.
    destruct os as [|[f u] os]; [contradiction (proj2 Al)|]. destruct Al as [-> [-> [U Arest]]].
    destruct u as [ | | | | |? [?|]| | | | | | | | | | | | | | | ]; try discriminate_scalar U.
    exact (conj eq_refl (conj eq_refl (conj U Arest))).
  - intros c fs gs A Ne _ Ms C N w' B L old Al.
    destruct (lies_of_object points N c fs w' B Ne L) as (gs' & -> & _ & Ms').
    destruct old as [ | | |d os| |? [?|]| | | | | | | | | | | | | | | ]; try discriminate_scalar Al.
    rewrite alike_object in Al |- *. destruct Al as [Eq Ak]. split; [exact Eq|].
    refine (compatible_members fs gs A _ C N gs' B Ms' os Ak).
    revert Ms. apply members_mono. intros v w X _ [_ H]. exact H.
  - intros t vs ws A _ C N w' B L old Al.
    inversion L as [|v' H| | | | | | | | | | | | | |]; subst; [contradiction H|].
    destruct old as [ | | | | |? [?|]| | | | | | | | | | | | | | | ]; try exact Al; discriminate_scalar Al.
  - intros t C N w' B L old Al.
    inversion L as [|v' H| | | | | | | | | | | | | |]; subst; [contradiction H|exact Al].
  - intros t v w A [_ H] C N w' B L old Al.
    inversion L as [|v' F| | | | | |t' v' x A' Lx| | | | | | | |]; subst; [contradiction F|].
    destruct old as [ | | | | |u [o|]| | | | | | | | | | | | | | | ]; try discriminate_scalar Al; [|exact I].
    split; [exact (proj1 Al)|exact (H C N _ _ Lx o (proj2 Al))].
  - intros t e g v w A [_ H] C N w' B L old Al.
    inversion L as [|v' F| | | | | | |t' e' g' v' x A' Lx| | | | | | |]; subst; [contradiction F|].
    destruct old as [ | | | | |? [?|]|t0 e0 b o| | | | | | | | | | | | | | ]; try discriminate_scalar Al.
    cbn [alike] in Al |- *. destruct (Bool.eqb b g); [|exact I]. destruct Al as (E1 & E2 & Al).
    exact (conj E1 (conj E2 (H C N _ _ Lx o Al))).
  - intros v w A _ C N w' B L old Al.
    destruct old as [ | | | | |? [?|]| | | | | | | | | | | | | | | ]; discriminate_scalar Al.
  - intros i v w A [_ H] C N w' B L old Al.
    destruct (lies_of_alternative points N i v w' B L) as (x & -> & Lx).
    destruct old as [ | | | | |? [?|]| | |j o| | | | | | | | | | | | ]; try discriminate_scalar Al.
    cbn [alike] in Al |- *. destruct (Nat.eqb j i); [exact (H C N _ _ Lx o Al)|exact I].
  - intros o k z rs t A _ _ _ _ _ C N w' B L old Al.
    inversion L as [|v' H| | | | | | | | | | | | | |]; subst; [contradiction H|].
    destruct old as [ | | | | |? [?|]| | | | | | | | | | | | | | | ]; try exact Al; discriminate_scalar Al.
  - intros p q _ C N w' B L old Al.
    inversion L as [|v' H| | | | | | | | | | | | | |]; subst; [contradiction H|].
    scalar_address.
  - intros p q _ C N w' B L old Al.
    inversion L as [|v' H| | | | | | | | | | | | | |]; subst; [contradiction H|].
    scalar_address.
  - intros p q i n _ C N w' B L old Al.
    inversion L as [|v' H| | | | | | | | | | | | | |]; subst; [contradiction H|].
    scalar_address.
  - intros p q i _ C N w' B L old Al.
    inversion L as [|v' H| | | | | | | | | | | | | |]; subst; [contradiction H|].
    scalar_address.
Qed.
End Compatible.

Section Assignments.
Variable E : platform.
Local Abbreviation runs := (twp E kernel_special).
Local Abbreviation acceptance p r b := (VObj C_Acceptance (acceptance_members p r b)).
Local Abbreviation context_object ds r := (VObj C_Context (context_members ds r)).

Lemma revision_copied_over : forall h l m r0 r,
  settled_at h l (VShared r0) -> settled_at h m (VShared r) ->
  runs (kassign l (HLoc m)) h
    (fun ns h' x => ns = [] /\ x = Normal (HLoc l) /\ leaves l (VShared r) h h').
Proof.
  intros h l m r0 r Sl Sm.
  assert (Is : kassign l (HLoc m) = (old <- peek l ; v <- load m ; match old, v with
    | VShared _, VShared _ | VInt KBool _, VInt KBool _ => store false l v ;; done (HLoc l)
    | _, _ => fault NativeUnrTarget.Construct end)) by reflexivity.
  rewrite Is. eapply twp_look; [exact Sl|]. eapply twp_have; [exact Sm | reflexivity |].
  eapply twp_stored; [exact Sl | exact I |]. intros h' P.
  apply twp_done. split; [reflexivity|]. split; [reflexivity | exact (leaves_put _ _ _ _ _ P)].
Qed.

Definition copy_revision_and_flag (l m : spot) : tprog hcontrol :=
  _ <- kassign (member_spot l F_revision) (HLoc (member_spot m F_revision)) ;
  _ <- kassign (member_spot l F_valid) (HLoc (member_spot m F_valid)) ;
  done HNext.
Lemma acceptance_tail : forall h l m p' r0 b0 p r b,
  settled_at h l (acceptance p' r0 b0) -> settled_at h m (acceptance p r b) -> distinct l m ->
  runs (copy_revision_and_flag l m) h
    (fun ns h' x => ns = [] /\ x = Normal HNext /\ leaves l (acceptance p' r b) h h').
Proof.
  intros h l m p' r0 b0 p r b Sl Sm D. unfold copy_revision_and_flag.
  pose proof (proj2 (proj2 (proj2 Sl))) as V.
  eapply twp_sequel; [exact (revision_copied_over h _ _ r0 r
    (settled_member h l _ _ F_revision _ Sl eq_refl) (settled_member h m _ _ F_revision _ Sm eq_refl))|].
  intros ns t x (-> & -> & L).
  apply (leaves_member h l _ _ F_revision _ _ (acceptance_members p' r b0) t Sl eq_refl eq_refl) in L.
  pose proof (leaves_members h l _ _ _ t Sl L eq_refl) as Sl'.
  pose proof (leaves_other h l m _ _ t L V D Sm) as Sm'.
  eapply twp_sequel; [exact (flag_copied_over E t _ _ b0 b
    (settled_member t l _ _ F_valid _ Sl' eq_refl) (settled_member t m _ _ F_valid _ Sm' eq_refl))|].
  intros ns u x (-> & -> & W). apply twp_done. split; [reflexivity|]. split; [reflexivity|].
  apply (leaves_member t l _ _ F_valid _ _ (acceptance_members p' r b) u Sl' eq_refl eq_refl) in W.
  exact (leaves_then _ _ _ _ _ _ V L W).
Qed.

Definition install_acceptance l m p' : tprog hcontrol :=
  scoped p' (fun local =>
    _ <- kassign (member_spot l F_proposition_) (HMove local) ; copy_revision_and_flag l m).
Lemma acceptance_installed : forall points h l m o p0 r0 b0 p r b p' B,
  settled_at h l (acceptance p0 r0 b0) -> settled_at h m (acceptance p r b) ->
  distinct l m -> aside l B -> aside m B -> lies points (memory (blocks h)) o (acceptance p0 r0 b0) B ->
  NoDup B -> numbered h -> takeable p' -> proposition p' -> alike p0 p' ->
  runs (install_acceptance l m p') h
    (fun ns h' x => ns = [] /\ x = Normal HNext /\ replaces l (acceptance p' r b) B h h').
Proof.
  intros points h l m o p0 r0 b0 p r b p' B Sl Sm D Al Am L Nd Nu Tk Pr Ak.
  destruct (here_object points _ o C_Acceptance _ B ltac:(discriminate) L) as [_ (fs & Ms)].
  inversion Ms as [|f1 v1 w1 fs1 gs1 B1 C1 Lp M1]; subst.
  inversion M1 as [|f2 v2 w2 fs2 gs2 B2 C2 Lr M2]; subst.
  inversion M2 as [|f3 v3 w3 fs3 gs3 B3 C3 Lb M3]; subst. inversion M3; subst.
  rewrite (here_simple _ _ _ _ _ Lr eq_refl), (here_simple _ _ _ _ _ Lb eq_refl) in *. rewrite !app_nil_r in *.
  set (n := next (autos h)). unfold install_acceptance. apply (twp_scoped E kernel_special _ _ _ h n _ eq_refl).
  pose proof (settled_member h l _ _ F_proposition_ p0 Sl eq_refl) as S0.
  pose proof (settled_topped 0 p' 0 _ _ _ S0) as S0'.
  pose proof (settled_top n 0 p' 0 h eq_refl) as S1.
  pose proof (proj1 (proj2 (proj2 S0))) as O.
  eapply twp_sequel; [exact (moved_assigned E _ _ _ _ _ _ S0' S1 (proposition_proper p' Pr)
    (give_does E p' Tk points _ p0 B1 (topped 0 p' 0 h) _ _ Lp Ak Nd (numbered_blocks h _ eq_refl Nu) S0' S1
      (distinct_top h _ n eq_refl O) (aside_member _ _ _ Al) I))|].
  intros ns t x (-> & -> & X).
  destruct (exchanged_topped _ _ _ h n _ _ _ B1 t eq_refl O X) as (j & i & g & h1 & -> & P & N).
  assert (R : replaces l (acceptance p' r0 b0) B1 h (without B1 h1)).
  { eapply (replaces_member h l _ _ F_proposition_ _ _ _ _ _ Sl eq_refl eq_refl).
    exists i, 0, h1. split; [exact P|symmetry; apply later_zero]. }
  pose proof (replaces_settled _ _ _ _ _ _ Sl
    (fits_members _ _ (acceptance_members p' r0 b0) eq_refl) Al R) as Sl1.
  pose proof (proj2 (proj2 (proj2 Sl))) as V.
  pose proof (replaces_other _ _ _ _ _ _ _ R V D Am Sm) as Sm1.
  eapply twp_mono; [exact (acceptance_tail _ l m p' r0 b0 p r b
    (settled_topped j _ g _ _ _ Sl1) (settled_topped j _ g _ _ _ Sm1) D)|].
  intros ns u x (-> & -> & Y).
  destruct (leaves_topped _ _ _ _ _ _ _ (proj1 (proj2 (proj2 Sl1))) Y) as (k & h2 & -> & L2 & N2).
  exists k, (left_by p'), g, h2. split; [reflexivity|]. split; [exact (eq_trans N2 N)|].
  split; [exact (hollow_harmless E kernel_special _ (hollow_left _ Tk))|].
  split; [reflexivity|]. split; [reflexivity|]. apply replaces_later.
  pose proof (replaces_then _ _ _ _ _ _ _ _ V Al R (replaces_leaves _ _ _ _ L2)) as Complete.
  rewrite app_nil_r in Complete. exact Complete.
Qed.

Definition install_context l w : tprog hcontrol :=
  scoped w (fun local =>
    old <- peek l ;
    _ <- match old with
      | VObj c _ => if same_class C_Context c then call false of_any 46%positive [HLoc l; HMove local]
                    else fault Access
      | _ => fault Access
      end ; done HNext).
Lemma context_installed : forall points h l o ds0 r0 ds r B,
  settled_at h l (context_object ds0 r0) -> aside l B ->
  lies points (memory (blocks h)) o (context_object ds0 r0) B ->
  NoDup B -> numbered h ->
  runs (install_context l (context_object ds r)) h
    (fun ns h' x => ns = [] /\ x = Normal HNext /\ replaces l (context_object ds r) B h h').
Proof.
  intros points h l o ds0 r0 ds r B Sl Al L Nd Nu.
  set (n := next (autos h)). set (w := context_object ds r).
  unfold install_context. apply (twp_scoped E kernel_special _ _ _ h n _ eq_refl).
  pose proof (settled_topped 0 w 0 _ _ _ Sl) as S0.
  pose proof (settled_top n 0 w 0 h eq_refl) as S1.
  pose proof (proj1 (proj2 (proj2 Sl))) as O.
  eapply twp_look; [exact S0|]. intros k K. cbv beta iota delta [same_class Pos.eqb sequel call done].
  eapply special_called; [reflexivity|exact (context_given E false of_any points (topped 0 w 0 h) l (top n)
    o ds0 r0 ds r B L Nd (numbered_blocks h _ eq_refl Nu) S0 S1 (distinct_top h _ n eq_refl O) Al I)|].
  intros ns t x (-> & -> & X).
  destruct (exchanged_topped _ _ _ h n _ _ _ B t eq_refl O X) as (j & i & g & h1 & -> & P & N).
  apply reach_here. eexists _, (Normal HNext). split; [reflexivity|].
  exists j, (enc_context [] None), g, (without B h1). split; [reflexivity|]. split; [exact N|].
  split; [exact (hollow_harmless E kernel_special _ empty_context_hollow)|].
  split; [reflexivity|]. split; [reflexivity|]. exists i, (S j), h1. exact (conj P eq_refl).
Qed.

(* The shared copy completes while every old location is still
   available. For Acceptance the temporary holds just proposition_. *)
Definition prepared points h v w (A : list nat) (wrap : value -> value) ns t (x : ending value) :=
  let c := next (client h) in
  ns = spelled E c v /\ next (client t) = NativeUnrBufferContracts.copy_clock c v /\ rested h t /\
  match x with
  | Normal u => gives E c v w = Normal w /\ copying v = CopyOk /\ numbered t /\
      enlarged (List.length A) h t /\
      lies points (memory (blocks t)) v (wrap u) (seq (next (blocks h)) (List.length A))
  | Thrown e => gives E c v w = Thrown e /\ restored h t
  end.

Definition read_at m := obtain kernel_written kernel_shape false (HLoc m).
Lemma read_prepared : forall points h m v w (A : list nat),
  settled_at h m w -> lies points (memory (blocks h)) v w A ->
  numbered h -> copying v <> CopyMoved -> plain_tables v ->
  runs (read_at m) h (prepared points h v w A (fun x => x)).
Proof.
  intros points h m v w A Sm Rep Nu C Pl.
  unfold read_at. cbn [obtain].
  eapply twp_have; [exact Sm|exact (lies_proper points _ _ _ _ Rep C)|].
  eapply twp_mono; [exact (numbered_twp _ _ _ _ _ _ (copy_does points E h v w A Rep Nu C Pl) Nu)|].
  intros ns t x [(-> & R & Clock & u & Eq & Rest) Nt].
  pose proof (gives_case E (next (client h)) v u w) as G. rewrite <- Eq in G.
  split; [reflexivity|]. split; [exact Clock|]. split; [exact R|].
  destruct x as [a|e]; [|exact (conj G Rest)]. destruct G as [-> G].
  split; [exact G|]. split; [|exact (conj Nt Rest)].
  unfold gives, NativeUnrBufferContracts.copy_gives, NativeUnrBufferContracts.copy_asks in G.
  destruct (copying v); [reflexivity|destruct (serve _ _ _ _); discriminate G|contradiction C; reflexivity].
Qed.

Definition prepare_context m :=
  r <- call false of_any 43%positive [HLoc m] ; obtain kernel_written kernel_shape false r.
Lemma context_prepared : forall points h m v w (A : list nat),
  settled_at h m w -> lies points (memory (blocks h)) v w A ->
  numbered h -> copying v <> CopyMoved -> plain_tables v ->
  runs (prepare_context m) h (prepared points h v w A (fun x => x)).
Proof.
  intros points h m v w A Sm Rep Nu C Pl.
  assert (W : runs (special_body false of_any 43%positive [HLoc m]) h
    (fun ns t x => match x with
      | Normal (HVal u) => prepared points h v w A (fun a => a) ns t (Normal u)
      | Thrown e => prepared points h v w A (fun a => a) ns t (Thrown e)
      | _ => False end)).
  { rewrite code_43_eq. change (code_43 false of_any m) with (a <- read_at m ; done (HVal a)).
    eapply twp_sequel; [exact (read_prepared points h m v w A Sm Rep Nu C Pl)|].
    intros ns t [a|e] H; [apply twp_done; rewrite app_nil_r|]; exact H. }
  intros k K. unfold prepare_context, sequel, call.
  eapply special_called; [reflexivity | exact W |].
  intros ns t [[a|p|p]|e] H; try contradiction H; apply reach_here;
    [exists t, (Normal a)|exists t, (Thrown e)]; split; try reflexivity; rewrite app_nil_r; exact H.
Qed.

Definition acceptance_value q u t :=
  VObj C_Acceptance [(F_proposition_,q); (F_revision,u); (F_valid,t)].
Lemma acceptance_needs : forall points M q u t r b,
  lies points M u (VShared r) [] -> lies points M t (VBool b) [] ->
  copying (acceptance_value q u t) <> CopyMoved ->
  copying q <> CopyMoved /\ copying (acceptance_value q u t) = copying q /\
  owns_storage (acceptance_value q u t) = owns_storage q /\
  copy_needs (acceptance_value q u t) = copy_needs q.
Proof.
  intros points M q u t r b U T C.
  inversion U; inversion T; subst; unfold acceptance_value, copy_needs in *;
    cbn [copying owns_storage copy_demands] in *; rewrite orb_false_r;
    destruct (copying q); try (contradiction C; reflexivity).
  all: repeat split; try discriminate.
  all:
    unfold and_then; destruct (copy_demands q) as [ds []]; cbn; now rewrite ?app_nil_r.
Qed.

Lemma acceptance_prepared : forall points h m v p r b A,
  settled_at h m (acceptance p r b) ->
  lies points (memory (blocks h)) (VObj C_Acceptance v) (acceptance p r b) A ->
  numbered h -> copying (VObj C_Acceptance v) <> CopyMoved -> plain_tables (VObj C_Acceptance v) ->
  runs (read_at (member_spot m F_proposition_)) h
    (prepared points h (VObj C_Acceptance v) (acceptance p r b) A (fun x => acceptance x r b)).
Proof.
  intros points h m v p r b A Sm Rep Nu C Pl.
  destruct (lies_of_object points _ C_Acceptance _ _ _ ltac:(discriminate) Rep) as (gs & Eq & D & Ms).
  injection Eq as <-.
  inversion Ms as [|f1 q w1 fs1 gs1 A1 C1 Lp M1]; subst. inversion M1 as [|f2 u w2 fs2 gs2 A2 C2 Lr M2]; subst.
  inversion M2 as [|f3 t w3 fs3 gs3 A3 C3 Lb M3]; subst. inversion M3; subst.
  pose proof (here_simple _ _ _ _ _ Lr eq_refl) as Ar. pose proof (here_simple _ _ _ _ _ Lb eq_refl) as Ab.
  subst A2 A3. rewrite !app_nil_r in *.
  change (copying (acceptance_value q u t) <> CopyMoved) in C.
  destruct (acceptance_needs points _ q u t r b Lr Lb C) as (Cq & Copy & Own & Needs).
  eapply twp_mono; [exact (read_prepared points h _ q p A1
    (settled_member h m _ _ F_proposition_ _ Sm eq_refl) Lp Nu Cq (proj1 Pl))|].
  intros ns a x (Notes & Ticks & R & Out).
  change (prepared points h (acceptance_value q u t) (acceptance p r b) A1 (fun x => acceptance x r b) ns a x).
  unfold prepared.
  assert (Asks : NativeUnrBufferContracts.copy_asks (acceptance_value q u t) =
    NativeUnrBufferContracts.copy_asks q)
    by (unfold NativeUnrBufferContracts.copy_asks; rewrite Copy, Own; reflexivity).
  assert (Gives : gives E (next (client h)) (acceptance_value q u t) (acceptance p r b) =
    gives E (next (client h)) q (acceptance p r b)).
  { unfold gives, NativeUnrBufferContracts.copy_gives. rewrite Asks, Copy, Needs. reflexivity. }
  split; [unfold spelled; rewrite Asks, Needs; exact Notes|].
  split; [unfold NativeUnrBufferContracts.copy_clock; rewrite Asks; exact Ticks|].
  split; [exact R|]. rewrite Gives.
  pose proof (gives_case E (next (client h)) q p (acceptance p r b)) as G.
  destruct x as [p'|e].
  - destruct Out as (Ok & Cok & Na & En & New). rewrite Ok in G. split; [exact (proj2 G)|].
    split; [rewrite Copy; exact Cok|]. split; [exact Na|]. split; [exact En|].
    assert (Ms' : members (lies points (memory (blocks a)))
      [(F_proposition_,q);(F_revision,u);(F_valid,t)] (acceptance_members p' r b)
      (seq (next (blocks h)) (List.length A1))).
    { rewrite <- (app_nil_r (seq _ _)). apply MMore; [exact New|].
      apply (MMore _ _ _ _ _ _ [] []); [exact (lies_enlarged points _ _ _ _ _ _ Nu Lr En)|].
      apply (MMore _ _ _ _ _ _ [] []); [exact (lies_enlarged points _ _ _ _ _ _ Nu Lb En)|constructor]. }
    apply LObject; [discriminate| |exact Ms'].
    apply (declared_again points _ _ C_Acceptance _ _ _ _ _ Ms Ms'); [exact (eq_trans Copy Cok)|exact D].
  - destruct Out as [Err Back]. rewrite Err in G. exact (conj G Back).
Qed.

Definition after_copy points h l B v w (A : list nat) ns t x :=
  let c := next (client h) in
  ns = spelled E c v /\ next (client t) = NativeUnrBufferContracts.copy_clock c v /\
  assigned points h l B (List.length A) v t x /\ ends_as x (gives E c v w).

(* The end of the conditional, the return of *this and the end of the block. *)
Definition copy_return l branch : tprog hrv :=
  a <- match branch with HNext => done HNext | _ => done branch end ;
  b <- match a with HNext => done (HReturn (HLoc l)) | _ => done a end ;
  c <- match b with HNext => done HNext | _ => done b end ;
  match c with HReturn r => done r | _ => fault Control end.
Definition copy_body (l : spot) (make : tprog value) (install : value -> tprog hcontrol) : tprog hrv :=
  y <- make ; branch <- install y ; copy_return l branch.

Lemma copy_installed : forall points h l m o wo B v w A wrap make install,
  settled_at h l wo -> settled_at h m w -> lies points (memory (blocks h)) o wo B ->
  lies points (memory (blocks h)) v w A -> numbered h -> alike wo w ->
  runs make h (prepared points h v w A wrap) ->
  (forall t y, settled_at t l wo -> settled_at t m w -> lies points (memory (blocks t)) o wo B ->
    numbered t -> takeable (wrap y) -> alike wo (wrap y) ->
    runs (install y) t
      (fun ms u r => ms = [] /\ r = Normal HNext /\ replaces l (wrap y) B t u)) ->
  runs (copy_body l make install) h (after_copy points h l B v w A).
Proof.
  intros points h l m o wo B v w A wrap make install Sl Sm Old Rep Nu Al Make Step.
  unfold copy_body. eapply twp_sequel; [exact Make|].
  intros ns t [y|e] (-> & Clock & R & Out).
  - destruct Out as (Ok & Cok & Nt & En & New).
    pose proof (lies_takeable _ _ _ _ _ New (copy_movable _ _ _ _ _ New Cok)) as Take.
    pose proof (compatible_copy _ _ _ _ _ Rep Cok _ _ _ New wo Al) as Ak.
    eapply twp_sequel; [exact (Step t y (settled_enlarged _ _ _ _ _ Nu Sl En R)
      (settled_enlarged _ _ _ _ _ Nu Sm En R) (lies_enlarged _ _ _ _ _ _ _ Nu Old En) Nt Take Ak)|].
    intros ms u x (-> & -> & Store). change (copy_return l HNext) with (done (HLoc l)). apply twp_done.
    destruct (assigned_after_copy _ _ _ _ _ _ _ _ _ _ _ Nu Sl Old En R New Store) as [Assigned Time].
    unfold after_copy. rewrite !app_nil_r, Time, Clock, Ok. repeat split; try reflexivity.
    + exact (proj2 Assigned).
    + exists (HLoc l). reflexivity.
  - destruct Out as [Err Back]. unfold after_copy. rewrite Err.
    split; [reflexivity|]. split; [exact Clock|]. split; [exact (conj Back R)|reflexivity].
Qed.

Lemma old_object : forall old c fs, alike old (VObj c fs) -> exists gs, old = VObj c gs.
Proof.
  intros old c fs H. destruct old as [ | | |d gs| |? [?|]| | | | | | | | | | | | | | | ];
    try (destruct H as [Bad _]; discriminate Bad). destruct H as [-> _]. exists gs. reflexivity.
Qed.
Lemma new_object : forall c fs w, alike (VObj c fs) w -> exists gs, w = VObj c gs.
Proof.
  intros c fs w H. destruct w as [ | | |d gs| | | | | | | | | | | | | | | | | ];
    try (destruct H as [S Ad]; pose proof (converted_simple _ _ S Ad) as Bad; discriminate Bad).
  destruct H as [<- _]. exists gs. reflexivity.
Qed.

Definition acceptance_body l m :=
  copy_body l (read_at (member_spot m F_proposition_))
    (fun p => u <- given Construct (coerce kernel_layout conversion_depth RAny p) ;
      install_acceptance l m u).
Lemma acceptance_assign : forall points h l m o wo B v w A,
  settled_at h l wo -> settled_at h m w -> distinct l m -> aside l B -> aside m B ->
  lies points (memory (blocks h)) o wo B -> lies points (memory (blocks h)) (VObj C_Acceptance v) w A ->
  alike wo w -> NoDup B -> numbered h -> copying (VObj C_Acceptance v) <> CopyMoved ->
  plain_tables (VObj C_Acceptance v) ->
  runs (member_run false 32%positive [HLoc l; HLoc m]) h
    (after_copy points h l B (VObj C_Acceptance v) w A).
Proof.
  intros points h l m o wo B v w A Sl Sm D Al Am Old Rep Ak Nd Nu C Pl.
  enough (W : runs (acceptance_body l m) h (after_copy points h l B (VObj C_Acceptance v) w A)).
  { unfold member_run. rewrite code_32_eq. intros k K. unfold code_32.
    eapply reach_look; [exact Sl|]. eapply reach_look; [exact Sm|].
    rewrite (distinct_spots h l m _ _ Sl Sm D). exact (W k K). }
  destruct (lies_of_object points _ C_Acceptance v w A ltac:(discriminate) Rep)
    as (gs & -> & (_ & Acc & _) & _).
  destruct (old_object _ _ _ Ak) as (olds & ->).
  destruct (here_object points _ o C_Acceptance _ B ltac:(discriminate) Old) as [(_ & Acc0 & _) _].
  destruct (Acc eq_refl) as (p & r & b & -> & _).
  destruct (Acc0 eq_refl) as (p0 & r0 & b0 & -> & _).
  unfold acceptance_body.
  eapply (copy_installed points h l m o _ B _ _ A _ _ _ Sl Sm Old Rep Nu Ak
    (acceptance_prepared points h m v p r b A Sm Rep Nu C Pl)).
  intros t p' Sl' Sm' L Nt T A1. apply takeable_object in T; [|discriminate].
  destruct T as [(_ & Members & _) T]. inversion T as [|? ? Tk _]; subst.
  destruct (Members eq_refl) as (q & s & c & Eq & Pr). injection Eq as <- _ _.
  rewrite alike_object in A1. destruct A1 as [_ (_ & Ap & _)].
  assert (Co : coerce kernel_layout conversion_depth RAny p' = Some p').
  { destruct Pr as (i & x & -> & _). reflexivity. }
  cbv beta. rewrite Co.
  exact (acceptance_installed points t l m o p0 r0 b0 p r b p' B Sl' Sm' D Al Am L Nd Nt Tk Pr Ap).
Qed.

Definition context_body l m :=
  copy_body l (prepare_context m)
    (fun v => u <- given Construct (coerce kernel_layout conversion_depth (RClass C_Context) v) ;
      install_context l u).
(* Isolate the two peeks so conversion stays local to the text of #44. *)
Local Definition context_call l m k :=
  TPeek l (fun _ => TPeek m (fun _ => context_body l m k)).
Lemma context_in_code : forall l m k, same_spot l m = false ->
  code_44 false of_any l m k = context_call l m k.
Proof.
  intros l m k D. unfold code_44, context_call. rewrite D.
  cbv beta iota delta [context_body copy_body install_context copy_return
    prepare_context call peek fault given done sequel kernel_shape].
  reflexivity.
Qed.
Lemma context_assign : forall points h l m o wo B v w A,
  settled_at h l wo -> settled_at h m w -> distinct l m -> aside l B ->
  lies points (memory (blocks h)) o wo B -> lies points (memory (blocks h)) (VObj C_Context v) w A ->
  alike wo w -> NoDup B -> numbered h -> copying (VObj C_Context v) <> CopyMoved ->
  plain_tables (VObj C_Context v) ->
  runs (member_run false 44%positive [HLoc l; HLoc m]) h
    (after_copy points h l B (VObj C_Context v) w A).
Proof.
  intros points h l m o wo B v w A Sl Sm D Al Old Rep Ak Nd Nu C Pl.
  enough (W : runs (context_body l m) h (after_copy points h l B (VObj C_Context v) w A)).
  { unfold member_run. rewrite code_44_eq. intros k K.
    rewrite (context_in_code l m k (distinct_spots h l m _ _ Sl Sm D)). unfold context_call.
    eapply reach_look; [exact Sl|]. eapply reach_look; [exact Sm|]. exact (W k K). }
  unfold context_body.
  eapply (copy_installed points h l m o _ B _ _ A _ _ _ Sl Sm Old Rep Nu Ak
    (context_prepared points h m _ w A Sm Rep Nu C Pl)).
  intros t y Sl' _ L Nt T A1.
  destruct (lies_of_object points _ C_Context v w A ltac:(discriminate) Rep) as (gs & -> & _ & _).
  destruct (old_object _ _ _ Ak) as (olds & ->).
  destruct (here_object points _ o C_Context _ B ltac:(discriminate) L) as [(_ & _ & Ctx0) _].
  destruct (new_object _ _ _ A1) as (ys & ->). apply takeable_object in T; [|discriminate].
  destruct T as [(_ & _ & Ctx) _]. destruct (Ctx eq_refl) as (ds & r & ->).
  destruct (Ctx0 eq_refl) as (ds0 & r0 & ->).
  exact (context_installed points t l o ds0 r0 ds r B Sl' Al L Nd Nt).
Qed.
End Assignments.

Theorem capability_assign_goal_holds : capability_assign_goal.
Proof.
  intros points E h l m d i o wo B v w A c Kind Written Sl Sm Ap Al Am Old Rep Ak Nd Nu C Pl.
  apply stands_lies in Old, Rep. pose proof (apart_distinct _ _ _ _ _ Sl Sm Ap) as D.
  destruct Kind as [->| ->].
  - rewrite kernel_written_acceptance in Written. injection Written as <-.
    exact (acceptance_assign E points h l m o wo B v w A Sl Sm D Al Am Old Rep Ak Nd Nu C Pl).
  - rewrite kernel_written_context in Written. injection Written as <-.
    exact (context_assign E points h l m o wo B v w A Sl Sm D Al Old Rep Ak Nd Nu C Pl).
Qed.
