(* Materialize the recursive inputs to check, including the objects
   inspected before the gap walk.  Every vector and field extends the
   same block store in member order. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxLogic NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelOpenObjects NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLogic NativeUnrTableNames
  NativeUnrSpecialGoals NativeUnrSpecialValues NativeUnrSpecialStores NativeUnrSpecialCopy
  NativeUnrSpecialContext NativeUnrSpecialAcceptanceStorage.
From CppL Require Import NativeCxxRepresentation NativeKernelRepresentation NativeObligations
  NativeKernelOpenCoverage NativeKernelPublicStack NativeKernelOpenCaller NativeKernelSoundness.
From CppL Require NativeUnrMachine NativeUnrSpecialBoxAccess NativeUnrBoxProjection NativeUnrTarget
  NativeKernelObjectMatch NativeKernelLentPlaces NativeCxxTokens NativeKernelOpenDefinition NativeKernelValues
  NativeUnrSpecialCapability NativeUnrSpecialBoxFactory NativeUnrSpecialBox NativeUnrSpecialEnd
  NativeUnrSource NativeUnrRealize NativeUnrRun NativeUnrSpecialEffects
  NativeKernelSubtractionInputs NativeKernelCallerLifetime.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* A null unique_ptr is a defined failure on copy. An uninitialized
   cell would fault instead. The rule has to hold beneath *every* Box,
   including siblings after the first missing child. *)
Definition copyable v := copying v <> CopyMoved /\ movable v = true /\
  forall route o, path_get route v = Some (enc_box o) -> copying (enc_box o) <> CopyMoved.

Local Lemma through : forall v, copying v <> CopyMoved -> movable v = true ->
  (forall st x, step_get st v = Some x -> copyable x) -> copyable v.
Proof.
  intros v Ok Move Children. split; [exact Ok|]. split; [exact Move|]. intros [|st route] o Read.
  - now injection Read as <-.
  - cbn [path_get] in Read. destruct (step_get st v) as [x|] eqn:Step; [|discriminate].
    exact (proj2 (proj2 (Children _ _ Step)) _ _ Read).
Qed.

Local Lemma in_place : forall v, inline v -> copying v = CopyOk -> copyable v.
Proof.
  intros v Self Ok. split; [congruence|]. split.
  { exact (NativeUnrSpecialCapability.copy_movable _ _ _ _ _
      (stands_lies _ _ _ _ _ (inline_stands _ Self eq [])) Ok). }
  intros route o Path.
  set (base := State [] 0).
  set (h := HStore base base base 0 0).
  destruct (NativeUnrBoxProjection.nested eq (pushed v h) o [] route v v [] (newest h)
    (stands_lies _ _ _ _ _ (inline_stands _ Self _ _)) (proj1 Self) (incl_refl _) (settled_newest _ _) Path)
    as (l & w & A & _ & _ & _ & _ & Part & _).
  rewrite (Part Ok). discriminate.
Qed.

Local Lemma fields_copyable : forall c fs, Forall copyable (map snd fs) -> copyable (VObj c fs).
Proof.
  intros c fs Ready. apply through.
  - change (copying_fields fs <> CopyMoved).
    induction fs as [|[f x] fs IH]; [discriminate|].
    inversion Ready as [|? ? [One _] Rest]; subst. cbn [copying_fields].
    destruct (copying x); [apply IH; exact Rest|discriminate|contradiction One; reflexivity].
  - cbn [movable]. apply forallb_forall. intros x I.
    exact (proj1 (proj2 (proj1 (Forall_forall _ _) Ready _ (in_map snd _ x I)))).
  - intros [f| | | | | | |] x Step; try discriminate Step.
    apply (proj1 (Forall_forall _ _) Ready x).
    exact (in_map snd _ (f,x) (NativeCxxTokens.field_get_in _ _ _ Step)).
Qed.

Local Lemma option_copyable : forall v, is_object v -> copyable v -> copyable (box v).
Proof.
  intros v Obj Valid. apply fields_copyable. constructor; [|constructor]. cbn [snd].
  apply through.
  - destruct v; try contradiction Obj; exact (proj1 Valid).
  - reflexivity.
  - intros [] x Step; try discriminate Step. now injection Step as <-.
Qed.

Local Lemma variant_copyable : forall i x, copyable x -> copyable (VAlt i x).
Proof.
  intros i x One. apply through; [exact (proj1 One)|exact (proj1 (proj2 One))|].
  intros [|j| | | | | |] y Step; try discriminate Step. cbn [step_get] in Step.
  destruct (Nat.eqb j i); [now injection Step as <-|discriminate].
Qed.

Local Abbreviation backed v := (plain_tables v /\ represents v (fun _ => True) /\ copyable v).
Local Lemma direct : forall v, inline v -> copying v = CopyOk -> backed v.
Proof.
  intros v H Copy. exact (conj (proj1 H) (conj (inline_represents _ _ H I) (in_place _ H Copy))).
Qed.

Local Lemma many : forall xs, Forall (fun v => backed v) xs ->
  plain_elements xs /\
  forall h, exists n t ys, enlarged n h t /\ forall points,
    elements (NativeUnrSpecialValues.lies points (memory (blocks t))) xs ys (seq (next (blocks h)) n).
Proof.
  intros xs Parts. induction Parts as [|x xs [P [S _]] F [Plain IH]].
  - split; [exact I|]. intro h. exists 0,h,[]. split; [apply enlarged_refl; reflexivity|].
    intro. constructor.
  - split; [exact (conj P Plain)|]. intro h.
    destruct (S h) as (n & s & y & More & _ & Head).
    destruct (IH s) as (m & t & ys & After & Rest).
    exists (n+m), t, (y::ys). split; [eapply enlarged_trans; eassumption|].
    intro points. rewrite seq_app, <- (proj1 More). constructor; [|exact (Rest points)].
    eapply lies_frame; [|exact (Head points)].
    intros a InA. apply (enlarged_keeps m s t a After). apply in_seq in InA. rewrite (proj1 More). lia.
Qed.

Local Lemma vector : forall t xs, Forall (fun v => backed v) xs -> backed (VVec t xs).
Proof.
  intros t xs F. destruct (many _ F) as [P All]. split; [exact P|]. split.
  2: { apply through.
    - change (copying_all xs <> CopyMoved). clear P All.
      induction F as [|x xs [_ [_ [Ok _]]] F IH]; [discriminate|].
      cbn [copying_all]. destruct (copying x); congruence.
    - reflexivity.
    - intros [| |j| | | | |] x Step; try discriminate Step.
      exact (proj2 (proj2 (proj1 (Forall_forall _ _) F x (nth_error_In xs j Step)))). }
  intro h. destruct (All h) as (n & u & ys & More & Parts).
  exists n,u,(VVec t ys). split; [exact More|]. split; [exact I|].
  intro points. exact (LVector _ _ _ _ _ _ (Parts points)).
Qed.

Local Lemma label : forall R fs ys A,
  elements R (map snd fs) ys A -> members R fs (combine (map fst fs) ys) A.
Proof.
  intros R fs. induction fs as [|[f x] fs IH]; intros ys A Rel;
    cbn [map snd] in Rel; inversion Rel; subst; constructor; [assumption|now apply IH].
Qed.

Local Lemma record_fields : forall c fs, c <> C_Box -> c <> C_Acceptance -> c <> C_Context ->
  NoDup (map fst fs) -> Forall (fun v => backed v) (map snd fs) -> backed (VObj c fs).
Proof.
  intros c fs NB NA NC D F. destruct (many _ F) as [P All]. split.
  - change (plain_members fs). clear D F All.
    induction fs as [|[f x] fs IH]; [exact I|]. exact (conj (proj1 P) (IH (proj2 P))).
  - split.
    2: { apply fields_copyable. eapply Forall_impl; [|exact F]. intros x [_ [_ Good]]. exact Good. }
    intro h. destruct (All h) as (n & t & ys & More & Parts).
    exists n,t,(VObj c (combine (map fst fs) ys)). split; [exact More|]. split; [exact I|].
    intro points. pose proof (label _ _ _ _ (Parts points)) as Fields.
    apply LObject; [exact NB| |exact Fields].
    split; [now rewrite <- (members_names _ _ _ _ Fields)|split; contradiction].
Qed.

Local Lemma variant : forall i x, backed x -> backed (VAlt i x).
Proof.
  intros i x [P [S Ok]]. split; [exact P|]. split; [|exact (variant_copyable i x Ok)]. intro h.
  destruct (S h) as (n & t & y & More & _ & Stored).
  exists n,t,(VAlt i y). split; [exact More|]. split; [exact I|]. intro. apply LAlternative, Stored.
Qed.

Local Lemma empty_copyable : copyable empty_box.
Proof.
  apply fields_copyable. constructor; [|constructor]. cbn [snd].
  apply through; [discriminate|reflexivity|intros [] u Step; discriminate Step].
Qed.

Local Lemma optional : forall (X : Type) (enc : X -> value) (o : option X),
  (forall x, is_object (enc x)) -> in_box (fun x => backed (enc x)) o ->
  backed (match o with Some x => box (enc x) | None => empty_box end).
Proof.
  intros X enc [x|] Obj Ready.
  - destruct Ready as [P [S Ok]]. split; [exact (conj P I)|].
    exact (conj (boxed_represents _ _ (Obj x) S) (option_copyable _ (Obj x) Ok)).
  - split; [exact (conj I I)|]. split; [exact (NativeUnrSpecialBoxAccess.optional_stored None I)|].
    exact empty_copyable.
Qed.

Local Lemma proposition_input : forall P, backed (enc_any_prop P).
Proof.
  intro P. split.
  - induction P using any_prop_ind';
      repeat match goal with o : option any_prop |- _ => destruct o end;
      cbn [in_box] in *; unfold enc_any_prop at 1; cbn [enc_any_prop_node];
      repeat first [assumption | exact I |
        apply (proj1 (NativeUnrSpecialBoxAccess.inline_open_type _)) |
        apply (proj1 (NativeUnrSpecialBoxAccess.inline_open_term _)) | split].
  - split.
    + intro h. destruct (NativeUnrSpecialBoxAccess.represented_open_prop P h)
        as (n & t & y & More & _ & S).
      exists n,t,y. exact (conj More (conj I S)).
    + induction P using any_prop_ind';
        unfold enc_any_prop at 1; cbn [enc_any_prop_node]; try unfold VValueless.
      all: repeat first [
        assumption | apply Forall_nil | apply Forall_cons
        | apply in_place;
            [apply NativeUnrSpecialBoxAccess.inline_open_type|apply NativeKernelOpenDefinition.any_type_copies]
        | apply in_place;
            [apply NativeUnrSpecialBoxAccess.inline_open_term|apply NativeKernelOpenDefinition.any_term_copies]
        | apply fields_copyable; cbn [map snd] | apply variant_copyable
        | match goal with
          | H : in_box _ ?o |- copyable (match ?o with Some _ => _ | None => _ end) =>
              destruct o; [apply option_copyable; [exact I|exact H]|apply empty_copyable]
          end
        | apply in_place; [apply inline_plain; exact I|reflexivity]].
Qed.

Local Ltac supply :=
  lazymatch goal with
  | |- backed (enc_any_prop _) => apply proposition_input
  | |- backed (enc_any_type _) =>
      apply direct; [apply NativeUnrSpecialBoxAccess.inline_open_type|apply NativeKernelOpenDefinition.any_type_copies]
  | |- backed (enc_any_term _) =>
      apply direct; [apply NativeUnrSpecialBoxAccess.inline_open_term|apply NativeKernelOpenDefinition.any_term_copies]
  | |- backed (VAlt _ _) => apply variant; supply
  | |- backed (VObj _ _) =>
      apply record_fields; [discriminate | discriminate | discriminate | distinct_names |];
      cbn [map snd]; repeat apply Forall_cons; try apply Forall_nil; supply
  | |- backed (VVec _ (map (enc_row _) _)) =>
      apply direct; [|apply NativeKernelValues.rows_copy];
      apply inline_map, Forall_forall; intros; unfold enc_row, VPair; encoded_parts
  | |- backed (VVec _ (map enc_any_type _)) =>
      apply direct; [|apply NativeKernelOpenDefinition.any_types_copy];
      apply inline_map, Forall_forall; intros; apply NativeUnrSpecialBoxAccess.inline_open_type
  | |- backed (match ?o with Some _ => _ | None => _ end) =>
      lazymatch type of o with
      | option any_certificate => apply (optional _ enc_any_certificate o); [intros; exact I|assumption]
      | option any_prop => apply (optional _ enc_any_prop o); [intros; exact I|];
          destruct o; [apply proposition_input|exact I]
      | option any_evid => apply (optional _ enc_any_evid o); [intros; exact I|assumption]
      end
  | |- backed (VVec _ (map _ _)) =>
      apply vector, Forall_map; assumption
  | |- backed _ => first [assumption | apply direct; [apply inline_plain; exact I|reflexivity]]
  end.

Local Lemma certificate_input : forall k, backed (enc_any_certificate k).
Proof.
  induction k using any_certificate_ind';
    unfold enc_any_certificate; cbn [enc_any_certificate_node]; try unfold VValueless.
  all: supply.
Qed.

Local Lemma facts : forall fs : list (any_prop * option any_evid),
  Forall (fun f => in_box (fun x => backed (enc_any_evid x)) (snd f)) fs ->
  Forall (fun f => backed (VObj C_ArithmeticFact
    [(F_proposition, enc_any_prop (fst f)); (F_evidence,
        match snd f with Some x => box (enc_any_evid x) | None => empty_box end)])) fs.
Proof. intros fs F. induction F; constructor; [supply|exact IHF]. Qed.

Theorem evidence_input : forall e, backed (enc_any_evid e).
Proof.
  induction e using any_evid_ind';
    try match goal with k : any_certificate, F : Forall _ _ |- _ =>
      pose proof (certificate_input k); pose proof (facts _ F) end;
    unfold enc_any_evid; cbn [enc_any_evid_node]; try unfold VValueless.
  all: supply.
Qed.

From CppL Require Import NativeUnrSpecialSource NativeUnrTableLibrary NativeUnrSpecialLibrary.

(* A reference argument keeps its root, path and generation. A temporary
   gets the next client cell. No field projection changes the source. *)
Definition located s r :=
  match r with
  | RVal v => (NativeUnrMachine.born v s, at_cell (next s))
  | RLoc p | RMove p => (s,p)
  end.

(* The read at the caller's original path and the copy in the block
   machine share the request clock. A later empty child can still be
   preceded by a refused allocation. Both failures restore the store. *)
Definition selected E b p l o y A :=
  (forall d, let s := client b in let v := enc_box o in
    let t := State (memory s) (NativeUnrBufferContracts.copy_clock (next s) v) in
    NativeCxxMachine.obtain E (RLoc p) d s =
      Some match NativeUnrSpecialGoals.gives E (next s) v v with
           | Normal w => Returned t w | Thrown ex => Raised t ex end) /\
  match copying (enc_box o) with
  | CopyOk => exists u, o = Some u /\ NativeUnrBoxProjection.copied E b l u y A
  | CopyEmptyBox =>
      let c := next (client b) in
      twp E kernel_special (sequel (load l) (kcopy false)) b
        (fun ns t x => ns = NativeUnrSpecialGoals.spelled E c (enc_box o) /\ rested b t /\
          next (client t) = S c /\ restored b t /\
          x = Thrown (match serve E c 0 (copy_needs (enc_box o)) with
                      | Some e => e | None => InvalidBoxFailure end))
  | CopyMoved => False
  end.

Local Lemma selected_copy : forall E b p l o y A, numbered b ->
  fetch (memory (client b)) p = Some (enc_box o) ->
  settled_at b l y -> stands eq (memory (blocks b)) (enc_box o) y A ->
  plain_tables (enc_box o) -> copying (enc_box o) <> CopyMoved -> selected E b p l o y A.
Proof.
  intros * Nu Read Slot Stand Plain May. split.
  { intros d. cbv zeta. unfold NativeCxxMachine.obtain, chain, NativeCxxMachine.load.
    rewrite Read. exact (library_copy E (enc_box o) d (client b) May). }
  destruct (copying (enc_box o)) eqn:Result; [| |contradiction May; reflexivity].
  - destruct o as [u|]; [|discriminate Result]. exists u. split; [reflexivity|].
    exact (NativeUnrBoxProjection.copy_then_assign _ _ _ _ _ _ Nu Slot Stand Result Plain).
  - rewrite <- Result in May.
    eapply twp_mono; [exact (copy_goal_holds eq E b l _ _ _ (proj1 Slot) Stand Nu May Plain)|].
    intros ns t x (-> & Rest & Clock & w & -> & End).
    unfold looked. rewrite (proj1 (proj2 Slot)). split; [reflexivity|]. split; [exact Rest|].
    split.
    + unfold NativeUnrBufferContracts.copy_clock, NativeUnrBufferContracts.copy_asks in Clock.
      now rewrite Result in Clock.
    + unfold NativeUnrSpecialGoals.gives, NativeUnrBufferContracts.copy_gives,
        NativeUnrBufferContracts.copy_asks in End |- *.
      rewrite Result in End |- *.
      destruct (serve E (next (client b)) 0 (copy_needs (enc_box o)));
        split; [exact End|reflexivity|exact End|reflexivity].
Qed.

From CppL Require NativeUnrSpecialReturn NativeUnrSpecialRecovery.

(* The reference or pointer is consumed before its owner leaves scope.
   Both ordinary return and InvalidBoxAccess destroy the entire object.
   Names of the released blocks cannot be reused. *)
Definition read_until_release E h n b w l (o : option value) :=
  forall i, In i [18;15;16;17]%positive ->
    let result := if Pos.eqb i 17 then Normal tt else
      match o with Some _ => Normal tt | None => Thrown InvalidBoxFailure end in
    twp E kernel_special (scoped w (fun _ =>
      sequel (call false of_any i [HLoc l]) (fun _ => done tt))) b
      (fun ns d z => ns = [] /\ z = result /\
        client d = client b /\ autos d = State (memory (autos b)) (S (next (autos b))) /\
        operation d = operation b /\ asked d = asked b /\
        numbered d /\ restored h d /\ next (blocks d) = next (blocks h) + n).

Local Lemma scoped_read : forall E h n b v w l p o A, numbered h -> enlarged n h b ->
  stands eq (memory (blocks b)) v w (seq (next (blocks h)) n) ->
  NativeUnrSpecialBoxAccess.matching_access E (client b) p o (pushed w b) l A eq ->
  read_until_release E h n b w l o.
Proof.
  intros * Nu More Rep (q & a & _ & (Get & Star & Arrow & Test) & Same) i Access result.
  assert (Call : twp E kernel_special (call false of_any i [HLoc l]) (pushed w b)
    (fun ns t x => ns = [] /\ t = pushed w b /\
      match x with Normal _ => Normal tt | Thrown ex => Thrown ex end = result)).
  { destruct Access as [<-|[<-|[<-|[<-|[]]]]].
    all: eapply twp_mono; [first [exact Get|exact Star|exact Arrow|exact Test]|].
    all: intros ns t x (-> & -> & ->); destruct o,q,a; first [contradiction | repeat split]. }
  pose proof (numbered_enlarged _ _ _ More Nu) as Names.
  set (cells := seq (next (blocks h)) n).
  eapply NativeUnrSpecialRecovery.owning_local with (v := v) (A := cells); [apply seq_NoDup|].
  eapply twp_sequel; [exact Call|].
  intros ns t [r|ex] (-> & -> & End); [apply twp_done|].
  all: split; [reflexivity|].
  all: split; [apply Nat.le_refl|].
  all: split; [exact Names|].
  all: split; [exact Rep|].
  all: split; [reflexivity|].
  all: split; [exact End|].
  all: do 4 (split; [reflexivity|]).
  all: split; [exact (numbered_without cells b Names)|].
  all: exact (conj (NativeUnrSpecialReturn.give_back_new h n b Nu More) (proj1 More)).
Qed.

Module Factory := NativeUnrSpecialBoxFactory.
Module Machine := NativeUnrMachine.
Module Code := NativeUnrSource.

(* One local parameter of a factory owns the representation of the
   supplied value. The named constructor uses its next two private
   names for the shell and parameter. Its single request can fail
   after the move. Destruction in either case must release every
   block of this value and leave all older blocks in place. *)
Definition boxed E h n b v w :=
  let p := at_cell (next (client b)) in let s := Machine.born v (client b) in
  let c := S (S (next s)) in let cells := seq (next (blocks h)) n in
  let t := HStore (State (memory (Machine.born w (client b))) c)
    (autos b) (blocks b) (operation b) (asked b) in
  let source := Code.call 10 [RMove p] in
  let target := memory (Machine.born (moved_from v) (client b)) in
  let base := HStore (client b) (autos b) (blocks h) (operation b) (asked b) in
  below (next (client b)) (memory (client b)) /\
  NativeUnrRealize.reaches E NativeUnrRun.kernel_enter NativeUnrRun.kernel_open
    (Factory.after_call E (next s) v target) source s /\
  twp E kernel_special (call false of_any 10%positive [HMove (Raw p)]) t
    (fun ns d z =>
      let req := [Object (object_type v)] in let answer := serve E c 0 req in
      ns = [Acquired c req answer] /\ next (client d) = S c /\
      settled_at d (Raw p) (left_by w) /\ stands eq (memory (blocks d)) (moved_from v) (left_by w) [] /\
      numbered d /\
      match answer with
      | Some ex => z = Thrown ex /\ restored h d /\ NativeUnrSpecialRecovery.dispose E base d
      | None => exists y, z = Normal (HVal y) /\ enlarged (n+1) h d /\
          stands eq (memory (blocks d)) (box v) y (next (blocks b) :: cells) /\
          forall k K, reach E kernel_special (TRunning (TDelete y k) K d)
            (fun ms x => ms = [] /\ exists f, x = TRunning k K f /\ restored h f /\ numbered f /\
              NativeUnrSpecialRecovery.dispose E base f)
      end).

Local Lemma boxed_argument : forall E h n b v w, numbered h -> enlarged n h b ->
  below (next (client b)) (memory (client b)) ->
  is_object v -> movable v = true -> stands eq (memory (blocks b)) v w (seq (next (blocks h)) n) ->
  boxed E h n b v w.
Proof.
  intros * Nu More Low Obj Move Rep. cbv beta delta [boxed]. intros p s c cells t source target base.
  split; [exact Low|].
  pose proof (numbered_enlarged _ _ _ More Nu) as Names.
  assert (Build : Factory.factory E source s p target t v w cells eq).
  { apply Factory.move_to_box; [exact Obj|exact Move| | | |reflexivity| |exact Rep| |exact Names].
    - eapply fetch_cell. apply lookup_cons_eq.
    - unfold p,s. exact (Nat.neq_succ_diag_r _).
    - apply assign_cell_here.
    - apply raw_cell with (g := 0). apply lookup_cons_eq.
    - apply seq_NoDup. }
  destruct Build as [Entered Run]. split; [exact Entered|].
  eapply twp_mono; [exact (numbered_twp _ _ _ _ _ _ Run Names)|].
  intros ns d z [(u & Take & Blocks & Clock & Spent & Left & Made) Nd] req answer.
  change (blocks u = blocks b) in Blocks. fold c in Clock.
  destruct Made as (Trace & Rest & Count & End).
  rewrite Clock in Count,Trace,End. fold req answer in Trace,End.
  split; [exact Trace|]. split; [exact Count|]. split; [exact Spent|].
  split; [exact Left|]. split; [exact Nd|].
  assert (Prior : enlarged n h u) by (unfold enlarged; rewrite Blocks; exact More).
  assert (Leave : forall X, restored h (without X d) ->
    NativeUnrSpecialRecovery.dispose E base (without X d)).
  { intros X Restored k K. unfold peek.
    eapply reach_look; [exact (NativeUnrSpecialEffects.settled_without X d (Raw p) (left_by w) I Spent)|].
    eapply NativeUnrSpecialEnd.end_goal_holds;
      [exact (left_goal_holds _ _ _ _ _ Rep Move _)|constructor|exact (numbered_without X d Nd)|].
    rewrite without_nil. apply reach_here. split; [reflexivity|]. exists (without X d).
    split; [reflexivity|]. split; [exact Restored|]. split; [exact (numbered_without X d Nd)|].
    split; [reflexivity|].
    destruct (NativeUnrSpecialEffects.leaves_put_at (Raw p) (left_by w) t u eq_refl Take)
      as (a & Put & [Cl _]).
    destruct (raw_write (next (client b)) 0 w _ t a (lookup_cons_eq _ _ _) Put) as (_ & _ & j & Write).
    unfold release. cbn [without client base]. rewrite (proj1 Rest),Cl,Write.
    cbn [t Machine.born client memory]. rewrite update_cons_eq, Nat.eqb_refl. reflexivity. }
  destruct z as [a|ex],answer as [e|]; try contradiction.
  - destruct End as (y & -> & New & Stored).
    rewrite Blocks in Stored. pose proof (enlarged_trans _ _ _ _ _ Prior New) as All.
    exists y. split; [reflexivity|]. split; [exact All|]. split; [exact Stored|]. intros k K.
    assert (Fresh : NoDup (next (blocks b) :: cells)).
    { constructor; [|apply seq_NoDup]. intros Inc. apply in_seq in Inc. rewrite (proj1 More) in Inc. lia. }
    eapply NativeUnrSpecialEnd.end_goal_holds; [exact Stored|exact Fresh|exact Nd|].
    rewrite (without_same _ (seq (next (blocks h)) (n+1))).
    2: { intros a. change (next (blocks b) = a \/ In a cells <-> In a (seq (next (blocks h)) (n+1))).
      unfold cells. rewrite !in_seq, (proj1 More). lia. }
    apply reach_here. split; [reflexivity|]. eexists. split; [reflexivity|].
    pose proof (NativeUnrSpecialReturn.give_back_new h (n+1) d Nu All) as Back.
    exact (conj Back (conj (numbered_without _ d Nd) (Leave _ Back))).
  - destruct End as (-> & Back & Time). split; [reflexivity|].
    assert (Returned : restored h d).
    { unfold restored. rewrite Back, Time. exact (NativeUnrSpecialReturn.give_back_new h n u Nu Prior). }
    split; [exact Returned|]. specialize (Leave []). now rewrite without_nil in Leave; apply Leave.
Qed.

Definition readable E h r v :=
  let s := fst (located (client h) r) in let p := snd (located (client h) r) in
  exists c n t w,
    lookup (root p) (memory s) = Some c /\ fetch (memory s) p = Some v /\
    enlarged n h t /\ numbered t /\
    let cells := seq (next (blocks h)) n in
    let b := HStore s (autos h) (blocks t) (operation h) (asked h) in
    stands eq (memory (blocks t)) v w cells /\ boxed E h n b v w /\
    forall route o, path_get route v = Some (enc_box o) ->
      exists l A, incl A cells /\
        NativeUnrSpecialBoxAccess.matching_access E s
          (fold_left (extend (generation c)) route p) o (pushed w b) l A eq /\
        read_until_release E h n b w l o /\
        exists y, settled_at (pushed w b) l y /\
          stands eq (memory (blocks b)) (enc_box o) y A /\
          selected E (pushed w b) (fold_left (extend (generation c)) route p) l o y A /\
          NativeUnrBoxProjection.moved_box E s (fold_left (extend (generation c)) route p)
            (pushed w b) l o y A.

Lemma live_location : forall u r v, below (next u) (memory u) ->
  NativeKernelObjectMatch.argument_value (memory u) r = Some v ->
  let s := fst (located u r) in let p := snd (located u r) in
  below (next s) (memory s) /\ fetch (memory s) p = Some v.
Proof.
  intros u [w|p|p] v Low Get; [|exact (conj Low Get)|exact (conj Low Get)].
  injection Get as ->. cbn [located fst snd Machine.born memory next]. split.
  - apply below_cons; [eapply below_later; [exact Low|]|]; lia.
  - eapply fetch_cell. apply lookup_cons_eq.
Qed.

Local Lemma reads : forall E h r v, numbered h -> below (next (client h)) (memory (client h)) ->
  NativeKernelObjectMatch.matches_argument (memory (client h)) r v = true ->
  is_object v -> backed v -> readable E h r v.
Proof.
  intros E h r v Nu Low Matched Obj [Plain [Stores [_ [Move Children]]]].
  apply NativeKernelObjectMatch.exact_argument in Matched.
  unfold readable. set (s := fst (located (client h) r)). set (p := snd (located (client h) r)).
  destruct (live_location (client h) r v Low Matched) as [Fresh Read]. fold s p in Read.
  destruct (lookup (root p) (memory s)) as [c|] eqn:Cell.
  2: { unfold fetch in Read. rewrite Cell in Read. discriminate Read. }
  destruct (Stores h) as (n & t & w & More & Rep & Store).
  exists c,n,t,w. split; [reflexivity|]. split; [exact Read|]. split; [exact More|].
  split; [exact (numbered_enlarged _ _ _ More Nu)|].
  set (b := HStore s (autos h) (blocks t) (operation h) (asked h)).
  pose proof (lies_stands _ _ _ _ _ (Store eq)) as Heap.
  split; [exact Heap|]. split; [exact (boxed_argument E h n b v w Nu More Fresh Obj Move Heap)|].
  intros route o Path.
  destruct (NativeUnrBoxProjection.nested eq (pushed w b) o _ route _ _ _ (newest b)
    (Store eq) Plain (incl_refl _) (settled_newest _ _) Path)
    as (l & a & A & Slot & Inc & Stand & Pl & _ & Safe).
  pose proof (eq_trans (NativeKernelLentPlaces.fetch_extended _ _ _ _ route Cell Read) Path) as At.
  pose proof (NativeUnrSpecialBoxAccess.dispatch E s _ o (pushed w b) l a A eq At Slot Stand) as Both.
  exists l,A. split; [exact Inc|]. split; [exact Both|]. split.
  - exact (scoped_read E h n b v w l _ o A Nu More (lies_stands _ _ _ _ _ (Store eq)) Both).
  - exists a. split; [exact Slot|]. split; [exact Stand|].
    pose proof (numbered_enlarged _ _ _ More Nu) as Names.
    split; [exact (selected_copy E (pushed w b) _ _ _ _ _ Names At Slot Stand Pl (Children _ _ Path))|].
    exact (NativeUnrBoxProjection.move_then_assign E s _ (pushed w b) l o a A Names Slot At Stand
      (Safe (seq_NoDup _ _) I) (Children _ _ Path) Pl).
Qed.

From CppL Require NativeUnrDefinitionParameter.

Definition inputs i h :=
  match i with
  | NativeUnrTarget.Check c _ =>
      readable (machine c) h (goal_argument c) (enc_prop (goal c)) /\
      readable (machine c) h (evidence_argument c) (enc_evid (evidence c))
  | NativeUnrTarget.CheckGap c _ =>
      readable (open_machine c) h (open_goal_argument c) (enc_any_prop (open_goal c)) /\
      readable (open_machine c) h (open_evidence_argument c) (enc_any_evid (open_evidence c))
  | _ => NativeUnrDefinitionParameter.on_entry i
  end.

Theorem from_image : forall i h, numbered h -> NativeUnrTarget.represented i ->
  match i with
  | NativeUnrTarget.Check c im => check_caller c im (client h) = true
  | NativeUnrTarget.CheckGap c im => open_caller c im (client h) = true
  | _ => True end -> inputs i h.
Proof.
  intros [c im|x|c im|x] h Nu Represented Image.
  2: exact (NativeUnrDefinitionParameter.from_caller (NativeUnrTarget.Define x) Represented).
  3: exact (NativeUnrDefinitionParameter.from_caller (NativeUnrTarget.DefineGap x) Represented).
  - destruct (caller_supplied c im (proj1 Represented)) as (_ & _ & _ & _ & _ & _ & Goal & Proof & _).
    apply lies_representable, prop_fits' in Goal.
    apply lies_representable, evidence_fits in Proof.
    unfold check_caller, check_slots in Image. rewrite !andb_true_iff in Image.
    destruct Image as [[Stack [[[_ G] K] _]] _].
    apply NativeKernelSubtractionInputs.live_check_exact, NativeKernelCallerLifetime.stacked_below in Stack.
    split.
    + apply reads; [exact Nu|exact Stack|exact G|exact I|]. rewrite <- (proj2 (prop_is_open _ Goal)). apply proposition_input.
    + apply reads; [exact Nu|exact Stack|exact K|exact I|]. rewrite <- (proj2 (evid_is_open _ Proof)). apply evidence_input.
  - unfold open_caller, open_slots in Image. rewrite !andb_true_iff in Image.
    destruct Image as [[Stack [[[_ G] K] _]] _].
    apply NativeKernelSubtractionInputs.live_check_exact, NativeKernelCallerLifetime.stacked_below in Stack.
    split.
    + exact (reads _ _ _ _ Nu Stack G I (proposition_input _)).
    + exact (reads _ _ _ _ Nu Stack K I (evidence_input _)).
Qed.

(* Compare the actual caller goal with the accepted claim.  The two
   copies have separate live blocks.  Destruction of the inspection
   object releases precisely the later allocation, with no request. *)
From CppL Require Import NativeUnrTableTree NativeUnrSpecialReturn NativeUnrSpecialRecovery.
From CppL Require NativeUnrSpecialCompare NativeUnrSpecialBoxAssign NativeKernelCapabilityMembers.

Definition comparison c h n p d :=
  let v := enc_prop (goal c) in
  exists m t w,
    enlarged m d t /\ numbered t /\
    stands eq (memory (blocks t)) v p (seq (next (blocks h)) n) /\
    stands eq (memory (blocks t)) v w (seq (next (blocks d)) m) /\
    let b := HStore (client d) (autos d) (blocks t) (operation d) (asked d) in
    twp (machine c) kernel_special (scoped w (fun _ => kcompare p w)) b
      (fun ns y x => ns = [] /\ x = Normal true /\ restored d y /\ numbered y /\
        client y = client d /\ memory (autos y) = memory (autos d) /\
        operation y = operation d /\ asked y = asked d).

Theorem checked_goal : forall c im result v h n z P p d,
  NativeUnrTarget.represented (NativeUnrTarget.Check c im) ->
  check_caller c im (client d) = true -> NativeUnrTarget.publication c result v ->
  NativeKernelCapabilityMembers.claim (payload P (revision c) true) = Some (v,revision c) ->
  conversion (machine c) h n z P p (revision c) true -> blocks d = blocks z ->
  comparison c h n p d.
Proof.
  intros * Rep Image Publish Claim Run Same.
  destruct (NativeUnrBoxProjection.at_exit _ _ _ _ _ _ _ _ Run Same) as [Names Heap].
  destruct (recovered_claim _ _ _ _ _ Heap) as (q & Read & Output).
  rewrite NativeKernelCapabilityMembers.claim_acceptance in Read. injection Read as <-.
  assert (Value : enc_of_prop P = v).
  { change (Some (enc_of_prop P,revision c) = Some (v,revision c)) in Claim. now injection Claim. }
  destruct Publish as (Q & k & cap & _ & _ & V & Goal & _).
  assert (Agree : enc_of_prop P = enc_prop (goal c)) by (rewrite Value,V,Goal; reflexivity).
  rewrite Agree in Output.
  destruct (caller_supplied c im (proj1 Rep)) as (_ & _ & _ & _ & _ & _ & Fits & _).
  apply lies_representable, prop_fits' in Fits.
  destruct (NativeKernelValues.prop_compares _ Fits _ Fits) as (ans & Eq & Decide).
  assert (Yes : ans = true) by exact (proj2 Decide eq_refl). subst ans.
  rewrite compared_goal_holds in Eq.
  set (v0 := enc_prop (goal c)) in *.
  assert (Compared : compared v0 v0 = Some (Some true)).
  { destruct (compared v0 v0) as [[r|]|]; [now injection Eq as ->|discriminate|discriminate]. }
  destruct (from_image _ d Names Rep Image) as [GoalSlot _].
  destruct GoalSlot as (cell & m & t & w & _ & _ & More & Nt & Input & _).
  pose proof (lies_stands _ _ _ _ _ (NativeUnrSpecialBoxAssign.lies_enlarged _ _ _ _ _ _ _ Names
    (stands_lies _ _ _ _ _ Output) More)) as Left.
  exists m,t,w. split; [exact More|]. split; [exact Nt|]. split; [exact Left|]. split; [exact Input|].
  set (b := HStore (client d) (autos d) (blocks t) (operation d) (asked d)).
  eapply owning_local with (v := v0) (A := seq (next (blocks d)) m); [apply seq_NoDup|].
  eapply twp_mono; [exact (NativeUnrSpecialCompare.compare_goal_holds eq (machine c) (pushed w b)
    v0 v0 p w _ _ Left Input ltac:(rewrite Compared; discriminate))|].
  intros ns a x (-> & (Cl & Bl & Op & Ask & Mem & Time) & End).
  rewrite Compared in End. split; [exact Mem|]. split; [exact Time|].
  assert (Na : numbered a) by (unfold numbered; rewrite Bl; exact Nt).
  split; [exact Na|]. split; [rewrite Bl; exact Input|].
  split; [reflexivity|]. split; [exact End|].
  split.
  - change (restored d (without (seq (next (blocks d)) m) a)).
    apply give_back_new; [exact Names|]. unfold enlarged. rewrite Bl. exact More.
  - split; [exact (numbered_without (seq (next (blocks d)) m) a Na)|].
    exact (conj Cl (conj eq_refl (conj Op Ask))).
Qed.
