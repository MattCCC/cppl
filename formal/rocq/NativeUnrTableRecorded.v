From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrCalls NativeUnrBufferMachine NativeUnrKernelMembers
  NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree
  NativeUnrTableInsert NativeUnrTableMembers NativeUnrTableSites NativeUnrTableParked NativeUnrTableStored
  NativeUnrChoices NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared NativeUnrTableTurns
  NativeUnrSpecialSource NativeUnrTableStack NativeUnrTableDispatch NativeUnrTableCallbacks NativeUnrTableQuestions
  NativeUnrTablePicked NativeUnrTablePickedWalk NativeUnrTablePickedPolicy NativeUnrTablePickedDivisions
  NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks.
From CppL Require NativeUnrRun NativeUnrMarks NativeCxxDirected NativeCxxOrderBridge NativeCxxHeapLogic NativeCxxLogic
  ResourceCall NativeUnrBufferReturn
  NativeUnrBufferHost NativeUnrBufferSource NativeUnrBufferJoin NativeUnrBufferEndpoint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation turning := NativeCxxOrderBridge.turning.

(* Questions name a row. The comparator itself must use exactly the
   original picks and turns, including when it unwinds. *)
Lemma comparison_turns : forall E u M n p q g c z d r,
  taken_comparison E u M n p q g c z d r ->
  forall v, named (turning E v) n (State M c) = Some z ->
  inside (c + code_width n) d (turn E) v ->
  taken_comparison E v M n p q g c z d r.
Proof.
  intros * (_ & Keep & Draw) v Name Same.
  split;[exact Name|]. split;[exact Same|].
  intros sigma j. destruct (Draw sigma j) as (es & Steps & Cost & Run).
  exists es. split;[exact Steps|]. split;[exact Cost|]. intros k K.
  assert (Live : ~ ended (ends k K (State M d) r)) by (destruct r;exact (fun F => F)).
  destruct (drawn_turns _ _ _ _ _ _ _ _ (Run k K) Live) as (_ & _ & Replay).
  apply (Replay v). intros i L. destruct r;cbn [clock ends next] in L;change (v i = u i);
    rewrite Same,Keep by exact L;reflexivity.
Qed.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation real i := (course drawing reply event count (stepping i) (reply_at (actual i))).
Local Abbreviation width ctx := (List.length (cells (original_tree ctx))).
Local Abbreviation runs_table E ctx := (walk cursor event (table_step E ctx)).
Local Abbreviation turns := (nat -> nat).
Definition set_code (E : platform) (base : turns) c n z :=
  turn (spelling (turning E base) c (code_width n) (code_of z)).
(* Once the last actual comparator has returned the library may consult
   again, including after copying a freshly acquired row. No subsequent
   digit in this member may name another comparator. *)
Definition finish_code (base : turns) c := fun j => if j <? c then base j else 0.

(* Record exactly the question that starts an actual comparator. *)
Definition remember_row E (ctx : context) (st : cursor) (base : turns) :=
  match st with
  | InTable c _ x =>
      match tstep E kernel_special x with
      | Some _ => base
      | None =>
          match x with
          | TRunning (TAsk o (HLoc a) (HLoc b) _) _ _ =>
              if Pos.eqb o C_TypedTermOrder then
                match query_at (temporary ctx) (cells (original_tree ctx)) a b with
                | Some z => set_code E base c (width ctx) z
                | None => base
                end
              else base
          | _ => base
          end
      end
  | InComparator _ _ _ _ => base
  end.

Fixpoint collected E ctx st (es : list event) (base : turns) :=
  match es with
  | [] => base
  | _ :: rest =>
      match table_step E ctx st with
      | Some (_,st') => collected E ctx st' rest (remember_row E ctx st base)
      | None => base
      end
  end.

Lemma collected_join : forall E ctx x es y, runs_table E ctx x es y ->
  forall fs base, collected E ctx x (es ++ fs) base =
    collected E ctx y fs (collected E ctx x es base).
Proof.
  intros * Run. induction Run as [x|x e y es z First _ IH]; intros fs base.
  - reflexivity.
  - cbn [app collected]. rewrite First. apply IH.
Qed.

Lemma collected_text : forall E x es ns y, truns E kernel_special x es ns y ->
  forall ctx c sigma base, collected E ctx (InTable c sigma x) es base = base.
Proof.
  intros * Run. induction Run as [x|x e y es ns z Step _ IH]; intros ctx c sigma base.
  - reflexivity.
  - cbn [collected table_step remember_row]. rewrite Step. apply IH.
Qed.

Lemma collected_callback : forall i d es z, real i d es z -> forall ctx h k K base,
  collected (actual i) ctx (after_callback (width ctx) h k K d) es base = base.
Proof.
  intros * Run. induction Run as [d|[sigma x] e w es z One Rest IH]; intros ctx h k K base.
  - reflexivity.
  - unfold stepping in One. rewrite pace_on in One. cbn [fst snd] in One.
    rewrite same_entered, same_opened in One.
    replace (replying (environment i) (reply_at (actual i))) with (actual i) in One by reflexivity.
    destruct (step _ _ _ _ x) as [[a y]|] eqn:Step; [|discriminate One].
    injection One as -> <-.
    assert (Active : after_callback (width ctx) h k K (sigma,x) = InComparator h k K (sigma,x)).
    { destruct x; [reflexivity|reflexivity|discriminate Step]. }
    rewrite Active. cbn [collected]. cbv beta iota delta [table_step relay fst snd remember_row]. rewrite Step. apply IH.
Qed.

Lemma collected_question : forall i n t M p q g c h a b k K z d r sigma body tau,
  NoDup (cells t) -> poses (Auto (at_cell n)) (cells t) a b z ->
  real i (sigma,callback (fst (row_places g p q z)) (snd (row_places g p q z))
          (State M (c + code_width (List.length (cells t))))) body (tau,answer r (State M d)) ->
  forall base, collected (actual i) (Context n t M p q g)
    (InTable c sigma (TRunning (TAsk C_TypedTermOrder (HLoc a) (HLoc b) k) K h)) body base =
    set_code (actual i) base c (List.length (cells t)) z.
Proof.
  intros * Unique Pos Run base.
  pose proof (collected_callback _ _ _ _ Run (Context n t M p q g) h k K
    (set_code (actual i) base c (List.length (cells t)) z)) as Eq.
  destruct body as [|e es].
  - destruct r;inversion Run.
  - cbn [after_callback callback snd] in Eq.
    cbn [collected table_step remember_row tstep tperform ask_at temporary original_tree table_generation table_place key_place source_memory] in Eq |- *.
    rewrite (query_exact _ _ _ _ _ Unique Pos). exact Eq.
Qed.

Lemma finish_quiet : forall E base n M c v, inside c (c + digits n) (finish_code base c) v ->
  settles (turning E v) n (State M c) (State M (c + digits n)).
Proof.
  intros * Same. unfold finish_code,digits in Same. unfold settles,digits. destruct (Nat.eqb n 0).
  - rewrite Nat.add_0_r. reflexivity.
  - split;[|symmetry;exact (turned_is n (State M c))].
    apply named_silent. intros i Hi. cbn [next]. change (turn (turning E v)) with v.
    rewrite Same by lia. rewrite (proj2 (Nat.ltb_ge (c+i) c) ltac:(lia)). reflexivity.
Qed.

Lemma read_code : forall E u M n p q g c z f r base v,
  taken_comparison E u M n p q g c z f r ->
  NativeCxxMachine.row_of z < n -> c + code_width n <= f ->
  (forall j, c <= j -> base j = turn E j) ->
  inside c f (set_code E base c n z) v -> taken_comparison E v M n p q g c z f r.
Proof.
  intros * Taken Fit Le Future Reads. apply (comparison_turns _ _ _ _ _ _ _ _ _ _ _ Taken).
  - apply named_spelled;[exact Fit|]. intros j Bound.
    cbn [next]. change (turn (turning E v)) with v. rewrite Reads by lia.
    unfold set_code. rewrite (spelling_there _ _ _ _ _ Bound). apply digit_spelled.
  - intros j Bound. rewrite Reads by lia. unfold set_code.
    rewrite spelling_outside by lia. exact (Future j ltac:(lia)).
Qed.

Lemma collected_notes : forall i n t M p q g c x ms y
  (Walk : picked_walk (actual i) (Auto (at_cell n)) t M p q g c x ms y) sigma es tau,
  followed i Walk sigma es tau -> forall ns, ms = noting ns ->
  runs_table (actual i) (Context n t M p q g) (InTable c sigma x) es (InTable c tau y) /\
  forall base, collected (actual i) (Context n t M p q g) (InTable c sigma x) es base = base.
Proof.
  intros * Follow. destruct Follow as [c x es notes y Steps Def sigma|c x es h a b k K z f r]; intros ns Eq.
  - split;[exact (runs_table_text _ _ _ _ _ Steps _ _ _)|exact (collected_text _ _ _ _ _ Steps _ _ _)].
  - destruct r,ns;discriminate.
Qed.

Theorem collected_script : forall i n t M p q g c x ms y
  (Walk : picked_walk (actual i) (Auto (at_cell n)) t M p q g c x ms y) sigma es tau,
  NoDup (cells t) -> followed i Walk sigma es tau ->
  NativeCxxLogic.below c M -> forall pre ns qs last d u, ms = pre ++ noting ns ->
  script (Auto (at_cell n)) (cells t) pre qs last ->
  taken_script (actual i) u M (List.length (cells t)) p q g c qs last d ->
  forall base, (forall j, c <= j -> base j = turn (actual i) j) ->
  let ctx := Context n t M p q g in
  let code := collected (actual i) ctx (InTable c sigma x) es base in
  exists f, runs_table (actual i) ctx (InTable c sigma x) es (InTable f tau y) /\
    c <= f <= d /\ outside c f base code /\
    forall v, inside c d (finish_code code f) v ->
      taken_script (actual i) v M (width ctx) p q g c qs last d.
Proof.
  intros * Unique Follow.
  assert (Apart : off_storage (Auto (at_cell n))) by exact I.
  induction Follow as [c x es notes y Steps Def sigma|c x es h a b k K z f r tail y Steps Def Cl Rank L R Le Typed
                  Pick More sigma body mid rest tau C Cost Later IH];
    intros Low pre ns qs last d u Eq Script Taken base Future ctx code.
  - destruct qs as [|[q' bit] qs].
    + destruct last as [[q' e]|].
      * destruct Script as (xs & l & v & -> & Ans & _). inversion Ans; subst. destruct notes; discriminate.
      * inversion Script; subst. inversion Taken; subst.
        exists c. split;[exact (runs_table_text _ _ _ _ _ Steps _ _ _)|].
        split;[lia|]. unfold code. rewrite (collected_text _ _ _ _ _ Steps).
        split;[intros j _;reflexivity|]. intros v Reads. constructor. eapply finish_quiet. exact Reads.
    + destruct (script_step _ _ _ _ _ _ _ Script) as (l & v & s & w & rest & -> & _). destruct notes; discriminate.
  - pose proof (runs_table_text _ _ _ _ _ Steps ctx c sigma) as Prefix.
    pose proof (runs_question i n t M p q g c h a b k K z f r sigma body mid Unique Rank C) as Call.
    unfold code. rewrite (collected_join _ _ _ _ _ Prefix), (collected_text _ _ _ _ _ Steps).
    unfold ctx. rewrite (collected_join _ _ _ _ _ Call), (collected_question i n t M p q g c h a b k K z f r sigma body mid Unique Rank C).
    pose proof (poses_row _ _ _ _ _ Rank) as Fit.
    set (next_code := set_code (actual i) base c (List.length (cells t)) z).
    assert (Earlier : outside c f base next_code).
    { intros j Time. unfold next_code,set_code. rewrite spelling_outside by lia. reflexivity. }
    destruct qs as [|[q' bit] qs].
    + destruct last as [[q' e]|].
      * destruct Script as (xs & l & v & -> & Ans & Pos). inversion Ans; subst.
        destruct r as [bit|ex]; [discriminate|]. injection Eq as -> -> -> ->.
        rewrite <- (one_rank _ _ _ _ _ _ Apart Unique Rank Pos) in Taken |- *.
        inversion Taken as [|? ? ? ? Done|]; subst.
        pose proof (answered_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Low L R Pick Done) as <-.
        destruct (collected_notes _ _ _ _ _ _ _ _ _ _ _ More _ _ _ Later ns eq_refl) as (Stop & Quiet).
        exists f. split;[eapply runs_join;[exact Prefix|eapply runs_join;[exact Call|exact Stop]]|].
        rewrite Quiet. split;[lia|]. split;[exact Earlier|].
        intros v' Reads. constructor. eapply read_code; [exact Done|exact Fit|exact Le|exact Future|].
        intros j Time. rewrite Reads by exact Time. unfold finish_code. rewrite (proj2 (Nat.ltb_lt j f) ltac:(lia)). reflexivity.
      * inversion Script; subst. destruct r,ns; discriminate.
    + destruct (script_step _ _ _ _ _ _ _ Script) as (l & v & s & w & marks & -> & Pos & Tail).
      destruct r as [bit'|ex]; [|discriminate]. injection Eq as -> -> _ _ -> ->.
      rewrite <- (one_rank _ _ _ _ _ _ Apart Unique Rank Pos) in Taken |- *.
      inversion Taken as [| |? ? ? ? ? ? ? First Next]; subst.
      pose proof (answered_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Low L R Pick First) as <-.
      assert (Low' : NativeCxxLogic.below f M) by (eapply NativeCxxLogic.below_later; [exact Low|lia]).
      assert (Fresh : forall j, f <= j -> next_code j = turn (actual i) j).
      { intros j Bound. rewrite Earlier by lia. apply Future. lia. }
      destruct (IH Low' marks ns qs last d u eq_refl Tail Next next_code Fresh)
        as (finish & End & Bounds & Outside & Read).
      exists finish. split;[eapply runs_join;[exact Prefix|eapply runs_join;[exact Call|exact End]]|].
      split;[lia|]. split.
      * intros j Time. rewrite Outside,Earlier by lia. reflexivity.
      * intros v' Reads. eapply Another;[|apply Read;intros j Time;apply Reads;lia].
        eapply read_code;[exact First|exact Fit|exact Le|exact Future|].
        intros j Time. rewrite Reads by lia. unfold finish_code. rewrite (proj2 (Nat.ltb_lt j finish) ltac:(lia)).
        apply Outside. lia.
Qed.

Definition heard x base :=
  match x with
  | AtText E _ ctx st => remember_row E ctx st base
  | _ => base
  end.
Definition at_receipt x base :=
  match x with
  | AtText E _ ctx (InTable c _ _) => finish_code base c
  | _ => base
  end.

(* This fold occurs only in proofs about a physical trace. The host
   updates heard once per event and consults at_receipt on delivery. *)
Fixpoint answers_on x (es : list event) (base : turns) : turns :=
  match es with
  | [] => base
  | _ :: tail =>
      match tail with
      | [] => at_receipt x base
      | _ :: _ =>
          match segment_step x with
          | Some (_,y) => answers_on y tail (heard x base)
          | None => base
          end
      end
  end.
Definition answers s p es := answers_on (AtSite s p) es (turn (fst p)).

Lemma answers_step : forall x e y, segment_step x = Some (e,y) ->
  forall es base, es <> [] ->
  answers_on x (e :: es) base = answers_on y es (heard x base).
Proof.
  intros * Step [|j rest] base Nonempty;[contradiction|].
  cbn [answers_on]. now rewrite Step.
Qed.

Lemma one_finish : forall X (step : X -> option (event * X)) x es z, walk X event step x es z ->
  step z = None -> forall fs y, walk X event step x fs y ->
  step y = None -> es = fs /\ z = y.
Proof.
  intros * Run. induction Run as [x|x e a es z Step Tail IH]; intros End fs y Path Stop.
  - inversion Path;subst;[auto|congruence].
  - inversion Path as [|? f b rest ? First Later];subst;[congruence|].
    rewrite Step in First. injection First as <- <-.
    destruct (IH End _ _ Later Stop) as [-> ->]. auto.
Qed.

Lemma one_receipt : forall x es z, walk segment event segment_step x es z ->
  segment_step z = None -> forall fs y, walk segment event segment_step x fs y ->
  segment_step y = None -> es = fs /\ z = y.
Proof. exact (one_finish segment segment_step). Qed.

Lemma same_receipt : forall E ctx x es c sigma h r,
  runs_table E ctx x es (InTable c sigma (lands TReturn [] h r)) ->
  forall fs d tau, runs_table E ctx x fs (InTable d tau (lands TReturn [] h r)) ->
  es = fs /\ c = d /\ sigma = tau.
Proof.
  intros * First fs d tau Second.
  assert (End : forall k picks, runs_table E ctx (InTable k picks (lands TReturn [] h r))
      [exit_event r] (InTable k picks (exit_state h r))).
  { intros. eapply Move; [cbn [table_step]; rewrite exit_step; reflexivity|constructor]. }
  destruct (one_finish _ _ _ _ _ (runs_join _ _ _ _ _ _ _ First (End c sigma)) eq_refl
    _ _ (runs_join _ _ _ _ _ _ _ Second (End d tau)) eq_refl) as (Eq & Who).
  split;[now apply app_inv_tail in Eq|]. injection Who as -> ->. auto.
Qed.

Lemma answers_text : forall E ctx x es z, runs_table E ctx x es z ->
  forall w c tau h r, z = InTable c tau (lands TReturn [] h r) ->
  forall base, answers_on (deliver E w ctx x) (es ++ [exit_event r]) base =
    finish_code (collected E ctx x es base) c.
Proof.
  intros * Run. induction Run as [x|x e y es z Step Tail IH]; intros w c tau h r End base.
  - subst. destruct r;reflexivity.
  - assert (Active : receive E w x = None).
    { destruct x as [l sigma [cmd K store|ex K store|o]|]; try reflexivity. discriminate Step. }
    assert (Next : segment_step (deliver E w ctx x) = Some (e,deliver E w ctx y)).
    { unfold deliver at 1. rewrite Active. cbn [segment_step]. now rewrite Step. }
    cbn [app]. rewrite (answers_step _ _ _ Next) by (destruct es; discriminate).
    rewrite (IH w c tau h r End). cbn [collected]. rewrite Step.
    unfold deliver. rewrite Active. reflexivity.
Qed.

(* The duration comes from the same receipt that restores the caller.
   No turn, pick or subsequent caller command is examined to infer it. *)
Definition due x :=
  match x with
  | AtText _ w _ (InTable _ _ st) =>
      match st with
      | TRunning (TReturn v) [] h =>
          match read_end w h (Normal v) with Some (_,_,n) => n | None => 0 end
      | _ => 0
      end
  | _ => 0
  end.

Definition receipt x es ticks :=
  exists prefix e y, es = prefix ++ [e] /\ walk segment event segment_step x prefix y /\ due y = ticks.

Lemma receipt_member : forall s p w ctx T id args initial es c tau h r,
  dispatch_site s p = Some (w,TRunning (TCall false T id args TReturn) [] initial) ->
  context_at s w = Some ctx ->
  let x := InTable (next (client initial)) (fst (snd p))
    (TRunning (TCall false T id args TReturn) [] initial) in
  runs_table (fst p) ctx x es (InTable c tau (lands TReturn [] h r)) ->
  forall saved a n, read_end w h r = Some (saved,a,n) ->
  receipt (AtSite s p) (es ++ [exit_event r]) n.
Proof.
  intros * Send Setup x Run saved a n Read.
  exists es,(exit_event r),(AtText (fst p) w ctx (InTable c tau (lands TReturn [] h r))).
  split;[reflexivity|]. split.
  - destruct es as [|e es];[destruct r;inversion Run|].
    inversion Run as [|? ? y ? ? Step Tail];subst.
    change (Some (Action Control,InTable (next (client initial)) (fst (snd p))
      (TRunning (kernel_special false T id args) [TCaller TReturn] initial)) = Some (e,y)) in Step.
    injection Step as <- <-.
    assert (Launch : segment_step (AtSite s p) =
      Some (Action Control, AtText (fst p) w ctx (InTable (next (client initial)) (fst (snd p))
        (TRunning (kernel_special false T id args) [TCaller TReturn] initial)))).
    { cbn [segment_step]. assert (Start : launch_site s p = Some (Action Control,w,
        TRunning (kernel_special false T id args) [TCaller TReturn] initial)).
      { unfold launch_site. rewrite Send. reflexivity. }
      rewrite Start,Setup. reflexivity. }
    eapply Move;[exact Launch|].
    pose proof (segment_body _ _ _ _ _ Tail w) as More. destruct r;exact More.
  - destruct r as [v|ex].
    + cbn [due lands]. now rewrite Read.
    + cbn [read_end] in Read. now injection Read as _ _ <-.
Qed.

Lemma answers_member : forall s p w ctx T id args initial es c tau h r,
  dispatch_site s p = Some (w,TRunning (TCall false T id args TReturn) [] initial) ->
  context_at s w = Some ctx ->
  let x := InTable (next (client initial)) (fst (snd p))
    (TRunning (TCall false T id args TReturn) [] initial) in
  runs_table (fst p) ctx x es (InTable c tau (lands TReturn [] h r)) ->
  answers s p (es ++ [exit_event r]) =
    finish_code (collected (fst p) ctx x es (turn (fst p))) c.
Proof.
  intros * Send Setup x Run. destruct es as [|e es];[destruct r;inversion Run|].
  inversion Run as [|? ? y ? ? Step Tail];subst.
  change (Some (Action Control,InTable (next (client initial)) (fst (snd p))
    (TRunning (kernel_special false T id args) [TCaller TReturn] initial)) = Some (e,y)) in Step.
  injection Step as <- <-.
  assert (Launch : segment_step (AtSite s p) =
    Some (Action Control, AtText (fst p) w ctx (InTable (next (client initial)) (fst (snd p))
      (TRunning (kernel_special false T id args) [TCaller TReturn] initial)))).
  { cbn [segment_step]. assert (Start : launch_site s p = Some (Action Control,w,
      TRunning (kernel_special false T id args) [TCaller TReturn] initial)).
    { unfold launch_site. rewrite Send. reflexivity. }
    rewrite Start,Setup. reflexivity. }
  unfold answers. cbn [app]. rewrite (answers_step _ _ _ Launch) by (destruct es;discriminate).
  exact (answers_text _ _ _ _ _ Tail w c tau h r eq_refl (turn (fst p))).
Qed.

From CppL Require Import NativeUnrTableBirth NativeUnrTableQueries NativeUnrTablePathFind.
From CppL Require NativeKernelLinearValues.
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).

(* Every schedule of argument evaluations drives the same concrete
   questions. Read them off that run and use their answers at receipt. *)
Theorem recorded_find : forall i T same rs A M c B m op j cq gq t w s v p n g sigma own h k K,
  let key := at_cell n in let cmd := Invoke 135 [RLoc p;RLoc key] k in
  let first := at_host i sigma own h cmd K in
  let start := (sigma,Running cmd K (State M c)) in
  let site := Site p cq A (State B m) op j in
  i_order T = Some C_TypedTermOrder -> i_key T = RClass C_TypedTerm ->
  table_in B cq gq t -> NativeUnrTableCompared.shown same B t rs ->
  (exists keys, map fst rs = map NativeKernelLinearValues.enc_key keys /\ every NativeKernelLinearValues.key_fits keys) ->
  NativeKernelLinearValues.key_fits (w,s,v) -> fetch M key = Some (enc_typed w s v) -> map_at T rs g (State M c) p ->
  NativeUnrBufferEndpoint.client_at i first start ->
  exists full res es fs tau,
    let d := next (client full) in let r := found_at t g p res in
    let target := (tau,ends k K (State M d) r) in
    let back := response_point (actual i) tau own (at_clock h d) k K r 0 in
    walk segment event segment_step (AtSite site first) fs
      (AtClient (Site p cq A (blocks full) (operation full) (asked full)) back) /\
    through_call i start (table_reply i (answers site first fs)) es target /\
    NativeUnrBufferEndpoint.client_at i back target /\ requests es = requests fs /\
    blocks full = State B m /\ memory (autos full) = M.
Proof.
  intros * Order TypeKey Table Shown Keys Fit Read Mp At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (shown_length _ _ _ _ Shown) as Size.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
  destruct (typed_lookup (actual i) T same rs [] M c B m op j cq gq t w s v p key g TReturn []
    Order Table Shown Keys Fit Low Read Mp) as (ms & full & physical & res & Result & Walk & Blocks & Autos & Found & Same & Leads).
  destruct (typed_report _ _ _ _ _ _ _ w s v _ _ _ _ _ _ _ (turn (actual i)) Order TypeKey Size Read Mp Found Leads)
    as (u & qs & last & _ & Time & Script & Taken & _).
  destruct (drawn_dialogue i u _ _ _ _ _ _ _ _ _ _ _ _ Walk I Unique Low Mp ms [] qs last _
    (eq_sym (app_nil_r _)) Script Taken sigma) as (fs & _ & tau & Follow & _).
  destruct (collected_script i n _ _ _ _ _ _ _ _ _ Walk _ _ _ Unique Follow Low ms [] qs last _ u
    (eq_sym (app_nil_r _)) Script Taken (turn (actual i)) (fun _ _ => eq_refl)) as (f & Run & _ & _ & Replay).
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & View & _).
  pose proof (dispatch_lookup (actual i) sigma T rs p cq A (State B m) op j g n k K own h M c t
    Order TypeKey Size Mp View) as Send.
  pose proof (context_lookup p cq A B m op j gq t g n k K own h M c Table View) as Setup.
  pose proof (answers_member site first _ _ _ _ _ _ _ _ _ _ _ Send Setup Run) as Digest.
  set (plan := answers site first (fs ++ [exit_event physical])).
  assert (Use : taken_script (actual i) plan M (List.length (cells t)) p key g c qs last (next (client full))).
  { apply Replay. intros l _. unfold plan. rewrite Digest. reflexivity. }
  destruct (scheduled_lookup i plan T rs t p g M c n w s v _ _ _ Walk qs last res _
    Order TypeKey Size Unique Low Mp Read Found Script Use sigma)
    as (rs' & notes & tau' & Follow' & Cost & Run').
  destruct (followed_driver _ _ _ _ _ _ _ _ _ _ _ Walk _ _ _ Unique Follow') as (clock & Path).
  destruct (scheduled_invocation _ _ _ _ _ _ _ _ _ _ Run' k K) as [Through Restore].
  pose proof (lookup_segment i T rs B m op j cq gq t p n g M c sigma own h k K full physical res
    fs tau f Order TypeKey Size Mp Table At Blocks Same Run A) as Initial.
  pose proof (lookup_segment i T rs B m op j cq gq t p n g M c sigma own h k K full physical res
    rs' tau' clock Order TypeKey Size Mp Table At Blocks Same Path A) as Actual.
  pose proof (proj1 (one_receipt _ _ _ Initial eq_refl _ _ Actual eq_refl)) as Eq.
  exists full,res,(Action Control :: notes),(rs' ++ [exit_event physical]),tau'.
  split;[exact Actual|]. split;[rewrite <- Eq;exact Through|].
  split;[exact (read_back _ _ _ _ _ _ _ _ _ _ _ _ _ At Time Restore)|].
  split;[|exact (conj Blocks Autos)].
  unfold requests in *. rewrite flat_map_app. destruct physical;cbn [exit_event flat_map];now rewrite app_nil_r.
Qed.
