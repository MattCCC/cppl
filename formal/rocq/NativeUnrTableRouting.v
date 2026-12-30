From Stdlib Require Import List ZArith Arith Bool Wellfounded.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelLinearState NativeKernelObjects NativeKernelOrderedTable NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrBufferJoin NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableProjection NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableRangeSteps NativeUnrTableLoan
  NativeUnrTableTree NativeUnrTableStored NativeUnrSpecialSource NativeUnrTableStorage.
From CppL Require NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferSource NativeUnrBufferClosed
  NativeCxxLogic NativeUnrTableMembers NativeUnrTableSubtractCopy NativeUnrTableSubtractText
  NativeUnrTableCopyRun NativeUnrTableValuesDispatch NativeUnrTableEndpoint NativeUnrTablePosted.
From CppL Require NativeUnrTableClientPath.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module B := NativeUnrBufferEndpoint.
Module H := NativeUnrBufferHost.
Module A := NativeUnrTableEndpoint.
Module P := NativeUnrTablePosted.
Local Abbreviation store_view := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy).

Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Definition owner_at (v : option value) :=
  match v with Some (VIter p _) => Some (Place (root p) None (NativeCxxValue.path p)) | _ => None end.
Definition target (M : list (nat * cell)) (id : positive) args :=
  match id,args with
  | 123%positive,[RVal it] | 125%positive,[RVal it] => owner_at (Some it)
  | 124%positive,[RLoc it] => owner_at (fetch M it)
  | _,RLoc l :: _ => Some l
  | _,_ => None end.

Definition locals (r : heap) (src : state) (id : positive) args :=
  match id,args with
  | 137%positive,[RLoc p;RLoc _;RLoc (Place idx None [])] =>
    let M := memory src in
    match fetch M p with
    | Some (VMap (Some _) _ (RClass _) _) =>
    match addresses r (field idx F_terms),fetch M (at_cell idx) with
    | Some q,Some (VObj _ [_;(_,VInt _ x)]) =>
      match read_table (memory (space r)) q with
      | Some t => Some (State (NativeUnrTableValuesDispatch.expression_locals M idx t x) (next src))
      | None => None end
    | _,_ => None end
    | _ => Some src end
  | _,_ => Some src end.
Definition locate (r : heap) (p : B.point) :=
  match snd (snd p) with
  | H.PRunning (Invoke id args _) _ own h =>
    let src := store_view own h in
    match target (memory src) id args, locals r src id args with
    | Some l,Some a =>
      match addresses r l with
      | Some q => Some (Site l q a (space r) (calls r) (claims r))
      | None => None end
    | _,_ => None end
  | _ => None end.

(* Only the client's object lifetime events may affect the directory.
   Private BeginCell/EndCell steps of a suspended call use their own
   stores. On a table return or a write through operator[] retain the
   actual blocks and counters returned by that step. *)
Definition client_event (r : heap) p e :=
  match snd (snd (p : B.point)) with
  | H.PRunning _ _ _ _ | H.PUnwound _ _ _ _ =>
    match e with
    | BeginCell v => begin_cell r (B.clock p) v
    | EndCell a => end_cell r a
    | ChangeCell false l v => moved r l v
    | _ => r end
  | _ => r end.
Definition commit (r : heap) (v : P.point) e (w : P.point) :=
  match A.active (fst v),snd (A.active (fst w)) with
  | (_,AtText _ _ _ _),AtClient s _ => save r s
  | (b,AtClient _ p),AtClient s _ =>
    match b,e with
    | true,ChangeCell false _ _ => save r s
    | _,_ => client_event r p e end
  | _,_ => r end.

(* A reference read and a copy are different source operations.
   Remember the lvalue for exactly one transition. The physical
   constructor consumes its allocation decisions at Acquire. *)
Fixpoint expression_load p v :=
  match v with
  | VExp _ _ true w | VOpt _ (Some w) => expression_load (extend 0 p PSome) w
  | VObj c [(_,VMap _ _ _ _);(_,VInt _ x)] =>
    if Pos.eqb c C_Expression then Some (p,x) else None
  | _ => None end.
Definition saved_load (v : P.point) :=
  match snd (A.active (fst v)) with
  | AtClient _ p =>
    match snd (snd p) with
    | H.PRunning (Load l _) _ own h =>
      match fetch (memory (store_view own h)) l with
      | Some a => expression_load l a
      | None => None end
    | _ => None end
  | _ => None end.

Definition copying_from (r : heap) (src : state) :=
  HStore (State [] (next src)) src (space r) (calls r) (claims r).

Definition source_spot (r : heap) (src : state) p x : option (hstore * spot) :=
  match addresses r (NativeCxxValue.member p F_terms) with
  | Some q =>
    match read_table (memory (space r)) q with
    | Some t =>
      match assign false (memory src) p (expression_at t x) with
      | Some M => Some (copying_from r (State M (next src)),Auto p)
      | None => None end
    | None => None end
  | None =>
    match p with
    | Place a (Some _) [PField f; PRow j; PField side] =>
      if Pos.eqb f F_values_ && Pos.eqb side s_second then
        match addresses r (field a f) with
        | Some q =>
          match read_table (memory (space r)) q with
          | Some t =>
            match nth_error (cells t) j with
            | Some b => Some (copying_from r src,NativeUnrTableMembers.mapped_spot b)
            | None => None end
          | None => None end
        | None => None end
      else None
    | _ => None end
  end.

(* A named return invokes Gives, which reads the object without a
   ChangeCell. Keep its source separate from a possible copy read. The
   header stays live until the returning local is destroyed. *)
Definition next_return (mark : option place) (v : P.point) (e : event) :=
  match snd (A.active (fst v)) with
  | AtClient _ p =>
    match e with
    | Action Control =>
      match NativeUnrTableClientPath.giving p with
      | Some l => Some l
      | None => match snd (snd p) with
                | H.PRunning (Return _) _ _ _ => mark
                | _ => None end
      end
    | Action Access =>
      match snd (snd p),mark with
      | H.PRunning (Load q _) _ _ _,Some l => if same_place l q then Some l else None
      | _,_ => None end
    | EndCell a =>
      match mark with Some l => if Nat.eqb (root l) a then None else mark | None => None end
    | _ => None end
  | _ => None end.

Definition returning_local (mark : option place) (v : P.point) e :=
  match e with
  | EndCell a =>
    match mark,snd (A.active (fst v)) with
    | Some l,AtClient _ (_,(_,H.PRunning (Leave _) _ _ _)) =>
      if Nat.eqb (root l) a then Some l else None
    | _,_ => None end
  | _ => None end.

Lemma returning_end : forall mark v e l, returning_local mark v e = Some l ->
  e = EndCell (root l) /\ exists site p, snd (A.active (fst v)) = AtClient site p.
Proof.
  intros mark v e l Held. destruct e;try discriminate.
  destruct mark as [q|];[|discriminate].
  unfold returning_local in Held.
  destruct (snd (A.active (fst v))) as [| |site [E [tau raw]]] eqn:Now;try discriminate.
  destruct raw;try discriminate. destruct c;try discriminate.
  match type of Held with context [Nat.eqb (root q) ?addr] =>
    destruct (Nat.eqb (root q) addr) eqn:Same;[|discriminate] end.
  injection Held as ->. apply Nat.eqb_eq in Same. split;[now rewrite Same|do 2 eexists;reflexivity].
Qed.

Definition finish_event (r : heap) (mark : option place) (v : P.point) e w :=
  match returning_local mark v e with
  | Some l => end_cell (moved r l VMoved) (root l)
  | None => commit r v e w
  end.

Definition store := (heap * (option (place * Z) * option place))%type.
Definition copying (u : store) (v : P.point) :=
  match fst (snd u),snd (A.active (fst v)) with
  | Some (l,x),AtClient _ p =>
    match snd (snd p) with
    | H.PRunning (Acquire ds _) _ own h => Some (fst p,store_view own h,l,x,ds)
    | _ => None end
  | _,_ => None end.
Definition prepare (u : store) (v : P.point) :=
  match copying u v with
  | None => Some (fst u)
  | Some (E,src,p,x,_) =>
    match source_spot (fst u) src p x with
    | Some (h,l) => NativeUnrTableCopyRun.copied E (fst u) h l
    | None => None end
  end.

Definition donor_at r src p x ds := exists h l t rs,
  source_spot r src p x = Some (h,l) /\ blocks h = space r /\ next (client h) = next src /\
  spot_fetch h l = Some (expression_at t x) /\ holds_terms (memory (space r)) t rs /\
  NativeCxxLogic.below (next (space r)) (memory (space r)) /\
  owns_storage (enc_expression rs x) = true /\ ds = copy_needs (enc_expression rs x).
Definition supplied_copy u v :=
  forall E src p x ds, copying u v = Some (E,src,p,x,ds) -> donor_at (fst u) src p x ds.

Lemma prepared_copy : forall u v E src p x ds,
  copying u v = Some (E,src,p,x,ds) -> donor_at (fst u) src p x ds ->
  exists h l t rs y after,
    prepare u v = Some after /\ source_spot (fst u) src p x = Some (h,l) /\
    NativeUnrTableSubtractCopy.copied_to E h l t rs x y /\
    NativeUnrTableSubtractText.copy_questions (next (client h)) rs x = [(next src,0,ds)] /\
    NativeUnrTableSubtractText.copy_refusal E (next (client h)) rs x = serve E (next src) 0 ds /\
    NativeUnrTableSubtractText.copied_clock (next (client h)) rs x = S (next src).
Proof.
  intros * Active (h & l & t & rs & Spot & Blocks & Clock & Read & Held & Low & Own & ->).
  rewrite <- Blocks in Held,Low.
  destruct (NativeUnrTableCopyRun.carried_copy E (fst u) h l t rs x Read Held Low)
    as (y & after & Exec & Took & _).
  exists h,l,t,rs,y,after. unfold prepare. rewrite Active,Spot,Took.
  split;[reflexivity|]. split;[reflexivity|]. split;[exact Exec|].
  unfold NativeUnrTableSubtractText.copy_questions,NativeUnrTableSubtractText.copy_refusal,
    NativeUnrTableSubtractText.copied_clock. now rewrite Own,Clock.
Qed.

Lemma prepared : forall u v, supplied_copy u v -> exists t, prepare u v = Some t.
Proof.
  intros u v Have. destruct (copying u v) as [[[[[E src] p] x] ds]|] eqn:Call.
  - destruct (prepared_copy _ _ _ _ _ _ _ Call (Have _ _ _ _ _ Call))
      as (h & l & t & rs & y & after & Ok & _). now exists after.
  - unfold prepare. rewrite Call. eauto.
Qed.

Definition point := (store * P.point)%type.
Definition launch s p : P.point := (A.outside false s p,0).
Definition calling (v : P.point) :=
  match v with
  | (A.Point (_,AtClient _ p) _ _ _,0) => if at_table p then Some p else None
  | _ => None end.
Definition select (r : heap) (v : P.point) :=
  match calling v with
  | None => Some v
  | Some p => option_map (fun s => launch s p) (locate r p) end.
Definition stepP (y : point) :=
  let '(r,v) := y in
  match select (fst r) v with
  | Some a =>
    match P.stepP a with
    | Some (e,w) =>
      match prepare r v with
      | Some t => Some (e,((finish_event t (snd (snd r)) a e w,
                            (saved_load a,next_return (snd (snd r)) a e)),w))
      | None => None end
    | None => None end
  | None => None end.
Definition initial i sigma : point :=
  ((empty,(None,None)),launch (Site (at_cell 0) 0 (State [] 0) (State [] 0) 0 0) (B.initial i sigma)).
Local Abbreviation runs := (walk (bool * segment)%type event loan_step).
Definition repaid x := fst x = true -> exists es z, runs x es (false,z).
Definition returns_loan s p := subscript p = true ->
  exists e es z, runs (false,AtClient s p) (e :: es) (false,z).
Definition observes i (y : point) d :=
  P.observes i (snd y) d /\ repaid (A.active (fst (snd y))).
Definition clock (y : point) := P.clock (snd y).
Definition policy (y : point) := P.policy (snd y).
Definition exitP (y : point) := P.exitP (snd y).
Definition below (z y : point) := P.below (snd z) (snd y).
Definition reflects (y : point) := P.reflects (snd y).
Definition recorded (y : point) := P.recorded (snd y).
Definition host : semantics := answering_host point stepP exitP initial observes clock policy below reflects fit.

Definition served i r p d :=
  exists s, locate r p = Some s /\ P.progresses i (launch s p) d /\ returns_loan s p.
Definition launchable i (r : heap) v d :=
  forall p, calling v = Some p -> served i r p d.
Definition writable (v : P.point) :=
  forall s p a rs u l x q, v = (A.Point (true,AtClient s p) a rs u,0) -> at_table p = false ->
    B.stepP p = Some (ChangeCell false l x,q) -> exists t, write_through s l x = Some t.

Definition covered := forall i sigma, ready i -> forall pi es r v d,
  walk point event stepP (initial i sigma) es (r,v) ->
  reaches drawing reply event count (stepping i) pi (begun i sigma) d ->
  P.observes i v d -> launchable i (fst r) v d /\ supplied_copy r v.

Lemma called : forall v p, calling v = Some p ->
  exists b s a rs u, v = (A.Point (b,AtClient s p) a rs u,0) /\ at_table p = true.
Proof.
  intros [[[b [t q|E w ctx st|t q]] a rs u] [|n]] p Call;try discriminate.
  cbn [calling] in Call. destruct (at_table q) eqn:Here;[|discriminate].
  injection Call as ->. exists b,t,a,rs,u. auto.
Qed.

Lemma not_shown : forall v p e fs, calling v = Some p -> P.reflects v e fs -> False.
Proof.
  intros * Call Seen. destruct (called _ _ Call) as (b & s & a & rs & u & -> & Here).
  destruct Seen as [_ [Off _]]. congruence.
Qed.

Lemma picked : forall r v e t w, stepP (r,v) = Some (e,(t,w)) ->
  exists a, select (fst r) v = Some a /\ P.stepP a = Some (e,w).
Proof.
  intros * Step. unfold stepP in Step.
  destruct (select (fst r) v) as [a|] eqn:At;[|discriminate].
  destruct (P.stepP a) as [[j x]|] eqn:One;[|discriminate].
  destruct (prepare r v);[|discriminate]. injection Step as -> _ ->. exists a. auto.
Qed.

Lemma simulated : forall i r v d e t w,
  P.observes i v d -> stepP (r,v) = Some (e,(t,w)) -> launchable i (fst r) v d ->
  P.simulated i v d e w.
Proof.
  intros * View Step Can.
  destruct (picked _ _ _ _ _ Step) as (y & Chosen & One).
  unfold select in Chosen. destruct (calling v) as [p|] eqn:Call.
  - destruct (Can p Call) as (s & Found & (j & z & Start & Case) & _).
    rewrite Found in Chosen. injection Chosen as <-. rewrite Start in One. injection One as -> ->.
    destruct Case as [[End Less]|(fs & d' & _ & _ & _ & Seen)].
    + destruct (called _ _ Call) as (b & old & a & rs & u & -> & Here).
      right. left. exact (conj End Less).
    + exfalso. eapply not_shown;[|exact Seen].
      destruct (called _ _ Call) as (b & old & a & rs & u & -> & Here).
      cbn [launch calling A.outside]. now rewrite Here.
  - injection Chosen as <-. apply P.simulated_inside;[exact View|exact One|].
    intros b s p a rs u -> Here. cbn [calling] in Call. rewrite Here in Call. discriminate.
Qed.

Lemma stops_exit : forall i r v d, P.observes i v d -> stepP (r,v) = None ->
  launchable i (fst r) v d -> (exists t, prepare r v = Some t) -> writable v -> exists o, exitP (r,v) = Some o.
Proof.
  intros * View Stop Can [new Good] Write. unfold stepP,select in Stop. rewrite Good in Stop.
  destruct (calling v) as [p|] eqn:Call.
  - destruct (Can p Call) as (s & Found & (j & z & Start & _) & _).
    rewrite Found in Stop. cbn [option_map] in Stop. rewrite Start in Stop. discriminate.
  - destruct (P.stepP v) as [[e w]|] eqn:One;[discriminate|].
    apply (P.stops_exit _ _ _ View One);[|exact Write].
    intros b s p a rs u -> Here. cbn [calling] in Call. rewrite Here in Call. discriminate.
Qed.

Lemma final : forall y o, exitP y = Some o -> stepP y = None.
Proof.
  intros [r v] o Exit. unfold stepP,select.
  destruct (calling v) as [p|] eqn:Call.
  - destruct (locate (fst r) p) as [s|];[|reflexivity].
    cbn [option_map]. destruct (called _ _ Call) as (b & t & a & rs & u & -> & _).
    rewrite (P.final (launch s p) o Exit). reflexivity.
  - rewrite (P.final v o Exit). reflexivity.
Qed.

Lemma safe : forall i y e z d, stepP y = Some (e,z) -> observes i z d -> ~ lost d -> defined e.
Proof.
  intros i [r v] e [t w] d Step.
  destruct (picked _ _ _ _ _ Step) as (a & _ & One). intros [View _]. exact (P.safe _ _ _ _ _ One View).
Qed.

Lemma record_step : forall y es e z, recorded y es -> stepP y = Some (e,z) -> recorded z (es ++ [e]).
Proof.
  intros [r v] es e [t w] Past Step.
  destruct (picked _ _ _ _ _ Step) as (a & Chosen & One).
  eapply P.record_step;[|exact One].
  unfold select in Chosen. destruct (calling v) as [p|] eqn:Call.
  - destruct (locate (fst r) p) as [s|];[|discriminate]. injection Chosen as <-.
    destruct (called _ _ Call) as (b & old & c & rs & u & -> & _).
    split;[intros j Empty;contradiction|]. exact (conj eq_refl (proj2 (proj2 Past))).
  - injection Chosen as <-. exact Past.
Qed.

Lemma reflected : forall i pi y es e z d fs x, recorded y es -> observes i y d ->
  stepP y = Some (e,z) -> reflects y e fs ->
  (forall n, clock y <= n < clock z -> pi n = policy y n) ->
  caused (replying (environment i) pi) fs x -> caused (replying (environment i) pi) (es ++ [e]) x.
Proof.
  intros i pi [r v] es e [t w] d fs x Past [View _] Step Seen.
  destruct (picked _ _ _ _ _ Step) as (a & Chosen & One).
  unfold select in Chosen. destruct (calling v) as [p|] eqn:Call.
  - exfalso. exact (not_shown v p e fs Call Seen).
  - injection Chosen as <-. exact (P.reflected i pi v es e w d fs x Past View One Seen).
Qed.

Lemma below_ends : well_founded below.
Proof. exact (wf_inverse_image _ _ P.below (@snd store P.point) P.below_ends). Qed.

Lemma stored_reference : forall v, repaid (A.active (fst v)) -> writable v.
Proof.
  intros v Discharge s p a rs u l x q -> Off Write.
  destruct (Discharge eq_refl) as (es & z & Walk).
  exact (loan_write_valid _ _ _ Walk [] s p l x q (Stay _ _ _ _) (Nat.le_0_l _) Off Write).
Qed.

Lemma loan_transition : forall a e w, P.stepP a = Some (e,w) ->
  loan_step (A.active (fst a)) = Some (e,A.active (fst w)).
Proof.
  intros * Step. pose proof (P.physical_step _ _ _ Step) as Move.
  unfold A.stepP in Move. destruct (loan_step _) as [[j [b x]]|] eqn:One;[|discriminate].
  injection Move as -> <-. destruct x; reflexivity.
Qed.

Lemma repaid_tail : forall x j es z e a, runs x (j :: es) (false,z) ->
  loan_step x = Some (e,a) -> repaid a.
Proof.
  intros * Run Step _. inversion Run as [|? f y fs ? One Rest]; subst.
  rewrite Step in One. injection One as -> ->. now exists es,z.
Qed.

Lemma loan_launch : forall s p e a, at_table p = true -> returns_loan s p ->
  loan_step (false,AtClient s p) = Some (e,a) -> repaid a.
Proof.
  intros * Call Due Step. destruct (subscript p) eqn:Sub.
  - destruct (Due Sub) as (j & es & z & Paid). exact (repaid_tail _ _ _ _ _ _ Paid Step).
  - cbn [loan_step] in Step. rewrite Call,Sub in Step.
    destruct (segment_step _) as [[j x]|];[|discriminate]. injection Step as -> <-.
    intros Armed. destruct x as [| |t q]; try discriminate.
    cbn [fst delivered] in Armed. destruct (snd (snd q));discriminate.
Qed.

Lemma carry_loan : forall i r v d e t w,
  observes i (r,v) d -> stepP (r,v) = Some (e,(t,w)) -> launchable i (fst r) v d ->
  repaid (A.active (fst w)).
Proof.
  intros * [View Released] Step Can. destruct (picked _ _ _ _ _ Step) as (a & Chosen & One).
  pose proof (loan_transition _ _ _ One) as Next. unfold select in Chosen.
  destruct (calling v) as [p|] eqn:Call.
  - destruct (Can p Call) as (s & Found & _ & Due). rewrite Found in Chosen.
    injection Chosen as <-. destruct (called _ _ Call) as (b & old & c & rs & u & Eq & Here).
    exact (loan_launch _ _ _ _ Here Due Next).
  - injection Chosen as <-.
    destruct (fst (A.active (fst v))) eqn:Armed.
    + destruct (Released Armed) as ([|j es] & z & Paid).
      * assert (Eq : A.active (fst v) = (false,z)) by now inversion Paid.
        rewrite Eq in Armed. discriminate.
      * exact (repaid_tail _ _ _ _ _ _ Paid Next).
    + destruct v as [[[b [s p|E waiting ctx st|s p]] c rs u] n];cbn [fst A.active] in Armed,Next; subst b.
      * destruct n;[exact (False_rect _ (proj2 View))|contradiction].
      * cbn [loan_step] in Next.
        destruct (segment_step _) as [[j x]|];[|discriminate]. injection Next as -> <-.
        intros Bad. destruct x as [| |l q];try discriminate.
        cbn [fst delivered] in Bad. destruct (snd (snd q)); discriminate.
      * assert (Off : at_table p = false).
        { destruct n.
          - cbn [calling] in Call. destruct (at_table p);[discriminate|reflexivity].
          - destruct (P.pending_tick i p n d (proj2 View)) as (q & Tick & _).
            exact (proj1 (non_table_step_exact _ _ _ Tick)). }
        cbn [loan_step] in Next. rewrite Off in Next.
        destruct (B.stepP p) as [[j q]|];[|discriminate].
        injection Next as -> <-. intros Bad. discriminate.
Qed.
(* A launch has to justify its actual receiver. For operator[] it also
   supplies the continuation through the assignment or unwind. The
   write-through property for all later prefixes then follows by induction.
   At a copy the donor must be available to the actual constructor. *)
Theorem from_coverage : covered -> m7 host.
Proof.
  intro Cover.
  refine (answering_refined point stepP exitP initial observes clock policy below reflects strays fit recorded
    below_ends (fun i y d View => P.on_time i (snd y) d (proj1 View))
    _ _ NativeUnrBufferClosed.buffer_stays final
    _ (fun i y d o View => P.exits i (snd y) d o (proj1 View)) safe
    (fun i sigma => P.recorded_first i sigma (Site (at_cell 0) 0 (State [] 0) (State [] 0) 0 0))
    record_step (fun i pi y es e z d fs _ x Rec Sn St R _ => reflected i pi y es e z d fs x Rec Sn St R)
    plain_fit plain_fit).
  - intros i sigma Ready pi es [r v] d e [t w] Run Past View Step.
    destruct (Cover i sigma Ready pi es r v d Run Past (proj1 View)) as [Can _].
    pose proof (carry_loan i r v d e t w View Step Can) as Paid.
    destruct (simulated _ _ _ _ _ _ _ (proj1 View) Step Can)
      as [Bad|[[End Less]|(fs & d' & More & Text & Back & Same)]].
    + left. exact Bad.
    + right. left. exact (conj (conj End Paid) Less).
    + right. right. exists fs,d'. exact (conj More (conj Text (conj (conj Back Paid) Same))).
  - intros i sigma Owed Fit. split;[apply P.first;assumption|intros Bad;discriminate].
  - intros i sigma pi es [r v] d Ready Run View Past Stop.
    destruct (Cover i sigma Ready pi es r v d Run Past (proj1 View)) as [Can Good].
    exact (stops_exit _ _ _ _ (proj1 View) Stop Can (prepared _ _ Good)
      (stored_reference v (proj2 View))).
Qed.
