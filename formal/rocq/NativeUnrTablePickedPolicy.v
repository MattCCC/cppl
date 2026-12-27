(* One platform for the actual comparison walk and source search.
   The policy is independent of every pick. Each source trace retains
   its own comparator requests, including any refusal. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableSource
  NativeUnrTableLogic NativeUnrTableCode NativeUnrTableTree NativeUnrTableRead NativeUnrTableMembers NativeUnrTableStored
  NativeUnrTableSites NativeUnrTableParked NativeUnrTableInsertCalls NativeUnrMachine NativeUnrLibrary
  NativeUnrChoices NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCompared NativeUnrTableTurns
  NativeUnrSpecialSource NativeUnrTableStack NativeUnrTableCallbacks NativeUnrTableDispatch
  NativeUnrTableQuestions NativeUnrTablePicked NativeUnrTablePickedWalk.
From CppL Require NativeUnrRun NativeCxxOrderBridge NativeCxxLogic.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.
Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).

(* One policy for the whole walk. The order of the quantifiers matters:
   the policy is chosen without seeing an evaluation-order pick. The
   comparator trace is that of each individual draw. *)
Definition taken_comparison E u M n p q g c z d r : Prop :=
  let xy := row_places g p q z in
  let s := State M (c + code_width n) in
  let t := State M d in
  named (turning E u) n (State M c) = Some z /\
  inside (c + code_width n) d (turn E) u /\
  forall sigma j, exists es,
    drawn E run_entry run_open sigma (S (S j)) (callback (fst xy) (snd xy) s) es (answer r t) /\
    charged E r (requests es) /\
    forall k K, drawn (turning E u) run_entry run_open sigma j (Running (row_call p q z k) K s)
      (Action Access :: Action Control :: es) (ends k K t r).

Lemma picked_window : forall E M n p q g c z d r, picked_comparison E M c n p q g z d r ->
  forall base, exists t, outside c d base t /\ forall u, inside c d t u -> taken_comparison E u M n p q g c z d r.
Proof.
  intros E M n p q g c z d r (plan & Out & Names & Traces) base.
  set (t := fun i => if andb (c <=? i) (i <? d) then plan i else base i). exists t.
  assert (Fits : inside c d plan t /\ outside c d base t).
  { unfold inside, outside, t. split; intros i L; destruct (Nat.leb_spec0 c i), (Nat.ltb_spec0 i d); try reflexivity; lia. }
  split; [exact (proj2 Fits)|]. intros u Inside.
  assert (Match : inside c d plan u) by (intros i L; rewrite Inside by exact L; exact (proj1 Fits i L)).
  split; [exact (Names u Match)|]. split; [intros i L; rewrite Match, Out by lia; reflexivity|].
  intros sigma j. destruct (Traces sigma j) as (es & Steps & Cost & All).
  exists es. exact (conj Steps (conj Cost (All u Match))).
Qed.

Inductive taken_script E u M n p q g :
  nat -> list (row_question * bool) -> option (row_question * exception_kind) -> nat -> Prop :=
| LastQuiet : forall c, settles (turning E u) n (State M c) (State M (c + digits n)) ->
    taken_script E u M n p q g c [] None (c + digits n)
| LastRaise : forall c z d e, taken_comparison E u M n p q g c z d (Thrown e) ->
    taken_script E u M n p q g c [] (Some (z,e)) d
| Another : forall c z a d qs last f, taken_comparison E u M n p q g c z d (Normal a) ->
    taken_script E u M n p q g d qs last f ->
    taken_script E u M n p q g c ((z,a) :: qs) last f.

Definition joint_policy E M n p q g c qs last d : Prop :=
  c <= d /\ forall base, exists t, outside c d base t /\
  forall u, inside c d t u -> taken_script E u M n p q g c qs last d.

Lemma prepend_answer : forall E M n p q g c z a d qs last f,
  c + code_width n <= d -> picked_comparison E M c n p q g z d (Normal a) ->
  joint_policy E M n p q g d qs last f -> joint_policy E M n p q g c ((z,a) :: qs) last f.
Proof.
  intros E M n p q g c z a d qs last f Le Pick (Later & Tail).
  split; [lia|]. intro base. destruct (Tail base) as (u & Outside & Rest).
  destruct (picked_window _ _ _ _ _ _ _ _ _ _ Pick u) as (v & Out & Head).
  exists v. split; [intros i Bound; rewrite Out, Outside by lia; reflexivity|].
  intros w Inside. eapply Another.
  - apply Head. intros i L. apply Inside; lia.
  - apply Rest. intros i L. rewrite Inside, Out by lia. reflexivity.
Qed.

Lemma one_rank : forall ks t a b z w, off_storage ks -> NoDup (cells t) ->
  poses ks (cells t) a b z -> poses ks (cells t) a b w -> z = w.
Proof.
  intros ks t a b [i|i] [j|j] Apart Unique [E (c & At & F)] [G (d & At' & H)].
  2,3: exfalso; assert (Eq : ks = key_spot c) by congruence; rewrite Eq in Apart; exact Apart.
  all: assert (Same : key_spot c = key_spot d) by congruence;
       unfold key_spot, member, at_cell in Same; injection Same as ->;
       f_equal; apply (proj1 (NoDup_nth_error _) Unique i j);
       [apply nth_error_Some; rewrite At; discriminate|congruence].
Qed.

Lemma asked_walk : forall E ks t M p q g c x a b l v bit ms y,
  picked_walk E ks t M p q g c x (Asked a b l v bit :: ms) y ->
  exists z d x', poses ks (cells t) a b z /\ c + code_width (List.length (cells t)) <= d /\
    picked_comparison E M c (List.length (cells t)) p q g z d (Normal bit) /\
    table_clock x' = Some (d + digits (List.length (cells t))) /\ picked_walk E ks t M p q g d x' ms y.
Proof.
  intros E ks t M p q g c x a b l v bit ms y Run. remember (Asked a b l v bit :: ms) as marks eqn:Marks.
  destruct Run as [c x es ns y Steps Def|c x es h a' b' k K z d [bit'|e] tail y Steps Def Cl Rank L R Le Ans Pick More].
  - destruct ns; discriminate.
  - injection Marks as -> -> _ _ -> ->. exists z,d. eexists.
    refine (conj Rank (conj Le (conj Pick (conj _ More)))). reflexivity.
  - discriminate.
Qed.

Lemma raised_walk : forall E ks t M p q g c x a b e ms y,
  picked_walk E ks t M p q g c x (Refused a b e :: ms) y ->
  exists z d x', poses ks (cells t) a b z /\ c + code_width (List.length (cells t)) <= d /\
    picked_comparison E M c (List.length (cells t)) p q g z d (Thrown e) /\
    table_clock x' = Some d /\ picked_walk E ks t M p q g d x' ms y.
Proof.
  intros E ks t M p q g c x a b e ms y Run. remember (Refused a b e :: ms) as marks eqn:Marks.
  destruct Run as [c x es ns y Steps Def|c x es h a' b' k K z d [bit|e'] tail y Steps Def Cl Rank L R Le Ans Pick More].
  - destruct ns; discriminate.
  - discriminate.
  - injection Marks as -> -> -> ->. exists z,d. eexists. refine (conj Rank (conj Le (conj Pick (conj _ More)))). reflexivity.
Qed.

Lemma after_walk : forall E ks t M p q g c x ns y,
  picked_walk E ks t M p q g c x (noting ns) y -> exists es, truns E kernel_special x es ns y /\ Forall defined es.
Proof.
  intros E ks t M p q g c x ns y Run. remember (noting ns) as marks eqn:Marks.
  destruct Run as [c x es ns' y Steps Def|c x es h a b k K z d r tail y Steps Def Cl Rank L R Le Ans Pick More].
  - apply (f_equal notes_of) in Marks. rewrite !notes_of_noting in Marks. subst ns'. exists es. exact (conj Steps Def).
  - destruct ns, r; discriminate.
Qed.

Lemma script_step : forall ks cs ms z a qs last, script ks cs ms ((z,a) :: qs) last ->
  exists b c u v rest, ms = Asked b c u v a :: rest /\ poses ks cs b c z /\ script ks cs rest qs last.
Proof.
  intros ks cs ms z a qs [[w e]|] S.
  - destruct S as (ms0 & h & j & -> & Ans & P). inversion Ans as [|m z' rest qs' Head Tail]; subst.
    destruct Head as (b & c & u & v & -> & Rank).
    exists b,c,u,v,(rest ++ [Refused h j e]). split; [reflexivity|]. split; [exact Rank|].
    exists rest,h,j. exact (conj eq_refl (conj Tail P)).
  - inversion S as [|m z' rest qs' Head Tail]; subst.
    destruct Head as (b & c & u & v & -> & Rank). exists b,c,u,v,rest. exact (conj eq_refl (conj Rank Tail)).
Qed.

(* Split before any acquisition. On a normal search the clock of the
   physical suffix includes the final consult. No digit follows a throw. *)
Theorem script_plan : forall E ks t M p q g qs last, off_storage ks -> NoDup (cells t) ->
  forall c x ms ns y, script ks (cells t) ms qs last ->
  picked_walk E ks t M p q g c x (ms ++ noting ns) y ->
  (ms = [] -> table_clock x = Some (c + digits (List.length (cells t)))) ->
  exists d w es, joint_policy E M (List.length (cells t)) p q g c qs last d /\
    table_clock w = Some d /\ truns E kernel_special w es ns y /\ Forall defined es.
Proof.
  intros E ks t M p q g qs last Apart Unique.
  induction qs as [|[z bit] qs IH]; intros c x ms ns y Script Walk Time.
  - destruct last as [[z e]|].
    + destruct Script as (ms0 & a & b & -> & Ans & Rank). inversion Ans; subst.
      destruct (raised_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ Walk) as (z' & d & w & P & Le & Pick & End & Rest).
      rewrite (one_rank _ _ _ _ _ _ Apart Unique P Rank) in Pick.
      destruct (after_walk _ _ _ _ _ _ _ _ _ _ _ Rest) as (es & Steps & Def).
      exists d,w,es. split; [|exact (conj End (conj Steps Def))]. split; [lia|].
      intros base. destruct (picked_window _ _ _ _ _ _ _ _ _ _ Pick base) as (v & Out & Use).
      exists v. split; [exact Out|]. intros u Inside. apply LastRaise. exact (Use u Inside).
    + inversion Script; subst. destruct (after_walk _ _ _ _ _ _ _ _ _ _ _ Walk) as (es & Steps & Def).
      exists (c + digits (List.length (cells t))),x,es. split; [|exact (conj (Time eq_refl) (conj Steps Def))].
      split; [lia|]. intros base. destruct (quiet_digits E (List.length (cells t)) M c base) as (v & Out & Use).
      exists v. split; [exact Out|]. intros u Inside. apply LastQuiet. exact (Use u Inside).
  - destruct (script_step _ _ _ _ _ _ _ Script) as (a & b & u & v & rest & -> & Rank & Tail).
    destruct (asked_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Walk) as (z' & d & w & P & Le & Pick & End & Rest).
    rewrite (one_rank _ _ _ _ _ _ Apart Unique P Rank) in Pick.
    destruct (IH d w rest ns y Tail Rest (fun _ => End)) as (f & w' & es & Policy & Clock & Steps & Def).
    exists f,w',es. split; [eapply prepend_answer; [exact Le |exact Pick |exact Policy]|].
    exact (conj Clock (conj Steps Def)).
Qed.

Lemma acquisition_clock : forall E enter x es y d needs denial,
  truns E enter x es [Acquired d needs denial] y -> table_clock x = Some d.
Proof.
  intros E enter x es y d needs denial Run. remember [Acquired d needs denial] as ns eqn:One.
  induction Run as [x | x e w es ns y Step _ IH]; [discriminate|].
  destruct (tnoted E x) as [|m rest] eqn:Head.
  - eapply step_clock; [exact Step|exact Head|exact (IH One)].
  - injection One as -> _.
    destruct x as [cmd K h | u K h | o]; try discriminate Head.
    destruct cmd; cbn [tnoted] in Head; try discriminate Head;
      repeat match type of Head with
      | (if ?z then _ else _) = _ => destruct z
      | (match ?z with _ => _ end) = _ => destruct z
      end; try discriminate Head; injection Head as <-; reflexivity.
Qed.

(* Recover universal termination from the verified comparator and the
   endpoint of one recorded draw. The full trace predicate is transported
   through the surrounding stack and through the chosen platform. *)
Definition callback_trace E M n p q g c z d r rs :=
  let xy := row_places g p q z in
  exists es, rs = requests es /\
    runs E run_entry run_open (callback (fst xy) (snd xy) (State M (c + code_width n))) es (answer r (State M d)) /\
    charged E r rs.

Lemma taken_leads : forall E u T h ks t M p q g c z d r,
  table_keys T (at_clock h c) ks t M p q g ->
  NativeCxxMachine.row_of z < List.length (cells t) ->
  taken_comparison E u M (List.length (cells t)) p q g c z d r ->
  c <= d /\ forall k K, leads (turning E u) run_entry run_open
    (fun es => callback_trace E M (List.length (cells t)) p q g c z d r (requests es))
    (Running (row_call p q z k) K (State M (c + code_width (List.length (cells t))))) (ends k K (State M d) r).
Proof.
  intros E u T h ks t M p q g c z d r Data Row (_ & Turns & Pick).
  set (n := List.length (cells t)) in *. set (xy := row_places g p q z).
  destruct (nth_error (cells t) (NativeCxxMachine.row_of z)) as [a|] eqn:At;
    [|apply nth_error_None in At; unfold n in Row; lia].
  assert (Pose : exists l v, poses ks (cells t) l v z).
  { destruct z; [exists (key_spot a),ks|exists ks,(key_spot a)].
    all: split; [reflexivity|exists a; split; [exact At|reflexivity]]. }
  destruct Pose as (l & v & Rank).
  destruct (both_operands _ _ _ _ _ _ _ _ _ _ _ Data Rank)
    as [(b & B & _ & L) (a' & A & _ & R)].
  pose proof (NativeCxxLogic.below_later c (c + code_width n) M (keys_bound _ _ _ _ _ _ _ _ Data)
                (Nat.le_add_r _ _)) as Low.
  destruct (comparator_runs E _ _ _ _ b a' Low L R B A) as (d' & r' & Le & _ & Body).
  destruct (Pick (fun _ => 0) 0) as (es & Seen & _).
  destruct (leads_ends _ _ _ _ _ _ Body _ _ (drawn_runs _ _ _ _ _ _ _ _ Seen)) as [End _].
  assert (Same : d = d' /\ r = r').
  { destruct r as [[]|e],r' as [[]|e']; try discriminate End; injection End; intros; subst; split; reflexivity. }
  destruct Same as [<- <-]. split; [lia|]. intros k K.
  destruct (keys_shown _ _ _ _ _ _ _ _ Data) as (_ & rs & _ & Mp).
  pose proof (all_comparisons E T rs g _ p q z _ _ _ (map_clock _ _ _ _ _ (c + code_width n) Mp)
                (recorded _ _ _ _ _ _ Body) k K) as Run.
  replace E with (turning E (turn E)) in Run at 1 by (destruct E; reflexivity).
  assert (Live : ~ ended (ends k K (State M d) r)) by (destruct r; exact (fun F => F)).
  destruct (segment_turns E _ _ _ _ _ _ Run Live) as (_ & _ & Replay).
  eapply leads_weaken; [apply Replay; destruct r; exact Turns|].
  intros fs (body & -> & Steps & Cost). exists body. exact (conj eq_refl (conj Steps Cost)).
Qed.

(* The trace records the calls in order. Each request list belongs to
   the actual call for this execution and may depend on evaluation order. *)
Fixpoint search_trace E M n p q g c (qs : list (row_question * bool))
    (last : option (row_question * exception_kind)) d rs : Prop :=
  match qs with
  | [] => match last with
          | None => d = c + digits n /\ rs = []
          | Some (z,e) => callback_trace E M n p q g c z d (Thrown e) rs
          end
  | (z,a) :: tail => exists mid first rest, rs = first ++ rest /\
      callback_trace E M n p q g c z mid (Normal a) first /\
      search_trace E M n p q g mid tail last d rest
  end.

Definition finish_at (b : bounds) (last : option (row_question * exception_kind)) :=
  match last with
  | None => pinned b = true
  | Some (z,_) => unanswered z b = true
  end.

Definition end_at {A} (a : A) (last : option (row_question * exception_kind)) : ending A :=
  match last with None => Normal a | Some (_,e) => Thrown e end.

Lemma silent_prefix : forall E x y z (P : list request -> Prop),
  goes E run_entry run_open [] x y ->
  leads E run_entry run_open (fun es => P (requests es)) y z ->
  leads E run_entry run_open (fun es => P (requests es)) x z.
Proof.
  intros E x y z P Begin Rest. eapply leads_trans; [exact Begin|exact Rest|].
  intros es fs Quiet Paid. unfold requests in *. rewrite flat_map_app, Quiet. exact Paid.
Qed.

Lemma directed_script : forall E u T h ks t M p q g c qs last d,
  let n := List.length (cells t) in
  n <> 0 -> taken_script E u M n p q g c qs last d ->
  table_keys T (at_clock h c) ks t M p q g ->
  forall fuel spare b b', walks b qs b' -> finish_at b' last -> inconsistent b' = false -> List.length qs < fuel ->
  forall k K, leads (turning E u) run_entry run_open (fun es => search_trace E M n p q g c qs last d (requests es))
    (Running (directed n (row_call p q) fuel spare b k) K (State M c))
    (ends k K (State M d) (end_at b' last)).
Proof.
  intros E u T h ks t M p q g c qs last d n Nonempty Run.
  induction Run as [c Quiet|c z d e Done|c z a d qs last f First _ IH];
    intros Data fuel spare b b' W Pin Cons Lt k K; cbn [walks List.length] in W,Lt;
    (destruct fuel as [|fuel]; [lia|]).
  - subst b'. unfold settles in Quiet. rewrite (proj2 (Nat.eqb_neq _ _) Nonempty) in Quiet.
    destruct Quiet as [Nil Back].
    pose proof (directed_ends (turning E u) run_entry run_open n (row_call p q) fuel spare b k K (State M c) [] _
               Cons Pin Nil (goes_here _ _ _ _)) as Finish.
    rewrite <- Back in Finish. eapply leads_weaken; [exact Finish|]. intros es Empty. split; [reflexivity|exact Empty].
  - subst b'. pose proof (proj1 Done) as Name.
    pose proof (NativeCxxDirected.question_row n _ z Nonempty Name) as Row.
    destruct (taken_leads _ _ _ _ _ _ _ _ _ _ _ _ _ _ Data Row Done) as [_ Body].
    eapply silent_prefix.
    + exact (directed_asks (turning E u) run_entry run_open n (row_call p q) fuel spare b z k K (State M c) [] _
               Cons Pin Name (goes_here _ _ _ _)).
    + rewrite turned_is. exact (Body (fun a => directed n (row_call p q) fuel spare (learn z a b) k) K).
  - destruct W as (Good & Open & W). pose proof (proj1 First) as Name.
    pose proof (NativeCxxDirected.question_row n _ z Nonempty Name) as Row.
    destruct (taken_leads _ _ _ _ _ _ _ _ _ _ _ _ _ _ Data Row First) as [Le Body].
    eapply silent_prefix.
    + exact (directed_asks (turning E u) run_entry run_open n (row_call p q) fuel spare b z k K (State M c) [] _
               Good Open Name (goes_here _ _ _ _)).
    + rewrite turned_is. eapply leads_trans.
      * exact (Body (fun a => directed n (row_call p q) fuel spare (learn z a b) k) K).
      * exact (IH (keep_keys _ _ _ _ _ _ _ _ d Data Le) fuel spare _ _ W Pin Cons ltac:(lia) k K).
      * intros es fs Head Tail. exists d,(requests es),(requests fs).
        split; [apply flat_map_app|exact (conj Head Tail)].
Qed.

Theorem find_row_script : forall E u T h ks t M p q g c qs last d b,
  let n := List.length (cells t) in
  taken_script E u M n p q g c qs last d -> table_keys T (at_clock h c) ks t M p q g ->
  walks (NativeCxxDirected.span 0 n) qs b -> finish_at b last -> inconsistent b = false ->
  forall k K, leads (turning E u) run_entry run_open (fun es => search_trace E M n p q g c qs last d (requests es))
    (Running (find_row (key_order C_TypedTermOrder) p (RLoc q) n k) K (State M c))
    (ends k K (State M d) (end_at (seated b) last)).
Proof.
  intros E u T h ks t M p q g c qs last d b n Run Data W Pin Cons k K.
  pose proof (walks_length _ _ _ W) as Le. unfold NativeCxxDirected.span, bounds_gap in Le.
  cbn [before_min before_max upto_min upto_max] in Le.
  unfold find_row, sequel, sought. destruct (Nat.eqb_spec n 0) as [Empty|Nonempty].
  - rewrite Empty in Le,W,Run |- *. destruct qs; [|cbn [List.length] in Le; lia].
    cbn [walks] in W. subst b. destruct last as [[[i|i] e]|]; try discriminate Pin.
    inversion Run; subst. cbn [digits]. rewrite Nat.add_0_r. apply Arrived. split; [now rewrite Nat.add_0_r|reflexivity].
  - pose proof (directed_script _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nonempty Run Data
                  (2 * n + slack n + 1) (slack n) _ _ W Pin Cons ltac:(lia)
                  (fun b => k (seated b)) K) as Go.
    destruct last as [[z e]|]; exact Go.
Qed.

(* A physical descent with or without a matching node, or the prefix
   ending at a raising comparison. *)
Definition search_result ks X t ms (r : ending (nat * bool)) :=
  match r with
  | Normal (i,true) => exists a, descent ks X t ms i (Some a)
  | Normal (i,false) => descent ks X t ms i None
  | Thrown e => refused ks X t ms e
  end.

Lemma result_script : forall ks X t ms r, search_result ks X t ms r ->
  exists qs last b, script ks (cells t) ms qs last /\
    walks (NativeCxxDirected.span 0 (List.length (cells t))) qs b /\
    finish_at b last /\ inconsistent b = false /\ end_at (seated b) last = r.
Proof.
  intros ks X t ms [[i [|]]|e] Res; cbn [search_result] in Res.
  - destruct Res as [a D]. destruct (descent_walks _ _ _ _ _ _ D) as (qs & b & S & W & P & C & Seat).
    exists qs,None,b. rewrite Seat. exact (conj S (conj W (conj P (conj C eq_refl)))).
  - destruct (descent_walks _ _ _ _ _ _ Res) as (qs & b & S & W & P & C & Seat).
    exists qs,None,b. rewrite Seat. exact (conj S (conj W (conj P (conj C eq_refl)))).
  - destruct (refused_walks _ _ _ _ _ Res) as (xs & a & b & qs & z & bs & Eq & Ans & Rank & W & C & Open).
    exists qs,(Some (z,e)),bs. split; [|exact (conj W (conj Open (conj C eq_refl)))].
    exists xs,a,b. exact (conj Eq (conj Ans Rank)).
Qed.

Definition search_leads E ks t M p q g c ms r d :=
  let n := List.length (cells t) in
  exists qs last, script ks (cells t) ms qs last /\ c <= d /\
    forall base, exists u, outside c d base u /\
    forall v, inside c d u v ->
      taken_script E v M n p q g c qs last d /\
      forall k K, leads (turning E v) run_entry run_open
        (fun es => search_trace E M n p q g c qs last d (requests es))
        (Running (find_row (key_order C_TypedTermOrder) p (RLoc q) n k) K (State M c))
        (ends k K (State M d) r).

(* On a hit or exception the result clock is the final client clock.
   On a miss, use the actual row request, before its response advances
   the physical clock. The policy leaves any later turns free. *)
Theorem picked_source : forall E T h ks X t M p q g c x ms ns y r d,
  table_keys T (at_clock h c) ks t M p q g -> off_storage ks -> NoDup (cells t) ->
  table_clock x = Some c -> search_result ks X t ms r ->
  picked_walk E ks t M p q g c x (ms ++ noting ns) y ->
  (ns = [] /\ table_clock y = Some d \/ exists ds denial, ns = [Acquired d ds denial]) ->
  search_leads E ks t M p q g c ms r d.
Proof.
  intros E T h ks X t M p q g c x ms ns y r d Data Apart Unique Clock Res Walk Final.
  unfold search_leads. set (n := List.length (cells t)).
  destruct (result_script _ _ _ _ _ Res) as (qs & last & b & S & W & Pin & Cons & End).
  assert (Empty : ms = [] -> table_clock x = Some (c + digits n)).
  { intros ->. destruct r as [[i [|]]|e]; cbn [search_result] in Res.
    - destruct Res as [a D]. inversion D.
    - unfold n. inversion Res; subst. cbn [digits cells List.length]. rewrite Nat.add_0_r. exact Clock.
    - inversion Res. }
  destruct (script_plan E ks t M p q g qs last Apart Unique c x ms ns y S Walk Empty)
    as (f & w & es & (Le & Policy) & Time & Steps & _).
  assert (Same : table_clock w = Some d).
  { destruct Final as [[-> Stop]|(ds & denial & ->)].
    - exact (run_clock _ _ _ _ _ _ _ Steps eq_refl Stop).
    - exact (acquisition_clock _ _ _ _ _ _ _ _ Steps). }
  rewrite Time in Same. injection Same as ->. exists qs,last. split; [exact S|]. split; [exact Le|].
  intros base. destruct (Policy base) as (u & Out & Use). exists u. split; [exact Out|].
  intros v Match. pose proof (Use v Match) as Script. split; [exact Script|]. rewrite <- End.
  exact (find_row_script _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Script Data W Pin Cons).
Qed.

Lemma insert_outcome : forall E T A n B m op j ks X cq gq t key v ret K ms y,
  insert_stop E T A n B m op j ks X cq gq t key v ret K ms y ->
  exists pre ns r d, ms = pre ++ noting ns /\ search_result ks X t pre r /\
    (ns = [] /\ table_clock y = Some d \/ exists ds denial, ns = [Acquired d ds denial]).
Proof.
  intros E T A n B m op j ks X cq gq t key v ret K ms y Stop.
  destruct Stop as [ms i a C n2 D _ _|ms e C n2 F _ _|ms i C n2 e D _ _ _|ms i C J1 n2 k1 K1 D _ _ _ _ _].
  - exists ms,[],(Normal (i,true)),(next C). rewrite app_nil_r.
    split; [reflexivity|]. split; [exists a; exact D|left; split; reflexivity].
  - exists ms,[],(Thrown e),(next C). rewrite app_nil_r.
    exact (conj eq_refl (conj F (or_introl (conj eq_refl eq_refl)))).
  - exists ms,[Acquired (next C) (row_need T) (Some e)],(Normal (i,false)),(next C).
    split; [reflexivity|]. split; [exact D|right; eexists; eexists; reflexivity].
  - exists ms,[Acquired (next C) (row_need T) None],(Normal (i,false)),(next C).
    split; [reflexivity|]. split; [exact D|right; eexists; eexists; reflexivity].
Qed.

(* From a real try_emplace entry, recover the whole source find_row on
   its temporary. This includes a hit, a comparator throw, and a miss
   ending at the row acquisition, whether granted or denied. *)
Theorem divisions_source : forall E C A n B m op j cq gq t dt key M c p g k K,
  table_in B cq gq t -> (depth t < 2 ^ 28)%Z -> rows t = map division_row dt ->
  every Keys.key_fits dt -> Keys.key_fits key ->
  NativeCxxLogic.below c M -> map_at T_divisions (rows t) g (State M c) p ->
  let kv := Keys.enc_key key in
  let h0 := HStore (State C (S c)) (State ((n, Cell 0 kv) :: A) (S n)) (State B m) op j in
  let ks := Auto (at_cell n) in
  let x := TRunning (TCall false T_divisions 136 [HLoc (Slot (at_cell cq)); HVal kv; HVal (VBool true)] k) K
             (HStore (State C (S c)) (State A n) (State B m) op j) in
  let R := insert_stop E T_divisions ((n, Cell 0 kv) :: A) (S n) B m op j ks (eq (Some kv)) cq gq t
             (HMove ks) (HVal (VBool true)) (fun a => TLeave (TReturn a)) (TAutomatic n :: TCaller k :: K) in
  key_given T_divisions kv (RVal kv) (State M c) (RMove (at_cell c)) (at_cell c) (born kv (State M c)) /\
  exists ms y, R ms y /\ picked_walk E ks t (memory (born kv (State M c))) p (at_cell c) g (S c) x ms y /\
  exists pre ns r d, ms = pre ++ noting ns /\ search_result ks (eq (Some kv)) t pre r /\
    (ns = [] /\ table_clock y = Some d \/ exists ds denial, ns = [Acquired d ds denial]) /\
    search_leads E ks t (memory (born kv (State M c))) p (at_cell c) g (S c) pre r d.
Proof.
  intros E C A n B m op j cq gq t dt key M c p g k K Table Depth Rows Fit Key Low Mp kv h0 ks x R.
  destruct (divisions_search E C A n B m op j cq gq t dt key M c p g k K Table Depth Rows Fit Key Low Mp)
    as (Given & Data & ms & y & Stop & Walk).
  split; [exact Given|]. exists ms,y. split; [exact Stop|]. split; [exact Walk|].
  destruct (insert_outcome _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Stop)
    as (pre & ns & r & d & -> & Res & Fin).
  exists pre,ns,r,d. split; [reflexivity|]. split; [exact Res|]. split; [exact Fin|].
  refine (picked_source E T_divisions h0 ks (eq (Some kv)) t _ _ _ _ _ x pre ns y r d
           Data I _ eq_refl Res Walk Fin).
  exact (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))).
Qed.
