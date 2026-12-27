(* A small-step machine for the C++ subset. A configuration is the command
   under execution, an explicit stack of everything that waits for its end, and
   the store. One transition performs one operation and names it; the first
   operation without a meaning is a Fault. Neither a depth nor an outcome of the
   evaluator occurs: a loop and a call are stepped for as long as they go on, so
   a run without an end is one with infinitely many transitions.

   Two kinds of order are open. The platform is asked for one (Choose), at a
   count of the clock, where the evaluator asks it too. The other (Arrange) is
   asked of nobody and moves no clock: a transition takes a number, the pick,
   and a run may take any. So a configuration has one successor for each pick
   and not one in all; `leads` speaks of every run, `drawn` of the one whose
   picks a sequence fixed beforehand names, and every run is drawn by some
   sequence (runs_drawn). NativeUnrHost fixes that sequence in its start, which
   keeps the host one transition function, as the theorem of NativeUnrClosed
   needs it. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeUnrTarget.
Import ListNotations.
Local Open Scope list_scope.

(* What a name stands for in a running function. A lambda is its text and the
   names it captured; one with a self parameter is also called by itself. *)
Inductive link : Type :=
| LObj (t : rty) (p : place)
| LRef (t : rty) (p : place)
| LFun (f : lambda)
| LType (t : rty)
| LTypeOf (p : place)
with lambda : Type :=
| Lambda (itself : bool) (sc : scope) (kind : result_kind) (ps : list param) (body : stmt)
    (captured : list (string * link)).
Definition links := list (string * link).

(* The first operation of a command and what follows its result. *)
Inductive command : Type :=
(* Accesses to the store. *)
| Load (p : place) (k : value -> command)
| Peek (p : place) (k : value -> command)
| Write (structural : bool) (p : place) (v : value) (k : command)
| Part (p : place) (st : NativeCxxValue.step) (k : place -> command)
| Anchor (p : place) (k : place -> command)
(* Questions to the platform: storage, a new token and the order of a group. *)
| Acquire (ds : list need) (k : command)
| Issue (k : nat -> command)
| Choose (k : nat -> command)
(* An order the platform is not asked for: that of the pick. *)
| Arrange (k : nat -> command)
(* A snapshot and the pair comparisons required there, if any. Their
   answers are a condition on the step. The comparisons are not performed on
   the live store or entered on the call stack. *)
| Inspect (k : list (nat * cell) -> command) (ask : nat -> nat -> option command)
| Unchanged (M : list (nat * cell)) (k : command)
(* Scopes: an object with automatic storage, and the others by their frame. *)
| Begin (v : value) (k : place -> command)
| Enter (f : frame) (k : command)
| Leave (k : command)
| Cleaned
(* A loop repeats its turn until that ends with a way to leave. *)
| Loop (turn : command) (k : control -> command)
| Turn (leaving : option control)
| Invoke (i : positive) (args : list rv) (k : rv -> command)
| Apply (f : lambda) (args : list rv) (k : rv -> command)
| Return (r : rv)
| Raise (e : exception_kind)
| Stuck (op : operation)
with frame : Type :=
| Automatic (a : nat)                                  (* the object in cell a *)
| Handler (h : exception_kind -> option command)
| Noexcept
| Destructor (last : command)                          (* to run when unwound *)
| Unwinding (e : exception_kind)                       (* the exception it is run for *)
| Turns (turn : command) (k : control -> command)
| Caller (k : rv -> command).

(* An operand of a built-in operator must not change what the other reads. *)
Definition Remember (k : list (nat * cell) -> command) := Inspect k (fun _ _ => None).

Inductive config : Type :=
| Running (c : command) (K : list frame) (s : state)
| Unwound (e : exception_kind) (K : list frame) (s : state)
| Stopped (o : outcome state rv).

Definition tick (s : state) : state := State (memory s) (S (next s)).
Definition born (v : value) (s : state) : state := State ((next s, Cell 0 v) :: memory s) (S (next s)).
Definition wrong (op : operation) : event * config := (Fault op, Stopped Undefined).

Section Steps.
Variable E : platform.
(* The body of a function and of a lambda, on arguments. *)
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.

(* An exception leaves the innermost frame. No other may escape while an object
   is destroyed for it, nor from a function that says so. *)
Definition unwind (e : exception_kind) (K : list frame) (s : state) : event * config :=
  match K with
  | [] => (Action Unwind, Stopped (Raised s e))
  | Automatic a :: K => match release a s with
                        | Some t => (EndCell a, Unwound e K t) | None => wrong Destroy end
  | Handler h :: K => match h e with
                      | Some c => (if storage_failure e then CatchStorage else Action Control, Running c K s)
                      | None => (Action Unwind, Unwound e K s) end
  | Noexcept :: _ | Unwinding _ :: _ => (Action Unwind, Stopped Terminated)
  | Destructor last :: K => (Action Destroy, Running last (Unwinding e :: K) s)
  | Turns _ _ :: K | Caller _ :: K => (Action Unwind, Unwound e K s)
  end.

(* Where the order is any, pick is the one taken this time. *)
Definition perform (pick : nat) (c : command) (K : list frame) (s : state) : event * config :=
  match c with
  | Load p k => match fetch (memory s) p with
      | Some VMoved | Some (VUninit _) | None => wrong Access
      | Some v => (Action Access, Running (k v) K s) end
  | Peek p k => match fetch (memory s) p with
      | Some v => (Action Access, Running (k v) K s) | None => wrong Access end
  | Write b p v k => match assign b (memory s) p v with
      | Some M => (ChangeCell b p v, Running k K (State M (next s))) | None => wrong Access end
  | Part p st k => match lookup (root p) (memory s) with
      | Some c => if current p c then (Action Access, Running (k (extend (generation c) p st)) K s) else wrong Access
      | None => wrong Access end
  | Anchor p k => match lookup (root p) (memory s) with
      | Some c => if current p c
          then (Action Access, Running (k (Place (root p)
                 (Some match version p with Some g => g | None => generation c end) (NativeCxxValue.path p))) K s)
          else wrong Access
      | None => wrong Access end
  | Acquire ds k => (RequestAt (next s) 0 ds,
      match serve E (next s) 0 ds with Some e => Unwound e K (tick s) | None => Running k K (tick s) end)
  | Issue k => (Tick, Running (k (next s)) K (tick s))
  | Choose k => (Tick, Running (k (turn E (next s))) K (tick s))
  | Arrange k => (Action Control, Running (k pick) K s)
  | Inspect k _ => (Action Access, Running (k (memory s)) K s)
  | Unchanged M k => if heap_same (memory s) M then (Action Access, Running k K s) else wrong Access
  | Begin v k => (BeginCell v, Running (k (at_cell (next s))) (Automatic (next s) :: K) (born v s))
  | Enter f k => (Action Control, Running k (f :: K) s)
  | Leave k => match K with
      | Automatic a :: K => match release a s with
                            | Some t => (EndCell a, Running k K t) | None => wrong Destroy end
      | (Handler _ | Noexcept | Destructor _) :: K => (Action Control, Running k K s)
      | _ => wrong Control end
  | Cleaned => match K with
      | Unwinding e :: K => (Action Destroy, Unwound e K s) | _ => wrong Control end
  | Loop turn k => (Action Control, Running turn (Turns turn k :: K) s)
  | Turn leaving => match K with
      | Turns turn k :: K => (Action Control, match leaving with
          | None => Running turn (Turns turn k :: K) s | Some c => Running (k c) K s end)
      | _ => wrong Control end
  | Invoke i args k => (Action Control, Running (enter i args) (Caller k :: K) s)
  | Apply f args k => (Action Control, Running (open f args) (Caller k :: K) s)
  | Return r => match K with
      | [] => (Action Control, Stopped (Returned s r))
      | Caller k :: K => (Action Control, Running (k r) K s)
      | _ => wrong Control end
  | Raise e => (Action Throw, Unwound e K s)
  | Stuck op => wrong op
  end.

Definition step (pick : nat) (x : config) : option (event * config) :=
  match x with
  | Running c K s => Some (perform pick c K s)
  | Unwound e K s => Some (unwind e K s)
  | Stopped _ => None
  end.

(* Every configuration but an ending one has a next operation. *)
Theorem progress : forall pick x, (exists o, x = Stopped o) \/ exists e y, step pick x = Some (e, y).
Proof.
  intros pick [c K s|e K s|o]; [right | right | left; now exists o]; cbn [step].
  - destruct (perform pick c K s) as [e y]. eauto.
  - destruct (unwind e K s) as [a y]. eauto.
Qed.

(* An operation without a meaning ends the run there and then. *)
Theorem fault_stops : forall pick x op y, step pick x = Some (Fault op, y) -> y = Stopped Undefined.
Proof.
  intros pick [c K s|e K s|o] op y H; cbn [step] in H; [|  |discriminate].
  - destruct c; cbn [perform] in H;
      repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      unfold wrong in H; try discriminate H; injection H as; congruence.
  - unfold unwind in H.
    repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
      unfold wrong in H; try discriminate H; injection H as; congruence.
Qed.

Inductive runs : config -> list event -> config -> Prop :=
| Rest x : runs x [] x
| Next pick x e y es z : step pick x = Some (e, y) -> runs y es z -> runs x (e :: es) z.

Lemma runs_one : forall pick x e y, step pick x = Some (e, y) -> runs x [e] y.
Proof. intros. eapply Next; [eassumption | constructor]. Qed.
Lemma runs_trans : forall x es y fs z, runs x es y -> runs y fs z -> runs x (es ++ fs) z.
Proof. intros x es y fs z H G. induction H; [exact G | cbn [app]; eapply Next; eauto]. Qed.
Lemma stopped_rests : forall o es z, runs (Stopped o) es z -> es = [] /\ z = Stopped o.
Proof. intros o es z R. inversion R; subst; [split; reflexivity | discriminate]. Qed.

(* A run that has not ended in undefined behaviour met none on its way. *)
Theorem runs_defined : forall x es y, runs x es y -> y <> Stopped Undefined -> Forall defined es.
Proof.
  intros x es y H N. induction H as [|pick x e y es z S R IH]; [constructor|]. constructor; [|exact (IH N)].
  destruct e; try exact I. pose proof (fault_stops _ _ _ _ S) as ->.
  apply stopped_rests in R as [_ ->]. contradiction N; reflexivity.
Qed.

(* Whatever is picked on the way, every run from x gets to y, and what it did
   until then meets P. *)
Inductive leads : (list event -> Prop) -> config -> config -> Prop :=
| Arrived (P : list event -> Prop) x : P [] -> leads P x x
| Onward (P : list event -> Prop) x y : (exists pick e z, step pick x = Some (e, z)) ->
    (forall pick e z, step pick x = Some (e, z) -> leads (fun es => P (e :: es)) z y) -> leads P x y.
Definition comes : config -> config -> Prop := leads (fun _ => True).

Lemma leads_weaken : forall P x y, leads P x y -> forall Q : list event -> Prop, (forall es, P es -> Q es) -> leads Q x y.
Proof.
  intros P x y L. induction L as [P x H|P x y Go _ IH]; intros Q W; [constructor; exact (W _ H)|].
  apply Onward; [exact Go|]. intros pick e z S. apply (IH pick e z S). intros es. apply W.
Qed.
Lemma leads_trans : forall P x y, leads P x y -> forall Q R z, leads Q y z ->
  (forall es fs, P es -> Q fs -> R (es ++ fs)) -> leads R x z.
Proof.
  intros P x y L. induction L as [P x H|P x y Go _ IH]; intros Q R z M J.
  - apply (leads_weaken _ _ _ M). intros fs. exact (J [] fs H).
  - apply Onward; [exact Go|]. intros pick e w S. apply (IH pick e w S _ _ _ M). intros es fs. exact (J (e :: es) fs).
Qed.
(* A step that is the same whatever is picked. *)
Lemma leads_next : forall P x e y z, (forall pick, step pick x = Some (e, y)) -> leads (fun es => P (e :: es)) y z -> leads P x z.
Proof.
  intros P x e y z S L. apply Onward; [exists 0, e, y; apply S|]. intros pick a w T. rewrite S in T. injection T as <- <-. exact L.
Qed.
Lemma leads_run : forall P x y, leads P x y -> exists es, runs x es y /\ P es.
Proof.
  intros P x y L. induction L as [P x H|P x y (pick & e & z & S) _ IH]; [exists []; split; [constructor | exact H]|].
  destruct (IH _ _ _ S) as (es & R & H). exists (e :: es). split; [exact (Next _ _ _ _ _ _ S R) | exact H].
Qed.

(* Every run from x is the beginning of one that ends so. *)
Theorem leads_along : forall P x o, leads P x (Stopped o) -> forall es z, runs x es z ->
  leads (fun rest => P (es ++ rest)) z (Stopped o).
Proof.
  intros P x o L es z R. revert P L. induction R as [x|pick x e y es z S R IH]; intros P L; [exact L|].
  inversion L as [Q w H|Q w v Go All]; subst; [discriminate S|]. exact (IH _ (All _ _ _ S)).
Qed.
Corollary leads_ends : forall P x o, leads P x (Stopped o) -> forall es p, runs x es (Stopped p) -> p = o /\ P es.
Proof.
  intros P x o L es p R. pose proof (leads_along _ _ _ L _ _ R) as M. inversion M as [Q w H|Q w v (pick & e & z & S) _]; subst.
  - split; [reflexivity|]. rewrite app_nil_r in H. exact H.
  - discriminate S.
Qed.
(* There is no run without an end. *)
Theorem leads_finite : forall P x o, leads P x (Stopped o) -> Acc (fun y x => exists pick e, step pick x = Some (e, y)) x.
Proof.
  intros P x o L. remember (Stopped o) as y eqn:Y. induction L as [P x H|P x y _ _ IH]; constructor; intros z (pick & e & S).
  - subst x. discriminate S.
  - exact (IH _ _ _ S Y).
Qed.
Lemma stopped_leads : forall P o z, leads P (Stopped o) z -> z = Stopped o.
Proof. intros P o z L. inversion L as [|Q w v (pick & e & y & S) _]; subst; [reflexivity | discriminate S]. Qed.

(* What is said of a run holds of it within a longer one. *)
Definition lasting (P : list event -> Prop) : Prop := forall before es after, P es -> P (before ++ es ++ after).
Lemma lasting_any : lasting (fun _ => True).
Proof. intros before es after _. exact I. Qed.
Lemma leads_one : forall (P : list event -> Prop) x e y, (forall pick, step pick x = Some (e, y)) -> P [e] -> leads P x y.
Proof. intros P x e y S H. apply (leads_next P x e y y S). constructor. exact H. Qed.
Lemma leads_step : forall P x e y z, lasting P -> (forall pick, step pick x = Some (e, y)) -> leads P y z -> leads P x z.
Proof.
  intros P x e y z W S L. apply (leads_next P x e y z S). apply (leads_weaken _ _ _ L). intros es H.
  pose proof (W [e] es [] H) as G. rewrite app_nil_r in G. exact G.
Qed.
(* A step to where the pick says. *)
Lemma leads_each : forall P x e (y : nat -> config) z, lasting P -> (forall pick, step pick x = Some (e, y pick)) ->
  (forall pick, leads P (y pick) z) -> leads P x z.
Proof.
  intros P x e y z W S L. apply Onward; [exists 0, e, (y 0); apply S|]. intros pick a w T. rewrite S in T. injection T as <- <-.
  apply (leads_weaken _ _ _ (L pick)). intros es H. pose proof (W [e] es [] H) as G. rewrite app_nil_r in G. exact G.
Qed.
Lemma leads_before : forall P x y z, lasting P -> comes x y -> leads P y z -> leads P x z.
Proof.
  intros P x y z W C L. apply (leads_trans _ _ _ C _ _ _ L). intros es fs _ H.
  pose proof (W es fs [] H) as G. rewrite app_nil_r in G. exact G.
Qed.
Lemma leads_behind : forall P x y z, lasting P -> leads P x y -> comes y z -> leads P x z.
Proof. intros P x y z W L C. apply (leads_trans _ _ _ L _ _ _ C). intros es fs H _. exact (W [] es fs H). Qed.
Lemma leads_comes : forall P x y, leads P x y -> comes x y.
Proof. intros P x y L. apply (leads_weaken _ _ _ L). intros es _. exact I. Qed.
Lemma comes_one : forall x e y, (forall pick, step pick x = Some (e, y)) -> comes x y.
Proof. intros x e y S. exact (leads_one _ x e y S I). Qed.
Lemma comes_step : forall x e y z, (forall pick, step pick x = Some (e, y)) -> comes y z -> comes x z.
Proof. intros x e y z. exact (leads_step _ x e y z lasting_any). Qed.
Lemma comes_trans : forall x y z, comes x y -> comes y z -> comes x z.
Proof. intros x y z. exact (leads_before _ x y z lasting_any). Qed.

(* The run in which the picks are those of sigma, from its t-th on: one run,
   of which every other with these picks is a beginning. *)
Inductive drawn (sigma : nat -> nat) : nat -> config -> list event -> config -> Prop :=
| Drawn t x : drawn sigma t x [] x
| Draw t x e y es z : step (sigma t) x = Some (e, y) -> drawn sigma (S t) y es z -> drawn sigma t x (e :: es) z.

Lemma drawn_runs : forall sigma t x es y, drawn sigma t x es y -> runs x es y.
Proof. intros sigma t x es y D. induction D as [|t x e y es z S _ IH]; [constructor | exact (Next _ _ _ _ _ _ S IH)]. Qed.
(* It is the run of every sequence with the same picks where it takes one. *)
Lemma drawn_agree : forall sigma t x es y, drawn sigma t x es y -> forall tau,
  (forall n, t <= n < t + List.length es -> tau n = sigma n) -> drawn tau t x es y.
Proof.
  intros sigma t x es y D. induction D as [t x|t x e y es z St _ IH]; intros tau Same; [constructor|].
  apply (Draw tau t x e y es z).
  - rewrite (Same t) by (cbn [List.length]; lia). exact St.
  - apply IH. intros n L. apply Same. cbn [List.length]. lia.
Qed.
Lemma drawn_last : forall sigma t x es y e z, drawn sigma t x es y -> step (sigma (t + List.length es)) y = Some (e, z) ->
  drawn sigma t x (es ++ [e]) z.
Proof.
  intros sigma t x es y e z D. induction D as [t x|t x a y es w S _ IH]; cbn [List.length app]; intros T.
  - rewrite Nat.add_0_r in T. exact (Draw _ _ _ _ _ _ _ T (Drawn _ _ _)).
  - apply (Draw _ _ _ _ _ _ _ S). apply IH. rewrite <- T. f_equal. f_equal. lia.
Qed.
Theorem drawn_split : forall sigma t x es z, drawn sigma t x es z -> (forall pick, step pick z = None) -> forall fs y,
  drawn sigma t x fs y -> exists rest, es = fs ++ rest /\ drawn sigma (t + List.length fs) y rest z.
Proof.
  intros sigma t x es z H N fs y G. revert es H. induction G as [t x|t x e y fs u St G IH]; intros es H.
  - exists es. cbn [List.length]. rewrite Nat.add_0_r. split; [reflexivity | exact H].
  - inversion H as [|t' w a v rs w' St' H']; subst; [rewrite N in St; discriminate|].
    rewrite St in St'. injection St' as <- <-. destruct (IH rs H') as (rest & -> & R). exists rest.
    split; [reflexivity|]. cbn [List.length]. replace (t + S (List.length fs)) with (S t + List.length fs) by lia. exact R.
Qed.
(* Where every run gets to, the run of every sigma does. *)
Theorem leads_drawn : forall P x y, leads P x y -> forall sigma t, exists es, drawn sigma t x es y /\ P es.
Proof.
  intros P x y L. induction L as [P x H|P x y (pick & e & z & S) _ IH]; intros sigma t; [exists []; split; [constructor | exact H]|].
  destruct (progress (sigma t) x) as [[o ->]|(a & w & T)]; [discriminate S|].
  destruct (IH _ _ _ T sigma (Datatypes.S t)) as (es & D & H). exists (a :: es). split; [exact (Draw _ _ _ _ _ _ _ T D) | exact H].
Qed.
(* A run in which every pick was free is the run of some sigma, which may be
   given up to where the run starts. *)
Theorem runs_drawn : forall x es y, runs x es y -> forall t (before : nat -> nat),
  exists sigma, (forall i, i < t -> sigma i = before i) /\ drawn sigma t x es y.
Proof.
  intros x es y R. induction R as [x|pick x e y es z S _ IH]; intros t before.
  - exists before. split; [reflexivity | constructor].
  - destruct (IH (Datatypes.S t) (fun i => if Nat.eqb i t then pick else before i)) as (sigma & Same & D).
    exists sigma. split.
    + intros i L. rewrite (Same i) by lia. destruct (Nat.eqb_spec i t); [lia | reflexivity].
    + apply (Draw _ _ _ _ _ _ _) with (2 := D). rewrite (Same t) by lia. rewrite Nat.eqb_refl. exact S.
Qed.
End Steps.
