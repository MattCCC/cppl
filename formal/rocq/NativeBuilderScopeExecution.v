(* Operational refinement of the complete pinned BuilderFuel header.
   The counter represents the uint32_t field, and each live Scope represents
   the reference to this particular BuilderFuel and its const-observed entry
   flag. The API domain consists of properly nested lifetimes on one owner;
   copying and moving these objects are not operations of that domain.
   Counter wrap is modeled explicitly, and proved unreachable. This is not a
   bound on physical stack bytes or a theorem about the host compiler. *)
From Stdlib Require Import List Bool Arith ZArith Lia String.
From CppL Require Import NativeBudget NativeBuilderFuel.
Import ListNotations.
Local Open Scope nat_scope.
Module BuilderScopeExecution.

Record counter_state := CounterState {
  remaining : nat;
  active : list bool
}.
Fixpoint charged (xs : list bool) : nat :=
  match xs with [] => 0 | b::rest => (if b then 1 else 0) + charged rest end.
Definition counter_wf limit s :=
  remaining s + charged (active s) = limit /\
  (Z.of_nat limit <= uint32_max)%Z.
Definition initial limit := CounterState limit [].
Definition construct limit : option counter_state :=
  if (Z.of_nat limit <=? uint32_max)%Z then Some (initial limit) else None.
Definition default_construct := construct builder_native_fuel.

Lemma initial_wf : forall limit,
  (Z.of_nat limit <= uint32_max)%Z -> counter_wf limit (initial limit).
Proof. intros. unfold counter_wf,initial. simpl. lia. Qed.
Theorem construct_wf : forall limit s,
  construct limit = Some s -> counter_wf limit s /\ s = initial limit.
Proof.
  intros limit s E. unfold construct in E.
  destruct (Z.of_nat limit <=? uint32_max)%Z eqn:B; [|discriminate].
  inversion E; subst. split; [apply initial_wf; now apply Z.leb_le|reflexivity].
Qed.
Theorem construct_outside_word_refused : forall limit,
  (uint32_max < Z.of_nat limit)%Z -> construct limit = None.
Proof. intros. unfold construct. apply Z.leb_gt in H. now rewrite H. Qed.
Lemma default_construct_exact : default_construct = Some (initial builder_native_fuel).
Proof. reflexivity. Qed.
Lemma remaining_bound : forall limit s,
  counter_wf limit s -> remaining s <= limit /\
    (Z.of_nat (remaining s) <= uint32_max)%Z.
Proof. intros limit s [E B]. lia. Qed.
Lemma active_bound : forall limit s,
  counter_wf limit s -> charged (active s) <= limit.
Proof. intros limit s [E _]. lia. Qed.

(* C++ unsigned increment is defined even at UINT32_MAX. Keep the wrap case
   in the executable semantics rather than silently replacing it with S. *)
Definition word_increment n :=
  if (Z.of_nat n <? uint32_max)%Z then S n else 0.
Definition enter_scope s : bool * counter_state :=
  match remaining s with
  | 0 => (false,CounterState 0 (false::active s))
  | S n => (true,CounterState n (true::active s))
  end.
Definition leave_scope s : option counter_state :=
  match active s with
  | [] => None
  | b::rest => Some (CounterState (if b then word_increment (remaining s) else remaining s) rest)
  end.
Definition observe_entered s := hd_error (active s).

Lemma increment_no_wrap : forall limit n rest,
  counter_wf limit (CounterState n (true::rest)) -> word_increment n = S n.
Proof.
  intros limit n rest [E B]. cbn [remaining active charged] in E.
  unfold word_increment. assert (L : (Z.of_nat n <? uint32_max)%Z = true).
  { apply Z.ltb_lt. lia. } now rewrite L.
Qed.
Theorem enter_preserves : forall limit s b t,
  counter_wf limit s -> enter_scope s = (b,t) -> counter_wf limit t.
Proof.
  intros limit [n xs] b t [E B] R. destruct n; inversion R; subst;
    unfold counter_wf in *; cbn [remaining active charged] in *; lia.
Qed.
Theorem enter_exact : forall s b t,
  enter_scope s = (b,t) ->
  active t = b::active s /\
  (b = true <-> 0 < remaining s) /\
  remaining t = (if b then Nat.pred (remaining s) else remaining s).
Proof.
  intros [n xs] b t E. destruct n as [|n]; inversion E; subst;
    cbn [remaining active].
  - split; [reflexivity|]. split; [split; [discriminate|lia]|reflexivity].
  - split; [reflexivity|]. split; [split; [lia|intros; reflexivity]|reflexivity].
Qed.
Theorem leave_preserves : forall limit s t,
  counter_wf limit s -> leave_scope s = Some t -> counter_wf limit t.
Proof.
  intros limit [n [|b rest]] t W E; [discriminate|].
  cbn [leave_scope active remaining] in E. destruct b.
  - rewrite (increment_no_wrap limit n rest W) in E. inversion E; subst.
    destruct W as [I B]. unfold counter_wf. cbn [remaining active charged] in *. lia.
  - inversion E; subst. destruct W as [I B].
    unfold counter_wf. cbn [remaining active charged] in *. lia.
Qed.
Theorem leave_exact : forall limit n b rest t,
  counter_wf limit (CounterState n (b::rest)) ->
  leave_scope (CounterState n (b::rest)) = Some t ->
  t = CounterState (if b then S n else n) rest.
Proof.
  intros limit n b rest t W E. cbn [leave_scope active remaining] in E.
  destruct b; [rewrite (increment_no_wrap limit n rest W) in E|]; now inversion E.
Qed.
Theorem scope_round_trip : forall limit s b t,
  counter_wf limit s -> enter_scope s = (b,t) -> leave_scope t = Some s.
Proof.
  intros limit [n xs] b t W E. destruct n as [|n].
  - inversion E; reflexivity.
  - assert (W' : counter_wf limit t) by (eapply enter_preserves; eauto).
    inversion E; subst. cbn [leave_scope active remaining].
    now rewrite (increment_no_wrap limit n xs W').
Qed.
Theorem refused_scope_no_charge : forall xs,
  enter_scope (CounterState 0 xs) = (false,CounterState 0 (false::xs)) /\
  leave_scope (CounterState 0 (false::xs)) = Some (CounterState 0 xs).
Proof. split; reflexivity. Qed.
Theorem absent_scope_not_observed : forall n,
  observe_entered (CounterState n []) = None /\ leave_scope (CounterState n []) = None.
Proof. split; reflexivity. Qed.

(* Explicit C++ operation trace: reading remaining(), constructing Scope,
   reading operator bool(), and destroying Scope. Both successful and failed
   entry construct a live Scope; exactly the successful one owns a charge. *)
Inductive operation := Enter | Leave | ReadCounter | ReadEntered.
Inductive observation := Entered : bool -> observation
  | Left | CounterRead : nat -> observation | EnteredRead : bool -> observation.
Definition step op s : option (counter_state * observation) :=
  match op with
  | Enter => let '(b,t) := enter_scope s in Some (t,Entered b)
  | Leave => option_map (fun t => (t,Left)) (leave_scope s)
  | ReadCounter => Some (s,CounterRead (remaining s))
  | ReadEntered => option_map (fun b => (s,EnteredRead b)) (observe_entered s)
  end.
Fixpoint trace ops s : option (counter_state * list observation) :=
  match ops with
  | [] => Some (s,[])
  | op::rest => match step op s with
      | Some (t,o) => match trace rest t with
          | Some (u,os) => Some (u,o::os) | None => None end
      | None => None end
  end.
Theorem step_preserves : forall limit op s t o,
  counter_wf limit s -> step op s = Some (t,o) -> counter_wf limit t.
Proof.
  intros limit op s t o W E. destruct op; cbn [step] in E.
  - destruct (enter_scope s) as [b u] eqn:R. inversion E; subst. eapply enter_preserves; eauto.
  - destruct (leave_scope s) as [u|] eqn:R; [|discriminate]. inversion E; subst.
    eapply leave_preserves; eauto.
  - inversion E; subst. exact W.
  - destruct (observe_entered s); inversion E; subst; exact W.
Qed.
Theorem trace_preserves : forall ops limit s t os,
  counter_wf limit s -> trace ops s = Some (t,os) -> counter_wf limit t.
Proof.
  induction ops as [|op ops IH]; intros limit s t os W E; cbn [trace] in E.
  - inversion E; subst; exact W.
  - destruct (step op s) as [[u o]|] eqn:S; [|discriminate].
    destruct (trace ops u) as [[v vs]|] eqn:R; [|discriminate].
    inversion E; subst. eapply IH; [eapply step_preserves; eauto|exact R].
Qed.
Theorem trace_append : forall ops more s,
  trace (ops++more) s =
  match trace ops s with
  | Some (t,os) => match trace more t with
      | Some (u,vs) => Some (u,os++vs) | None => None end
  | None => None end.
Proof.
  induction ops as [|op ops IH]; intros more s; simpl.
  - destruct (trace more s) as [[t os]|]; reflexivity.
  - destruct (step op s) as [[t o]|]; [|reflexivity]. rewrite IH.
    destruct (trace ops t) as [[u os]|]; [|reflexivity].
    destruct (trace more u) as [[v vs]|]; reflexivity.
Qed.
Theorem trace_prefix : forall prefix suffix limit s t os,
  counter_wf limit s -> trace (prefix++suffix) s = Some (t,os) ->
  exists u a b, trace prefix s = Some (u,a) /\ trace suffix u = Some (t,b) /\
    os = a++b /\ counter_wf limit u.
Proof.
  intros prefix suffix limit s t os W E. rewrite trace_append in E.
  destruct (trace prefix s) as [[u a]|] eqn:P; [|discriminate].
  destruct (trace suffix u) as [[v b]|] eqn:S; [|discriminate].
  inversion E; subst. exists u,a,b. split; [reflexivity|]. split; [exact S|].
  split; [reflexivity|]. eapply trace_preserves; eauto.
Qed.
Theorem trace_observation_count : forall ops s t os,
  trace ops s = Some (t,os) -> List.length os = List.length ops.
Proof.
  induction ops as [|op ops IH]; intros s t os E; cbn [trace] in E.
  - inversion E; reflexivity.
  - destruct (step op s) as [[u o]|]; [|discriminate].
    destruct (trace ops u) as [[v vs]|] eqn:R; [|discriminate].
    inversion E; subst. simpl. f_equal. eapply IH; eauto.
Qed.

(* RAII exit (normal return, rejection or unwinding): reverse construction
   order is exactly popping the live scope stack. No destructor is run twice. *)
Theorem unwind_all : forall xs limit n,
  counter_wf limit (CounterState n xs) ->
  trace (repeat Leave (List.length xs)) (CounterState n xs) =
    Some (initial limit,repeat Left (List.length xs)).
Proof.
  induction xs as [|b xs IH]; intros limit n W.
  - destruct W as [E _]. cbn [remaining active charged] in E.
    replace n with limit by lia. reflexivity.
  - assert (L : leave_scope (CounterState n (b::xs)) =
      Some (CounterState (if b then S n else n) xs)).
    { destruct b; cbn [leave_scope remaining active];
        [now rewrite (increment_no_wrap limit n xs W)|reflexivity]. }
    assert (W' : counter_wf limit (CounterState (if b then S n else n) xs))
      by (eapply leave_preserves; eauto).
    cbn [List.length repeat trace step]. rewrite L. simpl.
    rewrite (IH limit _ W'). reflexivity.
Qed.

(* Relate the operational counter to the already-audited abstract recursive
   Builder program. Body outcomes are supplied by the existing program, not
   invented by the counter. This checks both admission and restoration. *)
Fixpoint execute_scoped_call p s : option (call_status * counter_state) :=
  match p with
  | CallLeaf result => Some (result,s)
  | CallEnter body =>
      let '(entered,next) := enter_scope s in
      if entered then
        match execute_scoped_call body next with
        | Some (r,after) => option_map (fun u => (r,u)) (leave_scope after)
        | None => None end
      else option_map (fun u => (CallRefused,u)) (leave_scope next)
  | CallSequence first second =>
      match execute_scoped_call first s with
      | Some (CallReturned,after) => execute_scoped_call second after
      | Some (r,after) => Some (r,after)
      | None => None end
  end.
Theorem scoped_call_refines : forall p limit s,
  counter_wf limit s ->
  execute_scoped_call p s = Some (fst (execute_call_program p (remaining s)),s).
Proof.
  induction p as [r|body IH|first IH second J]; intros limit s W.
  - reflexivity.
  - destruct s as [n xs]. destruct n as [|n].
    + reflexivity.
    + assert (W' : counter_wf limit (CounterState n (true::xs))).
      { eapply enter_preserves; [exact W|reflexivity]. }
      cbn [execute_scoped_call execute_call_program enter_scope remaining fuel_enter active].
      rewrite (IH limit _ W').
      assert (L : leave_scope (CounterState n (true::xs)) = Some (CounterState (S n) xs)).
      { eapply scope_round_trip; [exact W|reflexivity]. }
      rewrite L. cbn [option_map remaining]. destruct (execute_call_program body n); reflexivity.
  - cbn [execute_scoped_call execute_call_program]. rewrite (IH limit s W).
    pose proof (execute_call_restores first (remaining s)) as R.
    destruct (execute_call_program first (remaining s)) as [r n]. simpl in R. subst n.
    destruct r; [exact (J limit s W)|reflexivity|reflexivity].
Qed.
Theorem scoped_call_return_bounded : forall p limit s after,
  counter_wf limit s -> execute_scoped_call p s = Some (CallReturned,after) ->
  after = s /\ call_peak p <= remaining s.
Proof.
  intros p limit s after W E. rewrite (scoped_call_refines p limit s W) in E.
  injection E as R S. split; [congruence|]. apply execute_call_success_bounded. congruence.
Qed.

(* Bind the interpreter to the complete header and the four actual recursive
   prologues already extracted and source-pinned by the M7 gate. *)
Definition execute_header header prologues limit ops :=
  if recognize_builder_fuel header prologues then
    match construct limit with Some s => trace ops s | None => None end
  else None.
Definition execute_header_call header prologues limit p :=
  if recognize_builder_fuel header prologues then
    match construct limit with Some s => execute_scoped_call p s | None => None end
  else None.
Theorem header_trace_invariants : forall header prologues limit ops t os,
  execute_header header prologues limit ops = Some (t,os) ->
  header = builder_fuel_header /\ prologues = builder_fuel_prologues /\
  counter_wf limit t /\ List.length os = List.length ops.
Proof.
  intros header prologues limit ops t os E. unfold execute_header in E.
  destruct (recognize_builder_fuel header prologues) eqn:S; [|discriminate].
  destruct (construct limit) as [s|] eqn:C; [|discriminate].
  apply builder_fuel_source_exact in S as [H P].
  apply construct_wf in C as [W _]. split; [exact H|]. split; [exact P|]. split.
  - eapply trace_preserves; eauto.
  - eapply trace_observation_count; eauto.
Qed.
Theorem header_completed_restores : forall header prologues limit ops t os,
  execute_header header prologues limit ops = Some (t,os) -> active t = [] ->
  t = initial limit.
Proof.
  intros header prologues limit ops [n xs] os E A. cbn [active] in A. subst xs.
  pose proof (header_trace_invariants _ _ _ _ _ _ E) as [_ [_ [[I _] _]]].
  cbn [remaining active charged] in I. unfold initial. f_equal. lia.
Qed.
Theorem header_call_refines : forall header prologues limit p r t,
  execute_header_call header prologues limit p = Some (r,t) ->
  header = builder_fuel_header /\ prologues = builder_fuel_prologues /\
  (r,remaining t) = execute_call_program p limit /\ t = initial limit /\
  (Z.of_nat limit <= uint32_max)%Z.
Proof.
  intros header prologues limit p r t E. unfold execute_header_call in E.
  destruct (recognize_builder_fuel header prologues) eqn:S; [|discriminate].
  destruct (construct limit) as [s|] eqn:C; [|discriminate].
  apply builder_fuel_source_exact in S as [H P].
  apply construct_wf in C as [W ->].
  rewrite (scoped_call_refines p limit _ W) in E. cbn [initial remaining] in E.
  pose proof (execute_call_restores p limit) as R.
  destruct (execute_call_program p limit) as [q n]. simpl in R. subst n.
  inversion E; subst. destruct W as [_ B]. repeat split; assumption || reflexivity.
Qed.
Theorem header_changed_refused : forall header prologues limit ops,
  header <> builder_fuel_header \/ prologues <> builder_fuel_prologues ->
  execute_header header prologues limit ops = None.
Proof.
  intros header prologues limit ops N. unfold execute_header.
  destruct (recognize_builder_fuel header prologues) eqn:E; [|reflexivity].
  apply builder_fuel_source_exact in E as [H P]. tauto.
Qed.

Example nested_counter_observations :
  execute_header builder_fuel_header builder_fuel_prologues 1
    [Enter;ReadCounter;Enter;ReadEntered;Leave;ReadEntered;Leave;ReadCounter] =
  Some (initial 1,[Entered true;CounterRead 0;Entered false;EnteredRead false;
                    Left;EnteredRead true;Left;CounterRead 1]).
Proof. reflexivity. Qed.
Example destructor_after_refusal :
  execute_header_call builder_fuel_header builder_fuel_prologues 1
    (CallEnter (CallEnter (CallLeaf CallReturned))) = Some (CallRefused,initial 1).
Proof. reflexivity. Qed.
Example destructor_after_exception :
  execute_header_call builder_fuel_header builder_fuel_prologues 2
    (CallEnter (CallEnter (CallLeaf CallRaised))) = Some (CallRaised,initial 2).
Proof. reflexivity. Qed.
End BuilderScopeExecution.
