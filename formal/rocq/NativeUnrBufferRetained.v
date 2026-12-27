(* A local initialized with a scalar cannot be changed through one
   of its subobjects. If a later fetch of that local returns another
   value, exhibit an actual whole-object write on this very path. *)
From Stdlib Require Import List Arith Bool ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferUnwind NativeUnrBufferVisible NativeUnrBufferSlots
  NativeUnrBufferWorld NativeUnrBufferLinks NativeUnrBufferOrigins NativeUnrBufferDirect.
From CppL Require NativeUnrBufferAgreement.
Import ListNotations.
Local Open Scope nat_scope.

Section Cell.
Variables (i : invocation) (from : O.ghost * drawing) (a : nat) (v : value).
Definition replaced point :=
  exists H sigma b p w k K s M,
    let x := Running (Write b p w k) K s in
    let y := Running k K (State M (next s)) in
    let u := (H,(sigma,x)) in let z := (H,(sigma,y)) in
    led i H (sigma,x) /\ follows i from u /\ root p = a /\ O.whole p /\
    lookup a (memory s) = Some (Cell 0 v) /\ assign b (memory s) p w = Some M /\
    advances i u z /\ follows i z point.

Definition retained point M :=
  (forall cl, In (a,cl) M -> cl = Cell 0 v) \/ replaced point.

Lemma later_replacement : forall u z, follows i u z -> replaced u -> replaced z.
Proof.
  intros * Path (H & sigma & b & p & w & k & K & s & M & Led & From & A & W & Read & Put & One & F).
  exists H,sigma,b,p,w,k,K,s,M.
  exact (conj Led (conj From (conj A (conj W (conj Read (conj Put
    (conj One (rt_trans _ _ _ _ _ F Path)))))))).
Qed.

Lemma scalar_destination : forall b p w M N,
  is_scalar v = true -> root p = a -> lookup a M = Some (Cell 0 v) ->
  assign b M p w = Some N -> O.whole p.
Proof.
  intros * Scalar Root Read Put. unfold assign in Put. rewrite Root,Read in Put.
  destruct (current _ _); [|discriminate]. unfold O.whole.
  destruct (NativeCxxValue.path p) as [|s tail]; [reflexivity|].
  destruct v; try discriminate Scalar; destruct s; discriminate Put.
Qed.

Lemma scalar_transition : forall H sigma x b e d, checking i -> owed i -> is_scalar v = true ->
  led i H (sigma,x) -> follows i from (H,(sigma,x)) -> a < clock_of x ->
  holds_memory (retained (H,(sigma,x))) x ->
  stepping i b (sigma,x) = Some (e,d) ->
  holds_memory (retained (ghosted H x,d)) (snd d).
Proof.
  intros * Check Ow Scalar Run Path Bound Old Step.
  pose (z := (ghosted H x,d)).
  assert (Edge : advances i (H,(sigma,x)) z) by (split; [reflexivity|now exists b,e]).
  assert (Prev : holds_memory (retained z) x).
  { destruct x; [| |exact I].
    all: destruct Old as [Same|Changed];
      [left; exact Same|right; exact (later_replacement _ _ (rt_step _ _ _ _ Edge) Changed)]. }
  assert (Inputs : supplied_at (fun r _ => r <> a)
    (fun r _ _ => r = a -> replaced z) x).
  { destruct x as [c K s| |]; [destruct c| |]; try exact I.
    - intros M Put Root. destruct Prev as [Same|Changed]; [|exact Changed].
      assert (At : lookup a (memory s) = Some (Cell 0 v)).
      { unfold assign in Put. destruct (lookup _ (memory s)) as [old|] eqn:Look; [|discriminate].
        rewrite Root in Look. rewrite (Same old (NativeUnrBufferAgreement.lookup_in _ _ _ Look)) in Look.
        exact Look. }
      pose proof (scalar_destination _ _ _ _ _ Scalar Root At Put) as Whole.
      unfold stepping, pace in Step. cbn [fst snd NativeUnrMachine.step perform] in Step.
      rewrite Put in Step. injection Step as <- <-.
      eexists H,sigma,_,_,_,_,K,s,M.
      refine (conj Run (conj Path (conj Root (conj Whole (conj At (conj Put (conj Edge _))))))).
      apply rt_refl.
    - exact (not_eq_sym (Nat.lt_neq _ _ Bound)). }
  unfold stepping, pace in Step. cbn [fst snd] in Step.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:Tick; [|discriminate].
  injection Step as <- <-.
  refine (preserve_supplied _ _ _ _ _ _ _ _ _ _ (retained z) _ _ _ Check Ow Run Prev Inputs Tick).
  - intros M str p w N [Same|Changed] Put Add; [|now right].
    destruct (Nat.eq_dec (root p) a) as [Root|Apart].
    + right. exact (Add Root).
    + left. intros cl Member. unfold assign in Put.
      destruct (lookup _ _); [|discriminate]. destruct (current _ _); [|discriminate].
      destruct (path_set _ _ _); [|discriminate]. injection Put as <-.
      apply update_member in Member. destruct Member as [Eq|Was]; [congruence|exact (Same _ Was)].
  - intros s w _ [Same|Changed] Fresh; [|now right]. left.
    intros cl [Eq|Was]; [congruence|exact (Same _ Was)].
  - intros j [M n] t _ [Same|Changed] Drop; [|now right]. left.
    destruct M as [|[r u] M]; [discriminate|]. unfold release in Drop.
    cbn [memory] in Drop. destruct (j =? r); [|discriminate].
    injection Drop as <-. intros cl Was. exact (Same _ (or_intror Was)).
Qed.

Lemma scalar_suffix : forall u z, checking i -> owed i -> is_scalar v = true ->
  follows i u z -> prefix_at i u -> follows i from u -> a < O.bound (world_at u) ->
  holds_memory (retained u) (snd (snd u)) -> holds_memory (retained z) (snd (snd z)).
Proof.
  intros * Check Ow Scalar Path.
  induction Path as [u z Edge|u|u w z First A Last B].
  - destruct u as [H [sigma x]], z as [G d].
    unfold advances in Edge. cbn [fst snd] in Edge.
    destruct Edge as [-> (b & e & Step)]. intros Run Prev Bound Old.
    exact (scalar_transition _ _ _ _ _ _ Check Ow Scalar Run Prev Bound Old Step).
  - intros. assumption.
  - intros Run Prev Bound Old.
    destruct (suffix_later _ _ _ Check Ow First Run) as [Now Later].
    exact (B Now (rt_trans _ _ _ _ _ Prev First)
      (Nat.lt_le_trans _ _ _ Bound (O.later_bound _ _ Later)) (A Run Prev Bound Old)).
Qed.
End Cell.

(* The witness is strictly before the observation. It identifies an
   overwrite with the original value and generation. *)
Theorem allocated_scalar : forall i G sigma c K s a v k w, checking i -> owed i ->
  is_scalar v = true -> allocation i (G,(sigma,Running c K s)) a v k ->
  fetch (memory s) (at_cell a) = Some w ->
  w = v \/ exists H tau J t,
    let start := Running (Begin v k) J t in
    let first := (ghosted H start,
      (tau,Running (k (at_cell a)) (Automatic a :: J) (born v t))) in
    led i H (tau,start) /\ next t = a /\ replaced i first a v (G,(sigma,Running c K s)).
Proof.
  intros * Check Ow Scalar (H & tau & J & t & Run & Eq & Path) Read. subst a.
  destruct (history_ordered _ _ _ (checking_history _ _ _ Check Ow Run)) as [[_ [_ [Bound _]]] _].
  pose (x := Running (Begin v k) J t).
  pose (y := Running (k (at_cell (next t))) (Automatic (next t) :: J) (born v t)).
  pose (u := (ghosted H x,(tau,y))).
  assert (Step : stepping i (reply_at (environment i) 0) (tau,x) = Some (BeginCell v,(tau,y)))
    by reflexivity.
  assert (Start : retained i u (next t) v u (memory (born v t))).
  { left. intros cl [E|Was]; [congruence|].
    exact (False_rect _ (Nat.lt_irrefl _ (Bound _ (in_map fst _ _ Was)))). }
  pose proof (scalar_suffix i u (next t) v u _ Check Ow Scalar Path
    (LedNext i _ _ _ _ _ Run Step) (rt_refl _ _ _) (Nat.lt_succ_diag_r _) Start) as Future.
  destruct Future as [Same|Changed].
  - left. unfold fetch in Read. cbn [at_cell root] in Read.
    destruct (lookup _ _) as [old|] eqn:Here; [|discriminate].
    rewrite (Same old (NativeUnrBufferAgreement.lookup_in _ _ _ Here)) in Read.
    now injection Read.
  - right. exists H,tau,J,t. exact (conj Run (conj eq_refl Changed)).
Qed.

(* A pointer used as the base of x->evidence is read twice by the
   machine. The second read is at exactly the same address and store.
   Retain the fully specified expression in the history witness. *)
From Stdlib Require Import String.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeKernelProgram
  NativeUnrBufferCountOrigin NativeUnrBufferSelected.
From CppL Require NativeUnrBufferPremise NativeUnrBufferOperandOrigin NativeUnrLibrary NativeUnrSource.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Module PF := NativeUnrBufferPremise.
Module Op := NativeUnrBufferOperandOrigin.
Module Lib := NativeUnrLibrary.
Module Source := NativeUnrSource.

Definition from_rule x f := EUn UDeref (EArrow (EId x []) f).

Lemma rule_reads : forall sc env x f a, PF.fifth_form 321 sc (from_rule x f) = true ->
  source_binding env x a ->
  exists g, intern kernel_names f = Some g /\ forall h, evaluated sc env (from_rule x f) h =
    Source.arrow (arrows kernel_tables) (RLoc a)
      (fun r => Source.field_access false g r
        (fun v => Source.dereference (stars kernel_tables) v h)).
Proof.
  intros * Form Bind. unfold PF.fifth_form, from_rule, PF.ordinary, PF.data_field in Form.
  rewrite !andb_true_iff in Form. destruct Form as [[[_ Plain] Iter] [Ref Tag]].
  apply negb_true_iff in Plain, Iter, Ref.
  destruct (intern kernel_names f) as [g|] eqn:Field; [|discriminate].
  exists g. split; [reflexivity|]. intro h.
  unfold evaluated, from_rule. cbn [Source.eval]. rewrite Plain,Iter,Field,Ref.
  unfold Source.variable_named. destruct Bind as (t & [B|B]); now rewrite B.
Qed.

(* The read used by an arrow must still see a possible pointee.
   In particular neither load can see a vector, map or string. *)
Definition dereferenced a (point : O.ghost * drawing) :=
  exists s v, O.store_of (snd (snd point)) = Some s /\
    fetch (memory s) (at_cell a) = Some v /\ ~ container_value v.

Lemma rule_dereferenced : forall i G sigma K s sc env x f ret a,
  checking i -> owed i -> led i G (sigma,Running (evaluated sc env (from_rule x f) ret) K s) ->
  PF.fifth_form 321 sc (from_rule x f) = true ->
  source_binding env x (at_cell a) ->
  dereferenced a (G,(sigma,Running (evaluated sc env (from_rule x f) ret) K s)).
Proof.
  intros * Check Ow Run Form Binding.
  destruct (rule_reads _ _ _ _ _ Form Binding) as (g & Field & Eq).
  rewrite Eq in Run. unfold Source.arrow,Lib.pointee,Lib.read,Lib.sequel,Lib.load in Run.
  destruct (read_next _ _ _ _ _ _ _ Check Ow Run) as (w & Fetch & Next).
  exists s,w. split; [reflexivity|]. split; [exact Fetch|]. intro Tag.
  destruct w; try contradiction.
  all: destruct (read_next _ _ _ _ _ _ _ Check Ow Next) as (observed_value & Again & Then);
    rewrite Fetch in Again; injection Again as <-;
    exact (checking_fault _ _ _ _ _ _ Access Check Ow Then eq_refl).
Qed.

Definition overwritten i point a v k :=
  exists H sigma K t, let start := Running (Begin v k) K t in
    led i H (sigma,start) /\ next t = a /\
    replaced i (ghosted H start,
      (sigma,Running (k (at_cell a)) (Automatic a :: K) (born v t))) a v point.

Lemma loaded_pointer : forall i G sigma a origin k h K s,
  let c := Load (at_cell a) h in
  checking i -> owed i -> led i G (sigma,Running c K s) ->
  allocation i (G,(sigma,Running c K s)) a (VPtr origin) k ->
  overwritten i (G,(sigma,Running c K s)) a (VPtr origin) k \/
  (fetch (memory s) (at_cell a) = Some (VPtr origin) /\
   led i G (sigma,Running (h (VPtr origin)) K s)).
Proof.
  intros i G sigma a origin k h K s c Check Ow Run Alloc.
  destruct (read_next _ _ _ _ _ _ _ Check Ow Run) as (w & Fetch & Next).
  destruct (allocated_scalar _ _ _ _ _ _ _ (VPtr origin) _ _ Check Ow eq_refl Alloc Fetch)
    as [->|Written]; [right; now split|now left].
Qed.

Definition unboxed M b :=
  exists w, fetch M b = Some w /\ forall v, w <> box v.

Theorem rule_loss : forall i G sigma K s sc env x f ret a k origin,
  let e := from_rule x f in
  let c := evaluated sc env e ret in
  let z := (G,(sigma,Running c K s)) in
  checking i -> owed i -> led i G (snd z) -> PF.fifth_form 321 sc e = true ->
  source_binding env x (at_cell a) -> allocation i z a (VPtr origin) k ->
  (forall p v, PF.supplied_by (memory s) env e p v -> ~ argument_slot i p) ->
  overwritten i z a (VPtr origin) k \/
  exists p g, origin = Some p /\ intern kernel_names f = Some g /\
    fetch (memory s) (at_cell a) = Some (VPtr (Some p)) /\
    (argument_slot i p -> unboxed (memory s) (NativeCxxValue.member p g)).
Proof.
  intros i G sigma K s sc env x f ret a k origin e c z Check Ow Run Form Binding Alloc Outside.
  destruct (rule_reads _ _ _ _ _ Form Binding) as (g & Field & Eq).
  unfold z, c, e in *. rewrite Eq in Run, Alloc |- *.
  unfold Source.arrow, Lib.pointee, Lib.read, Lib.sequel, Lib.load in Run, Alloc |- *.
  destruct (loaded_pointer _ _ _ _ _ _ _ _ _ Check Ow Run Alloc) as [Write|[Read Next]].
  - now left.
  - right. destruct (read_next _ _ _ _ _ _ _ Check Ow Next) as (v & Again & Then).
    rewrite Read in Again. injection Again as <-.
    destruct origin as [p|].
    + exists p,g. split; [reflexivity|]. split; [exact Field|]. split; [exact Read|].
      intro Slot. cbn [Lib.done Source.field_access Source.dereference Lib.sequel Lib.read Lib.load] in Then.
      destruct (read_next _ _ _ _ _ _ _ Check Ow Then) as (w & Get & _).
      exists w. split; [assumption|]. intros u ->.
      exact (Outside p u (PF.InRule _ _ _ _ _ _ _ _ Binding Read Field Get) Slot).
    + exact (False_rect _ (checking_fault _ _ _ _ _ _ Access Check Ow Then eq_refl)).
Qed.

Definition from_row := EUn UDeref (EMember (EId "fact" []) "evidence").

Theorem fact_loss : forall i G sigma K s sc env ret p,
  checking i -> owed i -> led i G (sigma,Running (evaluated sc env from_row ret) K s) ->
  source_binding env "fact" p ->
  (forall a v, PF.supplied_by (memory s) env from_row a v -> ~ argument_slot i a) ->
  argument_slot i p -> unboxed (memory s) (NativeCxxValue.member p F_evidence).
Proof.
  intros * Check Ow Run Bind Outside Slot.
  unfold evaluated, from_row in Run. cbn [Source.eval] in Run.
  assert (At : Source.variable_named kernel_names kernel_global kernel_tables sc env "fact"
      = Lib.done (RLoc p)).
  { unfold Source.variable_named. destruct Bind as (t & [B|B]); now rewrite B. }
  rewrite At in Run.
  cbn [Source.field_access Lib.sequel Lib.done Source.dereference Lib.read Lib.load] in Run.
  destruct (read_next _ _ _ _ _ _ _ Check Ow Run) as (w & Get & _).
  exists w. split; [exact Get|]. intros u ->.
  exact (Outside p u (PF.InFact _ _ _ _ Bind Get) Slot).
Qed.

(* The two branches are observations at a particular command. In
   particular, the second is about that activation's own pointer cell. *)
Definition damaged i G sigma sc env e ret K s :=
  let point := (G,(sigma,Running (evaluated sc env e ret) K s)) in
  match e with
  | EUn UDeref (EMember (EId "fact" []) "evidence") =>
      exists p, source_binding env "fact" p /\
        (argument_slot i p -> unboxed (memory s) (NativeCxxValue.member p F_evidence))
  | EUn UDeref (EArrow (EId x []) f) =>
      exists q, source_binding env x q /\ forall a k origin, q = at_cell a ->
        allocation i point a (VPtr origin) k ->
        overwritten i point a (VPtr origin) k \/
        exists p g, origin = Some p /\ intern kernel_names f = Some g /\
          fetch (memory s) (at_cell a) = Some (VPtr (Some p)) /\
          (argument_slot i p -> unboxed (memory s) (NativeCxxValue.member p g))
  | _ => False
  end.

Lemma damage_at : forall i G sigma sc env e ret K s, checking i -> owed i ->
  led i G (sigma,Running (evaluated sc env e ret) K s) ->
  source_named env e -> PF.fifth_form 321 sc e = true ->
  (forall p v, PF.supplied_by (memory s) env e p v -> ~ argument_slot i p) ->
  damaged i G sigma sc env e ret K s.
Proof.
  intros * Check Ow Run Names Form Outside.
  unfold source_named in Names.
  repeat lazymatch type of Names with
  | (match ?t with _ => _ end) => destruct t; try contradiction
  end.
  - unfold PF.fifth_form in Form.
    repeat lazymatch type of Form with
    | (match ?t with _ => _ end) = _ => destruct t; try discriminate Form
    end.
    destruct Names as [p Bind]. exists p. split; [exact Bind|].
    exact (fact_loss _ _ _ _ _ _ _ _ _ Check Ow Run Bind Outside).
  - destruct Names as [q Bind]. exists q. split; [exact Bind|].
    intros a k origin -> Born. exact (rule_loss _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Form Bind Born Outside).
Qed.

Theorem reserve_damage : forall i G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists q h v H tau sc env e ret J t after,
    let target := (G,(sigma,Running (Load (NativeCxxValue.member q F_facts) h) K s)) in
    let x := Running (evaluated sc env e ret) J t in
    led i G (snd target) /\ fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ h v = Invoke 95 [RLoc p;RVal (VSize m)] k /\
    led i H (tau,x) /\ advances i (H,(tau,x)) after /\ follows i after target /\
    PF.fifth_form 321 sc e = true /\ damaged i H tau sc env e ret J t.
Proof.
  intros * Check Ow Bad.
  destruct (Op.reserve_recursive _ _ _ _ _ _ _ _ Check Ow Bad)
    as (proof & q & v & h & sc & env & e & J & t & ret & Le & Read & Size & Call & _ & _ &
      Names & Form & (H & tau & after & Run & Edge & Path) & Out).
  exists q,h,v,H,tau,sc,env,e,ret,J,t,after.
  refine (conj Le (conj Read (conj Size (conj Call (conj Run (conj Edge
    (conj Path (conj Form _)))))))).
  exact (damage_at _ _ _ _ _ _ _ _ _ Check Ow Run Names Form
    (fun a w Has => proj2 (proj2 (Out a w Has)))).
Qed.
