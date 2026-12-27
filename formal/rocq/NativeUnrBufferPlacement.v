(* Split a reachable prefix at the installation of public arguments.
   Before this point the store only grows. Afterwards the exact installed
   store is an earlier state on this execution, including on an unwind. *)
From Stdlib Require Import List Arith Bool ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferDefinitions NativeUnrBufferUnwind
  NativeUnrBufferCountOrigin NativeUnrBufferOrigins.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Inductive installation_path (target : state) (ready : command -> list frame -> Prop) : config -> Prop :=
| InPlace c K : ready c K -> installation_path target ready (Running c K target)
| Ahead x e y :
    (forall E pick, NativeUnrMachine.step E enter open pick x = Some (e,y)) ->
    installs x y -> installation_path target ready y -> installation_path target ready x.

Definition placing target := installation_path target (fun _ _ => True).

Lemma placing_extends : forall t x, placing t x -> forall s, O.store_of x = Some s ->
  extends (memory s) (memory t).
Proof.
  intros t x Before. induction Before as [c K _|x e y Step Ext _ Later].
  - intros s Here. injection Here as <-. apply extends_refl.
  - destruct x as [c K u| |], y as [d J v| |]; try contradiction Ext.
    intros s Here. injection Here as <-. exact (extends_trans _ _ _ Ext (Later v eq_refl)).
Qed.

Lemma checking_installation : forall i (ready : command -> list frame -> Prop),
  checking i -> owed i ->
  (forall x y z u k K, retiring k K -> ready (bound_body x y z u k) K) ->
  installation_path (placed i) ready (launched i (symbol i)).
Proof.
  intros i pre Check Ow Start. pose proof (checking_ready _ Check Ow) as Ready.
  destruct i as [c im|x|c im|x]; try contradiction.
  - destruct Ready as (B & A & C & D & L & _).
    refine (installed_body (installation_path _ pre) _ _ _ _ _ _ _ _ _ _ B A C D L _).
    + intros. eapply Ahead; eassumption.
    + intros. apply InPlace. apply Start. assumption.
  - destruct Ready as [(B & A & C & D & L & _) _].
    refine (installed_body (installation_path _ pre) _ _ _ _ _ _ _ _ _ _ B A C D L _).
    + intros. eapply Ahead; eassumption.
    + intros. apply InPlace. apply Start. assumption.
Qed.

Theorem checking_places : forall i, checking i -> owed i ->
  placing (placed i) (launched i (symbol i)).
Proof. intros. apply checking_installation; auto. Qed.

Definition past_placement i target :=
  exists H sigma c K,
    let start := (H,(sigma,Running c K (placed i))) in
    led i H (snd start) /\ follows i start target.

Lemma placement_edge : forall i G sigma x a e d,
  led i G (sigma,x) -> stepping i a (sigma,x) = Some (e,d) ->
  placing (placed i) x \/ past_placement i (G,(sigma,x)) ->
  placing (placed i) (snd d) \/ past_placement i (ghosted G x,d).
Proof.
  intros * Run Step Before.
  assert (Go : advances i (G,(sigma,x)) (ghosted G x,d)).
  { split; [reflexivity|now exists a,e]. }
  destruct Before as [Early|(H & tau & c & K & Start & Path)].
  - inversion Early as [c K _ Eq|u f v Force Init Next Eq]; subst.
    + right. exists G,sigma,c,K. exact (conj Run (rt_step _ _ _ _ Go)).
    + left. unfold stepping,pace in Step. cbn [snd] in Step.
      rewrite Force in Step. injection Step as _ <-. exact Next.
  - right. exists H,tau,c,K. exact (conj Start
      (rt_trans _ _ _ _ _ Path (rt_step _ _ _ _ Go))).
Qed.

Lemma installation_cut : forall i G d, checking i -> owed i -> led i G d ->
  placing (placed i) (snd d) \/ past_placement i (G,d).
Proof.
  intros * Check Ow Run. induction Run as [sigma|G [sigma x] a e d Run IH Step].
  - left. exact (checking_places i Check Ow).
  - exact (placement_edge _ _ _ _ _ _ _ Run Step IH).
Qed.

Theorem placement_cut : forall i G d, checking i -> owed i -> led i G d ->
  (forall s, O.store_of (snd d) = Some s -> extends (memory s) (memory (placed i))) \/
  past_placement i (G,d).
Proof.
  intros * Check Ow Run.
  destruct (installation_cut _ _ _ Check Ow Run) as [Early|Past].
  - left. exact (placing_extends _ _ Early).
  - now right.
Qed.
