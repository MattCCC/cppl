(* The definition entry never opens a FrameBuffer member. Its hidden
   stores and counters stay exactly as they were at launch. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrKernelMembers
  NativeUnrBufferMachine NativeUnrBufferJoin NativeUnrBufferDefinitions NativeUnrBufferSource
  NativeUnrBufferReview NativeUnrBufferClosures NativeUnrTablePickedHost NativeUnrTableRouting.
From CppL Require NativeUnrFrameHost NativeUnrFrameAddresses NativeUnrFrameHistory NativeUnrTableSorted
  NativeUnrBufferSteps NativeUnrTableChecking NativeUnrTableClientPath NativeUnrTableClientCalls.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module T := NativeUnrTableSorted.
Module Q := NativeUnrTableRouting.
Module C := NativeUnrTableClientPath.
Local Abbreviation project := NativeUnrFrameAddresses.project.
Local Abbreviation walks := (walk Q.point event Q.stepP).
Local Abbreviation vacant := (fun _ : nat => false).
Local Abbreviation raw p := (snd (snd (p : B.point))).
Local Abbreviation one E := (H.pstep E (NativeUnrHost.entered captured)
  (NativeUnrHost.opened captured) (kernel_buffer E) join (member E)).

Definition empty p :=
  match p with
  | H.PRunning _ _ own h | H.PUnwound _ _ own h => own = vacant /\ h = H.bare (client h)
  | H.PInside _ _ => False
  | H.PStopped _ => True
  end.

Local Lemma unchanged : forall h g, h = H.bare (client h) -> C.keeps_hidden vacant h g ->
  g = H.bare (client g).
Proof.
  intros [s a b n m] [t c d l k] Eq [Autos [Blocks [Op [Asked _]]]].
  cbn [H.bare client autos blocks operation asked] in *. injection Eq as -> -> -> ->.
  now subst c d l k.
Qed.

Local Lemma step : forall E pick h x e q, C.live_client x ->
  H.tidy E vacant h -> h = H.bare (client h) -> NativeUnrBufferSteps.outside_calls vacant x ->
  one E pick (C.replay vacant h x) = Some (e,q) -> empty q.
Proof.
  intros E pick h x e q Alive Tidy Bare Out Move.
  assert (Safe : H.strayb join vacant x = false).
  { destruct x as [c K t| |]; try reflexivity. destruct c; try reflexivity.
    cbn [NativeUnrBufferSteps.outside_calls] in Out. cbn [H.strayb]. now rewrite Out. }
  assert (External : H.outside join (C.replay vacant h x) = true).
  { destruct x as [c K t| |]; [|reflexivity|contradiction]. destruct c; try reflexivity.
    cbn [NativeUnrBufferSteps.outside_calls] in Out. cbn [H.outside C.replay]. now rewrite Out. }
  pose proof (proj2 (NativeUnrBufferSteps.client_cells _ _ _ _ _ _ _ _ _ _ External Move)) as Kind.
  pose proof (C.keeps_checked_step E pick vacant h x e) as Keep.
  destruct q as [cmd K own g|ex K own g| |]; [| |contradiction|exact I].
  - destruct (Keep (Running cmd K (client g)) own g Tidy Out Safe I Move) as [-> Keeps].
    exact (conj eq_refl (unchanged _ _ Bare Keeps)).
  - destruct (Keep (Unwound ex K (client g)) own g Tidy Out Safe I Move) as [-> Keeps].
    exact (conj eq_refl (unchanged _ _ Bare Keeps)).
Qed.

Local Lemma dispatch : forall i G sigma c K t, definition_call i -> owed i ->
  led i G (sigma,Running c K t) -> calls_table c = false /\
    NativeUnrBufferSteps.outside_calls vacant (Running c K t).
Proof.
  intros i G sigma c K t Def Ow Run.
  pose proof (frames_from ClientRegion i Ow (NativeUnrTableChecking.definition_selected i Def)
    NativeUnrTableClientCalls.helper_body G _ Run) as Scope.
  destruct c; try solve [split; [reflexivity|exact I]].
  pose proof (NativeUnrTableClientCalls.local_invoke _ _ _ _ _ Scope) as Client.
  destruct (NativeUnrTableClientCalls.helper_entry _ [] [] Client) as [[Off Row] _].
  cbn [NativeUnrBufferSteps.outside_calls calls_table]. unfold join,table_member. now rewrite Off,Row.
Qed.

Definition stays p :=
  at_table p = false /\ forall e q, B.stepP p = Some (e,q) -> empty (raw q).

Local Lemma direct : forall i p d, definition_call i -> B.observes i p d ->
  empty (raw p) -> stays p.
Proof.
  intros i [E [tau p]] [rho d] Def (Env & Ow & _ & [_ Seen] & Tracked) Bare.
  cbn [snd fst] in Env,Seen,Tracked,Bare. subst E.
  destruct p as [c K own h|ex K own h| |]; [| |contradiction|split; [reflexivity|discriminate]].
  all: destruct Bare as [-> Bare]; inversion Seen; subst d; destruct Tracked as (G & Run & _).
  - destruct (dispatch _ _ _ _ _ _ Def Ow Run) as [Off Call].
    split; [exact Off|]. intros ev q Move.
    unfold B.stepP,B.advance,H.ppace in Move. cbn [fst snd] in Move.
    destruct (one (NativeUnrKernelMembers.allocator (environment i)) (tau 0) (H.PRunning c K vacant h))
      as [[op y]|] eqn:One; [|discriminate].
    injection Move as <- <-.
    exact (step (NativeUnrKernelMembers.allocator (environment i)) (tau 0) h (Running c K (NativeUnrBufferMachine.view kernel_anatomy vacant h)) _ _ I ltac:(assumption) Bare Call One).
  - split; [reflexivity|]. intros ev q Move.
    unfold B.stepP,B.advance,H.ppace in Move. cbn [fst snd] in Move.
    destruct (one (NativeUnrKernelMembers.allocator (environment i)) (tau 0) (H.PUnwound ex K vacant h))
      as [[op y]|] eqn:One; [|discriminate].
    injection Move as <- <-.
    exact (step (NativeUnrKernelMembers.allocator (environment i)) (tau 0) h (Unwound ex K (client h)) _ _ I ltac:(assumption) Bare I One).
Qed.

Local Lemma posted : forall i y d, definition_call i -> Q.observes i y d ->
  empty (raw (project y)) -> stays (project y).
Proof.
  intros i [r [a [|n]]] d Def Obs.
  - exact (direct _ _ _ Def (T.observed_client _ _ _ _ Obs)).
  - destruct Obs as [Obs _]. cbn [snd P.observes] in Obs.
    destruct (snd (A.active a)); try contradiction.
    destruct Obs as [Eq (E & tau & own & h & cmd & K & bits & -> & _)].
    change (empty (raw (A.client_point a)) -> stays (A.client_point a)). rewrite Eq.
    intros [-> Bare]. split; [reflexivity|]. intros e q Move.
    change (Some (Tick,(E,(tau,H.PRunning
      (NativeUnrLibrary.turn_number n (2 * bits + turn E (next (client h)) mod 2) (fun _ => cmd))
      K vacant (ticked h)))) = Some (e,q)) in Move.
    injection Move as <- <-. split; [reflexivity|]. now rewrite Bare.
Qed.

Definition untouched i init :=
  forall es y, walks (Q.initial i init) es y ->
    empty (raw (project y)) /\ stays (project y).

Theorem isolated : forall sym i init pi,
  start T.sorted_table source_octets sym (Calling Q.point i init pi) ->
  definition_call i -> untouched i init.
Proof.
  intros sym i init pi (checker & j & picks & plan & _ & _ & _ & _ & _ & [_ Match] & Same)
    Def es y Run.
  injection Same as <- <- <-.
  assert (Kept : forall x gs z, walks x gs z -> forall fs,
    walks (Q.initial i init) fs x -> empty (raw (project x)) -> empty (raw (project z))).
  { intros x gs z Path. induction Path as [x|[r v] op [t w] gs z Step Tail IH];
      intros fs Prefix Bare; [exact Bare|].
    destruct (Match _ _ Prefix) as (ws & d & View & _).
    destruct (posted _ _ _ Def View Bare) as [Off Next].
    destruct (proj2 (NativeUnrFrameHost.routed _ _ _ _ _ Step
      (proj1 (NativeUnrFrameHost.coherent_run _ _ _ _ Prefix)))) as [[_ Client]|[Bad _]].
    - exact (IH _ (NativeUnrFrameHistory.extend_walk _ _ _ _ _ _ _ Prefix Step) (Next _ _ Client)).
    - change (at_table (A.client_point (fst v)) = false) in Off. congruence. }
  pose proof (Kept _ _ _ Run [] (Stay _ _ _ _) (conj eq_refl eq_refl)) as Bare.
  destruct (Match _ _ Run) as (_ & d & View & _).
  exact (conj Bare (posted _ _ _ Def View Bare)).
Qed.
