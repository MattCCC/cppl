(* The refinement theorem for the host of NativeUnrHost, without a premise.
   Given its platform the machine is deterministic, so the one complete run that
   NativeUnrCalls has of a call is the invariant and the length of what is left
   of it the rank. The history of a Context is read off how it was made. *)
From Stdlib Require Import List ZArith Bool Arith Lia Wellfounded.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelEncoding NativeKernelRepresentation NativeKernelImageStorage NativeKernelPublicStack
  NativeKernelArgumentOwners NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations NativeKernelAdmittedContexts
  NativeUnrProgress NativeUnrMachine NativeUnrCheck NativeUnrCompose NativeUnrHistory NativeUnrScope NativeUnrWitness
  NativeUnrHost NativeUnrCalls NativeUnrContexts.
From CppL Require NativeKernelDefinitionWitnesses.
Import ListNotations.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* A machine with one next step.                                             *)

Lemma follows : forall H,
  (forall s e t e' t', transition H s e t -> transition H s e' t' -> e = e' /\ t = t') ->
  (forall s o t, observe_exit H s = Some o -> ~ successor H t s) ->
  forall finish s all u o, NativeUnrTarget.path H s all u -> observe_exit H u = Some o -> Forall defined all -> finish all o ->
  exists inv W smaller rank, well_founded smaller /\ inv [] s /\ local_steps H finish inv W smaller rank.
Proof.
  intros H Once Last finish s all u o Walk Exit Safe Good.
  exists (fun es x => exists rest, all = es ++ rest /\ NativeUnrTarget.path H x rest u), nat, lt, (fun es _ => length all - length es).
  split; [exact lt_wf|]. split; [exists all; exact (conj eq_refl Walk)|]. intros es x (rest & E & Left).
  inversion Left as [y|y t z e tail Move Tail]; subst y rest.
  - subst x. rewrite Exit, app_nil_r in *. subst es. split; [intros t; exact (Last u o t Exit) | exact Good].
  - subst z. destruct (observe_exit H x) as [p|] eqn:Stop; [exfalso; apply (Last x p t Stop); now exists e|].
    split; [exists t, e; exact Move|]. intros e' t' Move'. destruct (Once x e' t' e t Move' Move) as [-> ->].
    split; [rewrite E in Safe; apply Forall_app in Safe as [_ Safe]; exact (Forall_inv Safe)|]. split.
    + exists tail. split; [rewrite <- app_assoc; exact E | exact Tail].
    + rewrite E, !length_app. cbn [length]. lia.
Qed.

Lemma moves_once : forall s e t e' t', transition source_host s e t -> transition source_host s e' t' -> e = e' /\ t = t'.
Proof.
  intros [d f i|d E x] e t e' t'; cbn [transition source_host moves].
  - intros [-> ->] [-> ->]. split; reflexivity.
  - intros (y & S & ->) (y' & S' & ->). rewrite S in S'. injection S' as -> ->. split; reflexivity.
Qed.
Lemma exits_last : forall s o t, observe_exit source_host s = Some o -> ~ successor source_host t s.
Proof.
  intros [d f i|d E [c K s|e K s|p]] o t Exit; try discriminate Exit. intros [e (y & S & _)]. discriminate S.
Qed.
Lemma walks : forall d E x es y, runs E (entered d) (opened d) x es y -> NativeUnrTarget.path source_host (At d E x) es (At d E y).
Proof.
  intros d E x es y R. induction R as [x|x e y es z S _ IH]; [constructor|]. econstructor; [|exact IH].
  cbn [transition source_host moves]. now exists y.
Qed.

(* ------------------------------------------------------------------------ *)
(* The two entries.                                                          *)

Lemma entries_found : forall i, entry captured i = Some (symbol i).
Proof. intros [c im|x]; cbn [entry symbol]; vm_compute; reflexivity. Qed.
Lemma of_the_kernel : forall octets d checker, octets = source_octets -> load_dispatch octets = Some (d, checker) -> d = captured.
Proof. intros octets d checker -> L. rewrite dispatch_exact in L. congruence. Qed.

Definition before_call (i : invocation) : configuration source_host := Entry captured (symbol i) i.
Lemma may_begin : forall i, owed i -> made captured (context_given i) -> start source_host source_octets (symbol i) (before_call i).
Proof. intros i O M. exists captured, entry_point, i. rewrite entries_found. exact (conj dispatch_exact (conj eq_refl (conj O (conj M eq_refl)))). Qed.
Lemma beginnings : forall f s, start source_host source_octets f s ->
  exists i, s = before_call i /\ f = symbol i /\ owed i /\ made captured (context_given i).
Proof.
  intros f s (d & checker & i & L & N & O & M & ->). pose proof (of_the_kernel _ _ _ eq_refl L) as ->.
  rewrite entries_found in N. injection N as <-. exists i. exact (conj eq_refl (conj eq_refl (conj O M))).
Qed.

(* The complete run, seen from before the call. *)
Lemma whole_path : forall i es o, ending i es o ->
  NativeUnrTarget.path source_host (before_call i) (Action Control :: es) (At captured (NativeUnrTarget.environment i) (Stopped o)).
Proof. intros i es o R. econstructor; [split; reflexivity|]. exact (walks _ _ _ _ _ R). Qed.
Lemma whole_defined : forall i es o, ending i es o -> o <> Undefined -> Forall defined (Action Control :: es).
Proof. intros i es o R N. constructor; [exact I|]. apply (runs_defined _ _ _ _ _ _ R). congruence. Qed.

Theorem simulated : native_transition_simulation source_host.
Proof.
  intros i s Begins Args Ready. destruct (beginnings _ _ Begins) as (j & -> & _ & _ & _). injection Args as ->.
  destruct i as [c im|x].
  - destruct (check_ends c im Ready) as (es & o & R & Good).
    refine (follows source_host moves_once exits_last (boundary (Check c im)) _ _ _ o (whole_path _ _ _ R) eq_refl
      (whole_defined _ _ _ R _) _); [intros ->; exact Good|].
    destruct o as [t r|t e| |]; try contradiction; [exact Good|].
    destruct Good as [Store (op & part & ds & Seen & Said)]. split; [exact Store|]. exists op, part, ds. split; [right; exact Seen | exact Said].
  - destruct (define_ends x (represented_from_inputs built_admitted (Define x) Ready)) as (es & o & R & Good & Well).
    refine (follows source_host moves_once exits_last (boundary (Define x)) _ _ _ o (whole_path _ _ _ R) eq_refl
      (whole_defined _ _ _ R _) _); [intros ->; exact Well|].
    destruct Good as [Ran Cause]. split; [exact Ran|]. destruct o as [t r|t e| |]; try exact I.
    destruct Cause as (op & part & ds & Seen & Said). exists op, part, ds. split; [right; exact Seen | exact Said].
Qed.

(* How a Context was made is its history of observed calls. *)
Lemma context_unique : forall ds token ds' token', enc_context ds token = enc_context ds' token' -> ds = ds' /\ token = token'.
Proof.
  intros ds token ds' token' E. split; [exact (context_definitions_unique _ _ _ _ E)|].
  assert (T : VShared token = VShared token') by (unfold enc_context in E; congruence). now injection T.
Qed.
Lemma made_history : forall v, made captured v -> forall ds token, v = enc_context ds token -> ancestry source_host ds token.
Proof.
  intros v M. induction M as [|x f es o t v M IH O N R Store Read]; intros ds token E.
  - destruct (context_unique _ _ _ _ E) as [<- <-]. constructor.
  - pose proof (entries_found (Define x)) as F. cbn [entry symbol] in F. rewrite F in N. injection N as <-. subst v.
    exact (After source_host x (before_call (Define x)) _ _ o t ds token (IH _ _ eq_refl)
      (may_begin (Define x) O M) eq_refl (whole_path (Define x) es o R) eq_refl Store Read).
Qed.

(* A caller that owes no more than C++ asks has what the refinement needs. *)
Lemma owed_physical : forall i, owed i -> physical i.
Proof.
  intros [c im|x] O; [exact O|]. destruct O as (B & Out & owners & im & Image). split; [exact B|].
  split; [|now exists owners, im]. intros p E. destruct Image as (Stored & Context & Given).
  apply moved_apart; [exact (borrow_fetch _ _ _ _ Context) | | exact (Out p E)].
  unfold exposes in Given. rewrite E in Given. exact (borrow_fetch _ _ _ _ Given).
Qed.

(* A caller of check with a goal it proves by reflexivity, and one of define
   with a definition of the constant five. *)
Lemma check_begins : exists s, start source_host source_octets entry_point s.
Proof.
  destruct sample_input as [im (Image & _ & Tables)]. exists (before_call (Check sample im)).
  exact (may_begin (Check sample im) (conj Image Tables) (Empty captured)).
Qed.
Definition offer : extension := NativeKernelDefinitionWitnesses.offer_five plain_platform.
Lemma offer_image : exists owners im, definition_image offer owners im.
Proof.
  set (owners := [context_before offer; given_definition offer]). exists owners.
  assert (N : native (host offer) (host_low_byte_first offer) kernel_underlying owners)
    by (apply laid_out_native; vm_compute; reflexivity).
  apply image_exact in N as [im R]. exists im. split; [exact R|]. split.
  - exists (Cell 0 (context_before offer)), [], [], (context_before offer). repeat split. left. reflexivity.
  - split; [reflexivity | right; left; reflexivity].
Qed.
Lemma offer_owed : owed (Define offer).
Proof.
  split; [exact NativeKernelDefinitionWitnesses.start_below|]. split; [intros p E; discriminate E | exact offer_image].
Qed.
Lemma define_begins : exists s, start source_host source_octets define_point s.
Proof. exists (before_call (Define offer)). exact (may_begin (Define offer) offer_owed (Empty captured)). Qed.

Theorem entered_from_callers : native_entry_contract source_host.
Proof.
  intros f Public. split; [destruct Public as [->| ->]; [exact check_begins | exact define_begins]|].
  intros s Begins. destruct (beginnings _ _ Begins) as (i & -> & -> & O & M). exists i.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact (owed_physical i O)|].
  destruct i as [c im|x]; exact (made_history _ M _ _ eq_refl).
Qed.

Theorem host_simulated : native_host_simulation source_host.
Proof. exact (images_and_steps source_host entered_from_callers simulated). Qed.

(* The kernel's own text, run from its bytes on every platform and from every
   state a caller may enter it in, refines the checker of the model. *)
Theorem kernel_refined : m7 source_host.
Proof. exact (m7_from_local_rules source_host entered_from_callers simulated). Qed.
