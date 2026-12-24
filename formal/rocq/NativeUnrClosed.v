(* The refinement theorem for the host of NativeUnrHost, without a premise.
   Given its platform and the picks of its start the machine is deterministic,
   so the one complete run of a start is the invariant and the length of what
   is left of it the rank. NativeUnrCalls has it of every run of a call that it
   ends as the boundary asks, whatever is picked: so of the run of every start.
   The history of a Context is read off how it was made. *)
From Stdlib Require Import List ZArith Bool Arith Lia Wellfounded.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelEncoding NativeKernelRepresentation NativeKernelImageStorage NativeKernelPublicStack
  NativeKernelArgumentOwners NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations NativeKernelAdmittedContexts
  NativeKernelOpenObjects NativeKernelOpenRefusal NativeKernelOpenDefinitionRefusal NativeKernelOpenCaller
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
  intros [d f i sigma|d E sigma n x] e t e' t'; cbn [transition source_host moves].
  - intros [-> ->] [-> ->]. split; reflexivity.
  - intros (y & Mv & ->) (y' & Mv' & ->). rewrite Mv in Mv'. injection Mv' as -> ->. split; reflexivity.
Qed.
Lemma exits_last : forall s o t, observe_exit source_host s = Some o -> ~ successor source_host t s.
Proof.
  intros [d f i sigma|d E sigma n [c K s|e K s|p]] o t Exit; try discriminate Exit. intros [e (y & Mv & _)]. discriminate Mv.
Qed.
(* The run of the machine with the picks of sigma is the path of the host. *)
Lemma walks : forall d E sigma n x es y, drawn E (entered d) (opened d) sigma n x es y ->
  NativeUnrTarget.path source_host (At d E sigma n x) es (At d E sigma (n + length es) y).
Proof.
  intros d E sigma n x es y R. induction R as [n x|n x e y es z Mv _ IH]; cbn [length].
  - rewrite Nat.add_0_r. constructor.
  - econstructor; [|replace (n + S (length es)) with (S n + length es) by lia; exact IH].
    cbn [transition source_host moves]. now exists y.
Qed.

(* ------------------------------------------------------------------------ *)
(* The two entries.                                                          *)

Lemma entries_found : forall i, entry captured i = Some (symbol i).
Proof. intros [c im|x|c im|x]; cbn [entry symbol]; vm_compute; reflexivity. Qed.
Lemma of_the_kernel : forall octets d checker, octets = source_octets -> load_dispatch octets = Some (d, checker) -> d = captured.
Proof. intros octets d checker -> L. rewrite dispatch_exact in L. congruence. Qed.

Definition before_call (i : invocation) (sigma : nat -> nat) : configuration source_host := Entry captured (symbol i) i sigma.
Lemma may_begin : forall i sigma, owed i -> made captured (context_given i) ->
  start source_host source_octets (symbol i) (before_call i sigma).
Proof.
  intros i sigma O M. exists captured, entry_point, i, sigma. rewrite entries_found.
  exact (conj dispatch_exact (conj eq_refl (conj O (conj M eq_refl)))).
Qed.
Lemma beginnings : forall f s, start source_host source_octets f s ->
  exists i sigma, s = before_call i sigma /\ f = symbol i /\ owed i /\ made captured (context_given i).
Proof.
  intros f s (d & checker & i & sigma & L & N & O & M & ->). pose proof (of_the_kernel _ _ _ eq_refl L) as ->.
  rewrite entries_found in N. injection N as <-. exists i, sigma. exact (conj eq_refl (conj eq_refl (conj O M))).
Qed.

(* Whatever a caller hands over is what some start has: any object of the
   declared types for the goal, the evidence and the Definition, whole or with
   a gap in it, passed in any of the ways there are, on the store of the
   caller, on its platform and with every sequence of picks. The store and the
   arguments lie in memory, and the Context is one that was made. *)
Theorem every_object_enters :
  (forall c im sigma, open_caller c im (open_before c) = true -> context_of (open_definitions c) (open_model c) ->
    made captured (enc_context (open_definitions c) (open_revision c)) -> exists i,
    start source_host source_octets entry_point (before_call i sigma) /\ arguments i = open_arguments c /\
      store_at i = open_before c /\ NativeUnrTarget.environment i = open_machine c) /\
  (forall x owners im sigma, below (next (open_store x)) (memory (open_store x)) ->
    (forall p, open_definition_argument x = RMove p -> root p = open_context_cell x ->
      forall rest, NativeCxxValue.path p <> open_context_path x ++ rest) ->
    open_definition_image x owners im -> made captured (open_context_before x) -> exists i,
    start source_host source_octets define_point (before_call i sigma) /\ arguments i = open_define_arguments x /\
      store_at i = open_store x /\ NativeUnrTarget.environment i = open_host x).
Proof.
  split.
  - intros c im sigma Image Of Made. destruct (walk_prop (open_goal c)) eqn:P; [destruct (walk_evid (open_evidence c)) eqn:E|].
    + exists (Check (whole_call c) im). rewrite (caller_of_whole c im _ P E) in Image.
      split; [exact (may_begin (Check (whole_call c) im) sigma (conj Image Of) Made)|]. repeat split.
    + exists (CheckGap c im).
      split; [exact (may_begin (CheckGap c im) sigma (conj Image (conj (or_intror E) Of)) Made)|]. repeat split.
    + exists (CheckGap c im).
      split; [exact (may_begin (CheckGap c im) sigma (conj Image (conj (or_introl P) Of)) Made)|]. repeat split.
  - intros x owners im sigma B Out Image Made. destruct (walk_definition (open_given x)) eqn:W.
    + exists (Define (whole_extension x)). apply (proj1 (image_of_whole x owners im W)) in Image.
      split; [|repeat split]. exact (may_begin (Define (whole_extension x)) sigma
        (conj B (conj Out (ex_intro _ owners (ex_intro _ im Image)))) Made).
    + exists (DefineGap x). split; [|repeat split]. exact (may_begin (DefineGap x) sigma
        (conj B (conj W (conj Out (ex_intro _ owners (ex_intro _ im Image))))) Made).
Qed.

(* The complete run of the start with the picks of sigma, seen from before the
   call. *)
Definition drawn_to (i : invocation) (sigma : nat -> nat) (es : list event) (o : outcome state rv) : Prop :=
  drawn (NativeUnrTarget.environment i) (entered captured) (opened captured) sigma 0 (launched i (symbol i)) es (Stopped o).
Lemma whole_path : forall i sigma es o, drawn_to i sigma es o ->
  NativeUnrTarget.path source_host (before_call i sigma) (Action Control :: es)
    (At captured (NativeUnrTarget.environment i) sigma (length es) (Stopped o)).
Proof. intros i sigma es o R. econstructor; [split; reflexivity|]. exact (walks _ _ _ _ _ _ _ R). Qed.
Lemma whole_defined : forall i sigma es o, drawn_to i sigma es o -> o <> Undefined -> Forall defined (Action Control :: es).
Proof.
  intros i sigma es o R N. constructor; [exact I|]. apply (runs_defined _ _ _ _ _ _ (drawn_runs _ _ _ _ _ _ _ _ R)). congruence.
Qed.

(* Every run of a call ends as NativeUnrCalls says, so the one of the start
   does. *)
Theorem simulated : native_transition_simulation source_host.
Proof.
  intros i s Begins Args Ready. destruct (beginnings _ _ Begins) as (j & sigma & -> & _ & _ & _). injection Args as ->.
  destruct i as [c im|x|c im|x].
  - destruct (check_ends c im Ready) as (o & Ends). destruct (leads_drawn _ _ _ _ _ _ Ends sigma 0) as (es & R & Good).
    cbv beta in Good.
    refine (follows source_host moves_once exits_last (boundary (Check c im)) _ _ _ o (whole_path _ _ _ _ R) eq_refl
      (whole_defined _ _ _ _ R _) _); [intros ->; exact Good|].
    destruct o as [t r|t e| |]; try contradiction; [exact Good|].
    destruct Good as [Store (op & part & ds & Seen & Said)]. split; [exact Store|]. exists op, part, ds. split; [right; exact Seen | exact Said].
  - destruct (define_ends x (represented_from_inputs built_admitted (Define x) Ready)) as (o & Ends & Well).
    destruct (leads_drawn _ _ _ _ _ _ Ends sigma 0) as (es & R & Good). cbv beta in Good.
    refine (follows source_host moves_once exits_last (boundary (Define x)) _ _ _ o (whole_path _ _ _ _ R) eq_refl
      (whole_defined _ _ _ _ R _) _); [intros ->; exact Well|].
    destruct Good as [Ran Cause]. split; [exact Ran|]. destruct o as [t r|t e| |]; try exact I.
    destruct Cause as (op & part & ds & Seen & Said). exists op, part, ds. split; [right; exact Seen | exact Said].
  - destruct Ready as [Supplied Gap]. destruct (check_gap_ends c im Supplied Gap) as (o & Ends).
    destruct (leads_drawn _ _ _ _ _ _ Ends sigma 0) as (es & R & Good). cbv beta in Good.
    refine (follows source_host moves_once exits_last (boundary (CheckGap c im)) _ _ _ o (whole_path _ _ _ _ R) eq_refl
      (whole_defined _ _ _ _ R _) _); [intros ->; exact Good|].
    destruct o as [t r|t e| |]; try contradiction; [exact Good|].
    destruct Good as [Store (op & part & ds & Seen & Said)]. split; [exact Store|]. exists op, part, ds. split; [right; exact Seen | exact Said].
  - destruct (represented_from_inputs built_admitted (DefineGap x) Ready) as [Extends Gap].
    destruct (define_gap_ends x Extends Gap) as (o & Ends).
    destruct (leads_drawn _ _ _ _ _ _ Ends sigma 0) as (es & R & Good). cbv beta in Good.
    refine (follows source_host moves_once exits_last (boundary (DefineGap x)) _ _ _ o (whole_path _ _ _ _ R) eq_refl
      (whole_defined _ _ _ _ R _) _); [intros ->; exact (proj2 (proj1 Good))|].
    destruct Good as [Exit Cause]. split; [exact Exit|]. destruct o as [t r|t e| |]; try exact I.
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
  intros v M. induction M as [|x f es o t v M IH O N R Store Read|x f es o t v M IH O N R Store Read]; intros ds token E.
  - destruct (context_unique _ _ _ _ E) as [<- <-]. constructor.
  - pose proof (entries_found (Define x)) as F. cbn [entry symbol] in F. rewrite F in N. injection N as <-. subst v.
    (* The run that made it took some picks: it is the run of their start. *)
    destruct (runs_drawn _ _ _ _ _ _ R 0 (fun _ => 0)) as (sigma & _ & D).
    exact (After source_host x (before_call (Define x) sigma) _ _ o t ds token (IH _ _ eq_refl)
      (may_begin (Define x) sigma O M) eq_refl (whole_path (Define x) sigma es o D) eq_refl Store Read).
  - pose proof (entries_found (DefineGap x)) as F. cbn [entry symbol] in F. rewrite F in N. injection N as <-. subst v.
    destruct (runs_drawn _ _ _ _ _ _ R 0 (fun _ => 0)) as (sigma & _ & D).
    exact (AfterGap source_host x (before_call (DefineGap x) sigma) _ _ o t ds token (IH _ _ eq_refl)
      (may_begin (DefineGap x) sigma O M) eq_refl (whole_path (DefineGap x) sigma es o D) eq_refl Store Read).
Qed.

(* A caller that owes no more than C++ asks has what the refinement needs. *)
Lemma owed_physical : forall i, owed i -> physical i.
Proof.
  intros [c im|x|c im|x] O; [exact O| |exact O|].
  - destruct O as (B & Out & owners & im & Image). split; [exact B|].
    split; [|now exists owners, im]. intros p E. destruct Image as (Stored & Context & Given).
    apply moved_apart; [exact (borrow_fetch _ _ _ _ Context) | | exact (Out p E)].
    unfold exposes in Given. rewrite E in Given. exact (borrow_fetch _ _ _ _ Given).
  - destruct O as (B & Gap & Out & owners & im & Image). split; [exact B|]. split; [exact Gap|].
    split; [|now exists owners, im]. intros p E. destruct Image as (Stored & Context & Given).
    apply gap_moved_apart; [exact (borrow_fetch _ _ _ _ Context) | | exact (Out p E)].
    unfold exposes in Given. rewrite E in Given. exact (borrow_fetch _ _ _ _ Given).
Qed.

(* A caller of check with a goal it proves by reflexivity, and one of define
   with a definition of the constant five. *)
Lemma check_begins : exists s, start source_host source_octets entry_point s.
Proof.
  destruct sample_input as [im (Image & _ & Tables)]. exists (before_call (Check sample im) (fun _ => 0)).
  exact (may_begin (Check sample im) (fun _ => 0) (conj Image Tables) (Empty captured)).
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
Proof.
  exists (before_call (Define offer) (fun _ => 0)). exact (may_begin (Define offer) (fun _ => 0) offer_owed (Empty captured)).
Qed.

Theorem entered_from_callers : native_entry_contract source_host.
Proof.
  intros f Public. split; [destruct Public as [->| ->]; [exact check_begins | exact define_begins]|].
  intros s Begins. destruct (beginnings _ _ Begins) as (i & sigma & -> & -> & O & M). exists i.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact (owed_physical i O)|].
  destruct i as [c im|x|c im|x]; exact (made_history _ M _ _ eq_refl).
Qed.

Theorem host_simulated : native_host_simulation source_host.
Proof. exact (images_and_steps source_host entered_from_callers simulated). Qed.

(* The kernel's own text, run from its bytes on every platform and from every
   state a caller may enter it in, refines the checker of the model. *)
Theorem kernel_refined : m7 source_host.
Proof. exact (m7_from_local_rules source_host entered_from_callers simulated). Qed.
