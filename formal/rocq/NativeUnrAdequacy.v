(* That the starts of the host leave no caller out. A program that begins with
   nothing and does to its objects whatever C++ lets it do, calls of the two
   functions included, only ever holds Contexts made as NativeUnrHost says, so
   each call it makes within the contract is a start. The ghosts of a start, an
   image of the memory and a logical context, exist for every such call. And a
   run in which orders, answers and picks are chosen on the way is one from a
   start, so that every order of a group that is picked is taken on the path of
   some start (every_order_taken). A call such a program makes is run with any
   picks (NativeUnrCalls.ending); it ends as the run of every start of it does
   (ends_once, ends_alike). *)
From Stdlib Require Import List ZArith Bool Arith Lia Permutation.
From CppL Require NativeCxxOperands NativeUnrLibrary NativeUnrOrder.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelEncoding NativeKernelRepresentation NativeKernelImageStorage NativeKernelPublicStack
  NativeKernelArgumentOwners NativeKernelCallerLifetime NativeKernelArgumentImage NativeKernelSourceDispatch NativeSourceOctets
  KernelEntry NativeObligations NativeKernelAdmittedContexts NativeKernelOpenRefusal NativeKernelOpenDefinitionRefusal
  NativeKernelOpenCaller NativeUnrProgress NativeUnrMachine NativeUnrOutcomes NativeUnrCheck NativeUnrGap NativeUnrCompose
  NativeUnrKernel NativeUnrHistory NativeUnrScope NativeUnrHost NativeUnrCalls NativeUnrContexts NativeUnrClosed NativeUnrChoices.
Import ListNotations.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* Where a program can get to.                                               *)

Definition held (s : state) (v : value) : Prop := exists p, fetch (memory s) p = Some v.
(* Between two calls a program does to its store what it likes. A Context in it
   afterwards is one it had before, copied or moved, or a default one. The one
   it passes to a call may be a temporary, so no longer in the store. *)
Inductive reached : state -> Prop :=
| Nothing_yet : reached (State [] 0)
| Acts s t : reached s -> (forall ds token, held t (enc_context ds token) -> had (enc_context ds token)) -> reached t
| Calls i es o t : reached (store_at i) -> owed i -> had (context_given i) ->
    ending i es o -> final_store o = Some t -> reached t
with had : value -> Prop :=
| Constructed : had (enc_context [] None)
| Once_held s v : reached s -> held s v -> had v.
Scheme reached_had := Induction for reached Sort Prop with had_reached := Induction for had Sort Prop.
Combined Scheme reached_and_had from reached_had, had_reached.

(* A call has one ending, whatever is picked on the way: every run of it ends
   as NativeUnrCalls says all of them do. *)
Lemma ends_once : forall i P o es p, ends i P o -> ending i es p -> p = o /\ P es.
Proof. intros i P o es p L R. exact (leads_ends _ _ _ _ _ _ L _ _ R). Qed.
Lemma context_there : forall x owners im, definition_image x owners im ->
  fetch (memory (store_before x)) (context_place x) = Some (context_before x).
Proof. intros x owners im (_ & Context & _). exact (borrow_fetch _ _ _ _ Context). Qed.
(* What a call within the contract is given is what the refinement needs. *)
Lemma made_inputs : forall i, owed i -> made captured (context_given i) -> inputs i.
Proof.
  intros i O M. pose proof (owed_physical i O) as Raw.
  destruct i as [c im|x|c im|x]; cbn [context_given] in M; pose proof (made_history _ M _ _ eq_refl) as Past;
    apply (from_ancestry source_host entered_from_callers simulated) in Past.
  - exact (conj (proj1 Raw) (conj Past (proj2 Raw))).
  - exact (conj (proj1 Raw) (conj Past (proj2 Raw))).
  - exact (conj (proj1 Raw) (conj (proj1 (proj2 Raw)) (conj Past (proj2 (proj2 Raw))))).
  - exact (conj (proj1 Raw) (conj (proj1 (proj2 Raw)) (conj Past (proj2 (proj2 Raw))))).
Qed.

Theorem contexts_were_made : (forall s, reached s -> forall ds token, held s (enc_context ds token) -> made captured (enc_context ds token)) /\
  (forall v, had v -> forall ds token, v = enc_context ds token -> made captured v).
Proof.
  apply reached_and_had with
    (P := fun s _ => forall ds token, held s (enc_context ds token) -> made captured (enc_context ds token))
    (P0 := fun v _ => forall ds token, v = enc_context ds token -> made captured v).
  - intros ds token [p F]. discriminate F.
  - intros s t _ _ From IH ds token H. exact (IH ds token H ds token eq_refl).
  - intros i es o t _ Before O Had IH R Store ds token [q F]. destruct i as [c im|x|c im|x].
    + destruct (check_ends c im (caller_supplied c im (proj1 O))) as (o' & Ends).
      destruct (ends_once _ _ _ _ _ Ends R) as [<- Good]. cbv beta in Good. apply Before. exists q.
      cbn [store_at]. destruct o as [u r|u e| |]; try contradiction; injection Store as ->; destruct Good as [[Mem _] _];
        rewrite <- Mem; exact F.
    + pose proof (IH _ _ eq_refl) as Given.
      pose proof (represented_from_inputs built_admitted _ (made_inputs (Define x) O Given)) as Ready. cbn [represented] in Ready.
      destruct (define_ends x Ready) as (o' & Ends & Well). destruct (ends_once _ _ _ _ _ Ends R) as [<- _].
      destruct (contexts_after x o t q ds token Well Store F) as [[p Old]|New].
      * apply Before. exists p. exact Old.
      * exact (Defined captured x define_point es o t _ Given O (entries_found (Define x)) R Store New).
    + destruct (check_gap_ends c im (open_caller_supplied c im (proj1 O)) (proj1 (proj2 O))) as (o' & Ends).
      destruct (ends_once _ _ _ _ _ Ends R) as [<- Good]. cbv beta in Good. apply Before. exists q.
      cbn [store_at]. destruct o as [u r|u e| |]; try contradiction; injection Store as ->; destruct Good as [[Mem _] _];
        rewrite <- Mem; exact F.
    + pose proof (IH _ _ eq_refl) as Given.
      destruct (represented_from_inputs built_admitted _ (made_inputs (DefineGap x) O Given)) as [Ready Gap].
      destruct (define_gap_ends x Ready Gap) as (o' & Ends). destruct (ends_once _ _ _ _ _ Ends R) as [<- [[Refused _] _]].
      apply Before. exists q. exact (contexts_after_gap x o t q ds token Refused Store F).
  - intros ds token _. constructor.
  - intros s v _ IH H ds token E. subst v. exact (IH ds token H).
Qed.

(* Every call within the contract that a program can make is a start, with
   whatever picks. *)
Theorem reached_calls_begin : forall i sigma, owed i -> had (context_given i) ->
  start source_host source_octets (symbol i) (before_call i sigma).
Proof.
  intros i sigma O H. apply may_begin; [exact O|]. destruct i as [c im|x|c im|x]; exact (proj2 contexts_were_made _ H _ _ eq_refl).
Qed.
(* The picks decide no ending. What a run of a call within the contract has
   ended in, with whatever picks, the path of each of its starts ends in. *)
Theorem ends_alike : forall i es o, owed i -> made captured (context_given i) -> ending i es o ->
  forall sigma, exists fs, NativeUnrTarget.path source_host (before_call i sigma) (Action Control :: fs)
    (At captured (NativeUnrTarget.environment i) sigma (length fs) (Stopped o)).
Proof.
  intros i es o O M R sigma.
  assert (L : exists P p, ends i P p).
  { pose proof (represented_from_inputs built_admitted i (made_inputs i O M)) as Ready. destruct i as [c im|x|c im|x].
    - destruct (check_ends c im (caller_supplied c im (proj1 O))) as (p & Ends). now exists (fun es => check_facts c es p), p.
    - destruct (define_ends x Ready) as (p & Ends & _). now exists (fun es => boundary (Define x) es p), p.
    - destruct (check_gap_ends c im (open_caller_supplied c im (proj1 O)) (proj1 (proj2 O))) as (p & Ends).
      now exists (fun es => gap_facts c es p), p.
    - destruct (define_gap_ends x (proj1 Ready) (proj2 Ready)) as (p & Ends). now exists (fun es => boundary (DefineGap x) es p), p. }
  destruct L as (P & p & Ends). destruct (ends_once _ _ _ _ _ Ends R) as [-> _].
  destruct (leads_drawn _ _ _ _ _ _ Ends sigma 0) as (fs & D & _). exists fs. exact (whole_path _ _ _ _ D).
Qed.
(* A Context passed as an object the program has needs no premise of its own. *)
Lemma given_in_store : forall x, reached (store_before x) -> owed (Define x) -> had (context_given (Define x)).
Proof. intros x R (_ & _ & owners & im & Image). exact (Once_held _ _ R (ex_intro _ _ (context_there _ _ _ Image))). Qed.

(* ------------------------------------------------------------------------ *)
(* The ghosts of a start.                                                    *)

Definition read_under (C : Linear.context) (c : call) : call :=
  Call (machine c) (low_byte_first c) (depth c) (before c) (definitions c) (revision c) C (goal c) (evidence c) (limits c)
    (context_argument c) (goal_argument c) (evidence_argument c) (limits_argument c).
Theorem every_check_begins : forall c, live (before c) -> backed c (stack_objects c (before c)) ->
  had (enc_context (definitions c) (revision c)) ->
  exists C im, context_of (definitions c) C /\
    forall sigma, start source_host source_octets entry_point (before_call (Check (read_under C c) im) sigma).
Proof.
  intros c L B H. destruct (proj2 (caller_complete c) (conj L B)) as [im Image].
  pose proof (proj2 contexts_were_made _ H _ _ eq_refl) as Made. pose proof (made_history _ Made _ _ eq_refl) as Past.
  apply (from_ancestry source_host entered_from_callers simulated), built_admitted, admitted_context_exists in Past as [C Of].
  exists C, im. split; [exact Of|]. intros sigma. exact (may_begin (Check (read_under C c) im) sigma (conj Image Of) Made).
Qed.
Theorem every_define_begins : forall x owners, below (next (store_before x)) (memory (store_before x)) ->
  native (host x) (host_low_byte_first x) kernel_underlying owners ->
  exposes (memory (store_before x)) owners (RLoc (context_place x)) (context_before x) ->
  exposes (memory (store_before x)) owners (definition_argument x) (given_definition x) ->
  (forall p, definition_argument x = RMove p -> root p = context_cell x ->
    forall rest, NativeCxxValue.path p <> context_path x ++ rest) ->
  had (context_before x) -> forall sigma, start source_host source_octets define_point (before_call (Define x) sigma).
Proof.
  intros x owners B N Context Given Out H sigma. apply image_exact in N as [im Image].
  apply (reached_calls_begin (Define x)); [|exact H]. split; [exact B|]. split; [exact Out|].
  exists owners, im. exact (conj Image (conj Context Given)).
Qed.
(* The same of all objects of the declared types, with a gap or whole
   (NativeUnrClosed.every_object_enters): what such a program hands to one of
   the two functions is what a start has. *)
Theorem every_object_begins :
  (forall c, live (open_before c) -> open_slots c (memory (open_before c)) = true ->
    native (open_machine c) (open_low_byte_first c) kernel_underlying (owners_of (memory (open_before c)) (open_arguments c)) ->
    had (enc_context (open_definitions c) (open_revision c)) -> forall sigma, exists i,
    start source_host source_octets entry_point (before_call i sigma) /\ arguments i = open_arguments c /\
      store_at i = open_before c /\ NativeUnrTarget.environment i = open_machine c) /\
  (forall x owners, below (next (open_store x)) (memory (open_store x)) ->
    native (open_host x) (open_host_low_byte_first x) kernel_underlying owners ->
    exposes (memory (open_store x)) owners (RLoc (open_context_place x)) (open_context_before x) ->
    exposes (memory (open_store x)) owners (open_definition_argument x) (enc_any_definition (open_given x)) ->
    (forall p, open_definition_argument x = RMove p -> root p = open_context_cell x ->
      forall rest, NativeCxxValue.path p <> open_context_path x ++ rest) ->
    had (open_context_before x) -> forall sigma, exists i,
    start source_host source_octets define_point (before_call i sigma) /\ arguments i = open_define_arguments x /\
      store_at i = open_store x /\ NativeUnrTarget.environment i = open_host x).
Proof.
  split.
  - intros c L S N H sigma. destruct (proj2 (open_caller_complete c) (conj L (conj S N))) as [im Image].
    pose proof (proj2 contexts_were_made _ H _ _ eq_refl) as Made. pose proof (made_history _ Made _ _ eq_refl) as Past.
    apply (from_ancestry source_host entered_from_callers simulated), built_admitted, admitted_context_exists in Past as [C Of].
    destruct c as [E low dep s ds rev C0 P e lim a b d f].
    exact (proj1 every_object_enters (OpenCall E low dep s ds rev C P e lim a b d f) im sigma Image Of Made).
  - intros x owners B N Context Given Out H sigma. apply image_exact in N as [im Image].
    exact (proj2 every_object_enters x owners im sigma B Out (conj Image (conj Context Given))
      (proj2 contexts_were_made _ H _ _ eq_refl)).
Qed.

(* ------------------------------------------------------------------------ *)
(* Orders, answers and picks chosen on the way.                              *)

Definition answered (t : nat -> nat) (r : nat -> nat -> request -> bool) (i : invocation) : invocation :=
  match i with
  | Check c im => Check (Call (answering (machine c) t r) (low_byte_first c) (depth c) (before c) (definitions c) (revision c)
      (model_context c) (goal c) (evidence c) (limits c) (context_argument c) (goal_argument c) (evidence_argument c)
      (limits_argument c)) im
  | Define x => Define (Extension (answering (host x) t r) (host_low_byte_first x) (host_depth x) (store_before x) (context_cell x)
      (context_path x) (context_definitions x) (context_revision x) (given_id x) (given_name x) (given_parameters x)
      (given_result x) (given_body x) (definition_argument x))
  | CheckGap c im => CheckGap (OpenCall (answering (open_machine c) t r) (open_low_byte_first c) (open_depth c) (open_before c)
      (open_definitions c) (open_revision c) (open_model c) (open_goal c) (open_evidence c) (open_limits c) (open_context_argument c)
      (open_goal_argument c) (open_evidence_argument c) (open_limits_argument c)) im
  | DefineGap x => DefineGap (OpenExtension (answering (open_host x) t r) (open_host_low_byte_first x) (open_host_depth x) (open_store x)
      (open_context_cell x) (open_context_path x) (open_held x) (open_held_revision x) (open_given x) (open_definition_argument x))
  end.
Lemma owed_answered : forall t r i, owed i -> owed (answered t r i).
Proof. intros t r [c im|x|c im|x] O; exact O. Qed.

(* A run of a call in which every pick is free is the path of a start of that
   call, on the same platform: some sequence names its picks beforehand. *)
Theorem picked_on_the_way : forall i es z, owed i -> made captured (context_given i) ->
  runs (NativeUnrTarget.environment i) (entered captured) (opened captured) (launched i (symbol i)) es z ->
  exists sigma, start source_host source_octets (symbol i) (before_call i sigma) /\
    NativeUnrTarget.path source_host (before_call i sigma) (Action Control :: es)
      (At captured (NativeUnrTarget.environment i) sigma (length es) z).
Proof.
  intros i es z O M R. destruct (runs_drawn _ _ _ _ _ _ R 0 (fun _ => 0)) as (sigma & _ & D). exists sigma.
  split; [exact (may_begin i sigma O M)|]. econstructor; [split; reflexivity|]. exact (walks captured _ sigma 0 _ _ _ D).
Qed.

(* A run in which the order the platform names, the answer of the allocator
   and the pick are each chosen when the run comes to them is the run of a
   start: of some platform and some sequence of picks. *)
Theorem chosen_on_the_way : forall i es z, owed i -> made captured (context_given i) ->
  freely (NativeUnrTarget.environment i) (entered captured) (opened captured) (launched i (symbol i)) es z ->
  exists t r sigma, let j := answered t r i in
    start source_host source_octets (symbol i) (before_call j sigma) /\
    NativeUnrTarget.path source_host (before_call j sigma) (Action Control :: es)
      (At captured (NativeUnrTarget.environment j) sigma (length es) z) /\
    Forall defined es /\ forall o, z = Stopped o -> post j (Action Control :: es) o.
Proof.
  intros i es z O M F. destruct (free_drawn _ _ _ _ _ _ F 0 (fun _ => 0)) as (t & r & sigma & _ & R). exists t, r, sigma. cbn zeta.
  assert (B : start source_host source_octets (symbol i) (before_call (answered t r i) sigma)).
  { replace (symbol i) with (symbol (answered t r i)) by (destruct i; reflexivity).
    apply may_begin; [exact (owed_answered t r i O)|]. destruct i; exact M. }
  assert (W : NativeUnrTarget.path source_host (before_call (answered t r i) sigma) (Action Control :: es)
                (At captured (NativeUnrTarget.environment (answered t r i)) sigma (length es) z)).
  { econstructor; [split; reflexivity|]. apply (walks captured _ sigma 0). destruct i; exact R. }
  split; [exact B|]. split; [exact W|].
  assert (P : symbol i = entry_point \/ symbol i = define_point) by (destruct i; [left | right | left | right]; reflexivity).
  destruct (proj2 (proj1 kernel_refined _ P) _ B) as (j & Args & _ & _ & _ & Good). injection Args as <-.
  destruct (Good _ _ W) as [Safe Last]. split; [exact (Forall_inv_tail Safe)|].
  intros o ->. exact (proj2 Last).
Qed.

(* Every order of a group that is taken in the order of the pick is taken on
   the path of some start. Where the run of a start has come to the group, the
   start of the same call whose sequence picks that order there, and is the
   same before, comes to the group as that run does and goes on in that order
   (NativeUnrOrder.orders_are_picks, for the host). *)
Theorem every_order_taken : forall i sigma es A (us : list NativeUnrLibrary.operand) (k : list rv -> NativeUnrLibrary.prog A) c K s
  order, owed i -> made captured (context_given i) -> NativeUnrOrder.any_order us = true ->
  Permutation order (NativeCxxOperands.indexed 0 us) ->
  drawn (NativeUnrTarget.environment i) (entered captured) (opened captured) sigma 0 (launched i (symbol i)) es
    (Running (NativeUnrLibrary.operands false us k c) K s) ->
  exists tau, (forall n, n < length es -> tau n = sigma n) /\
    start source_host source_octets (symbol i) (before_call i tau) /\
    NativeUnrTarget.path source_host (before_call i tau) (Action Control :: es ++ [Action Control])
      (At captured (NativeUnrTarget.environment i) tau (S (length es)) (Running (NativeUnrOrder.arrangement us order k c) K s)).
Proof.
  intros i sigma es A us k c K s order O M Any P D.
  destruct (NativeUnrOrder.orders_are_picks A (NativeUnrTarget.environment i) (entered captured) (opened captured) us k c K s order
    Any P) as [pick Step].
  set (tau := fun n => if Nat.eqb n (length es) then pick else sigma n).
  assert (Same : forall n, n < length es -> tau n = sigma n).
  { intros n L. unfold tau. destruct (Nat.eqb_spec n (length es)); [lia | reflexivity]. }
  exists tau. split; [exact Same|]. split; [exact (may_begin i tau O M)|].
  assert (D' : drawn (NativeUnrTarget.environment i) (entered captured) (opened captured) tau 0 (launched i (symbol i))
                 (es ++ [Action Control]) (Running (NativeUnrOrder.arrangement us order k c) K s)).
  { apply drawn_last with (y := Running (NativeUnrLibrary.operands false us k c) K s).
    - apply (drawn_agree _ _ _ _ _ _ _ _ D). intros n L. apply Same. lia.
    - cbn [Nat.add]. unfold tau. rewrite Nat.eqb_refl. exact Step. }
  econstructor; [split; reflexivity|]. pose proof (walks captured _ tau 0 _ _ _ D') as W. cbn [Nat.add] in W.
  rewrite length_app in W. cbn [length] in W. replace (length es + 1) with (S (length es)) in W by lia. exact W.
Qed.
