(* That the starts of the host leave no caller out. A program that begins with
   nothing and does to its objects whatever C++ lets it do, calls of the two
   functions included, only ever holds Contexts made as NativeUnrHost says, so
   each call it makes within the contract is a start. The ghosts of a start, an
   image of the memory and a logical context, exist for every such call. And a
   run in which orders and answers are chosen on the way is one from a start. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelEncoding NativeKernelRepresentation NativeKernelImageStorage NativeKernelPublicStack
  NativeKernelArgumentOwners NativeKernelCallerLifetime NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeKernelAdmittedContexts NativeUnrProgress NativeUnrMachine NativeUnrOutcomes NativeUnrCheck NativeUnrCompose NativeUnrKernel
  NativeUnrHistory NativeUnrScope NativeUnrHost NativeUnrCalls NativeUnrContexts NativeUnrClosed NativeUnrChoices.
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

(* A call has one ending. *)
Lemma ends_once : forall i es o es' o', ending i es o -> ending i es' o' -> o = o'.
Proof.
  intros i es o es' o' R R'. destruct (runs_split _ _ _ _ _ _ R eq_refl _ _ R') as (rest & _ & Left).
  inversion Left; subst; [reflexivity | discriminate].
Qed.
Lemma context_there : forall x owners im, definition_image x owners im ->
  fetch (memory (store_before x)) (context_place x) = Some (context_before x).
Proof. intros x owners im (_ & Context & _). exact (borrow_fetch _ _ _ _ Context). Qed.

Theorem contexts_were_made : (forall s, reached s -> forall ds token, held s (enc_context ds token) -> made captured (enc_context ds token)) /\
  (forall v, had v -> forall ds token, v = enc_context ds token -> made captured v).
Proof.
  apply reached_and_had with
    (P := fun s _ => forall ds token, held s (enc_context ds token) -> made captured (enc_context ds token))
    (P0 := fun v _ => forall ds token, v = enc_context ds token -> made captured v).
  - intros ds token [p F]. discriminate F.
  - intros s t _ _ From IH ds token H. exact (IH ds token H ds token eq_refl).
  - intros i es o t _ Before O Had IH R Store ds token [q F]. destruct i as [c im|x].
    + destruct (check_ends c im (caller_supplied c im (proj1 O))) as (es' & o' & R' & Good).
      rewrite <- (ends_once _ _ _ _ _ R R') in Good. apply Before. exists q.
      cbn [store_at]. destruct o as [u r|u e| |]; try contradiction; injection Store as ->; destruct Good as [[Mem _] _];
        rewrite <- Mem; exact F.
    + pose proof (IH _ _ eq_refl) as Given. cbn [context_given] in Given.
      pose proof (made_history _ Given _ _ eq_refl) as Past. apply (from_ancestry source_host entered_from_callers simulated) in Past.
      assert (Ready : extendable x).
      { apply (represented_from_inputs built_admitted (Define x)). destruct (owed_physical _ O) as (B & Apart & Image).
        exact (conj B (conj Past (conj Apart Image))). }
      destruct (define_ends x Ready) as (es' & o' & R' & _ & Well). rewrite <- (ends_once _ _ _ _ _ R R') in Well.
      destruct (contexts_after x o t q ds token Well Store F) as [[p Old]|New].
      * apply Before. exists p. exact Old.
      * exact (Defined captured x define_point es o t _ Given O (entries_found (Define x)) R Store New).
  - intros ds token _. constructor.
  - intros s v _ IH H ds token E. subst v. exact (IH ds token H).
Qed.

(* Every call within the contract that a program can make is a start. *)
Theorem reached_calls_begin : forall i, owed i -> had (context_given i) ->
  start source_host source_octets (symbol i) (before_call i).
Proof.
  intros i O H. apply may_begin; [exact O|]. destruct i as [c im|x]; exact (proj2 contexts_were_made _ H _ _ eq_refl).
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
  exists C im, context_of (definitions c) C /\ start source_host source_octets entry_point (before_call (Check (read_under C c) im)).
Proof.
  intros c L B H. destruct (proj2 (caller_complete c) (conj L B)) as [im Image].
  pose proof (proj2 contexts_were_made _ H _ _ eq_refl) as Made. pose proof (made_history _ Made _ _ eq_refl) as Past.
  apply (from_ancestry source_host entered_from_callers simulated), built_admitted, admitted_context_exists in Past as [C Of].
  exists C, im. split; [exact Of|]. exact (may_begin (Check (read_under C c) im) (conj Image Of) Made).
Qed.
Theorem every_define_begins : forall x owners, below (next (store_before x)) (memory (store_before x)) ->
  native (host x) (host_low_byte_first x) kernel_underlying owners ->
  exposes (memory (store_before x)) owners (RLoc (context_place x)) (context_before x) ->
  exposes (memory (store_before x)) owners (definition_argument x) (given_definition x) ->
  (forall p, definition_argument x = RMove p -> root p = context_cell x ->
    forall rest, NativeCxxValue.path p <> context_path x ++ rest) ->
  had (context_before x) -> start source_host source_octets define_point (before_call (Define x)).
Proof.
  intros x owners B N Context Given Out H. apply image_exact in N as [im Image].
  apply (reached_calls_begin (Define x)); [|exact H]. split; [exact B|]. split; [exact Out|].
  exists owners, im. exact (conj Image (conj Context Given)).
Qed.

(* ------------------------------------------------------------------------ *)
(* Orders and answers chosen on the way.                                     *)

Definition answered (t : nat -> nat) (r : nat -> nat -> request -> bool) (i : invocation) : invocation :=
  match i with
  | Check c im => Check (Call (answering (machine c) t r) (low_byte_first c) (depth c) (before c) (definitions c) (revision c)
      (model_context c) (goal c) (evidence c) (limits c) (context_argument c) (goal_argument c) (evidence_argument c)
      (limits_argument c)) im
  | Define x => Define (Extension (answering (host x) t r) (host_low_byte_first x) (host_depth x) (store_before x) (context_cell x)
      (context_path x) (context_definitions x) (context_revision x) (given_id x) (given_name x) (given_parameters x)
      (given_result x) (given_body x) (definition_argument x))
  end.
Lemma owed_answered : forall t r i, owed i -> owed (answered t r i).
Proof. intros t r [c im|x] O; exact O. Qed.

Theorem chosen_on_the_way : forall i es z, owed i -> made captured (context_given i) ->
  freely (NativeUnrTarget.environment i) (entered captured) (opened captured) (launched i (symbol i)) es z ->
  exists t r, let j := answered t r i in
    start source_host source_octets (symbol i) (before_call j) /\
    NativeUnrTarget.path source_host (before_call j) (Action Control :: es) (At captured (NativeUnrTarget.environment j) z) /\
    Forall defined es /\ forall o, z = Stopped o -> post j (Action Control :: es) o.
Proof.
  intros i es z O M F. destruct (free_covered _ _ _ _ _ _ F) as (t & r & R). exists t, r. cbn zeta.
  assert (B : start source_host source_octets (symbol i) (before_call (answered t r i))).
  { replace (symbol i) with (symbol (answered t r i)) by (destruct i; reflexivity).
    apply may_begin; [exact (owed_answered t r i O)|]. destruct i; exact M. }
  assert (W : NativeUnrTarget.path source_host (before_call (answered t r i)) (Action Control :: es)
                (At captured (NativeUnrTarget.environment (answered t r i)) z)).
  { econstructor; [split; reflexivity|]. apply walks. destruct i; exact R. }
  split; [exact B|]. split; [exact W|].
  assert (P : symbol i = entry_point \/ symbol i = define_point) by (destruct i; [left | right]; reflexivity).
  destruct (proj2 (proj1 kernel_refined _ P) _ B) as (j & Args & _ & _ & _ & Good). injection Args as <-.
  destruct (Good _ _ W) as [Safe Last]. split; [exact (Forall_inv_tail Safe)|].
  intros o ->. exact (proj2 Last).
Qed.
