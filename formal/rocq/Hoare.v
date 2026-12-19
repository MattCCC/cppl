(* Partial correctness for relational commands (FOUNDATIONS 57-68, Annex D).
   Primitive steps represent resolved operations including their effects.
   Divergence has no final state. A failed side condition has a fault outcome
   even if the operation has no other successor. This is a semantic model,
   independent of the C++ implementation of path generation.
   SPEC: CONTRACT-001 CONTRACT-002 CONTRACT-009 VERIFIED-007 VERIFIED-008
   VERIFIED-009 VERIFIED-011 CORRECT-002 LOOP-002 JUDGMENT-007 EXCEPT-001. *)
From Stdlib Require Import List Bool.
From CppL Require Import Syntax Semantics Typing Linear ProofJudgments.
Import ListNotations.

Section Commands.
Context {State Result : Type}.
Inductive flow : Type :=
| Next | Continue | Break | Return (value : Result) | Throw | Fault.

Definition assertion := State -> Prop.
Definition post := flow -> State -> Prop.
Definition effect := State -> flow -> State -> Prop.
Definition guard := State -> option bool.
Inductive command : Type :=
| Primitive (enabled : assertion) (step : effect)
| Sequence (first second : command)
| Branch (test : guard) (yes no : command)
| Loop (test : guard) (invariant : assertion) (body : command).

Definition repeats (k : flow) : bool :=
  match k with Next | Continue => true | _ => false end.
Definition leaving (k : flow) := match k with Break => Next | _ => k end.

(* Invariants play no part in execution. A loop consumes its own break and
   continue. Return values and exceptional exits cross sequence boundaries. *)
Inductive runs : command -> effect :=
| Step : forall A op s k t, op s k t -> runs (Primitive A op) s k t
| Disabled : forall A op s, ~ A s -> runs (Primitive A op) s Fault s
| SeqNext : forall a b s t k u, runs a s Next t -> runs b t k u ->
    runs (Sequence a b) s k u
| SeqExit : forall a b s k t, k <> Next -> runs a s k t ->
    runs (Sequence a b) s k t
| Test : forall g a b s k t (choice : bool), g s = Some choice ->
    runs (if choice then a else b) s k t -> runs (Branch g a b) s k t
| BadTest : forall g a b s, g s = None -> runs (Branch g a b) s Fault s
| LoopExit : forall g I b s, g s = Some false -> runs (Loop g I b) s Next s
| LoopFault : forall g I b s, g s = None -> runs (Loop g I b) s Fault s
| LoopAgain : forall g I b s k t j u, g s = Some true -> runs b s k t ->
    repeats k = true -> runs (Loop g I b) t j u -> runs (Loop g I b) s j u
| LoopLeave : forall g I b s k t, g s = Some true -> runs b s k t ->
    repeats k = false -> runs (Loop g I b) s (leaving k) t.

Definition safe (Q : post) (k : flow) (t : State) := k <> Fault /\ Q k t.
Definition triple (P : assertion) (c : command) (Q : State -> post) :=
  forall entry k t, P entry -> runs c entry k t -> safe (Q entry) k t.

(* Every reachable continuation owes its own obligation. The side conditions
   at a loop head must work for every state satisfying its invariant. *)
Fixpoint requires (c : command) (Q : post) (s : State) : Prop :=
  match c with
  | Primitive A op => A s /\ forall k t, op s k t -> safe Q k t
  | Sequence a b =>
      requires a (fun k t => match k with Next => requires b Q t | _ => Q k t end) s
  | Branch g a b =>
      match g s with Some true => requires a Q s | Some false => requires b Q s | None => False end
  | Loop g inv b =>
      inv s /\ forall t, inv t ->
        match g t with
        | None => False
        | Some false => Q Next t
        | Some true => requires b (fun k u => if repeats k then inv u else Q (leaving k) u) t
        end
  end.

Theorem requires_sound : forall c s k t, runs c s k t ->
  forall Q, requires c Q s -> safe Q k t.
Proof.
  intros c s k t R. induction R; intros Q V; cbn [requires] in V.
  - exact (proj2 V _ _ H).
  - contradiction (H (proj1 V)).
  - apply IHR2. exact (proj2 (IHR1 _ V)).
  - destruct (IHR _ V) as [S P]. split; [exact S |]. destruct k; [contradiction | ..]; exact P.
  - rewrite H in V. apply IHR. now destruct choice.
  - now rewrite H in V.
  - destruct V as [Init Head]. specialize (Head s Init). rewrite H in Head.
    split; [discriminate | exact Head].
  - destruct V as [Init Head]. specialize (Head s Init). now rewrite H in Head.
  - destruct V as [Init Head]. apply IHR2. split; [|exact Head].
    specialize (Head s Init). rewrite H in Head.
    pose proof (proj2 (IHR1 _ Head)) as Back. now rewrite H0 in Back.
  - destruct V as [Init Head]. specialize (Head s Init). rewrite H in Head.
    destruct (IHR _ Head) as [S P]. rewrite H0 in P.
    split; [destruct k; cbn [leaving]; congruence | exact P].
Qed.

Definition verifies (P : assertion) (c : command) (Q : State -> post) :=
  forall s, P s -> requires c (Q s) s.
Theorem verified_triple : forall P c Q, verifies P c Q -> triple P c Q.
Proof. unfold verifies, triple. intros. eapply requires_sound; eauto. Qed.

(* An assertion may be framed only with evidence for stability across the
   actual transition, including exceptional exits. *)
Theorem frame : forall P c Q (F : assertion),
  triple P c Q -> (forall s k t, P s -> F s -> runs c s k t -> F t) ->
  triple (fun s => P s /\ F s) c (fun s k t => Q s k t /\ F t).
Proof.
  intros P c Q F T Stable s k t [Pre Fr] Run. destruct (T s k t Pre Run).
  split; [assumption | split; eauto].
Qed.

Definition assign (write : State -> State) : command :=
  Primitive (fun _ => True) (fun s k t => k = Next /\ t = write s).
Lemma assignment : forall write Q s, requires (assign write) Q s <-> Q Next (write s).
Proof.
  intros. split.
  - intros [_ K]. exact (proj2 (K Next _ (conj eq_refl eq_refl))).
  - intros Post. split; [exact I |]. intros k t [-> ->]. split; [discriminate | exact Post].
Qed.

Definition finish (value : State -> Result) : command :=
  Primitive (fun _ => True) (fun s k t => k = Return (value s) /\ t = s).
Definition exits (normal : State -> Result -> State -> Prop) (exceptional : State -> assertion)
    (s : State) (k : flow) (t : State) :=
  match k with Return r => normal s r t | Throw => exceptional s t | _ => False end.
Theorem return_rule : forall (P : assertion) value (normal : State -> Result -> assertion) exceptional,
  (forall s, P s -> normal s (value s) s) ->
  verifies P (finish value) (exits normal exceptional).
Proof.
  intros P value normal exceptional Post s Pre. split; [exact I |].
  intros k t [-> ->]. split; [discriminate | exact (Post s Pre)].
Qed.

(* Only normal return binds the result. The caller sees the callee's final
   state on either route. Disabled calls cannot be justified by empty runs. *)
Definition resume (save : Result -> State -> State) (k : flow) (t : State) :=
  match k with
  | Return r => (Next, save r t)
  | Throw => (Throw, t)
  | _ => (Fault, t)
  end.
Definition invoke (pre : assertion) (callee : command) (save : Result -> State -> State) :=
  Primitive pre (fun s j u => exists k t, runs callee s k t /\ resume save k t = (j,u)).

Theorem call_rule : forall pre callee normal exceptional save (Q : post) s,
  triple pre callee (exits normal exceptional) ->
  pre s ->
  (forall r t, normal s r t -> Q Next (save r t)) ->
  (forall t, exceptional s t -> Q Throw t) ->
  requires (invoke pre callee save) Q s.
Proof.
  intros pre callee normal exceptional save Q s Correct Entry Normal Raised.
  split; [exact Entry |]. intros j u [k [t [Run Exit]]].
  pose proof (proj2 (Correct s k t Entry Run)) as Post.
  destruct k; cbn [exits] in Post; try contradiction;
    inversion Exit; subst; split; try discriminate; auto.
Qed.
End Commands.

(* Connect the closed checker to the return rule for a pure core term.
   The parameter and returned value have different binders. The result
   is substituted before checking, and interpreted in the extended
   environment afterwards. Runtime definedness remains a separate duty. *)
Section LogicalReturn.
Variable C : context.
Variable M : model C.
Local Abbreviation A := (m_carrier C M).
Local Abbreviation I := (m_interp C M).
Theorem checked_return : forall T U body pre postcondition,
  type_of (c_sig C) [T] body = Some U ->
  proof_of C (PAll T (PImp pre (pinst body 0 postcondition))) ->
  verifies (fun x => dom A I T x /\ holds A I [x] pre)
    (finish (fun x => eval A I [x] body))
    (exits (fun x r final => final = x /\ dom A I U r /\ holds A I [r;x] postcondition)
           (fun _ _ => False)).
Proof.
  intros T U body pre postcondition Typed P. apply return_rule. intros x [D Pre].
  split; [reflexivity |]. split.
  - eapply type_sound; [exact (m_proj_ok C M) | exact (m_elem_ok C M) |
      exact (m_call_ok C M) | constructor; [exact D | constructor] | exact Typed].
  - apply (proj1 (holds_pinst0 A I postcondition body [x])).
    exact (proof_meaning C M _ P x D Pre).
Qed.
End LogicalReturn.
