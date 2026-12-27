(* How deep the calls of a run of the native machine nest. The nesting of a
   configuration of NativeUnrMachine is the number of calls that wait for
   their end: the Caller frames of its stack. One transition raises it by at
   most one, and only a call does (Invoke, Apply); one lowers it by at most one
   unless the run ends there, where the whole stack is dropped at once (a
   Fault, std::terminate, the last return).

   `within b P x y` is NativeUnrMachine.leads with one clause more: every
   configuration a run passes before it gets to y nests at most b calls. It has
   the rules of `leads` (within_trans, within_step, within_before, ...), each
   with that clause as one premise more for the configuration a step is taken
   from, and it says what is wanted of a run: every configuration of every run
   from x nests at most b calls (within_along), whatever the platform answers
   and whichever part of a group is picked. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeUnrTarget NativeUnrMachine.
Import ListNotations.
Local Open Scope list_scope.

(* The calls that wait in a stack, and in a configuration. *)
Fixpoint callers (K : list frame) : nat :=
  match K with
  | [] => 0
  | Caller _ :: K => S (callers K)
  | _ :: K => callers K
  end.
Definition nesting (x : config) : nat :=
  match x with Running _ K _ | Unwound _ K _ => callers K | Stopped _ => 0 end.

Section Nesting.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Local Abbreviation step := (NativeUnrMachine.step E enter open).
Local Abbreviation runs := (NativeUnrMachine.runs E enter open).
Local Abbreviation leads := (NativeUnrMachine.leads E enter open).

Definition ended (y : config) : Prop := exists o, y = Stopped o.
(* What puts a Caller frame on the stack: a call of a function, one of a
   lambda, and Enter with such a frame. The machine has the last for any frame;
   the text of a program (NativeUnrLibrary, NativeUnrSource) writes Enter for a
   Handler, a Noexcept and a Destructor only. *)
Definition calling (x : config) : Prop :=
  match x with
  | Running (Invoke _ _ _) _ _ | Running (Apply _ _ _) _ _ | Running (Enter (Caller _) _) _ _ => True
  | _ => False
  end.

Ltac cases H :=
  repeat match type of H with context [match ?x with _ => _ end] => destruct x end; unfold wrong in H; injection H as <- <-.
Ltac parts := repeat match goal with |- context [match ?x with _ => _ end] => destruct x end.

(* One transition: up by at most one, down by at most one unless it ends the run. *)
Theorem step_nesting : forall pick x e y, step pick x = Some (e, y) ->
  nesting y <= S (nesting x) /\ (ended y \/ nesting x <= S (nesting y)).
Proof.
  intros pick [c K s|a K s|o] e y H; cbn [NativeUnrMachine.step] in H; [| |discriminate H]; injection H as H.
  - destruct c; cbn [perform] in H; cases H; cbn [nesting callers]; parts;
      (split; [lia | first [right; lia | left; eexists; reflexivity]]).
  - unfold unwind in H. cases H; cbn [nesting callers]; (split; [lia | first [right; lia | left; eexists; reflexivity]]).
Qed.
(* Only what puts a Caller frame there raises it, and that raises it by one. *)
Theorem step_raises : forall pick x e y, step pick x = Some (e, y) -> nesting x < nesting y -> calling x.
Proof.
  intros pick [c K s|a K s|o] e y H; cbn [NativeUnrMachine.step] in H; [| |discriminate H]; injection H as H.
  - destruct c; cbn [perform] in H; cases H; cbn [nesting callers calling]; parts; first [lia | intros _; exact I].
  - unfold unwind in H. cases H; cbn [nesting callers]; lia.
Qed.
Theorem call_raises : forall pick x e y, step pick x = Some (e, y) -> calling x -> nesting y = S (nesting x).
Proof.
  intros pick [c K s|a K s|o] e y H C; cbn [calling] in C; try contradiction.
  destruct c; try contradiction; cbn [NativeUnrMachine.step perform] in H; injection H as <- <-;
    repeat match type of C with match ?x with _ => _ end => destruct x end; try contradiction; reflexivity.
Qed.

End Nesting.

(* The same proof also carries a local requirement on the intermediate
   configurations. This lets a client inspect the snapshots where a merge
   occurs, without changing the stack measure or the machine's steps. *)
Module Walk.
Section Checked.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Local Abbreviation step := (NativeUnrMachine.step E enter open).
Local Abbreviation runs := (NativeUnrMachine.runs E enter open).
Local Abbreviation leads := (NativeUnrMachine.leads E enter open).

Variable room : nat -> config -> Prop.

(* Every run from x gets to y, what it did until then meets P, and every
   configuration it passed before y meets the requirement at bound b. *)
Inductive within (b : nat) : (list event -> Prop) -> config -> config -> Prop :=
| Reached (P : list event -> Prop) x : P [] -> within b P x x
| Further (P : list event -> Prop) x y : room b x -> (exists pick e z, step pick x = Some (e, z)) ->
    (forall pick e z, step pick x = Some (e, z) -> within b (fun es => P (e :: es)) z y) -> within b P x y.
Definition stays (b : nat) : config -> config -> Prop := within b (fun _ => True).

(* Forget the intermediate condition or enlarge the bound. *)
Lemma within_leads : forall b P x y, within b P x y -> leads P x y.
Proof.
  intros b P x y W. induction W as [P x H|P x y _ Go _ IH]; [constructor; exact H|]. apply Onward; [exact Go | exact IH].
Qed.
Hypothesis larger : forall b b' x, b <= b' -> room b x -> room b' x.
Lemma within_more : forall b P x y, within b P x y -> forall b', b <= b' -> within b' P x y.
Proof.
  intros b P x y W. induction W as [P x H|P x y Le Go _ IH]; intros b' L; [constructor; exact H|].
  apply Further; [eapply larger; eassumption | exact Go|]. intros pick e z S. exact (IH pick e z S b' L).
Qed.
Lemma within_weaken : forall b P x y, within b P x y -> forall Q : list event -> Prop, (forall es, P es -> Q es) -> within b Q x y.
Proof.
  intros b P x y W. induction W as [P x H|P x y Le Go _ IH]; intros Q Wk; [constructor; exact (Wk _ H)|].
  apply Further; [exact Le | exact Go|]. intros pick e z S. apply (IH pick e z S). intros es. apply Wk.
Qed.
Lemma within_trans : forall b P x y, within b P x y -> forall Q R z, within b Q y z ->
  (forall es fs, P es -> Q fs -> R (es ++ fs)) -> within b R x z.
Proof.
  intros b P x y W. induction W as [P x H|P x y Le Go _ IH]; intros Q R z M J.
  - apply (within_weaken _ _ _ _ M). intros fs. exact (J [] fs H).
  - apply Further; [exact Le | exact Go|]. intros pick e w S. apply (IH pick e w S _ _ _ M). intros es fs. exact (J (e :: es) fs).
Qed.
(* A step that is the same whatever is picked. *)
Lemma within_next : forall b P x e y z, room b x -> (forall pick, step pick x = Some (e, y)) ->
  within b (fun es => P (e :: es)) y z -> within b P x z.
Proof.
  intros b P x e y z Le S W. apply Further; [exact Le | exists 0, e, y; apply S|]. intros pick a w T. rewrite S in T.
  injection T as <- <-. exact W.
Qed.
Lemma within_one : forall b (P : list event -> Prop) x e y, room b x -> (forall pick, step pick x = Some (e, y)) -> P [e] ->
  within b P x y.
Proof. intros b P x e y Le S H. apply (within_next b P x e y y Le S). constructor. exact H. Qed.
Lemma within_step : forall b P x e y z, lasting P -> room b x -> (forall pick, step pick x = Some (e, y)) ->
  within b P y z -> within b P x z.
Proof.
  intros b P x e y z L Le S W. apply (within_next b P x e y z Le S). apply (within_weaken _ _ _ _ W). intros es H.
  pose proof (L [e] es [] H) as G. rewrite app_nil_r in G. exact G.
Qed.
(* A step to where the pick says. *)
Lemma within_each : forall b P x e (y : nat -> config) z, lasting P -> room b x ->
  (forall pick, step pick x = Some (e, y pick)) -> (forall pick, within b P (y pick) z) -> within b P x z.
Proof.
  intros b P x e y z L Le S W. apply Further; [exact Le | exists 0, e, (y 0); apply S|]. intros pick a w T. rewrite S in T.
  injection T as <- <-. apply (within_weaken _ _ _ _ (W pick)). intros es H. pose proof (L [e] es [] H) as G.
  rewrite app_nil_r in G. exact G.
Qed.
Lemma within_before : forall b P x y z, lasting P -> stays b x y -> within b P y z -> within b P x z.
Proof.
  intros b P x y z L C W. apply (within_trans _ _ _ _ C _ _ _ W). intros es fs _ H.
  pose proof (L es fs [] H) as G. rewrite app_nil_r in G. exact G.
Qed.
Lemma within_behind : forall b P x y z, lasting P -> within b P x y -> stays b y z -> within b P x z.
Proof. intros b P x y z L W C. apply (within_trans _ _ _ _ W _ _ _ C). intros es fs H _. exact (L [] es fs H). Qed.
Lemma within_stays : forall b P x y, within b P x y -> stays b x y.
Proof. intros b P x y W. apply (within_weaken _ _ _ _ W). intros es _. exact I. Qed.
Lemma stays_one : forall b x e y, room b x -> (forall pick, step pick x = Some (e, y)) -> stays b x y.
Proof. intros b x e y Le S. exact (within_one b _ x e y Le S I). Qed.
Lemma stays_step : forall b x e y z, room b x -> (forall pick, step pick x = Some (e, y)) -> stays b y z -> stays b x z.
Proof. intros b x e y z. exact (within_step b _ x e y z lasting_any). Qed.
Lemma stays_trans : forall b x y z, stays b x y -> stays b y z -> stays b x z.
Proof. intros b x y z. exact (within_before b _ x y z lasting_any). Qed.

Hypothesis terminal : forall b o, room b (Stopped o).
Theorem within_along : forall b P x o, within b P x (Stopped o) -> forall es z, runs x es z -> room b z.
Proof.
  intros b P x o W es z R. revert P W. induction R as [x|pick x e y es z S R IH]; intros P W.
  - inversion W as [Q w H|Q w v Le Go All]; subst; [apply terminal | exact Le].
  - inversion W as [Q w H|Q w v Le Go All]; subst; [discriminate S|]. exact (IH _ (All _ _ _ S)).
Qed.
(* And it is still within b from wherever a run has got to. *)
Theorem within_onward : forall b P x o, within b P x (Stopped o) -> forall es z, runs x es z ->
  within b (fun rest => P (es ++ rest)) z (Stopped o).
Proof.
  intros b P x o W es z R. revert P W. induction R as [x|pick x e y es z S R IH]; intros P W; [exact W|].
  inversion W as [Q w H|Q w v Le Go All]; subst; [discriminate S|]. exact (IH _ (All _ _ _ S)).
Qed.

(* The other way about: a run of `leads` on which a bound is kept is within
   it. So the clause can be added to a run that is already known to end. *)
Theorem leads_within : forall b P x y, leads P x y -> (forall es z, runs x es z -> room b z) -> within b P x y.
Proof.
  intros b P x y L. induction L as [P x H|P x y Go _ IH]; intros All; [constructor; exact H|].
  apply Further; [exact (All [] x (Rest _ _ _ x)) | exact Go|]. intros pick e z S. apply (IH pick e z S).
  intros es w R. exact (All (e :: es) w (Next _ _ _ pick x e z es w S R)).
Qed.
End Checked.
End Walk.

(* The original stack bound alone. *)
Definition bound (b : nat) (x : config) := nesting x <= b.
Lemma inc_bound : forall b b' x, b <= b' -> bound b x -> bound b' x.
Proof. unfold bound. intros. lia. Qed.
Lemma stop_bound : forall b o, bound b (Stopped o).
Proof. intros. unfold bound. cbn [nesting]. lia. Qed.
Section Bound.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.

Definition within := Walk.within E enter open bound.
Definition Reached := Walk.Reached E enter open bound.
Definition Further := Walk.Further E enter open bound.
Definition stays := Walk.stays E enter open bound.
Definition within_leads := Walk.within_leads E enter open bound.
Definition within_more := Walk.within_more E enter open bound inc_bound.
Definition within_weaken := Walk.within_weaken E enter open bound.
Definition within_trans := Walk.within_trans E enter open bound.
Definition within_next := Walk.within_next E enter open bound.
Definition within_one := Walk.within_one E enter open bound.
Definition within_step := Walk.within_step E enter open bound.
Definition within_each := Walk.within_each E enter open bound.
Definition within_before := Walk.within_before E enter open bound.
Definition within_behind := Walk.within_behind E enter open bound.
Definition within_stays := Walk.within_stays E enter open bound.
Definition stays_one := Walk.stays_one E enter open bound.
Definition stays_step := Walk.stays_step E enter open bound.
Definition stays_trans := Walk.stays_trans E enter open bound.
Definition within_along := Walk.within_along E enter open bound stop_bound.
Definition within_onward := Walk.within_onward E enter open bound.
Definition leads_within := Walk.leads_within E enter open bound.
End Bound.
