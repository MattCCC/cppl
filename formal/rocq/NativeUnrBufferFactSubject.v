(* The first recursive operand to leave the caller's tree could not
   have completed by opening an empty Box or an ordinary projection.
   A malformed subject must later be repaired on an actual execution. *)
From Stdlib Require Import List String Bool ZArith Arith Relations.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine
  NativeCxxSemantics NativeKernelEncoding NativeKernelBoxes NativeUnrTarget
  NativeUnrMachine NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferReview NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferRoots
  NativeUnrBufferLinks NativeUnrBufferDefinitions NativeUnrBufferCountOrigin
  NativeUnrBufferOperandOrigin NativeUnrBufferGeneration NativeUnrBufferRecovery NativeUnrBufferFirst.
From CppL Require NativeUnrBufferRetained NativeUnrBufferSelected NativeUnrBufferPremise
  NativeUnrBufferFactPath NativeUnrBufferFields NativeUnrBufferLexical NativeUnrBufferDirect.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module R := NativeUnrBufferRetained.
Module Rows := NativeUnrBufferFactPath.
Module Lex := NativeUnrBufferLexical.

Lemma subject_cases : forall w, valid_subject w = true ->
  plain_subject w = true \/ w = empty_box \/ exists v, w = box v.
Proof.
  intros w Test. unfold valid_subject in Test.
  apply orb_true_iff in Test as [Plain|Box]; [now left|right].
  destruct w; try discriminate.
  match goal with fs : list (sym * value) |- _ => destruct fs as [|[f x] rest] end; [discriminate|].
  destruct x; try discriminate. destruct rest; [|discriminate].
  apply andb_prop in Box as [C F]. apply Pos.eqb_eq in C,F. subst.
  match goal with u : option value |- _ => destruct u as [v|] end; [right; exists v; reflexivity|now left].
Qed.

Theorem damaged_subject : forall i env e arg M p g,
  ~ passed_slot i arg ->
  (forall b, source_box env e M b -> fetch M b <> Some empty_box) ->
  (forall b, source_box env e M b -> opens_part M b arg) ->
  source_box env e M (NativeCxxValue.member p g) -> argument_slot i p ->
  NativeUnrBufferRetained.unboxed M (NativeCxxValue.member p g) ->
  exists w, fetch M (NativeCxxValue.member p g) = Some w /\ valid_subject w = false.
Proof.
  intros * Bad Nonempty Parts Here Slot (w & Read & NotBox).
  exists w. split; [exact Read|]. destruct (valid_subject w) eqn:Test; [|reflexivity].
  destruct (subject_cases _ Test) as [Plain|[->|[v Eq]]].
  - destruct (Parts _ Here _ Read Plain) as (gen & st & Eq).
    exfalso. apply Bad. eexists. split; [exact Eq|].
    apply (NativeUnrBufferSelected.projected_slot _ _ _ Slot).
    eapply NativeUnrBufferPremise.field_projects with (g := g).
    split; [reflexivity|]. exists [st]. reflexivity.
  - exact (False_rect _ (Nonempty _ Here Read)).
  - exact (False_rect _ (NotBox v Eq)).
Qed.

Lemma placed_subject : forall i p w, checking i -> owed i -> argument_slot i p ->
  fetch (memory (placed i)) p = Some w -> valid_subject w = true.
Proof.
  intros * Check Ow Slot Read.
  destruct (Rows.checked_slot true _ _ _ _ Check Ow Slot
    (original_placed _ _ Check Ow (argument_clock _ _ Check Ow Slot)) Read) as [Tree _].
  exact (checked_subject w (Tree _ (O.nodes_self _))).
Qed.

Definition repaired_at i x :=
  exists G sigma c K s b w P,
    x = (G,(sigma,Running c K s)) /\
    argument_slot i b /\ fetch (memory s) b = Some w /\
    (P = valid_subject \/ P = facts_kind) /\ P w = false /\
    repaired i (root b) (tests_at b P) x.

(* The exit and the entry serve different purposes. Keep the
   initial projection test as well as the later repair witness. *)
Definition damaged_at i (x : O.ghost * drawing) :=
  exists G sigma c K s b w P,
    x = (G,(sigma,Running c K s)) /\
    argument_slot i b /\ fetch (memory s) b = Some w /\
    (P = valid_subject \/ P = facts_kind) /\ P w = false /\
    (forall z, fetch (memory (placed i)) b = Some z -> P z = true).

Lemma subject_repair : forall i G sigma c K s env e arg p g,
  checking i -> owed i -> led i G (sigma,Running c K s) -> ~ passed_slot i arg ->
  (forall b, source_box env e (memory s) b -> fetch (memory s) b <> Some empty_box) ->
  (forall b, source_box env e (memory s) b -> opens_part (memory s) b arg) ->
  source_box env e (memory s) (NativeCxxValue.member p g) -> argument_slot i p ->
  R.unboxed (memory s) (NativeCxxValue.member p g) ->
  repaired_at i (G,(sigma,Running c K s)) /\ damaged_at i (G,(sigma,Running c K s)).
Proof.
  intros * Check Ow Run Bad Nonempty Parts Here Slot No.
  destruct (damaged_subject _ _ _ _ _ _ _ Bad Nonempty Parts Here Slot No) as (w & Read & Invalid).
  assert (Field : argument_slot i (NativeCxxValue.member p g)).
  { apply (NativeUnrBufferSelected.projected_slot _ _ _ Slot).
    split; [reflexivity|]. exists [PField g]. reflexivity. }
  split; exists G,sigma,c,K,s,(NativeCxxValue.member p g),w,valid_subject;
    refine (conj eq_refl (conj Field (conj Read (conj (or_introl eq_refl) (conj Invalid _))))).
  - exact (recover_projection _ _ _ _ _ _ _ _ _ Check Ow Run Field Read Invalid
      (fun z => placed_subject _ _ z Check Ow Field)).
  - exact (fun z => placed_subject _ _ z Check Ow Field).
Qed.

Definition selector_write i path parent point :=
  exists a picked k,
    Lex.from_node (on_path path) parent a picked /\
    NativeUnrBufferDirect.allocation i point a (VPtr picked) k /\
    R.dereferenced a point /\ R.overwritten i point a (VPtr picked) k.

Definition write_on_prefix i path parent :=
  exists x after, path x after /\
    (selector_write i path parent x \/ (repaired_at i x /\ damaged_at i x)).

Lemma break_write : forall i target path parent G sigma K s sc env e ret after arg,
  checking i -> owed i -> linear i target path ->
  path (G,(sigma,Running (evaluated sc env e ret) K s)) after ->
  argument_form e = true -> argument_slot i parent -> ~ passed_slot i arg ->
  break_at i path parent G sigma K s sc env e ret ->
  (forall b, source_box env e (memory s) b -> fetch (memory s) b <> Some empty_box) ->
  (forall b, source_box env e (memory s) b -> opens_part (memory s) b arg) ->
  write_on_prefix i path parent.
Proof.
  intros * Check Ow Whole At Form Parent Bad Break Nonempty Parts.
  pose proof (proj1 (proj1 Whole _ _ At)) as Run.
  pose proof (as_premise e sc Form) as Site.
  unfold argument_form in Form.
  repeat lazymatch type of Form with
  | (match ?e with _ => _ end) = _ => destruct e; try discriminate Form
  end.
  - apply andb_prop in Form as [X F]. apply String.eqb_eq in X,F. subst.
    destruct Break as (_ & _ & p & Bind & [Changed|[Field|[Index [Slot Empty]]]]).
    + destruct Changed as (a & picked & k & H & tau & h & J & t & y & There & Origin & Born & Put).
      eexists _,y. split; [exact There|]. left. exists a,picked,k. tauto.
    + destruct (recover_rows _ _ _ _ Check Ow Whole Parent Field)
        as (a & q & h & J & t & v & H & tau & y & Chosen & There & Read & Invalid & Repair).
      eexists _,y. split; [exact There|]. right.
      pose proof (Rows.node_projection _ _ _ _ Chosen) as Proj.
      pose proof (NativeUnrBufferSelected.projected_slot _ _ _ Parent Proj) as Node.
      pose (r := NativeCxxValue.member q F_facts).
      assert (Slot : argument_slot i r).
      { apply (NativeUnrBufferSelected.projected_slot _ _ _ Node).
        split; [reflexivity|]. exists [PField F_facts]. reflexivity. }
      rewrite <- (proj1 Proj) in Repair.
      split; exists H,tau,(Load r h),J,t,r,v,facts_kind;
        refine (conj eq_refl (conj Slot (conj Read (conj (or_intror eq_refl) (conj Invalid _))))).
      * exact Repair.
      * exact (placed_rows_kind _ _ Check Ow Node).
    + eexists _,after. split; [exact At|]. right.
      refine (subject_repair _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Bad Nonempty Parts _ Slot Empty).
      exists p. exact (conj Bind eq_refl).
  - destruct Break as (a & origin & k & Bind & Chosen & Born & [Put|(p & g & Eq & Slot & F & Read & Empty)]).
    + eexists _,after. split; [exact At|]. left. exists a,origin,k.
      refine (conj Chosen (conj Born (conj _ Put))).
      exact (R.rule_dereferenced _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Site Bind).
    + eexists _,after. split; [exact At|]. right.
      refine (subject_repair _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Bad Nonempty Parts _ Slot Empty).
      exists (at_cell a),p,g. exact (conj Bind (conj Read (conj F eq_refl))).
Qed.

(* This is a necessary event of any execution exceeding capacity.
   The write to a selector precedes the failing operand on this path.
   A repair continues from its damaged state to the public exit. *)
Theorem reserve_requires_write : forall i G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists q v h y path parent,
    let target := (G,(sigma,Running (Load (NativeCxxValue.member q F_facts) h) K s)) in
    led i G (snd target) /\ fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ h v = Invoke 95 [RLoc p;RVal (VSize m)] k /\
    History.follows i y target /\ linear i y path /\ argument_slot i parent /\
    Lex.proof_parameter (on_path path) parent /\ write_on_prefix i path parent.
Proof.
  intros * Check Ow Target.
  destruct (reserve_break _ _ _ _ _ _ _ _ Check Ow Target)
    as (q & v & h & Le & Read & Size & Call & H & tau & j & args & ret & J & t & arg &
      path & G' & sigma' & K' & s' & sc & env & e & cont & after & parent &
      _ & Steps & _ & _ & _ & Bad & Whole & _ & At & Form & Slot & Param & _ &
      Break & Nonempty & Parts).
  exists q,v,h,(H,(tau,Running (Invoke j args ret) J t)),path,parent.
  refine (conj Le (conj Read (conj Size (conj Call (conj Steps (conj Whole
    (conj Slot (conj Param _)))))))).
  exact (break_write _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Whole At Form Slot Bad Break Nonempty Parts).
Qed.
