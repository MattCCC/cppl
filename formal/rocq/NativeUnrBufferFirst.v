(* Find the first check_under call on a failing prefix whose proof
   argument is no longer a projection of the public input. Its own
   parent still has a proof argument at the original location. *)
From Stdlib Require Import List String Bool ZArith Arith Relations Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxLogic NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine
  NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrBufferClosures NativeUnrBufferLinks NativeUnrBufferUnwind
  NativeUnrBufferCountOrigin NativeUnrBufferDefinitions
  NativeUnrBufferOperandOrigin NativeUnrBufferOperandHistory.
From CppL Require NativeUnrBufferOrigins NativeUnrBufferSelector NativeUnrBufferFactPath
  NativeUnrBufferSelected NativeUnrBufferLexical NativeUnrBufferFields
  NativeUnrBufferDirect NativeUnrBufferRetained NativeUnrBufferPremise.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module History := NativeUnrBufferOrigins.
Module Selection := NativeUnrBufferSelector.AtSelection.

Lemma projects_decidable : forall p q, projects p q \/ ~ projects p q.
Proof.
  intros p q. unfold projects.
  destruct (Nat.eq_dec (root q) (root p)) as [Eq|N]; [|right; tauto].
  assert (Dec : forall l r : list NativeCxxValue.step,
    (exists tail, r = l ++ tail) \/ ~ (exists tail, r = l ++ tail)).
  { induction l as [|x l IH]; intro r.
    - left. now exists r.
    - destruct r as [|y r]; [right; intros [a E]; discriminate|].
      assert (D : {x = y} + {x <> y}) by (decide equality; first [apply Nat.eq_dec|apply Pos.eq_dec]).
      destruct D as [->|N]; [|right; intros [a E]; now injection E as -> _].
      destruct (IH r) as [[a ->]|N].
      + left. now exists a.
      + right. intros [a E]. apply N. exists a. now injection E. }
  destruct (Dec (NativeCxxValue.path p) (NativeCxxValue.path q)); tauto.
Qed.

Lemma slot_decidable : forall i p, argument_slot i p \/ ~ argument_slot i p.
Proof.
  intros i p. unfold argument_slot, materialized.
  assert (Dec : under_argument i p \/ ~ under_argument i p).
  { unfold under_argument. induction (arguments i) as [|r args IH].
    - right. intros (q & tail & [H|H] & _); exact H.
    - destruct IH as [(q & tail & H & R & P)|No].
      + left. exists q,tail. split; [cbn [In]; tauto|now split].
      + destruct r as [v|q|q].
        { right. intros (q & tail & [[Eq|H]|[Eq|H]] & R & P); try discriminate;
            apply No; exists q,tail; tauto. }
        all: destruct (projects_decidable q p) as [[R [suffix P]]|N].
        all: try solve [left; exists q,suffix; split; [cbn [In]; tauto|now split]].
        all: right; intros (q' & tail & [[Eq|H]|[Eq|H]] & R & P); try discriminate;
          first [injection Eq as <-; apply N; split; [assumption|now exists tail]|
                 apply No; exists q',tail; tauto]. }
  destruct Dec; [tauto|]. destruct (le_dec (next (store_at i)) (root p)),
    (lt_dec (root p) (next (placed i))); tauto.
Qed.

Definition intact i x :=
  forall j args k K s, x = Running (Invoke j args k) K s ->
    entry_number j = 321%positive -> List.length args = 7 ->
    forall arg, nth_error args 4 = Some arg -> passed_slot i arg.

Definition departed i x :=
  exists j args k K s arg, x = Running (Invoke j args k) K s /\
    entry_number j = 321%positive /\ List.length args = 7 /\
    nth_error args 4 = Some arg /\ ~ passed_slot i arg.

Lemma intact_or_departed : forall i x, intact i x \/ departed i x.
Proof.
  intros i x. unfold intact.
  destruct x as [c K s| |]; try solve [left; intros * Eq; discriminate].
  destruct c; try solve [left; intros * Eq; discriminate].
  match goal with |- context [Invoke ?j ?args ?k] =>
    destruct (Pos.eq_dec (entry_number j) 321), (Nat.eq_dec (List.length args) 7);
      try solve [left; intros * Eq; injection Eq as <- <- <- _ _; contradiction];
    destruct (nth_error args 4) as [r|] eqn:At
  end.
  - assert (D : passed_slot i r \/ ~ passed_slot i r).
    { destruct r as [v|p|p]; try solve [right; intros (p' & Eq & _); discriminate].
      destruct (slot_decidable i p) as [Slot|No].
      - left. exists p. now split.
      - right. intros (q & Eq & Slot). injection Eq as ->. contradiction. }
    destruct D as [Good|Bad].
    + left. intros * Eq. injection Eq as <- <- <- _ _. intros _ _ r' Found. now rewrite At in Found; injection Found as <-.
    + right. unfold departed. do 6 eexists. split; [reflexivity|].
      split; [assumption|]. split; [assumption|]. split; [exact At|exact Bad].
  - left. intros * Eq. injection Eq as <- <- <- _ _. intros _ _ r Found. congruence.
Qed.

Lemma intact_decidable : forall i x, intact i x \/ ~ intact i x.
Proof.
  intros i x. destruct (intact_or_departed i x) as [Ok|(j & args & k & K & s & r & -> & E & N & At & Lost)].
  - now left.
  - right. intros All. exact (Lost (All _ _ _ _ _ eq_refl E N r At)).
Qed.

Definition first_loss i target :=
  exists H sigma j args k K s arg path,
    let x := Running (Invoke j args k) K s in
    led i H (sigma,x) /\ checked_prefix i H (sigma,x) path (intact i) /\
    entry_number j = 321%positive /\ List.length args = 7 /\ nth_error args 4 = Some arg /\
    ~ passed_slot i arg /\ History.follows i (H,(sigma,x)) target.

Lemma first_failure : forall i G sigma x target, owed i ->
  led i G (sigma,x) -> ~ intact i x -> History.follows i (G,(sigma,x)) target ->
  first_loss i target.
Proof.
  intros * Ow Run Bad Tail.
  assert (Go : forall H tau u path, led i H (tau,u) -> checked_prefix i H (tau,u) path (intact i) ->
    ~ intact i u -> History.follows i (H,(tau,u)) target -> first_loss i target).
  { intros * Le Ok No Steps.
    destruct (intact_or_departed i u) as [Valid|(j & args & k & K & s & r & -> & E & N & At & Lost)].
    - contradiction.
    - exists H,tau,j,args,k,K,s,r,path. exact (conj Le (conj Ok
        (conj E (conj N (conj At (conj Lost Steps)))))). }
  destruct (on_prefix_until (intact i) _ _ _ (intact_decidable i) Ow Run)
    as [(path & Ok)|(H & tau & z & path & At & Ok & No & Steps)].
  - exact (Go _ _ _ _ Run Ok Bad Tail).
  - exact (Go _ _ _ _ At Ok No (rt_trans _ _ _ _ _ Steps Tail)).
Qed.

Lemma parameter_loss : forall i target proof, owed i ->
  Selection.proof_parameter i target proof -> ~ argument_slot i proof -> first_loss i target.
Proof.
  intros * Ow (first & arg & (G & sigma & j & args & k & J & t &
    Run & _ & Entry & Size & Position & Edge & Tail) & Bound) Bad.
  refine (first_failure _ _ _ _ _ Ow Run _ (rt_trans _ _ _ _ _ (rt_step _ _ _ _ Edge) Tail)).
  intro Good. destruct (Good _ _ _ _ _ eq_refl Entry Size arg Position) as (p & -> & Slot).
  cbn [Selection.bound_at] in Bound. now subst.
Qed.

(* This includes invocations passing RVal. Choosing the first loss
   removes the materialized-argument case at the parent, with no
   hypothesis about the order of its parameter allocations. *)
Theorem reserve_first : forall i G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists q v h,
    let z := Selection.positioned G sigma (Load (NativeCxxValue.member q F_facts) h) K s in
    led i G (snd z) /\ fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ h v = Invoke 95 [RLoc p;RVal (VSize m)] k /\ first_loss i z.
Proof.
  intros * Check Ow (Run & _ & _ & _ & _ & _ & [_ (q & v & h & Ld & Read & Count & Call & _)] & No).
  destruct (Selection.parameter_at_load _ _ _ _ _ _ _ _ _ _ _ Ow Ld Read Call) as (proof & Pick & Param).
  pose proof (NativeUnrBufferSelected.selected_capacity _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Pick Read Count) as Room.
  exists q,v,h. refine (conj Ld (conj Read (conj Count (conj Call _)))).
  apply (parameter_loss _ _ _ Ow Param). intro Slot.
  specialize (Room (or_introl Slot)). congruence.
Qed.

Lemma parent_intact : forall i path p,
  (forall z, on_path path z -> intact i z) ->
  NativeUnrBufferLexical.proof_parameter (on_path path) p -> argument_slot i p.
Proof.
  intros * Valid (j & args & k & K & s & arg & Here & Entry & Size & At & Bound).
  destruct (Valid _ Here _ _ _ _ _ eq_refl Entry Size arg At) as (q & -> & Slot).
  now subst.
Qed.

Module Lex := NativeUnrBufferLexical.
Module Rows := NativeUnrBufferFactPath.
Module R := NativeUnrBufferRetained.
Module Direct := NativeUnrBufferDirect.
Module PF := NativeUnrBufferPremise.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition break_at i path parent G sigma K s sc env e ret :=
  let seen := on_path path in
  let x := Selection.positioned G sigma (evaluated sc env e ret) K s in
  match e with
  | EUn UDeref (EArrow (EId name []) f) =>
      exists a q k, source_binding env name (at_cell a) /\ Lex.from_node seen parent a q /\
        Direct.allocation i x a (VPtr q) k /\
        (R.overwritten i x a (VPtr q) k \/ exists p g,
          q = Some p /\ argument_slot i p /\ intern kernel_names f = Some g /\
          fetch (memory s) (at_cell a) = Some (VPtr (Some p)) /\
          R.unboxed (memory s) (NativeCxxValue.member p g))
  | EUn UDeref (EMember (EId "fact" []) "evidence") =>
      Lex.pointer_local seen parent env "arithmetic" /\ Lex.watched seen parent env "fact" /\
      exists p, source_binding env "fact" p /\
        (Rows.overwritten_on i path parent \/ Rows.field_changed i path parent \/
          Rows.indexed_row path parent p /\ argument_slot i p /\
          R.unboxed (memory s) (NativeCxxValue.member p F_evidence))
  | _ => False
  end.

Lemma break_observed : forall i target path G sigma K s sc env e ret after,
  checking i -> owed i -> linear i target path -> (forall z, on_path path z -> intact i z) ->
  let x := Selection.positioned G sigma (evaluated sc env e ret) K s in
  path x after -> argument_form e = true -> Lex.lexical (on_path path) env e ->
  (forall p v, PF.supplied_by (memory s) env e p v -> ~ argument_slot i p) ->
  exists parent, argument_slot i parent /\ Lex.proof_parameter (on_path path) parent /\
    assoc "proof" env = Some (LRef (RClass C_ProofTerm) parent) /\
    break_at i path parent G sigma K s sc env e ret.
Proof.
  intros * Check Ow Whole Valid x At Form Lexical Outside.
  destruct (anchored_at _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Whole At Form Lexical)
    as (p & Param & Name & Local).
  pose proof (parent_intact _ _ _ Valid Param) as Slot.
  exists p. refine (conj Slot (conj Param (conj Name _))).
  pose proof (proj1 (proj1 Whole _ _ At)) as Run.
  pose proof (as_premise e sc Form) as Site.
  unfold argument_form in Form.
  repeat lazymatch type of Form with
  | (match ?e with _ => _ end) = _ => destruct e; try discriminate Form
  end.
  - apply andb_prop in Form as [X F]. apply String.eqb_eq in X,F. subst.
    destruct Local as [A B]. split; [exact A|]. split; [exact B|].
    destruct (Rows.fact_path _ _ _ _ _ Check Ow Whole Slot B)
      as (q & Bind & [Write|[Changed|[Row Child]]]).
    + exists q. split; [exact Bind|now left].
    + exists q. split; [exact Bind|right; now left].
    + exists q. split; [exact Bind|right; right]. split; [exact Row|]. split; [exact Child|].
      exact (R.fact_loss i G sigma K s sc env ret q Check Ow Run Bind Outside Child).
  - destruct Local as (a & q & k & Bind & Origin & Born & _).
    exists a,q,k. refine (conj Bind (conj Origin (conj Born _))).
    destruct (R.rule_loss i G sigma K s sc env _ _ ret a k q Check Ow Run Site Bind Born Outside)
      as [Change|(b & g & -> & Token & Read & Lost)].
    + now left.
    + right. exists b,g.
      pose proof (NativeUnrBufferSelected.projected_slot i p b Slot (Rows.node_projection _ _ _ _ Origin)) as Child.
      exact (conj eq_refl (conj Child (conj Token (conj Read (Lost Child))))).
Qed.

(* Keep the operand, the first invocation which uses it, and the
   load of facts.size on one prefix, in that order. *)
Definition first_break i target :=
  exists H sigma j args k K s arg path G tau J t sc env e ret after parent,
    let y := Selection.positioned H sigma (Invoke j args k) K s in
    let x := Selection.positioned G tau (evaluated sc env e ret) J t in
    led i H (snd y) /\ History.follows i y target /\
    entry_number j = 321%positive /\ List.length args = 7 /\ nth_error args 4 = Some arg /\
    ~ passed_slot i arg /\ linear i y path /\ (forall z, on_path path z -> intact i z) /\
    path x after /\ argument_form e = true /\ argument_slot i parent /\
    Lex.proof_parameter (on_path path) parent /\
    assoc "proof" env = Some (LRef (RClass C_ProofTerm) parent) /\
    break_at i path parent G tau J t sc env e ret /\
    (forall b, source_box env e (memory t) b -> fetch (memory t) b <> Some NativeKernelBoxes.empty_box) /\
    (forall b, source_box env e (memory t) b -> opens_part (memory t) b arg).

Theorem locate_break : forall i target, checking i -> owed i ->
  first_loss i target -> first_break i target.
Proof.
  intros * Check Ow (H & sigma & j & args & k & K & s & arg & path &
    Run & [[Whole Trace] Valid] & Entry & Size & Position & Bad & Steps).
  destruct (source_event _ _ _ _ _ _ _ Entry (Trace (on_path path) (fun _ H => H))
    (frames_along _ _ _ Ow Run) Size arg Position)
    as [Good|(sc & env & e & Form & Lexical & Name & J & t & ret & (G & tau & after & At) & Source & Nonempty & Parts)].
  - contradiction.
  - assert (Outside : forall p v, PF.supplied_by (memory t) env e p v -> ~ argument_slot i p).
    { intros p v Has Slot. destruct (supplied_result _ _ _ _ _ _ Form Has Source)
        as (q & Eq & Sub & Read).
      apply Bad. exists q. exact (conj Eq (NativeUnrBufferSelected.projected_slot _ _ _ Slot Sub)). }
    destruct (break_observed _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Whole Valid At Form Lexical Outside)
      as (parent & Slot & Param & Proof & Loss).
    exists H,sigma,j,args,k,K,s,arg,path,G,tau,J,t,sc,env,e,ret,after,parent.
    exact (conj Run (conj Steps (conj Entry (conj Size (conj Position (conj Bad
      (conj Whole (conj Valid (conj At (conj Form (conj Slot (conj Param (conj Proof (conj Loss (conj Nonempty Parts))))))))))))))).
Qed.

Theorem reserve_break : forall i G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists q v h,
    let z := Selection.positioned G sigma (Load (NativeCxxValue.member q F_facts) h) K s in
    led i G (snd z) /\ fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ h v = Invoke 95 [RLoc p;RVal (VSize m)] k /\ first_break i z.
Proof.
  intros * Check Ow Bad.
  destruct (reserve_first _ _ _ _ _ _ _ _ Check Ow Bad)
    as (q & v & h & Run & Read & Count & Call & Lost).
  exists q,v,h. exact (conj Run (conj Read (conj Count (conj Call (locate_break _ _ Check Ow Lost))))).
Qed.
