(* Backwards certificate for the fifth operand of each full
   check_under invocation. The public parameter and every recursive
   operand are traced on the same prefix as the invocation. *)
From Stdlib Require Import List String Bool ZArith Arith Relations Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxLogic NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine
  NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrMarks NativeUnrBufferDecl NativeUnrBufferPrograms
  NativeUnrBufferTableScope NativeUnrBufferBindings NativeUnrBufferInput
  NativeUnrBufferExpressions NativeUnrBufferStatements NativeUnrBufferClosures
  NativeUnrBufferPublicOperand NativeUnrBufferLexical NativeUnrBufferLexicalScope NativeUnrBufferLinks NativeUnrBufferCountOrigin
  NativeUnrBufferDefinitions NativeObligations NativeUnrEntry.
From CppL Require NativeKernelBoxes NativeUnrRun NativeUnrLibrary NativeUnrSource NativeUnrCalls NativeUnrRunWithin
  NativeUnrBufferOrigins NativeUnrBufferSelector NativeUnrBufferPremise NativeUnrBufferPremiseText
  NativeUnrBufferEvidence NativeUnrBufferFields NativeUnrBufferSelected KernelEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module History := NativeUnrBufferOrigins.
Module Selection := NativeUnrBufferSelector.AtSelection.
Module Premise := NativeUnrBufferPremise.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Definition before_check x :=
  match x with Running (Invoke j _ _) _ _ => Pos.eqb (entry_number j) 321 = false | _ => True end.

Local Ltac entered_body n p :=
  let prog := eval vm_compute in (kernel_function n) in
  let code := match prog with Some ?f => f end in
  let Decl := fresh "Decl" in
  assert (Decl : kernel_function n = Some code) by (vm_compute; reflexivity);
  rewrite NativeUnrCalls.same_entered;
  pose proof (NativeUnrRunWithin.entered_function n code 0%N [RLoc p] Decl) as Loaded;
  cbn [NativeUnrMarks.variant] in Loaded;
  rewrite Loaded; clear Loaded Decl.

(* The command at the end of one of these paths is checked in the
   surrounding stack. Even the intermediate calls are known to be
   different from the target, for every platform and scheduler choice. *)
Inductive rapid (finish : config) : config -> Prop :=
| Present : rapid finish finish
| Next x e y : before_check x ->
    (forall E pick, NativeUnrMachine.step E enter open pick x = Some (e,y)) ->
    rapid finish y -> rapid finish x.
Lemma rapid_box : forall p v s cl h K,
  fetch (memory s) p = Some (box v) ->
  lookup (root p) (memory s) = Some cl ->
  rapid (Running (h (RLoc (extend (generation cl) (NativeCxxValue.member p F_own) POwn))) K s)
    (Running (Invoke 15 [RLoc p] h) K s).
Proof.
  intros * Box Here.
  assert (Field : fetch (memory s) (NativeCxxValue.member p F_own) = Some (VUniq (Some v))).
  { eapply fetch_member; [exact Box|reflexivity]. }
  assert (Live : current (NativeCxxValue.member p F_own) cl = true).
  { unfold fetch in Field. cbn [NativeCxxValue.member root] in Field.
    rewrite Here in Field. destruct (current _ cl); [reflexivity|discriminate]. }
  eapply Next; [reflexivity|intros; reflexivity|].
  entered_body 15%positive p.
  lazy -[NativeCxxValue.member box extend generation].
  eapply Next; [exact I|intros; cbn [NativeUnrMachine.step perform]; rewrite Box; reflexivity|].
  eapply Next; [reflexivity|intros; reflexivity|].
  entered_body 18%positive p.
  lazy -[NativeCxxValue.member box extend generation].
  do 3 (eapply Next; [exact I|intros; cbn [NativeUnrMachine.step perform]; rewrite Field; reflexivity|]).
  eapply Next; [exact I|intros; cbn [NativeUnrMachine.step perform NativeCxxValue.member root]; rewrite Here, Live; reflexivity|].
  do 2 (eapply Next; [exact I|intros; reflexivity|]).
  apply Present.
Qed.

(* The failed dereference leaves both the get() and operator* callers.
   Any later call has to be justified by the surrounding frames. *)
Lemma rapid_empty : forall p s h K,
  fetch (memory s) p = Some NativeKernelBoxes.empty_box ->
  rapid (Unwound InvalidBoxFailure K s) (Running (Invoke 15 [RLoc p] h) K s).
Proof.
  intros * Box.
  assert (Field : fetch (memory s) (NativeCxxValue.member p F_own) = Some (VUniq None)).
  { eapply fetch_member; [exact Box|reflexivity]. }
  eapply Next; [reflexivity|intros; reflexivity|].
  entered_body 15%positive p.
  lazy -[NativeCxxValue.member NativeKernelBoxes.empty_box extend generation].
  eapply Next; [exact I|intros; cbn [NativeUnrMachine.step perform]; rewrite Box; reflexivity|].
  eapply Next; [reflexivity|intros; reflexivity|].
  entered_body 18%positive p.
  lazy -[NativeCxxValue.member NativeKernelBoxes.empty_box extend generation].
  eapply Next; [exact I|intros; cbn [NativeUnrMachine.step perform]; rewrite Field; reflexivity|].
  do 3 (eapply Next; [exact I|intros; reflexivity|]).
  apply Present.
Qed.

Section Entering.
Variables (seen : config -> Prop) (public : rv -> Prop).
Variable trace : bool.
Local Instance entry_view : traversal := TraceAt seen public (if trace then Some (lexical seen) else None).
Local Instance entry_watch : monitor := BeforeEvidence.

Lemma function_at : forall j f code args,
  j <> 323%positive -> (trace = true -> j = 321%positive -> parent seen args) ->
  kernel_function j = Some f ->
  respects (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f args).
Proof.
  intros * Other Start Found. destruct (Pos.eqb_spec j 321) as [->|Else].
  - assert (Under : kernel_function 321 = Some Selection.under_tree) by (vm_compute; reflexivity).
    rewrite Under in Found. injection Found as <-. unfold entry_view. destruct trace.
    + exact (at_entry seen public code args (Start eq_refl eq_refl)).
    + apply function_scope; [discriminate 1|].
      apply (@pieces_from_body (TraceArguments seen public) entry_watch 321 Selection.under_tree Under); [discriminate 1|].
      intros s Body. refine (@body_with_test (TraceArguments seen public) entry_watch 321 _ s Under ltac:(discriminate 1) _ Body).
      vm_compute. reflexivity.
  - apply function_scope; [discriminate 1|]. apply (@pieces_from_body entry_view entry_watch j f Found); [discriminate 1|].
    intros s Body. refine (@body_in_scope entry_view entry_watch j f s Found _ Body).
    unfold body_selected, entry_view, outside_check.
    rewrite (proj2 (Pos.eqb_neq _ _) Other), (proj2 (Pos.eqb_neq _ _) Else). reflexivity.
Qed.

Lemma entry_at : forall x, @in_frames entry_watch entry_view x -> (trace = true -> seen x) -> @scoped_body entry_view entry_watch x.
Proof.
  intros [c K s| |] Frames Here; try exact I. destruct c; try exact I.
  - apply (@body_checked entry_view entry_watch), (@libraries_checked entry_view entry_watch).
    intros f _ _ Look. refine (function_at _ _ (snd (entry_of (mk_limit marks) i)) args _ _ Look (Caller k :: K) Return _).
    destruct Frames as (G & _ & src & (_ & _ & _ & NotPublic & _) & _).
    exact NotPublic. intros Tr Entry. exists i,k,K,s. exact (conj (Here Tr) Entry). intros. exact I.
  - apply (@body_checked entry_view entry_watch), (@libraries_checked entry_view entry_watch).
    destruct f as [self sc kind ps body env].
    destruct Frames as (G & _ & fresh & [A _] & _).
    inversion A as [self' sc' kind' ps' body' env' Test Links]; subst.
    change (unmarked_locals body && instructions body = true) in Test.
    apply andb_prop in Test as [Plain Pass].
    apply (@lambda_scope entry_view entry_watch).
    + exact (closure_program entry_view sc body ltac:(discriminate 1) Plain Pass).
    + intros _. exact A.
    + intro. exact I.
Qed.

End Entering.

Section OrdinaryEntry.
Variables (seen : config -> Prop) (public : rv -> Prop).
Local Instance ordinary_view : traversal := TraceArguments seen public.
Local Instance ordinary_watch : monitor := BeforeEvidence.
Definition normal := @in_frames ordinary_watch ordinary_view.

Lemma function_checked : forall j f code args,
  j <> 323%positive ->
  kernel_function j = Some f ->
  respects (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f args).
Proof.
  intros * Other Found. refine (function_at seen public false j f code args Other _ Found).
  discriminate.
Qed.

Lemma actual_entry : forall x, normal x -> @scoped_body ordinary_view ordinary_watch x.
Proof. intros x Run. refine (entry_at seen public false x Run _). discriminate. Qed.
End OrdinaryEntry.

Section Analysis.
Variables (seen : config -> Prop) (public : rv -> Prop).
Local Instance focus : traversal := TraceAt seen public (Some (lexical seen)).
Local Instance record : monitor := BeforeEvidence.
Definition lexical_normal := @in_frames record focus.

Inductive followed : config -> Prop :=
| InCode x : lexical_normal x -> followed x
| InOperand c K s : stacked K -> projecting K (memory s) c -> followed (Running c K s)
| InTransit c K s x : stacked K -> scoped K closed c -> rapid (Running c K s) x -> followed x
| InRefusal ex K s x : stacked K -> rapid (Unwound ex K s) x -> followed x.

Lemma restored : forall c K s, stacked K -> framed (Running c K s) ->
  scoped K closed c -> lexical_normal (Running c K s).
Proof.
  intros c K s Stack (G & [_ Rest] & _) Code.
  exists G. apply running_closed; [exact (conj Stack Rest)|exact Code].
Qed.
Lemma finished : forall o, followed (Stopped o).
Proof. intro o. apply InCode. exists (O.Ghost 0 [] []). exact I. Qed.

Lemma loaded_operand : forall p k K s v, lexical_normal (Running (Load p k) K s) ->
  seen (Running (Load p k) K s) -> fetch (memory s) p = Some v -> followed (Running (k v) K s).
Proof.
  intros * (G & A & src & C & _) Here Read. destruct (C v s Here Read) as [Done|Project].
  - apply InCode. exists G. split; [exact A|]. exists (loaded p v).
    split; [exact Done|]. split; [intros _ []|].
    exact (read_backed _ _ _ Read).
  - exact (InOperand _ _ _ (proj1 A) Project).
Qed.

Lemma normal_transition : forall E pick x e y, lexical_normal x -> seen x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) -> followed y.
Proof.
  intros E pick x e y Rest Here Step.
  assert (Go : (forall p k K s v, x = Running (Load p k) K s ->
      fetch (memory s) p = Some v -> scoped K (loaded p v) (k v)) -> followed y).
  { intros Clear. apply InCode. exact (@in_frames_if record focus _ _ x _ _ (conj Here Clear) Rest
      (entry_at seen public true _ Rest (fun _ => Here)) Step). }
  destruct x as [c K s| |]; [destruct c| |]; try solve [apply Go; intros p' k' K' s' readValue Eq; discriminate Eq].
  cbn [NativeUnrMachine.step perform] in Step.
  destruct (fetch (memory s) p) as [v|] eqn:Read; [|injection Step as _ <-; apply finished].
  destruct v; injection Step as _ <-; first [apply finished|exact (loaded_operand _ _ _ _ _ Rest Here Read)].
Qed.

Lemma rapid_transition : forall E pick x e y c K s, seen x -> framed x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  stacked K -> scoped K closed c -> rapid (Running c K s) x -> followed y.
Proof.
  intros * Here Frame Step Stack Code Run. inversion Run as [|u ev z Outside Goes On]; subst.
  - exact (normal_transition _ _ _ _ _ (restored _ _ _ Stack Frame Code) Here Step).
  - rewrite (Goes E pick) in Step. injection Step as _ ->. exact (InTransit _ _ _ _ Stack Code On).
Qed.

Lemma refused_transition : forall E pick x e y ex K s, seen x -> framed x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  stacked K -> rapid (Unwound ex K s) x -> followed y.
Proof.
  intros * Here Frame Step Stack Run. inversion Run as [|u ev z Outside Goes On]; subst.
  - refine (normal_transition _ _ _ _ _ _ Here Step).
    destruct Frame as [G [_ Rest]]. exists G. exact (conj Stack Rest).
  - rewrite (Goes E pick) in Step. injection Step as _ ->. exact (InRefusal _ _ _ _ Stack On).
Qed.

Lemma transition : forall E pick x e y, followed x -> seen x -> framed x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) -> followed y.
Proof.
  intros * Mode Here Frame Step. destruct Mode as [x Code|c K s Stack Project|c K s x Stack Code Goes|ex K s x Stack Refused].
  - exact (normal_transition _ _ _ _ _ Code Here Step).
  - destruct c; cbn [projecting] in Project; try contradiction.
    + destruct Project as (v & Read & Project). cbn [NativeUnrMachine.step perform] in Step.
      rewrite Read in Step. destruct v; injection Step as _ <-;
        first [apply finished|exact (InOperand _ _ _ Stack Project)].
    + cbn [NativeUnrMachine.step perform] in Step.
      destruct (lookup (root p) (memory s)) as [cl|] eqn:Look; [|injection Step as _ <-; apply finished].
      destruct (current p cl) eqn:Live; injection Step as _ <-; [|apply finished].
      specialize (Project _ eq_refl Live).
      destruct st; try exact (InOperand _ _ _ Stack Project).
      all: apply InCode; destruct Frame as (G & [_ Rest] & _); exists G;
        apply running_closed; [exact (conj Stack Rest)|exact Project].
    + injection Step as _ <-. apply InCode. destruct Frame as (G & [_ Rest] & _).
      eexists. eapply forget_birth. exact (declared_now G K s v k (conj Stack Rest) (Project s eq_refl Here)).
    + destruct Project as [-> [(p & w & cl & -> & Box & Found & Code)|(p & -> & Empty)]].
      * exact (rapid_transition _ _ _ _ _ _ _ _ Here Frame Step Stack Code
          (rapid_box _ _ _ _ _ _ Box Found)).
      * exact (refused_transition _ _ _ _ _ _ _ _ Here Frame Step Stack
          (rapid_empty _ _ _ _ Empty)).
    + injection Step as _ <-. apply finished.
  - exact (rapid_transition _ _ _ _ _ _ _ _ Here Frame Step Stack Code Goes).
  - exact (refused_transition _ _ _ _ _ _ _ _ Here Frame Step Stack Refused).
Qed.

Lemma destination : forall finish x, rapid finish x -> x = finish \/ before_check x.
Proof. intros * Reach. destruct Reach; [now left|now right]. Qed.

Lemma source_event : forall j args k K s, entry_number j = 321%positive ->
  followed (Running (Invoke j args k) K s) -> framed (Running (Invoke j args k) K s) ->
  recorded_argument (Some (lexical seen)) seen public args.
Proof.
  intros j args k K s Entry Follow Frame.
  assert (Go : lexical_normal (Running (Invoke j args k) K s) -> recorded_argument (Some (lexical seen)) seen public args).
  { intros (G & _ & src & (_ & _ & Source & _) & _). exact (Source Entry). }
  inversion Follow as [x H|c J t Stack Project|c J t x Stack Code Run|ex J t x Stack Run]; subst.
  - exact (Go H).
  - destruct Project as [-> _].
    assert (Number : entry_number 15 = 15%positive) by (vm_compute; reflexivity).
    rewrite Number in Entry. discriminate Entry.
  - destruct (destination _ _ Run) as [Same|Outside].
    + injection Same as <- <- <-. apply Go. exact (restored _ _ _ Stack Frame Code).
    + cbn [before_check] in Outside. rewrite Entry in Outside. discriminate Outside.
  - destruct (destination _ _ Run) as [Same|Outside]; [discriminate Same|].
    cbn [before_check] in Outside. rewrite Entry in Outside. discriminate Outside.
Qed.

Lemma source_at : forall j args k K s, entry_number j = 321%positive ->
  followed (Running (Invoke j args k) K s) -> framed (Running (Invoke j args k) K s) ->
  traced_argument (Some (lexical seen)) seen public args.
Proof.
  intros * Number Follow Frame Len r At.
  destruct (source_event _ _ _ _ _ Number Follow Frame Len r At)
    as [Public|(sc & env & e & Form & Scope & Origin)].
  - now left.
  - right. exists sc,env,e. exact (conj Form (conj Scope (forget_protection _ _ _ _ _ Origin))).
Qed.
End Analysis.

Definition passed_slot i r := exists p, r = RLoc p /\ argument_slot i p.

Lemma third_slot : forall i a b c d,
  arguments i = [a;b;c;d] ->
  argument_slot i (snd (install (installation (store_at i) [a;b]) c)).
Proof.
  intros * Args. destruct c as [v|p|p].
  - right. unfold materialized, placed. rewrite Args. destruct a,b,d; cbn [installation fold_left fst snd install root at_cell next]; lia.
  - left. exists p,[]. rewrite Args. split; [left; now right; right; left|].
    split; [reflexivity|now rewrite app_nil_r].
  - left. exists p,[]. rewrite Args. split; [right; now right; right; left|].
    split; [reflexivity|now rewrite app_nil_r].
Qed.

Section Launch.
Variables (seen : config -> Prop) (i : invocation).
Local Instance launch_view : traversal := TraceAt seen (passed_slot i) (Some (lexical seen)).
Local Instance launch_watch : monitor := BeforeEvidence.

Definition setup x := exists c K s, stacked K /\ scoped K closed c /\ rapid (Running c K s) x.

Lemma before_setup : forall x e y, before_check x ->
  (forall E pick, NativeUnrMachine.step E enter open pick x = Some (e,y)) -> setup y -> setup x.
Proof.
  intros * Apart One (c & K & s & Stack & Code & Trace).
  exists c,K,s. exact (conj Stack (conj Code (Next _ _ _ _ Apart One Trace))).
Qed.

Lemma public_step : forall x e y,
  (match x with Running (Invoke _ _ _) _ _ => False | _ => True end) ->
  (forall E pick, NativeUnrMachine.step E enter open pick x = Some (e,y)) -> setup y -> setup x.
Proof.
  intros * No. apply before_setup. destruct x as [c K s| |]; try exact I. destruct c; try exact I. contradiction.
Qed.

Lemma public_stack : forall k K, retiring k K -> stacked K /\ forall r, scoped K closed (k r).
Proof.
  intros * Ret. induction Ret as [|k K a Ret [S H]].
  - split; [exact (conj (fun _ => I) I)|intros; exact I].
  - exact (conj (conj I S) H).
Qed.

Lemma focused_body : forall x y z u, argument_slot i z ->
  respects (bound_body x y z u).
Proof.
  intros * Slot. unfold bound_body. apply (public_result seen (passed_slot i) (Some (lexical seen)) _ z).
  - repeat (apply linked_cons; [|exact I]). apply linked_empty.
  - eexists; right; reflexivity.
  - exists z. split; [reflexivity|exact Slot].
Qed.

Lemma public_launch : forall a b c d fs gs hs ls,
  arguments i = [a;b;c;d] ->
  below (next (store_at i)) (memory (store_at i)) ->
  argument_is (store_at i) (VObj C_Context fs) a ->
  argument_is (store_at i) (VObj C_Proposition gs) b ->
  argument_is (store_at i) (VObj C_ProofTerm hs) c ->
  argument_is (store_at i) (VObj C_CoreLimits ls) d ->
  setup (Running (Invoke KernelEntry.entry_point [a;b;c;d] Return) [] (store_at i)).
Proof.
  intros * Args Below A B C D.
  eapply before_setup; [reflexivity|intros; reflexivity|]. rewrite top_enter, top_arguments.
  refine (reference_path setup _ _ _ _ _ _ _ public_step Below A Public _).
  pose proof (third_slot i a b c d Args) as Slot.
  unfold installation in Slot. cbn [fold_left] in Slot.
  destruct (install (store_at i) a) as [s1 x]. cbn [fst] in Slot. intros k1 K1 R1 B1 E1 F1.
  refine (reference_path setup _ _ _ _ _ _ _ public_step B1 (argument_extended _ _ _ _ E1 B) R1 _).
  destruct (install s1 b) as [s2 y]. cbn [fst] in Slot. intros k2 K2 R2 B2 E2 F2.
  pose proof (extends_trans _ _ _ E1 E2) as Ext2.
  refine (reference_path setup _ _ _ _ _ _ _ public_step B2 (argument_extended _ _ _ _ Ext2 C) R2 _).
  destruct (install s2 c) as [s3 z]. cbn [snd] in Slot. intros k3 K3 R3 B3 E3 F3.
  pose proof (extends_trans _ _ _ Ext2 E3) as Ext3.
  refine (reference_path setup _ _ _ _ _ _ _ public_step B3 (argument_extended _ _ _ _ Ext3 D) R3 _).
  destruct (install s3 d) as [s4 u]. intros k4 K4 R4 B4 E4 F4.
  destruct (public_stack _ _ R4) as [Stack Done].
  exists (bound_body x y z u k4),K4,s4.
  exact (conj Stack (conj (focused_body x y z u Slot _ _ Done) (Present _))).
Qed.

End Launch.

Lemma initially : forall seen i, owed i -> followed seen (passed_slot i) (launched i (symbol i)).
Proof.
  intros seen i Ow. destruct (NativeUnrBufferDefinitions.split_call i) as [Define|Check].
  - apply InCode. eexists. apply (@begun_in (TraceAt seen (passed_slot i) (Some (lexical seen))) BeforeEvidence startable i Ow).
    destruct i; first [contradiction|reflexivity].
  - assert (Setup : setup seen i (launched i (symbol i))).
    { pose proof (checking_ready _ Check Ow) as Ready.
      destruct i as [c im|x|c im|x]; try contradiction.
      - destruct Ready as (B & A & C & D & L & _). exact (public_launch seen (NativeUnrTarget.Check c im) _ _ _ _ _ _ _ _ eq_refl B A C D L).
      - destruct Ready as [(B & A & C & D & L & _) _]. exact (public_launch seen (NativeUnrTarget.CheckGap c im) _ _ _ _ _ _ _ _ eq_refl B A C D L). }
    destruct Setup as (c & K & s & Stack & Code & Path).
    exact (InTransit _ _ _ _ _ _ Stack Code Path).
Qed.

Definition point := (O.ghost * drawing)%type.
Definition path_edge := point -> point -> Prop.
Definition on_path (path : path_edge) x :=
  exists G sigma after, path (G,(sigma,x)) after.
Definition linear i target (path : path_edge) :=
  (forall u v, path u v -> led i (fst u) (snd u) /\
     History.advances i u v /\ History.follows i v target) /\
  (forall u v x y, path u v -> path x y ->
     u = x \/ History.follows i v x \/ History.follows i y u).
Lemma extend_path : forall i target next path,
  linear i target path -> led i (fst target) (snd target) -> History.advances i target next ->
  linear i next (fun u v => path u v \/ u = target /\ v = next).
Proof.
  intros * [Along Order] Run Edge. split.
  - intros u v [There|[-> ->]].
    + destruct (Along _ _ There) as [Start [First Tail]].
      exact (conj Start (conj First (rt_trans _ _ _ _ _ Tail (rt_step _ _ _ _ Edge)))).
    + exact (conj Run (conj Edge (rt_refl _ _ _))).
  - intros u v x y [A|[-> ->]] [B|[-> ->]].
    + exact (Order _ _ _ _ A B).
    + right. left. exact (proj2 (proj2 (Along _ _ A))).
    + right. right. exact (proj2 (proj2 (Along _ _ B))).
    + now left.
Qed.

(* Record one linear prefix. In particular neither an allocation nor
   a load may be taken from a different ordering of the operands. *)
Definition tracked i G d path :=
  linear i (G,d) path /\
  forall (seen : config -> Prop), (forall x, on_path path x -> seen x) ->
    followed seen (passed_slot i) (snd d).

Definition checked_prefix i G d path (P : config -> Prop) :=
  tracked i G d path /\ forall x, on_path path x -> P x.

(* Stop at the first event that fails a decidable property. The prefix
   ending at that event carries both the source derivation and the
   property of all earlier events, on the very same execution. *)
Theorem on_prefix_until : forall (P : config -> Prop) i G d,
  (forall x, P x \/ ~ P x) -> owed i -> led i G d ->
  (exists path, checked_prefix i G d path P) \/
  exists H sigma x path, led i H (sigma,x) /\ checked_prefix i H (sigma,x) path P /\
    ~ P x /\ History.follows i (H,(sigma,x)) (G,d).
Proof.
  intros * Dec Ow Run. induction Run as [sigma|G [sigma x] a e d Run IH Step].
  - left. exists (fun _ _ => False). split.
    + split; [split; intros; contradiction|]. intros seen Before. exact (initially seen i Ow).
    + intros z (H & tau & y & There). contradiction.
  - assert (Edge : History.advances i (G,(sigma,x)) (ghosted G x,d)).
    { split; [reflexivity|now exists a,e]. }
    destruct IH as [(path & [Whole Prev] & All)|(H & tau & z & path & At & Ok & Bad & Tail)].
    2: { right. exists H,tau,z,path. refine (conj At (conj Ok (conj Bad _))).
         eapply rt_trans; [exact Tail|apply rt_step; exact Edge]. }
    destruct (Dec x) as [Ok|Bad].
    2: { right. exists G,sigma,x,path. exact (conj Run (conj (conj (conj Whole Prev) All)
             (conj Bad (rt_step _ _ _ _ Edge)))). }
    left. eexists. split; [split; [exact (extend_path _ _ _ _ Whole Run Edge)|]|].
    2: { intros z (H & tau & y & [There|[Eq _]]).
         - apply All. now exists H,tau,y.
         - injection Eq as _ _ ->. exact Ok. }
    intros seen Before. specialize (Prev seen).
    assert (Start : followed seen (passed_slot i) x).
    { apply Prev. intros z (H & tau & y & There). apply Before.
      exists H,tau,y. now left. }
    assert (Here : seen x).
    { apply Before. exists G,sigma,(ghosted G x,d). right. now split. }
    pose proof (frames_along _ _ _ Ow Run) as Frame.
    unfold stepping, pace in Step. cbn [snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as <- <-.
    exact (transition _ _ _ _ _ _ _ Start Here Frame One).
Qed.

Theorem on_prefix : forall i G d, owed i -> led i G d ->
  exists path, linear i (G,d) path /\
    forall (seen : config -> Prop), (forall x, on_path path x -> seen x) -> followed seen (passed_slot i) (snd d).
Proof.
  intros * Ow Run.
  destruct (on_prefix_until (fun _ => True) _ _ _ (fun _ => or_introl I) Ow Run)
    as [(path & Tr & _)|(H & tau & z & path & _ & _ & Bad & _)].
  - now exists path.
  - contradiction.
Qed.

Section HistoryOfArguments.
Variables (i : invocation) (target : O.ghost * drawing).
Definition earlier x :=
  exists G sigma after, led i G (sigma,x) /\
    History.advances i (G,(sigma,x)) after /\ History.follows i after target.

Theorem prefix : forall G d, owed i -> led i G d ->
  History.follows i (G,d) target -> followed earlier (passed_slot i) (snd d).
Proof.
  intros * Ow Run Tail. destruct (on_prefix _ _ _ Ow Run) as (path & [Along _] & Trace).
  apply Trace. intros x (H & sigma & y & There). exists H,sigma,y.
  destruct (Along _ _ There) as [Start [Edge Rest]].
  exact (conj Start (conj Edge (rt_trans _ _ _ _ _ Rest Tail))).
Qed.
End HistoryOfArguments.

Theorem observed_operand : forall i G sigma j args k K s, owed i ->
  led i G (sigma,Running (Invoke j args k) K s) -> entry_number j = 321%positive ->
  let target := Selection.positioned G sigma (Invoke j args k) K s in
  traced_argument (Some (lexical (earlier i target))) (earlier i target) (passed_slot i) args.
Proof.
  intros * Ow Run Entry target.
  exact (source_at _ _ _ _ _ _ _ Entry (prefix i target G _ Ow Run (rt_refl _ _ _))
    (frames_along _ _ _ Ow Run)).
Qed.

Theorem actual_operand : forall i G sigma j args k K s, owed i ->
  led i G (sigma,Running (Invoke j args k) K s) -> entry_number j = 321%positive ->
  let target := Selection.positioned G sigma (Invoke j args k) K s in
  source_argument (earlier i target) (passed_slot i) args.
Proof.
  intros * Ow Run Entry target Size r At.
  destruct (observed_operand _ _ _ _ _ _ _ _ Ow Run Entry Size r At)
    as [Public|(sc & env & e & Form & _ & Source)].
  - now left.
  - right. exists sc,env,e. exact (conj Form Source).
Qed.

(* A recursive invocation has a concrete earlier evaluation of its
   fifth expression. If this evaluation starts from a supplied Box,
   the exact result below includes both the path and the field value. *)
Lemma exact_box : forall M b v r,
  fetch M b = Some (box v) -> opens_box M b r ->
  exists q, r = RLoc q /\ projects b q /\ fetch M q = Some v.
Proof.
  intros * Get Open. destruct (Open _ Get) as (cl & Here & ->).
  exists (extend (generation cl) (NativeCxxValue.member b F_own) POwn).
  split; [reflexivity|]. split.
  - split; [reflexivity|]. exists [PField F_own; POwn].
    cbn [extend NativeCxxValue.member NativeCxxValue.path]. now rewrite <- app_assoc.
  - refine (fetch_extend M (NativeCxxValue.member b F_own) POwn (VUniq (Some v)) v cl Here _ eq_refl).
    exact (fetch_member M b F_own _ _ Get eq_refl).
Qed.

Lemma as_premise : forall e sc, argument_form e = true -> Premise.fifth_form 321 sc e = true.
Proof.
  intros e sc Form. unfold argument_form in Form.
  repeat lazymatch type of Form with
  | (match ?e with _ => _ end) = _ => destruct e; try discriminate Form
  end.
  - apply andb_prop in Form as [X F]. apply String.eqb_eq in X,F. subst. reflexivity.
  - apply andb_prop in Form as [N Tag]. apply andb_prop in N as [Name Field].
    destruct (NativeUnrBufferPremiseText.no_indirect _ sc Name) as [Token [Iter _]].
    unfold Premise.fifth_form, Premise.ordinary, Premise.data_field.
    rewrite Token,Iter,Field,Tag. reflexivity.
Qed.

Lemma supplied_result : forall env e M r p v,
  argument_form e = true -> Premise.supplied_by M env e p v ->
  (forall b, source_box env e M b -> opens_box M b r) ->
  exists q, r = RLoc q /\ projects p q /\ fetch M q = Some v.
Proof.
  intros * Form Has Source. destruct Has as [p v B Get|p v B Get|x f a p g v B Ptr F Get].
  - discriminate.
  - destruct (exact_box _ _ _ _ Get (Source _ (ex_intro _ p (conj B eq_refl)))) as (q & R & Sub & At).
    exact (ex_intro _ q (conj R (conj (Premise.field_projects _ _ _ Sub) At))).
  - assert (Path : source_box env (EUn UDeref (EArrow (EId x []) f)) M (NativeCxxValue.member p g)).
    { exists a,p,g. exact (conj B (conj Ptr (conj F eq_refl))). }
    destruct (exact_box _ _ _ _ Get (Source _ Path)) as (q & R & Sub & At).
    exact (ex_intro _ q (conj R (conj (Premise.field_projects _ _ _ Sub) At))).
Qed.

Definition recursive_operand_at i target proof :=
  exists sc env e K s h,
    source_named env e /\ Premise.fifth_form 321 sc e = true /\
    earlier i target (Running (evaluated sc env e h) K s) /\
    forall p v, Premise.supplied_by (memory s) env e p v ->
      projects p proof /\ fetch (memory s) proof = Some v.

Definition witnessed i target env e x :=
  exists H tau y path, linear i target path /\ path (H,(tau,x)) y /\
    argument_form e = true /\ lexical (on_path path) env e.

Lemma before_target : forall i target env e x, witnessed i target env e x -> earlier i target x.
Proof.
  intros * (H & tau & y & path & [Along _] & There & _). exists H,tau,y. exact (Along _ _ There).
Qed.

Definition witnessed_operand i target proof :=
  exists sc env e K s h,
    source_named env e /\ Premise.fifth_form 321 sc e = true /\
    witnessed i target env e (Running (evaluated sc env e h) K s) /\
    forall p v, Premise.supplied_by (memory s) env e p v ->
      projects p proof /\ fetch (memory s) proof = Some v.

Theorem parent_operand : forall i target proof, owed i ->
  Selection.proof_parameter i target proof ->
  argument_slot i proof \/ witnessed_operand i target proof.
Proof.
  intros * Ow (first & arg & (G & sigma & j & args & k & J & t &
    Run & _ & Entry & Size & Position & Edge & Tail) & Bound).
  destruct (on_prefix _ _ _ Ow Run) as (path & [Along Order] & Trace).
  destruct (source_at _ _ _ _ _ _ _ Entry (Trace (on_path path) (fun _ H => H))
    (frames_along _ _ _ Ow Run) Size arg Position)
    as [(q & -> & Slot)|(sc & env & e & Form & Lex & Name & K & s & h & Seen & Source)].
  - left. cbn [Selection.bound_at] in Bound. now subst.
  - right. exists sc,env,e,K,s,h. split; [exact Name|].
    split; [exact (as_premise _ _ Form)|]. split.
    + destruct Seen as (H & tau & y & There). exists H,tau,y,path.
      split; [|exact (conj There (conj Form Lex))]. split; [|exact Order].
      intros u v Hit. destruct (Along _ _ Hit) as [Le [Start Path]].
      split; [exact Le|]. split; [exact Start|].
      eapply rt_trans; [exact Path|]. eapply rt_trans; [apply rt_step; exact Edge|exact Tail].
    + intros p v Has. destruct (supplied_result _ _ _ _ _ _ Form Has Source) as (q & -> & Sub & Read).
      cbn [Selection.bound_at] in Bound. subst. exact (conj Sub Read).
Qed.

Theorem parameter_operand : forall i target proof, owed i ->
  Selection.proof_parameter i target proof ->
  argument_slot i proof \/ recursive_operand_at i target proof.
Proof.
  intros * Ow Param. destruct (parent_operand _ _ _ Ow Param)
    as [Slot|(sc & env & e & K & s & h & Names & Form & Seen & Result)].
  - now left.
  - right. exists sc,env,e,K,s,h.
    exact (conj Names (conj Form (conj (before_target _ _ _ _ _ Seen) Result))).
Qed.

Theorem operand_at_load : forall i G sigma q h K s v p n k,
  owed i -> led i G (sigma,Running (Load (NativeCxxValue.member q F_facts) h) K s) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v ->
  h v = Invoke 95 [RLoc p;n] k ->
  let target := Selection.positioned G sigma (Load (NativeCxxValue.member q F_facts) h) K s in
  exists proof, NativeUnrBufferEvidence.selected (memory s) proof q /\
    (argument_slot i proof \/ recursive_operand_at i target proof).
Proof.
  intros * Ow Le Read Call target.
  destruct (Selection.parameter_at_load _ _ _ _ _ _ _ _ _ _ _ Ow Le Read Call)
    as (proof & Pick & Param).
  exists proof. exact (conj Pick (parameter_operand _ _ _ Ow Param)).
Qed.

(* Any counterexample at a growing reserve would have to pass
   through a recursive operand. No public call can produce it. *)
Theorem reserve_witnessed : forall i G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists proof q v h sc env e J t ret,
    let target := Selection.positioned G sigma (Load (NativeCxxValue.member q F_facts) h) K s in
    led i G (snd target) /\ fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ h v = Invoke 95 [RLoc p;RVal (VSize m)] k /\
    NativeUnrBufferEvidence.selected (memory s) proof q /\
    NativeUnrBufferSelected.lost i (memory s) proof /\
    source_named env e /\ Premise.fifth_form 321 sc e = true /\
    witnessed i target env e (Running (evaluated sc env e ret) J t) /\
    forall a w, Premise.supplied_by (memory t) env e a w ->
      projects a proof /\ fetch (memory t) proof = Some w /\ ~ argument_slot i a.
Proof.
  intros * Check Ow (Run & _ & _ & _ & _ & _ & [_ (q & v & h & Ld & Read & Count & Call & _)] & No).
  destruct (Selection.parameter_at_load _ _ _ _ _ _ _ _ _ _ _ Ow Ld Read Call) as (proof & Pick & Param).
  pose proof (parent_operand _ _ _ Ow Param) as Origin.
  pose proof (NativeUnrBufferSelected.selected_capacity _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Pick Read Count) as Room.
  rewrite No in Room.
  assert (Lost : NativeUnrBufferSelected.lost i (memory s) proof).
  { split; intro H; [specialize (Room (or_introl H))|specialize (Room (or_intror H))]; discriminate. }
  destruct Origin as [Slot|(sc & env & e & J & t & ret & Name & Form & Before & Result)].
  - contradiction (proj1 Lost Slot).
  - exists proof,q,v,h,sc,env,e,J,t,ret.
    refine (conj Ld (conj Read (conj Count (conj Call (conj Pick (conj Lost
      (conj Name (conj Form (conj Before _))))))))).
    intros a w Supply. destruct (Result _ _ Supply) as [Path Value].
    split; [exact Path|]. split; [exact Value|]. intros Slot.
    exact (proj1 Lost (NativeUnrBufferSelected.projected_slot _ _ _ Slot Path)).
Qed.

Theorem reserve_recursive : forall i G sigma p k K s m, checking i -> owed i ->
  NativeUnrBufferFields.reserve_target i G sigma p k K s m ->
  exists proof q v h sc env e J t ret,
    let target := Selection.positioned G sigma (Load (NativeCxxValue.member q F_facts) h) K s in
    led i G (snd target) /\ fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ h v = Invoke 95 [RLoc p;RVal (VSize m)] k /\
    NativeUnrBufferEvidence.selected (memory s) proof q /\
    NativeUnrBufferSelected.lost i (memory s) proof /\
    source_named env e /\ Premise.fifth_form 321 sc e = true /\
    earlier i target (Running (evaluated sc env e ret) J t) /\
    forall a w, Premise.supplied_by (memory t) env e a w ->
      projects a proof /\ fetch (memory t) proof = Some w /\ ~ argument_slot i a.
Proof.
  intros * Check Ow Bad.
  destruct (reserve_witnessed _ _ _ _ _ _ _ _ Check Ow Bad)
    as (proof & q & v & h & sc & env & e & J & t & ret & Ld & Read & Count & Call &
      Pick & Lost & Name & Form & Before & Result).
  exists proof,q,v,h,sc,env,e,J,t,ret.
  exact (conj Ld (conj Read (conj Count (conj Call (conj Pick (conj Lost
    (conj Name (conj Form (conj (before_target _ _ _ _ _ Before) Result))))))))).
Qed.
