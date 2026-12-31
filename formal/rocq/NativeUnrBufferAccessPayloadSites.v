(* The seven captured FrameBuffer pushes use guarded data members,
   a range variable's member, and a single Assumption aggregate. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine
  NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeCxxInteger NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrMarks NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin
  NativeUnrBufferReview NativeUnrBufferStack NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferCountOrigin NativeUnrBufferLinks NativeUnrBufferOrigins NativeUnrBufferDirect
  NativeUnrBufferLexical NativeUnrBufferSelectorPointer NativeUnrBufferCounts
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessSteps
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessBuiltins NativeUnrBufferAccessControl
  NativeUnrBufferOperandOrigin NativeUnrBufferOperandHistory NativeUnrBufferFactRows
  NativeUnrBufferGeneration NativeUnrBufferRecovery NativeUnrBufferRepairShape
  NativeUnrBufferDamage NativeUnrBufferExchangeRoots
  NativeUnrBufferAccessPayload.
From CppL Require NativeCxxUnitRules.
From CppL Require NativeUnrBufferFactPath NativeUnrRun NativeUnrSource NativeUnrLibrary NativeUnrBufferSelected NativeUnrBufferWholeUses.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition pushed_args (e : expr) := match e with
  | ECall (EMember (EId x _) m) args =>
      if String.eqb m "push_back" && existsb (String.eqb x) ["locals";"facts";"assumptions"]
      then [args] else []
  | _ => [] end.
Definition pushed (row : positive * func) := flat_map pushed_args (function_expressions (snd row)).
Definition assumption_term := EBraced (TyName "Assumption" [])
  [EUn UDeref (EArrow (EId "implication" []) "premise"); ECall (EMember (EId "locals" []) "size") []].
Definition fact_term := EMember (EId "fact" []) "proposition".

Lemma pushed_terms : flat_map pushed kernel_functions =
  [[EArrow (EId "quantified" []) "binder"]; [EArrow (EId "existential" []) "binder"];
   [EArrow (EId "branch" []) "type"]; [fact_term]; [EArrow (EId "transport" []) "type"];
   [EArrow (EId "quantified" []) "binder"]; [assumption_term]].
Proof. vm_compute. reflexivity. Qed.

Definition arrow_site x f g :=
  String.eqb x "std::is_same_v" = false /\
  iterator_here marks check_scope (EId x []) = false /\
  intern kernel_names f = Some g /\ member_of f (reference_fields kernel_tables) = false.

Theorem push_site_form : forall j body receiver ts args, kernel_function j = Some body ->
  In (ECall (EMember (EId receiver ts) "push_back") args) (function_expressions body) ->
  In receiver ["locals";"facts";"assumptions"] ->
  args = [fact_term] \/ args = [assumption_term] \/
  exists x f g, args = [EArrow (EId x []) f] /\ arrow_site x f g /\ String.eqb x "fact" = false.
Proof.
  intros * Found Here Name.
  assert (Listed : existsb (String.eqb receiver) ["locals";"facts";"assumptions"] = true).
  { apply existsb_exists. exists receiver. split; [exact Name|apply String.eqb_refl]. }
  assert (Site : In args (flat_map pushed kernel_functions)).
  { apply in_flat_map. exists (j,body). split; [exact (proj1 (NativeUnrBufferWholeUses.function_uses _ _ Found))|].
    unfold pushed. apply in_flat_map. eexists. split; [exact Here|].
    unfold pushed_args. rewrite String.eqb_refl, Listed. now left. }
  rewrite pushed_terms in Site.
  destruct Site as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
    try solve [now left|right; now left].
  all: right; right; eexists _,_,_; split; [reflexivity|].
  all: split; [|reflexivity].
  all: unfold arrow_site; split; [reflexivity|]; split; [vm_compute; reflexivity|];
    split; [vm_compute; reflexivity|vm_compute; reflexivity].
Qed.

Definition guarded_field i z env x :=
  exists a h origin, source_binding env x (at_cell a) /\
    allocation i z a (VPtr origin) h /\ guarded_pointer h /\
    (forall p, origin = Some p -> argument_slot i p).

Lemma guarded_origin : forall i target path proof env x,
  linear i target path -> argument_slot i proof ->
  pointer_local (on_path path) proof env x -> guarded_field i target env x.
Proof.
  intros * [Along _] Slot (a & origin & Bound & Chosen).
  pose proof Chosen as (n & t & j & w & K & k & s & h & _ & _ & _ & _ &
    b & _ & (G & sigma & [H d] & Seen) & Time & Guard).
  exists a,h,origin. split; [exists RPtr; now left|]. split.
  - destruct (Along _ _ Seen) as (Run & [Eq (resp & e & Edge)] & Rest).
    exists G,sigma,K,b. split; [exact Run|]. split; [exact Time|].
    cbn [fst snd] in Eq,Edge. subst H a. injection Edge as _ <-. exact Rest.
  - split; [exact Guard|]. intros p ->.
    exact (NativeUnrBufferSelected.projected_slot _ _ _ Slot
      (NativeUnrBufferFactPath.node_projection _ _ _ _ Chosen)).
Qed.

Theorem arrow_argument : forall i G sigma K s env x f g k,
  let c := evaluated check_scope env (EArrow (EId x []) f) k in
  checking i -> owed i -> led i G (sigma,Running c K s) ->
  arrow_site x f g -> guarded_field i (G,(sigma,Running c K s)) env x ->
  exists q,
  argument_slot i q /\ led i G (sigma,Running (k (RLoc q)) K s).
Proof.
  intros i G sigma K s env x f g k c Check Ow Run (Plain & Iter & Name & Ref)
    (a & h & origin & Bound & Born & Guard & Slot).
  assert (Code : c = Text.arrow (arrows kernel_tables) (RLoc (at_cell a))
    (fun r => Text.field_access false g r k)).
  { unfold c,evaluated. cbn [Text.eval]. rewrite Plain,Iter,Name,Ref.
    unfold Text.variable_named. destruct Bound as (t & [Eq|Eq]); rewrite Eq; reflexivity. }
  rewrite Code in Run. unfold Text.arrow, L.sequel, L.read, L.load in Run.
  destruct (NativeUnrBufferDirect.read_next _ _ _ _ _ _ _ Check Ow Run)
    as (v & Read & First).
  destruct (selector_read _ _ _ _ _ _ _ Check Ow Born eq_refl Read) as [Shape|Bad].
  2: { exact (False_rect _ (protected_selector _ _ _ _ _ Check Ow Guard Bad)). }
  assert (Next : led i G (sigma,Running
    (L.pointee (RLoc (at_cell a)) (fun l => k (RLoc (NativeCxxValue.member l g)))) K s)).
  { destruct Shape as [Container|[->| ->]]; [destruct v; try contradiction| |]; exact First. }
  unfold L.pointee,L.sequel,L.read,L.load in Next.
  destruct (NativeUnrBufferDirect.read_next _ _ _ _ _ _ _ Check Ow Next)
    as (w & Fetch & Last).
  rewrite Read in Fetch. injection Fetch as <-.
  destruct Shape as [Container|[->| ->]]; [destruct v; try contradiction|destruct origin as [p|]|].
  all: try solve [exists (NativeCxxValue.member p g); split; [|exact Last];
    eapply NativeUnrBufferSelected.projected_slot; [exact (Slot _ eq_refl)|];
    split; [reflexivity|now exists [PField g]]].
  all: exact (False_rect _ (checking_fault _ _ _ _ _ _ Access Check Ow Last eq_refl)).
Qed.

Theorem fact_argument : forall i env q, source_binding env "fact" q -> argument_slot i q ->
  evaluated check_scope env fact_term = L.done (RLoc (NativeCxxValue.member q F_proposition)) /\
  argument_slot i (NativeCxxValue.member q F_proposition).
Proof.
  intros * Bound Slot. split.
  - exact (eval_named_slot _ _ fact_term "fact" (Some F_proposition) _ eq_refl Bound).
  - eapply NativeUnrBufferSelected.projected_slot; [exact Slot|].
    split; [reflexivity|now exists [PField F_proposition]].
Qed.

Lemma two_fields : forall c f g x y, payload x -> payload y ->
  payload (VObj c [(f,x);(g,y)]).
Proof.
  intros * X Y [|st tail] w Get; [now injection Get as <-|].
  destruct st; try discriminate Get.
  cbn [path_get step_get field_get] in Get.
  destruct (Pos.eqb _ _); [exact (X _ _ Get)|].
  destruct (Pos.eqb _ _); [exact (Y _ _ Get)|discriminate Get].
Qed.

Lemma integer_field : forall layout n k x y,
  coerce layout n (RInt k) x = Some y -> payload y.
Proof.
  intros layout [|n] k x y Convert; [discriminate Convert|].
  pose proof (NativeCxxUnitRules.coerce_fixed _ _ _ _ _ Convert 0) as Test.
  pose proof (NativeCxxUnitRules.coerce_not_braced _ _ _ _ _ Convert) as No.
  destruct y; try discriminate Test; try solve [exfalso; eapply No; reflexivity].
  all: intros [|st tail] w Read; [now injection Read as <-|destruct st; discriminate Read].
Qed.

Lemma assumption_payload : forall n p d w, payload p ->
  coerce kernel_layout n (RClass 82%positive) (VInit [p;d]) = Some w ->
  payload w.
Proof.
  intros [|n] p d w Tree Convert; [discriminate Convert|].
  assert (Layout : kernel_layout 82%positive =
    Some [(F_proposition,RClass C_Proposition,None);
          (199%positive,RInt (KU 64),Some (VInt (KU 64) 0))]) by (vm_compute; reflexivity).
  cbn [coerce] in Convert. rewrite Layout in Convert.
  destruct (coerce kernel_layout n (RClass C_Proposition) p) as [x|] eqn:First;
    [|discriminate Convert].
  destruct (coerce kernel_layout n (RInt (KU 64)) d) as [y|] eqn:Second;
    [|discriminate Convert].
  injection Convert as <-. apply two_fields.
  - exact (payload_class _ _ _ _ _ Tree First).
  - exact (integer_field _ _ _ _ _ Second).
Qed.

Section Assembly.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation yields := (delivers i a n).
Local Abbreviation gives := (permitted_result i a).
Definition carried v := permitted_value i a v /\ payload v.

Lemma slot_load : forall q, read_place i a q -> argument_slot i q ->
  yields (L.load q) carried.
Proof.
  intros q [See Other] Slot K k Catch Next s G sigma Try.
  change (pending i a n G sigma (Running (Load q k) K s)) in Try.
  assert (Clear : forall p, reads_writes (Load q k) p -> root p <> a).
  { intros p [-> Whole]. exact (Other Whole). }
  destruct (continue_command _ _ _ _ _ _ _ _ Try Clear I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  apply (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le)) in Pending.
  cbn [perform] in Step.
  destruct (fetch (memory s) q) as [v|] eqn:Read;
    [|injection Step as _ <-; exact (no_stop _ _ _ _ _ _ Pending)].
  destruct Try as (Check & Ow & _ & _ & Run & Heap & _).
  assert (Good : carried v).
  { exact (conj (permitted_fetch i _ (permit_plain i a) _ _ _ _ _ Heap See Read)
      (argument_payload _ _ _ _ _ _ _ _ Check Ow Run Slot Read)). }
  destruct v; injection Step as _ <-;
    first [exact (no_stop _ _ _ _ _ _ Pending)|exact (Next _ Good s _ _ Pending)].
Qed.

Lemma payload_obtain : forall r, gives r ->
  (match r with RVal v => payload v | RLoc q => argument_slot i q | RMove _ => False end) ->
  yields (L.obtain r) carried.
Proof.
  intros [v|q|q] Good Source; [apply done_result; exact (conj Good Source)| |contradiction].
  eapply bind_result; [exact (slot_load _ Good Source)|].
  intros v Value K k Catch Next. unfold L.copy, L.sequel.
  destruct (copying v).
  - destruct (owns_storage v); [apply protect_acquire; [exact Catch|]|]; exact (Next _ Value).
  - apply protect_acquire; [exact Catch|apply protect_raise; exact Catch].
  - apply protect_fault.
Qed.

Theorem assumption_program : forall premise count, gives premise -> gives count ->
  (match premise with RVal v => payload v | RLoc q => argument_slot i q | RMove _ => False end) ->
  yields (Text.constructed kernel_layout kernel_tables (RClass 82%positive) true [premise; count]) carried.
Proof.
  intros * First Last Source.
  assert (Code : Text.constructed kernel_layout kernel_tables (RClass 82%positive) true [premise; count] =
    L.sequel (L.obtain premise) (fun v =>
      L.sequel (L.obtain count) (fun d =>
        L.initialize kernel_layout (RClass 82%positive) (VInit [v;d])))) by reflexivity.
  rewrite Code. eapply bind_result; [exact (payload_obtain _ First Source)|].
  intros v [V Tree]. eapply bind_result; [apply obtain_result; exact Last|].
  intros d D. cbn [L.initialize]. apply given_result. intros w Convert.
  split; [|exact (assumption_payload _ _ _ _ Tree Convert)].
  eapply permitted_conversion; [exact Convert|].
  apply initial_values. now constructor; [|constructor].
Qed.
End Assembly.

Lemma slot_facts : forall i G sigma c K s q v, checking i -> owed i ->
  led i G (sigma,Running c K s) -> argument_slot i q ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v ->
  facts_kind v = true.
Proof.
  intros * Check Ow Run Slot Get.
  assert (Field : argument_slot i (NativeCxxValue.member q F_facts)).
  { eapply NativeUnrBufferSelected.projected_slot; [exact Slot|].
    split; [reflexivity|now exists [PField F_facts]]. }
  destruct (facts_kind v) eqn:Bad; [reflexivity|].
  destruct (projection_loss _ _ _ _ _ _ _ facts_kind _ Check Ow Run Field
    (or_introl eq_refl) Get Bad (placed_rows_kind _ _ Check Ow Slot))
    as (H & tau & f & J & D & sig & p & r & h & L & t & N &
      _ & _ & Here & Root & Put & Before & After & _).
  exact (eq_trans (eq_sym After)
    (argument_preserved _ _ _ _ _ _ _ _ _ _ _ Check Ow Here Root Field (or_introl eq_refl) Put Before)).
Qed.

Theorem fact_source : forall i target path proof env, checking i -> owed i ->
  linear i target path -> argument_slot i proof -> watched (on_path path) proof env "fact" ->
  exists b, source_binding env "fact" b /\ argument_slot i b.
Proof.
  intros * Check Ow Whole Slot (b & Bind & a & picked & Chosen & Reference).
  exists b. split; [exists (RClass C_ArithmeticFact); now right|].
  destruct Reference as (h & K & s & v & (G & sigma & y & There) & Read & NonNull & Other & Result).
  pose proof Chosen as (n & t & j & w & J & call & start & k & _ & _ & _ & _ &
    r & _ & Begin & Bound & Guard).
  pose proof (born_before_read i target path G sigma a h K s y (VPtr picked) k
    Check Ow Whole There (ex_intro _ J (ex_intro _ r (conj Begin Bound)))) as Alloc.
  destruct (selector_read _ _ _ _ _ _ _ Check Ow Alloc eq_refl Read)
    as [[Container|[->| ->]]|Bad]; [contradiction| |contradiction|].
  2: { exact (False_rect _ (protected_selector _ _ _ _ _ Check Ow Guard Bad)). }
  destruct picked as [p|]; [|contradiction].
  destruct (Result p eq_refl) as (h' & K' & s' & row & (G' & sig & dst & On) & Get & Pos).
  pose proof (NativeUnrBufferSelected.projected_slot _ _ _ Slot
    (NativeUnrBufferFactPath.node_projection _ _ _ _ Chosen)) as Parent.
  pose proof (proj1 (proj1 Whole _ _ On)) as Lead.
  pose proof (slot_facts _ _ _ _ _ _ _ _ Check Ow Lead Parent Get) as Shape.
  destruct row; try discriminate Shape.
  destruct Pos as (idx & _ & Root & At).
  eapply NativeUnrBufferSelected.projected_slot; [exact Parent|]. split; [exact Root|].
  exists [PField F_facts;PIdx idx].
  cbn [NativeCxxValue.member NativeCxxValue.path] in At. now rewrite <- app_assoc in At.
Qed.

(* Preserve the result right across the exact field expression. A watched
   node may be a proof or a goal. Its origin is used only at the projection. *)
Theorem pushed_members : forall j body receiver ts args, kernel_function j = Some body ->
  In (ECall (EMember (EId receiver ts) "push_back") args) (function_expressions body) ->
  In receiver ["locals";"facts";"assumptions"] ->
  args = [assumption_term] \/ exists x e, args = [e] /\
  forall i G sigma K s env k path parent,
    let start := (G,(sigma,Running (evaluated check_scope env e k) K s)) in
    checking i -> owed i -> linear i start path -> led i G (snd start) ->
    argument_slot i parent -> watched (on_path path) parent env x ->
    exists q, argument_slot i q /\ led i G (sigma,Running (k (RLoc q)) K s).
Proof.
  intros * Found Here Name.
  destruct (push_site_form _ _ _ _ _ Found Here Name)
    as [->|[->|(x & f & g & -> & Arrow & Other)]]; [right|now left|right].
  - exists "fact",fact_term. split; [reflexivity|].
    intros * Check Ow Whole Run Slot Watched.
    destruct (fact_source _ _ _ _ _ Check Ow Whole Slot Watched) as (q & Bound & Arg).
    destruct (fact_argument _ _ _ Bound Arg) as [Code Field].
    exists (NativeCxxValue.member q F_proposition). split; [exact Field|].
    unfold start in Run. now rewrite Code in Run.
  - exists x,(EArrow (EId x []) f). split; [reflexivity|].
    intros * Check Ow Whole Run Slot Watched. unfold watched in Watched. rewrite Other in Watched.
    exact (arrow_argument _ _ _ _ _ _ _ _ _ _ Check Ow Run Arrow
      (guarded_origin _ _ _ _ _ _ Whole Slot Watched)).
Qed.
