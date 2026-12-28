(* Keep the proof operand at its source position, including every
   permutation of the argument list. A successful recursive operand
   starts with a read of the evidence field or its pointer local. *)
From Stdlib Require Import List String Bool ZArith Arith SetoidList.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeKernelProgram NativeKernelEncoding
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrArgumentPositions
  NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferDispatch NativeUnrBufferOperands.
From CppL Require NativeKernelBoxes NativeUnrRun NativeUnrSource NativeUnrLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module PM := FMapPositive.PositiveMap.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Lemma table_case : forall A (m : dictionary A) x y,
  look m x = Some y -> In (key_of x,y) (PM.elements m).
Proof.
  intros * Get. pose proof (@PM.elements_1 _ m (key_of x) y (@PM.find_2 _ m (key_of x) y Get)) as At.
  apply InA_alt in At as ([j z] & [J Z] & Here).
  unfold PM.E.eq in J. cbn [fst snd] in J,Z. subst; exact Here.
Qed.

Definition plain_value v :=
  match v with
  | VInt _ _ | VEnum _ _ | VStr _ | VOrder _ | VInit _ => true
  | VObj c fields => Pos.eqb c 73 && match field_get F_evidence fields with
      | None => true | Some _ => false end
  | _ => false end.
Lemma known_values : forallb (fun row => plain_value (snd row)) (PM.elements kernel_constants) = true /\
  forallb (fun row => plain_value (snd row)) (PM.elements (nm_enumerators kernel_names)) = true.
Proof. vm_compute; split; reflexivity. Qed.

Lemma outside_value : forall m sc x v,
  forallb (fun row => plain_value (snd row)) (PM.elements m) = true ->
  scoped_lookup (look m) sc x = Some v -> plain_value v = true.
Proof.
  intros * Test. unfold scoped_lookup. induction (sc_enclosing sc) as [|p ps IH]; [discriminate|].
  cbn [first_some]. destruct (look m _) eqn:Get; [|exact IH]. intro Eq. injection Eq as <-.
  exact (proj1 (forallb_forall _ _) Test _ (table_case _ _ _ _ Get)).
Qed.

Lemma no_indirect : forall x sc, argument_name x = true ->
  String.eqb x "std::is_same_v" = false /\ iterator_here marks sc (EId x []) = false /\
  existsb (fun f => String.eqb (fld_name f) x)
    (fields_of_class kernel_names (sc_class sc)) = false.
Proof.
  intros x sc Test. unfold argument_name in Test. apply andb_prop in Test as [T Class].
  apply andb_prop in T as [Name Iter]. apply negb_true_iff in Name,Iter,Class.
  split; [exact Name|]. split.
  - cbn [iterator_here]. revert Iter.
    induction (tb_iterators (mk_tables marks)) as [|[s y] l IH]; [reflexivity|].
    cbn [existsb snd listed]. destruct (String.eqb x y); [discriminate|apply IH].
  - unfold fields_of_class. destruct (look _ _) as [c|] eqn:C; [|reflexivity].
    destruct (existsb _ (cls_fields c)) eqn:Exists; [|reflexivity].
    apply existsb_exists in Exists as [f [Here Eq]].
    exfalso. apply diff_true_false. rewrite <- Class. symmetry.
    apply existsb_exists. eexists. split; [exact (table_case _ _ _ _ C)|].
    apply existsb_exists. exists f. split; [exact Here|now rewrite String.eqb_sym].
Qed.

Lemma variable_form : forall sc env x, argument_name x = true ->
  let r := Text.variable_named kernel_names kernel_global kernel_tables sc env x in
  (exists p, source_binding env x p /\ r = L.done (RLoc p)) \/
  (exists op, r = L.fault op) \/ (exists v, plain_value v = true /\ r = L.done (RVal v)).
Proof.
  intros * Name. unfold Text.variable_named.
  destruct (assoc x env) as [[| | | |]|] eqn:Get;
    try solve [right; left; eexists; reflexivity];
    try solve [left; eexists; split; [eexists; first [left; exact Get|right; exact Get]|reflexivity]].
  right. rewrite (proj2 (proj2 (no_indirect x sc Name))).
  destruct (enumerator kernel_names sc x) as [v|] eqn:E.
  - right. exists v. exact (conj (outside_value _ _ _ _ (proj2 known_values) E) eq_refl).
  - destruct (scoped_lookup _ _ _) as [v|] eqn:G; [|left; eexists; reflexivity].
    right. exists v. exact (conj (outside_value _ _ _ _ (proj1 known_values) G) eq_refl).
Qed.

Definition unbox y :=
  match y with
  | VObj c [(f,VUniq (Some v))] =>
      if Pos.eqb c 7 && Pos.eqb f F_own then Some v else None
  | _ => None end.

Lemma box_cases : forall M b,
  (exists v, fetch M b = Some (box v)) \/ (forall v, fetch M b <> Some (box v)).
Proof.
  intros M b. destruct (fetch M b) as [y|]; [|right; discriminate].
  destruct (unbox y) as [v|] eqn:Test.
  - left. exists v. unfold unbox in Test.
    repeat lazymatch type of Test with
    | (match ?e with _ => _ end) = _ => destruct e eqn:?; try discriminate
    end.
    match goal with H : _ && _ = true |- _ =>
      apply andb_prop in H as [C F]; apply Pos.eqb_eq in C,F; subst end.
    injection Test as ->. reflexivity.
  - right. intros v Eq. injection Eq as ->. discriminate.
Qed.

Lemma binding_at_most : forall env x a b, source_binding env x a -> source_binding env x b -> a = b.
Proof.
  intros * [t [A|A]] [u [B|B]]; rewrite A in B; first [discriminate|now injection B].
Qed.

Lemma proof_kept : forall code es pf,
  List.length es = 7 -> nth_error es 4 = Some pf ->
  (forall fields, pf <> EList fields) ->
  forall r h, passing kernel_layout marks code (modes_for (param_kinds kernel_tables) 321 es) 4 r h = h r.
Proof.
  intros code es pf Len At NotList.
  destruct es as [|a [|b [|c [|d [|e [|f [|g [|x xs]]]]]]]]; try discriminate Len.
  injection At as ->. unfold modes_for.
  let params := eval vm_compute in (PM.find 321%positive (param_kinds kernel_tables)) in
  change (PM.find 321%positive (param_kinds kernel_tables)) with params.
  cbv beta iota zeta.
  lazymatch goal with |- context [existsb ?p ?l] => destruct (existsb p l); [|reflexivity] end.
  destruct pf; try reflexivity. exfalso. apply (NotList _ eq_refl).
Qed.

Section Call.
Variables (seen : config -> Prop) (public : rv -> Prop).
Variable guard : requirement.
Local Instance focus : traversal := TraceAt seen public guard.
Local Instance record : monitor := BeforeEvidence.

Lemma empty_cases : forall M b,
  fetch M b = Some NativeKernelBoxes.empty_box \/ fetch M b <> Some NativeKernelBoxes.empty_box.
Proof.
  intros M b. destruct (fetch M b) as [v|]; [|right; discriminate].
  destruct (value_same v NativeKernelBoxes.empty_box) eqn:Test.
  - apply value_same_iff in Test. now left; subst.
  - right. intro Eq. injection Eq as ->.
    rewrite (proj2 (value_same_iff _ _) eq_refl) in Test. discriminate.
Qed.

Lemma project_box : forall K M p w cl h,
  fetch M p = Some (box w) -> lookup (root p) M = Some cl ->
  scoped K closed (h (RLoc (extend (generation cl) (NativeCxxValue.member p F_own) POwn))) ->
  projecting K M (Invoke 15 [RLoc p] h).
Proof. intros. split; [reflexivity|]. left. exists p,w,cl. split; [reflexivity|auto]. Qed.

Definition after_subject b w h :=
  match Text.dereference (stars kernel_tables) (RLoc b) h with
  | Load _ k => k w
  | c => c end.

Lemma project_part : forall K M b w h,
  fetch M b = Some w -> plain_subject w = true ->
  (forall gen st, scoped K closed (h (RLoc (extend gen b st)))) ->
  projecting K M (after_subject b w h).
Proof.
  intros * Read Plain Finish.
  destruct w; cbn [plain_subject] in Plain; try discriminate Plain.
  all: try solve [eexists; split; [exact Read|exact I]].
  { apply negb_true_iff in Plain.
    unfold after_subject,Text.dereference,L.sequel,L.read,L.load.
    change (stars kernel_tables) with [(C_Box,15%positive)].
    cbn [for_class]. rewrite Plain. exact I. }
  all: first [destruct o|destruct good|destruct p]; try discriminate Plain.
  all: eexists; split; [exact Read|].
  all: first [exact I|intros cl Found Current;
    first [exact (Finish (generation cl) PSome)|exact (Finish (generation cl) POwn)]].
Qed.

Lemma initial_read : forall sc env e K h p k (address : NativeCxxLogic.heap -> option place),
  source_named env e -> evaluated sc env e h = Load p k ->
  (forall M b, source_box env e M b <-> address M = Some b) ->
  (forall r, protected_origin seen env sc e r -> scoped K closed (h r)) ->
  ((forall r, scoped K closed (h r)) -> scoped K closed (Load p k)) ->
  (forall M b w v, address M = Some b -> fetch M b = Some w ->
    fetch M p = Some v -> projecting K M (after_subject b w h) -> projecting K M (k v)) ->
  scoped K closed (Load p k).
Proof.
  intros * Named Eval Lens Continue Normal Correct v s At Look.
  assert (Origin : forall r, (forall b, address (memory s) = Some b ->
    opens_box (memory s) b r /\ fetch (memory s) b <> Some NativeKernelBoxes.empty_box /\
    opens_part (memory s) b r) ->
    scoped K closed (h r)).
  { intros r Result. apply Continue. split; [exact Named|]. exists K,s,h. rewrite Eval. split; [exact At|].
    split; [|split]; intros b Loc; apply Result; apply Lens; exact Loc. }
  destruct (address (memory s)) as [b|] eqn:Here.
  2: { apply Normal; [|exact At|exact Look]. intros r. apply Origin. discriminate. }
  destruct (empty_cases (memory s) b) as [Empty|Nonempty].
  { right. refine (Correct _ _ _ _ Here Empty Look _).
    split; [reflexivity|]. right. exists b. exact (conj eq_refl Empty). }
  destruct (box_cases (memory s) b) as [[w Box]|No].
  2: { destruct (fetch (memory s) b) as [w|] eqn:Read.
       - destruct (plain_subject w) eqn:Plain.
         + right. refine (Correct _ _ _ _ Here Read Look (project_part _ _ _ _ _ Read Plain _)).
           intros gen st. apply Origin. intros a Eq. injection Eq as <-.
           split; [intros z Get; rewrite Read in Get; contradiction (No z Get)|].
           split; [rewrite Read; exact Nonempty|]. intros. exists gen,st. reflexivity.
         + apply Normal; [|exact At|exact Look]. intros r. apply Origin. intros a Eq. injection Eq as <-.
           split; [intros z Get; rewrite Read in Get; contradiction (No z Get)|].
           split; [rewrite Read; exact Nonempty|]. intros z Get. rewrite Read in Get.
           injection Get as <-. rewrite Plain. discriminate.
       - apply Normal; [|exact At|exact Look]. intros r. apply Origin. intros a Eq. injection Eq as <-.
         rewrite Read. split; [intros z Get; rewrite Read in Get; discriminate|].
         split; [discriminate|]. intros z Get. rewrite Read in Get. discriminate. }
  right. destruct (lookup (root b) (memory s)) as [cl|] eqn:Found.
  2: { unfold fetch in Box. rewrite Found in Box. discriminate. }
  refine (Correct _ _ _ _ Here Box Look _).
  apply (project_box _ _ _ w cl _ Box Found). apply Origin.
  intros a Eq. injection Eq as <-. split.
  - intros z Get. exists cl. exact (conj Found eq_refl).
  - split; [exact Nonempty|]. intros z Get. rewrite Box in Get. injection Get as <-. discriminate.
Qed.

Definition from_fact := EUn UDeref (EMember (EId "fact" []) "evidence").

Lemma fact_operand : forall sc env K h,
  respects (evaluated sc env from_fact) ->
  (forall r, protected_origin seen env sc from_fact r -> scoped K closed (h r)) ->
  scoped K closed (evaluated sc env from_fact h).
Proof.
  intros * Eval Continue.
  assert (Name : argument_name "fact" = true) by (vm_compute; reflexivity).
  destruct (variable_form sc env "fact" Name) as [(a & Bound & At)|[[op At]|(v & Plain & At)]].
  - assert (Read : evaluated sc env from_fact h =
        Text.dereference (stars kernel_tables) (RLoc (NativeCxxValue.member a F_evidence)) h).
    { unfold evaluated, from_fact. cbn [Text.eval]. now rewrite At. }
    unfold Text.dereference, L.sequel, L.read, L.load in Read.
    rewrite Read. refine (initial_read _ _ _ _ _ _ _ (fun _ => Some (NativeCxxValue.member a F_evidence))
      _ Read _ Continue _ _).
    + exists a. exact Bound.
    + intros M b. cbn [source_box from_fact]. split.
      * intros (p & B & ->). rewrite (binding_at_most _ _ _ _ B Bound). reflexivity.
      * intro Eq. injection Eq as <-. exists a. auto.
    + intro Done. rewrite <- Read. exact (Eval _ _ Done).
    + intros M b w v Eq Box AtB Result.
      injection Eq as <-. rewrite Box in AtB. injection AtB as <-.
      exact Result.
  - unfold evaluated, from_fact. cbn [Text.eval]. rewrite At. exact I.
  - unfold evaluated, from_fact. cbn [Text.eval]. rewrite At.
    destruct v; try discriminate Plain; try exact I.
    cbn [plain_value] in Plain. apply andb_prop in Plain as [_ Plain].
    match type of Plain with context [field_get ?f ?fs] =>
      destruct (field_get f fs) eqn:Get; [discriminate|];
      change (scoped K closed (Text.field_access false F_evidence (RVal (VObj c fs))
        (fun obj => Text.dereference (stars kernel_tables) obj h))) end.
    cbn [Text.field_access]. rewrite Get. exact I.
Qed.

Definition field_address (a : place) g (M : NativeCxxLogic.heap) :=
  match fetch M a with
  | Some (VPtr (Some p)) => Some (NativeCxxValue.member p g)
  | _ => None end.

Definition from_pointer x f := EUn UDeref (EArrow (EId x []) f).

Lemma rule_operand : forall sc env x f g K h,
  argument_name x = true -> member_of f (reference_fields kernel_tables) = false ->
  intern kernel_names f = Some g ->
  respects (evaluated sc env (from_pointer x f)) ->
  (forall r, protected_origin seen env sc (from_pointer x f) r -> scoped K closed (h r)) ->
  scoped K closed (evaluated sc env (from_pointer x f) h).
Proof.
  intros * Name Plain Field Eval Continue.
  destruct (no_indirect x sc Name) as [Token [Iter _]].
  destruct (variable_form sc env x Name) as [(a & Bound & At)|[[op At]|(v & Scalar & At)]].
  - assert (Read : evaluated sc env (from_pointer x f) h =
        Text.arrow (arrows kernel_tables) (RLoc a)
          (fun obj => Text.field_access false g obj
            (fun val => Text.dereference (stars kernel_tables) val h))).
    { unfold evaluated, from_pointer. cbn [Text.eval]. now rewrite Token,Iter,Field,Plain,At. }
    unfold Text.arrow, L.sequel, L.read, L.load in Read.
    rewrite Read. refine (initial_read _ _ _ _ _ _ _ (field_address a g) _ Read _ Continue _ _).
    + exists a. exact Bound.
    + intros M b. cbn [source_box from_pointer]. unfold field_address. split.
      * intros (a' & p & g' & B & Get & F & ->).
        rewrite (binding_at_most _ _ _ _ B Bound) in Get.
        rewrite Field in F. injection F as <-. rewrite Get. reflexivity.
      * destruct (fetch M a) as [v|] eqn:Get; intro Eq; [|discriminate Eq].
        destruct v; try discriminate Eq.
        match goal with o : option place |- _ => destruct o as [p|]; [|discriminate Eq] end.
        injection Eq as <-. exists a,p,g. exact (conj Bound (conj Get (conj Field eq_refl))).
    + intro Done. rewrite <- Read. exact (Eval _ _ Done).
    + intros M b w v Eq Box AtB Result.
      unfold field_address in Eq. rewrite AtB in Eq.
      destruct v; try discriminate Eq. match goal with o : option place |- _ => destruct o; [|discriminate Eq] end.
      injection Eq as <-.
      eexists. split; [exact AtB|]. eexists. split; [exact Box|].
      exact Result.
  - unfold evaluated, from_pointer. cbn [Text.eval]. rewrite Token,Iter,Field,Plain,At. exact I.
  - unfold evaluated, from_pointer. cbn [Text.eval]. rewrite Token,Iter,Field,Plain,At.
    destruct v; try discriminate Scalar; try exact I.
    cbn [plain_value] in Scalar. apply andb_prop in Scalar as [C _].
    apply Pos.eqb_eq in C. subst. exact I.
Qed.

Lemma recursive_operand : forall sc env e K h, argument_form e = true ->
  respects (evaluated sc env e) ->
  (forall r, protected_origin seen env sc e r -> scoped K closed (h r)) ->
  scoped K closed (evaluated sc env e h).
Proof.
  intros * Site.
  unfold argument_form in Site.
  repeat lazymatch type of Site with
  | (match ?e with _ => _ end) = _ => destruct e; try discriminate Site
  end.
  - apply andb_prop in Site as [X F]. apply String.eqb_eq in X,F. subst. apply fact_operand.
  - apply andb_prop in Site as [N Tag]. apply andb_prop in N as [Name Field].
    apply negb_true_iff in Field. destruct (intern _ _) as [g|] eqn:G; [|discriminate].
    apply (rule_operand _ _ _ _ _ _ _ Name Field G).
Qed.

Lemma recursive_invoke : forall code args K h,
  recorded_argument guard seen public args -> (forall r, scoped K closed (h r)) ->
  scoped K closed (Invoke (variant (mk_limit marks) 321 code) args h).
Proof.
  intros * Result Next.
  assert (Mark : mark_at marks (variant (mk_limit marks) 321 code) = None).
  { destruct code as [|c]; [reflexivity|exact (variant_unmarked marked_classes kernel_functions 321 c)]. }
  assert (NotEnd : variant (mk_limit marks) 321 code <> 88%positive).
  { intro Eq. rewrite Eq in Mark. discriminate Mark. }
  cbn [scoped]. split; [unfold mark_begins; rewrite Mark; intro Bad; discriminate Bad|].
  split; [intro Eq; exact (False_rect _ (NotEnd Eq))|]. split; [intros _; exact Result|].
  split; [rewrite entry_variant_number; change (321%positive <> 323%positive); discriminate|].
  split; [unfold pushing; rewrite Mark; intro Bad; discriminate Bad|]. split; [intro Bad; discriminate Bad|exact Next].
Qed.

Lemma guarded_call_scope : forall sc env es, argument_list es = true ->
  (forall e, nth_error es 4 = Some e -> requested guard env e) ->
  Forall (fun e => respects (evaluated sc env e)) es ->
  respects (evaluated sc env (ECall (EFunction 321) es)).
Proof.
  intros sc env es Test Origin All K k Ret.
  destruct es as [|a [|b [|c [|d [|pf [|f [|g [|x xs]]]]]]]]; try discriminate Test.
  unfold evaluated. cbn [Text.eval].
  apply (source_unit_position _ _ _ _ _ (scoped K closed) 4 (protected_origin seen env sc pf)
    _ _ _ _ _ _ I (fun _ H => H) (fun _ H => H)).
  - intros j r h Next. refine (passing_scope _ _ _ _ _ K h Next). first [exact I|intro; discriminate].
  - intro Full. rewrite (kept_roles _ _ _ _ Full).
    eapply proof_kept; [reflexivity|reflexivity|]. intros fields ->. discriminate Test.
  - intros e Here h Next. exact (proj1 (Forall_forall _ _) All e Here _ h Next).
  - intros e Hit h Next. injection Hit as <-.
    apply recursive_operand; [exact Test|exact (Forall_inv (Forall_inv_tail
      (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail All)))))|exact Next].
  - intros rs Len Result. apply recursive_invoke; [|exact Ret].
    specialize (Origin pf eq_refl).
    destruct guard; intros Full r Here; right; exists sc,env,pf.
    + exact (conj Test (conj Origin (Result Full _ Here))).
    + exact (conj Test (forget_protection _ _ _ _ _ (Result Full _ Here))).
Qed.

End Call.

Lemma recursive_call_scope : forall seen public sc env es, argument_list es = true ->
  Forall (fun e => @respects (TraceArguments seen public) BeforeEvidence _ (evaluated sc env e)) es ->
  @respects (TraceArguments seen public) BeforeEvidence _ (evaluated sc env (ECall (EFunction 321) es)).
Proof. intros * Test. exact (guarded_call_scope seen public None sc env es Test (fun _ _ => I)). Qed.
