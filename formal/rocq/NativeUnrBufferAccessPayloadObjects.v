(* The generated goal factories bind value parameters and move from
   their own automatic objects. Keep the actual store across these
   short sequences, including the writes of the moved-from values. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxHeapLogic NativeCxxPlatform NativeCxxInteger NativeCxxSyntax NativeCxxLogic
  NativeCxxOperands NativeCxxParser NativeCxxTyping NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferReview NativeUnrBufferStack
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferVisible NativeUnrBufferLinks
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDirect
  NativeUnrBufferAccessSteps NativeUnrBufferAccessControl NativeUnrBufferAccessPrograms
  NativeUnrBufferAccessArithmetic NativeUnrBufferAccessPlans
  NativeUnrBufferAccessPayloadSnapshot NativeUnrBufferClosures NativeUnrBufferGrants
  NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadAssembly NativeUnrBufferAccessTransfer
  NativeUnrBufferCountOrigin.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrCalls NativeUnrRunWithin
  NativeUnrBufferFuel NativeUnrBufferAccessSpecial
  NativeUnrBufferAccessDispatch NativeUnrBufferAccessPayloadSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Definition made (cl : sym) (rs : list rv) (k : rv -> command) :=
  Text.constructed kernel_layout kernel_tables (RClass cl) true rs
    (fun v => Text.constructed kernel_layout kernel_tables (RClass C_Proposition) true [RVal v]
      (fun p => L.into kernel_layout (RClass C_Proposition) (RVal p) (fun u => k (RVal u)))).

Local Ltac maker n args :=
  let f := eval vm_compute in (kernel_function n) in
  let code := match f with Some ?g => g end in
  assert (Entry : kernel_function n = Some code) by (vm_compute; reflexivity);
  rewrite NativeUnrCalls.same_entered;
  pose proof (NativeUnrRunWithin.entered_function n code 0%N args Entry) as Loaded;
  cbn [NativeUnrMarks.variant] in Loaded;
  rewrite Loaded; reflexivity.

Lemma existential_program_given : forall p q,
  enter 205 [p;q] =
  L.into kernel_layout (RClass C_Type) p (fun v =>
    Begin v (fun x =>
      L.into kernel_layout (RClass C_Proposition) q (fun w =>
        Begin w (fun y =>
          Invoke 10 [RMove y] (fun r =>
            made C_Exists [RMove x;r] (fun res => Leave (Leave (Return res)))))))).
Proof. intros p q. maker 205%positive ([p;q]). Qed.

Lemma existential_program : forall p q,
  enter 205 [RLoc p;RLoc q] =
  L.into kernel_layout (RClass C_Type) (RLoc p) (fun v =>
    Begin v (fun x =>
      L.into kernel_layout (RClass C_Proposition) (RLoc q) (fun w =>
        Begin w (fun y =>
          Invoke 10 [RMove y] (fun r =>
            made C_Exists [RMove x;r] (fun res => Leave (Leave (Return res)))))))).
Proof. intros. exact (existential_program_given (RLoc p) (RLoc q)). Qed.

Lemma equality_program_given : forall p q r,
  enter 199 [p;q;r] =
  L.into kernel_layout (RClass C_Type) p (fun v =>
    Begin v (fun x =>
      L.into kernel_layout (RClass C_Term) q (fun w =>
        Begin w (fun y =>
          L.into kernel_layout (RClass C_Term) r (fun u =>
            Begin u (fun z =>
              made C_Eq [RMove x;RMove y;RMove z] (fun res => Leave (Leave (Leave (Return res)))))))))).
Proof. intros p q r. maker 199%positive ([p;q;r]). Qed.

Lemma equality_program : forall p q r,
  enter 199 [RLoc p;RLoc q;RLoc r] =
  L.into kernel_layout (RClass C_Type) (RLoc p) (fun v =>
    Begin v (fun x =>
      L.into kernel_layout (RClass C_Term) (RLoc q) (fun w =>
        Begin w (fun y =>
          L.into kernel_layout (RClass C_Term) (RLoc r) (fun u =>
            Begin u (fun z =>
              made C_Eq [RMove x;RMove y;RMove z] (fun res => Leave (Leave (Leave (Return res)))))))))).
Proof. intros. exact (equality_program_given (RLoc p) (RLoc q) (RLoc r)). Qed.

Definition fresh_box := VObj C_Box [(F_own,VMoved)].
Lemma box_program : forall p,
  enter 10 [RMove p] =
  Begin fresh_box (fun this =>
    L.into kernel_layout RAny (RMove p) (fun v =>
      Begin v (fun q =>
        L.make_unique kernel_layout RAny (RMove q)
          (fun w => Text.constructed kernel_layout kernel_tables (RUniq RAny) false [RVal w]
            (fun u => Write false (NativeCxxValue.member this F_own) u
              (Peek this (fun x => Leave (Leave (Return (RVal x)))))))))).
Proof. intro p. maker 10%positive ([RMove p]). Qed.

Definition pushed_cell (b : nat) v M := (b,Cell 0 v) :: M.

Lemma distinct_cell : forall b p v M, lookup b (pushed_cell p v M) = None ->
  Nat.eqb p b = false.
Proof.
  intros * Absent. cbn [pushed_cell lookup] in Absent.
  rewrite Nat.eqb_sym. destruct (Nat.eqb b p); [discriminate|reflexivity].
Qed.

Lemma front_cell : forall b v M,
  fetch (pushed_cell b v M) (at_cell b) = Some v.
Proof. intros. apply (fetch_cell _ _ 0). cbn [pushed_cell lookup]. now rewrite Nat.eqb_refl. Qed.

Lemma lower_cell : forall b p v w M, Nat.eqb p b = false ->
  fetch (pushed_cell b w (pushed_cell p v M)) (at_cell p) = Some v.
Proof.
  intros * Other. apply (fetch_cell _ _ 0). cbn [pushed_cell lookup].
  now rewrite Other,Nat.eqb_refl.
Qed.

Lemma assign_lower : forall b p v w M u, Nat.eqb p b = false ->
  assign false (pushed_cell b w (pushed_cell p v M)) (at_cell p) u =
    Some (pushed_cell b w (pushed_cell p u M)).
Proof.
  intros * Other. unfold assign. cbn [pushed_cell root at_cell lookup].
  rewrite Other,Nat.eqb_refl.
  change (Some (update p (Cell 0 u) ((b,Cell 0 w)::(p,Cell 0 v)::M)) =
    Some (pushed_cell b w (pushed_cell p u M))).
  cbn [update]. now rewrite Other,Nat.eqb_refl.
Qed.

Lemma third_cell : forall b d p v w x M, Nat.eqb p b = false -> Nat.eqb p d = false ->
  fetch (pushed_cell b w (pushed_cell d x (pushed_cell p v M))) (at_cell p) = Some v.
Proof.
  intros * One Two. apply (fetch_cell _ _ 0). cbn [pushed_cell lookup].
  now rewrite One,Two,Nat.eqb_refl.
Qed.

Lemma assign_third : forall b d p v w x M u, Nat.eqb p b = false -> Nat.eqb p d = false ->
  assign false (pushed_cell b w (pushed_cell d x (pushed_cell p v M))) (at_cell p) u =
    Some (pushed_cell b w (pushed_cell d x (pushed_cell p u M))).
Proof.
  intros * One Two. unfold assign. cbn [pushed_cell root at_cell lookup].
  rewrite One,Two,Nat.eqb_refl.
  change (Some (update p (Cell 0 u) ((b,Cell 0 w)::(d,Cell 0 x)::(p,Cell 0 v)::M)) =
    Some (pushed_cell b w (pushed_cell d x (pushed_cell p u M)))).
  cbn [update]. now rewrite One,Two,Nat.eqb_refl.
Qed.

Lemma class_identity : forall layout n c v w, local_data v ->
  coerce layout n (RClass c) v = Some w -> exists fs, v = VObj c fs /\ w = v.
Proof.
  intros layout [|n] c v w Data Convert; [discriminate Convert|].
  pose proof (local_payload _ Data [] _ eq_refl) as Head.
  destruct v; try discriminate Head; try discriminate Convert.
  cbn [coerce has_type] in Convert.
  destruct (Pos.eqb _ _) eqn:Same; [|discriminate Convert].
  apply Pos.eqb_eq in Same. subst. injection Convert as <-. now eexists.
Qed.

Lemma object_local : forall c fs, data_node (VObj c fs) = true ->
  Forall (fun entry => local_data (snd entry)) fs -> local_data (VObj c fs).
Proof.
  intros * Head Fields [|st tail] w Get; [now injection Get as <-|].
  destruct st; try discriminate Get.
  cbn [path_get step_get] in Get.
  clear Head. induction Fields as [|[key item] rest Field Fields IH]; [discriminate Get|].
  cbn [field_get] in Get. destruct (Pos.eqb _ _) in Get; [exact (Field _ _ Get)|].
  apply IH; assumption.
Qed.

Lemma variant_local : forall tag v, local_data v -> local_data (VAlt tag v).
Proof.
  intros * Data [|st tail] w Get; [now injection Get as <-|].
  destruct st; try discriminate Get. cbn [path_get step_get] in Get.
  destruct (Nat.eqb _ _) in Get; [exact (Data _ _ Get)|discriminate Get].
Qed.

Lemma box_local : forall v, local_data v -> local_data (box v).
Proof.
  intros * Data. apply object_local; [reflexivity|]. constructor; [|constructor].
  intros [|st tail] w Get; [now injection Get as <-|].
  destruct st; try discriminate Get. exact (Data _ _ Get).
Qed.

Definition generated_goal (tag : nat) c fs :=
  VObj C_Proposition [(F_node,VAlt tag (VObj c fs))].

Section LocalObjects.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation reads := (read_place i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation catch := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation at_heap := (on_heap i a n).

Lemma heap_recorded : forall M K v k, results v ->
  (forall b, ~ builds b v (k (at_cell b))) ->
  (forall b, lookup b M = None -> writes (at_cell b) -> recorded b v ->
    at_heap ((b,Cell 0 v)::M) (Automatic b::K) (k (at_cell b))) ->
  at_heap M K (Begin v k).
Proof.
  intros * Value Plain Next s <- G sigma Try.
  pose proof Try as (_ & Ow & _ & _ & Run & _).
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun p H => match H with end) Value)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-.
  pose proof (ordinary_begin _ _ _ _ _ _ _ _ _ Pending G eq_refl Run (Plain _)) as Fresh.
  assert (Absent : lookup (next s) (memory s) = None).
  { destruct (frames_along _ _ _ Ow Run) as (_ & (_ & _ & Below & _) & _).
    pose proof (future_absent (at_cell (next s)) s Below (le_n _)) as Away.
    unfold fetch in Away. cbn [root at_cell] in Away.
    destruct (lookup _ _); [discriminate|reflexivity]. }
  exact (Next _ Absent Fresh (record_begin _ _ _ _ _ _ _ _ _ Try) (born v s) eq_refl _ _
    (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending)).
Qed.

Lemma heap_object : forall M K cl fs k, results (VObj cl fs) ->
  (forall b, lookup b M = None -> writes (at_cell b) ->
    at_heap ((b,Cell 0 (VObj cl fs))::M) (Automatic b::K) (k (at_cell b))) ->
  at_heap M K (Begin (VObj cl fs) k).
Proof.
  intros * Value Next. apply heap_recorded; [exact Value| |].
  - intros b (t & j & r & Bad & _). discriminate.
  - intros b Absent Fresh _. exact (Next b Absent Fresh).
Qed.

Lemma heap_input : forall M K p c k, catch K -> slot i a p ->
  (forall fs, local_data (VObj c fs) -> results (VObj c fs) -> at_heap M K (k (VObj c fs))) ->
  at_heap M K (L.into kernel_layout (RClass c) (RLoc p) k).
Proof.
  intros * Catch [Read Arg] Next s <- G sigma Try.
  pose proof Try as (Check & Ow & _ & _ & Run & _).
  destruct (NativeUnrBufferDirect.read_next _ _ _ _ _ _ _ Check Ow Run) as (v & Fetch & _).
  pose proof (argument_data _ _ _ _ _ _ _ _ Check Ow Run Arg Fetch) as Data.
  refine (heap_load i a n (memory s) K p (fun u =>
    L.copy u (fun w => L.initialize kernel_layout (RClass c) w k)) Read _ s eq_refl _ _ Try).
  intros w Look Value. rewrite Fetch in Look. injection Look as <-.
  apply heap_copy; [exact Catch|].
  unfold L.initialize, L.given.
  destruct (coerce kernel_layout conversion_depth (RClass c) v) as [w|] eqn:Convert; [|apply heap_fault].
  destruct (class_identity _ _ _ _ _ Data Convert) as [fs [-> ->]].
  exact (Next _ Data Value).
Qed.

Lemma heap_write : forall M K p w k, writes p -> results w ->
  (forall N, assign false M p w = Some N -> at_heap N K k) ->
  at_heap M K (Write false p w k).
Proof.
  intros * [_ Other] Value Next. apply heap_step.
  - intros q ->. exact Other.
  - intros s N Put. exact Value.
  - intros * <- _ Step. cbn [perform] in Step.
    destruct (assign _ _ _ _) as [N|] eqn:SetAt in Step; injection Step as _ <-; [|apply no_stop].
    exact (Next N SetAt (State N (next s)) eq_refl).
Qed.

Lemma heap_moving : forall M K p cl fs k, writes p -> fetch M p = Some (VObj cl fs) ->
  (forall N, assign false M p (moved_from (VObj cl fs)) = Some N ->
    results (VObj cl fs) -> at_heap N K (k (VObj cl fs))) ->
  at_heap M K (L.obtain (RMove p) k).
Proof.
  intros * Write Read Next. apply heap_load; [now apply writable_read|].
  intros v Look Value. rewrite Read in Look. injection Look as <-.
  apply heap_write; [exact Write|now apply permitted_move|].
  intros N SetAt. exact (Next N SetAt Value).
Qed.

Lemma heap_memory : forall M K k, at_heap M K (k M) -> at_heap M K (Remember k).
Proof.
  intros * Next. apply heap_step; [intros p []|intros; exact I|].
  intros * <- _ Step. injection Step as _ <-. exact (Next s eq_refl).
Qed.

Lemma heap_end : forall M K b cell k, at_heap M K k ->
  at_heap ((b,cell)::M) (Automatic b::K) (Leave k).
Proof.
  intros * Next. apply heap_step; [intros p []|intros; exact I|].
  intros * Mem _ Step. cbn [perform] in Step. unfold release in Step.
  rewrite Mem,Nat.eqb_refl in Step.
  injection Step as _ <-. exact (Next (State M (next s)) eq_refl).
Qed.

Lemma heap_box : forall M K p fs k, catch K -> writes (at_cell p) ->
  at_heap (pushed_cell p VMoved M) K (k (RVal (box (VObj C_Proposition fs)))) ->
  at_heap (pushed_cell p (VObj C_Proposition fs) M) K (Invoke 10 [RMove (at_cell p)] k).
Proof.
  intros * Catch Access Next. apply heap_call. rewrite box_program.
  apply heap_object.
  - apply O.every_obj; [constructor; [intros _; reflexivity|constructor]|].
    constructor; [|constructor].
    apply O.every_leaf; [reflexivity|exact I].
  - intros this Fresh Here.
    pose proof (distinct_cell _ _ _ _ Fresh) as Other.
    apply (heap_moving _ _ _ C_Proposition fs _ Access (lower_cell _ _ _ _ _ Other)).
    intros N SetAt Good. rewrite (assign_lower _ _ _ _ _ _ Other) in SetAt.
    injection SetAt as <-.
    apply heap_object; [exact Good|]. intros q Open Formal.
    pose proof (distinct_cell _ _ _ _ Open) as Apart.
    apply heap_memory. apply heap_acquire.
    + now apply catch_automatic,catch_automatic,catch_caller.
    + apply (heap_moving _ _ _ C_Proposition fs _ Formal (front_cell _ _ _)).
      intros N Put Value. unfold pushed_cell in Put. rewrite assign_cell_here in Put. injection Put as <-.
      change (at_heap (pushed_cell q VMoved (pushed_cell this fresh_box (pushed_cell p VMoved M)))
        (Automatic q :: Automatic this :: Caller k :: K)
        (Write false (NativeCxxValue.member (at_cell this) F_own) (VUniq (Some (VObj C_Proposition fs)))
          (Peek (at_cell this) (fun u => Leave (Leave (Return (RVal u))))))).
      apply heap_write.
      * apply (write_projection _ _ _ _ Here). split; [reflexivity|now exists [PField F_own]].
      * intros x [<-|Inside]; [exact I|exact (Value _ Inside)].
      * intros N SetAt. unfold assign in SetAt.
        cbn [pushed_cell at_cell NativeCxxValue.member root lookup] in SetAt.
        rewrite Apart,Nat.eqb_refl in SetAt.
        change (Some (update this (Cell 0 (box (VObj C_Proposition fs)))
          ((q,Cell 0 VMoved)::(this,Cell 0 fresh_box)::(p,Cell 0 VMoved)::M)) = Some N) in SetAt.
        cbn [update] in SetAt. rewrite Apart,Nat.eqb_refl in SetAt.
        injection SetAt as <-. apply heap_peek; [exact (writable_read _ _ _ Here)|].
        intros v Get. rewrite (lower_cell _ _ _ _ _ Apart : fetch
          ((q,Cell 0 VMoved)::(this,Cell 0 (box (VObj C_Proposition fs)))::(p,Cell 0 VMoved)::M)
          (at_cell this) = _) in Get.
        injection Get as <-. apply heap_end,heap_end,heap_return. exact Next.
Qed.
Definition factory_value (r : rv) :=
  match r with
  | RLoc p => slot i a p
  | RVal v => local_data v /\ results v
  | RMove _ => False
  end.

Lemma heap_supplied : forall M K r c k, catch K -> factory_value r ->
  (forall fs, local_data (VObj c fs) -> results (VObj c fs) -> at_heap M K (k (VObj c fs))) ->
  at_heap M K (L.into kernel_layout (RClass c) r k).
Proof.
  intros M K [v|p|p] c k Catch Given Next; [|exact (heap_input M K p c k Catch Given Next)|contradiction].
  destruct Given as [Data Value].
  change (at_heap M K (L.initialize kernel_layout (RClass c) v k)).
  unfold L.initialize, L.given.
  destruct (coerce kernel_layout conversion_depth (RClass c) v) as [w|] eqn:Convert; [|apply heap_fault].
  destruct (class_identity _ _ _ _ _ Data Convert) as [fs [-> ->]].
  exact (Next _ Data Value).
Qed.

Lemma factory_copy : forall c p, slot i a p ->
  delivers i a n (L.sequel (L.into kernel_layout (RClass c) (RLoc p))
    (fun v => L.done (RVal v))) factory_value.
Proof.
  intros * Slot K k Catch Next s.
  refine (heap_input (memory s) K p c (fun v => k (RVal v)) Catch Slot _ s eq_refl).
  intros fs X PX u _. exact (Next (RVal (VObj c fs)) (conj X PX) u).
Qed.

Theorem heap_exists_given : forall M K p q k,
  catch K -> factory_value p -> factory_value q ->
  (forall fs gs, local_data (VObj C_Type fs) -> local_data (VObj C_Proposition gs) ->
    results (VObj C_Type fs) -> results (VObj C_Proposition gs) ->
    at_heap M K (k (RVal (generated_goal 6 C_Exists
      [(F_binder,VObj C_Type fs);(F_body,box (VObj C_Proposition gs))])))) ->
  at_heap M K (Invoke 205 [p;q] k).
Proof.
  intros * Catch Binder Body Next. apply heap_call. rewrite existential_program_given.
  apply heap_supplied; [now apply catch_caller|exact Binder|].
  intros fs X PX. apply heap_object; [exact PX|].
  intros x Fresh Access. apply heap_supplied; [now apply catch_automatic,catch_caller|exact Body|].
  intros gs Y PY. apply heap_object; [exact PY|].
  intros y Open Other. pose proof (distinct_cell _ _ _ _ Open) as Apart.
  apply heap_box; [now apply catch_automatic,catch_automatic,catch_caller|exact Other|].
  apply (heap_moving _ _ _ C_Type fs _ Access (lower_cell _ _ _ _ _ Apart)).
  intros N SetAt _. rewrite (assign_lower _ _ _ _ _ _ Apart) in SetAt.
  injection SetAt as <-. apply heap_end,heap_end,heap_return.
  exact (Next fs gs X Y PX PY).
Qed.

Theorem heap_exists : forall M K p q k,
  catch K -> slot i a p -> slot i a q ->
  (forall fs gs, local_data (VObj C_Type fs) -> local_data (VObj C_Proposition gs) ->
    results (VObj C_Type fs) -> results (VObj C_Proposition gs) ->
    at_heap M K (k (RVal (generated_goal 6 C_Exists
      [(F_binder,VObj C_Type fs);(F_body,box (VObj C_Proposition gs))])))) ->
  at_heap M K (Invoke 205 [RLoc p;RLoc q] k).
Proof. intros M K p q k. exact (heap_exists_given M K (RLoc p) (RLoc q) k). Qed.

Theorem heap_equality_given : forall M K p q r k,
  catch K -> factory_value p -> factory_value q -> factory_value r ->
  (forall fs gs hs, local_data (VObj C_Type fs) -> local_data (VObj C_Term gs) ->
    local_data (VObj C_Term hs) ->
    results (VObj C_Type fs) -> results (VObj C_Term gs) -> results (VObj C_Term hs) ->
    at_heap M K (k (RVal (generated_goal 0 C_Eq
      [(F_type,VObj C_Type fs);(F_lhs,VObj C_Term gs);(F_rhs,VObj C_Term hs)])))) ->
  at_heap M K (Invoke 199 [p;q;r] k).
Proof.
  intros * Catch TypeArg Lhs Rhs Next. apply heap_call. rewrite equality_program_given.
  apply heap_supplied; [now apply catch_caller|exact TypeArg|].
  intros fs X PX. apply heap_object; [exact PX|].
  intros x Start Access. apply heap_supplied; [now apply catch_automatic,catch_caller|exact Lhs|].
  intros gs Y PY. apply heap_object; [exact PY|].
  intros y Fresh Other. pose proof (distinct_cell _ _ _ _ Fresh) as Apart.
  apply heap_supplied; [now apply catch_automatic,catch_automatic,catch_caller|exact Rhs|].
  intros hs Z PZ. apply heap_object; [exact PZ|].
  intros z Open Last. pose proof (distinct_cell _ _ _ _ Open) as Upper.
  cbn [pushed_cell lookup] in Open.
  destruct (Nat.eqb z y) eqn:E in Open; [discriminate|].
  pose proof (distinct_cell _ _ _ _ Open) as Lower.
  apply (heap_moving _ _ _ C_Type fs _ Access (third_cell _ _ _ _ _ _ _ Lower Apart)).
  intros N SetAt _. rewrite (assign_third _ _ _ _ _ _ _ _ Lower Apart) in SetAt.
  injection SetAt as <-.
  apply (heap_moving _ _ _ C_Term gs _ Other (lower_cell _ _ _ _ _ Upper)).
  intros N SetAt _. rewrite (assign_lower _ _ _ _ _ _ Upper) in SetAt. injection SetAt as <-.
  apply (heap_moving _ _ _ C_Term hs _ Last (front_cell _ _ _)).
  intros N SetAt _. unfold pushed_cell in SetAt. rewrite assign_cell_here in SetAt.
  injection SetAt as <-. apply heap_end,heap_end,heap_end,heap_return.
  exact (Next fs gs hs X Y Z PX PY PZ).
Qed.

Theorem heap_equality : forall M K p q r k,
  catch K -> slot i a p -> slot i a q -> slot i a r ->
  (forall fs gs hs, local_data (VObj C_Type fs) -> local_data (VObj C_Term gs) ->
    local_data (VObj C_Term hs) ->
    results (VObj C_Type fs) -> results (VObj C_Term gs) -> results (VObj C_Term hs) ->
    at_heap M K (k (RVal (generated_goal 0 C_Eq
      [(F_type,VObj C_Type fs);(F_lhs,VObj C_Term gs);(F_rhs,VObj C_Term hs)])))) ->
  at_heap M K (Invoke 199 [RLoc p;RLoc q;RLoc r] k).
Proof. intros M K p q r k. exact (heap_equality_given M K (RLoc p) (RLoc q) (RLoc r) k). Qed.

End LocalObjects.
