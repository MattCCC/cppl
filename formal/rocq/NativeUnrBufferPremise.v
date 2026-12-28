(* The evidence operand of a direct check_under call. Use the actual
   syntax, project through the owner with its generation, and keep the
   original argument position when the evaluation order varies. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
 NativeCxxLogic NativeCxxSemantics NativeCxxPlatform NativeKernelProgram NativeKernelObjects
 NativeKernelEncoding NativeKernelPremiseBox NativeKernelPremisePlaces NativeCxxTyping KernelEntry
 NativeUnrTarget NativeUnrMachine NativeUnrMarks NativeUnrRun NativeUnrBufferLinks NativeUnrArgumentPositions.
From CppL Require NativeUnrSource NativeUnrLibrary NativeUnrBufferDirect NativeUnrBufferPremiseText NativeCxxUnits.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module S := NativeUnrSource.
Module Lib := NativeUnrLibrary.
Local Abbreviation evaluate := (S.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks).
Local Abbreviation runs_on E := (comes E kernel_enter kernel_open).

Lemma box_projection : forall E p v M n, fetch M p = Some (box v) ->
  exists q, projects p q /\ fetch M q = Some v /\ forall k K,
  runs_on E (Running (S.dereference (stars kernel_tables) (RLoc p) k) K (State M n))
            (Running (k (RLoc q)) K (State M n)).
Proof.
  intros * Box.
  assert (Own : fetch M (member p F_own) = Some (VUniq (Some v)))
    by (eapply fetch_member; [exact Box|reflexivity]).
  destruct (part_place M _ POwn _ v Own eq_refl) as (q & At & Root & Part).
  exists q. split.
  - split; [exact Root|]. exists [PField F_own; POwn].
    specialize (Part 2 n). unfold part in Part. cbn [memory] in Part.
    destruct (lookup _ M); [|discriminate]. destruct (current _ _); [|discriminate].
    injection Part as <-. cbn [extend NativeCxxValue.member NativeCxxValue.path]. now rewrite <- app_assoc.
  - split; [exact At|]. intros k K.
    pose proof (box_read_depth (choosing_as E) M p v q 2 n (le_n _) Box Own (Part 2 n)) as Run.
    pose proof (kernel_realized E 2 2 15%positive [RLoc p] (State M n)) as Acts.
    change (NativeUnrRealize.reaches E kernel_enter kernel_open
      (kernel (choosing_as E) 15%positive [RLoc p] 2 (State M n))
      (S.call 15%positive [RLoc p]) (State M n)) in Acts.
    rewrite Run in Acts.
    eapply comes_step; [|exact (Acts k K)].
    intros pick. cbn [NativeUnrMachine.step perform S.dereference Lib.sequel Lib.read Lib.load memory].
    rewrite Box. reflexivity.
Qed.

Local Abbreviation bound := NativeUnrBufferDirect.binding_at.

Definition ordinary (x : string) := negb (String.eqb x "std::is_same_v").
Definition data_field (x : string) :=
  negb (member_of x (reference_fields kernel_tables)) &&
  match intern kernel_names x with Some _ => true | None => false end.
Definition fifth_form j sc e :=
  match e with
  | EId "proof" [] => Pos.eqb j entry_point
  | EUn UDeref (EMember (EId "fact" []) "evidence") => Pos.eqb j 321
  | EUn UDeref (EArrow (EId x []) f) => Pos.eqb j 321 && ordinary x &&
     negb (iterator_here kernel_marks sc (EId x [])) && data_field f
  | _ => false
  end.
Definition is_name x e := match e with EId y [] => String.eqb y x | _ => false end.
Lemma is_name_eq : forall x e, is_name x e = true -> e = EId x [].
Proof.
  intros x e. destruct e; try discriminate.
  match goal with args : list cty |- _ => destruct args; try discriminate end.
  cbn [is_name]. intro Eq. apply String.eqb_eq in Eq. now subst.
Qed.
Definition premise_site j sc e :=
  match e with
  | ECall (EFunction idx) es =>
    if Pos.eqb idx 321 then
      match es with
      | [a;b;c;_;pf;l;_] =>
         is_name "context" a && is_name "locals" b && is_name "assumptions" c &&
         is_name "limits" l && fifth_form j sc pf
      | _ => false
      end
    else true
  | _ => true end.
Definition proof_sites entry :=
  at_heap_level (snd entry) ||
  forallb (premise_site (fst entry) (scope_of (snd entry))) (function_expressions (snd entry)).

Theorem proof_sites_checked : forallb proof_sites kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem proof_site : forall j f es,
  kernel_function j = Some f ->
  In (ECall (EFunction 321) es) (function_expressions f) ->
  exists goal pf depth, es = [EId "context" []; EId "locals" []; EId "assumptions" [];
    goal; pf; EId "limits" []; depth] /\ fifth_form j (scope_of f) pf = true.
Proof.
  intros * Found Here. unfold kernel_function in Found.
  destruct (table_lookup _ kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Level; [discriminate|]. injection Found as ->.
  pose proof (proj1 (forallb_forall _ _) proof_sites_checked (j,f) (lookup_in _ _ _ _ Look)) as Body.
  unfold proof_sites in Body. cbn [snd fst] in Body. rewrite Level in Body.
  pose proof (proj1 (forallb_forall _ _) Body _ Here) as Site.
  cbn [premise_site Pos.eqb] in Site.
  repeat match goal with xs : list expr |- _ => destruct xs; try discriminate end.
  rewrite !andb_true_iff in Site.
  destruct Site as [[[[A B] C] D] Site].
  apply is_name_eq in A,B,C,D. subst.
  eexists _,_,_; split; [reflexivity|exact Site].
Qed.

(* All three source forms are evaluated in the current heap, including
   the effect of operands that have already run. The pointer and the
   selected object are different places. *)
Inductive supplied_by (M : heap) env : expr -> place -> value -> Prop :=
| Public p v : bound env "proof" p -> fetch M p = Some v ->
    supplied_by M env (EId "proof" []) p v
| InFact p v : bound env "fact" p ->
    fetch M (member p F_evidence) = Some (box v) ->
    supplied_by M env (EUn UDeref (EMember (EId "fact" []) "evidence")) p v
| InRule x f a p g v : bound env x a -> fetch M a = Some (VPtr (Some p)) ->
    intern kernel_names f = Some g -> fetch M (member p g) = Some (box v) ->
    supplied_by M env (EUn UDeref (EArrow (EId x []) f)) p v.

Lemma field_projects : forall p g q, projects (member p g) q -> projects p q.
Proof.
  intros * [R (suffix & Route)]. split; [exact R|].
  exists (PField g :: suffix). cbn [member NativeCxxValue.path] in Route.
  now rewrite Route, <- app_assoc.
Qed.

Definition carries E sc env M n e q := forall k K,
  runs_on E (Running (evaluate sc env e k) K (State M n))
            (Running (k (RLoc q)) K (State M n)).

Theorem fifth_projects : forall E j sc M n env e p v,
  fifth_form j sc e = true -> supplied_by M env e p v ->
  exists q, projects p q /\ fetch M q = Some v /\ carries E sc env M n e q.
Proof.
  intros * Form Has. destruct Has as [p v B Get|p v B Get|x f a p g v B Ptr F Get].
  - exists p. split; [split; [reflexivity|exists []; now rewrite app_nil_r]|].
    split; [exact Get|]. intros k K.
    rewrite (NativeUnrBufferDirect.eval_bound sc env "proof" p eq_refl B).
    apply Arrived. exact I.
  - destruct (box_projection E _ _ _ n Get) as (q & Sub & At & Read).
    exists q. split; [exact (field_projects _ _ _ Sub)|]. split; [exact At|].
    intros k K. cbn [S.eval]. unfold S.variable_named.
    destruct B as (t & [B|B]); rewrite B; exact (Read k K).
  - destruct (box_projection E _ _ _ n Get) as (q & Sub & At & Read).
    exists q. split; [exact (field_projects _ _ _ Sub)|]. split; [exact At|].
    unfold fifth_form, ordinary, data_field in Form. rewrite !andb_true_iff in Form.
    destruct Form as [[[_ Plain] Iter] [Ref _]]. apply negb_true_iff in Plain, Iter, Ref.
    intros k K. cbn [S.eval]. rewrite Plain, Iter, F, Ref.
    assert (Here : S.variable_named kernel_names kernel_global kernel_tables sc env x = Lib.done (RLoc a)).
    { unfold S.variable_named. destruct B as (t & [B|B]); now rewrite B. }
    rewrite Here. cbn [S.table_call Lib.sequel Lib.done S.arrow Lib.read Lib.load].
    eapply comes_step.
    + intro. cbv beta iota zeta delta [NativeUnrMachine.step perform Lib.load memory]. rewrite Ptr. reflexivity.
    + eapply comes_step; [|exact (Read k K)].
      intro. cbv beta iota zeta delta [NativeUnrMachine.step perform Lib.sequel Lib.pointee Lib.read Lib.load memory].
      rewrite Ptr. reflexivity.
Qed.


(* When the call reaches parameter binding, its fifth actual is the
   projection, in all orders. Other operands have the same continuation
   interface, independently of whether they return or unwind. *)
Definition dispatch sc env es :=
  variant (mk_limit kernel_marks) 321 (S.handed kernel_marks sc env 321 es).

Definition pure_argument (h : rv -> command) r :=
  match r with RVal (VInt _ z) => h (RVal (VInt (KU 32) (NativeCxxInteger.convert (KU 32) z))) | _ => h r end.
Definition step_depth := EBin BAdd (EId "depth" []) (EInt 1 SufNone).
Lemma init_increment : forall sc env code h,
  evaluate sc env step_depth (fun r => S.on_hand kernel_layout code (NativeCxxUnits.ByValue (RInt (KU 32))) r h) =
  evaluate sc env step_depth (pure_argument h).
Proof. reflexivity. Qed.
Definition depth_ok e := match e with
  | EInt 0 SufNone | EBin BAdd (EId "depth" []) (EInt 1 SufNone) => true
  | _ => false end.
Definition raw_parameter (e : expr) := match e with EList _ => false | _ => true end.
Definition under_args e :=
  match e with
  | ECall (EFunction idx) es =>
    if Pos.eqb idx 321 then
      forallb raw_parameter es && match nth_error es 6 with Some x => depth_ok x | None => false end
    else true
  | _ => true end.
Lemma known_parameters : forallb (fun entry => at_heap_level (snd entry) ||
  forallb under_args (function_expressions (snd entry))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Lemma unit_shape : forall j f es,
  kernel_function j = Some f ->
  In (ECall (EFunction 321) es) (function_expressions f) ->
  forallb raw_parameter es = true /\
  match nth_error es 6 with Some x => depth_ok x | None => false end = true.
Proof.
  intros * Found Here. unfold kernel_function in Found.
  destruct (table_lookup _ kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Level; [discriminate|]. injection Found as ->.
  pose proof (proj1 (forallb_forall _ _) known_parameters (j,f) (lookup_in _ _ _ _ Look)) as Body.
  cbn [snd] in Body. rewrite Level in Body.
  cbn [orb] in Body.
  pose proof (proj1 (forallb_forall _ _) Body _ Here) as Test.
  exact (andb_prop _ _ Test).
Qed.

Lemma parameter_slot : forall (ps : list (bool * option rty)) (es : list expr) i e,
  nth_error es i = Some e ->
  nth_error (combine ps es) i = option_map (fun p => (p,e)) (nth_error ps i).
Proof.
  intros ps es i. revert ps es. induction i as [|i IH]; intros [|p ps] [|x es] e At;
    try discriminate At; try reflexivity.
  - now injection At as ->.
  - apply IH. exact At.
Qed.

Lemma other_argument : forall sc env code args i e (P : command -> Prop) h,
  nth_error args i = Some e -> raw_parameter e = true ->
  (i = 6 -> depth_ok e = true) ->
  (forall ret, (forall v, P (ret v)) -> P (evaluate sc env e ret)) ->
  (forall v, P (h v)) ->
  P (evaluate sc env e (fun r => passing kernel_layout kernel_marks code
    (modes_for (param_kinds kernel_tables) 321 args) i r h)).
Proof.
  intros * At Ordinary Depth Run Next.
  unfold modes_for. destruct args as [|a [|b rest]]; try exact (Run h Next).
  let params := eval vm_compute in (FMapPositive.PositiveMap.find 321%positive (param_kinds kernel_tables)) in
  change (FMapPositive.PositiveMap.find 321%positive (param_kinds kernel_tables)) with params.
  cbv beta iota zeta.
  lazymatch goal with |- context [existsb ?p ?l] => destruct (existsb p l); [|exact (Run h Next)] end.
  unfold passing. rewrite nth_error_map,(parameter_slot _ _ _ _ At).
  destruct i as [|[|[|[|[|[|[|[]]]]]]]]; try exact (Run h Next);
    try solve [destruct e; first [discriminate Ordinary|exact (Run h Next)]].
  specialize (Depth eq_refl).
  unfold depth_ok in Depth.
  repeat lazymatch type of Depth with
  | (match ?e with _ => _ end) = _ => destruct e; try discriminate Depth
  end.
  - apply (Run (pure_argument h)). intros [v|p|p]; [destruct v| |]; apply Next.
  - apply (Run (pure_argument h)). intros [v|p|p]; [destruct v| |]; apply Next.
Qed.

Theorem proof_call : forall E j f es env M n p v pf (P : command -> Prop) K k,
  kernel_function j = Some f ->
  In (ECall (EFunction 321) es) (function_expressions f) ->
  nth_error es 4 = Some pf -> supplied_by M env pf p v ->
  (forall c c', runs_on E (Running c K (State M n)) (Running c' K (State M n)) ->
    P c' -> P c) ->
  P (Stuck Control) -> (forall h, (forall n, P (h n)) -> P (Choose h)) ->
  (forall h, (forall n, P (h n)) -> P (Arrange h)) ->
  (forall e, In e es -> forall h, (forall r, P (h r)) -> P (evaluate (scope_of f) env e h)) ->
  (forall rs, List.length rs <= 7 ->
    (List.length rs = 7 -> forall r, nth_error rs 4 = Some r ->
      exists q, r = RLoc q /\ projects p q /\ fetch M q = Some v) ->
    P (Invoke (dispatch (scope_of f) env es) rs k)) ->
  P (evaluate (scope_of f) env (ECall (EFunction 321) es) k).
Proof.
  intros * Found Site Nth Source Back Fault Pick Perm Others Done.
  destruct (proof_site _ _ _ Found Site) as (goal & e & depth & Eq & Form).
  assert (Len : List.length es = 7) by (rewrite Eq; reflexivity).
  rewrite Eq in Nth. injection Nth as ->.
  destruct (fifth_projects E _ _ _ n _ _ _ _ Form Source) as (q & Sub & At & Read).
  destruct (unit_shape _ _ _ Found Site) as [Raw Step].
  cbn [S.eval]. apply (argument_position _ _ _ _ _ P 4 (fun r => r = RLoc q)
    _ _ _ _ _ _ Fault Pick Perm).
  - intro Full. rewrite (kept_roles _ _ _ _ Full).
    refine (NativeUnrBufferPremiseText.proof_kept _ es pf Len _ _).
    + rewrite Eq. reflexivity.
    + intros fields Bad. rewrite Bad in Form. discriminate Form.
  - intros d e Hit h Next.
    pose proof (nth_error_In _ _ Hit) as InArgs. apply filter_In in InArgs as [InArgs _].
    refine (other_argument _ _ _ _ _ _ _ _ Hit (proj1 (forallb_forall _ _) Raw e InArgs)
      _ (Others e InArgs) Next).
    intros ->.
    assert (Full : List.length (S.roles_in (S.drops_self env)
        (S.rests kernel_names kernel_global kernel_layout kernel_tables (scope_of f) env)
        (evaluate (scope_of f) env) es) = List.length es).
    { pose proof (roles_bound (S.drops_self env)
        (S.rests kernel_names kernel_global kernel_layout kernel_tables (scope_of f) env)
        (evaluate (scope_of f) env) es) as Short.
      rewrite roles_filter,map_length in Short |- *.
      apply Nat.le_antisymm; [exact Short|]. rewrite Len. apply nth_error_Some. now rewrite Hit. }
    rewrite (kept_roles _ _ _ _ Full) in Hit. rewrite Hit in Step. exact Step.
  - intros e Hit h Next. rewrite Eq in Hit. injection Hit as <-.
    exact (Back _ _ (Read h K) (Next _ eq_refl)).
  - intros rs Size Result. rewrite Len in Size,Result.
    apply Done; [exact Size|]. intros Full r Here.
    exact (ex_intro _ q (conj (Result Full _ Here) (conj Sub At))).
Qed.
