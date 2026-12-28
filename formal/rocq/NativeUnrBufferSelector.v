(* Source of the arithmetic pointer in check_under. The first four tests
   preserve the lexical environment. The two tests after std::get_if
   return a rejection, get stuck, or reach the adjacent declaration
   and reserve after reading the selected pointer. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Relations.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxPlatform NativeCxxLogic NativeCxxMachine NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine
  NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform NativeUnrScope NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrMarks NativeUnrBufferDecl NativeUnrBufferPrograms
  NativeUnrBufferTableScope NativeUnrBufferBindings NativeUnrBufferControl
  NativeUnrBufferPushText NativeUnrBufferExpressions NativeUnrBufferInput
  NativeUnrBufferStatements NativeUnrBufferClosures NativeUnrBufferEvidence NativeUnrBufferFactSource.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource NativeKernelGuardWalks
  NativeUnrBufferLogic NativeUnrBufferCalls NativeUnrBufferBuild NativeUnrBufferAgreement
  NativeUnrBufferPreceding NativeUnrBufferOrigins NativeUnrCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module Walk := NativeKernelGuardWalks.
Module History := NativeUnrBufferOrigins.

Module AtSelection.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Definition under_tree : func := Eval vm_compute in
  match kernel_function 321 with Some f => f | None => Walk.check_tree end.
Definition under_block := Eval vm_compute in
  match fn_body under_tree with Some (SBlock s) => s | _ => SSkip end.
Fixpoint pick_after (n:nat) (s:stmt) := match n,s with
  | S k,SSeq a b => pick_after k b | _,_ => s end.
Definition head_stmt s := match s with SSeq a _ => a | _ => s end.
Definition guard_body := Eval vm_compute in
  match head_stmt (pick_after 4 under_block) with SIf _ _ _ (SBlock b) _ => b | _ => SSkip end.


Definition source_kind := ByValue (RExp RUnit (RClass C_Rejection)).
Definition names ctx loc prem goal proof lim d : links :=
  [("depth", LObj (RInt (KU 32)) d);
   ("limits", LRef (RClass C_CoreLimits) lim);
   ("proof", LRef (RClass C_ProofTerm) proof);
   ("proposition", LRef (RClass C_Proposition) goal);
   ("assumptions", LRef (RVec (RClass 82%positive)) prem);
   ("locals", LRef (RVec (RClass C_Type)) loc);
   ("context", LRef (RClass C_Context) ctx)].
Definition under_run code args :=
  Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code under_tree args.
Definition at_body env :=
  Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks
    under_scope source_kind (SBlock under_block) env.
Lemma source_parameters : forall a b c d e f g,
  under_run 0%N [a;b;c;d;e;f;g] =
  L.bind_reference kernel_layout (RClass C_Context) a (fun ctx =>
  Text.bind_present kernel_layout (RVec (RClass C_Type)) b (fun loc =>
  Text.bind_present kernel_layout (RVec (RClass 82%positive)) c (fun prem =>
  L.bind_reference kernel_layout (RClass C_Proposition) d (fun goal =>
  L.bind_reference kernel_layout (RClass C_ProofTerm) e (fun proof =>
  L.bind_reference kernel_layout (RClass C_CoreLimits) f (fun lim =>
  L.sequel (L.into kernel_layout (RInt (KU 32)) g) (fun v =>
  L.with_cell v (fun depth => at_body (names ctx loc prem goal proof lim depth))))))))).
Proof.
  intros. unfold under_run, Text.run_function, at_body.
  generalize (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks).
  intros body. lazy -[L.bind_reference Text.bind_present L.into L.sequel L.with_cell kernel_layout]. reflexivity.
Qed.
Lemma selection_names : forall ctx loc prem goal proof lim d,
  test_names (names ctx loc prem goal proof lim d) proof.
Proof. intros. split; [reflexivity|]. split; [reflexivity|eexists; reflexivity]. Qed.


Definition parameters := Eval vm_compute in fn_params under_tree.
Lemma plain_parameter : forall A turn t x r env (k : links -> L.prog A),
  resolved kernel_names under_scope t <> Some RSpan ->
  Text.declare_handed kernel_names kernel_layout marks under_scope turn t x r env k =
  Text.declare kernel_names kernel_layout marks under_scope t x r env k.
Proof.
  intros * Plain. unfold Text.declare_handed. destruct turn, r; try reflexivity.
  destruct (resolved _ _ _) as [u|] eqn:U; [destruct u|]; congruence.
Qed.
Section Stage.
Context {review : traversal} {watch:monitor}.
Hypothesis InScope : valid_scope under_scope.
Lemma exact_entry : forall code args,
  (forall c l a p k d b, respects (at_body (names c l a p k d b))) ->
  respects (under_run code args).
Proof.
  intros code args Body. unfold under_run, Text.run_function.
  change (respects (Text.complete kernel_names kernel_global kernel_layout kernel_tables marks
    under_scope under_tree args
    (fun rs => Text.bind_entry kernel_names kernel_layout marks under_scope code 0 parameters rs [] at_body))).
  apply complete_scope.
  - intros e. change (fn_defaults under_tree) with ([None;None;None;None;None;None;None] : list (option expr)).
    cbn [In]. intros [H|[H|[H|[H|[H|[H|[H|[]]]]]]]]; discriminate.
  - intro rs. unfold parameters.
    destruct rs as [|r rs]; [apply fault_scope|]. cbn [Text.bind_entry].
    rewrite plain_parameter by discriminate. apply reference_scope. intro a.
    destruct rs as [|r1 rs]; [apply fault_scope|].
    rewrite plain_parameter by discriminate. apply present_scope. intro b.
    destruct rs as [|r2 rs]; [apply fault_scope|].
    rewrite plain_parameter by discriminate. apply present_scope. intro c.
    destruct rs as [|r3 rs]; [apply fault_scope|].
    rewrite plain_parameter by discriminate. apply reference_scope. intro d.
    destruct rs as [|r4 rs]; [apply fault_scope|].
    rewrite plain_parameter by discriminate. apply reference_scope. intro e.
    destruct rs as [|r5 rs]; [apply fault_scope|].
    rewrite plain_parameter by discriminate. apply reference_scope. intro f.
    destruct rs as [|r6 rs]; [apply fault_scope|].
    rewrite plain_parameter by discriminate. apply bind_scope; [apply into_scope|].
    intro v. apply cell_scope. intro g. destruct rs as [|h rs]; [apply Body|apply fault_scope].
Qed.

Local Abbreviation run :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks under_scope source_kind None).
Definition plain s := unmarked_locals s && instructions s.
Definition is_if s := match s with SIf _ _ _ _ _ => true | _ => false end.
Lemma if_unchanged : forall s tail env k, plain s && is_if s = true ->
  linked env -> respects (run env tail k) -> respects (run env (SSeq s tail) k).
Proof.
  intros s tail env k Tests Names Rest. apply andb_prop in Tests as [Ok Form].
  apply andb_prop in Ok as [Locals Checked].
  assert (Go : executes under_scope (stmt_binders s) s).
  { apply statements_scope; [exact InScope|]. intros x t n types Here Class.
    pose proof (proj1 (forallb_forall _ _) Locals (x,t) Here) as L.
    cbn [snd] in L. rewrite Class in L. discriminate. }
  destruct s; try discriminate Form.
  exact (Go (incl_refl _) Checked source_kind None env (fun _ => run env tail k) Names (fun _ _ => Rest)).
Qed.
Definition before n := head_stmt (pick_after n under_block).
Definition after_guard := Eval vm_compute in pick_after 5 under_block.
Definition choosing := SIf false SSkip arithmetic_test (SBlock guard_body) SSkip.
Lemma source_partition :
  under_block = SSeq (before 0) (SSeq (before 1) (SSeq (before 2)
    (SSeq (before 3) (SSeq choosing after_guard)))).
Proof. vm_compute. reflexivity. Qed.
Definition first_tests :=
  forallb (fun n => plain (before n) && is_if (before n)) [0;1;2;3].
Lemma preserve_names : forall env, linked env -> first_tests = true ->
  respects (run env (SSeq choosing after_guard) (fun _ => L.done CNext)) ->
  respects (at_body env).
Proof.
  intros env Names Test Guard. unfold at_body, Text.body_in. rewrite source_partition.
  apply bind_scope; [|apply result_scope].
  change (respects (L.then_ (run env
    (SSeq (before 0) (SSeq (before 1) (SSeq (before 2) (SSeq (before 3)
      (SSeq choosing after_guard))))) (fun _ => L.done CNext)) (L.done CNext))).
  apply NativeUnrBufferControl.then_scope; [|apply done_scope].
  pose proof (proj1 (forallb_forall _ _) Test) as Checked.
  apply if_unchanged; [apply Checked; now left|exact Names|].
  apply if_unchanged; [apply Checked; now right; left|exact Names|].
  apply if_unchanged; [apply Checked; now right; right; left|exact Names|].
  apply if_unchanged; [apply Checked; now right; right; right; left|exact Names|exact Guard].
Qed.

Definition branch env (accepted : bool) :=
  if accepted then run env (SBlock guard_body) (fun _ => L.done CNext)
  else L.done CNext.
Lemma branch_text : forall env,
  run env (SSeq choosing after_guard) (fun _ => L.done CNext) =
  L.then_ (testing env branch) (run env after_guard (fun _ => L.done CNext)).
Proof. reflexivity. Qed.
Lemma plain_return : forall s env, plain s = true -> linked env ->
  respects (run env s (fun _ => L.done CNext)).
Proof.
  intros s env Pass Linked. apply andb_prop in Pass as [Local Good].
  exact (closure_program review under_scope s InScope Local Good source_kind env Linked).
Qed.
Lemma branch_scope : forall env p, test_names env p -> linked env ->
  first_tests = true -> plain after_guard = true ->
  respects (L.sequel (selecting p) (test_tail env branch)) ->
  respects (at_body env).
Proof.
  intros env p Names Linked Tests After Select.
  apply preserve_names; [exact Linked|exact Tests|].
  rewrite branch_text, (test_selection env p branch Names).
  refine (@NativeUnrBufferControl.then_scope review watch _ _ Select _).
  exact (plain_return after_guard env After Linked).
Qed.
Lemma choose_proof : forall code args, first_tests = true -> plain after_guard = true ->
  (forall c l a p k d b,
    respects (L.sequel (selecting k) (test_tail (names c l a p k d b) branch))) ->
  respects (under_run code args).
Proof.
  intros code args Tests After Select. apply exact_entry. intros c l a p k d b.
  refine (branch_scope _ k (selection_names c l a p k d b) _ Tests After _).
  - unfold names. repeat (apply linked_cons; [|exact I]). apply linked_empty.
  - exact (Select c l a p k d b).
Qed.
End Stage.

Definition comparison s := match s with
| SIf false SSkip (CExpr e) (SBlock (SReturn (Some err))) SSkip => (e,err)
| _ => (EId "" [], EId "" [])
end.
Definition first_if := Eval vm_compute in comparison (head_stmt guard_body).
Definition limit_if := Eval vm_compute in comparison (head_stmt (pick_after 1 guard_body)).
Definition rejects x := SIf false SSkip (CExpr (fst x)) (SBlock (SReturn (Some (snd x)))) SSkip.
Definition after_reserve := Eval vm_compute in pick_after 4 guard_body.
Lemma guard_partition : guard_body =
  SSeq (rejects first_if) (SSeq (rejects limit_if)
    (SSeq facts_decl (SSeq facts_call after_reserve))).
Proof. vm_compute. reflexivity. Qed.
Definition guard_test env (x:expr*expr) :=
  L.sequel (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks under_scope env (fst x))
    (Text.truth (casts kernel_tables)).
Definition arithmetic_names ctx loc prem goal proof lim d a :=
  bound_pointer (names ctx loc prem goal proof lim d) a.


Lemma two_order : forall A n u y r (f : list rv -> L.prog A) k, L.act y = L.done r ->
  L.in_any_order n [u;y] f k = L.act u (fun x => f [x;r] k).
Proof.
  intros A n u y r f k Settled. unfold L.in_any_order. cbn [List.length NativeCxxOperands.indexed].
  assert (D : n mod 2 = 0 \/ n mod 2 = 1) by (pose proof (Nat.mod_upper_bound n 2 ltac:(lia)); lia).
  cbn [NativeCxxOperands.ordered]. destruct D as [-> | ->]; cbn [NativeCxxOperands.taken_out];
    rewrite Nat.mod_1_r; cbn [NativeCxxOperands.taken_out L.each]; rewrite Settled; reflexivity.
Qed.

Section Reads.
Variables c l h g e z d a : place.
Definition site := arithmetic_names c l h g e z d a.
Variable actor : place.
Variable safe : command -> Prop.
Hypothesis stuck : forall t, safe (Stuck t).
Hypothesis load : forall p k, (forall v, (p = a -> v = VPtr (Some actor)) -> safe (k v)) -> safe (Load p k).
Hypothesis choose : forall k, (forall n, safe (k n)) -> safe (Choose k).
Hypothesis remember : forall k, (forall M, safe (k M)) -> safe (Remember k).
Hypothesis unchanged : forall M k, safe k -> safe (Unchanged M k).
Lemma legal_goal : forall k, (forall b, safe (k b)) -> safe (guard_test site first_if k).
Proof.
  intros k Continue. lazy -[has_type NativeCxxValue.member].
  apply load. intros v _. destruct v; try apply stuck. lazy -[has_type NativeCxxValue.member].
  match goal with |- context[has_type ?t ?v] => destruct (has_type t v) end;
    lazy -[has_type NativeCxxValue.member]; try apply Continue.
  apply load. intros u _. destruct u; try apply stuck. lazy -[has_type NativeCxxValue.member].
  match goal with |- context[has_type ?t ?v] => destruct (has_type t v) end; apply Continue.
Qed.

Lemma legal_limit : forall k, (forall b, safe (k b)) -> safe (guard_test site limit_if k).
Proof.
  intros k Continue. lazy -[L.in_any_order L.binary L.truthy L.observe Text.arrow L.done NativeCxxValue.member].
  apply choose. intro n. erewrite two_order by reflexivity.
  cbn [L.act L.done]. apply remember. intros M.
  lazy -[L.binary L.truthy L.observe NativeCxxValue.member].
  do 2 (apply load; intros u H; rewrite (H eq_refl); clear u H;
    lazy -[L.binary L.truthy L.observe NativeCxxValue.member]).
  apply load. intros v _. unfold L.observe. destruct (size_of v) as [m|]; [|apply stuck].
  cbn [L.done]. apply unchanged. apply load. intros u _. destruct u; try apply stuck.
  cbn [VSize L.binary L.integer].
  match goal with |- context[NativeCxxInteger.arith ?b ?j ?y ?j' ?y'] =>
    destruct (NativeCxxInteger.arith b j y j' y') as [[u w]|] end;
    [destruct u; first [apply Continue|apply stuck]|apply stuck].
Qed.

Definition reject_branch (test : expr*expr) (ret : control -> command) :=
  Text.eval kernel_names kernel_global kernel_layout kernel_tables marks under_scope site (snd test)
    (fun r => Text.finish kernel_layout source_kind r ret).
Local Abbreviation body :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks under_scope source_kind None).
Definition onward ls := body ls after_reserve (fun _ => L.done CNext).
Definition measure ret := opening source_kind None site onward ret.
Theorem guard_period : forall ret, safe (reject_branch first_if ret) ->
  safe (reject_branch limit_if ret) ->
  safe (measure ret) ->
  safe (body site guard_body (fun _ => L.done CNext) ret).
Proof.
  intros ret R1 R2 Measure. rewrite guard_partition.
  apply legal_goal. intros []; [exact R1|]. apply legal_limit. intros []; assumption.
Qed.
End Reads.

Section Reject.
Context {review : traversal} {watch:monitor}.
Hypothesis InScope : valid_scope under_scope.
Lemma reject_closed : forall c l h g e z d a test K ret, numbers (snd test) = true ->
  (forall x, scoped K closed (ret x)) ->
  scoped K closed (reject_branch c l h g e z d a test ret).
Proof.
  intros * Pass Finish. unfold reject_branch.
  assert (Names : linked (site c l h g e z d a)).
  { unfold site, arithmetic_names, bound_pointer, names.
    repeat (apply linked_cons; [|exact I]). apply linked_empty. }
  apply (@NativeUnrBufferExpressions.eval_scope review watch _ Pass under_scope _ InScope Names).
  intros r. apply (@into_scope review watch). intros. apply Finish.
Qed.
End Reject.

Section Captured.
Variable (certified : place -> Prop) (addr : nat).
Local Instance view : traversal := SelectProof certified.
Local Instance observe : monitor := UntilReserve addr.
Lemma first_part : first_tests = true /\ plain after_guard = true /\
  numbers (snd first_if) = true /\ numbers (snd limit_if) = true /\ plain after_reserve = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition guarded_code K a q c := scoped K closed c \/
  (forall last, examining K (AtPointer a (Some q) last) c).
Lemma ptr_code : forall K a q c last, guarded_code K a q c ->
  scoped K closed c \/ examining K (AtPointer a (Some q) last) c.
Proof. intros * [R|G]; [left; exact R|right; apply G]. Qed.

Lemma finish_reserve : forall K a c l h g e z d ret u,
  (forall x, scoped K closed (ret x)) ->
  scoped (NativeUnrBufferFactSource.cleanup (at_cell a) :: Automatic a :: K)
    closed (NativeUnrBufferFactSource.following
      (site c l h g e z d (at_cell u)) (at_cell a) onward ret (RVal VUnit)).
Proof.
  intros * Done. unfold NativeUnrBufferFactSource.following, onward.
  destruct first_part as [_ [_ [_ [_ After]]]]. apply (@plain_return view observe ltac:(discriminate 1) after_reserve _ After).
  - unfold with_facts, site, arithmetic_names, bound_pointer, names.
    repeat (apply linked_cons; [|exact I]). apply linked_empty.
  - intros x. cbn [scoped tl]. split; [exact I|]. split; [exact I|].
    exact (@NativeUnrBufferDecl.cleanup view observe eq_refl (at_cell a) (Noexcept :: Automatic a :: K)
      (fun _ => Leave (Leave (ret x))) (or_intror (or_introl eq_refl)) (fun _ => Done x)).
Qed.

Lemma declaration_ready : forall K a q c l h g e z d ret,
  (forall x, scoped K closed (ret x)) ->
  guarded_code K a q (measure c l h g e z d (at_cell a) ret).
Proof.
  intros * Done. unfold measure. rewrite opening_shape. right. intros last b.
  split; [reflexivity|]. split; [eexists; reflexivity|]. split; [exact I|]. split.
  - intros ex. exact (@NativeUnrBufferDecl.cleanup view observe eq_refl (at_cell b)
      (Unwinding ex :: Automatic b :: K) (fun _ => Cleaned) (or_intror (or_introl eq_refl)) (fun _ => I)).
  - set (ls := with_facts (site c l h g e z d (at_cell a)) (at_cell b)).
    rewrite (reserve_eval ls (RVec element) (at_cell b) _ eq_refl),
      (field_eval ls RPtr (at_cell a) _ eq_refl).
    intros v Pointer. rewrite (Pointer eq_refl). clear v Pointer. right.
    intros v Pointer. rewrite (Pointer eq_refl). clear v Pointer. right.
    intros v _. right.
    change (examining (NativeUnrBufferFactSource.cleanup (at_cell b) :: Automatic b :: K)
      (AtPointer a (Some q) (Some (NativeCxxValue.member q F_facts,v)))
      (L.given NativeUnrTarget.Library (size_of v)
        (fun n => Invoke 95 [RLoc (at_cell b);RVal (VSize n)]
          (NativeUnrBufferFactSource.following
            (site c l h g e z d (at_cell a)) (at_cell b) onward ret)))).
    destruct (size_of v) as [n|] eqn:Size; [|exact I].
    split.
    + exists (RLoc (at_cell b)),q,v,n. exact (conj eq_refl (conj eq_refl (conj Size eq_refl))).
    + intro r. exact (finish_reserve K b c l h g e z d ret a Done).
Qed.

Lemma accepted : forall K a q c l h g e z d ret,
  (forall x, scoped K closed (ret x)) ->
  guarded_code K a q (branch (site c l h g e z d (at_cell a)) true ret).
Proof.
  intros * Done. unfold branch.
  destruct first_part as [_ [_ [F [S _]]]].
  apply (guard_period c l h g e z d (at_cell a) q (guarded_code K a q)).
  - intro op. left. exact I.
  - intros p k Test. right. intros last v V. apply ptr_code. exact (Test v V).
  - intros k Test. right. intros last n. apply ptr_code. exact (Test n).
  - intros k Test. right. intros last M. apply ptr_code. exact (Test M).
  - intros M k Test. right. intros last. apply ptr_code. exact Test.
  - left. apply reject_closed; [discriminate 1|exact F|intros []; apply Done].
  - left. apply reject_closed; [discriminate 1|exact S|intros []; apply Done].
  - apply declaration_ready. intros []; apply Done.
Qed.
Lemma certified_node : forall c l h g e z d, certified e ->
  respects (L.sequel (selecting e) (test_tail (names c l h g e z d) branch)).
Proof.
  intros c l h g e z d Cert K ret Done v. destruct v; try solve [left; exact I].
  unfold L.sequel, selecting, L.get_if, L.read, L.load, L.done.
  match goal with |- context [has_type linear ?v] =>
    destruct (has_type linear v) eqn:Tag end.
  - right. eexists e,_,_. split; [reflexivity|]. split; [reflexivity|]. split;
      [reflexivity|]. split; [reflexivity|]. split; [exact Tag|].
    split; [exact Cert|]. intro gen. split; [reflexivity|]. intros a w Eq. rewrite (Eq eq_refl).
    apply ptr_code. apply accepted. intros. apply Done.
  - right. split; [reflexivity|]. intros a w Eq. rewrite (Eq eq_refl).
    left. exact (Done CNext).
Qed.

Lemma checked_other : forall j f code args,
  kernel_function j = Some f -> j <> 321%positive ->
  respects (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f args).
Proof.
  intros j f code args Lookup Other. apply function_scope; [discriminate 1|].
  apply (@NativeUnrBufferExpressions.pieces_from_body view observe j f Lookup); [discriminate 1|].
  intros s. apply (@body_in_scope view observe j f s Lookup).
  apply negb_true_iff, Pos.eqb_neq. exact Other.
Qed.
Definition rested x := @in_frames observe view x.
Definition checking_entry j :=
  match mark_at marks j,table_at marks j with
  | None,None => Pos.eqb (entry_number j) 321
  | _,_ => false
  end.
Definition outside x :=
  match x with Running (Invoke j _ _) _ _ => checking_entry j = false | _ => True end.
Lemma other_call : forall j args k K s, checking_entry j = false ->
  @NativeUnrBufferInput.scoped_body view observe (Running (Invoke j args k) K s).
Proof.
  intros * Apart. apply (@body_checked view observe), (@libraries_checked view observe).
  intros f Un T Look. unfold checking_entry in Apart. rewrite Un, T in Apart.
  apply Pos.eqb_neq in Apart. apply (checked_other _ _ _ _ Look Apart). intros. exact I.
Qed.
Lemma other_entry : forall x, rested x -> outside x ->
  @NativeUnrBufferInput.scoped_body view observe x.
Proof.
  intros [c K s| |] Frames Away; try exact I. destruct c; try exact I.
  - exact (other_call _ _ _ _ _ Away).
  - apply (@body_checked view observe), (@libraries_checked view observe).
    destruct f as [self sc kind ps body env].
    destruct Frames as (G & _ & fresh & [A _] & _).
    inversion A as [self' sc' kind' ps' body' env' Test Links]; subst.
    change (unmarked_locals body && instructions body = true) in Test.
    apply andb_prop in Test as [Plain Pass].
    apply (@lambda_scope view observe).
    + exact (closure_program view sc body ltac:(discriminate 1) Plain Pass).
    + intros _. exact A.
    + intro. exact I.
Qed.
End Captured.

(* Only the selector and its arithmetic pointer need to be remembered.
   The final Load is recovered from the actual predecessor of Invoke. *)
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Section Runtime.
Variable certified : place -> Prop.
Definition authentic M (q : option place) :=
  match q with None => True | Some r => exists p, selected M p r /\ certified p end.
Definition snapshot M mode :=
  match mode with
  | AtNode p v => fetch M p = Some v
  | AtProjection q => authentic M (Some q)
  | AtPointer a q _ => authentic M q /\ fetch M (at_cell a) = Some (VPtr q)
  end.

Lemma kept_pointer : forall s q v, bounded s -> authentic (memory s) q ->
  authentic (memory (born v s)) q.
Proof.
  intros s [r|] v B Seen; [|exact I].
  destruct Seen as (p & (c & j & w & Here & Node & Tag & Part) & Cert).
  exists p. split; [|exact Cert]. exists c,j,w.
  assert (Fresh : root p <> next s).
  { exact (Nat.lt_neq _ _ (B _ (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)))). }
  cbn [born memory lookup]. rewrite (proj2 (Nat.eqb_neq _ _) Fresh).
  split; [exact Here|]. split; [|exact (conj Tag Part)].
  unfold fetch. cbn [lookup root NativeCxxValue.member]. rewrite (proj2 (Nat.eqb_neq _ _) Fresh).
  exact Node.
Qed.
Lemma kept_cell : forall s a q last v, bounded s -> snapshot (memory s) (AtPointer a q last) ->
  snapshot (memory (born v s)) (AtPointer a q None).
Proof.
  intros s a q last v B [Seen Pointer]. split; [exact (kept_pointer s q v B Seen)|].
  apply NativeUnrBufferLogic.fetch_auto_next; [|exact Pointer].
  unfold fetch in Pointer. cbn [at_cell root] in Pointer.
  destruct (lookup a _) as [c|] eqn:Here; [|discriminate].
  exact (Nat.lt_neq _ _ (B _ (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)))).
Qed.
Lemma construct : forall p,
  NativeUnrHost.entered captured 83 [RLoc p] = Return (RVal VUnit).
Proof.
  intros p. rewrite (NativeUnrBufferCalls.entered_member 83 NativeUnrBufferBuild.birth _
    NativeUnrBufferBuild.birth_marked). reflexivity.
Qed.

Variable addr : nat.
Local Instance full : traversal := SelectProof certified.
Local Instance probe : monitor := UntilReserve addr.

Inductive followed : config -> Prop :=
| Dormant x : rested certified addr x -> followed x
| Inspecting c K s mode : stacked K -> snapshot (memory s) mode ->
    examining K mode c -> followed (Running c K s)
| Constructor k K s a q : stacked K ->
    snapshot (memory s) (AtPointer a q None) ->
    examining K (AtPointer a q None) (k (RVal VUnit)) ->
    followed (Running (Return (RVal VUnit)) (Caller k :: K) s).
Lemma ordinary : forall c K s, stacked K -> framed (Running c K s) ->
  scoped K closed c -> followed (Running c K s).
Proof.
  intros c K s Stack (G & [_ Rest] & _) Code.
  apply Dormant. exists G. apply running_closed; [exact (conj Stack Rest)|exact Code].
Qed.
Lemma finished : forall o, followed (Stopped o).
Proof. intro o. apply Dormant. exists (O.Ghost 0 [] []). exact I. Qed.
Lemma loaded_node : forall p k K s v, rested certified addr (Running (Load p k) K s) ->
  fetch (memory s) p = Some v -> followed (Running (k v) K s).
Proof.
  intros p k K s v (G & A & src & C & _) Read. destruct (C v) as [Done|Node].
  - apply Dormant. exists G. split; [exact A|]. exists (loaded p v).
    split; [exact Done|]. split; [intros _ []|].
    exact (read_backed _ _ _ Read).
  - exact (Inspecting _ _ _ (AtNode p v) (proj1 A) Read Node).
Qed.
Lemma ordinary_transition : forall E pick x e y, rested certified addr x ->
  (rested certified addr x -> @NativeUnrBufferInput.scoped_body full probe x) ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) -> followed y.
Proof.
  intros E pick x e y Rest Away Step.
  assert (Go : avoiding x -> followed y).
  { intros Clear. apply Dormant. exact (@in_frames_if probe full _ _ x _ _ Clear Rest
      (Away Rest) Step). }
  destruct x as [c K s| |]; [destruct c| |]; try solve [apply Go; intros p' k' K' s' readValue Eq; discriminate].
  cbn [NativeUnrMachine.step perform] in Step.
  destruct (fetch (memory s) p) as [v|] eqn:Read; [|injection Step as _ <-; apply finished].
  destruct v; injection Step as _ <-; first [apply finished|exact (loaded_node _ _ _ _ _ Rest Read)].
Qed.

Lemma new_pointer : forall K s q k, bounded s -> stacked K ->
  authentic (memory s) q ->
  (forall a, examining (Automatic a :: K) (AtPointer a q None) (k (at_cell a))) ->
  followed (Running (k (at_cell (next s))) (Automatic (next s) :: K) (born (VPtr q) s)).
Proof.
  intros K s q k B Stack Was Code. apply (Inspecting _ _ _ (AtPointer (next s) q None)).
  - exact (conj I Stack).
  - split; [exact (kept_pointer s q _ B Was)|apply NativeUnrBufferLogic.fetch_auto_top].
  - apply Code.
Qed.
Lemma node_step : forall E pick c K s e y p v, bounded s -> stacked K ->
  snapshot (memory s) (AtNode p v) -> examining K (AtNode p v) c ->
  NativeUnrMachine.step E enter open pick (Running c K s) = Some (e,y) ->
  followed y.
Proof.
  intros * B Stack Read Code Step. destruct c; cbn [examining] in Code; try contradiction.
  - destruct Code as (proof & j & w & Field & -> & -> & -> & Tag & Cert & Continue).
    cbn [NativeUnrMachine.step perform] in Step.
    destruct (lookup (root p) (memory s)) as [cl|] eqn:Here; [|injection Step as _ <-; apply finished].
    destruct (current p cl); injection Step as _ <-; [|apply finished].
    refine (Inspecting _ _ _ (AtProjection _) Stack _ (Continue (generation cl))).
    subst p. exists proof. split; [|exact Cert]. exists cl,j,w. exact (conj Here (conj Read (conj Tag eq_refl))).
  - destruct Code as [-> Continue]. injection Step as _ <-.
    apply new_pointer; [exact B|exact Stack|exact I|exact Continue].
Qed.
Lemma projection_step : forall E pick c K s e y q, bounded s -> stacked K ->
  snapshot (memory s) (AtProjection q) -> examining K (AtProjection q) c ->
  NativeUnrMachine.step E enter open pick (Running c K s) = Some (e,y) ->
  followed y.
Proof.
  intros * B Stack Read Code Step. destruct c; cbn [examining] in Code; try contradiction.
  destruct Code as [-> Continue]. injection Step as _ <-.
  apply new_pointer; [exact B|exact Stack|exact Read|exact Continue].
Qed.

Lemma use_pointer : forall K s a q last c, stacked K -> framed (Running c K s) ->
  snapshot (memory s) (AtPointer a q last) ->
  scoped K closed c \/ examining K (AtPointer a q last) c ->
  followed (Running c K s).
Proof.
  intros * Stack Frame Read [Done|Next]; [exact (ordinary _ _ _ Stack Frame Done)|].
  exact (Inspecting _ _ _ _ Stack Read Next).
Qed.
Lemma after_load : forall K s a q last p k v, stacked K -> framed (Running (k v) K s) ->
  snapshot (memory s) (AtPointer a q last) ->
  examining K (AtPointer a q last) (Load p k) ->
  fetch (memory s) p = Some v -> followed (Running (k v) K s).
Proof.
  intros * Stack Frame [Was Pointer] Read Here.
  refine (use_pointer _ _ a q (Some (p,v)) _ Stack Frame (conj Was Pointer) (Read v _)).
  intros ->. rewrite Here in Pointer. now injection Pointer.
Qed.
Lemma pointer_step : forall E pick c K s e y a q last, bounded s -> stacked K ->
  snapshot (memory s) (AtPointer a q last) -> examining K (AtPointer a q last) c ->
  NativeUnrMachine.step E enter open pick (Running c K s) = Some (e,y) ->
  framed y -> followed y.
Proof.
  intros * B Stack Read Code Step. destruct c; cbn [examining] in Code; try contradiction;
    cbn [NativeUnrMachine.step perform] in Step.
  - destruct (fetch (memory s) p) as [v|] eqn:Here; [|injection Step as _ <-; intros; apply finished].
    destruct v; injection Step as _ <-; intro Frame;
      first [apply finished|exact (after_load _ _ _ _ _ _ _ _ Stack Frame Read Code Here)].
  - injection Step as _ <-. intro Frame.
    exact (use_pointer _ _ a q None _ Stack Frame Read (Code _)).
  - injection Step as _ <-. intro Frame.
    exact (use_pointer _ _ a q None _ Stack Frame Read (Code _)).
  - destruct (NativeCxxOperands.heap_same _ _); injection Step as _ <-; intro Frame;
      [exact (use_pointer _ _ a q None _ Stack Frame Read Code)|apply finished].
  - injection Step as _ <-. intros _. exact (Inspecting _ (Automatic (next s)::K) (born v s) _ (conj I Stack)
      (kept_cell s a q last v B Read) (Code _)).
  - injection Step as _ <-. intros _. destruct Code as (_ & Seen & Next).
    exact (Inspecting _ (f::K) s (AtPointer a q None) (conj Seen Stack) Read Next).
  - injection Step as _ <-. intro Frame. destruct (Pos.eqb_spec i 95) as [->|Other].
    + exact (ordinary _ (Caller k::K) s (conj (proj2 Code) Stack) Frame
        (other_call certified addr 95 args k K s eq_refl)).
    + destruct Code as (-> & [ptr ->] & Next). rewrite construct.
      exact (Constructor _ _ _ a q Stack Read Next).
  - injection Step as _ <-. intros. apply finished.
Qed.

Lemma review_transition : forall E pick x e y, followed x ->
  (rested certified addr x -> @NativeUnrBufferInput.scoped_body full probe x) ->
  framed x -> NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  framed y -> followed y.
Proof.
  intros * Here Away Frame Step Next. destruct Here as [x Rest|c K s mode Stack Read Code|k K s a q Stack Read Code].
  - exact (ordinary_transition _ _ _ _ _ Rest Away Step).
  - destruct Frame as (G & (_ & _ & B & _) & _).
    destruct mode.
    + exact (node_step _ _ _ _ _ _ _ _ _ B Stack Read Code Step).
    + exact (projection_step _ _ _ _ _ _ _ _ B Stack Read Code Step).
    + exact (pointer_step _ _ _ _ _ _ _ _ _ _ B Stack Read Code Step Next).
  - injection Step as _ <-. exact (Inspecting _ _ _ _ Stack Read Code).
Qed.
End Runtime.

(* Forgetting the origin predicate recovers the unrestricted selector
   traversal, including arbitrary source invocations. *)
Section Unqualified.
Variable addr : nat.
Local Instance unrestricted : traversal := WithoutPairs.
Local Instance scan : monitor := UntilReserve addr.
Lemma choose_node : forall c l h g e z d,
  respects (L.sequel (selecting e) (test_tail (names c l h g e z d) branch)).
Proof. intros. exact (certified_node (fun _ => True) addr c l h g e z d I). Qed.
Lemma checked_function : forall j f code args,
  kernel_function j = Some f ->
  respects (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f args).
Proof.
  intros * Lookup. destruct (Pos.eqb_spec j 321) as [->|Other].
  - assert (Under : kernel_function 321 = Some under_tree) by (vm_compute; reflexivity).
    rewrite Under in Lookup. injection Lookup as <-.
    destruct (first_part (fun _ => True) addr) as [Tests [After _]].
    exact (@choose_proof unrestricted scan ltac:(discriminate 1) code args Tests After choose_node).
  - exact (checked_other (fun _ => True) addr j f code args Lookup Other).
Qed.
Lemma scoped_call : forall j args k K s,
  @NativeUnrBufferInput.scoped_body unrestricted scan (Running (Invoke j args k) K s).
Proof.
  intros. apply (@body_checked unrestricted scan), (@libraries_checked unrestricted scan).
  intros f _ _ Look. apply (checked_function _ _ _ _ Look). intros. exact I.
Qed.
Lemma specific_entry : forall x, rested (fun _ => True) addr x ->
  @NativeUnrBufferInput.scoped_body unrestricted scan x.
Proof.
  intros [c K s| |] Frames; try exact I. destruct c; try exact I.
  - apply scoped_call.
  - exact (other_entry _ _ _ Frames I).
Qed.
Lemma follow_ordinary : forall E pick x e y, rested (fun _ => True) addr x ->
  NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  followed (fun _ => True) addr y.
Proof. intros. exact (ordinary_transition _ _ _ _ _ _ _ H (specific_entry x) H0). Qed.
Lemma follow_step : forall E pick x e y, followed (fun _ => True) addr x ->
  framed x -> NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  framed y -> followed (fun _ => True) addr y.
Proof. intros. exact (review_transition _ _ _ _ _ _ _ H (specific_entry x) H0 H1 H2). Qed.
Theorem along_selection : forall i G d, owed i -> led i G d -> followed (fun _ => True) addr (snd d).
Proof.
  intros i G d Ow Run. induction Run as [sigma|G [sigma x] a e d Run IH Step].
  - apply Dormant. eexists. exact (@begun_in unrestricted scan startable i Ow
      (ltac:(unfold included; apply orb_true_r))).
  - pose proof (frames_along _ _ _ Ow Run) as Frame.
    pose proof (frames_along _ _ _ Ow (LedNext i _ _ _ _ _ Run Step)) as Next.
    unfold stepping, pace in Step. cbn [snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as <- <-. exact (follow_step _ _ _ _ _ IH Frame One Next).
Qed.
End Unqualified.

(* Record the call edge and the exact slot used for its fifth parameter.
   If a by-value argument needs storage, the edge that opens that cell
   lies between function entry and the observation of the count. *)
Definition positioned G sigma c K s := (G,(sigma,Running c K s)) : O.ghost * drawing.
Definition opened_after i first target w a :=
  exists G sigma k K s after,
    let start := positioned G sigma (Begin w k) K s in
    led i G (snd start) /\ next s = a /\ History.follows i first start /\
    History.advances i start after /\ History.follows i after target.
Definition bound_at i first target c r p :=
  match r with
  | RLoc q | RMove q => p = q
  | RVal v => exists w a, coerce kernel_layout conversion_depth (RClass c) v = Some w /\
      p = at_cell a /\ opened_after i first target w a
  end.
Definition check_started i first target arg :=
  exists G sigma j args k K s,
    let start := positioned G sigma (Invoke j args k) K s in
    led i G (snd start) /\ checking_entry j = true /\ entry_number j = 321%positive /\
    List.length args = 7 /\ nth_error args 4 = Some arg /\
    History.advances i start first /\ History.follows i first target.
Definition proof_parameter i target p :=
  exists first arg, check_started i first target arg /\ bound_at i first target C_ProofTerm arg p.

Section Binding.
Variables (i : invocation) (target : O.ghost * drawing) (addr : nat).
Local Instance focus : traversal := SelectProof (proof_parameter i target).
Local Instance review_slot : monitor := UntilReserve addr.

(* Only the prefix of parameter binding precedes the first point at
   which the proof's address is fixed. An unwind drops this prefix. *)
Fixpoint binding first K c {struct c} : Prop :=
  match c with
  | Load _ k | Peek _ k => forall v, scoped K closed (k v) \/ binding first K (k v)
  | Anchor _ k => forall p, scoped K closed (k p) \/ binding first K (k p)
  | Acquire _ k => scoped K closed k \/ binding first K k
  | Begin v k => forall a, opened_after i first target v a ->
      let J := Automatic a :: K in let next := k (at_cell a) in
      scoped J closed next \/ binding first J next
  | _ => False
  end.
Definition entering first K c := scoped K closed c \/ binding first K c.
Definition entering_scope first {A} (p : L.prog A) :=
  forall K k, (forall v, scoped K closed (k v)) -> entering first K (p k).
Lemma class_binding : forall first A c r (body : place -> L.prog A),
  (forall p, bound_at i first target c r p -> entering_scope first (body p)) ->
  entering_scope first (L.bind_reference kernel_layout (RClass c) r body).
Proof.
  intros first A c [v|q|q] body Next K k Ret.
  - change (entering first K (L.given Construct
      (coerce kernel_layout conversion_depth (RClass c) v)
      (fun w => L.with_cell w body k))).
    destruct (coerce _ _ _ _) as [w|] eqn:Value; [|left; exact I].
    right. intros a Born. apply Next; [exists w,a; auto|intros u; exact (Ret u)].
  - right. intro v. cbn [L.sequel L.done].
    destruct (_ || _); [apply Next; [reflexivity|exact Ret]|left; exact I].
  - right. intro v. cbn [L.sequel L.done].
    destruct (_ || _); [apply Next; [reflexivity|exact Ret]|left; exact I].
Qed.

Lemma enter_copy : forall first K w k, (forall v, entering first K (k v)) ->
  entering first K (L.copy w k).
Proof.
  intros first K w k Next. unfold L.copy.
  destruct (copying w); [destruct (owns_storage w)| |].
  - right. apply Next.
  - apply Next.
  - right. left. exact I.
  - left. exact I.
Qed.
Lemma enter_given : forall first K o k, (forall v : value, entering first K (k v)) ->
  entering first K (L.given Construct o k).
Proof. intros first K [x|] k Next; [apply Next|left; exact I]. Qed.
Lemma enter_load : forall first K p k, (forall v, entering first K (k v)) ->
  entering first K (L.load p k).
Proof. intros. right. assumption. Qed.
Local Ltac initialized_vector :=
  lazymatch goal with
  | |- entering _ _ (L.copy _ _) => apply enter_copy; assumption
  | |- entering _ _ (L.given _ _ _) => apply enter_given; assumption
  | |- entering _ _ (L.fault _ _) => left; exact I
  | |- entering _ _ (L.sequel (L.given _ _) _ _) =>
      unfold L.sequel at 1; apply enter_given; intro; initialized_vector
  | |- entering _ _ (L.sequel (L.load _) _ _) => unfold L.sequel at 1; apply enter_load; intro; initialized_vector
  | |- entering _ _ ((match ?x with _ => _ end) _) => destruct x; initialized_vector
  end.
Lemma enter_vector : forall first K t v k, (forall w, entering first K (k w)) ->
  entering first K (L.initialize kernel_layout (RVec t) v k).
Proof.
  intros first K t v k Next. unfold L.initialize. initialized_vector.
Qed.
Lemma vector_binding : forall first A t r (body : place -> L.prog A),
  (forall p, entering_scope first (body p)) ->
  entering_scope first (Text.bind_present kernel_layout (RVec t) r body).
Proof.
  intros first A t [v|q|q] body Next K k Ret.
  - apply enter_vector. intro w. right. intros a _. apply Next. intros u. exact (Ret u).
  - right. intro p. apply Next. exact Ret.
  - right. intro p. apply Next. exact Ret.
Qed.

Lemma body_certified : forall c l h g e z d,
  proof_parameter i target e -> respects (at_body (names c l h g e z d)).
Proof.
  intros * Cert.
  destruct (first_part (proof_parameter i target) addr) as [Tests [After _]].
  refine (@branch_scope focus review_slot ltac:(discriminate 1) _ e (selection_names c l h g e z d)
    _ Tests After (certified_node _ _ _ _ _ _ _ _ _ Cert)).
  unfold names. repeat (apply linked_cons; [|exact I]). apply linked_empty.
Qed.
Lemma after_argument : forall first code c l h g e z d, proof_parameter i target e ->
  entering_scope first
    (Text.bind_entry kernel_names kernel_layout marks under_scope code 5
      (skipn 5 parameters) [z;d]
      (skipn 2 (names c l h g e e e)) at_body).
Proof.
  intros * Cert.
  assert (Safe : respects (Text.bind_entry kernel_names kernel_layout marks under_scope code 5
      (skipn 5 parameters) [z;d] (skipn 2 (names c l h g e e e)) at_body)).
  { unfold parameters. cbn [skipn Text.bind_entry].
    rewrite plain_parameter by discriminate. apply reference_scope. intro lim.
    rewrite plain_parameter by discriminate. apply bind_scope; [apply into_scope|].
    intro v. apply cell_scope. intro b.
    exact (body_certified c l h g e lim b Cert). }
  intros K k Ret. left. exact (Safe K k Ret).
Qed.
Lemma entry_under : forall first code args,
  (forall arg, List.length args = 7 -> nth_error args 4 = Some arg -> check_started i first target arg) ->
  entering_scope first (under_run code args).
Proof.
  intros first code args Start.
  destruct args as [|a [|b [|c [|d [|e [|f [|g [|x rest]]]]]]]];
    try solve [intros K k Ret; left; exact I].
  change (entering_scope first (Text.bind_entry kernel_names kernel_layout marks under_scope code 0
    parameters [a;b;c;d;e;f;g] [] at_body)).
  unfold parameters. cbn [Text.bind_entry].
  rewrite plain_parameter by discriminate. apply class_binding. intros ctx _.
  rewrite plain_parameter by discriminate. apply vector_binding. intro loc.
  rewrite plain_parameter by discriminate. apply vector_binding. intro prem.
  rewrite plain_parameter by discriminate. apply class_binding. intros goal _.
  rewrite plain_parameter by discriminate. apply class_binding. intros proof Slot.
  apply (after_argument first code ctx loc prem goal proof f g).
  exists first,e. exact (conj (Start e eq_refl eq_refl) Slot).
Qed.

Definition tracking point :=
  followed (proof_parameter i target) addr (snd (snd point)) \/
  match snd (snd point) with
  | Running c K _ => stacked K /\ exists first,
      History.follows i first point /\ binding first K c
  | _ => False
  end.
Lemma activated : forall first G sigma c K s, stacked K -> framed (Running c K s) ->
  History.follows i first (positioned G sigma c K s) ->
  entering first K c -> tracking (positioned G sigma c K s).
Proof.
  intros * Stack Frame Path [Code|Bind].
  - left. exact (ordinary _ _ _ _ _ Stack Frame Code).
  - right. split; [exact Stack|]. exists first. exact (conj Path Bind).
Qed.
Lemma choose_entry : forall x, outside x \/ exists j args k K s,
  x = Running (Invoke j args k) K s /\ checking_entry j = true.
Proof.
  intros [c K s| |]; try solve [left; exact I]. destruct c; try solve [left; exact I].
  destruct (checking_entry i0) eqn:Test.
  - right. exists i0,args,k,K,s. auto.
  - left. exact Test.
Qed.
Lemma entry_program : forall j args, checking_entry j = true ->
  entry_number j = 321%positive /\
  enter j args = under_run (snd (entry_of (mk_limit marks) j)) args Return.
Proof.
  intros j args Test. unfold checking_entry in Test.
  destruct (mark_at marks j) eqn:Mark; [discriminate|].
  destruct (table_at marks j) eqn:Table; [discriminate|].
  apply Pos.eqb_eq in Test. split; [exact Test|].
  rewrite NativeUnrCalls.same_entered.
  unfold NativeUnrRun.kernel_enter, Text.function_body, Text.function_program.
  rewrite Mark, Table. unfold entry_number in Test. rewrite Test.
  assert (Under : kernel_function 321 = Some under_tree) by (vm_compute; reflexivity).
  now rewrite Under.
Qed.
Lemma invoked_stack : forall j args k K s, checking_entry j = true ->
  followed (proof_parameter i target) addr (Running (Invoke j args k) K s) ->
  stacked (Caller k :: K).
Proof.
  intros * Target Here. inversion Here as [x Rest|c J t mode Stack Seen Code|]; subst.
  - destruct Rest as (H & [Stack _] & fresh & (_ & _ & Call) & _).
    exact (conj (proj2 (@calling_rest focus _ _ _ Call)) Stack).
  - destruct mode; try contradiction. cbn [examining] in Code.
    destruct (Pos.eqb_spec j 95) as [->|Other]; [discriminate|].
    destruct Code as [-> _]. discriminate.
Qed.

Lemma enter_step : forall E pick G sigma x e H tau y,
  led i G (sigma,x) -> followed (proof_parameter i target) addr x ->
  History.advances i (G,(sigma,x)) (H,(tau,y)) -> History.follows i (H,(tau,y)) target ->
  framed x -> NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  framed y -> tracking (H,(tau,y)).
Proof.
  intros * Run Here Edge Path Frame Step Next. destruct (choose_entry x) as [Away|(j & args & k & K & s & -> & Test)].
  - left. exact (review_transition _ _ _ _ _ _ _ Here
      (fun Rest => other_entry _ _ _ Rest Away) Frame Step Next).
  - injection Step as _ <-. destruct (entry_program j args Test) as [Entry Body].
    refine (activated (H,(tau,_)) H tau (enter j args) (Caller k :: K) s
      (invoked_stack _ _ _ _ _ Test Here) Next (rt_refl _ _ _) _).
    rewrite Body in Edge, Path |- *. apply entry_under; [|intros; exact I].
    intros arg Size Arg. exists G,sigma,j,args,k,K,s.
    exact (conj Run (conj Test (conj Entry (conj Size (conj Arg (conj Edge Path)))))).
Qed.
Lemma binding_step : forall E pick G sigma c K s e H tau y first,
  led i G (sigma,Running c K s) -> stacked K ->
  History.follows i first (positioned G sigma c K s) ->
  binding first K c ->
  History.advances i (positioned G sigma c K s) (H,(tau,y)) -> History.follows i (H,(tau,y)) target ->
  NativeUnrMachine.step E enter open pick (Running c K s) = Some (e,y) ->
  framed y -> tracking (H,(tau,y)).
Proof.
  intros * Run Stack Prefix Bind Edge Path Step Frame.
  assert (ToNext : History.follows i first (H,(tau,y))).
  { eapply rt_trans; [exact Prefix|apply rt_step; exact Edge]. }
  destruct c; cbn [binding] in Bind; try contradiction; cbn [NativeUnrMachine.step perform] in Step.
  - destruct (fetch (memory s) p) as [v|]; [|injection Step as _ <-; left; apply finished].
    destruct v; injection Step as _ <-; first [left; apply finished|
      eapply (activated first H tau _ K s Stack Frame ToNext); apply Bind].
  - destruct (fetch (memory s) p); injection Step as _ <-; [|left; apply finished].
    apply (activated first H tau _ K s Stack Frame ToNext). apply Bind.
  - destruct (lookup _ _) as [cl|]; [destruct (current _ cl)|];
      injection Step as _ <-; try solve [left; apply finished].
    apply (activated first H tau _ K s Stack Frame ToNext). apply Bind.
  - destruct (serve _ _ _ _); injection Step as _ <-.
    + destruct Frame as [J [_ Rest]]. left. apply Dormant. exists J. exact (conj Stack Rest).
    + exact (activated first H tau _ K _ Stack Frame ToNext Bind).
  - injection Step as _ <-.
    refine (activated first H tau _ (Automatic (next s)::K) _ (conj I Stack) Frame ToNext (Bind _ _)).
    exists G,sigma,k,K,s,(positioned H tau (k (at_cell (next s))) (Automatic (next s)::K) (born v s)).
    exact (conj Run (conj eq_refl (conj Prefix (conj Edge Path)))).
Qed.

Theorem along_parameters : forall G d, owed i -> led i G d ->
  History.follows i (G,d) target -> tracking (G,d).
Proof.
  intros G d Ow Run. induction Run as [sigma|G [sigma x] a e d Run IH Step]; intros Path.
  - left. apply Dormant. eexists. exact (@begun_in focus review_slot startable i Ow
      (ltac:(unfold included; apply orb_true_r))).
  - assert (Edge : History.advances i (G,(sigma,x)) (ghosted G x,d)).
    { split; [reflexivity|now exists a,e]. }
    specialize (IH (rt_trans _ _ _ _ _ (rt_step _ _ _ _ Edge) Path)).
    pose proof (frames_along _ _ _ Ow Run) as Frame.
    pose proof (frames_along _ _ _ Ow (LedNext i _ _ _ _ _ Run Step)) as Next.
    unfold stepping, pace in Step. cbn [snd] in Step.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
    injection Step as <- <-.
    destruct IH as [Here|Binder].
    + exact (enter_step _ _ _ _ _ _ _ _ _ Run Here Edge Path Frame One Next).
    + destruct x as [c K s| |]; try contradiction. destruct Binder as (Stack & first & Prefix & Bind).
      exact (binding_step _ _ _ _ _ _ _ _ _ _ _ _ Run Stack Prefix Bind Edge Path One Next).
Qed.
End Binding.

Lemma member_injective : forall f x y,
  NativeCxxValue.member x f = NativeCxxValue.member y f -> x = y.
Proof.
  intros f [a v p] [b w q] Eq. injection Eq as -> -> Get.
  apply app_inv_tail in Get. now subst.
Qed.
Lemma no_direct : forall certified p n k K src,
  @scoped (SelectProof certified) (UntilReserve (root p)) K src
    (Invoke 95 [RLoc p;n] k) -> False.
Proof.
  intros * (_ & _ & Call).
  pose proof (@calling_rest (SelectProof certified) _ _ _ Call) as [Size _].
  exact (proj2 (Size eq_refl eq_refl) _ _ eq_refl _ eq_refl eq_refl).
Qed.
Theorem parameter_at_load : forall i G sigma q h K s v p n k,
  owed i -> led i G (sigma,Running (Load (NativeCxxValue.member q F_facts) h) K s) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v ->
  h v = Invoke 95 [RLoc p;n] k ->
  exists proof, selected (memory s) proof q /\ proof_parameter i
    (positioned G sigma (Load (NativeCxxValue.member q F_facts) h) K s) proof.
Proof.
  intros * Ow Run Read Call. pose proof (along_parameters i _ (root p) G _ Ow Run (rt_refl _ _ _)) as [Here|Binder].
  2: { destruct Binder as (_ & first & _ & Bind). specialize (Bind v). rewrite Call in Bind.
       destruct Bind as [Direct|[]]. exact (False_rect _ (no_direct _ _ _ _ _ _ Direct)). }
  cbn [snd] in Here. inversion Here as [x Rest|c J t mode Stack Seen Code|]; subst.
  - destruct Rest as (H & _ & src & Valid & _).
    specialize (Valid v). rewrite Call in Valid. destruct Valid as [Direct|[]].
    exact (False_rect _ (no_direct _ _ _ _ _ _ Direct)).
  - destruct mode as [u w|u|a r last]; [contradiction|contradiction|].
    destruct Seen as [Was Ptr].
    assert (Value : NativeCxxValue.member q F_facts = at_cell a -> v = VPtr r).
    { intro Eq. rewrite Eq, Ptr in Read. now injection Read. }
    specialize (Code v Value).
    rewrite Call in Code. destruct Code as [Direct|[Count _]].
    + exact (False_rect _ (no_direct _ _ _ _ _ _ Direct)).
    + destruct Count as (arg & base & w & m & -> & Eq & _).
      assert (Same : NativeCxxValue.member q F_facts = NativeCxxValue.member base F_facts).
      { exact (f_equal (fun o => match o with Some (p,_) => p | None => q end) Eq). }
      apply member_injective in Same. subst base. exact Was.
Qed.

Theorem selected_at_load : forall i G sigma q h K s v p n k,
  owed i -> led i G (sigma,Running (Load (NativeCxxValue.member q F_facts) h) K s) ->
  fetch (memory s) (NativeCxxValue.member q F_facts) = Some v ->
  h v = Invoke 95 [RLoc p;n] k ->
  exists proof, selected (memory s) proof q.
Proof.
  intros * Ow Run Read Call.
  destruct (parameter_at_load _ _ _ _ _ _ _ _ _ _ _ Ow Run Read Call) as (proof & Chosen & _).
  now exists proof.
Qed.
Theorem reserve_selects : forall i G sigma p n k K s,
  owed i -> led i G (sigma,Running (Invoke 95 [RLoc p;n] k) K s) ->
  exists proof q v h m,
    selected (memory s) proof q /\
    led i G (sigma,Running (Load (NativeCxxValue.member q F_facts) h) K s) /\
    fetch (memory s) (NativeCxxValue.member q F_facts) = Some v /\
    size_of v = Some m /\ n = RVal (VSize m) /\ h v = Invoke 95 [RLoc p;n] k.
Proof.
  intros * Ow Run.
  destruct (NativeUnrBufferPreceding.reserve_last _ _ _ _ _ _ _ Ow Run)
    as (q & v & h & r & m & Ld & Read & Size & Args & Call).
  destruct (selected_at_load _ _ _ _ _ _ _ _ _ _ _ Ow Ld Read Call) as [proof Chosen].
  exists proof,q,v,h,m. injection Args as _ Eq.
  exact (conj Chosen (conj Ld (conj Read (conj Size (conj Eq Call))))).
Qed.

End AtSelection.
