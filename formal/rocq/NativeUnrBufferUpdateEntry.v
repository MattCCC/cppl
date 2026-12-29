(* Check precisely the functions requiring assignment analysis with
   their actual entry links. The other functions, including constructors,
   use the general statement and initialization rules. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxInduction NativeCxxParser
  NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeCxxTyping NativeCxxOperands
  NativeCxxOrder NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferReview NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferTableScope
  NativeUnrBufferBindings NativeUnrBufferOperands NativeUnrBufferDispatch NativeUnrBufferExpressions
  NativeUnrBufferControl NativeUnrBufferStatements NativeUnrBufferDirect NativeUnrBufferDestinations
  NativeUnrBufferUpdateExpr NativeUnrBufferUpdateLocals NativeUnrBufferUpdateDeclaration
  NativeUnrBufferUpdateScan NativeUnrBufferUpdateBody NativeUnrBufferClosures NativeUnrBufferInput.
From CppL Require NativeUnrRunWithin NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).

Section LocalCheck.
Variables (writable : nat -> Prop) (base : nat + (place -> value -> Prop)).
Local Instance focus : traversal := TraceUpdates writable (alternative writable base).
Local Instance record : monitor := update_watch base.
Local Abbreviation known := (locals writable (alternative writable base) base).

Lemma assigned_call : forall j f code args s, kernel_function j = Some f ->
  fn_body f = Some s -> assigned_body writable base f s = true ->
  respects (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f args).
Proof.
  intros * Found Body Test. apply andb_prop in Test as [T Scan].
  apply andb_prop in T as [Ordinary Names]. apply negb_true_iff in Ordinary.
  pose proof (proj1 (NativeUnrRunWithin.function_listed _ _ Found)) as Listed.
  pose proof (proj1 (forallb_forall _ _) (@checked_around focus record) (j,f) Listed) as Around.
  apply andb_prop in Around as [Defaults _].
  unfold Text.run_function. rewrite Body. destruct (kind_of _ _ _) as [kind|]; [|apply fault_scope].
  apply guarded_scope.
  assert (Run : forall env rs, known true fields env ->
    respects (Text.complete kernel_names kernel_global kernel_layout kernel_tables marks
      (scope_of f) f rs (fun vs =>
        Text.bind_entry kernel_names kernel_layout marks (scope_of f) code 0 (fn_params f) vs env
          (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks (scope_of f) kind s)))).
  { intros env rs Env. apply complete_scope.
    - intros e H. apply (eval_scope e (proj1 (forallb_forall _ _) Defaults (Some e) H)); [discriminate 1|apply linked_empty].
    - intros. apply bind_entry_names; [discriminate 1|]. intros ls Add. unfold Text.body_in.
      apply bind_scope; [|apply result_scope].
      exact (inner_pass writable base s (program_pass _ _ _) true (scope_of f) _ fields _ _ _
        (fun _ => eq_refl) (keep_names _ _ _ _ _ _ _ _ Names Add Env) Scan). }
  destruct (_ || _); [apply Run; apply empty_local|].
  rewrite Ordinary. destruct args; [apply fault_scope|]. apply located_scope. intro.
  apply Run, keep_local; [apply empty_local|reflexivity|exact I].
Qed.

Lemma checked_call : forall j f code args, kernel_function j = Some f ->
  respects (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks code f args).
Proof.
  intros * Found. destruct (NativeUnrRunWithin.function_listed _ _ Found) as [Listed Client].
  destruct (fn_body f) as [s|] eqn:Body; [|now apply defaulted_scope].
  pose proof (proj1 (forallb_forall _ _) (captured_assignments writable base) (j,f) Listed) as T.
  unfold captured_row in T. cbn [snd] in T. rewrite Client, Body in T. cbn [orb] in T.
  apply orb_prop in T as [Normal|Local]; [|exact (assigned_call _ _ _ _ _ Found Body Local)].
  apply function_scope; [discriminate 1|]. apply (@pieces_from_body focus record j f Found); [discriminate 1|].
  intros other Same. rewrite Body in Same. injection Same as <-.
  apply (@body_with_test focus record j f s Found); [discriminate 1| |exact Body].
  pose proof (proj1 (forallb_forall _ _) (@checked_bodies with_closures record) (j,f) Listed) as Usual.
  cbn [snd] in Usual. unfold body_ok in *. rewrite Client, Body in Usual |- *.
  cbn [orb] in Usual. apply andb_prop in Usual as [Class _].
  apply andb_true_intro. split; [|reflexivity]. cbn [orb]. apply andb_true_intro. exact (conj Class Normal).
Qed.

Lemma checked_closure : forall sc s, checked_text s = true -> block_scope sc s.
Proof.
  intros sc s T. change (unmarked_locals s && (instructions s || alternative writable base s) = true) in T.
  apply andb_prop in T as [Plain Pass]. apply orb_prop in Pass as [Normal|Local].
  - exact (closure_program focus sc s ltac:(discriminate 1) Plain Normal).
  - intros kind env Env.
    assert (L : known false [] env).
    { split; [split; [exact Env|intros x H; contradiction]|discriminate]. }
    exact (inner_pass writable base s (program_pass _ _ _) false check_scope sc [] _ _ _
      (fun H => False_rect _ (diff_false_true H)) L Local).
Qed.

Theorem updated_entry : forall x, @in_frames record focus x -> @scoped_body focus record x.
Proof.
  intros [c K s| |] Frames; try exact I. destruct c; try exact I.
  - apply (@body_checked focus record), (@libraries_checked focus record).
    intros f _ _ Look.
    apply (checked_call _ _ _ _ Look). intro. exact I.
  - apply (@body_checked focus record), (@libraries_checked focus record).
    destruct f as [self sc kind ps body env].
    destruct Frames as (G & _ & fresh & [A _] & _).
    inversion A as [self' sc' kind' ps' body' env' Test Links]; subst.
    apply (@lambda_scope focus record); [now apply checked_closure|intros _; exact A|intro; exact I].
Qed.
End LocalCheck.
