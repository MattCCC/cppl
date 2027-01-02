(* The object discipline is preserved by formation of member commands
   from the captured syntax, including their suspended continuations. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeKernelProgram
  NativeUnrTarget NativeUnrBufferMachine NativeUnrBufferLibrary NativeUnrBufferSource NativeUnrFrameSpots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope bprog_scope.

Definition bound_object b :=
  match b with BObj _ l | BLvalue _ l | BXvalue _ l => object l end.
Definition scoped (env : benv) := forall x b, assoc x env = Some b -> bound_object b.
Local Lemma empty : scoped [].
Proof. unfold scoped. discriminate. Qed.
Local Lemma extend : forall env x b, scoped env -> bound_object b -> scoped ((x,b) :: env).
Proof.
  intros * Scope H y a At. cbn [assoc] in At. destruct (String.eqb y x).
  - injection At as <-. exact H.
  - exact (Scope _ _ At).
Qed.
Local Lemma field : forall l s, object l -> object (member_spot l s).
Proof.
  induction l as [|[a g path]| |l IH]; intros s H; try exact I; [|exact (IH _ H)].
  destruct path as [|[] rest]; exact H.
Qed.
Local Lemma receiver : forall env l, scoped env -> this_spot env = Some l -> object l.
Proof.
  intros * Scope H. unfold this_spot in H.
  destruct (assoc "this" env) as [[| |]|] eqn:Here; try discriminate.
  injection H as <-. exact (Scope _ _ Here).
Qed.

Section Source.
Variable N : names.
Variable E : platform.
Variable t : rty.
Local Abbreviation run := (NativeUnrBufferSource.eval N E t kernel_ops).
Local Abbreviation stmt_of := (exec_stmt N E t kernel_ops).

Local Lemma named : forall sc env x, scoped env -> within item (name N sc env x).
Proof.
  intros * Scope. unfold name. destruct (assoc x env) as [[]|] eqn:Here;
    try (apply pure; exact (Scope _ _ Here)).
  destruct (field_type N sc x), (intern N x), (this_spot env) eqn:This; try apply blocked.
  apply pure. apply field. exact (receiver _ _ Scope This).
Qed.
Local Lemma method : forall c i l rs,
  object l -> Forall item rs -> within item (call_member t c i l rs).
Proof.
  intros * L R. unfold call_member. elementary. constructor; assumption.
Qed.
Local Ltac library :=
  lazymatch goal with
  | |- within _ (o_construct _ _ _) => apply constructs
  | |- within _ (o_destroy _ _) => apply destroys
  | |- within _ (o_limit _ _) => apply limits
  | |- within _ (o_less _ _ _) => apply compares
  | |- within _ (o_allocate _ _ _) => apply allocates
  | |- within _ (o_deallocate _ _ _) => apply releases
  | |- within _ (o_span _ _ _) => apply spans
  | |- within _ (o_element _ _ _) => apply indexes
  | |- within _ (o_cast _ ?t ?v) => exact (casts t v)
  | |- within _ (o_assign _ _ _) => apply assigns
  | |- within _ (o_compound _ _ _ _) => apply compounds
  | |- within _ (o_combine _ _ _ _) => apply combines
  | |- within _ (o_truth _ ?r) => refine (tests r _)
  | |- within _ (o_arm _ ?x ?y ?m) => refine (arm x y m _)
  | |- within _ (o_into _ _ _) => apply converts_owned
  end.
Local Ltac builtin rs :=
  destruct rs as [|a [|b [|d rest]]];
    repeat match goal with F : Forall _ (_ :: _) |- _ => inversion F; subst; clear F end;
    repeat first [assumption|library|primitive].
Local Lemma function : forall sc f ts rs,
  Forall item rs -> within item (call_named N t kernel_ops sc f ts rs).
Proof. intros sc f ts rs Args. unfold call_named. builtin rs. Qed.
Local Lemma alloc : forall sc u m rs,
  Forall item rs -> within item (allocator N t kernel_ops sc u m rs).
Proof. intros sc u m rs Args. unfold allocator. builtin rs. Qed.

Local Lemma expression : forall sc env, scoped env -> forall e, within item (run sc env e).
Proof.
  intros sc env Scope. fix IH 1. intro e.
  destruct e as [ | | | | | |x ts| | |a i|fn es| | |op a|op a b|a b| |c a b|u a| | | | ];
    cbn [NativeUnrBufferSource.eval]; try apply blocked; try (apply pure; exact I).
  - elementary.
  - destruct (String.eqb x "sizeof"); [elementary|apply named; assumption].
  - repeat first [lazymatch goal with |- within _ (run _ _ _) => apply IH end|library|primitive|assumption].
  - assert (Args : within (Forall item)
      ((fix args (xs : list expr) : bprog (list hrv) := match xs with [] => done []
        | a :: xs => r <- run sc env a ; rest <- args xs ; done (r :: rest) end) es)).
    { induction es as [|a es Tail]; [apply pure; constructor|].
      link; [apply IH|]. link; [exact Tail|]. apply pure. constructor; assumption. }
    destruct fn as [ | | | | | |f ts|a m| | | | | | | | | | | | | |i|a indirect c i];
      try apply blocked.
    + destruct (String.eqb f "std::move").
      * destruct es as [|a [|b es]]; try apply blocked. link; [apply IH|].
        apply pure. match goal with H : item ?r |- _ => destruct r; exact H end.
      * destruct (String.eqb f "std::forward").
        -- destruct es as [|a es]; [apply blocked|]. destruct a; try apply blocked.
           destruct es; [|apply blocked].
           match goal with |- within _ (match assoc ?x env with _ => _ end) =>
             destruct (assoc x env) as [[]|] eqn:Here end;
             first [apply blocked|apply pure; exact (Scope _ _ Here)].
        -- link; [exact Args|apply function; assumption].
    + destruct a; try apply blocked.
      match goal with |- within _ (match assoc ?x env with _ => _ end) =>
        destruct (assoc x env); [apply blocked|];
        destruct (allocator_of (field_type N sc x)); [|apply blocked]
      end.
      link; [exact Args|apply alloc; assumption].
    + link; [exact Args|apply calls; assumption].
    + destruct a; try apply blocked. destruct indirect; [|apply blocked].
      destruct (this_spot env) eqn:This; [|apply blocked].
      link; [exact Args|apply method; [exact (receiver _ _ Scope This)|assumption]].
  - destruct op; repeat first [lazymatch goal with |- within _ (run _ _ _) => apply IH end|library|primitive|assumption].
  - destruct op; repeat first [lazymatch goal with |- within _ (run _ _ _) => apply IH end|library|primitive|assumption].
  - repeat first [lazymatch goal with |- within _ (run _ _ _) => apply IH end|library|primitive|assumption].
  - repeat first [lazymatch goal with |- within _ (run _ _ _) => apply IH end|library|primitive|assumption].
  - repeat first [lazymatch goal with |- within _ (run _ _ _) => apply IH end|library|primitive|assumption].
Qed.


Local Lemma auto_scope : forall A (P : A -> Prop) v m,
  (forall l, object l -> within P (m l)) -> within P (with_auto v m).
Proof. intros * H k K p. apply H; [exact I|]. intros x X. exact (K x X). Qed.
Local Lemma automatic : forall A (P : A -> Prop) v m,
  (forall l, object l -> within P (m l)) -> within P (local v m).
Proof. intros * H. destruct v; first [apply blocked | apply auto_scope; exact H]. Qed.
Local Lemma followed : forall m n,
  within flow m -> within flow n -> within flow (then_ m n).
Proof.
  intros * H G. unfold then_. eapply chain; [exact H|].
  intros [] V; first [exact G|apply pure; exact V].
Qed.
Local Lemma revolutions : forall cond body last, within any cond ->
  within flow body -> within flow last -> within flow (NativeUnrBufferLibrary.repeat cond body last).
Proof.
  intros * Test Body Last k K. split; [|exact K]. apply Test. intros [] _; [|exact I].
  apply Body. intros [] V; first [exact V|apply Last; intros; exact I].
Qed.
Local Lemma guarded : forall m handlers, within flow m ->
  (forall ex z, handlers ex = Some z -> within flow z) ->
  within flow (catching m handlers).
Proof.
  intros * Action Handle k K. split.
  - intro ex. destruct (handlers ex) eqn:Here; [exact (Handle _ _ Here k K)|exact I].
  - apply Action. intros c C. exact (K c C).
Qed.
Local Lemma init_expr : forall sc env u i, scoped env ->
  within any (init_value N E t kernel_ops sc env u i).
Proof.
  intros * Scope. unfold init_value.
  repeat first [apply expression; assumption|library|primitive|assumption].
Qed.
Local Lemma moved : forall sc env e, scoped env -> within item
  (match e with
   | EId x _ => match assoc x env with Some (BObj _ l) => done (HMove l) | _ => run sc env e end
   | _ => run sc env e end).
Proof.
  intros * Scope. destruct e; try (apply expression; exact Scope).
  match goal with |- within _ (match assoc ?x env with _ => _ end) =>
    destruct (assoc x env) as [[]|] eqn:Here end;
    first [apply expression; exact Scope|apply pure; exact (Scope _ _ Here)].
Qed.


Local Ltac execute IH :=
  repeat first
    [assumption | lazymatch goal with |- within _ (run _ _ _) => apply expression; assumption end
    | lazymatch goal with
      | |- within _ (exec_stmt _ _ _ _ _ _ _ _ _ _) =>
          apply IH; [assumption|intros ? ?]
      | |- within _ (then_ _ _) => apply followed
      | |- within _ (NativeUnrBufferLibrary.repeat _ _ _) => apply revolutions
      | |- within _ (local _ _) => apply automatic; intros ? ?
      | |- within _ (init_value _ _ _ _ _ _ _ _) => apply init_expr; assumption
      | |- scoped (_ :: _) => apply extend; [assumption|assumption]
      | |- flow HNext => exact I
      end
    | library | primitive].

Local Lemma statement : forall sc kind s cur env k, scoped env ->
  (forall e, scoped e -> within flow (k e)) -> within flow (stmt_of sc kind cur env s k).
Proof.
  intros sc kind. fix IH 1.
  intros s cur env k Scope Rest.
  destruct s as [|a b|a|e|u x i| | | |[e|]|es|q init c a b|c a|first c e a| | | | |[e|]|a handlers];
    cbn [exec_stmt]; try apply blocked; try (apply Rest; assumption); try (apply pure; exact I).
  - apply IH; [exact Scope|]. intros. apply IH; assumption.
  - apply followed; [apply IH; [exact Scope|intros; apply pure; exact I]|apply Rest; exact Scope].
  - link; [apply expression; exact Scope|apply Rest; exact Scope].
  - destruct (is_reference u); [apply blocked|].
    match goal with |- within _ (match ?t with _ => _ end) => destruct t end; [|apply blocked].
    link; [apply init_expr; exact Scope|]. apply automatic. intros. apply Rest. apply extend; assumption.
  - clear IH. destruct kind.
    + link; [apply moved; exact Scope|]. link; [apply converts_owned; assumption|apply pure; exact I].
    + execute expression.
  - clear IH. destruct es as [|a [|b [|d rest]]]; try apply blocked. destruct kind as [w|]; try apply blocked.
    destruct w; try apply blocked. execute expression.
  - destruct c; try apply blocked. apply followed; [|apply Rest; exact Scope]. execute IH.
  - destruct c; try apply blocked. apply followed; [|apply Rest; exact Scope]. execute IH.
  - apply followed; [|apply Rest; exact Scope]. execute IH.
  - elementary.
  - elementary.
  - apply followed; [|apply Rest; exact Scope]. apply guarded.
    + apply IH; [exact Scope|intros; apply pure; exact I].
    + intros ex z. induction handlers as [|[u h] tail Next]; [discriminate|].
      destruct (catches u ex); [|exact Next].
      intro Eq. injection Eq as <-. apply IH; [exact Scope|intros; apply pure; exact I].
Qed.


Local Lemma declared_arg : forall sc f u x r env k, scoped env -> item r ->
  (forall e, scoped e -> within item (k e)) -> within item (declare N t kernel_ops sc f u x r env k).
Proof.
  intros * Scope R Rest. destruct u; cbn [declare].
  all: try (match goal with |- within _ (match htyped ?n ?i ?s ?u with _ => _ end) =>
    destruct (htyped n i s u); [link; [apply converts_owned; exact R|apply automatic; intros;
      apply Rest; apply extend; assumption]|apply blocked] end).
  all: destruct r; repeat first [apply auto_scope; intros|apply Rest; apply extend; assumption|primitive].
Qed.
Local Lemma parameters : forall sc f ps rs env k, scoped env -> Forall item rs ->
  (forall e, scoped e -> within item (k e)) -> within item (bind_params N t kernel_ops sc f ps rs env k).
Proof.
  intros sc f ps. induction ps as [|p ps IH]; intros [|r rs] env k Scope Args Rest;
    cbn [bind_params]; try apply blocked; [apply Rest; exact Scope|].
  inversion Args; subst. apply declared_arg; [assumption|assumption|].
  intros. apply IH; assumption.
Qed.
Local Lemma defaults : forall sc fields,
  within any (default_members N E t kernel_ops sc fields).
Proof.
  intros sc fields. induction fields as [|f fs IH]; [apply pure; exact I|].
  cbn [default_members]. destruct (intern N (fld_name f)); [|apply blocked].
  eapply chain with (P:=any).
  - repeat first [apply init_expr; apply empty|primitive].
  - intros. link; [exact IH|apply pure; exact I].
Qed.
Local Lemma noexcept : forall f m, within item m ->
  within item (if fn_noexcept f then quiet m else m).
Proof.
  intros * H. destruct (fn_noexcept f); [|exact H].
  intros k K. split; [exact I|]. apply H. intros r R. exact (K r R).
Qed.
Local Lemma result : forall kind c, flow c -> within item (returned kind c).
Proof. intros * C. unfold returned. elementary. Qed.
Local Lemma body : forall f args, Forall item args -> within item (run_function N E t kernel_ops f args).
Proof.
  intros * Args. unfold run_function. destruct (fn_body f) as [s|].
  - match goal with |- within _ (match hkind ?n ?i ?sc ?ty with _ => _ end) =>
      destruct (hkind n i sc ty) as [kind|] end; [|apply blocked].
    apply noexcept.
    assert (Run : forall env rs, scoped env -> Forall item rs ->
      within item (bind_params N t kernel_ops (scope_of f) f (fn_params f) rs env
        (fun env => c <- stmt_of (scope_of f) kind None env s (fun _ => done HNext) ; returned kind c))).
    { intros * Scope Given. apply parameters; [exact Scope|exact Given|].
      intros e H. link; [apply statement; [exact H|intros; apply pure; exact I]|apply result; assumption]. }
    destruct (String.eqb (fn_class f) "" || fn_static f); [apply Run; [apply empty|exact Args]|].
    destruct args as [|[|l|] rs]; try apply blocked.
    inversion Args; subst. apply Run; [apply extend; [apply empty|assumption]|assumption].
  - destruct (defaulted_constructor f); [|apply blocked].
    destruct (fn_params f), args, (intern N (fn_class f)); try apply blocked.
    apply noexcept. link; [apply defaults|apply pure; exact I].
Qed.
Lemma entered : forall functions i args, Forall item args ->
  legal (NativeUnrBufferSource.entered N E functions kernel_ops t i args).
Proof.
  intros * Args. unfold NativeUnrBufferSource.entered, member_body.
  destruct (member_function functions i); [apply body; [exact Args|intros r R; exact R]|exact I].
Qed.
End Source.
