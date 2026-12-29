(* The assignment takes its right operand first. A whole pointer cannot
   be redirected by an integer result, a null literal, or a store into
   a proper field. Only a binding selected by its lexical name remains. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxInduction NativeCxxParser
  NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeCxxTyping NativeCxxOperands
  NativeCxxOrder NativeKernelProgram NativeKernelSourceDispatch NativeKernelLinearState NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferReview NativeUnrBufferJoin
  NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferPrograms NativeUnrBufferTableScope
  NativeUnrBufferBindings NativeUnrBufferOperands NativeUnrBufferDispatch NativeUnrBufferExpressions
  NativeUnrBufferControl NativeUnrBufferStatements NativeUnrBufferDirect NativeUnrBufferDestinations.
From CppL Require NativeUnrArgumentPositions NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).

Section Assignments.
Variables (writable : nat -> Prop) (test : stmt -> bool) (base : nat + (place -> value -> Prop)).
Local Instance focus : traversal := TraceUpdates writable test.
Local Instance record : monitor := update_watch base.

Definition local_names xs env :=
  linked env /\ forall x, In x xs -> forall p, binding_at env x p ->
    assignment_site p.

Definition outside_cache (f : positive) := negb (Pos.eqb f F_values_).
Definition plain_name (x : string) :=
  match intern kernel_names x with Some f => outside_cache f | _ => true end.

Lemma field_site : forall q f, outside_cache f = true ->
  assignment_site (NativeCxxValue.member q f).
Proof.
  intros * Plain. split.
  - intro Whole. exact (False_rect _ (O.inner_place _ _ _ _ Whole)).
  - intros _ Eq. change (NativeCxxValue.path q ++ [PField f] = [] ++ [PField F_values_]) in Eq.
    apply app_inj_tail in Eq as [_ Same]. injection Same as ->.
    unfold outside_cache in Plain. rewrite Pos.eqb_refl in Plain. discriminate.
Qed.

Definition member_target sc e :=
  match e with
  | EArrow (EId x [] as a) f =>
      negb (String.eqb x "std::is_same_v" || iterator_here marks sc a) &&
      match field_slot f with Some s => outside_cache s | _ => false end
  | _ => false end.

Definition safe_target sc xs e :=
  match named_slot e with
  | Some (x,None) => existsb (String.eqb x) xs && negb (member_of x (reference_fields kernel_tables)) && plain_name x
  | Some (_,Some f) => outside_cache f
  | None => member_target sc e
  end.

Definition plain_value e :=
  match e with
  | ENull | EInt _ _ | EBool _ | EUn UNot _ => true
  | EBin BDiv _ _ | EBin BRem _ _ | EBin BOr _ _ => true
  | _ => false end.

Definition update_site sc xs a b :=
  numbers a && numbers b && (safe_target sc xs a || plain_value b).

Lemma member_at : forall sc a env K k, member_target sc a = true ->
  (forall r, (forall p, r = RLoc p -> assignment_site p) -> scoped K closed (k r)) ->
  scoped K closed (evaluate sc env a k).
Proof.
  intros * Site Ret. unfold member_target in Site.
  repeat lazymatch type of Site with
  | (match ?s with _ => _ end) = _ => destruct s; try discriminate Site end.
  apply andb_prop in Site as [Plain Field]. apply negb_true_iff in Plain.
  apply orb_false_iff in Plain as [Var Iter]. unfold field_slot in Field.
  destruct (member_of _ _) eqn:Ref; [discriminate|].
  destruct (intern _ _) as [f|] eqn:Tag; [|discriminate].
  cbn [Text.eval]. rewrite Var,Iter,Tag,Ref. unfold L.sequel.
  apply variable_scope. intros r. apply arrow_result. intro q.
  apply Ret. intros p Eq. injection Eq as <-. now apply field_site.
Qed.

Lemma assign_target : forall sc xs a env K k, local_names xs env -> safe_target sc xs a = true ->
  (forall r, (forall p, r = RLoc p -> assignment_site p) -> scoped K closed (k r)) ->
  scoped K closed (evaluate sc env a k).
Proof.
  intros * [Links Known] Site Ret. unfold safe_target in Site.
  destruct (named_slot a) as [[x slot]|] eqn:Name.
  - destruct a; try discriminate Name.
    + match goal with args : list cty |- _ => destruct args; [|discriminate Name] end.
      cbn [named_slot] in Name. destruct (String.eqb _ _) eqn:Var; [discriminate|].
      injection Name as -> <-. apply andb_prop in Site as [Check Safe].
      apply andb_prop in Check as [Here Ref].
      cbn [Text.eval]. rewrite Var. apply variable_origin. intros r Result.
      apply Ret. intros p ->. destruct (Result (proj1 (negb_true_iff _) Ref)) as [Bound|(q & f & Field & ->)].
      * apply existsb_exists in Here as (n & InList & Eq). apply String.eqb_eq in Eq. subst.
        exact (Known _ InList p Bound).
      * unfold plain_name in Safe. rewrite Field in Safe. now apply field_site.
    + destruct a; try discriminate Name.
      match goal with args : list cty |- _ => destruct args; [|discriminate Name] end.
      cbn [named_slot] in Name. unfold field_slot in Name.
      destruct (member_of _ _) eqn:Ref; [discriminate|].
      destruct (intern _ _) as [f|] eqn:Tag; [|discriminate].
      destruct (String.eqb _ _) eqn:Var; [discriminate|].
      cbn [Text.eval]. rewrite Var,Tag,Ref. unfold L.sequel.
      injection Name as _ <-. apply variable_result. intros r Result. apply (value_field_path _ _ _ _ _ _ Result).
      intros z Inner. apply Ret. intros p Eq. destruct (Inner p Eq) as [q ->]. now apply field_site.
  - apply member_at; [exact Site|exact Ret].
Qed.

Definition scalar_result r := match r with RVal v => ~ needs_site v | _ => False end.

Lemma binary_value_at : forall op a b sc env K k, linked env ->
  numbers a = true -> numbers b = true ->
  plain_value (EBin op a b) = true ->
  (forall r, scalar_result r -> scoped K closed (k r)) ->
  scoped K closed (evaluate sc env (EBin op a b) k).
Proof.
  intros * Links A B Op Ret.
  pose proof (eval_scope a A sc env ltac:(discriminate 1) Links) as Left.
  pose proof (eval_scope b B sc env ltac:(discriminate 1) Links) as Right.
  assert (Bin : forall op x y, scoped K closed (L.binary op x y (fun v => k (RVal v)))).
  { intros. apply binary_scoped. intros v Kind. apply Ret. intros p.
    destruct v; contradiction. }
  destruct op; try discriminate Op; cbn [Text.eval]; try match goal with |- context [if ?c then _ else _] => destruct c end.

  all: try solve [unfold L.sequel; apply Left; intro; apply read_scope; intro;
    apply Right; intro; apply read_scope; intro; apply Bin].
  all: refine (NativeUnrArgumentPositions.operand_positions (fun _ _ => True) (scoped K closed)
      _ _ _ _ _ I (fun _ H => H) (fun _ H => H) _ _).
  all: try solve [intros [|r [|q [|z rs]]] Len _; try discriminate Len;
      unfold L.sequel; apply read_scope; intro; apply read_scope; intro; apply Bin].
  all: intros i u Here; apply indexed_in in Here as [_ At]; apply nth_error_In in At;
    cbn [map In] in At; destruct At as [<-|[<-|[]]]; intros cont Done.
  all: apply operator_slot_scope; [cbn [Text.operand_of L.act]; assumption|intros; apply Done; exact I].
Qed.

Lemma permitted_rhs : forall b sc env K k, linked env ->
  numbers b = true -> plain_value b = true ->
  (forall r, scalar_result r -> scoped K closed (k r)) ->
  scoped K closed (evaluate sc env b k).
Proof.
  intros * Links Numbers Plain Ret. destruct b; try discriminate Plain.
  - cbn [Text.eval]. unfold L.sequel. destruct (literal_value _ _) as [v|] eqn:Val; [|exact I].
    unfold literal_value in Val.
    repeat lazymatch type of Val with
    | (match ?s with _ => _ end) = _ => destruct s; try discriminate Val
    | (if ?s then _ else _) = _ => destruct s; try discriminate Val end.
    all: injection Val as <-; apply Ret; intro;contradiction.
  - apply Ret. intro. contradiction.
  - apply Ret. intro. contradiction.
  - destruct u; try discriminate Plain. cbn [Text.eval]. unfold L.sequel.
    cbn [numbers] in Numbers. apply (@eval_scope focus record b Numbers sc env ltac:(discriminate 1) Links). intro. apply truth_scope.
    intro. apply Ret. intro. contradiction.
  - cbn [numbers] in Numbers. apply andb_prop in Numbers as [A B].
    exact (binary_value_at _ _ _ _ _ _ _ Links A B Plain Ret).
Qed.

Theorem update_expr : forall sc xs env a b, local_names xs env -> update_site sc xs a b = true ->
  respects (evaluate sc env (EAssign a b)).
Proof.
  intros * Env Test K k Ret. unfold update_site in Test.
  apply andb_prop in Test as [N Check]. apply andb_prop in N as [A B].
  cbn [Text.eval]. unfold L.sequel. apply orb_prop in Check as [Target|Value].
  - apply (eval_scope _ B sc env ltac:(discriminate 1) (proj1 Env)). intro r.
    apply (assign_target _ _ _ _ _ _ Env Target). intros [v|p|p] Place; [exact I| |exact I].
    apply assign_at; [|exact Ret]. destruct r; cbn [allowed_source];[intro| | ];exact (Place p eq_refl).
  - apply (permitted_rhs _ _ _ _ _ (proj1 Env) B Value). intros r Scalar.
    apply (eval_scope _ A sc env ltac:(discriminate 1) (proj1 Env)). intros [v|p|p]; [exact I| |exact I].
    apply assign_at; [|exact Ret]. destruct r as [v|q|q].
    + intro Large. exact (False_rect _ (Scalar Large)).
    + contradiction.
    + contradiction.
Qed.
End Assignments.
