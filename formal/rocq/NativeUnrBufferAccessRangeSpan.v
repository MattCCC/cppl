(* The first binding checks its class before executing any instruction
   in the body. The span and the selected element belong to one heap. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferReview NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDecl
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferControl NativeUnrBufferDispatch
  NativeUnrBufferStatements NativeUnrBufferAccessPrograms NativeUnrBufferAccessBinding
  NativeUnrBufferAccessFlow NativeUnrBufferAccessDispatch NativeUnrBufferAccessOperands
  NativeUnrBufferAccessLibrary NativeUnrBufferAccessRange
  NativeUnrBufferAccessSteps NativeUnrBufferAccessSpecial NativeUnrBufferAccessRangeWrite
  NativeUnrBufferEndpoint NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferOrigins NativeUnrBufferProjections.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation regular := (@respects stack_only unobserved _).

Definition monomial_ref := TyRef (TyName "Monomial" []).
Definition monomial_class := 4%positive.
Definition coefficients p := NativeCxxValue.member p 101%positive.
Definition accepted x :=
  x = VMoved \/ exists fs, x = VObj monomial_class fs.

Lemma monomial_capture : forall f, kernel_function 301 = Some f ->
  resolved kernel_names (scope_of f) monomial_ref = Some (RClass monomial_class) /\
  table_here marks (scope_of f) result_monomials = false.
Proof.
  intros f Found.
  assert (Test : match kernel_function 301 with
    | Some g => resolved kernel_names (scope_of g) monomial_ref = Some (RClass monomial_class) /\
       table_here marks (scope_of g) result_monomials = false
    | None => False end) by (vm_compute; split; reflexivity).
  now rewrite Found in Test.
Qed.

Lemma result_range : forall sc env p, binding_at env "result" p ->
  evaluate sc env result_monomials = L.done (RLoc (coefficients p)).
Proof.
  intros * Bind.
  assert (Sym : intern kernel_names "monomials" = Some 101%positive) by (vm_compute; reflexivity).
  assert (Field : member_of "monomials" (reference_fields kernel_tables) = false)
    by (vm_compute; reflexivity).
  cbn [result_monomials Text.eval]. rewrite Sym,Field.
  pose proof (eval_bound sc env "result" _ eq_refl Bind) as Local.
  cbn [Text.eval] in Local. now rewrite Local.
Qed.

Definition first_at p f g :=
  Place (root p) (Some g) (NativeCxxValue.path p ++ [PIdx f]).

Lemma span_head : forall i G sigma K s p first count (body : place -> L.prog control) k,
  checking i -> owed i ->
  led i G (sigma,Running (L.span_places p first (S count)
    (fun ps => L.for_each ps body k)) K s) ->
  exists c tail, lookup (root p) (memory s) = Some c /\
    (version p = None \/ version p = Some (generation c)) /\
    led i G (sigma,Running (L.for_each (first_at p first (generation c)::tail) body k) K s).
Proof.
  intros * Check Ow Run.
  assert (Places : L.span_places p first (S count) =
    L.sequel (L.part p (PIdx 0)) (fun q =>
      L.done (map (fun j => Place (root p) (version q)
        (NativeCxxValue.path p ++ [PIdx j])) (seq first (S count)))) \/
    L.span_places p first (S count) = L.fault Access).
  { unfold L.span_places. destruct (NativeCxxValue.path p) as [|st tail] eqn:Route;
      [|destruct st]; try (left; reflexivity).
    right. destruct p as [[|b] [g|] path]; try reflexivity.
    cbn in Route. subst path. destruct tail,first; reflexivity. }
  destruct Places as [Go|Bad].
  - rewrite Go in Run. unfold L.sequel in Run.
    destruct (dynamic_projection i _ sigma _ s p (PIdx 0) _ Check Ow eq_refl Run)
      as (c & At & Gen & Next).
    exists c. eexists. split; [exact At|]. split; [exact Gen|]. exact Next.
  - rewrite Bad in Run. exact (False_rect _ (checking_fault _ _ _ _ _ _ Access Check Ow Run eq_refl)).
Qed.

Lemma class_peek : forall i G sigma K s p (more : place -> L.prog control) k,
  checking i -> owed i ->
  led i G (sigma,Running (L.bind_reference kernel_layout (RClass monomial_class)
    (RLoc p) more k) K s) ->
  exists h v, led i G (sigma,Running (Peek p h) K s) /\
    fetch (memory s) p = Some v /\ accepted v.
Proof.
  intros * Check Ow Run.
  pose (h := fun v =>
     (if has_type (RClass monomial_class) v || match v with VMoved => true | _ => false end
     then more p else L.fault Construct) k).
  change (led i G (sigma,Running (Peek p h) K s)) in Run.
  pose proof (checking_fault _ _ _ _ _ _ Access Check Ow Run) as No.
  cbn [perform] in No. destruct (fetch (memory s) p) as [v|] eqn:Read; [|contradiction].
  exists h,v. split; [exact Run|]. split; [reflexivity|].
  assert (Step : stepping i (reply_at (environment i) 0) (sigma,Running (Peek p h) K s) =
      Some (Action Access,(sigma,Running (h v) K s))).
  { unfold stepping, pace. cbn [fst snd NativeUnrMachine.step perform]. now rewrite Read. }
  pose proof (LedNext i _ _ _ _ _ Run Step) as Next.
  pose proof (checking_fault _ _ _ _ _ _ Construct Check Ow Next) as Valid.
  unfold h in Valid. destruct (_ || _) eqn:Test in Valid; [|contradiction Valid; reflexivity].
  destruct v; try discriminate Test; [|now left].
  apply orb_prop in Test as [Eq|Bad]; [|discriminate Bad].
  apply Pos.eqb_eq in Eq. right. now rewrite Eq; eexists.
Qed.

Definition borrowed_at z i a p s :=
  exists G sigma k K q f n c h v,
    led i G (sigma,Running (Load (coefficients p) k) K s) /\
    follows i (G,(sigma,Running (Load (coefficients p) k) K s)) z /\
    write_place i a p /\
    fetch (memory s) (coefficients p) = Some (VSpan q f (S n)) /\ root q = a /\
    lookup (root q) (memory s) = Some c /\
    (version q = None \/ version q = Some (generation c)) /\
    led i G (sigma,Running (Peek (first_at q f (generation c)) h) K s) /\
    fetch (memory s) (first_at q f (generation c)) = Some v /\ accepted v.

Definition borrowed_monomial z i a := exists p s, borrowed_at z i a p s.

Local Abbreviation step_at sc x env body :=
  (fun p => Text.declare kernel_names kernel_layout marks sc monomial_ref x (RLoc p) env body).

Lemma monomial_declaration : forall N M sc u x p env (body : links -> L.prog control),
  resolved N sc u = Some (RClass monomial_class) -> named_class (mk_classes M) u = None ->
  is_reference u = true ->
  Text.declare N kernel_layout M sc u x (RLoc p) env body =
  L.bind_reference kernel_layout (RClass monomial_class) (RLoc p)
     (fun y => body ((x,LRef (RClass monomial_class) y)::env)).
Proof. intros * Ty Plain Ref. unfold Text.declare. now rewrite Ty,Plain,Ref. Qed.

Lemma chosen_first : forall G sigma K s i (body more : place -> L.prog control) k p tail,
  checking i -> owed i ->
  body p = L.bind_reference kernel_layout (RClass monomial_class) (RLoc p) more ->
  led i G (sigma,Running (L.for_each (p::tail) body k) K s) ->
  exists h v, led i G (sigma,Running (Peek p h) K s) /\
    fetch (memory s) p = Some v /\ accepted v.
Proof.
  intros * Check Ow Eq Run. cbn [L.for_each] in Run. rewrite Eq in Run.
  exact (class_peek _ _ sigma _ _ _ _ _ Check Ow Run).
Qed.

Lemma bound_monomial : forall G sigma K s i sc x env (body : links -> L.prog control) k p tail,
  checking i -> owed i ->
  resolved kernel_names sc monomial_ref = Some (RClass monomial_class) ->
  led i G (sigma,Running (L.for_each (p::tail) (step_at sc x env body) k) K s) ->
  exists h v, led i G (sigma,Running (Peek p h) K s) /\
    fetch (memory s) p = Some v /\ accepted v.
Proof.
  intros * Check Ow Ty Run.
  assert (NotMarked : named_class (mk_classes marks) monomial_ref = None)
    by (vm_compute; reflexivity).
  exact (chosen_first _ _ _ _ _ (step_at sc x env body) _ k p tail Check Ow
    (monomial_declaration _ _ _ _ x p env body Ty NotMarked eq_refl) Run).
Qed.

Local Abbreviation consume p sc x env body k :=
  (fun v => enumerate (coefficients p) v
    (fun ps => L.for_each ps (step_at sc x env body) k)).

Lemma span_start : forall z i a G sigma p K s sc x env (body : links -> L.prog control) k q f count,
  checking i -> owed i -> write_place i a p -> root q = a ->
  resolved kernel_names sc monomial_ref = Some (RClass monomial_class) ->
  let cmd := Load (coefficients p) (consume p sc x env body k) in
  led i G (sigma,Running cmd K s) -> follows i (G,(sigma,Running cmd K s)) z ->
  fetch (memory s) (coefficients p) = Some (VSpan q f (S count)) ->
  borrowed_at z i a p s.
Proof.
  intros * Check Ow Right Same Ty cmd Run Walk Get.
  destruct (read_next _ _ _ _ _ _ _ Check Ow Run) as (v & Read & Next).
  rewrite Get in Read. injection Read as <-.
  destruct (part_next i _ sigma (coefficients p) (PIdx 0) _ _ _ Check Ow Next) as [g Places].
  destruct (span_head i _ sigma _ _ q f count (step_at sc x env body) k Check Ow Places)
    as (c & tail & At & Gen & Head).
  destruct (bound_monomial _ sigma _ _ _ _ x env body k _ _ Check Ow Ty Head)
    as (h & y & Peek & Seen & Valid).
  exists G,sigma,(consume p sc x env body k),K,q,f,count,c,h,y.
  exact (conj Run (conj Walk (conj Right (conj Get (conj Same
    (conj At (conj Gen (conj Peek (conj Seen Valid))))))))).
Qed.

Section Read.
Context {refs : reference_policy} {track : route}.
Variable z : O.ghost * drawing.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation writes := (write_place i a).
Local Abbreviation checked := (bound_result i a n).

Lemma monomial_window : forall G sigma K s p sc x env (body : links -> L.prog control) k v,
  writes p ->
  resolved kernel_names sc monomial_ref = Some (RClass monomial_class) ->
  pending i a n G sigma (Running (Load (coefficients p) (consume p sc x env body k)) K s) ->
  fetch (memory s) (coefficients p) = Some v ->
  span_window writes v \/ borrowed_at z i a p s.
Proof.
  intros * Right Ty Try Get.
  destruct v; try solve [left; exact I].
  rename p0 into q.
  destruct count as [|count]; [left; intros g j []|].
  destruct Try as (Check & Ow & _ & _ & Run & Heap & m & _ & End).
  destruct (Nat.eq_dec (root q) a) as [Same|Other].
  - right. destruct (distance_path i a _ _ End) as (dst & Walk & Eq & _). subst dst.
    exact (span_start z i a G sigma p K s sc x env body k q first count Check Ow
      Right Same Ty Run Walk Get).
  - left. intros g j InJ.
    pose proof (part_read i a p 0 (PField 101%positive) (proj1 Right)) as Field.
    pose proof (permitted_fetch i _ (permit_plain i a) _ _ _ _ _ Heap (proj1 Field) Get) as Good.
    eapply write_projection; [exact (conj (Good _ (O.nodes_self _)) Other)|].
    split; [reflexivity|now exists [PIdx j]].
Qed.

Lemma loop_alias : forall p sc kind cur env x s P,
  writes p -> resolved kernel_names sc monomial_ref = Some (RClass monomial_class) ->
  (forall ls, binds_names [x] env ls -> regular (inner sc kind cur ls s)) ->
  (forall q ls, writes q -> range_binding i a monomial_ref [x] q env ls ->
    checked (inner sc kind cur ls s) (accepts P)) ->
  forall K k, NativeUnrBufferDistance.catches i a n K ->
  (forall c, accepts P c -> protects i a n K (k c)) ->
  (forall c, @scoped stack_only unobserved K closed (k c)) ->
  forall t G sigma,
  pending i a n G sigma (Running (Load (coefficients p)
    (consume p sc x env (fun ls => inner sc kind cur ls s) k)) K t) ->
  borrowed_at z i a p t.
Proof.
  intros * Right Ty Scope Body K k Catch Return Tail t G sigma Try.
  pose proof Try as (Check & Ow & _ & _ & Run & _).
  destruct (read_next _ _ _ _ _ _ _ Check Ow Run) as (v & Get & _).
  destruct (monomial_window _ _ _ _ _ _ _ _ _ _ _ Right Ty Try Get) as [Window|Bad]; [|exact Bad].
  assert (Field : writes (coefficients p)).
  { eapply write_projection; [exact Right|split; [reflexivity|now exists [PField 101%positive]]]. }
  exfalso. refine (known_load i a n K _ _ t v (writable_read i a _ Field) Get _ _ _ Try).
  refine (selected_values i a n writes _ v Field (fun _ H => H) Window K _ Catch _ t).
  intros ps All. exact (each_writable i a n sc kind cur env monomial_ref x s P
    eq_refl Scope Body ps All K k Catch Return Tail).
Qed.

Theorem monomial_loop : forall p f kind cur env x s k P,
  kernel_function 301 = Some f -> binding_at env "result" p -> writes p ->
  ~ borrowed_monomial z i a ->
  (forall ls, binds_names [x] env ls -> regular (inner (scope_of f) kind cur ls s)) ->
  (forall q ls, writes q -> range_binding i a monomial_ref [x] q env ls ->
    checked (inner (scope_of f) kind cur ls s) (accepts P)) ->
  regular (k env) -> checked (k env) (accepts P) ->
  checked (execute (scope_of f) kind cur env (SForRange monomial_ref [x] result_monomials s) k)
    (accepts P).
Proof.
  intros * Found Bind Right No Scope Body EndScope End.
  destruct (monomial_capture f Found) as [Ty Plain].
  cbn [Text.exec_stmt on_reversed]. apply then_flow; [|exact EndScope|exact End].
  eapply open_bind with (P := eq (RLoc (coefficients p))).
  { rewrite (result_range _ _ _ Bind). apply done_result. reflexivity. }
  intros r <-.
  unfold Text.range_from. rewrite Plain.
  intros K k' Catch Return Tail t G sigma Try. apply No. exists p,t.
  exact (loop_alias p (scope_of f) kind cur env x s P Right Ty Scope Body K k' Catch
    Return Tail t G sigma Try).
Qed.
End Read.
