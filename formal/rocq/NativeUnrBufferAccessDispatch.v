(* Unmarked expressions can still select an OrderedTable entry or a
   user operator. Follow the selected code through the caller frame. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxInteger NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxSemantics NativeCxxTyping
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferVisible
  NativeUnrBufferDirect NativeUnrBufferLinks NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferReview NativeUnrMarks NativeUnrBufferAccessSteps
  NativeUnrBufferAccessControl NativeUnrBufferAccessPrograms.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrCalls NativeUnrRun
  NativeUnrRunWithin NativeUnrArgumentPositions NativeUnrBufferWholeUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Lemma unmarked_object : forall sc env obj, W.expression sc obj = true ->
  Text.object_class marks sc env obj = None.
Proof.
  intros sc env [] Plain; try reflexivity. cbn [W.expression] in Plain.
  unfold W.named in Plain. cbn [Text.object_class].
  destruct (declared_class _ _ _) eqn:Class; [discriminate Plain|].
  destruct (assoc _ _) as [[| | | |]|]; reflexivity.
Qed.

Section Table.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation yields := (delivers i a n).

Lemma table_entry_result : forall j u args Q, table_at marks j = Some u ->
  yields (Text.table_program kernel_layout kernel_tables marks j u args) Q ->
  yields (Text.call j args) Q.
Proof.
  intros * Found Body K ret Catch Next. apply protect_call. intros m Less.
  eapply protect_fewer; [exact (Nat.lt_le_incl _ _ Less)|].
  rewrite NativeUnrCalls.same_entered, (NativeUnrRun.kernel_tabled _ _ _ Found).
  apply Body; [now apply catch_caller|].
  intros r Good. apply protect_return, Next. exact Good.
Qed.

Lemma table_choice : forall here u r args library Q, yields library Q ->
  (forall j, table_entry marks u (Text.forms args) = Some j ->
    Text.table_program kernel_layout kernel_tables marks j u (r::args) = library) ->
  yields (Text.table_call marks here u r args library) Q.
Proof.
  intros [] u r args library Q Body Same; [|exact Body]. unfold Text.table_call.
  destruct (table_entry _ _ _) as [j|] eqn:Entry; [|exact Body].
  eapply table_entry_result; [exact (table_entry_found _ _ _ _ Entry)|].
  rewrite (Same _ eq_refl). exact Body.
Qed.

Lemma table_method_result : forall here name r args,
  yields (Text.library_method kernel_layout (functors kernel_tables) name r args) gives ->
  yields (Text.table_method kernel_layout kernel_tables marks here name r args) gives.
Proof.
  intros * Body. unfold Text.table_method. apply table_choice; [exact Body|].
  intros j Entry. cbn [Text.table_program]. now rewrite Entry, Pos.eqb_refl.
Qed.
End Table.

From CppL Require Import NativeUnrBufferAccessOperands NativeUnrBufferAccessArithmetic.

Local Ltac box_code n r :=
  let prog := eval vm_compute in (kernel_function n) in
  let code := match prog with Some ?f => f end in
  let Decl := fresh "Decl" in
  assert (Decl : kernel_function n = Some code) by (vm_compute; reflexivity);
  rewrite NativeUnrCalls.same_entered;
  pose proof (NativeUnrRunWithin.entered_function n code 0%N [r] Decl) as Loaded;
  cbn [variant] in Loaded;
  rewrite Loaded; clear Loaded Decl.

Section Box.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a : nat.
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation reads := (read_place i a).
Local Abbreviation writes := (write_place i a).

Definition read_reference r := match r with RLoc p => reads p | _ => False end.

Lemma pointed_dispatch : forall n r (Q : rv -> Prop), gives r ->
  delivers i a n (L.pointee r) (fun q => Q (match r with RMove _ => RMove q | _ => RLoc q end)) ->
  delivers i a n (Text.call 15 [r]) Q ->
  delivers i a n (Text.dereference (stars kernel_tables) r) Q.
Proof.
  intros * Good Points Star. unfold Text.dereference.
  eapply bind_result; [apply read_result; exact Good|]. intros v _.
  assert (Plain : delivers i a n
    (L.sequel (L.pointee r) (fun q => L.done (match r with RMove _ => RMove q | _ => RLoc q end))) Q).
  { eapply bind_result; [exact Points|]. intros. now apply done_result. }
  destruct v; try exact Plain.
  change (stars kernel_tables) with [(7%positive,15%positive)].
  cbn [for_class]. destruct (Pos.eqb _ _); [exact Star|apply fault_result].
Qed.

Lemma star_dispatch : forall n r (Q : rv -> Prop), gives r ->
  (forall p, reads p -> Q (RLoc p)) ->
  (forall p, r = RMove p -> delivers i a n (L.pointee r) (fun q => Q (RMove q))) ->
  delivers i a n (Text.call 15 [r]) Q ->
  delivers i a n (Text.dereference (stars kernel_tables) r) Q.
Proof.
  intros * Good Loc Move Star. apply pointed_dispatch; [exact Good| |exact Star].
  destruct r as [v|p|p]; [| |exact (Move p eq_refl)].
  all: eapply widen_result; [apply pointee_result; exact Good|exact Loc].
Qed.

(* Keep a property of the location returned by operator*. The property
   must follow the ownership field and the alternative built-in dereference.
   It is required of a temporary only when the operand is a prvalue. *)
Section Locations.
Variable P : place -> Prop.
Hypothesis readable : forall p, P p -> reads p.
Hypothesis ownership : forall p, P p -> P (NativeCxxValue.member p F_own).
Hypothesis indirect : forall n p, P p -> delivers i a n (L.pointee (RLoc p)) P.
Definition borrowed r := match r with RLoc p => P p | _ => False end.

(* On a malformed object the dereference of the ownership field can
   itself dispatch to Box. The invocation leaves a strictly shorter
   path. No assumption on the shape of the field is needed. *)
Lemma tracked_box_get : forall n p, P p ->
  (forall m, m < n -> forall q, P q ->
    delivers i a m (Text.call 15 [RLoc q]) borrowed) ->
  delivers i a n (Text.call 18 [RLoc p]) borrowed.
Proof.
  intros n p PropP Star K ret Catch Next. apply protect_call. intros m Less.
  assert (C : NativeUnrBufferDistance.catches i a m (Caller ret :: K)).
  { apply catch_caller. exact (catch_fewer _ _ _ _ _ (Nat.lt_le_incl _ _ Less) Catch). }
  pose proof (readable _ PropP) as Read.
  pose proof (ownership _ PropP) as Field.
  pose proof (part_read i a p 0 (PField 103%positive) (proj1 Read)) as Own.
  box_code 18%positive (RLoc p).
  lazy -[protects Text.truth Text.dereference L.throw NativeCxxValue.member kernel_tables].
  apply (truth_result i a m (RLoc (NativeCxxValue.member p 103%positive)) Own); [exact C|].
  intros [] _.
  - assert (ReadOwn : delivers i a m (Text.dereference (stars kernel_tables)
        (RLoc (NativeCxxValue.member p 103%positive))) borrowed).
    { apply pointed_dispatch; [exact Own|exact (indirect m _ Field)|exact (Star m Less _ Field)]. }
    apply ReadOwn; [exact C|].
    intros [|q|] Good; try contradiction. apply protect_return.
    exact (protect_fewer _ _ _ _ _ _ (Nat.lt_le_incl _ _ Less) (Next (RLoc q) Good)).
  - apply protect_raise. exact C.
Qed.

Lemma tracked_box_read : forall n p, P p ->
  (forall m, m < n -> forall q, P q ->
    delivers i a m (Text.call 15 [RLoc q]) borrowed) ->
  delivers i a n (Text.call_member 7%positive 18 (RLoc p) []) borrowed.
Proof.
  intros * Place Star. unfold Text.call_member.
  eapply bind_result; [apply peek_result; exact (readable _ Place)|]. intros v _.
  destruct v; try apply fault_result. destruct (Pos.eqb _ _); [now apply tracked_box_get|apply fault_result].
Qed.

Lemma tracked_box_operator : forall n (j : positive) r, j = 15%positive \/ j = 16%positive -> gives r ->
  (match r with RVal _ => forall q, writes q -> P q | RLoc q | RMove q => P q end) ->
  (forall m, m < n -> forall q, P q ->
    delivers i a m (Text.call 15 [RLoc q]) borrowed) ->
  delivers i a n (Text.call j [r]) (if Pos.eqb j 15 then borrowed else gives).
Proof.
  intros * Choice Good Here Star K ret Catch Next. apply protect_call. intros m Less.
  eapply protect_fewer; [exact (Nat.lt_le_incl _ _ Less)|].
  destruct Choice as [-> | ->]; [box_code 15%positive r|box_code 16%positive r].
  all: destruct r as [v|p|p]; lazy -[protects Text.call_member L.into kernel_layout].
  all: try solve [apply protect_ordinary; [exact Good| |];
    [intros b (t & h & k & _ & Eq & _); discriminate
    |intros b Place; apply (tracked_box_read n _ (Here _ Place) Star);
      [apply catch_automatic, catch_caller; exact Catch|];
      intros [|q|] Q; try contradiction; apply protect_leave, protect_return, Next;
      first [exact Q|apply O.every_leaf; [reflexivity|exact (readable _ Q)]]]].
  all: apply (tracked_box_read n _ Here Star); [now apply catch_caller|].
  all: intros [|q|] Q; try contradiction; apply protect_return, Next;
    first [exact Q|apply O.every_leaf; [reflexivity|exact (readable _ Q)]].
Qed.

Theorem tracked_star : forall n p, P p ->
  delivers i a n (Text.dereference (stars kernel_tables) (RLoc p)) borrowed.
Proof.
  intros n p Place. apply pointed_dispatch; [exact (readable _ Place)|exact (indirect n _ Place)|].
  revert p Place. induction n as [n IH] using lt_wf_ind. intros p Place.
  exact (tracked_box_operator n 15 (RLoc p) (or_introl eq_refl) (readable _ Place) Place IH).
Qed.
End Locations.

Lemma read_own : forall p, reads p -> reads (NativeCxxValue.member p F_own).
Proof. intros. exact (part_read i a p 0 (PField F_own) (proj1 H)). Qed.
Lemma read_indirect : forall n p, reads p -> delivers i a n (L.pointee (RLoc p)) reads.
Proof. intros. now apply pointee_result. Qed.

Lemma box_get : forall n p, reads p ->
  (forall m, m < n -> forall q, reads q ->
    delivers i a m (Text.call 15 [RLoc q]) read_reference) ->
  delivers i a n (Text.call 18 [RLoc p]) read_reference.
Proof. exact (tracked_box_get reads (fun _ H => H) read_own read_indirect). Qed.

Lemma box_read : forall n p, reads p ->
  (forall m, m < n -> forall q, reads q ->
    delivers i a m (Text.call 15 [RLoc q]) read_reference) ->
  delivers i a n (Text.call_member 7%positive 18 (RLoc p) []) read_reference.
Proof. exact (tracked_box_read reads (fun _ H => H) read_own read_indirect). Qed.

Lemma box_operator : forall n (j : positive) r, j = 15%positive \/ j = 16%positive -> gives r ->
  (forall m, m < n -> forall q, reads q ->
    delivers i a m (Text.call 15 [RLoc q]) read_reference) ->
  delivers i a n (Text.call j [r]) (if Pos.eqb j 15 then read_reference else gives).
Proof.
  intros * Choice Good Star.
  apply (tracked_box_operator reads (fun _ H => H) read_own read_indirect);
    [exact Choice|exact Good| |exact Star].
  destruct r; [apply writable_read|exact Good|apply writable_read; exact Good].
Qed.

Lemma box_star : forall n p, reads p -> delivers i a n (Text.call 15 [RLoc p]) read_reference.
Proof.
  induction n as [n IH] using lt_wf_ind. intros p Place.
  exact (box_operator n 15 (RLoc p) (or_introl eq_refl) Place IH).
Qed.

Lemma box_follow : forall n r, gives r -> delivers i a n (Text.call 16 [r]) gives.
Proof.
  intros n r Good.
  exact (box_operator n 16 r (or_intror eq_refl) Good (fun m _ => box_star m)).
Qed.

Lemma pointee_reference : forall n r, gives r ->
  delivers i a n (L.sequel (L.pointee r) (fun q => L.done (RLoc q))) read_reference.
Proof.
  intros * Good. eapply bind_result; [apply pointee_result; exact Good|].
  intros p Read. apply done_result. exact Read.
Qed.

Theorem arrow_reference : forall n r, gives r ->
  delivers i a n (Text.arrow (arrows kernel_tables) r) read_reference.
Proof.
  intros * Good. unfold Text.arrow. eapply bind_result; [apply read_result; exact Good|].
  intros v _. destruct v; try solve [apply pointee_reference; exact Good].
  change (arrows kernel_tables) with [(7%positive,16%positive)].
  cbn [for_class]. destruct (Pos.eqb _ _); [|apply fault_result].
  eapply bind_result; [now apply box_follow|]. intros q Q. now apply pointee_reference.
Qed.

Lemma reference_gives : forall r, read_reference r -> gives r.
Proof. intros [] Read; first [exact Read|contradiction]. Qed.

Theorem arrow_expression : forall n sc env obj name,
  delivers i a n (evaluated sc env obj) gives ->
  delivers i a n (evaluated sc env (EArrow obj name)) gives.
Proof.
  intros * Base. unfold evaluated. cbn [Text.eval]. eapply bind_result; [exact Base|]. intros r Good.
  eapply bind_result with (P := read_reference).
  - apply table_choice; [now apply arrow_reference|]. intros. reflexivity.
  - intros q Q. destruct (intern _ _) as [field|]; [|apply fault_result].
    apply field_result. now apply reference_gives.
Qed.

(* Dereferencing a moved pointer yields a request to move the pointee,
   which can have a different root. A read of the pointer alone does
   not grant that request. Ordinary receivers need no such permission. *)
Definition star_receiver n r :=
  gives r /\ (forall p, r = RMove p -> delivers i a n (L.pointee r) writes).

Theorem dereference_result : forall n r, star_receiver n r ->
  delivers i a n (Text.dereference (stars kernel_tables) r) gives.
Proof.
  intros n r [Good Move]. apply star_dispatch; [exact Good|intros p Read; exact Read|exact Move|].
  eapply widen_result; [exact (box_operator n 15 r (or_introl eq_refl) Good
    (fun m _ => box_star m))|exact reference_gives].
Qed.

Theorem dereference_expression : forall n sc env obj,
  delivers i a n (evaluated sc env obj) (star_receiver n) ->
  delivers i a n (evaluated sc env (EUn UDeref obj)) gives.
Proof.
  intros * Base. unfold evaluated. cbn [Text.eval].
  eapply bind_result; [exact Base|]. intros r Good. now apply dereference_result.
Qed.
End Box.

From CppL Require Import NativeUnrBufferAccessLibrary NativeUnrBufferAccessMaps
  NativeUnrBufferAccessBuiltins.

Section Methods.
Context {refs : reference_policy}.
Variable z : O.ghost * NativeUnrPlatforms.drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation yields := (delivers i a n).
Local Abbreviation eligible := (receiver i a).
Local Abbreviation compare := (comparisons i a n).

Lemma moved_library : forall name p rs,
  Text.library_method kernel_layout (functors kernel_tables) name (RMove p) rs =
  Text.library_method kernel_layout (functors kernel_tables) name (RLoc p) rs.
Proof.
  intros. unfold Text.library_method. destruct (member_of _ _); [reflexivity|].
  destruct (assoc _ _); [apply moved_receiver|reflexivity].
Qed.

Lemma library_receiver : forall name r rs,
  compare -> eligible (mutable_method name) r -> Forall gives rs ->
  (name = "find" -> List.length rs <= 1) ->
  yields (Text.library_method kernel_layout (functors kernel_tables) name r rs) gives.
Proof.
  intros name [v|p|p] rs Calls Right All Short.
  { apply library_dispatch_result; [exact Calls|exact Right|exact All|exact Short|].
    intros _ q. discriminate. }
  all: try rewrite moved_library.
  all: cbn [receiver] in Right; apply library_dispatch_result;
    [exact Calls| |exact All|exact Short|].
  all: first [destruct (mutable_method name); first [exact Right|apply writable_read; exact Right]
    |intros Change q Eq; injection Eq as <-; now rewrite Change in Right].
Qed.

Lemma method_arguments : forall here sc env name r es, compare ->
  eligible (mutable_method name) r -> (name = "find" -> List.length es <= 1) ->
  (forall e, In e es -> yields (evaluated sc env e) gives) ->
  yields (L.operands false (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
    (evaluated sc env) es) (Text.table_method kernel_layout kernel_tables marks here name r)) gives.
Proof.
  intros * Calls Good Short Each. apply roles_result; [exact Each|].
  intros rs Len All. apply table_method_result, library_receiver;
    [exact Calls|exact Good|exact All|]. intro Eq. exact (Nat.le_trans _ _ _ Len (Short Eq)).
Qed.

Theorem unmarked_method : forall j f sc env obj name es,
  kernel_function j = Some f -> In (ECall (EMember obj name) es) (function_expressions f) ->
  W.expression sc obj = true -> compare ->
  yields (evaluated sc env obj) (eligible (mutable_method name)) ->
  (forall e, In e es -> yields (evaluated sc env e) gives) ->
  yields (evaluated sc env (ECall (EMember obj name) es)) gives.
Proof.
  intros * Found Here Plain Calls Base Each. unfold evaluated. cbn [Text.eval].
  rewrite (unmarked_object sc env obj Plain).
  eapply bind_result; [exact Base|]. intros r Right.
  apply method_arguments; [exact Calls|exact Right| |exact Each].
  intro Eq. subst name. exact (captured_find j f obj es Found (or_introl Here)).
Qed.

Theorem arrow_method : forall j f sc env obj name es,
  kernel_function j = Some f -> In (ECall (EArrow obj name) es) (function_expressions f) ->
  compare -> yields (evaluated sc env obj) gives ->
  (forall e, In e es -> yields (evaluated sc env e) gives) ->
  yields (evaluated sc env (ECall (EArrow obj name) es)) gives.
Proof.
  intros * Found Here Calls Base Each. unfold evaluated. cbn [Text.eval].
  eapply bind_result; [exact Base|]. intros r Good.
  eapply bind_result; [apply arrow_reference; exact Good|]. intros q Read.
  apply (method_arguments false sc env name q es); [exact Calls| | |exact Each].
  - rewrite (mutable_arrow _ _ _ _ _ Found Here).
    apply receiver_right; [now apply reference_gives|discriminate].
  - intro Eq. subst name. exact (captured_find j f obj es Found (or_intror Here)).
Qed.
End Methods.

Section Index.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation yields := (delivers i a n).

(* Only a map load at the first read can reach the insertion program.
   Keep the condition on that read, after the key expression has run. *)
Definition map_right r v :=
  match v with VMap _ _ _ _ => write_target i a r /\ comparisons i a n | _ => True end.
Definition index_receiver r := gives r /\ yields (L.read r) (map_right r).

Lemma writable_index : forall r, gives r -> write_target i a r ->
  comparisons i a n -> index_receiver r.
Proof.
  intros * Good Right Calls. split; [exact Good|].
  eapply widen_result; [apply read_result; exact Good|]. intros v _.
  destruct v; first [exact I|exact (conj Right Calls)].
Qed.

Theorem unmarked_index : forall sc env obj key, W.expression sc obj = true ->
  yields (evaluated sc env obj) index_receiver ->
  yields (evaluated sc env key) gives ->
  yields (evaluated sc env (EIndex obj key)) gives.
Proof.
  intros * Plain Base Key. unfold evaluated. cbn [Text.eval].
  rewrite (unmarked_object sc env obj Plain).
  eapply bind_result; [exact Base|]. intros r [Good Read].
  eapply bind_result; [exact Key|]. intros k K.
  apply table_choice; [|intros; reflexivity].
  eapply index_read_result; [exact Good|exact K|exact Read|].
  intros o t u rows Right. exact Right.
Qed.
End Index.
