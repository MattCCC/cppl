(* Permissions for the actual marked methods. Every copy and allocation
   retains its exception path. The borrowed results remain read-only. *)
From Stdlib Require Import List Bool Arith ZArith Relations String.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessTransfer NativeUnrBufferProjections
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessGrant
  NativeCxxSemantics NativeCxxTyping NativeKernelEncoding NativeUnrBufferReview NativeUnrBufferProtection NativeUnrMarks NativeUnrBufferInput NativeUnrBufferCalls
  NativeUnrBufferAgreement NativeUnrBufferClosures NativeUnrBufferStructural NativeUnrBufferWholeStore.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Section Members.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation inside := (under z i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).

Lemma stored_elements : forall t xs, results (VVec t xs) -> Forall results xs.
Proof.
  intros * All. apply Forall_forall. intros x InX l Here.
  apply All. right. apply in_flat_map. now exists x.
Qed.

Lemma pushed_value : forall t xs v, results (VVec t xs) -> results v ->
  results (VVec t (xs ++ [v])).
Proof.
  intros * All V. apply O.every_vec; [exact I|]. apply Forall_app. split.
  - exact (stored_elements _ _ All).
  - constructor; [exact V|constructor].
Qed.
Lemma popped_value : forall t x xs, results (VVec t (x::xs)) ->
  results (VVec t (removelast (x::xs))).
Proof.
  intros * All. apply O.every_vec; [exact I|].
  pose proof (stored_elements _ _ All) as Items.
  rewrite (app_removelast_last x (l:=x::xs)) in Items at 1 by discriminate.
  exact (proj1 (proj1 (Forall_app _ _ _) Items)).
Qed.

Lemma copy_inside : forall p K v k, caught K -> inside p K (k v) -> inside p K (L.copy v k).
Proof.
  intros * Catch Next. unfold L.copy, L.sequel.
  destruct (copying v).
  - destruct (owns_storage v); [apply under_acquire; [exact Catch|]|]; exact Next.
  - apply under_safe. apply protect_acquire; [exact Catch|apply protect_raise; exact Catch].
  - apply under_safe. apply protect_fault.
Qed.
Lemma push_inside : forall p K cl r k, caught K -> gives r -> safe_operand r ->
  (forall v, results v -> inside p K (k v)) ->
  inside p K (L.into kernel_layout (RClass cl) r k).
Proof.
  intros * Catch Good Allowed Next.
  assert (Init : forall v, results v -> inside p K (L.initialize kernel_layout (RClass cl) v k)).
  { intros * V. cbn [L.initialize]. destruct (coerce _ _ _ _) as [w|] eqn:Convert.
    - exact (Next w (permitted_conversion _ _ _ _ _ _ Convert V)).
    - apply under_safe, protect_fault. }
  destruct r as [v|q|q]; [exact (Init v Good)| |contradiction].
  apply under_load; [exact Good|]. intros v V. apply copy_inside; [exact Catch|exact (Init v V)].
Qed.

(* A by-value result cannot be another buffer. In particular a span
   conversion cannot begin another marked cell when it is materialized. *)
Definition member_value r :=
  gives r /\ match r with RVal (VVec _ _) => False | _ => True end.

(* The initial marked load occurs on the caller's heap. A location
   is read there, before the acquisition or any copy. *)
Definition append_input M args := forall r v,
  args = [r] -> read_operand M r v -> payload v.

Section Receiver.
Variable p : place.
Variable K : list frame.
Variable k : rv -> command.
Hypothesis Handle : handle i z p.
Hypothesis Catch : caught K.
Hypothesis Next : forall r, member_value r -> safe K (k r).
Local Abbreviation stack := (Caller k :: K).
Local Abbreviation body := (inside p stack).
Local Abbreviation initial s c := (forall G sigma, O.grant G = Some (root p) ->
  ~ pending i a n G sigma (Running c stack s)).

Lemma returns_here : forall r, member_value r -> body (Return r).
Proof. intros. apply under_safe, protect_return. now apply Next. Qed.
Lemma returns_unit : body (Return (RVal VUnit)).
Proof. apply returns_here. split; [apply O.every_leaf; [reflexivity|exact I]|exact I]. Qed.
Lemma returns_fault : forall op, body (Stuck op).
Proof. intros. apply under_safe, protect_fault. Qed.

Lemma index_inside : forall r, gives r ->
  body (Text.index_any kernel_layout (functors kernel_tables) (RLoc p) r Return).
Proof.
  intros r Good s. apply under_receiver; [exact Handle| |].
  { intros cl xs. destruct r; try exact I.
    lazy -[index_value]. destruct (index_value v); exact I. }
  intros cl xs All.
  apply under_read; [exact Good|]. intros v V. unfold L.subscript, L.sequel.
  destruct (index_value v) as [j|]; [|apply returns_fault].
  intro t. apply under_receiver; [exact Handle|intros ty ys; cbn [receiver_ready]; destruct (j <? List.length ys); exact I|].
  intros ty ys Values.
  destruct (j <? List.length ys); [|apply returns_fault].
  apply under_safe, protect_part. intro g. apply protect_return, Next.
  split; [apply part_read; exact (proj1 (proj2 Handle))|exact I].
Qed.

Lemma span_value_inside :
  (forall v, member_value (RVal v) -> safe K (k (RVal v))) ->
  body (L.into kernel_layout RSpan (RLoc p) (fun v => Return (RVal v))).
Proof.
  intros Bound s. apply under_receiver; [exact Handle|intros; exact I|]. intros cl xs All.
  apply under_safe, protect_part. intro g. apply protect_return, Bound.
  split; [|exact I]. apply O.every_leaf; [reflexivity|].
  change (visible i (Place (root p) (Some g) (NativeCxxValue.path p))).
  eapply visible_part; [|exact (proj1 (proj2 Handle))].
  split; [reflexivity|exists []; now rewrite app_nil_r].
Qed.

Lemma span_inside :
  body (L.into kernel_layout RSpan (RLoc p) (fun v => Return (RVal v))).
Proof. apply span_value_inside. intros. now apply Next. Qed.

Lemma method_inside : forall s m args,
  In m [MSize; MClear; MPopBack; MReserve; MPushBack] ->
  Forall gives args -> (m = MPushBack ->
    push_args (RLoc p :: args) /\ append_input (memory s) args) ->
  initial s (L.call_method kernel_layout m (RLoc p) args Return).
Proof.
  intros s m args [<-|[<-|[<-|[<-|[<-|[]]]]]] Args Push;
    destruct args as [|r [|b rest]]; cbn [L.call_method]; try apply returns_fault.
  - apply under_receiver; [exact Handle|intros; exact I|]. intros cl xs All.
    apply returns_here. split; [apply O.every_leaf; [reflexivity|exact I]|exact I].
  - apply under_receiver; [exact Handle|intros; exact I|]. intros cl xs All.
    apply under_write; [apply O.every_leaf; [reflexivity|exact I]|exact returns_unit].
  - apply under_receiver; [exact Handle|intros t []; exact I|].
    intros cl [|x xs] All; [apply returns_fault|].
    apply under_write; [exact (popped_value _ _ _ All)|exact returns_unit].
  - apply under_read; [exact (Forall_inv Args)|]. intros v Good t.
    apply under_receiver; [exact Handle| |].
    { intros cl xs. destruct v; try exact I.
      intros w At. rewrite (proj2 (nth_error_None xs (List.length xs)) (le_n _)) in At. discriminate. }
    intros cl xs All. destruct v; try apply returns_fault.
    apply under_acquire; [now apply catch_caller|].
    apply under_write; [exact All|exact returns_unit].
  - destruct (Push eq_refl) as [Safe Input].
    apply under_receiver; [exact Handle| |].
    { intros cl xs. exact (append_ready payload (memory s) p r cl xs
        (fun v w => payload_class _ _ _ _ _) Safe (fun v => Input r v eq_refl)). }
    intros cl xs All. apply under_acquire; [now apply catch_caller|].
    apply push_inside; [now apply catch_caller|exact (Forall_inv Args)|exact Safe|].
    intros w W. apply under_write; [exact (pushed_value _ _ _ All W)|exact returns_unit].
Qed.

Lemma entered_inside : forall G sigma j args s, owed i ->
  led i G (sigma,Running (Invoke j (RLoc p::args) k) K s) ->
  mark_member marks j = true -> Forall gives args ->
  (pushing j = true -> append_input (memory s) args) ->
  initial s (enter j (RLoc p :: args)).
Proof.
  intros * Ow Run Member All Input. unfold mark_member in Member.
  destruct (mark_at marks j) as [mk|] eqn:Mk; [|discriminate Member].
  rewrite (entered_member j mk _ Mk). unfold Text.member_program.
  destruct (mark_role mk) eqn:Role; [discriminate Member|..].
  - destruct args; [apply returns_unit|apply returns_fault].
  - destruct (chosen _ _ _ _); [|apply returns_fault].
    destruct (Pos.eqb _ _); [|apply returns_fault].
    pose proof (marked_name _ _ _ Mk Role) as Name.
    unfold checked_method_name in Name. apply andb_true_iff in Name as [Plain Name].
    apply negb_true_iff in Plain. unfold Text.library_method. rewrite Plain.
    destruct (NativeCxxParser.assoc _ _) as [meth|]; [|apply returns_fault].
    apply method_inside; [|exact All|].
    + destruct meth; try discriminate Name; cbn [In]; tauto.
    + intro Eq. subst meth. apply String.eqb_eq in Name. subst.
      split; [|apply Input; unfold pushing; now rewrite Mk,Role].
      destruct args as [|r [|b rest]]; try exact I.
      exact (reachable_push _ _ _ _ _ _ _ _ _ _ Ow Run Mk Role).
  - destruct args as [|r [|b rest]]; [apply returns_fault| |apply returns_fault].
    apply index_inside. exact (Forall_inv All).
  - destruct args; [apply span_inside|apply returns_fault].
Qed.
End Receiver.

Lemma member_frame : forall j p args K k s, mark_member marks j = true ->
  handle i z p ->
  (forall G sigma, owed i -> led i G (sigma,Running (Invoke j (RLoc p::args) k) K s) ->
    forall H u, O.grant H = Some (root p) ->
      ~ pending i a n H u (Running (enter j (RLoc p::args)) (Caller k::K) s)) ->
  excludes i a n (Running (Invoke j (RLoc p::args) k) K s).
Proof.
  intros * Member Handle Entry G sigma Try.
  pose proof Try as (_ & Ow & _ & _ & Run & _).
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun q H => match H with end) I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-.
  apply (Entry G sigma Ow Run
    (ghosted G (Running (Invoke j (RLoc p::args) k) K s)) sigma).
  - unfold ghosted, O.after. rewrite (member_not_new _ Member),Member.
    cbn [O.grant O.grant_of O.grants hd fst O.receiver O.cell_of].
    now rewrite (proj2 (O.wholeb_whole p) (proj1 Handle)).
  - exact (fewer _ _ _ _ _ _ _ (Nat.lt_le_incl _ _ Le) Pending).
Qed.

Lemma member_at : forall j p args K k s, mark_member marks j = true ->
  handle i z p -> Forall gives args ->
  (pushing j = true -> append_input (memory s) args) ->
  caught K -> (forall r, member_value r -> safe K (k r)) ->
  excludes i a n (Running (Invoke j (RLoc p::args) k) K s).
Proof.
  intros * Member Handle Args Input Catch Next.
  apply member_frame; [exact Member|exact Handle|]. intros G sigma Ow Run.
  exact (entered_inside p K k Handle Catch Next G sigma j args s Ow Run Member Args Input).
Qed.

(* This conversion finishes within the argument's initialization. It
   never hands a location to a second conversion at function entry. *)
Theorem span_return : forall p, handle i z p ->
  delivers i a n (Text.call 92 [RLoc p])
    (fun r => exists v, r = RVal v /\ member_value r).
Proof.
  intros p Handle K k Catch Next s. apply member_frame; [reflexivity|exact Handle|].
  intros G sigma Ow Run.
  destruct (spanning_found marks 2 1 92 eq_refl) as (mk & Mark & Role).
  rewrite (entered_member _ _ _ Mark). unfold Text.member_program. rewrite Role.
  apply (span_value_inside p K k Handle). intros v Good.
  exact (Next _ (ex_intro _ v (conj eq_refl Good))).
Qed.

Theorem member_push : forall j p r K k s,
  (j = 96%positive \/ j = 97%positive) -> handle i z p -> gives r ->
  (forall v, read_operand (memory s) r v -> payload v) ->
  caught K -> (forall v, gives v -> safe K (k v)) ->
  excludes i a n (Running (Invoke j [RLoc p;r] k) K s).
Proof.
  intros * Push Handle Arg Input Catch Next. apply member_at.
  - destruct Push as [->| ->]; reflexivity.
  - exact Handle.
  - now constructor.
  - intros _ x v Eq. injection Eq as <-. exact (Input v).
  - exact Catch.
  - intros v [Good _]. exact (Next _ Good).
Qed.

Theorem member_return : forall j p args, mark_member marks j = true ->
  handle i z p -> Forall gives args -> pushing j = false ->
  delivers i a n (Text.call j (RLoc p::args)) member_value.
Proof.
  intros * Member Handle Args Plain K k Catch Next s.
  exact (member_at j p args K k s Member Handle Args (ltac:(congruence)) Catch Next).
Qed.

Theorem member_result : forall j p args, mark_member marks j = true ->
  handle i z p -> Forall gives args -> pushing j = false ->
  delivers i a n (Text.call j (RLoc p::args)) gives.
Proof.
  intros * Member Object Args Plain.
  eapply widen_result; [exact (member_return _ _ _ Member Object Args Plain)|intros r [Good _]; exact Good].
Qed.

Theorem constructor_result : forall j p, mark_begins marks j = true ->
  O.whole p -> visible i p ->
  delivers i a n (Text.call j [RLoc p]) (fun r => r = RVal VUnit /\ handle i z p).
Proof.
  intros * Begin Whole Seen K k Catch Next.
  apply (handle_birth z i a n K j p k Begin Whole Seen). intro Handle.
  apply protect_call. intros m Less. rewrite (starts_body _ _ Begin).
  apply protect_return. exact (protect_fewer _ _ _ _ _ _ (Nat.lt_le_incl _ _ Less)
    (Next _ (conj eq_refl Handle))).
Qed.
End Members.
