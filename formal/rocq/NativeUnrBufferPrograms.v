(* The abstract programs actually entered at marked numbers preserve
   the command discipline. This includes the alternative continuations
   of a load, independently of which values a real buffer contains. *)
From Stdlib Require Import String List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferCalls
  NativeUnrScope NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferInput.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Section Inspection.
Context {review : traversal} {watch : monitor}.

Lemma bind_scope : forall A B (p : L.prog A) (q : A -> L.prog B),
  respects p -> (forall a, respects (q a)) -> respects (L.sequel p q).
Proof.
  intros A B p q P Q K k Ret. apply P. intros a. exact (Q a K k Ret).
Qed.

Lemma fresh_scope : forall K c f, scoped K closed c -> scoped K f c.
Proof.
  intros K c f H. destruct c; try exact H.
  - cbn [scoped] in H |- *. destruct H as [[Site After]|(? & ? & ? & [] & _)].
    left. split; [|exact After]. inversion Site; subst; try contradiction.
    + now apply Container.
    + now apply MemberInit.
  - destruct H as [New [End Call]]. split.
    + intros Beg. destruct (New Beg) as [p [_ []]].
    + split; [exact End|]. refine (calling_map _ _ _ _ _ Call).
      intros [No Ret]. split; [intros T N; destruct (proj1 (No T N))|exact Ret].
Qed.

Lemma cell_scope : forall A v (body : place -> L.prog A),
  (forall p, respects (body p)) -> respects (L.with_cell v body).
Proof.
  intros A v body Body K k Ret a _. apply fresh_scope. apply Body. intros u. exact (Ret u).
Qed.

Lemma located_scope : forall A r (body : place -> L.prog A),
  (forall p, respects (body p)) -> respects (L.located r body).
Proof. intros A [v|p|p] body B; [apply cell_scope; exact B|apply B|apply B]. Qed.

Lemma done_scope : forall A (a : A), respects (L.done a).
Proof. intros A a K k Ret. apply Ret. Qed.
Lemma fault_scope : forall A op, respects (L.fault (A:=A) op).
Proof. intros A op K k Ret. exact I. Qed.
Lemma given_scope : forall A op (a : option A), respects (L.given op a).
Proof. intros A op [a|]; [apply done_scope|apply fault_scope]. Qed.
Lemma load_scope : forall p, respects (L.load p).
Proof. intros p K k Ret v. apply ordinary_operand, ordinary_read, fresh_scope, Ret. Qed.

Lemma peek_scope : forall p, respects (L.peek p).
Proof. intros p K k Ret v. apply receiver_peek. intro. apply fresh_scope, Ret. Qed.

Definition reads_receiver A p (m : L.prog A) :=
  forall K k, (forall v, receiver_read p -> scoped K closed (k v)) -> scoped K closed (m k).

Lemma load_receiver : forall p, reads_receiver _ p (L.load p).
Proof.
  intros p K k Ret v. apply receiver_operand. intro Seen.
  apply ordinary_read, fresh_scope. exact (Ret v Seen).
Qed.

Lemma bind_receiver : forall A B p (m : L.prog A) (q : A -> L.prog B),
  reads_receiver _ p m -> (forall v, receiver_read p -> respects (q v)) -> respects (L.sequel m q).
Proof.
  intros * Get Next K k Ret. apply Get. intros v Seen. exact (Next v Seen _ _ Ret).
Qed.

Lemma bind_load : forall A p (k : value -> L.prog A),
  (forall v, receiver_read p -> receiver_value p v -> respects (k v)) ->
  respects (L.sequel (L.load p) k).
Proof.
  intros A p k Next K h Ret v. apply value_operand. intro Seen. apply ordinary_read, fresh_scope.
  apply Next;[|exact Seen|exact Ret]. unfold receiver_read. destruct watch;try exact I.
  exists v. exact Seen.
Qed.

Lemma inspected_store : forall p w, at_store p true (container_value w) -> same_container p w ->
  respects (L.store true p w).
Proof. intros p w Site TypeOf K k Ret. left. exact (conj (Container _ _ _ Site TypeOf) (Ret tt)). Qed.

Lemma write_container : forall p w, receiver_read p -> container_value w -> same_container p w ->
  respects (L.store true p w).
Proof. intros p w Seen Valid. apply inspected_store. apply checked_store; [intro; exact Seen|exact Valid]. Qed.

Lemma read_scope : forall r, respects (L.read r).
Proof. intros [v|p|p] K k Ret; [exact (Ret v)|apply load_scope|apply load_scope]; exact Ret. Qed.

End Inspection.

(* A bare store is still valid under every original inspection.
   ReceiverReads additionally observes the surrounding read. *)
Definition without_receivers w :=
  match w with Reading _ => Scan unobserved | _ => w end.

Lemma container_scope {review : traversal} {watch : monitor} : forall p w, container_value w ->
  @respects review (without_receivers watch) _ (L.store true p w).
Proof.
  intros * C. apply inspected_store;[destruct watch;exact C|].
  destruct w;try exact I.
  - exists EmptyString. destruct watch;exact I.
  - exists []. destruct watch;exact I.
  - destruct rows as [|r rs].
    + exists []. split;[destruct watch;exact I|left;reflexivity].
    + exists rs. split;[destruct watch;exact I|right;left;exists 0,r;reflexivity].
Qed.

Ltac source_container :=
  lazymatch goal with
  | |- same_container _ (VMap _ _ _ []) => eexists;split;[eassumption|left;reflexivity]
  | |- same_container _ (VMap _ _ _ (insert_at _ _ _)) =>
    eexists;split;[eassumption|right;left;do 2 eexists;reflexivity]
  | |- same_container _ (VMap _ _ _ (remove_at _ _)) =>
    eexists;split;[eassumption|right;right;eexists;reflexivity]
  | |- same_container _ _ => eexists;eassumption
  end.

Local Ltac primitive :=
  lazymatch goal with
  | |- respects (L.done _) => apply done_scope
  | |- respects (L.fault _) => apply fault_scope
  | |- respects (L.throw _) => intros ? ? ?; exact I
  | |- respects (L.read _) => apply read_scope
  | |- respects (L.given _ _) => apply given_scope
  | |- respects (L.load _) => apply load_scope
  | |- respects (L.peek _) => apply peek_scope
  | |- respects (L.part _ _) => intros ? ? H g; apply H
  | |- respects (L.store true _ _) => apply write_container; [assumption|exact I|source_container]
  | |- respects (L.acquire _) => intros ? ? H; exact (H tt)
  end.

Local Ltac basic :=
  lazymatch goal with
  | |- respects (L.sequel _ _) => apply bind_scope; [basic|intro; basic]
  | |- respects (match ?x with _ => _ end) => destruct x; basic
  | _ => primitive
  end.

Section Inspection.
Context {review : traversal} {watch : monitor}.

Lemma copy_scope : forall v, respects (L.copy v).
Proof. intros v. unfold L.copy. basic. Qed.
Lemma obtain_scope : forall r, respects (L.obtain r).
Proof.
  intros [v|p|p]; cbn [L.obtain]; [primitive|apply bind_scope; [primitive|apply copy_scope]|].
  intros K k Ret v. apply ordinary_operand, ordinary_read. destruct (is_scalar v) eqn:S.
  - apply fresh_scope, Ret.
  - left. split; [|apply Ret]. apply Replacing with v; [now split|apply checked_store; [discriminate|exact (Moved _ S)]|].
    split;[intros q r ->;discriminate S|intros Bad;discriminate].
Qed.

Local Ltac initialize_case :=
  lazymatch goal with
  | |- respects (L.copy _) => apply copy_scope
  | |- respects (L.sequel _ _) => apply bind_scope; [initialize_case|intro; initialize_case]
  | |- respects (match ?x with _ => _ end) => destruct x; initialize_case
  | _ => primitive
  end.

Lemma initialize_scope : forall layout t v, respects (L.initialize layout t v).
Proof. intros layout t v. unfold L.initialize. initialize_case. Qed.

Lemma into_scope : forall layout t r, respects (L.into layout t r).
Proof.
  intros layout t r. unfold L.into. destruct t, r;
    first [apply bind_scope; [apply obtain_scope|intros; apply initialize_scope]|basic].
Qed.

Lemma subscript_scope : forall r i, respects (L.subscript r i).
Proof. intros r i. unfold L.subscript. basic. Qed.

(* An indexer also has a branch for a map. The callbacks it can enter
   are read from the captured functor table, even on this branch. *)
Lemma guarded_use : forall i args, ordinary i = true -> included i = true ->
  (tracing = true -> i <> 95%positive) ->
  (inspect_code = true -> pushing i = true -> push_args args) -> respects (Text.call i args).
Proof.
  intros i args Test Incl No Guard K k Ret. unfold ordinary in Test. apply negb_true_iff in Test.
  apply orb_false_iff in Test as [B D]. apply Pos.eqb_neq in D.
  cbn [Text.call scoped]. rewrite B. split; [discriminate|]. split; [contradiction|].
  exact (calling_valid _ _ _ Incl (fun _ => B) Guard (conj (fun T E => False_rect _ (No T E)) Ret)).
Qed.
Lemma ordinary_call : forall i args, call_number i = true -> respects (Text.call i args).
Proof.
  intros i args Test. unfold call_number in Test. apply andb_prop in Test as [A Incl]. apply andb_prop in A as [A R]. apply andb_prop in A as [N P].
  apply guarded_use; [exact N|exact Incl| |].
  { intros T Eq. rewrite Eq, T in R. discriminate. } intros On Push. rewrite On, Push in P. discriminate.
Qed.
Lemma ordinary_user : forall us c i, forallb (fun x : sym * positive => call_number (snd x)) us = true ->
  for_class c us = Some i -> call_number i = true.
Proof.
  intros us c i. induction us as [|[a j] us IH]; [discriminate|].
  cbn [forallb snd for_class]. intros Test.
  apply andb_prop in Test as [Hd Tl]. destruct (Pos.eqb c a); [intros Eq; injection Eq as <-; exact Hd|apply IH; exact Tl].
Qed.
Lemma order_scope : forall o a b, respects (Text.map_order (functors kernel_tables) o a b).
Proof.
  intros [c|] a b; [|unfold Text.map_order, L.natural_order; basic].
  unfold Text.map_order. destruct (for_class c (functors kernel_tables)) eqn:Look; [|primitive].
  apply bind_scope; [apply ordinary_call; eapply ordinary_user; [|exact Look]; destruct review; vm_compute; reflexivity|].
  intros r. apply bind_scope; [primitive|]. intros v. unfold L.truthy. basic.
Qed.

Lemma position_scope : forall less k rows i, (forall a b, respects (less a b)) ->
  respects (L.position less k rows i).
Proof.
  intros less k rows. induction rows as [|[a b] rows IH]; intros i C; cbn [L.position]; [primitive|].
  apply bind_scope; [apply C|]. intros [|]; [apply IH; exact C|].
  apply bind_scope; [apply C|intro; primitive].
Qed.

Lemma as_map_scope : forall p, respects (L.as_map p).
Proof. intros p. unfold L.as_map. basic. Qed.

Lemma map_receiver : forall p, reads_receiver _ p (L.as_map p).
Proof.
  intros p K k Ret. unfold L.as_map,L.sequel. apply load_receiver.
  intros v Seen. destruct v; first [exact I|apply Ret; exact Seen].
Qed.

Lemma read_map : forall p K k,
  (forall o t u rs, receiver_read p -> receiver_value p (VMap o t u rs) ->
    scoped K closed (k (o,t,u,rs))) ->
  scoped K closed (L.as_map p k).
Proof.
  intros p K k Ret v. apply value_operand. intro Seen. apply ordinary_read, fresh_scope.
  destruct v;try exact I.
  apply Ret;[|exact Seen]. unfold receiver_read. destruct watch;try exact I.
  eexists. exact Seen.
Qed.

Lemma bind_map : forall A p (k : _ -> L.prog A),
  (forall o t u rs, receiver_read p -> receiver_value p (VMap o t u rs) ->
    respects (k (o,t,u,rs))) -> respects (L.sequel (L.as_map p) k).
Proof.
  intros A p k Next K h Ret. apply read_map. intros o t u rs Read TypeOf.
  exact (Next o t u rs Read TypeOf _ _ Ret).
Qed.

Lemma map_index_scope : forall layout o p key,
  respects (L.map_subscript layout (Text.map_order (functors kernel_tables) o) p key).
Proof.
  intros layout o p key. unfold L.map_subscript. apply bind_map.
  intros order kt vt rows Seen Source. apply bind_scope; [primitive|]. intro.
  apply bind_scope; [apply position_scope; apply order_scope|]. intro. basic.
Qed.

End Inspection.

(* The subscript and the named members both run a directed search.
   Re-export these lemmas from NativeUnrBufferTableScope as before. *)
Module MapCalls.
Section ByOrder.
Context {review : traversal} {watch : monitor}.

Lemma consult_scope : forall n, respects (L.consult n).
Proof.
  intros n. unfold L.consult. generalize 0. generalize (code_width n).
  induction n0 as [|m IH]; intros z; cbn [L.turn_number]; [apply done_scope|].
  apply bind_scope; [|intros; apply IH].
  intros K k Ret i. apply Ret.
Qed.

Lemma directed_scope : forall n ask fuel spare b,
  (forall q, respects (ask q)) -> respects (L.directed n ask fuel spare b).
Proof.
  intros n ask fuel. induction fuel as [|u IH]; intros spare b Q; cbn [L.directed]; [apply fault_scope|].
  destruct (inconsistent b); [apply fault_scope|]. apply bind_scope; [apply consult_scope|].
  intros c. destruct (question_of n c) as [q|].
  - destruct (unanswered q b); [apply bind_scope; [apply Q|intro; apply IH; exact Q]|].
    destruct spare; [destruct (pinned b); [apply done_scope|]|];
      (apply bind_scope; [apply Q|intro; apply IH; exact Q]).
  - destruct (pinned b); [apply done_scope|]. apply bind_scope; [apply Q|intro; apply IH; exact Q].
Qed.

Local Abbreviation compare_at := (Text.map_compare (functors kernel_tables)).
Lemma comparison_scope : forall c a b, respects (compare_at c a b).
Proof.
  intros c a b. unfold Text.map_compare. destruct (for_class _ _) eqn:Look; [|apply fault_scope].
  apply bind_scope; [apply ordinary_call; eapply ordinary_user; [|exact Look]; destruct review; vm_compute; reflexivity|].
  intro. apply bind_scope; [apply read_scope|]. intros v.
  destruct v; first [apply done_scope|apply fault_scope|destruct k; first [apply done_scope|apply fault_scope]].
Qed.

Lemma ask_scope : forall c p key q, respects (L.ask_row (compare_at c) p key q).
Proof.
  intros c p key q. unfold L.ask_row. apply bind_scope; [first [apply load_scope|intros K k Ret g; apply Ret]|].
  intro. destruct q; apply comparison_scope.
Qed.

Lemma search_scope : forall c p key n, respects (L.find_row (compare_at c) p key n).
Proof.
  intros c p key n. unfold L.find_row, L.sought. apply bind_scope; [|intro; apply done_scope].
  destruct (Nat.eqb n 0); [apply done_scope|apply directed_scope; apply ask_scope].
Qed.

Lemma repeat_scope : forall c p key n b, respects (L.again n (L.ask_row (compare_at c) p key) b).
Proof.
  intros c p key n b. unfold L.again. destruct (Nat.eqb n 0);
    [apply done_scope|apply directed_scope; apply ask_scope].
Qed.

Lemma keyed_scope : forall layout A t r (body : rv -> place -> L.prog A),
  (forall a q, respects (body a q)) -> respects (L.keyed layout t r body).
Proof.
  intros layout A t [v|p|p] body B; cbn [L.keyed].
  { apply bind_scope; [apply given_scope|intro; apply cell_scope; intro; apply B]. }
  all: apply bind_scope; [first [apply load_scope|intros K k Ret g; apply Ret]|]; intro; destruct (has_type _ _); [apply B|apply fault_scope].
Qed.

Lemma iterator_scope : forall p n, respects (L.iterator p n).
Proof. intros p n K k Ret a. apply Ret. Qed.

End ByOrder.

Ltac table_steps :=
  lazymatch goal with
  | |- respects (L.sequel (L.as_map ?p) _) => apply bind_map; intros ? ? ? ? ? ?; table_steps
  | |- respects (L.sequel _ _) => apply bind_scope; [table_steps|intro; table_steps]
  | |- respects (L.load _) => apply load_scope
  | |- respects (L.part _ _) => intros ? ? Ret g; apply Ret
  | |- respects (L.store true _ _) => apply write_container; [assumption|exact I|source_container]
  | |- respects (L.acquire _) => intros ? ? Ret; exact (Ret tt)
  | |- respects (L.done _) => apply done_scope
  | |- respects (L.given _ _) => apply given_scope
  | |- respects (L.fault _) => apply fault_scope
  | |- respects (L.read _) => apply read_scope
  | |- respects (L.obtain _) => apply obtain_scope
  | |- respects (L.iterator _ _) => apply iterator_scope
  | |- respects (L.as_map _) => apply as_map_scope
  | |- respects (L.keyed _ _ _ _) => apply keyed_scope; intros; table_steps
  | |- respects (L.find_row _ _ _ _) => apply search_scope
  | |- respects (L.again _ _ _) => apply repeat_scope
  | |- respects (L.position _ _ _ _) => apply position_scope; exact (order_scope None)
  | |- respects (match ?x with _ => _ end) => destruct x; table_steps
  | _ => assumption
  end.

Section ByOrder.
Context {review : traversal} {watch : monitor}.
Local Abbreviation compare_at := (Text.map_compare (functors kernel_tables)).

Lemma compared_find_scope : forall la c p a, respects (L.compared_find la (compare_at c) p a).
Proof. intros. unfold L.compared_find. table_steps. Qed.
Lemma compared_insert_scope : forall la c p a row, respects row ->
  respects (L.compared_emplace la (compare_at c) p a row).
Proof. intros. unfold L.compared_emplace. table_steps. Qed.
End ByOrder.
End MapCalls.

Section Inspection.
Context {review : traversal} {watch : monitor}.

Lemma index_scope : forall layout r i, respects (Text.index_any layout (functors kernel_tables) r i).
Proof.
  intros layout r i. unfold Text.index_any. apply bind_scope; [primitive|]. intros v.
  assert (Seq : forall obj, respects (L.sequel (L.read i) (L.subscript obj))).
  { intros obj. apply bind_scope; [primitive|apply subscript_scope]. }
  destruct v; try apply Seq.
  destruct order, r; try primitive; try apply Seq.
  all: try solve [apply bind_scope; [apply obtain_scope|]; intro; unfold Text.with_order;
    apply bind_scope; [apply as_map_scope|intro; apply map_index_scope]].
  all: destruct i; try primitive.
  all: apply bind_scope; [apply MapCalls.compared_insert_scope; primitive|];
    intro pair; destruct (map_iter_position pair) as [[q n]|]; basic.
Qed.

Lemma append_scope : forall p row, (forall t, respects (row t)) -> respects (L.append p row).
Proof.
  intros p row Row. unfold L.append. apply bind_load.
  intros v Seen Source. destruct v; try primitive.
  - apply bind_scope; [apply Row|intro; basic].
  - apply bind_scope; [primitive|]. intros _. apply bind_scope; [apply Row|intro; basic].
Qed.

Lemma method_scope : forall layout m r args, In m [MSize; MClear; MPopBack; MReserve; MPushBack] ->
  respects (L.call_method layout m r args).
Proof.
  intros layout m r args [<-|[<-|[<-|[<-|[<-|[]]]]]];
    destruct args as [|a [|b rest]]; cbn [L.call_method]; try primitive.
  - apply bind_scope; [primitive|]. intro. apply bind_scope; [unfold L.observe; basic|intro; primitive].
  - apply located_scope. intro p. apply bind_load;intros v Seen Source;basic.
  - apply located_scope. intro p. apply bind_load;intros v Seen Source;basic.
  - apply bind_scope; [primitive|]. intro. apply located_scope. intro p. apply bind_load;intros v Seen Source;basic.
  - apply located_scope. intro. apply append_scope. intros. apply into_scope.
Qed.

Lemma library_entry : forall j mk name r args, mark_at marks j = Some mk ->
  mark_role mk = Method name ->
  respects (Text.library_method kernel_layout (functors kernel_tables) name r args).
Proof.
  intros j mk name r args Mk Role. apply marked_in in Mk. unfold mark_table in Mk. cbn [In] in Mk.
  repeat (destruct Mk as [Mk|Mk]; [injection Mk as <- <- | ]); try contradiction;
    cbn [mark_role] in Role; try discriminate; injection Role as <-.
  all: lazymatch goal with |- respects (Text.library_method ?la ?us ?m _ _) =>
    let k := eval vm_compute in (assoc m library_methods) in
    lazymatch k with
    | Some ?k => change (respects (L.call_method la k r args)); apply method_scope; cbn [In]; tauto
    | None => change (respects (L.fault (A:=rv) Library)); primitive
    end end.
Qed.

Theorem marked_scope : forall j mk args, mark_at marks j = Some mk ->
  respects (Text.member_program kernel_layout kernel_tables marks j mk args).
Proof.
  intros j mk args Mk. unfold Text.member_program.
  destruct (mark_role mk) eqn:Role.
  all: try solve [destruct args as [|[v|p|p] [|a rest]]; primitive].
  all: try solve [destruct args as [|r [|a rest]]; try primitive;
    apply bind_scope; [apply into_scope|intro; primitive]].
  all: try solve [destruct args as [|r [|a [|b rest]]]; try primitive; apply index_scope].
  destruct args as [|r rest]; [primitive|].
  destruct (chosen _ _ _ _); [|primitive]. destruct (Pos.eqb _ _); [|primitive].
  exact (library_entry _ _ _ r rest Mk Role).
Qed.

(* It remains to check the unmarked functions and lambda bodies. *)
Definition client_code (x : config) :=
  match x with
  | Running (Invoke j _ _) _ _ => mark_at marks j = None -> scoped_body x
  | Running (Apply _ _ _) _ _ => scoped_body x
  | _ => True
  end.

Theorem body_checked : forall x, client_code x -> scoped_body x.
Proof.
  intros [c K s| |] Client; try exact I. destruct c; try exact I; try exact Client.
  destruct (mark_at marks i) eqn:Mk; [|exact (Client Mk)].
  cbn [scoped_body]. rewrite (entered_member i m args Mk).
  apply (marked_scope i m args Mk). intros. exact I.
Qed.

End Inspection.

Definition clients := forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> client_code (snd d) /\ permitted G (snd d).

Theorem after_programs : clients -> reserve_origin -> m7 host.
Proof.
  intros Clients. apply after_inputs. intros i G d Ow Fit Le.
  destruct (Clients i G d Ow Fit Le) as [C P]. exact (conj (body_checked _ C) P).
Qed.

Lemma guarded_entry : forall {review : traversal} i args, ordinary i = true -> included i = true ->
  (inspect_code = true -> pushing i = true -> push_args args) -> respects (Text.call i args).
Proof.
  intros r i args N Inc. apply guarded_use; [exact N|exact Inc|].
  unfold tracing. cbn [records record_sizes unobserved]. rewrite andb_false_r. discriminate.
Qed.

Lemma guarded_call : forall {r : inspection} i args, ordinary i = true ->
  (@inspect_bodies r = true -> pushing i = true -> push_args args) -> @respects r unobserved _ (Text.call i args).
Proof. intros r i args N. exact (@guarded_entry r i args N (include_all r i)). Qed.
