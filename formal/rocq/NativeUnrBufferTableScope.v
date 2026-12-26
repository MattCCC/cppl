(* The abstract table operations, including the calls they issue to
   compare keys, preserve the scopes of the FrameBuffers of their callers.
   This does not yet replace those operations with the storage machine. *)
From Stdlib Require Import String List ZArith Bool Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferCalls
  NativeUnrBufferPrograms NativeUnrCalls NativeUnrScope NativeUnrBufferEndpoint
  NativeUnrBufferStack NativeUnrBufferDecl NativeUnrBufferInput.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Section Inspection.
Context {review : traversal} {watch : observation}.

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
  apply bind_scope; [apply ordinary_call; eapply ordinary_user; [|exact Look]; vm_compute; reflexivity|].
  intro. apply bind_scope; [apply read_scope|]. intros v.
  destruct v; first [apply done_scope|apply fault_scope|destruct k; first [apply done_scope|apply fault_scope]].
Qed.

Lemma ask_scope : forall c p key q, respects (L.ask_row (compare_at c) p key q).
Proof.
  intros c p key q. unfold L.ask_row. apply bind_scope; [first [apply load_scope|intros K k Ret; exact Ret]|].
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
  all: apply bind_scope; [first [apply load_scope|intros K k Ret; exact Ret]|]; intro; destruct (has_type _ _); [apply B|apply fault_scope].
Qed.

Lemma iterator_scope : forall p n, respects (L.iterator p n).
Proof. intros p n K k Ret a. apply Ret. Qed.

Local Ltac table_steps :=
  lazymatch goal with
  | |- respects (L.sequel _ _) => apply bind_scope; [table_steps|intro; table_steps]
  | |- respects (L.load _) => apply load_scope
  | |- respects (L.part _ _) => intros ? ? Ret; exact Ret
  | |- respects (L.store _ _ _) => intros ? ? Ret; exact (Ret tt)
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

Lemma compared_find_scope : forall la c p a, respects (L.compared_find la (compare_at c) p a).
Proof. intros. unfold L.compared_find. table_steps. Qed.
Lemma compared_insert_scope : forall la c p a row, respects row ->
  respects (L.compared_emplace la (compare_at c) p a row).
Proof. intros. unfold L.compared_emplace. table_steps. Qed.
Lemma find_scope : forall la p a, respects (L.map_find la L.natural_order p a).
Proof. intros. unfold L.map_find. table_steps. Qed.
Lemma erase_scope : forall la p a, respects (L.map_erase la L.natural_order p a).
Proof. intros. unfold L.map_erase. table_steps. Qed.
Lemma insert_scope : forall la p a row, respects row ->
  respects (L.map_emplace la L.natural_order p a row).
Proof. intros. unfold L.map_emplace. table_steps. Qed.

Lemma compared_scope : forall la c m p args,
  respects (Text.compared_method la (compare_at c) m p args).
Proof.
  intros la c m p args. destruct args as [|a [|b [|d [|e rest]]]]; cbn [Text.compared_method]; try apply fault_scope.
  - destruct (String.eqb m "find"); [apply compared_find_scope|].
    destruct (String.eqb m "erase"); [|apply fault_scope].
    apply bind_scope; [apply obtain_scope|]. intro v. destruct v; first [apply fault_scope|apply erase_scope].
  - apply compared_insert_scope. apply obtain_scope.
  - apply compared_insert_scope. table_steps.
Qed.

Lemma map_scope : forall la m r args, respects (Text.map_method la (functors kernel_tables) m r args).
Proof.
  intros la m r args. unfold Text.map_method. apply located_scope. intro p.
  unfold Text.by_order. apply bind_scope; [apply as_map_scope|]. intros [[[o k] v] rows].
  destruct o; [apply compared_scope|]. cbn [Text.map_order].
  destruct args as [|a [|b [|d [|e rest]]]]; try apply fault_scope.
  - apply bind_scope; [apply obtain_scope|]. intro key.
    destruct (String.eqb m "find"); [apply find_scope|].
    destruct (String.eqb m "erase"); [apply erase_scope|apply fault_scope].
  - apply bind_scope; [apply obtain_scope|]. intro. apply bind_scope; [apply obtain_scope|].
    intro. apply insert_scope. apply done_scope.
  - apply bind_scope; [apply obtain_scope|]. intro. apply bind_scope; [apply obtain_scope|].
    intro. apply bind_scope; [apply obtain_scope|]. intro. apply insert_scope. apply done_scope.
Qed.

Lemma pointee_scope : forall r, respects (L.pointee r).
Proof. intro r. unfold L.pointee. table_steps. Qed.

Lemma arrow_scope : forall r, respects (Text.arrow (arrows kernel_tables) r).
Proof.
  intro r. unfold Text.arrow. apply bind_scope; [apply read_scope|].
  intros v. destruct v; try solve [apply bind_scope; [apply pointee_scope|intro; apply done_scope]].
  destruct (for_class _ _) eqn:Look; [|apply fault_scope].
  apply bind_scope; [apply ordinary_call; eapply ordinary_user; [|exact Look]; vm_compute; reflexivity|].
  intro. apply bind_scope; [apply pointee_scope|intro; apply done_scope].
Qed.

Lemma traversal_scope : forall la m r args, In m [MEmpty;MBegin;MEnd] ->
  respects (L.call_method la m r args).
Proof.
  intros la m r args [<-|[<-|[<-|[]]]]; destruct args; cbn [L.call_method]; try apply fault_scope.
  - apply bind_scope; [apply read_scope|]. intro. apply bind_scope; [unfold L.observe; table_steps|intro; apply done_scope].
  - table_steps.
  - table_steps.
Qed.

Definition table_uses := Eval vm_compute in map (fun x => tm_use (snd x)) (tb_members (mk_tables marks)).
Lemma use_listed : forall j u, table_at marks j = Some u -> In u table_uses.
Proof.
  intros j u. unfold table_at. destruct (table_lookup _ _) eqn:Lk; [|discriminate].
  intro Eq. injection Eq as <-.
  replace table_uses with (map (fun x => tm_use (snd x)) (tb_members (mk_tables marks))) by (vm_compute; reflexivity).
  exact (in_map (fun x => tm_use (snd x)) _ _ (lookup_in _ _ _ _ Lk)).
Qed.

Lemma calls_scope : forall j m r args, table_at marks j = Some (Calls m) ->
  respects (Text.library_method kernel_layout (functors kernel_tables) m r args).
Proof.
  intros j m r args H. apply use_listed in H. unfold table_uses in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [first [discriminate H|injection H as <-]|]); try contradiction.
  all: unfold Text.library_method;
    destruct (NativeCxxParser.member_of _ _) eqn:Map; [apply map_scope|].
  all: lazymatch goal with |- context [assoc ?n library_methods] =>
    let k := eval vm_compute in (assoc n library_methods) in
    replace (assoc n library_methods) with k by (vm_compute; reflexivity) end;
    first [apply fault_scope|apply traversal_scope; cbn [In]; tauto].
Qed.

Theorem table_scope : forall j u args, table_at marks j = Some u ->
  respects (Text.table_program kernel_layout kernel_tables marks j u args).
Proof.
  intros j u args H. destruct u; cbn [Text.table_program].
  - destruct args as [|r args]; [apply fault_scope|].
    destruct (table_entry _ _ _); [|apply fault_scope]. destruct (Pos.eqb _ _);
      [eapply calls_scope; exact H|apply fault_scope].
  - destruct args as [|r [|i [|x rest]]]; first [apply fault_scope|apply index_scope].
  - destruct args as [|r [|x rest]]; first [apply fault_scope|apply arrow_scope].
  - table_steps.
  - table_steps.
  - table_steps.
Qed.

(* Outside these libraries the two places where new code enters are
   run_function and lambda_program. Everything else resumes an already
   checked continuation. *)
Definition source_body (x : config) :=
  match x with
  | Running (Invoke j args k) K _ =>
      let e := entry_of (mk_limit marks) j in
      forall f, mark_at marks j = None -> table_at marks j = None -> kernel_function (fst e) = Some f ->
        scoped (Caller k :: K) closed
          (Text.run_function kernel_names kernel_global kernel_layout kernel_tables marks
            (snd e) f args Return)
  | Running (Apply f args k) K _ =>
      scoped (Caller k :: K) closed
        (Text.lambda_program kernel_names kernel_global kernel_layout kernel_tables marks f args Return)
  | _ => True
  end.

Theorem libraries_checked : forall x, source_body x -> client_code x.
Proof.
  intros [c K s| |] Body; try exact I. destruct c; try exact I.
  - intros Free. cbn [scoped_body]. rewrite same_entered.
    unfold NativeUnrRun.kernel_enter, Text.function_body, Text.function_program. rewrite Free.
    destruct (table_at marks i) eqn:Tab.
    + apply (table_scope i t args Tab). intros. exact I.
    + destruct (kernel_function _) eqn:Look; [exact (Body _ Free Tab Look)|exact I].
  - cbn [client_code scoped_body]. rewrite same_opened. exact Body.
Qed.

End Inspection.

Definition source_clients := forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> source_body (snd d) /\ permitted G (snd d).

Theorem after_library : source_clients -> reserve_origin -> m7 host.
Proof.
  intros Source. apply after_programs. intros i G d Ow Fit Le.
  destruct (Source i G d Ow Fit Le) as [B P]. exact (conj (libraries_checked _ B) P).
Qed.
