(* Local storage of the arithmetic premises in check_under. The reserved
   vector buffer and every recursively owned payload have lifetime tokens.
   Tokens here belong to a private per-invocation arena, not C++ byte addresses.
   A failed element construction does not publish an element. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeRecursiveValue NativeRecursiveLifetime NativeContainers NativeFrameBuffer
  NativeLayoutInjectivity NativeAcceptance NativeFramePayloads.
Import ListNotations.
Local Open Scope nat_scope.

Record fact_store := mkFactStore {
  fact_capacity : nat;
  fact_heap : recursive_heap;
  fact_entries : list (prop * owned_tree)
}.
Definition fact_values b := map fst (fact_entries b).
Definition fact_buffer_tokens n := if n =? 0 then [] else [0].
Definition fact_payload_tokens b := concat (map (fun x => tree_addresses (snd x)) (fact_entries b)).
Definition fact_store_wf b :=
  length (fact_entries b) <= fact_capacity b /\
  recursive_heap_wf (fact_heap b) /\
  recursive_live (fact_heap b) = fact_buffer_tokens (fact_capacity b) ++ fact_payload_tokens b /\
  Forall (fun x => read_tree (snd x) = Some (prop_layout (fst x))) (fact_entries b).
Definition fact_reserved n := mkFactStore n
  (mkRecursiveHeap (if n =? 0 then 0 else 1) (fact_buffer_tokens n)) [].
Definition fact_reserve n failure : outcome fact_store unit :=
  match n, failure with
  | O, _ => Returned (fact_reserved 0) tt
  | S _, Some ex => Raised (fact_reserved 0) ex
  | S _, None => Returned (fact_reserved n) tt end.
Definition fact_reserve_source n failure : outcome fact_store unit :=
  match frame_buffer_reserve n n failure (@vector_empty prop 2) with
  | Returned v _ => Returned (fact_reserved (vector_capacity v)) tt
  | Raised v ex => Raised (fact_reserved (vector_capacity v)) ex
  | Undefined => Undefined | Terminated => Terminated end.
Theorem fact_reserve_source_exact : forall n failure,
  fact_reserve_source n failure = fact_reserve n failure.
Proof.
  intros n failure. unfold fact_reserve_source, frame_buffer_reserve, fact_reserve.
  cbn [vector_empty vector_capacity]. destruct n as [|n]; [reflexivity|].
  cbn [Nat.leb]. rewrite Nat.leb_refl. destruct failure; [reflexivity|].
  rewrite relocated_entries_exact. reflexivity.
Qed.
Lemma fact_reserved_wf : forall n, fact_store_wf (fact_reserved n).
Proof.
  intros [|n].
  - unfold fact_store_wf, fact_reserved, fact_payload_tokens, fact_buffer_tokens, recursive_heap_wf.
    simpl. repeat split; constructor.
  - unfold fact_store_wf, fact_reserved, fact_payload_tokens, fact_buffer_tokens, recursive_heap_wf.
    simpl. split; [lia|]. split.
    + split.
      * constructor; [intro I; inversion I|constructor].
      * constructor; [lia|constructor].
    + split; [reflexivity|constructor].
Qed.
Definition fact_push P budget b : outcome fact_store unit :=
  if length (fact_entries b) <? fact_capacity b then
    let h := fact_heap b in
    match bounded_allocate (recursive_next h) budget (prop_layout P) with
    | Some t => Returned (mkFactStore (fact_capacity b)
        (mkRecursiveHeap (recursive_next h + allocation_count (prop_layout P))
          (recursive_live h ++ tree_addresses t)) (fact_entries b ++ [(P,t)])) tt
    | None => Raised (mkFactStore (fact_capacity b)
        (mkRecursiveHeap (recursive_next h + budget) (recursive_live h)) (fact_entries b)) AllocationFailure
    end
  else Undefined.
Theorem fact_push_success : forall P budget b t,
  fact_store_wf b -> fact_push P budget b = Returned t tt ->
  fact_store_wf t /\ fact_capacity t = fact_capacity b /\
  fact_values t = fact_values b ++ [P].
Proof.
  intros P budget b t [Cap [Heap [Live Read]]] E. unfold fact_push in E.
  destruct (length (fact_entries b) <? fact_capacity b) eqn:C; [|discriminate].
  apply Nat.ltb_lt in C.
  destruct (bounded_allocate (recursive_next (fact_heap b)) budget (prop_layout P)) as [u|] eqn:A; [|discriminate].
  apply bounded_allocate_success in A as [_ ->]. inversion E; subst t; clear E.
  split.
  - unfold fact_store_wf. cbn [fact_entries fact_capacity fact_heap]. split.
    + rewrite length_app. simpl. lia.
    + split.
      * rewrite allocated_tree_addresses. now apply append_fresh_heap_wf.
      * split.
        -- unfold fact_payload_tokens in *. cbn [fact_entries fact_heap recursive_live].
           rewrite map_app, concat_app. simpl. rewrite app_nil_r, Live, app_assoc. reflexivity.
        -- apply Forall_app. split; [exact Read|]. constructor; [apply allocated_tree_read|constructor].
  - split; [reflexivity|]. unfold fact_values. cbn [fact_entries]. rewrite map_app. reflexivity.
Qed.
Theorem fact_push_failure : forall P budget b t ex,
  fact_store_wf b -> fact_push P budget b = Raised t ex ->
  fact_store_wf t /\ fact_values t = fact_values b /\
  recursive_live (fact_heap t) = recursive_live (fact_heap b) /\ ex = AllocationFailure.
Proof.
  intros P budget b t ex [Cap [[Unique Below] [Live Read]]] E.
  unfold fact_push in E. destruct (_ <? _) eqn:C; [|discriminate].
  destruct (bounded_allocate _ _ _) eqn:A; [discriminate|]. inversion E; subst t ex; clear E.
  split; [|repeat split; reflexivity]. unfold fact_store_wf; cbn [fact_entries fact_capacity fact_heap].
  split; [exact Cap|]. split.
  - unfold recursive_heap_wf; cbn [recursive_live recursive_next]. split; [exact Unique|].
    rewrite Forall_forall in *. intros a I. specialize (Below a I). lia.
  - split; assumption.
Qed.
Theorem fact_push_defined : forall P budget b,
  length (fact_entries b) < fact_capacity b -> fact_push P budget b <> Undefined.
Proof. intros P budget b H. unfold fact_push. apply Nat.ltb_lt in H. rewrite H. destruct (bounded_allocate _ _ _); discriminate. Qed.
(* Destroy in reverse construction order, then release the reserved vector
   buffer. Do not equate retirement with simply resetting the heap. *)
Definition destroy_fact_entries (entries : list (prop * owned_tree)) (h : recursive_heap) :=
  fold_right (fun x acc => destroy_root acc (snd x)) h entries.
Lemma destroy_fact_entries_live : forall entries h a,
  In a (recursive_live (destroy_fact_entries entries h)) <->
  In a (recursive_live h) /\ ~ In a (concat (map (fun x => tree_addresses (snd x)) entries)).
Proof.
  induction entries as [|[P t] xs IH]; intros h a; cbn [destroy_fact_entries fold_right map concat snd].
  - simpl. tauto.
  - unfold destroy_fact_entries in IH. rewrite destroy_root_live, IH, in_app_iff. tauto.
Qed.
Lemma destroy_fact_entries_wf : forall entries h,
  recursive_heap_wf h -> recursive_heap_wf (destroy_fact_entries entries h).
Proof. induction entries as [|[P t] xs IH]; intros h W; simpl; [exact W|apply destroy_root_wf, IH, W]. Qed.
Lemma destroy_fact_entries_next : forall entries h,
  recursive_next (destroy_fact_entries entries h) = recursive_next h.
Proof. induction entries as [|[P t] xs IH]; intros h; simpl; [reflexivity|apply IH]. Qed.
Definition fact_destroy b :=
  let after := destroy_fact_entries (fact_entries b) (fact_heap b) in
  if fact_capacity b =? 0 then after else destroy_root after (OVector 0 ONil).
Theorem fact_destroy_releases_all : forall b,
  fact_store_wf b -> recursive_heap_wf (fact_destroy b) /\ recursive_live (fact_destroy b) = [] /\
  recursive_next (fact_destroy b) = recursive_next (fact_heap b).
Proof.
  intros b [_ [W [Live _]]]. unfold fact_destroy.
  destruct (fact_capacity b =? 0) eqn:Cap; split.
  - now apply destroy_fact_entries_wf.
  - split; [|apply destroy_fact_entries_next].
    destruct (recursive_live (destroy_fact_entries (fact_entries b) (fact_heap b))) as [|a rest] eqn:E; [reflexivity|].
    exfalso. assert (I : In a (recursive_live (destroy_fact_entries (fact_entries b) (fact_heap b)))) by (rewrite E; now left).
    apply destroy_fact_entries_live in I as [I N]. rewrite Live in I. unfold fact_buffer_tokens in I. rewrite Cap in I. exact (N I).
  - apply destroy_root_wf, destroy_fact_entries_wf, W.
  - split; [|change (recursive_next (destroy_fact_entries (fact_entries b) (fact_heap b)) = recursive_next (fact_heap b)); apply destroy_fact_entries_next].
    destruct (recursive_live (destroy_root (destroy_fact_entries (fact_entries b) (fact_heap b)) (OVector 0 ONil))) as [|a rest] eqn:E; [reflexivity|].
    exfalso. assert (I : In a (recursive_live (destroy_root (destroy_fact_entries (fact_entries b) (fact_heap b)) (OVector 0 ONil)))) by (rewrite E; now left).
    apply destroy_root_live in I as [I NotBuffer]. apply destroy_fact_entries_live in I as [I NotPayload].
    rewrite Live in I. unfold fact_buffer_tokens in I. rewrite Cap in I. apply in_app_iff in I as [I|I].
    + apply NotBuffer. exact I.
    + exact (NotPayload I).
Qed.

(* Check the actual represented owned payload before its ghost proposition
   is passed to the arithmetic consumer. Matching only the copied logical
   list would not detect a dead or corrupted root. *)
Fixpoint fact_read_entries (h : recursive_heap) (entries : list (prop * owned_tree)) : option (list prop) :=
  match entries with
  | [] => Some []
  | (P,t)::rest => if live_matches h t (prop_layout P) then
      option_map (cons P) (fact_read_entries h rest) else None
  end.
Definition fact_read_values b := fact_read_entries (fact_heap b) (fact_entries b).
Lemma fact_entry_live : forall b P t,
  fact_store_wf b -> In (P,t) (fact_entries b) -> recursive_root (fact_heap b) t.
Proof.
  intros b P t [_ [[N _] [Live _]]] I.
  assert (Member : In t (map snd (fact_entries b))).
  { apply in_map_iff. exists (P,t). auto. }
  assert (Tokens : fact_payload_tokens b = root_tokens (map snd (fact_entries b))).
  { unfold fact_payload_tokens, root_tokens. now rewrite map_map. }
  split.
  - eapply root_tokens_nodup_root; [|exact Member]. rewrite <- Tokens.
    rewrite Live in N. eapply payload_nodup_right; exact N.
  - intros a A. rewrite Live, Tokens. apply in_or_app. right. eapply root_tokens_member; eauto.
Qed.
Lemma fact_read_entries_complete : forall h es,
  Forall (fun e => read_live_tree h (snd e) = Some (prop_layout (fst e))) es ->
  fact_read_entries h es = Some (map fst es).
Proof.
  intros h es W. induction W as [|[P t] rest Read W IH]; [reflexivity|].
  cbn [fst snd] in Read. apply live_matches_exact in Read. cbn [fact_read_entries map fst].
  now rewrite Read, IH.
Qed.
Theorem fact_read_values_complete : forall b,
  fact_store_wf b -> fact_read_values b = Some (fact_values b).
Proof.
  intros b W. unfold fact_read_values, fact_values. apply fact_read_entries_complete.
  apply Forall_forall. intros [P t] I. cbn [fst snd]. apply live_read_exact. split.
  - eapply fact_entry_live; eauto.
  - destruct W as [_ [_ [_ R]]]. rewrite Forall_forall in R. exact (R (P,t) I).
Qed.
Theorem fact_read_entries_sound : forall h es values,
  fact_read_entries h es = Some values -> values = map fst es /\
  Forall (fun e => read_live_tree h (snd e) = Some (prop_layout (fst e))) es.
Proof.
  intros h es. induction es as [|[P t] rest IH]; intros values E; cbn [fact_read_entries] in E.
  - inversion E; subst. split; [reflexivity|constructor].
  - destruct (live_matches h t (prop_layout P)) eqn:L; [|discriminate].
    destruct (fact_read_entries h rest) as [ps|] eqn:R; [|discriminate].
    inversion E; subst values. assert (Tail : ps = map fst rest /\ Forall (fun e => read_live_tree h (snd e) = Some (prop_layout (fst e))) rest).
    { apply IH. first [exact R|reflexivity]. } destruct Tail as [-> Read].
    split; [reflexivity|]. constructor; [now apply live_matches_exact|exact Read].
Qed.
Theorem fact_read_dead_root_refused : forall h P t a,
  In a (tree_addresses t) -> fact_read_entries (destroy_root h t) [(P,t)] = None.
Proof.
  intros h P t a I. cbn [fact_read_entries].
  destruct (live_matches (destroy_root h t) t (prop_layout P)) eqn:R; [|reflexivity].
  apply live_matches_exact in R. rewrite (live_read_after_destroy_refused h t a I) in R. discriminate.
Qed.

(* Cleanup is part of every completed normal or exceptional outcome, never
   asserted on fuel exhaustion, termination or undefined behavior. *)
Definition fact_finish {S} (r : option (outcome S bool)) b :=
  (r, match r with Some (Returned _ _) | Some (Raised _ _) => Some (fact_destroy b) | _ => None end).
Theorem fact_finish_cleanup : forall S (r : option (outcome S bool)) b h,
  fact_store_wf b -> snd (fact_finish r b) = Some h -> recursive_heap_wf h /\ recursive_live h = [].
Proof.
  intros S [[s x|s e| |]|] b h W E; cbn [fact_finish snd] in E; try discriminate;
    inversion E; subst; destruct (fact_destroy_releases_all b W) as [A [B _]]; auto.
Qed.

Theorem fact_push_source_projection : forall P budget b (v : vector_state prop),
  fact_store_wf b -> vector_capacity v = fact_capacity b ->
  vector_values v = fact_values b -> length (fact_entries b) < fact_capacity b ->
  match fact_push P budget b with
  | Returned next _ => exists w,
      frame_buffer_push P (vector_capacity v) None None v = Returned w tt /\
      vector_values w = fact_values next /\ vector_capacity w = fact_capacity next
  | Raised next ex => frame_buffer_push P (vector_capacity v) None (Some ex) v = Raised v ex /\
      fact_values next = fact_values b
  | _ => False end.
Proof.
  intros P budget b v W Capacity Values Room.
  assert (Size : vector_size v = length (fact_entries b)).
  { unfold vector_values, fact_values in Values. apply (f_equal (@length prop)) in Values.
    now rewrite !length_map in Values. }
  assert (Spare : (vector_size v <? vector_capacity v) = true) by
    (apply Nat.ltb_lt; rewrite Size,Capacity; exact Room).
  pose proof (fact_push_defined P budget b Room) as Defined.
  destruct (fact_push P budget b) as [next []|next ex| |] eqn:Push;
    [| |contradiction|].
  - destruct (fact_push_success _ _ _ _ W Push) as [_ [Cap Read]].
    unfold frame_buffer_push. rewrite Spare. eexists. split; [reflexivity|]. split.
    + unfold vector_values in *. cbn [vector_append vector_entries]. now rewrite map_app,Values,Read.
    + cbn [vector_append vector_capacity]. congruence.
  - destruct (fact_push_failure _ _ _ _ _ W Push) as [_ [Read _]].
    unfold frame_buffer_push. rewrite Spare. auto.
  - unfold fact_push in Push. apply Nat.ltb_lt in Room. rewrite Room in Push.
    destruct (bounded_allocate _ _ _); discriminate.
Qed.
