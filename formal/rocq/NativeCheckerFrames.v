(* Effectful control of the two check_under vectors. This uses the existing
   STL fragment and successful checker projection. A Returned false is a
   modeled normal refusal; None is an exhausted model execution, not a native
   result, exception, or refusal.
   The model does not establish that the C++ source realizes this execution. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize
  FloatFacts IntFacts NativeExecution NativeContainers NativeStackExecution
  CheckedSubstitution NativeRuleControl NativeControlExecution NativeNormalizerExecution
  NativePrimitiveExecution NativeBooleanBuilder NativeSystemTransport NativeBudget KernelFuel NativeTypingExecution.
From CppL Require Import EvidenceArguments.
Import ListNotations.
Local Open Scope nat_scope.

Record checker_stacks := mkStacks {
  frame_locals : vector_state ty;
  frame_assumptions : vector_state (prop * nat)
}.
Definition local_values s := vector_values (frame_locals s).
Definition assumption_values s := vector_values (frame_assumptions s).
Definition frames_wf s := vector_wf (frame_locals s) /\ vector_wf (frame_assumptions s).
Definition same_frames s t := local_values s = local_values t /\ assumption_values s = assumption_values t.
Definition empty_frames := mkStacks (vector_empty 0) (vector_empty 1).
Definition frame_action := checker_stacks -> option (outcome checker_stacks bool).
Definition frame_predicate := list ty -> list (prop * nat) -> bool.

(* Only success establishes the rule. All normal returns preserve the
   caller's values and keep the two vectors well formed. Physical capacities,
   allocation epochs and object stamps can change and are threaded onwards. *)
Definition frame_contract (f : frame_action) (p : frame_predicate) : Prop :=
  forall s t b, frames_wf s -> f s = Some (Returned t b) ->
    frames_wf t /\ same_frames s t /\ (b = true -> p (local_values s) (assumption_values s) = true).

Lemma same_frames_trans : forall s t u, same_frames s t -> same_frames t u -> same_frames s u.
Proof. unfold same_frames. intros s t u [L H] [L' H']; split; congruence. Qed.
Lemma empty_frames_wf : frames_wf empty_frames.
Proof. split; apply vector_empty_wf. Qed.
Definition frame_guard (p : frame_predicate) : frame_action := fun s =>
  Some (Returned s (p (local_values s) (assumption_values s))).
Definition frame_const b := frame_guard (fun _ _ => b).
Definition frame_then (f g : frame_action) : frame_action := fun s =>
  match f s with Some (Returned t true) => g t | r => r end.
Definition frame_option {A} (x : option A) (f : A -> frame_action) : frame_action :=
  match x with Some a => f a | None => frame_const false end.
Definition frame_exhausted : frame_action := fun _ => None.
(* Fuel exhaustion is kept distinct from all native outcomes. *)
Lemma frame_exhausted_contract : forall p, frame_contract frame_exhausted p.
Proof. unfold frame_contract, frame_exhausted. intros; discriminate. Qed.
Lemma frame_guard_contract : forall p, frame_contract (frame_guard p) p.
Proof. intros p s t b W E. unfold frame_guard in E. inversion E; subst. split; [exact W|]. split; [split; reflexivity|auto]. Qed.
Lemma frame_const_contract : forall b, frame_contract (frame_const b) (fun _ _ => b).
Proof. intros; apply frame_guard_contract. Qed.
Lemma frame_then_contract : forall f g p q,
  frame_contract f p -> frame_contract g q ->
  frame_contract (frame_then f g) (fun L H => p L H && q L H).
Proof.
  intros f g p q F G s t b W E. unfold frame_then in E.
  destruct (f s) as [[u v|u e| |]|] eqn:C; try discriminate E.
  destruct v.
  - destruct (F s u true W C) as [Wu [R P]].
    destruct (G u t b Wu E) as [Wt [R' Q]].
    split; [exact Wt|]. split; [eapply same_frames_trans; eauto|].
    intros B. apply andb_true_iff. split; [now apply P|].
    destruct R as [L H]. rewrite L,H. now apply Q.
  - inversion E; subst u b. destruct (F s t false W C) as [Wt [R P]].
    split; [exact Wt|]. split; [exact R|discriminate].
Qed.
Lemma frame_option_contract : forall A (x : option A) f p,
  (forall a, frame_contract (f a) (p a)) ->
  frame_contract (frame_option x f) (fun L H => success_then x (fun a => p a L H)).
Proof.
  intros A [a|] f p F; cbn [frame_option success_then]; [apply F|apply frame_const_contract].
Qed.
Lemma frame_contract_ext : forall f p q,
  frame_contract f p -> (forall L H, p L H = true -> q L H = true) -> frame_contract f q.
Proof.
  intros f p q F Q s t b W E. destruct (F s t b W E) as [Wt [R P]].
  split; [exact Wt|]. split; [exact R|]. intros B. apply Q. now apply P.
Qed.

(* The caller selects allocation capacity and a possible failure at each
   push. They are operational choices, not assumptions of successful push.
   The manual C++ pop executes on normal return (including a rejection), not
   on an exception escaping check_under. The caller's vectors are destroyed
   at public check exit; destruction of their payloads is a separate layer. *)
Record frame_policy := mkPolicy {
  local_capacity : vector_state ty -> nat;
  local_failure : vector_state ty -> option exception_kind;
  assumption_capacity : vector_state (prop * nat) -> nat;
  assumption_failure : vector_state (prop * nat) -> option exception_kind
}.
Definition exact_growth := mkPolicy (fun v => S (vector_size v)) (fun _ => None)
  (fun v => S (vector_size v)) (fun _ => None).
Definition frame_with_local (pol : frame_policy) (T : ty) (body : frame_action) : frame_action := fun s =>
  let L := frame_locals s in
  match vector_push T (local_capacity pol L) (local_failure pol L) L with
  | Returned next _ =>
      match body (mkStacks next (frame_assumptions s)) with
      | Some (Returned after b) =>
          match vector_pop (frame_locals after) with
          | Returned last _ => Some (Returned (mkStacks last (frame_assumptions after)) b)
          | Raised last e => Some (Raised (mkStacks last (frame_assumptions after)) e)
          | Undefined => Some Undefined | Terminated => Some Terminated end
      | r => r end
  | Raised next e => Some (Raised (mkStacks next (frame_assumptions s)) e)
  | Undefined => Some Undefined | Terminated => Some Terminated end.
Definition frame_with_assumption (pol : frame_policy) (A : prop) (body : frame_action) : frame_action := fun s =>
  let H := frame_assumptions s in
  let n := vector_size (frame_locals s) in
  match vector_push (A,n) (assumption_capacity pol H) (assumption_failure pol H) H with
  | Returned next _ =>
      match body (mkStacks (frame_locals s) next) with
      | Some (Returned after b) =>
          match vector_pop (frame_assumptions after) with
          | Returned last _ => Some (Returned (mkStacks (frame_locals after) last) b)
          | Raised last e => Some (Raised (mkStacks (frame_locals after) last) e)
          | Undefined => Some Undefined | Terminated => Some Terminated end
      | r => r end
  | Raised next e => Some (Raised (mkStacks (frame_locals s) next) e)
  | Undefined => Some Undefined | Terminated => Some Terminated end.

Theorem frame_with_local_contract : forall pol T body p,
  frame_contract body p -> frame_contract (frame_with_local pol T body) (fun L H => p (L++[T]) H).
Proof.
  intros pol T body p B [L H] t b [WL WH] E. unfold frame_with_local in E. cbn [frame_locals frame_assumptions] in E,WL,WH.
  destruct (vector_push T (local_capacity pol L) (local_failure pol L) L) as [next []|next e| |] eqn:Push; try discriminate E.
  destruct (body (mkStacks next H)) as [[[L' H'] b'|after e| |]|] eqn:Body; try discriminate E.
  cbn [frame_locals frame_assumptions] in E.
  destruct (vector_pop L') as [last []|last e| |] eqn:Pop; try discriminate E.
  inversion E; subst t b'.
  assert (Wnext : vector_wf next) by (eapply vector_push_wf; eauto).
  assert (W : frames_wf (mkStacks next H)) by (split; assumption).
  destruct (B _ _ _ W Body) as [[WL' WH'] [[LV HV] R]].
  unfold local_values, assumption_values in LV,HV,R; cbn [frame_locals frame_assumptions] in LV,HV,R,WL',WH'.
  pose proof (vector_push_values _ _ _ _ _ _ Push) as V.
  split.
  - split; cbn [frame_locals frame_assumptions]; [eapply vector_pop_wf; eauto|exact WH'].
  - split.
    + unfold same_frames, local_values, assumption_values. cbn [frame_locals frame_assumptions]. split; [|exact HV].
      rewrite (vector_pop_values _ _ _ Pop), <- LV, V, stack_removelast_snoc. reflexivity.
    + intro OK. unfold local_values, assumption_values. cbn [frame_locals frame_assumptions]. rewrite <- V. now apply R.
Qed.
Theorem frame_with_assumption_contract : forall pol A body p,
  frame_contract body p -> frame_contract (frame_with_assumption pol A body) (fun L H => p L (H++[(A,length L)])).
Proof.
  intros pol A body p B [L H] t b [WL WH] E. unfold frame_with_assumption in E. cbn [frame_locals frame_assumptions] in E,WL,WH.
  destruct (vector_push (A,vector_size L) (assumption_capacity pol H) (assumption_failure pol H) H) as [next []|next e| |] eqn:Push; try discriminate E.
  destruct (body (mkStacks L next)) as [[[L' H'] b'|after e| |]|] eqn:Body; try discriminate E.
  cbn [frame_locals frame_assumptions] in E.
  destruct (vector_pop H') as [last []|last e| |] eqn:Pop; try discriminate E.
  inversion E; subst t b'.
  assert (Wnext : vector_wf next) by (eapply vector_push_wf; eauto).
  assert (W : frames_wf (mkStacks L next)) by (split; assumption).
  destruct (B _ _ _ W Body) as [[WL' WH'] [[LV HV] R]].
  unfold local_values, assumption_values in LV,HV,R; cbn [frame_locals frame_assumptions] in LV,HV,R,WL',WH'.
  pose proof (vector_push_values _ _ _ _ _ _ Push) as V. rewrite vector_size_values in V.
  split.
  - split; cbn [frame_locals frame_assumptions]; [exact WL'|eapply vector_pop_wf; eauto].
  - split.
    + unfold same_frames, local_values, assumption_values. cbn [frame_locals frame_assumptions]. split; [exact LV|].
      rewrite (vector_pop_values _ _ _ Pop), <- HV, V, stack_removelast_snoc. reflexivity.
    + intro OK. unfold local_values, assumption_values. cbn [frame_locals frame_assumptions]. rewrite <- V. now apply R.
Qed.

(* The scope's normal refusal takes the same pop path as its normal success.
   Exceptions escaping the body do not execute the manual pop. *)
Theorem local_body_exception_not_popped : forall pol T body s next after e,
  vector_push T (local_capacity pol (frame_locals s)) (local_failure pol (frame_locals s)) (frame_locals s) = Returned next tt ->
  body (mkStacks next (frame_assumptions s)) = Some (Raised after e) ->
  frame_with_local pol T body s = Some (Raised after e).
Proof. intros. unfold frame_with_local. now rewrite H,H0. Qed.
Theorem assumption_body_exception_not_popped : forall pol A body s next after e,
  vector_push (A,vector_size (frame_locals s)) (assumption_capacity pol (frame_assumptions s))
    (assumption_failure pol (frame_assumptions s)) (frame_assumptions s) = Returned next tt ->
  body (mkStacks (frame_locals s) next) = Some (Raised after e) ->
  frame_with_assumption pol A body s = Some (Raised after e).
Proof. intros. unfold frame_with_assumption. now rewrite H,H0. Qed.

Definition frame_hypothesis (m i : nat) (P : prop) : frame_action := fun s =>
  (* Native check_under rejects a missing hypothesis before subscripting. *)
  if i <? vector_size (frame_assumptions s) then
    match stack_lookup i (frame_assumptions s) with
    | Returned _ (A,n) =>
        let d := vector_size (frame_locals s) - n in
        Some (Returned s ((n <=? vector_size (frame_locals s)) && (d <? m) &&
          success_then (checked_pshift m d 0 A) (fun R => prop_eqb R P)))
    | Raised after e => Some (Raised (mkStacks (frame_locals s) after) e)
    | Undefined => Some Undefined | Terminated => Some Terminated end
  else Some (Returned s false).
Lemma frame_hypothesis_contract : forall m i P,
  frame_contract (frame_hypothesis m i P) (fun L H =>
    success_then (nth_error (rev H) i) (fun an =>
      (snd an <=? length L) && (length L-snd an <? m) &&
      success_then (checked_pshift m (length L-snd an) 0 (fst an)) (fun R => prop_eqb R P))).
Proof.
  intros m i P s t b W E. unfold frame_hypothesis in E.
  destruct (i <? vector_size (frame_assumptions s)) eqn:Guard.
  - destruct (stack_lookup i (frame_assumptions s)) as [after [A n]|after ex| |] eqn:Lookup; try discriminate E.
    inversion E; subst. split; [exact W|]. split; [split; reflexivity|].
    apply stack_lookup_refines in Lookup as [_ N]. unfold stack_view in N.
    unfold assumption_values, local_values. rewrite N. cbn [success_then fst snd].
    now rewrite <- vector_size_values.
  - inversion E; subst. split; [exact W|]. split; [split; reflexivity|discriminate].
Qed.

Section FrameExecution.
Variable sig : nat -> option (list ty * ty).
Variable typing_depth : nat.
Variable normal : term -> option term.
Variable arith_accept : list ty -> list prop -> prop -> certificate -> bool.
Variable m max_facts : nat.
Variable pol : frame_policy.
Definition frame_type t T := frame_guard (fun L _ => teq (infer_native_public sig L typing_depth t) T).
Lemma frame_type_contract : forall t T,
  frame_contract (frame_type t T) (fun L _ => teq (type_of sig (rev L) t) T).
Proof.
  intros t T. unfold frame_type. eapply frame_contract_ext; [apply frame_guard_contract|].
  intros L H E. apply teq_true in E.
  destruct (infer_native_public_refines _ _ _ _ _ E) as [_ R].
  rewrite R. apply teq_some.
Qed.
Lemma frame_binder_type_contract : forall T,
  frame_contract (frame_const (native_type_supported T)) (fun _ _ => ty_ok T).
Proof.
  intros T. eapply frame_contract_ext; [apply frame_const_contract|].
  intros L H. apply native_type_supported_sound.
Qed.
Local Infix ";;" := frame_then (at level 50, left associativity).
(* validate_proposition is recursive and mutates the same locals vector.
   Every type_of call starts at native term depth zero, independently of
   the proposition or proof depth. The leaf is now the bounded represented
   typing execution; actual C++ correspondence remains open. *)
Fixpoint frame_validate (fuel : nat) (P : prop) : frame_action :=
  match fuel with
  | O => frame_exhausted
  | S k => match P with
    | PEq T a b => frame_type a T ;; frame_type b T
    | PAll T Q | PEx T Q => frame_const (native_type_supported T) ;; frame_with_local pol T (frame_validate k Q)
    | PImp A B | PAnd A B | POr A B => frame_validate k A ;; frame_validate k B
    | PFalse => frame_const true end
  end.
Theorem frame_validate_contract : forall fuel P,
  frame_contract (frame_validate fuel P) (fun L _ => valid sig (rev L) P).
Proof.
  induction fuel as [|k IH]; intros P; [apply frame_exhausted_contract|].
  destruct P as [T a b|T Q|T Q|A B|A B|A B|]; cbn [frame_validate valid].
  - apply frame_then_contract; apply frame_type_contract.
  - apply frame_then_contract; [apply frame_binder_type_contract|].
    eapply frame_contract_ext; [apply frame_with_local_contract, IH|].
    intros L H. rewrite rev_app_distr. exact (fun E => E).
  - apply frame_then_contract; [apply frame_binder_type_contract|].
    eapply frame_contract_ext; [apply frame_with_local_contract, IH|].
    intros L H. rewrite rev_app_distr. exact (fun E => E).
  - apply frame_then_contract; apply IH.
  - apply frame_then_contract; apply IH.
  - apply frame_then_contract; apply IH.
  - apply frame_const_contract.
Qed.
Definition frame_motive fuel T P := frame_with_local pol T (frame_validate fuel P).
Lemma frame_motive_contract : forall fuel T P,
  frame_contract (frame_motive fuel T P) (fun L _ => valid sig (T::rev L) P).
Proof.
  intros fuel T P. unfold frame_motive. eapply frame_contract_ext.
  - apply frame_with_local_contract, frame_validate_contract.
  - intros L H. rewrite rev_app_distr. exact (fun E => E).
Qed.
Fixpoint frame_facts (fuel : nat) (rec : prop -> evid certificate -> frame_action) fs : frame_action :=
  match fs with
  | [] => frame_const true
  | (P,e)::rest => frame_validate fuel P ;; frame_const (is_eq P) ;; rec P e ;; frame_facts fuel rec rest
  end.
Lemma frame_facts_contract : forall fuel rec spec,
  (forall P e, frame_contract (rec P e) (fun L H => spec L H P e)) ->
  forall fs, frame_contract (frame_facts fuel rec fs) (fun L H =>
    execute_facts sig (spec L H) (rev L) fs).
Proof.
  intros fuel rec spec R fs. induction fs as [|[P e] fs IH]; cbn [frame_facts execute_facts].
  - apply frame_const_contract.
  - apply frame_then_contract; [apply frame_then_contract; [apply frame_then_contract; [apply frame_validate_contract|apply frame_const_contract]|apply R]|exact IH].
Qed.

(* Same rule projection as NativeControlExecution, but child calls operate on
   the live post-state of the preceding operation. In particular sibling
   checks see restored binder/hypothesis values, not the pre-call vector
   allocation epoch. Motive validation actually pushes and pops the binder. *)
Fixpoint frame_under (fuel : nat) (P : prop) (e : evid certificate) {struct fuel} : frame_action :=
  match fuel with
  | O => frame_exhausted
  | S k =>
    let rec := frame_under k in
    match e with
    | ERefl => match P with PEq _ a b =>
        frame_option (normal a) (fun x => frame_option (normal b) (fun y => frame_const (term_eqb x y)))
        | _ => frame_const false end
    | EAllI T e1 => match P with PAll T' Q => frame_const (ty_eqb T T') ;; frame_with_local pol T' (rec Q e1)
        | _ => frame_const false end
    | EAllE Q e1 t => match Q with PAll T B =>
        frame_validate k Q ;; rec Q e1 ;; frame_type t T ;;
        frame_option (checked_pinst m t 0 B) (fun R => frame_const (prop_eqb R P))
        | _ => frame_const false end
    | EHyp i => frame_hypothesis m i P
    | EImpI A e1 => match P with PImp A' B => frame_const (prop_eqb A A') ;;
        frame_with_assumption pol A' (rec B e1) | _ => frame_const false end
    | EImpE Q e1 e2 => match Q with PImp A B =>
        frame_validate k Q ;; rec Q e1 ;; rec A e2 ;; frame_const (prop_eqb B P) | _ => frame_const false end
    | EEqE T a b M e1 e2 => frame_validate k (PEq T a b) ;; rec (PEq T a b) e1 ;; frame_motive k T M ;;
        frame_option (checked_pinst m b 0 M) (fun R => rec R e2) ;;
        frame_option (checked_pinst m a 0 M) (fun R => frame_const (prop_eqb R P))
    | ECond T c t f M e1 e2 => match T with TInt w s =>
        let selected := Prim OSelect w s [c;t;f] in
        frame_type selected T ;; frame_motive k T M ;;
        frame_option (checked_pinst m selected 0 M) (fun R => frame_const (prop_eqb R P)) ;;
        frame_option (checked_pinst m t 0 M) (fun R => rec (PImp (pred c true) R) e1) ;;
        frame_option (checked_pinst m f 0 M) (fun R => rec (PImp (pred c false) R) e2)
        | _ => frame_const false end
    | ELin fs cert => frame_const (is_eq_or_false P) ;; frame_const (length fs <=? max_facts) ;;
        frame_facts k rec fs ;; frame_guard (fun L _ => arith_accept (rev L) (map fst fs) P cert)
    | EAndI e1 e2 => match P with PAnd A B => rec A e1 ;; rec B e2 | _ => frame_const false end
    | EAndE Q e1 side => match Q with PAnd A B => frame_validate k Q ;; rec Q e1 ;;
        frame_const (prop_eqb (if side then B else A) P) | _ => frame_const false end
    | EOrI e1 side => match P with POr A B => rec (if side then B else A) e1 | _ => frame_const false end
    | EOrE Q e0 e1 e2 => match Q with POr A B =>
        frame_validate k Q ;; rec Q e0 ;; rec (PImp A P) e1 ;; rec (PImp B P) e2 | _ => frame_const false end
    | EFalseE e1 => rec PFalse e1
    | EInd T e1 e2 => match P with PAll (TInt w false) B =>
        frame_const (ty_eqb T (TInt w false)) ;;
        frame_option (checked_ind_base m w B) (fun R => rec R e1) ;;
        frame_option (checked_ind_step m w B) (fun R => rec R e2) | _ => frame_const false end
    | EExI T t B e1 => frame_validate k (PEx T B) ;; frame_const (prop_eqb (PEx T B) P) ;; frame_type t T ;;
        frame_option (checked_pinst m t 0 B) (fun R => rec R e1)
    | EExE Q e1 e2 => match Q with PEx T B => frame_validate k Q ;; rec Q e1 ;;
        frame_option (checked_pshift m 1 0 P) (fun R => rec (PAll T (PImp B R)) e2)
        | _ => frame_const false end
    | EFloat row ts => frame_option (float_row row ts) (fun R => frame_const (prop_eqb R P))
    | EInt row ts => frame_option (int_row row ts) (fun R => frame_const (prop_eqb R P))
    end
  end.

(* Use only compositional contracts; no assumption about recursive success
   except the structurally smaller fuel's induction hypothesis. *)
Local Ltac solve_frame IH := repeat first
  [ apply frame_then_contract | apply frame_option_contract; intro
  | apply frame_with_local_contract | apply frame_with_assumption_contract
  | apply frame_motive_contract | apply frame_validate_contract | apply frame_facts_contract; intros
  | apply frame_hypothesis_contract | apply frame_const_contract
  | apply frame_type_contract | apply frame_guard_contract | apply frame_exhausted_contract | apply IH ].
Theorem frame_under_contract : forall fuel P e,
  frame_contract (frame_under fuel P e) (fun L H => execute_under sig normal arith_accept m max_facts fuel L H P e).
Proof.
  induction fuel as [|k IH]; intros P e; [apply frame_exhausted_contract|].
  destruct e as [|T e1|Q e1 t|i|A e1|Q e1 e2|T a b M e1 e2|T c t f M e1 e2|fs cert|
                 e1 e2|Q e1 side|e1 side|Q e0 e1 e2|e1|T e1 e2|T t B e1|Q e1 e2|row ts|row ts];
    cbn [frame_under execute_under].
  - destruct P; solve_frame IH.
  - destruct P; solve_frame IH.
  - destruct Q; solve_frame IH.
  - solve_frame IH.
  - destruct P; solve_frame IH.
  - destruct Q; solve_frame IH.
  - solve_frame IH.
  - destruct T; solve_frame IH.
  - solve_frame IH.
  - destruct P; solve_frame IH.
  - destruct Q; solve_frame IH.
  - destruct P; solve_frame IH.
  - destruct Q; solve_frame IH.
  - solve_frame IH.
  - destruct P as [U a b|U Q|U Q|A B|A B|A B|]; try (solve [solve_frame IH]).
    destruct U as [w s|id obs|U n|F]; try (solve [solve_frame IH]). destruct s; solve_frame IH.
  - solve_frame IH.
  - destruct Q; solve_frame IH.
  - solve_frame IH.
  - solve_frame IH.
Qed.
Definition frame_public fuel P e : option (outcome checker_stacks bool) :=
  (frame_validate fuel P ;; frame_under fuel P e) empty_frames.
Theorem frame_public_refines : forall fuel P e after,
  frame_public fuel P e = Some (Returned after true) ->
  execute_public sig normal arith_accept m max_facts fuel P e = true /\
  frames_wf after /\ local_values after = [] /\ assumption_values after = [].
Proof.
  intros fuel P e after E.
  assert (C : frame_contract (frame_validate fuel P ;; frame_under fuel P e)
    (fun L H => valid sig (rev L) P && execute_under sig normal arith_accept m max_facts fuel L H P e)).
  { apply frame_then_contract; [apply frame_validate_contract|apply frame_under_contract]. }
  destruct (C _ _ _ empty_frames_wf E) as [W [[L H] OK]].
  split; [exact (OK eq_refl)|]. split; [exact W|]. split; symmetry; assumption.
Qed.
End FrameExecution.

(* Instantiate the existing concrete normalizer/Builder/certificate contracts.
   The only extra effectful parameters select allocation outcomes for pushes. *)
Definition framed_kernel (C : context) depth degree limit l m facts pol fuel P e :=
  frame_public (c_sig C) depth
    (normalize_public (c_sig C) (c_body C) (extended_integer_leaf depth degree limit) extended_float_leaf limit depth)
    (transported_arithmetic (boolean_builder C degree limit l)) m facts pol fuel P e.
Theorem framed_kernel_refines : forall C depth degree limit l m facts pol fuel P e after,
  (0 <= limit <= uint64_max)%Z -> framed_kernel C depth degree limit l m facts pol fuel P e = Some (Returned after true) ->
  kernel_check_at C (S depth) l check_certificate P e = true /\ frames_wf after /\
  local_values after = [] /\ assumption_values after = [].
Proof.
  intros C depth degree limit l m facts pol fuel P e after L E. unfold framed_kernel in E.
  apply frame_public_refines in E as [R Rest]. split; [|exact Rest].
  eapply boolean_kernel_refines; [exact L|exact R].
Qed.
Theorem framed_kernel_sound : forall (C : context) (M : model C) depth degree limit l m facts pol fuel P e after,
  (0 <= limit <= uint64_max)%Z -> framed_kernel C depth degree limit l m facts pol fuel P e = Some (Returned after true) ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M depth degree limit l m facts pol fuel P e after L E.
  unfold framed_kernel in E. apply frame_public_refines in E as [R Rest]. eapply boolean_kernel_sound; eauto.
Qed.

(* A successful push followed by a normal child return has a nonempty
   vector to pop, independent of the child's capacity or allocation history. *)
Lemma vector_pop_snoc_total : forall A (v : vector_state A) xs x,
  vector_values v = xs ++ [x] -> exists w, vector_pop v = Returned w tt.
Proof.
  intros A v xs x E. unfold vector_values in E. unfold vector_pop.
  destruct (vector_entries v) as [|entry rest] eqn:V.
  - simpl in E. destruct xs; discriminate.
  - eexists; reflexivity.
Qed.
Theorem local_scope_pop_total : forall pol T body p s next after b,
  frames_wf s -> frame_contract body p ->
  vector_push T (local_capacity pol (frame_locals s)) (local_failure pol (frame_locals s)) (frame_locals s) = Returned next tt ->
  body (mkStacks next (frame_assumptions s)) = Some (Returned after b) ->
  exists last, frame_with_local pol T body s = Some (Returned last b) /\ same_frames s last /\ frames_wf last.
Proof.
  intros pol T body p s next after b W C Push Body.
  assert (Wnext : frames_wf (mkStacks next (frame_assumptions s))).
  { destruct W as [WL WH]. split; cbn [frame_locals frame_assumptions]; [eapply vector_push_wf; eauto|exact WH]. }
  destruct (C _ _ _ Wnext Body) as [_ [[LV HV] R]].
  unfold local_values in LV. cbn [frame_locals] in LV.
  pose proof (vector_push_values _ _ _ _ _ _ Push) as V.
  assert (E : vector_values (frame_locals after) = vector_values (frame_locals s) ++ [T]) by congruence.
  destruct (vector_pop_snoc_total _ _ _ _ E) as [last Pop].
  exists (mkStacks last (frame_assumptions after)).
  assert (Run : frame_with_local pol T body s = Some (Returned (mkStacks last (frame_assumptions after)) b)).
  { unfold frame_with_local. rewrite Push,Body,Pop. reflexivity. }
  split; [exact Run|].
  destruct (frame_with_local_contract pol T body p C _ _ _ W Run) as [Wlast [Rlast _]]. auto.
Qed.
Theorem assumption_scope_pop_total : forall pol A body p s next after b,
  frames_wf s -> frame_contract body p ->
  vector_push (A,vector_size (frame_locals s)) (assumption_capacity pol (frame_assumptions s))
    (assumption_failure pol (frame_assumptions s)) (frame_assumptions s) = Returned next tt ->
  body (mkStacks (frame_locals s) next) = Some (Returned after b) ->
  exists last, frame_with_assumption pol A body s = Some (Returned last b) /\ same_frames s last /\ frames_wf last.
Proof.
  intros pol A body p s next after b W C Push Body.
  assert (Wnext : frames_wf (mkStacks (frame_locals s) next)).
  { destruct W as [WL WH]. split; cbn [frame_locals frame_assumptions]; [exact WL|eapply vector_push_wf; eauto]. }
  destruct (C _ _ _ Wnext Body) as [_ [[LV HV] R]].
  unfold assumption_values in HV. cbn [frame_assumptions] in HV.
  pose proof (vector_push_values _ _ _ _ _ _ Push) as V.
  assert (E : vector_values (frame_assumptions after) = vector_values (frame_assumptions s) ++ [(A,vector_size (frame_locals s))]) by congruence.
  destruct (vector_pop_snoc_total _ _ _ _ E) as [last Pop].
  exists (mkStacks (frame_locals after) last).
  assert (Run : frame_with_assumption pol A body s = Some (Returned (mkStacks (frame_locals after) last) b)).
  { unfold frame_with_assumption. rewrite Push,Body,Pop. reflexivity. }
  split; [exact Run|].
  destruct (frame_with_assumption_contract pol A body p C _ _ _ W Run) as [Wlast [Rlast _]]. auto.
Qed.
Theorem frame_public_restores_on_normal_return : forall sig typing_depth normal arith m facts pol fuel P e after b,
  frame_public sig typing_depth normal arith m facts pol fuel P e = Some (Returned after b) ->
  frames_wf after /\ local_values after = [] /\ assumption_values after = [].
Proof.
  intros sig typing_depth normal arith m facts pol fuel P e after b E.
  assert (C : frame_contract (frame_then (frame_validate sig typing_depth pol fuel P) (frame_under sig typing_depth normal arith m facts pol fuel P e))
    (fun L H => valid sig (rev L) P && execute_under sig normal arith m facts fuel L H P e)).
  { apply frame_then_contract; [apply frame_validate_contract|apply frame_under_contract]. }
  destruct (C _ _ _ empty_frames_wf E) as [W [[L H] _]].
  split; [exact W|]. split; symmetry; assumption.
Qed.

(* Native public check rejects the maximal uint32_t depth before recursion.
   The model's root consumes one fuel unit; child depth increments consume
   one each. This bounds proof descent only, not the C++ validator's cost. *)
Definition framed_kernel_at_depth (C : context) depth degree limit l m facts pol P e :=
  if (Z.of_nat depth <? uint32_max)%Z then framed_kernel C depth degree limit l m facts pol (S depth) P e
  else Some (Returned empty_frames false).
Theorem framed_kernel_at_depth_refines : forall C depth degree limit l m facts pol P e after,
  (0 <= limit <= uint64_max)%Z -> framed_kernel_at_depth C depth degree limit l m facts pol P e = Some (Returned after true) ->
  (Z.of_nat depth < uint32_max)%Z /\ kernel_check_at C (S depth) l check_certificate P e = true.
Proof.
  intros C depth degree limit l m facts pol P e after L E. unfold framed_kernel_at_depth in E.
  destruct (Z.of_nat depth <? uint32_max)%Z eqn:B; [|discriminate]. split.
  - now apply Z.ltb_lt in B.
  - exact (proj1 (framed_kernel_refines C depth degree limit l m facts pol (S depth) P e after L E)).
Qed.

(* Regressions: outer hypothesis lifted through a fresh binder, sibling
   isolation after normal return, and separate allocation/fuel outcomes. *)
Definition frame_i8 := TInt 8 true.
Definition frame_atom i := PEq frame_i8 (Var i) (Var i).
Definition lifted_frame_goal := PAll frame_i8 (PImp (frame_atom 0)
  (PAll frame_i8 (PAnd (frame_atom 1) (frame_atom 0)))).
Definition lifted_frame_proof : evid certificate := EAllI frame_i8 (EImpI (frame_atom 0)
  (EAllI frame_i8 (EAndI (EHyp 0) ERefl))).
Definition sibling_frame_goal := PAll frame_i8 (PAnd (PImp (frame_atom 0) (frame_atom 0)) (frame_atom 0)).
Definition sibling_frame_proof : evid certificate := EAllI frame_i8 (EAndI (EImpI (frame_atom 0) (EHyp 0)) ERefl).
Definition leaked_frame_proof : evid certificate := EAllI frame_i8 (EAndI (EImpI (frame_atom 0) (EHyp 0)) (EHyp 0)).
Definition frame_test_run pol fuel P e := frame_public (fun _ => None) 8 (fun t => Some t)
  (fun _ _ _ _ => false) 32 8 pol fuel P e.
Definition frame_test_summary (r : option (outcome checker_stacks bool)) :=
  match r with Some (Returned s b) => Some (b,vector_size (frame_locals s),vector_size (frame_assumptions s),
    vector_next_stamp (frame_locals s),vector_next_stamp (frame_assumptions s)) | _ => None end.
Example lifted_hypothesis_restores_both_stacks :
  frame_test_summary (frame_test_run exact_growth 8 lifted_frame_goal lifted_frame_proof) = Some (true,0,0,4,1).
Proof. vm_compute. reflexivity. Qed.
Example sibling_scope_accepts_reflexivity :
  frame_test_summary (frame_test_run exact_growth 8 sibling_frame_goal sibling_frame_proof) = Some (true,0,0,2,1).
Proof. vm_compute. reflexivity. Qed.
Example sibling_hypothesis_leak_refused_and_restored :
  frame_test_summary (frame_test_run exact_growth 8 sibling_frame_goal leaked_frame_proof) = Some (false,0,0,2,1).
Proof. vm_compute. reflexivity. Qed.
Definition refuse_local_allocation := mkPolicy (fun v => S (vector_size v)) (fun _ => Some AllocationFailure)
  (fun v => S (vector_size v)) (fun _ => None).
Example binder_allocation_failure_distinct :
  frame_test_run refuse_local_allocation 8 lifted_frame_goal lifted_frame_proof = Some (Raised empty_frames AllocationFailure).
Proof. vm_compute. reflexivity. Qed.
Example proof_fuel_exhaustion_distinct :
  frame_test_run exact_growth 0 lifted_frame_goal lifted_frame_proof = None.
Proof. vm_compute. reflexivity. Qed.

(* The clear immediately after public goal validation is a physical no-op in
   the vector model: the validated goal has already restored the empty locals
   vector, without resetting its capacity, epoch or next stamp. *)
Lemma empty_vector_clear_exact : forall A (v : vector_state A),
  vector_values v = [] -> vector_clear v = Returned v tt.
Proof.
  intros A [id epoch cap stamp entries] E. unfold vector_values in E.
  destruct entries; [reflexivity|discriminate].
Qed.
Theorem public_validation_clear_exact : forall sig typing_depth pol fuel P after,
  frame_validate sig typing_depth pol fuel P empty_frames = Some (Returned after true) ->
  vector_clear (frame_locals after) = Returned (frame_locals after) tt.
Proof.
  intros sig typing_depth pol fuel P after E.
  destruct (frame_validate_contract sig typing_depth pol fuel P _ _ _ empty_frames_wf E) as [_ [[L H] _]].
  apply empty_vector_clear_exact. symmetry. exact L.
Qed.

Definition wrong_lift_frame_proof : evid certificate := EAllI frame_i8 (EImpI (frame_atom 0)
  (EAllI frame_i8 (EAndI (EHyp 0) (EHyp 0)))).
Example wrong_lift_refused_and_restored :
  frame_test_summary (frame_test_run exact_growth 8 lifted_frame_goal wrong_lift_frame_proof) = Some (false,0,0,4,1).
Proof. vm_compute. reflexivity. Qed.
Definition frame_u16 := TInt 16 false.
Definition frame_other_literal := Lit 16 false 7%Z.
Definition frame_other_goal := PEq frame_u16 frame_other_literal frame_other_literal.
Definition frame_other_motive := PEq frame_u16 (Var 0) (Var 0).
Definition frame_transport_goal := PAll frame_i8 (PImp (frame_atom 0) (PAnd frame_other_goal (frame_atom 0))).
Definition frame_transport_proof : evid certificate := EAllI frame_i8 (EImpI (frame_atom 0)
  (EAndI (EEqE frame_u16 frame_other_literal frame_other_literal frame_other_motive ERefl ERefl) (EHyp 0))).
Example temporary_motive_binder_restored :
  frame_test_summary (frame_test_run exact_growth 8 frame_transport_goal frame_transport_proof) = Some (true,0,0,3,1).
Proof. vm_compute. reflexivity. Qed.
Example existential_validation_restores_binder :
  frame_test_summary (frame_test_run exact_growth 8 (PEx frame_i8 (frame_atom 0))
    (EExI frame_i8 (Lit 8 true 0%Z) (frame_atom 0) ERefl)) = Some (true,0,0,2,0).
Proof. vm_compute. reflexivity. Qed.

Definition frame_nested_term := Prim AddWrap 8 true [Lit 8 true 1%Z; Lit 8 true 2%Z].
Definition frame_nested_goal := PEq frame_i8 frame_nested_term frame_nested_term.
Example frame_rejects_term_depth_independent_of_proof_fuel :
  frame_test_summary (frame_public (fun _ => None) 0 (fun t => Some t)
    (fun _ _ _ _ => false) 32 8 exact_growth 8 frame_nested_goal ERefl) = Some (false,0,0,0,0).
Proof. vm_compute. reflexivity. Qed.
Example frame_accepts_term_at_exact_depth :
  frame_test_summary (frame_public (fun _ => None) 1 (fun t => Some t)
    (fun _ _ _ _ => false) 32 8 exact_growth 8 frame_nested_goal ERefl) = Some (true,0,0,0,0).
Proof. vm_compute. reflexivity. Qed.
