(* Reachability is needed only at the start of a sequence. Follow
   actual host exits, including the return from a loan and the death
   of its automatic object, across intervening caller operations. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine
  NativeCxxPlatform NativeCxxTokens NativeCxxLogic NativeKernelObjects NativeKernelEncoding
  NativeKernelProgram KernelEntry NativeObligations NativeKernelCapabilityMembers
  NativeKernelReachedTokens NativeKernelCallPoints NativeKernelLent NativeKernelLentDefine
  NativeKernelLentCallers NativeKernelLentCheck NativeSourceOctets
  NativeUnrTarget NativeUnrMachine NativeUnrRun NativeUnrHost NativeUnrContextBoundary NativeUnrInPlaceHost
  NativeUnrLocation NativeUnrRevisionHistory NativeUnrMemberHistory NativeUnrLentPublication
  NativeUnrPublicationHistory NativeUnrRepeatedPublication NativeUnrObservedPublication
  NativeUnrNestedHistory NativeUnrStaleAcceptance.
From CppL Require NativeUnrClosed NativeUnrCalls NativeUnrInPlace NativeUnrInPlaceCalls NativeKernelTokens ContextAdmission NativeUnrContextPlace.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition observed i es o :=
  exists s u, start source_host source_octets (symbol i) s /\
    observe_arguments source_host s = Some i /\
    NativeUnrTarget.path source_host s es u /\ observe_exit source_host u = Some o.

(* Invert a whole path without choosing new operand orders. *)
Lemma observed_steps : forall i es o, observed i es o ->
  owed i /\ exists fs, es = Action Control :: fs /\
    runs (NativeUnrTarget.environment i) kernel_enter kernel_open
      (launched i (symbol i)) fs (Stopped o).
Proof.
  intros i es o (s & u & Start & Args & Walk & Exit).
  destruct (NativeUnrClosed.beginnings _ _ Start) as (j & sigma & -> & _ & O & _).
  change (Some j = Some i) in Args. injection Args as ->.
  split; [exact O|]. inversion Walk as [|w t z e fs Move Tail]; subst; [discriminate Exit|].
  destruct Move as [-> ->]. exists fs. split; [reflexivity|].
  rewrite <- NativeUnrCalls.same_entered, <- NativeUnrCalls.same_opened.
  clear Walk. revert Tail. generalize 0%nat, (launched i (symbol i)).
  induction fs as [|a fs IH]; intros n x Tail.
  - inversion Tail; subst. destruct x; try discriminate Exit. injection Exit as ->. constructor.
  - inversion Tail as [|w t z e rest Move More]; subst.
    destruct Move as (y & Step & ->). eapply Next; [exact Step|exact (IH _ _ More)].
Qed.

Definition back x g f (o : outcome state rv) :=
  let s := store_before x in let p := reached_by x g in let v := under f (context_before x) in
  if is_lent p v then
    let K := stack kernel_beyond s p f v [] in
    match o with
    | Returned t r => Running (NativeUnrContextBoundary.finish kernel_beyond s p f v Return r) K t
    | Raised t e => Unwound e K t
    | _ => Stopped o
    end
  else Stopped o.

Lemma back_ends : forall x g f o out, returns_to x g f o out ->
  comes (host x) kernel_enter kernel_open (back x g f o) (Stopped out).
Proof.
  intros x g f o out [Same Resume]. unfold back. cbn zeta in *.
  destruct (is_lent (reached_by x g) (under f (context_before x))).
  - specialize (Resume kernel_enter kernel_open Return []).
    destruct o, out; try contradiction Same;
      (eapply comes_trans; [exact Resume|eapply comes_one; reflexivity]).
  - subst out. apply Arrived. exact I.
Qed.

(* The state to be used in the next call is the one reached by
   running the caller continuation. It is not a chosen post-state. *)
Definition through_caller x g f es o t :=
  (is_loan x g f -> lendable x g f) /\ f <> F_revision /\
  observed (Define (receiver x g f)) es o /\
  exists fs out, runs (host x) kernel_enter kernel_open (back x g f o) fs (Stopped out) /\ ends_on out t.

Definition in_place x g f es o t :=
  lendable x g f /\ f <> F_revision /\
  exists N,
    assign false (memory (store_before x)) (reached_by x g) (context_before x) = Some N /\
    observed (Define (NativeUnrInPlace.in_cell x g f N)) es o /\
    ends_on (NativeUnrInPlace.resume kernel_beyond (memory (store_before x)) (reached_by x g) f o) t.

Definition invoked x g f es o t :=
  through_caller x g f es o t \/ in_place x g f es o t.

Theorem invoked_history : forall x g f es o t,
  reached (store_before x) -> invoked x g f es o t ->
  revision_exit x g t /\
  (forall u, o = Returned u success -> issued kernel_beyond x g f t /\ publication_history x g t).
Proof.
  intros x g f es o t R [Call|(Ready & Name & N & A & (s & u & Start & Args & Walk & Exit) & End)].
  2: { destruct (observed_in_cell _ _ _ _ _ _ _ _ Ready A Start Args Walk Exit)
         as (_ & _ & v & At & _ & Done).
       assert (v = t).
       { destruct (NativeUnrInPlace.resume _ _ _ _ o); try contradiction; exact (eq_trans (eq_sym At) End). }
       subst v. destruct (Done R) as [History Kept].
       split; [exact History|]. intros inner Eq. exact (Kept inner Eq Name). }
  destruct Call as (Ready & Name & (s & u & Start & Args & Walk & Exit) & fs & out & Continue & End).
  destruct (source_definition _ _ _ _ _ _ _ Start Args Walk Exit R Ready Name)
    as (reply & v & Back & At & _ & History & _ & Done).
  destruct (leads_ends _ _ _ _ _ _ (back_ends _ _ _ _ _ Back) _ _ Continue) as [-> _].
  assert (v = t) by (destruct reply; try contradiction; exact (eq_trans (eq_sym At) End)).
  subst v. split; [exact History|]. intros inner Eq. exact (proj2 (Done inner Eq)).
Qed.

(* No fresh Context is needed to preserve reachability through a
   check. Instantiate the publication invariant at the first unused
   token, which is absent throughout the initial store. *)
Lemma checks_preserve : forall s seen u,
  reached s -> checked_since s seen u -> reached u /\ next s <= next u.
Proof.
  intros s seen u R Hist.
  assert (Empty : linked [] (next s) [] (memory s)).
  { intros a obj L. pose proof (reached_below _ R _ _ L) as B. split.
    - intros q h ds Read. exfalso. apply (Nat.lt_irrefl (next s)).
      refine (context_bound _ _ _ _ (under_path_get _ _ _ _ Read _)).
      intros k. rewrite <- NativeKernelTokens.carries_same. apply B.
    - intros v Claim. apply claim_shape in Claim. rewrite Claim in B.
      exfalso. apply (Nat.lt_irrefl (next s)). apply B. cbn [acceptance_object carries].
      rewrite Nat.eqb_refl, Bool.orb_true_r. reflexivity. }
  pose proof (subsequent_checks s [] (next s) ContextAdmission.admitted_none R Empty) as Kept.
  split; [exact (proj1 (Kept _ _ Hist))|].
  induction Hist as [|seen t u Earlier Le Actions|
    seen t a g x keep Earlier Le L|seen t a g x M E n failure keep Earlier Le L Move d Run Later Save|
    seen c es o t u Earlier Le Run End Keep].
  - reflexivity.
  - exact (Nat.le_trans _ _ _ Le (proj1 (proj2 (members_preserve _ _ (proj1 (Kept _ _ Earlier)) Actions)))).
  - eapply Nat.le_trans; [exact Le|]. destruct keep; cbn [after_return born next]; lia.
  - eapply Nat.le_trans; [exact Le|]. destruct keep; cbn [after_copy born next]; lia.
  - pose proof (proj2 (proj1 (checked_result _ _ _ _ Run End))) as Lt.
    eapply Nat.le_trans; [exact (Nat.le_trans _ _ _ Le Lt)|].
    destruct Keep as [->|(w & p & h & _ & -> & _)]; [reflexivity|apply Nat.le_succ_diag_r].
Qed.

(* The caller can construct values with no tokens, or reuse tokens
   from its objects. No clock bound is asked for those values. *)
Definition from_objects s v :=
  forall k, carries k v = true -> exists a c, lookup a (memory s) = Some c /\ carries k (contents c) = true.

Lemma objects_pass : forall s v, reached s -> from_objects s v -> passes_below (next s) (RVal v).
Proof.
  intros s v R Have k C. destruct (Have _ C) as (a & c & L & Used).
  exact (reached_below _ R _ _ L k Used).
Qed.

Inductive follows (s : state) : state -> Prop :=
| Here : follows s s
| Keep t v : follows s t -> from_objects t v -> follows s (born v t)
| WriteAt t b p v M : follows s t -> from_objects t v ->
    assign b (memory t) p v = Some M -> follows s (State M (next t))
| Reserve t inputs n : follows s t ->
    (forall m, n <= m <-> next t <= m /\ values_under m inputs) ->
    follows s (State (memory t) n)
| Calls i es o t : follows s (store_at i) -> observed i es o -> ends_on o t -> follows s t
| DefineAt x g f es o t : follows s (store_before x) -> invoked x g f es o t -> follows s t
| Checks t seen u : follows s t -> checked_since t seen u -> follows s u
| Called E N global layout T functions outside m i args d t o u :
    follows s t -> token_free N global layout ->
    (outside = kernel_at E \/ (exists beyond, outside = lent_kernel beyond E) \/
      outside = NativeUnrInPlaceCalls.dispatch E) ->
    (reached t -> Forall (passes_below (next t)) args) ->
    caller_at E N global layout T functions outside m i args d t = Some o -> ends_on o u ->
    follows s u.

Lemma Program : forall s E N global layout T functions outside m i args d t o u,
    follows s t -> token_free N global layout ->
    (outside = kernel_at E \/ (exists beyond, outside = lent_kernel beyond E) \/
      outside = NativeUnrInPlaceCalls.dispatch E) ->
    Forall (fun r => match r with RVal v => from_objects t v | _ => True end) args ->
    caller_at E N global layout T functions outside m i args d t = Some o -> ends_on o u ->
    follows s u.
Proof.
  intros s E N global layout T functions outside m i args d t o u Past Free Route Inputs Run End.
  eapply Called; [exact Past|exact Free|exact Route| |exact Run|exact End].
  intro Rt. rewrite Forall_forall in *. intros [v|p|p] InArg; try exact I.
  exact (objects_pass _ _ Rt (Inputs _ InArg)).
Qed.

Lemma follow_on : forall a s u, follows a s -> follows s u -> follows a u.
Proof.
  intros a s u Past Trace. induction Trace;
    [exact Past|eapply Keep|eapply WriteAt|eapply Reserve|eapply Calls|eapply DefineAt|
      eapply Checks|eapply Called]; eassumption.
Qed.

Theorem mixed_history : forall s t, reached s -> follows s t ->
  reached t /\ next s <= next t.
Proof.
  intros s t R Trace.
  induction Trace as [|t v _ [Rt Le] From|t b p v M _ [Rt Le] From Put|
    t vs n _ [Rt Le] Least|i es o t _ [Ri Le] (s0 & u & Start & Args & Path & Exit) End|
    x g f es o t _ [Rx Le] Call|t seen u _ [Rt Le] Actions|
    E N global layout T functions outside m i args d t o u _ [Rt Le] Free Route Inputs Run End].
  - exact (conj R (le_n _)).
  - exact (conj (reached_keep _ _ Rt (objects_pass _ _ Rt From)) (Nat.le_trans _ _ _ Le (Nat.le_succ_diag_r _))).
  - exact (conj (reached_assign _ _ _ _ _ Rt (objects_pass _ _ Rt From) Put) Le).
  - pose proof (proj1 (proj1 (Least n) (le_n n))) as Time.
    exact (conj (reached_later_counter _ _ Rt Time) (Nat.le_trans _ _ _ Le Time)).
  - pose proof (source_history i _ _ _ _ _ Start Args Path Exit End Ri) as Keep.
    destruct i; destruct Keep as [Rt Later]; split; try exact Rt;
      (eapply Nat.le_trans; [exact Le|first [exact Later|exact (proj1 Later)]]).
  - destruct (proj1 (invoked_history _ _ _ _ _ _ Rx Call)) as (Rt & Later & _).
    exact (conj Rt (Nat.le_trans _ _ _ Le Later)).
  - destruct (checks_preserve _ _ _ Rt Actions) as [Ru Later]. exact (conj Ru (Nat.le_trans _ _ _ Le Later)).
  - assert (Safe : forall k, keep_tokens (outside k)).
    { destruct Route as [->|[[beyond ->]| ->]];
        [apply kernel_keeps|apply lent_kernel_keeps|apply NativeUnrInPlaceCalls.dispatch_keeps]. }
    destruct (resumes _ _ _ _ _ _ _ (caller_keeps _ _ _ _ _ _ _ Free Safe m) Rt
      (proj1 (passed_under _ _) (Inputs Rt)) Run End) as [Ru Later].
    exact (conj Ru (Nat.le_trans _ _ _ Le Later)).
Qed.

(* In particular even a token in a since-retired object is smaller
   than the one the observed call issues. The caller need supply
   neither reachability nor a comparison of the two clocks. *)
Theorem fresh_after_calls : forall x g f es inner t,
  follows (State [] 0) (store_before x) -> invoked x g f es (Returned inner success) t ->
  reached t /\ (is_loan x g f -> NativeUnrContextPlace.committed kernel_beyond x g f t) /\
  exists d h token, let ds := context_definitions x ++ [d] in
    denoted x d /\
    fetch (memory t) (reached_by x g) = Some (under h (enc_context ds (Some token))) /\
    fresh_for_history (store_before x) t token /\
    (forall seen u, checked_since t seen u -> reached u /\ linked ds token seen (memory u)) /\
    forall old, follows (State [] 0) old -> follows old (store_before x) ->
      (forall p v k, fetch (memory old) p = Some v -> carries k v = true -> k < token) /\
      (forall p v r valid, fetch (memory old) p = Some (acceptance_object v r valid) -> refuses_match token r).
Proof.
  intros x g f es inner t Trace Call.
  pose proof (proj1 (mixed_history _ _ reached_start Trace)) as R.
  destruct (invoked_history _ _ _ _ _ _ R Call) as [[Rt _] Done].
  destruct (Done inner eq_refl) as [[Commit _] (d & h & token & D & Read & Fresh & Checks)].
  split; [exact Rt|]. split; [exact Commit|]. exists d, h, token.
  split; [exact D|]. split; [exact Read|]. split; [exact Fresh|]. split; [exact Checks|].
  intros old Prefix Between.
  pose proof (proj1 (mixed_history _ _ reached_start Prefix)) as Ro.
  pose proof (proj2 (mixed_history _ _ Ro Between)) as Le. split.
  - intros p v k F Carr.
    pose proof (fetch_under _ _ _ _ F (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ Ro))) as B.
    rewrite NativeKernelTokens.carries_same in Carr. specialize (B k Carr).
    exact (Nat.lt_le_trans _ _ _ B (Nat.le_trans _ _ _ Le (proj1 (proj1 Fresh)))).
  - intros p v r valid. exact (prior_acceptance_refused _ _ _ _ _ _ _ _ Fresh Ro Le).
Qed.
