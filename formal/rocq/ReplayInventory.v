(* Ordered claim-inventory acceptance over the existing replay checker.
   The expected list must originate independently of the supplied evidence.
   This theorem accounts for each listed claim, not every possible source
   obligation. No proof is taken from the inventory. *)
From Stdlib Require Import List String Bool Arith Lia ZArith.
From CppL Require Import Syntax Semantics Linear Checker Certificate EvidenceReplay ReplayExecution
  NativeAcceptance NativeLayoutInjectivity NativeBoxSource NativeRecursiveValue NativeTermIdentity.
Import ListNotations.
Local Open Scope list_scope.

(* Decide by the boolean comparison alone. A decision that carries a later one
   along a proved equality is stuck wherever that proof is opaque, so the
   inventory could be extracted but never evaluated in Rocq. *)
Definition inventory_decision {A : Type} (eqb : A -> A -> bool) (exact : forall x y, eqb x y = true <-> x=y)
    (x y : A) : {x=y}+{x<>y} :=
  match Bool.bool_dec (eqb x y) true with
  | left E => left (proj1 (exact x y) E)
  | right N => right (fun Same => N (proj2 (exact x y) Same)) end.
Fixpoint inventory_list_eqb {A : Type} (eqb : A -> A -> bool) (xs ys : list A) : bool :=
  match xs,ys with
  | [],[] => true
  | x::xs,y::ys => eqb x y && inventory_list_eqb eqb xs ys
  | _,_ => false end.
Lemma inventory_list_eqb_exact : forall A (eqb : A -> A -> bool), (forall x y, eqb x y = true <-> x=y) ->
  forall xs ys, inventory_list_eqb eqb xs ys = true <-> xs=ys.
Proof.
  intros A eqb H. induction xs as [|x xs IH]; intros [|y ys]; cbn [inventory_list_eqb]; split; intros E;
    try reflexivity; try discriminate.
  - apply andb_true_iff in E as [E F]. apply H in E. apply IH in F. congruence.
  - inversion E; subst. apply andb_true_iff. split; [now apply H|now apply IH].
Qed.
Definition inventory_prop_dec : forall x y : prop, {x=y}+{x<>y} := inventory_decision prop_eqb prop_eqb_exact.
Definition inventory_premise_eqb (x y : string * prop) : bool :=
  String.eqb (fst x) (fst y) && prop_eqb (snd x) (snd y).
Lemma inventory_premise_eqb_exact : forall x y, inventory_premise_eqb x y = true <-> x=y.
Proof.
  intros [a P] [b Q]. unfold inventory_premise_eqb. cbn [fst snd].
  rewrite andb_true_iff,String.eqb_eq,prop_eqb_exact. split; [intros [-> ->]; reflexivity|intros E; inversion E; auto].
Qed.
Definition inventory_premise_dec : forall x y : string * prop, {x=y}+{x<>y} :=
  inventory_decision inventory_premise_eqb inventory_premise_eqb_exact.
Definition inventory_assumption_eqb (x y : option string) : bool :=
  match x,y with
  | Some a,Some b => String.eqb a b
  | None,None => true
  | _,_ => false end.
Lemma inventory_assumption_eqb_exact : forall x y, inventory_assumption_eqb x y = true <-> x=y.
Proof.
  intros [a|] [b|]; cbn [inventory_assumption_eqb]; try rewrite String.eqb_eq; split; congruence.
Qed.
Inductive inventory_claim := InventoryClaim : string -> list (string * prop) -> prop -> option string -> inventory_claim.
Definition inventory_claim_eqb (x y : inventory_claim) : bool := match x,y with
  | InventoryClaim a ps P s,InventoryClaim b qs Q t =>
    String.eqb a b && inventory_list_eqb inventory_premise_eqb ps qs && prop_eqb P Q && inventory_assumption_eqb s t end.
Lemma inventory_claim_eqb_exact : forall x y, inventory_claim_eqb x y = true <-> x=y.
Proof.
  intros [a ps P s] [b qs Q t]. cbn [inventory_claim_eqb].
  rewrite !andb_true_iff,String.eqb_eq,prop_eqb_exact,inventory_assumption_eqb_exact,
    (inventory_list_eqb_exact _ _ inventory_premise_eqb_exact).
  split; [intros [[[-> ->] ->] ->]; reflexivity|intros E; inversion E; auto].
Qed.
Definition inventory_claim_dec : forall x y : inventory_claim, {x=y}+{x<>y} :=
  inventory_decision inventory_claim_eqb inventory_claim_eqb_exact.
Definition inventory_claims_dec : forall x y : list inventory_claim, {x=y}+{x<>y} :=
  inventory_decision _ (inventory_list_eqb_exact _ _ inventory_claim_eqb_exact).
Definition inventory_of_obligation (o : replay_obligation) : inventory_claim :=
  match o with ReplayObligation id premises goal evidence =>
    InventoryClaim id premises goal (match evidence with ReplayProof _ => None | ReplayAssumption name => Some name end) end.
Definition inventory_of_document (doc : replay_document) : list inventory_claim :=
  match doc with ReplayDocument _ _ _ os => map inventory_of_obligation os end.
Definition inventory_matches expected doc :=
  if inventory_claims_dec expected (inventory_of_document doc) then true else false.
Theorem inventory_matches_exact : forall expected doc,
  inventory_matches expected doc = true <-> expected = inventory_of_document doc.
Proof.
  intros. unfold inventory_matches. destruct (inventory_claims_dec expected (inventory_of_document doc));
    split; intros; try reflexivity; try assumption; try discriminate; contradiction.
Qed.
Definition inventory_expected_status (claim : inventory_claim) : option replay_status :=
  match claim with InventoryClaim _ premises _ trusted =>
    match trusted,premises with
    | Some _,[] => Some ReplayTrusted
    | Some _,_ => None
    | None,[] => Some ReplayProven
    | None,_ => Some ReplayRelative end end.
Definition inventory_status_eq_dec : forall x y : replay_status, {x=y}+{x<>y}.
Proof. decide equality. Defined.
Fixpoint inventory_verdicts_match expected actual : bool :=
  match expected, actual with
  | [], [] => true
  | x::xs, y::ys => match inventory_expected_status x with
      | Some status => if inventory_status_eq_dec status y then inventory_verdicts_match xs ys else false
      | None => false end
  | _, _ => false end.
Theorem inventory_verdicts_exact : forall expected actual,
  inventory_verdicts_match expected actual = true <->
    Forall2 (fun c r => inventory_expected_status c = Some r) expected actual.
Proof.
  induction expected as [|c cs IH]; intros [|r rs]; cbn [inventory_verdicts_match].
  - split; intros; [constructor|reflexivity].
  - split; [discriminate|intros E; inversion E].
  - split; [discriminate|intros E; inversion E].
  - split.
    + destruct (inventory_expected_status c) as [s|] eqn:C; [|discriminate].
      destruct (inventory_status_eq_dec s r) as [E|E]; [|discriminate]. subst s.
      intros H. constructor; [exact C|now apply IH].
    + intros H. inversion H as [|c' r' cs' rs' Head Tail]; subst.
      rewrite Head. destruct (inventory_status_eq_dec r r); [now apply IH|contradiction].
Qed.
(* Return no successful result when an expected claim is missing, an extra
   claim is present, the order or premise differs, or any result is rejected. *)
Definition replay_with_inventory expected doc : option (list replay_status) :=
  if inventory_matches expected doc then
    match replay_execution_run doc with
    | Some results => if inventory_verdicts_match expected results then Some results else None
    | None => None end
  else None.
Theorem replay_with_inventory_exact : forall expected doc results,
  replay_with_inventory expected doc = Some results <->
  expected = inventory_of_document doc /\ replay_execution_run doc = Some results /\
  Forall2 (fun c r => inventory_expected_status c = Some r) expected results.
Proof.
  intros expected doc results. unfold replay_with_inventory. split.
  - destruct (inventory_matches expected doc) eqn:M; [|discriminate].
    destruct (replay_execution_run doc) as [actual|] eqn:R; [|discriminate].
    destruct (inventory_verdicts_match expected actual) eqn:V; [|discriminate].
    intros E. inversion E; subst actual. split; [now apply inventory_matches_exact|].
    split; [reflexivity|now apply inventory_verdicts_exact].
  - intros [M [R V]]. apply inventory_matches_exact in M. apply inventory_verdicts_exact in V.
    now rewrite M,R,V.
Qed.
Theorem replay_with_inventory_complete : forall expected k c ds os results,
  replay_with_inventory expected (ReplayDocument k c ds os) = Some results ->
  List.length expected = List.length os /\ List.length results = List.length expected /\
  forall i o, nth_error os i = Some o -> nth_error expected i = Some (inventory_of_obligation o).
Proof.
  intros expected k c ds os results E. apply replay_with_inventory_exact in E as [M [R V]].
  cbn [inventory_of_document] in M. subst expected. rewrite !length_map.
  split; [reflexivity|]. split; [eapply replay_execution_run_length; eauto|].
  intros i o N. now rewrite nth_error_map,N.
Qed.
Theorem replay_with_inventory_valid : forall expected k c ds os C (M : model C) results,
  replay_execution_prepare k c ds = Some C ->
  replay_with_inventory expected (ReplayDocument k c ds os) = Some results ->
  Forall2 (replay_result_valid (m_carrier C M) (m_interp C M)) os results.
Proof.
  intros expected k c ds os C M results P E. apply replay_with_inventory_exact in E as [_ [R _]].
  eapply replay_execution_run_valid; eauto.
Qed.
Theorem inventory_no_rejected : forall expected results,
  inventory_verdicts_match expected results = true -> ~ In ReplayRejected results.
Proof.
  intros expected results E. apply inventory_verdicts_exact in E. induction E as [|x r xs rs H T IH].
  - simpl; tauto.
  - intros [R|R]; [|now apply IH]. subst r. destruct x as [id ps P [|]]; destruct ps; discriminate H.
Qed.
Theorem replay_with_inventory_no_rejected : forall expected doc results,
  replay_with_inventory expected doc = Some results -> ~ In ReplayRejected results.
Proof.
  intros expected doc results E. apply replay_with_inventory_exact in E as [_ [_ V]].
  apply inventory_no_rejected with (expected:=expected). now apply inventory_verdicts_exact.
Qed.
Theorem inventory_mismatch_refused : forall expected doc,
  expected <> inventory_of_document doc -> replay_with_inventory expected doc = None.
Proof.
  intros expected doc N. unfold replay_with_inventory.
  destruct (inventory_matches expected doc) eqn:M; [|reflexivity]. apply inventory_matches_exact in M. contradiction.
Qed.

(* The independently recorded sidecar also binds the ordered definitions and
   both version strings. Matching claims alone would not bind their meaning
   when a definition can unfold differently in the two documents. *)
Definition inventory_type_dec : forall x y : ty, {x=y}+{x<>y} := inventory_decision ty_eqb type_eqb_exact.
Definition inventory_term_dec : forall x y : term, {x=y}+{x<>y} := inventory_decision term_eqb term_eqb_exact.
Definition inventory_definition_eqb (x y : replay_definition) : bool := match x,y with
  | ReplayDefinition i ps T b,ReplayDefinition j qs U c =>
    Nat.eqb i j && inventory_list_eqb ty_eqb ps qs && ty_eqb T U && term_eqb b c end.
Lemma inventory_definition_eqb_exact : forall x y, inventory_definition_eqb x y = true <-> x=y.
Proof.
  intros [i ps T b] [j qs U c]. cbn [inventory_definition_eqb].
  rewrite !andb_true_iff,Nat.eqb_eq,type_eqb_exact,term_eqb_exact,(inventory_list_eqb_exact _ _ type_eqb_exact).
  split; [intros [[[-> ->] ->] ->]; reflexivity|intros E; inversion E; auto].
Qed.
Definition inventory_definition_dec : forall x y : replay_definition, {x=y}+{x<>y} :=
  inventory_decision inventory_definition_eqb inventory_definition_eqb_exact.
Definition inventory_context (doc : replay_document) :=
  match doc with ReplayDocument k c ds _ => ((k,c),ds) end.
Definition inventory_context_eqb (x y : (string * string) * list replay_definition) : bool :=
  String.eqb (fst (fst x)) (fst (fst y)) && String.eqb (snd (fst x)) (snd (fst y)) &&
  inventory_list_eqb inventory_definition_eqb (snd x) (snd y).
Lemma inventory_context_eqb_exact : forall x y, inventory_context_eqb x y = true <-> x=y.
Proof.
  intros [[k c] ds] [[k' c'] ds']. unfold inventory_context_eqb. cbn [fst snd].
  rewrite !andb_true_iff,!String.eqb_eq,(inventory_list_eqb_exact _ _ inventory_definition_eqb_exact).
  split; [intros [[-> ->] ->]; reflexivity|intros E; inversion E; auto].
Qed.
Definition inventory_context_dec : forall x y : ((string * string) * list replay_definition)%type, {x=y}+{x<>y} :=
  inventory_decision inventory_context_eqb inventory_context_eqb_exact.
Definition inventory_context_matches expected actual :=
  if inventory_context_dec (inventory_context expected) (inventory_context actual) then true else false.
Theorem inventory_context_matches_exact : forall expected actual,
  inventory_context_matches expected actual = true <-> inventory_context expected = inventory_context actual.
Proof.
  intros. unfold inventory_context_matches.
  destruct (inventory_context_dec (inventory_context expected) (inventory_context actual));
    split; intros; try assumption; try reflexivity; try discriminate; contradiction.
Qed.

(* This is the entry point extracted for anchored build replay. The first
   document is decoded from the separately recorded inventory, and its proof
   fields are only presence markers. Only actual evidence is ever checked. *)
Definition replay_bound_inventory expected actual : option (list replay_status) :=
  if inventory_context_matches expected actual then
    replay_with_inventory (inventory_of_document expected) actual
  else None.
Theorem replay_bound_inventory_exact : forall expected actual results,
  replay_bound_inventory expected actual = Some results <->
    inventory_context expected = inventory_context actual /\
    inventory_of_document expected = inventory_of_document actual /\
    replay_execution_run actual = Some results /\
    Forall2 (fun c r => inventory_expected_status c = Some r)
      (inventory_of_document expected) results.
Proof.
  intros expected actual results. unfold replay_bound_inventory.
  destruct (inventory_context_matches expected actual) eqn:C.
  - apply inventory_context_matches_exact in C. rewrite replay_with_inventory_exact.
    split; [intros H; exact (conj C H)|intros [_ H]; exact H].
  - split; [discriminate|]. intros [H _].
    apply inventory_context_matches_exact in H. congruence.
Qed.
Theorem replay_bound_inventory_context_refusal : forall expected actual,
  inventory_context expected <> inventory_context actual -> replay_bound_inventory expected actual = None.
Proof.
  intros expected actual N. unfold replay_bound_inventory.
  destruct (inventory_context_matches expected actual) eqn:C; [|reflexivity].
  apply inventory_context_matches_exact in C. contradiction.
Qed.
Theorem replay_bound_inventory_claim_refusal : forall expected actual,
  inventory_of_document expected <> inventory_of_document actual -> replay_bound_inventory expected actual = None.
Proof.
  intros expected actual N. unfold replay_bound_inventory.
  destruct (inventory_context_matches expected actual); [now apply inventory_mismatch_refused|reflexivity].
Qed.
Theorem replay_bound_inventory_valid : forall expected k c ds os C (M : model C) results,
  replay_execution_prepare k c ds = Some C ->
  replay_bound_inventory expected (ReplayDocument k c ds os) = Some results ->
  Forall2 (replay_result_valid (m_carrier C M) (m_interp C M)) os results.
Proof.
  intros expected k c ds os C M results P E. unfold replay_bound_inventory in E.
  destruct (inventory_context_matches expected (ReplayDocument k c ds os)); [|discriminate].
  eapply replay_with_inventory_valid; eauto.
Qed.
Theorem replay_bound_inventory_no_rejected : forall expected actual results,
  replay_bound_inventory expected actual = Some results -> ~ In ReplayRejected results.
Proof.
  intros expected actual results E. unfold replay_bound_inventory in E.
  destruct (inventory_context_matches expected actual); [|discriminate].
  eapply replay_with_inventory_no_rejected; eauto.
Qed.
Theorem replay_bound_inventory_length : forall expected actual results,
  replay_bound_inventory expected actual = Some results ->
  List.length (inventory_of_document expected) = List.length results.
Proof.
  intros expected actual results E. apply replay_bound_inventory_exact in E as [_ [_ [_ V]]].
  induction V; simpl; congruence.
Qed.

(* Position-wise acceptance in the actual replay entry point. The expected
   document is an independently retained inventory, not an evidence producer. *)
Lemma inventory_pair_lookup : forall (A B : Type) (R : A -> B -> Prop) xs ys,
  Forall2 R xs ys -> forall i x, nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ R x y.
Proof.
  intros A B R xs ys H. induction H as [|a b xs ys Head Tail IH];
    intros [|i] x X; simpl in X; try discriminate.
  - inversion X; subst. exists b. split; [reflexivity|assumption].
  - simpl. now apply IH in X.
Qed.

Theorem replay_bound_inventory_claim_sound :
  forall expected k c ds os C (M : model C) results i name ps P,
  replay_execution_prepare k c ds = Some C ->
  replay_bound_inventory expected (ReplayDocument k c ds os) = Some results ->
  nth_error (inventory_of_document expected) i = Some (InventoryClaim name ps P None) ->
  Forall (fun premise => holds (m_carrier C M) (m_interp C M) [] (snd premise)) ps ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros expected k c ds os C M results i name ps P Prep Bound Claim Premises.
  pose proof (replay_bound_inventory_valid expected k c ds os C M results Prep Bound) as Valid.
  apply replay_bound_inventory_exact in Bound as [_ [Same [_ Status]]].
  destruct (inventory_pair_lookup _ _ _ _ _ Status i _ Claim) as [r [R S]].
  rewrite Same in Claim. cbn [inventory_of_document] in Claim.
  rewrite nth_error_map in Claim.
  destruct (nth_error os i) as [ob|] eqn:O; simpl in Claim; try discriminate.
  destruct (inventory_pair_lookup _ _ _ _ _ Valid i _ O) as [r' [R' V]].
  rewrite R in R'. inversion R'; subst r'.
  destruct ob as [id qs Q payload]. destruct payload as [e|subject];
    cbn [inventory_of_obligation] in Claim; try discriminate.
  inversion Claim; subst id qs Q.
  destruct ps as [|p ps]; cbn [inventory_expected_status] in S;
    inversion S; subst r; cbn [replay_result_valid] in V.
  - exact (proj2 V).
  - exact ((proj2 (proj2 V)) Premises).
Qed.

(* Regression fixtures check the distinction between an obligation's proof
   presence marker and the proof it is actually discharged by. *)
Definition inventory_example_goal := PEq (TInt 8 true) (Lit 8 true 0%Z) (Lit 8 true 0%Z).
Definition inventory_example_claim := ReplayObligation "law"%string [] inventory_example_goal (ReplayProof ERefl).
Definition inventory_example_document := ReplayDocument replay_kernel_version core_version [] [inventory_example_claim].
Example inventory_example_context_mutation :
  replay_bound_inventory (ReplayDocument "wrong"%string core_version [] [inventory_example_claim])
    inventory_example_document = None.
Proof. reflexivity. Qed.
Example inventory_example_omission :
  replay_bound_inventory inventory_example_document (ReplayDocument replay_kernel_version core_version [] []) = None.
Proof. reflexivity. Qed.
Example inventory_example_trust_mutation :
  replay_bound_inventory inventory_example_document
    (ReplayDocument replay_kernel_version core_version []
      [ReplayObligation "law"%string [] inventory_example_goal (ReplayAssumption "law"%string)]) = None.
Proof. reflexivity. Qed.
(* Acceptance evaluates too, not only the three refusals above. *)
Example inventory_example_definition_accepted :
  replay_bound_inventory
    (ReplayDocument replay_kernel_version core_version [ReplayDefinition 0 [TInt 8 true] (TInt 8 true) (Var 0)]
      [inventory_example_claim])
    (ReplayDocument replay_kernel_version core_version [ReplayDefinition 0 [TInt 8 true] (TInt 8 true) (Var 0)]
      [inventory_example_claim]) = Some [ReplayProven].
Proof. lazy. reflexivity. Qed.
