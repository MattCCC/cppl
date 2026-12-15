(* C++L 1.2.0: a conservative, finite trust-closure calculus.

   All claims include the baseline C++ translation and runtime assumptions.
   Those are distinguished from optional unsafe blocks, imported contracts,
   asserted library models, and missing evidence.  A dependency graph can be
   cyclic or malformed: a bounded traversal reports that as an unavailable
   proof, rather than silently accepting it.  These are reporting semantics;
   source-to-report correspondence is an independent compiler obligation. *)
From Stdlib Require Import List Arith Bool Lia.
Import ListNotations.

Inductive origin : Type :=
| KernelProof
| SourceTranslation
| ErasureCheck
| NativeToolchain
| CxxRuntime
| UnsafeBoundary
| ImportedContract
| AssertedLibraryModel
| TrustedLaw
| UnprovenObligation
| MissingDependency
| CyclicDependency.

Inductive assurance : Type := Checked | Conditional | Rejected.

Definition origin_level (o : origin) : nat :=
  match o with
  | KernelProof | SourceTranslation | ErasureCheck
  | NativeToolchain | CxxRuntime => 0
  | UnsafeBoundary | ImportedContract | AssertedLibraryModel
  | TrustedLaw => 1
  | UnprovenObligation | MissingDependency | CyclicDependency => 2
  end.

Definition combine_level (left right : nat) : nat := Nat.max left right.

Fixpoint maximum_level (origins : list origin) : nat :=
  match origins with
  | [] => 0
  | head :: tail => combine_level (origin_level head) (maximum_level tail)
  end.

Definition classify (origins : list origin) : assurance :=
  match maximum_level origins with
  | 0 => Checked
  | 1 => Conditional
  | _ => Rejected
  end.

Record claim : Type := {
  claim_id : nat;
  claim_origins : list origin;
  claim_dependencies : list nat
}.

Fixpoint find_claim (index : nat) (claims : list claim) : option claim :=
  match claims with
  | [] => None
  | head :: tail =>
      if Nat.eqb (claim_id head) index then Some head
      else find_claim index tail
  end.

(* The visited list makes a cycle an explicit failure, even when the caller
   allocated more fuel than the number of claims.  The fuel is only a guard
   against malformed trees with repeated dependencies, not a way to accept a
   truncated closure. *)
Fixpoint trust_closure (fuel : nat) (claims : list claim)
    (visited : list nat) (index : nat) : list origin :=
  match fuel with
  | 0 => [UnprovenObligation]
  | S remaining =>
      if existsb (Nat.eqb index) visited then [CyclicDependency]
      else
        match find_claim index claims with
        | None => [MissingDependency]
        | Some current =>
            claim_origins current ++
            flat_map (trust_closure remaining claims (index :: visited))
                     (claim_dependencies current)
        end
  end.

Fixpoint unique_claim_ids (claims : list claim) : bool :=
  match claims with
  | [] => true
  | c :: rest => negb (existsb (Nat.eqb (claim_id c)) (map claim_id rest)) && unique_claim_ids rest
  end.

Definition classify_claim (claims : list claim) (index : nat) : assurance :=
  if unique_claim_ids claims then classify (trust_closure (S (length claims)) claims [] index)
  else Rejected.

Lemma duplicate_claim_rejected : forall claims index,
  unique_claim_ids claims = false -> classify_claim claims index = Rejected.
Proof. intros claims index H. unfold classify_claim. now rewrite H. Qed.

Lemma maximum_level_nonnegative : forall origins,
  0 <= maximum_level origins.
Proof. intros. lia. Qed.

Lemma maximum_level_cons_lower : forall head tail,
  origin_level head <= maximum_level (head :: tail).
Proof. intros; simpl. apply Nat.le_max_l. Qed.

Lemma maximum_level_cons_tail : forall head tail,
  maximum_level tail <= maximum_level (head :: tail).
Proof. intros; simpl. apply Nat.le_max_r. Qed.

Lemma maximum_level_in : forall origins o,
  In o origins -> origin_level o <= maximum_level origins.
Proof.
  induction origins as [|head tail IH]; intros o Included;
    [contradiction|].
  simpl in Included. destruct Included as [Here|There].
  - subst. apply maximum_level_cons_lower.
  - eapply Nat.le_trans; [eapply IH; exact There|].
    apply maximum_level_cons_tail.
Qed.

Lemma checked_has_only_baseline : forall origins o,
  classify origins = Checked -> In o origins -> origin_level o = 0.
Proof.
  intros origins o Classified Included.
  unfold classify in Classified.
  destruct (maximum_level origins) as [|rank] eqn:Level;
    [|destruct rank; discriminate].
  pose proof (maximum_level_in origins o Included).
  rewrite Level in H. lia.
Qed.

Lemma checked_has_no_unsafe : forall origins,
  classify origins = Checked -> ~ In UnsafeBoundary origins.
Proof.
  intros origins CheckedProof Unsafe.
  pose proof (checked_has_only_baseline origins UnsafeBoundary CheckedProof Unsafe).
  simpl in H. discriminate.
Qed.

Lemma checked_has_no_imported_contract : forall origins,
  classify origins = Checked -> ~ In ImportedContract origins.
Proof.
  intros origins CheckedProof Imported.
  pose proof (checked_has_only_baseline origins ImportedContract CheckedProof Imported).
  simpl in H. discriminate.
Qed.

Lemma checked_has_no_missing_evidence : forall origins,
  classify origins = Checked -> ~ In UnprovenObligation origins.
Proof.
  intros origins CheckedProof Missing.
  pose proof (checked_has_only_baseline origins UnprovenObligation CheckedProof Missing).
  simpl in H. discriminate.
Qed.

Lemma rejected_if_unproven : forall origins,
  In UnprovenObligation origins -> classify origins = Rejected.
Proof.
  intros origins Included.
  pose proof (maximum_level_in origins UnprovenObligation Included).
  simpl in H.
  unfold classify.
  destruct (maximum_level origins) as [|[|rank]]; try reflexivity; lia.
Qed.

Lemma rejected_if_unknown_dependency : forall origins,
  In MissingDependency origins -> classify origins = Rejected.
Proof.
  intros origins Included.
  pose proof (maximum_level_in origins MissingDependency Included).
  simpl in H.
  unfold classify.
  destruct (maximum_level origins) as [|[|rank]]; try reflexivity; lia.
Qed.

Theorem no_missing_claim_is_checked : forall claims index fuel visited,
  find_claim index claims = None ->
  (0 < fuel)%nat ->
  ~ In index visited ->
  classify (trust_closure fuel claims visited index) = Rejected.
Proof.
  intros claims index [|fuel] visited Missing Positive NotVisited; [lia|].
  simpl. destruct (existsb (Nat.eqb index) visited) eqn:Seen.
  - reflexivity.
  - rewrite Missing. reflexivity.
Qed.

Theorem cycles_are_never_checked : forall claims index fuel visited,
  In index visited ->
  classify (trust_closure fuel claims visited index) <> Checked.
Proof.
  intros claims index [|fuel] visited Seen; simpl.
  - discriminate.
  - assert (existsb (Nat.eqb index) visited = true) as SeenBool.
    { apply existsb_exists. exists index. split; [exact Seen|].
      apply Nat.eqb_refl. }
    rewrite SeenBool. discriminate.
Qed.

Theorem a_baseline_only_claim_is_checked : forall index,
  classify_claim [{| claim_id := index;
                     claim_origins := [KernelProof; SourceTranslation;
                                       ErasureCheck; NativeToolchain; CxxRuntime];
                     claim_dependencies := [] |}] index = Checked.
Proof.
  intro index.
  unfold classify_claim, classify.
  simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.
Lemma closure_includes_local_origins : forall fuel claims visited index c origin,
  find_claim index claims = Some c ->
  existsb (Nat.eqb index) visited = false ->
  In origin (claim_origins c) ->
  In origin (trust_closure (S fuel) claims visited index).
Proof.
  intros fuel claims visited index c o C Seen O.
  simpl. rewrite Seen, C. apply in_or_app. now left.
Qed.
Lemma closure_includes_dependency_origins : forall fuel claims visited index c child origin,
  find_claim index claims = Some c ->
  existsb (Nat.eqb index) visited = false ->
  In child (claim_dependencies c) ->
  In origin (trust_closure fuel claims (index :: visited) child) ->
  In origin (trust_closure (S fuel) claims visited index).
Proof.
  intros fuel claims visited index c child o C Seen Child O.
  simpl. rewrite Seen, C. apply in_or_app. right. apply in_flat_map.
  exists child. auto.
Qed.
Theorem checked_closure_dependency_baseline : forall fuel claims visited index c child origin,
  find_claim index claims = Some c ->
  existsb (Nat.eqb index) visited = false ->
  In child (claim_dependencies c) ->
  classify (trust_closure (S fuel) claims visited index) = Checked ->
  In origin (trust_closure fuel claims (index :: visited) child) ->
  origin_level origin = 0.
Proof.
  intros. eapply checked_has_only_baseline; [eassumption|].
  eapply closure_includes_dependency_origins; eauto.
Qed.
(* The closure propagates a refusal through each dependency, just as a checked
   local claim must not publish after a missing dependency. *)
Lemma rejected_origin_in_closure : forall fuel claims seen index c child o,
  find_claim index claims = Some c ->
  existsb (Nat.eqb index) seen = false ->
  In child (claim_dependencies c) ->
  In o (trust_closure fuel claims (index :: seen) child) ->
  2 <= origin_level o ->
  classify (trust_closure (S fuel) claims seen index) = Rejected.
Proof.
  intros fuel claims seen index c child o C S D O L.
  pose proof (closure_includes_dependency_origins fuel claims seen index c child o C S D O) as I.
  pose proof (maximum_level_in _ _ I) as M.
  unfold classify. destruct (maximum_level (trust_closure (Datatypes.S fuel) claims seen index)) as [|[|n]]; try reflexivity; lia.
Qed.

Theorem no_checked_dependency_with_unsafe : forall fuel claims seen index c child,
  find_claim index claims = Some c ->
  existsb (Nat.eqb index) seen = false ->
  In child (claim_dependencies c) ->
  In UnsafeBoundary (trust_closure fuel claims (index :: seen) child) ->
  classify (trust_closure (S fuel) claims seen index) <> Checked.
Proof.
  intros fuel claims seen index c child C S D U H.
  pose proof (checked_closure_dependency_baseline fuel claims seen index c child UnsafeBoundary C S D H U).
  discriminate.
Qed.
