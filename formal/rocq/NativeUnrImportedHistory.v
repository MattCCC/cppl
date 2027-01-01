(* Establish the caller clock before entering the host. An external
   caller can supply shared objects, including retired values held
   outside the heap. Reserve their identities without changing a cell,
   alias or field. A sufficient clock is left exactly as supplied. *)
From Stdlib Require Import List ZArith Arith Bool Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic NativeCxxTokens
  NativeKernelObjects NativeKernelEncoding NativeKernelProgram NativeKernelCapabilityMembers
  NativeKernelReachedTokens NativeKernelCallPoints NativeKernelLent NativeKernelLentDefine
  KernelEntry NativeObligations NativeUnrRevisionHistory NativeUnrPublicationHistory
  NativeUnrRepeatedPublication NativeUnrStaleAcceptance NativeUnrCallerHistory.
From CppL Require NativeKernelStackOwners NativeKernelTokens NativeUnrInPlace NativeUnrContextPlace.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Fixpoint limit (v : value) : nat :=
  let values := fix values vs := match vs with
    | [] => 0 | w :: rest => Nat.max (limit w) (values rest) end in
  let fields := fix fields fs := match fs with
    | [] => 0 | (_,w) :: rest => Nat.max (limit w) (fields rest) end in
  let rows := fix rows rs := match rs with
    | [] => 0 | (a,b) :: rest => Nat.max (Nat.max (limit a) (limit b)) (rows rest) end in
  match v with
  | VShared (Some k) => S k
  | VObj _ fs => fields fs
  | VVec _ xs | VInit xs => values xs
  | VOpt _ (Some w) | VExp _ _ _ w | VUnexpected w | VAlt _ w | VUniq (Some w) => limit w
  | VMap _ _ _ rs => rows rs
  | _ => 0
  end.

Lemma exact_limit : forall v n, limit v <= n <-> value_under n v.
Proof.
  fix IH 1. intros v n. destruct v as [| | |c fs|t xs|t [w|]|t e b w|w|i w|[w|]|[k|]|o t u rows| | | | | |xs| | |].
  all: try solve [split; [intros _ j H; discriminate|intros; apply Nat.le_0_l]].
  all: try exact (IH w n).
  - rewrite under_obj. induction fs as [|[f w] fs Step].
    + split; [intros; constructor|intros; apply Nat.le_0_l].
    + change (limit (VObj c ((f,w)::fs))) with (Nat.max (limit w) (limit (VObj c fs))).
      rewrite Nat.max_lub_iff, (IH w n), Step. split; [intros [A B]; now constructor|].
      intros H. exact (conj (Forall_inv H) (Forall_inv_tail H)).
  - rewrite under_vec. induction xs as [|w xs Step].
    + split; [intros; constructor|intros; apply Nat.le_0_l].
    + change (limit (VVec t (w::xs))) with (Nat.max (limit w) (limit (VVec t xs))).
      rewrite Nat.max_lub_iff, (IH w n), Step. split; [intros [A B]; now constructor|].
      intros H. exact (conj (Forall_inv H) (Forall_inv_tail H)).
  - exact (iff_sym (under_shared n k)).
  - rewrite under_map. induction rows as [|[a b] rows Step].
    + split; [intros; constructor|intros; apply Nat.le_0_l].
    + change (limit (VMap o t u ((a,b)::rows))) with
        (Nat.max (Nat.max (limit a) (limit b)) (limit (VMap o t u rows))).
      rewrite !Nat.max_lub_iff, (IH a n), (IH b n), Step. split; [intros [A B]; now constructor|].
      intros H. exact (conj (Forall_inv H) (Forall_inv_tail H)).
  - rewrite under_init. induction xs as [|w xs Step].
    + split; [intros; constructor|intros; apply Nat.le_0_l].
    + change (limit (VInit (w::xs))) with (Nat.max (limit w) (limit (VInit xs))).
      rewrite Nat.max_lub_iff, (IH w n), Step. split; [intros [A B]; now constructor|].
      intros H. exact (conj (Forall_inv H) (Forall_inv_tail H)).
Qed.

Definition incoming s prior := NativeKernelStackOwners.cell_values (memory s) ++ prior.
Definition bring_in s prior :=
  State (memory s) (fold_right (fun v n => Nat.max (limit v) n) (next s) (incoming s prior)).

Lemma least_clock : forall s prior n,
  next (bring_in s prior) <= n <-> next s <= n /\ values_under n (incoming s prior).
Proof.
  intros s prior n. unfold bring_in. cbn [next]. induction (incoming s prior) as [|v vs IH].
  - split; [intros L; split; [exact L|constructor]|intros [L _]; exact L].
  - cbn [fold_right]. rewrite Nat.max_lub_iff, exact_limit, IH. split.
    + intros [V [L B]]. split; [exact L|now constructor].
    + intros [L H]. exact (conj (Forall_inv H) (conj L (Forall_inv_tail H))).
Qed.

Lemma includes_tokens : forall s prior,
  next s <= next (bring_in s prior) /\
  tokens_below (bring_in s prior) /\ values_under (next (bring_in s prior)) prior.
Proof.
  intros s prior. destruct (proj1 (least_clock s prior _) (le_n _)) as [L B].
  unfold incoming, values_under in B. apply Forall_app in B as [Store Old].
  split; [exact L|]. split; [|exact Old].
  apply (proj2 (NativeKernelTokens.tokens_below_under _)).
  intros a c Read.
  exact (proj1 (Forall_forall _ _) Store _ (NativeKernelStackOwners.present_owner _ _ _ Read)).
Qed.

Lemma imported_reached : forall s prior, aged (next s) (store_objects s) ->
  reached (bring_in s prior).
Proof.
  intros s prior Age. destruct (includes_tokens s prior) as (Time & Tokens & _).
  apply reached_iff. exact (conj Tokens (aged_later _ _ _ Age Time)).
Qed.

Theorem clock_unchanged : forall s prior, reached s -> values_under (next s) prior ->
  bring_in s prior = s.
Proof.
  intros s prior R P.
  assert (Safe : next (bring_in s prior) <= next s).
  { apply least_clock. split; [reflexivity|]. unfold incoming, NativeKernelStackOwners.cell_values, values_under.
    apply Forall_app. split; [|exact P]. apply Forall_map, Forall_forall. intros [a c] I.
    exact (proj1 (NativeKernelTokens.tokens_below_under _) (reached_below _ R) _ _
      (lookup_object _ _ _ (reached_distinct s R) I)). }
  pose proof (Nat.le_antisymm _ _ Safe (proj1 (includes_tokens s prior))) as Eq.
  destruct s as [M n]. unfold bring_in in *. cbn [memory next] in *. now rewrite Eq.
Qed.

Definition earlier_than s prior token :=
  (forall v, In v (incoming s prior) -> forall path w, path_get path v = Some w ->
    forall k, carries k w = true -> k < token) /\
  (forall v, In v (incoming s prior) -> forall path p r b,
    path_get path v = Some (acceptance_object p r b) -> refuses_match token r).

Lemma reserved : forall s prior token, next (bring_in s prior) <= token ->
  earlier_than s prior token.
Proof.
  intros s prior token Lo.
  pose proof (proj2 (proj1 (least_clock s prior token) Lo)) as All.
  assert (Earlier : forall v, In v (incoming s prior) -> forall path w, path_get path v = Some w ->
    forall k, carries k w = true -> k < token).
  { intros v Member path w Read k Carr. rewrite NativeKernelTokens.carries_same in Carr.
    exact (under_path_get _ _ _ _ Read (proj1 (Forall_forall _ _) All _ Member) k Carr). }
  split; [exact Earlier|]. intros v Member path p r b Read.
  apply (stale_refused token p r b). destruct (carries _ _) eqn:C; [|reflexivity].
  exact (False_rect _ (Nat.lt_irrefl _ (Earlier _ Member _ _ Read _ C))).
Qed.

Definition imported x prior :=
  Extension (host x) (host_low_byte_first x) (host_depth x) (bring_in (store_before x) prior)
    (context_cell x) (context_path x) (context_definitions x) (context_revision x)
    (given_id x) (given_name x) (given_parameters x) (given_result x) (given_body x)
    (definition_argument x).

Lemma imported_ready : forall x g f prior, lendable x g f -> lendable (imported x prior) g f.
Proof.
  intros x g f prior (B & F & Ad & Arg & Rest).
  split; [exact (below_later _ _ _ B (proj1 (includes_tokens (store_before x) prior)))|].
  split; [exact F|]. split; [exact Ad|]. split; [|exact Rest].
  change (argument_is (bring_in (store_before x) prior) (given_definition x) (definition_argument x)).
  destruct (definition_argument x) as [v|q|q].
  - specialize (Arg 0). cbn [read] in Arg. injection Arg as ->. intros d. reflexivity.
  - exact (argument_loads _ _ q q Arg (bring_in (store_before x) prior) eq_refl).
  - exact (argument_loads _ _ q q Arg (bring_in (store_before x) prior) eq_refl).
Qed.

(* Even for an arbitrary heap, with no age or provenance premise,
   the actual checked call excludes every incoming token. *)
Theorem fresh_import : forall x prior g f, lendable x g f -> f <> F_revision ->
  let y := imported x prior in
  (exists d, forall more, NativeUnrInPlace.define_at kernel_beyond (kernel (host y))
      (reached_by y g) (definition_argument y) (d + more) (store_before y) <> None) /\
  extends_in_place kernel_beyond y g f (NativeUnrInPlace.run_at kernel_beyond y g) /\
  forall t, NativeUnrInPlace.run_at kernel_beyond y g = Some (Returned t success) ->
    exists d token, denoted x d /\
      fetch (memory t) (reached_by x g) =
        Some (under (renewed kernel_beyond f) (enc_context (context_definitions x ++ [d]) (Some token))) /\
      earlier_than (store_before x) prior token.
Proof.
  intros x prior g f H Name y. pose proof (imported_ready _ _ _ prior H) as Ready.
  pose proof (NativeUnrInPlace.define_refines kernel_beyond _ _ _ Ready Name) as Well.
  split; [exact (NativeUnrInPlace.define_terminates _ _ _ _ Ready Name)|]. split; [exact Well|].
  intros t Run. fold y in Well. rewrite Run in Well.
  destruct Well as (_ & M & _ & [(d & token & _ & D & _ & _ & F & Lo)|(e & Bad & _)]); [|discriminate].
  exists d, token. exact (conj D (conj F (reserved (store_before x) prior token Lo))).
Qed.

(* The age order is exactly the structural part of reached_iff.
   The caller need supply no bound for shared objects at any depth. *)
Theorem imported_history : forall s prior x g f es inner t, aged (next s) (store_objects s) ->
  follows (bring_in s prior) (store_before x) -> invoked x g f es (Returned inner success) t ->
  reached t /\ (is_loan x g f -> NativeUnrContextPlace.committed kernel_beyond x g f t) /\
  exists d h token, denoted x d /\
    fetch (memory t) (reached_by x g) =
      Some (under h (enc_context (context_definitions x ++ [d]) (Some token))) /\
    earlier_than s prior token /\ fresh_for_history (store_before x) t token /\
    forall seen u, checked_since t seen u -> reached u /\
      linked (context_definitions x ++ [d]) token seen (memory u).
Proof.
  intros s prior x g f es inner t Age Trace Call.
  destruct (mixed_history _ _ (imported_reached s prior Age) Trace) as [R Later].
  destruct (invoked_history _ _ _ _ _ _ R Call) as [[Rt _] Done].
  destruct (Done inner eq_refl) as [[Commit _] (d & h & token & D & Read & Fresh & Checks)].
  split; [exact Rt|]. split; [exact Commit|]. exists d, h, token.
  split; [exact D|]. split; [exact Read|]. split; [|exact (conj Fresh Checks)].
  exact (reserved _ _ _ (Nat.le_trans _ _ _ Later (proj1 (proj1 Fresh)))).
Qed.
