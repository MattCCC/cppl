(* Bounded resource counters of the native normalizer. These proofs establish
   exactness of the arithmetic guard, including the maximum uint64_t value.
   They do not establish termination or arbitrary C++ source execution. *)
From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
Open Scope Z_scope.

Definition uint64_max : Z := 2^64-1.
Definition uint32_max : Z := 2^32-1.
Definition spend (limit used amount : Z) : option Z :=
  if (limit <? used) || (limit-used <? amount) then None else Some (used+amount).

Theorem spend_exact : forall limit used amount result,
  0 <= used -> 0 <= amount -> 0 <= limit <= uint64_max ->
  spend limit used amount = Some result ->
  result = used+amount /\ 0 <= result <= limit /\ result <= uint64_max.
Proof.
  intros l u a r Hu Ha Hl E. unfold spend in E.
  destruct (l <? u) eqn:B; cbn in E; [discriminate|].
  destruct (l-u <? a) eqn:C; [discriminate|].
  apply Z.ltb_ge in B. apply Z.ltb_ge in C.
  inversion E; subst. lia.
Qed.

Theorem spend_complete : forall limit used amount,
  0 <= used -> 0 <= amount -> used+amount <= limit ->
  spend limit used amount = Some (used+amount).
Proof.
  intros l u a Hu Ha H. unfold spend.
  assert (B : (l <? u) = false) by (apply Z.ltb_ge; lia).
  assert (C : (l-u <? a) = false) by (apply Z.ltb_ge; lia).
  rewrite B, C. reflexivity.
Qed.

Theorem spend_refuses_overbudget : forall limit used amount,
  0 <= used -> 0 <= amount -> limit < used+amount ->
  spend limit used amount = None.
Proof.
  intros l u a Hu Ha H. unfold spend.
  destruct (l <? u) eqn:B; [reflexivity|].
  apply Z.ltb_ge in B. assert (C : (l-u <? a) = true) by (apply Z.ltb_lt; lia).
  rewrite C. reflexivity.
Qed.

(* The normalizer's unit charge can use equality with the limit because
   the incoming invariant guarantees used <= limit. *)
Definition tick (limit used : Z) : option Z :=
  if used =? limit then None else Some (used+1).

Theorem tick_spend : forall l u,
  0 <= u <= l -> tick l u = spend l u 1.
Proof.
  intros l u H. unfold tick. destruct (u =? l) eqn:E.
  - apply Z.eqb_eq in E. subst u. symmetry. apply spend_refuses_overbudget; lia.
  - apply Z.eqb_neq in E. symmetry. apply spend_complete; lia.
Qed.

Fixpoint spend_trace (limit used : Z) (amounts : list Z) : option Z :=
  match amounts with
  | [] => Some used
  | a::rest => match spend limit used a with
               | Some u => spend_trace limit u rest | None => None end
  end.

Theorem spend_trace_exact : forall amounts l u r,
  Forall (fun a => 0 <= a) amounts -> 0 <= u <= l ->
  0 <= l <= uint64_max -> spend_trace l u amounts = Some r ->
  r = u + fold_right Z.add 0 amounts /\ 0 <= r <= l /\ r <= uint64_max.
Proof.
  intros amounts. induction amounts as [|a rest IH]; intros l u r Ha Hu Hl E.
  - cbn [spend_trace fold_right] in E |- *. inversion E; subst. lia.
  - inversion Ha as [|? ? A R]; subst. cbn [spend_trace] in E.
    destruct (spend l u a) as [v|] eqn:V; [|discriminate].
    destruct (spend_exact l u a v ltac:(lia) A Hl V) as [Eq [B C]].
    destruct (IH l v r R B Hl E) as [Eq' [B' C']].
    cbn [fold_right]. lia.
Qed.

(* All accepted recursive entries have depth <= limit. Refusing the maximum
   representable limit ensures even the first rejected child can be called
   with an exact successor, rather than wrapping at UINT32_MAX. *)
Theorem depth_successor_exact : forall limit depth,
  0 <= depth <= limit -> limit < uint32_max ->
  0 <= depth+1 <= uint32_max.
Proof. intros; lia. Qed.

Example max_counter_refuses_increment : spend uint64_max uint64_max 1 = None.
Proof. vm_compute. reflexivity. Qed.
Example max_counter_last_step : spend uint64_max (uint64_max-1) 1 = Some uint64_max.
Proof. vm_compute. reflexivity. Qed.
Example zero_budget_unit_charge : tick 0 0 = None.
Proof. reflexivity. Qed.
