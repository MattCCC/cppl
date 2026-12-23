(* A check borrows all four arguments. The trace of its store effects
   can allocate, modify and retire locals. It must not change any caller
   cell, including one that is not reachable through those arguments. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxPlatform NativeKernelCallerLifetime NativeObligations NativeUnrTarget NativeUnrOutcomes.
Import ListNotations.
Local Open Scope nat_scope.

(* Project just effects on the modeled store. C++ destruction of the
   contents must precede EndCell. CatchStorage consumes a pending
   exception. A second escaping exception during unwinding has no rule. *)
Inductive effect (E : platform) (base : nat) :
    state -> option exception_kind -> event -> state -> option exception_kind -> Prop :=
| Begin s x v : effect E base s x (BeginCell v)
    (State ((next s,Cell 0 v) :: memory s) (S (next s))) x
| End s x a t : base <= a -> release a s = Some t ->
    effect E base s x (EndCell a) t x
| Change s x b p w M : base <= root p -> assign b (memory s) p w = Some M ->
    effect E base s x (ChangeCell b p w) (State M (next s)) x
| Advance s x : effect E base s x Tick (State (memory s) (S (next s))) x
| Grant s x ds : serve E (next s) 0 ds = None ->
    effect E base s x (RequestAt (next s) 0 ds) (State (memory s) (S (next s))) x
| FailRequest s e ds : serve E (next s) 0 ds = Some e ->
    effect E base s None (RequestAt (next s) 0 ds) (State (memory s) (S (next s))) (Some e)
| Caught s e : effect E base s (Some e) CatchStorage s None
| Other s x a : effect E base s x (Action a) s x
| Observed s x bs flag : effect E base s x (DepthRead bs flag) s x.

Inductive effects E base : state -> option exception_kind -> list event ->
    state -> option exception_kind -> Prop :=
| Empty s x : effects E base s x [] s x
| Cons s x a u y es t z : effect E base s x a u y -> effects E base u y es t z ->
    effects E base s x (a :: es) t z.

Definition caller_cells base (M : heap) := filter (fun e => fst e <? base) M.
Definition delta a : Z := match a with BeginCell _ => 1 | EndCell _ => -1 | _ => 0 end.
Definition balance es := fold_right (fun a z => (delta a + z)%Z) 0%Z es.

Lemma local_change : forall base M a v, base <= a ->
  caller_cells base (update a v M) = caller_cells base M /\
  length (update a v M) = length M.
Proof.
  intros base M a v Bound. induction M as [|[b w] M [Keep Len]];[now split|].
  unfold caller_cells in *. cbn [update]. destruct (Nat.eqb_spec a b).
  - subst. cbn [filter fst]. rewrite (proj2 (Nat.ltb_ge _ _) Bound). now split.
  - cbn [filter fst length]. rewrite Keep,Len. now split.
Qed.

Lemma single_effect : forall E base s x a t y,
  base <= next s -> effect E base s x a t y ->
  next s <= next t /\ caller_cells base (memory t) = caller_cells base (memory s) /\
  Z.of_nat (length (memory t)) = (Z.of_nat (length (memory s)) + delta a)%Z.
Proof.
  intros * Bound Step. destruct Step; cbn [memory next delta]; try (repeat split;lia).
  - unfold caller_cells. cbn [filter fst length]. rewrite (proj2 (Nat.ltb_ge _ _) Bound).
    repeat split;lia.
  - unfold release in H0. destruct (memory s) as [|[b v] M] eqn:Mem;[discriminate|].
    destruct (Nat.eqb_spec a b);[|discriminate]. injection H0 as <-.
    subst b. unfold caller_cells. cbn [memory next filter fst length].
    rewrite (proj2 (Nat.ltb_ge _ _) H). repeat split;lia.
  - unfold assign in H0. destruct (lookup _ _) as [old|];[|discriminate].
    destruct (current p old);[|discriminate]. destruct (path_set _ _ _) as [v|];[|discriminate].
    injection H0 as <-. split;[lia|].
    match goal with |- context [update ?i ?w ?M] =>
      destruct (local_change base M i w H) as [Keep Len]; rewrite Len; split;[exact Keep|lia]
    end.
Qed.

Theorem trace_effects : forall E base s x es t y,
  base <= next s -> effects E base s x es t y ->
  next s <= next t /\ caller_cells base (memory t) = caller_cells base (memory s) /\
  Z.of_nat (length (memory t)) = (Z.of_nat (length (memory s)) + balance es)%Z /\
  (forall e, y = Some e -> x = Some e \/ caused E es e).
Proof.
  intros * Bound Steps. induction Steps as [s x|s x a u y es t z Head Tail IH].
  - repeat split;try lia;try reflexivity.
    + unfold balance. cbn [fold_right]. lia.
    + now left.
  - destruct (single_effect _ _ _ _ _ _ _ Bound Head) as (Time & Cells & Len).
    destruct (IH ltac:(lia)) as (Later & Same & Count & Cause).
    split;[lia|]. split;[now rewrite Same|]. split.
    + change (Z.of_nat (length (memory t)) =
        (Z.of_nat (length (memory s)) + (delta a + balance es))%Z). lia.
    + intros e Out. destruct (Cause e Out) as [Pending|(op & part & ds & Member & Hit)].
      * destruct Head; try (now left);try discriminate.
        injection Pending as ->. right. exists (next s),0,ds. split;[now left|assumption].
      * right. exists op,part,ds. split;[now right|exact Hit].
Qed.

Lemma intact_filter : forall A (f : A -> bool) xs,
  length (filter f xs) = length xs -> filter f xs = xs.
Proof.
  intros A f xs. induction xs as [|a xs IH];[reflexivity|].
  cbn [filter]. destruct (f a); cbn [length].
  - intros Len. rewrite IH by lia. reflexivity.
  - pose proof (filter_length f xs). lia.
Qed.

Definition cleaned c es t x :=
  effects (machine c) (next (before c)) (before c) None es t x /\ balance es = 0%Z.

Lemma all_caller_cells : forall n M, stacked n M -> caller_cells n M = M.
Proof.
  intros n M. revert n. induction M as [|[a v] M IH];[reflexivity|].
  intros n [Less Rest]. unfold caller_cells. cbn [filter fst].
  rewrite (proj2 (Nat.ltb_lt _ _) Less).
  f_equal. apply IH. exact (stacked_later _ a n Rest (Nat.lt_le_incl _ _ Less)).
Qed.

(* The public callable predicate only bounds lookup. It need not
   impose a stack order on the caller, even for shadowed cells. *)
Lemma bounded_filter : forall M n, below n M -> caller_cells n M = M.
Proof.
  induction M as [|[a v] M IH];[reflexivity|]. intros n B.
  assert (Less : a < n) by (apply (B a v);cbn;now rewrite Nat.eqb_refl).
  assert (Tail : below n M).
  { intros b w Hit. destruct (Nat.eqb_spec b a) as [->|Other];[exact Less|].
    apply (B b w). cbn. now rewrite (proj2 (Nat.eqb_neq _ _) Other). }
  unfold caller_cells. cbn [filter fst]. rewrite (proj2 (Nat.ltb_lt _ _) Less).
  f_equal. exact (IH n Tail).
Qed.

Lemma cleanup_below : forall c es t x, below (next (before c)) (memory (before c)) -> cleaned c es t x ->
  restored c t /\ (forall e, x = Some e -> caused (machine c) es e).
Proof.
  intros * Live [Steps Balanced].
  destruct (trace_effects _ _ _ _ _ _ _ (le_n _) Steps) as (Time & Keep & Len & Cause).
  split.
  - split;[|exact Time].
    rewrite (bounded_filter _ _ Live) in Keep. unfold caller_cells in Keep.
    rewrite <- Keep. symmetry. apply intact_filter. rewrite Keep. lia.
  - intros e Out. destruct (Cause e Out);[discriminate|assumption].
Qed.

Theorem cleanup_restores : forall c es t x, live (before c) -> cleaned c es t x ->
  restored c t /\ (forall e, x = Some e -> caused (machine c) es e).
Proof. intros * Live. apply cleanup_below. exact (stacked_below _ _ Live). Qed.

Theorem no_second_failure : forall E base s e ds t x f,
  serve E (next s) 0 ds = Some f ->
  ~ effect E base s (Some e) (RequestAt (next s) 0 ds) t x.
Proof. intros * Fail Step. inversion Step; subst. congruence. Qed.

Theorem no_caller_write : forall E base s x b p w t y, root p < base ->
  ~ effect E base s x (ChangeCell b p w) t y.
Proof. intros * Old Step. inversion Step. lia. Qed.

(* A failed request inside an arbitrary pair of nested scopes. The
   operation index includes both allocations. Both cells are destroyed,
   while neither the exception nor the clock rolls back. *)
Theorem nested_failure : forall c x y ds e,
  let s := before c in let n := next s in
  serve (machine c) (S (S n)) 0 ds = Some e ->
  cleaned c [BeginCell x; BeginCell y; RequestAt (S (S n)) 0 ds;
             EndCell (S n); EndCell n] (State (memory s) (S (S (S n)))) (Some e).
Proof.
  intros c x y ds e s n Fail. split;[|reflexivity].
  econstructor;[apply Begin|]. econstructor;[apply Begin|].
  econstructor;[apply FailRequest; exact Fail|].
  econstructor.
  { eapply End;[unfold n,s;lia|]. unfold release,n,s. cbn [memory next]. rewrite Nat.eqb_refl. reflexivity. }
  econstructor.
  { eapply End;[unfold n,s;lia|]. unfold release,n,s. cbn [memory next]. rewrite Nat.eqb_refl. reflexivity. }
  constructor.
Qed.
