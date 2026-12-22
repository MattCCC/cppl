From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* A trial may mask the source of a move before reading its neighbour.
   The two reads are required separately so that aliasing cannot be lost. *)
Definition reads_now (m : exec rv) s r := forall d, m d s = Some (Returned s r).

Lemma watched_read : forall u s r, spent u = [] ->
  reads_now (act u) s r -> reads_now (watched u) s r.
Proof.
  intros * Empty Now d. unfold watched. rewrite Empty.
  cbv beta iota zeta delta [chain store_now places_named NativeCxxMachine.ret]. rewrite Now.
  cbv beta iota zeta delta [steady without]. rewrite (proj2 (heap_same_iff _ _) eq_refl).
  reflexivity.
Qed.

Lemma masked_read : forall u name s a N r,
  spent u = [] -> reads_now name s (RLoc a) -> without [a] (memory s) = Some N ->
  reads_now (act u) (State N (next s)) r -> readable N r = true ->
  forall d, alone [name] u d s = Some (Returned (State N (next s)) tt).
Proof.
  intros * Empty Name Mask Now Read d.
  cbv beta iota zeta delta [alone chain places_named NativeCxxMachine.ret].
  rewrite Name. cbv beta iota zeta delta [take_away]. rewrite Mask.
  cbv beta iota zeta. rewrite (watched_read _ _ _ Empty Now d).
  cbv beta iota zeta delta [read_whole memory]. rewrite Read. reflexivity.
Qed.

Lemma mask_pair : forall u v name,
  (kind u = Name \/ kind u = Action) -> kind v = Name ->
  spent u = [] -> spent v = [name] ->
  interfere [u;v] = true /\ trials false [u;v] = [([name],u)].
Proof.
  intros * [One|One] Two P Q;unfold interfere,trials;
    cbn [concerned changing trials_after all_spent];rewrite One,Two,P,Q;now split.
Qed.

Theorem masked_pair : forall A E u v name s a N r y,
  (kind u = Name \/ kind u = Action) -> kind v = Name ->
  spent u = [] -> spent v = [name] ->
  reads_now name s (RLoc a) -> without [a] (memory s) = Some N ->
  reads_now (act u) (State N (next s)) r -> readable N r = true ->
  reads_now (act u) s r -> reads_now (act v) s y ->
  forall (k : list rv -> exec A) Q X,
    wp (k [r;y]) Q X s -> wp (operands E false [u;v] k) Q X s.
Proof.
  intros * One Two P T Addr Mask Trial Whole L R k Q X Post.
  destruct (mask_pair _ _ _ One Two P T) as [Inter Tests].
  unfold operands. rewrite Inter. apply wp_among.
  - unfold free. cbn [all_spent joined]. rewrite P,T. reflexivity.
  - rewrite Tests. split;[|exact I]. eapply wp_now;[exact (masked_read _ _ _ _ _ _ P Addr Mask Trial Whole)|exact I].
  - cbn [in_turn]. rewrite Two.
    assert (Read : reads_now (match kind u with Action => watched u | _ => act u end) s r).
    { destruct One as [H|H];rewrite H;[exact L|now apply watched_read]. }
    apply wp_chain. eapply wp_now;[exact Read|].
    apply wp_chain. eapply wp_now;[exact R|exact Post].
Qed.
