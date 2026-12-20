(* Store shape and operation clocks are independent of data values on
   successful replays. Both a grant and a refusal spend a clock tick. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
Import ListNotations.
Local Open Scope nat_scope.

Definition caller_shape s := (map fst (memory s),next s).

Definition shape_step (shape : list nat * nat) op :=
  let '(keys,n) := shape in
  match op with
  | EnterScope _ => Some (n::keys,S n)
  | LeaveScope a =>
      match keys with
      | [] => None
      | b::tail => if Nat.eqb a b then Some (tail,n) else None
      end
  | ChangeObject _ _ _ => Some (keys,n)
  | RequestSpace _ _ _ => Some (keys,S n)
  end.

Fixpoint replay_shape shape program :=
  match program with
  | [] => Some shape
  | op :: rest =>
      match shape_step shape op with
      | None => None
      | Some changed => replay_shape changed rest
      end
  end.

Definition spends_tick op :=
  match op with EnterScope _ | RequestSpace _ _ _ => true | _ => false end.

Definition opens_scope op :=
  match op with EnterScope _ => true | _ => false end.

Definition closes_scope op :=
  match op with LeaveScope _ => true | _ => false end.

Lemma update_roots : forall n c M, map fst (update n c M) = map fst M.
Proof.
  intros n c M. induction M as [|[key d] tail IH]; [reflexivity|].
  cbn [update]. destruct (Nat.eqb n key); [reflexivity|]. cbn [map]. now rewrite IH.
Qed.

Lemma assign_roots : forall b M p v N, assign b M p v = Some N -> map fst N = map fst M.
Proof.
  intros * Run. unfold assign in Run.
  destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (current p c); [|discriminate].
  destruct (path_set (path p) v (contents c)); [|discriminate].
  injection Run as <-. apply update_roots.
Qed.

Theorem shape_step_exact : forall s op t, caller_step s op = Some t ->
  shape_step (caller_shape s) op = Some (caller_shape t).
Proof.
  intros [M n] [v|a|b p v|E ds reply] t Run.
  - injection Run as <-. reflexivity.
  - unfold caller_step,release in Run. cbn [memory next] in Run.
    destruct M as [|[key c] rest];[discriminate|].
    destruct (Nat.eqb a key) eqn:Test; [|discriminate].
    injection Run as <-. unfold caller_shape. cbn [shape_step map fst memory next]. now rewrite Test.
  - unfold caller_step in Run. cbn [memory next] in Run.
    destruct (assign b M p v) as [N|] eqn:At; [|discriminate].
    injection Run as <-. unfold caller_shape. cbn [shape_step memory next].
    now rewrite (assign_roots _ _ _ _ _ At).
  - apply request_exact in Run as [_ ->]. reflexivity.
Qed.

Theorem replay_shape_sound : forall s program t, replay_caller s program = Some t ->
  replay_shape (caller_shape s) program = Some (caller_shape t).
Proof.
  intros s program. revert s. induction program as [|op rest IH]; intros s t Run.
  - injection Run as <-. reflexivity.
  - cbn [replay_caller] in Run. destruct (caller_step s op) as [u|] eqn:Step; [|discriminate].
    cbn [replay_shape]. rewrite (shape_step_exact _ _ _ Step). now apply IH.
Qed.

Theorem shape_mismatch : forall s program t,
  replay_shape (caller_shape s) program <> Some (caller_shape t) ->
  check_history s program t = false.
Proof.
  intros * Bad. rewrite <- not_true_iff_false,check_history_exact.
  intro Good. exact (Bad (replay_shape_sound _ _ _ Good)).
Qed.

Theorem shape_totals : forall program keys n final m,
  replay_shape (keys,n) program = Some (final,m) ->
  m = n + length (filter spends_tick program) /\
  length final + length (filter closes_scope program) = length keys + length (filter opens_scope program).
Proof.
  induction program as [|op rest IH]; intros keys n final m Run.
  - injection Run as <- <-. cbn [filter length]. lia.
  - destruct op as [v|a|b p v|E ds reply]; cbn [replay_shape shape_step] in Run;
      cbn [filter spends_tick opens_scope closes_scope length].
    + specialize (IH _ _ _ _ Run). cbn [length] in IH. lia.
    + destruct keys as [|key tail];[discriminate|].
      destruct (Nat.eqb a key);[|discriminate]. specialize (IH _ _ _ _ Run). cbn [length]. lia.
    + exact (IH _ _ _ _ Run).
    + specialize (IH _ _ _ _ Run). lia.
Qed.

Theorem caller_totals : forall s program t, replay_caller s program = Some t ->
  next t = next s + length (filter spends_tick program) /\
  length (memory t) + length (filter closes_scope program) =
    length (memory s) + length (filter opens_scope program).
Proof.
  intros * Run. pose proof (replay_shape_sound _ _ _ Run) as Shape.
  unfold caller_shape in Shape. apply shape_totals in Shape. now rewrite !length_map in Shape.
Qed.

Theorem caller_same_shape : forall s u program t v, caller_shape s = caller_shape u ->
  replay_caller s program = Some t -> replay_caller u program = Some v ->
  caller_shape t = caller_shape v.
Proof. intros * Eq A B. apply replay_shape_sound in A,B. congruence. Qed.

Theorem released_root_absent : forall s prefix a suffix t,
  live s -> replay_caller s (prefix ++ LeaveScope a::suffix) = Some t ->
  lookup a (memory t) = None.
Proof.
  intros * Live Run. apply replay_caller_split in Run as (u & Before & After).
  pose proof (history_progress _ _ (replay_caller_follow _ _ _ Before _ (Idle s)) Live) as P.
  cbn [replay_caller] in After.
  destruct (caller_step u (LeaveScope a)) as [v|] eqn:Step;[|discriminate].
  exact (no_reused_root _ _ _ _ (proj1 (proj2 P)) Step
    (replay_caller_follow _ _ _ After _ (Idle v))).
Qed.
