(* Programs that differ in functions nobody calls.

   Part A of RFC 0069 changes the bodies of `check` and of `Context::define`
   and nothing else that the semantics reads. A program is here the table of
   its functions: `run_in` runs one of them with the names, the operator
   tables, the layouts and the constants of the pinned kernel, which the
   candidate shares, and the pinned kernel is one of these programs
   (`pinned_runs`).

   Let two programs have the same functions under every number that is `known`,
   and let no function of either call one that is not (`closed`). A known
   function then runs alike in both, at every depth (`same_runs`), and a
   function of the second program ends as its body does on the functions of the
   first (`body_ends`): what is proved of the pinned functions serves for the
   changed ones. `run_deeper` and `run_refused` are what NativeKernelDepth has
   of the pinned kernel. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic
  NativeCxxDepth NativeKernelProgram NativeKernelDepth NativeKernelGuardCalls.
Import ListNotations.
Local Open Scope nat_scope.

Definition functions := list (positive * func).
Section Program.
Variable l : functions.
Definition function_in (i : positive) : option func :=
  match table_lookup i l with
  | Some f => if at_heap_level f then None else Some f
  | None => None
  end.
Definition body_in (refuse : platform) (call : positive -> list rv -> exec rv) (i : positive) (args : list rv) : exec rv :=
  match function_in i with
  | Some f => run_function kernel_names kernel_global kernel_layout refuse kernel_tables call f args
  | None => undefined
  end.
Fixpoint at_depth (refuse : platform) (depth : nat) (i : positive) (args : list rv) : exec rv :=
  match depth with
  | O => diverge
  | S depth => body_in refuse (at_depth refuse depth) i args
  end.
Definition run_in (refuse : platform) (i : positive) (args : list rv) : exec rv := fun d => at_depth refuse d i args d.
End Program.
Theorem pinned_runs : forall refuse, run_in kernel_functions refuse = kernel refuse.
Proof. reflexivity. Qed.

Section Known.
Variable known : positive -> bool.
Hypothesis tables_kept : kept_tables known kernel_tables = true.

Definition known_of (l : functions) : functions := filter (fun f => known (fst f)) l.
Definition closed (l : functions) : bool := forallb (fun f => at_heap_level (snd f) || kept_function known kernel_names (snd f)) l.

Lemma known_lookup : forall i l, known i = true -> table_lookup i (known_of l) = table_lookup i l.
Proof.
  intros i l K. induction l as [|[j f] l IH]; [reflexivity|]. cbn [known_of filter fst table_lookup]. fold (known_of l).
  destruct (Pos.eqb_spec i j) as [<-|D].
  - rewrite K. cbn [table_lookup]. rewrite Pos.eqb_refl. reflexivity.
  - destruct (known j); [cbn [table_lookup]; rewrite (proj2 (Pos.eqb_neq i j) D)|]; exact IH.
Qed.
Lemma same_function : forall l l' i, known_of l = known_of l' -> known i = true -> function_in l i = function_in l' i.
Proof. intros l l' i S K. unfold function_in. rewrite <- (known_lookup i l K), <- (known_lookup i l' K), S. reflexivity. Qed.
Lemma closed_function : forall l i f, closed l = true -> function_in l i = Some f -> kept_function known kernel_names f = true.
Proof.
  intros l i f C H. unfold function_in in H. destruct (table_lookup i l) as [g|] eqn:T; [|discriminate].
  destruct (at_heap_level g) eqn:G; [discriminate|]. injection H as ->. assert (M : In (i, f) l).
  { clear C G. induction l as [|[j g] l IH]; cbn [table_lookup] in T; [discriminate|].
    destruct (Pos.eqb_spec i j) as [->|]; [injection T as ->; left; reflexivity | right; exact (IH T)]. }
  pose proof (proj1 (forallb_forall _ _) C _ M) as K. cbn [snd] in K. rewrite G in K. exact K.
Qed.

Section Depths.
Variable refuse : platform.
Variable allowed : exception_kind -> Prop.
Hypothesis refusal : forall op i ds e, serve refuse op i ds = Some e -> allowed e.
Hypothesis others : forall e, storage_failure e = false -> allowed e.

(* One function on two sets of functions that agree on the known ones. *)
Lemma body_follows : forall l near far call call' i args, closed l = true -> near <= far ->
  (forall j bs, known j = true -> follows allowed near far (call j bs) (call' j bs)) ->
  follows allowed near far (body_in l refuse call i args) (body_in l refuse call' i args).
Proof.
  intros l near far call call' i args C L H. unfold body_in. destruct (function_in l i) as [f|] eqn:F; [|apply follows_undefined].
  apply (kept_run_function refuse allowed refusal others near far L) with (known := known);
    [exact H | exact tables_kept | exact (closed_function l i f C F)].
Qed.
Lemma known_follows : forall l l', closed l = true -> closed l' = true -> known_of l = known_of l' ->
  forall near far, near <= far -> forall m m' i args, m <= m' -> known i = true ->
  follows allowed near far (at_depth l refuse m i args) (at_depth l' refuse m' i args).
Proof.
  intros l l' C C' S near far L m. induction m as [|m IH]; intros [|m'] i args M K; cbn [at_depth]; try apply follows_diverge; [lia|].
  replace (body_in l refuse (at_depth l refuse m) i args) with (body_in l' refuse (at_depth l refuse m) i args)
    by (unfold body_in; rewrite (same_function l l' i S K); reflexivity).
  apply body_follows; [exact C' | exact L|]. intros j bs Kj. apply IH; [lia | exact Kj].
Qed.
Lemma own_follows : forall l, closed l = true -> forall near far, near <= far -> forall m m' i args, m <= m' ->
  follows allowed near far (at_depth l refuse m i args) (at_depth l refuse m' i args).
Proof.
  intros l C near far L [|m] [|m'] i args M; cbn [at_depth]; try apply follows_diverge; [lia|].
  apply body_follows; [exact C | exact L|]. intros j bs Kj. apply (known_follows l l C C eq_refl near far L); [lia | exact Kj].
Qed.
End Depths.

Definition anything (e : exception_kind) : Prop := True.
Lemma any_refusal : forall (refuse : platform) op i ds e, serve refuse op i ds = Some e -> anything e.
Proof. intros. exact I. Qed.
Lemma any_other : forall e, storage_failure e = false -> anything e.
Proof. intros. exact I. Qed.
Lemma followed : forall A near far (m m' : exec A) s o, follows anything near far m m' -> m near s = Some o -> m' far s = Some o.
Proof. intros A near far m m' s o F H. specialize (F s). rewrite H in F. destruct o; [exact F | exact (proj1 F) | exact F | exact F]. Qed.

Theorem same_runs : forall l l', closed l = true -> closed l' = true -> known_of l = known_of l' ->
  forall refuse i args d s, known i = true -> run_in l refuse i args d s = run_in l' refuse i args d s.
Proof.
  intros l l' C C' S refuse i args d s K.
  pose proof (known_follows refuse anything (any_refusal refuse) any_other l l' C C' S d d (le_n d) d d i args (le_n d) K) as F.
  pose proof (known_follows refuse anything (any_refusal refuse) any_other l' l C' C (eq_sym S) d d (le_n d) d d i args (le_n d) K) as F'.
  unfold run_in. destruct (at_depth l refuse d i args d s) as [o|] eqn:E.
  - symmetry. exact (followed _ _ _ _ _ _ _ F E).
  - destruct (at_depth l' refuse d i args d s) as [o|] eqn:E'; [|reflexivity]. rewrite (followed _ _ _ _ _ _ _ F' E') in E. discriminate E.
Qed.
Theorem run_deeper : forall l, closed l = true -> forall refuse i args s d d' o, d <= d' ->
  run_in l refuse i args d s = Some o -> run_in l refuse i args d' s = Some o.
Proof.
  intros l C refuse i args s d d' o L H.
  exact (followed _ _ _ _ _ _ _ (own_follows refuse anything (any_refusal refuse) any_other l C d d' L d d' i args L) H).
Qed.
(* An exception for want of storage has its cause. *)
Theorem run_refused : forall l, closed l = true -> forall refuse i args s d t e,
  run_in l refuse i args d s = Some (Raised t e) -> storage_failure e = true -> served refuse e.
Proof.
  intros l C refuse i args s d t e H S.
  pose proof (own_follows refuse (fun e => storage_failure e = true -> served refuse e)) as F.
  specialize (F ltac:(intros op k ds x R _; exists op, k, ds; exact R) ltac:(intros x N X; congruence) l C d d (le_n d) d d i args (le_n d) s).
  unfold run_in in H. rewrite H in F. exact (proj2 F S).
Qed.
Theorem body_ends : forall l l', closed l = true -> closed l' = true -> known_of l = known_of l' ->
  forall refuse i args s o, ends (body_in l' refuse (run_in l refuse) i args) s o -> ends (run_in l' refuse i args) s o.
Proof.
  intros l l' C C' S refuse i args s o [n R]. exists (Datatypes.S n). intros [|d] L; [lia|]. unfold run_in. cbn [at_depth].
  assert (N : d <= Datatypes.S d) by lia.
  apply (followed _ d (Datatypes.S d) (body_in l' refuse (run_in l refuse) i args) _ s o); [|exact (R d ltac:(lia))].
  apply (body_follows refuse anything (any_refusal refuse) any_other l' d (Datatypes.S d) _ _ i args C' N). intros j bs K u.
  exact (known_follows refuse anything (any_refusal refuse) any_other l l' C C' S d (Datatypes.S d) N d d j bs (le_n d) K u).
Qed.

End Known.
