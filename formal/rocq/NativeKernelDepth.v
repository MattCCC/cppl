(* The kernel at different depths: an outcome reached at one depth is the
   outcome at every larger one, a function ends when its body does, and
   bad_alloc comes from an allocation that was refused. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic
  NativeCxxDepth NativeCxxProgramDepth NativeKernelProgram.
Import ListNotations.

Theorem kernel_clean :
  forallb (fun f => at_heap_level (snd f) || clean_function kernel_names (snd f)) kernel_functions = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma kernel_function_clean : forall i f, kernel_function i = Some f -> clean_function kernel_names f = true.
Proof.
  intros i f H. unfold kernel_function in H. destruct (table_lookup i kernel_functions) as [g|] eqn:T; [|discriminate].
  destruct (at_heap_level g) eqn:C; [discriminate|]. injection H as ->. assert (In (i, f) kernel_functions) as M.
  { revert T. generalize kernel_functions. intros l. induction l as [|[j g] l IH]; cbn [table_lookup]; intros T; [discriminate|].
    destruct (Pos.eqb_spec i j) as [->|]; [injection T as ->; left; reflexivity | right; exact (IH T)]. }
  pose proof (proj1 (forallb_forall _ _) kernel_clean _ M) as K. cbn [snd] in K. rewrite C in K. exact K.
Qed.

Section Depths.

Variable refuse : platform.
Variable allowed : exception_kind -> Prop.
Hypothesis refusal : forall op i ds e, serve refuse op i ds = Some e -> allowed e.
Hypothesis others : forall e, storage_failure e = false -> allowed e.

Lemma kernel_body_follows : forall near far call call' i args, near <= far ->
  (forall i args, follows allowed near far (call i args) (call' i args)) ->
  follows allowed near far (kernel_body refuse call i args) (kernel_body refuse call' i args).
Proof.
  intros near far call call' i args L H. unfold kernel_body. destruct (kernel_function i) as [f|] eqn:F; [|apply follows_undefined].
  apply (follows_run_function refuse allowed refusal others near far L); [exact H | exact (kernel_function_clean i f F)].
Qed.
Lemma kernel_at_follows : forall near far, near <= far -> forall m m' i args, m <= m' ->
  follows allowed near far (kernel_at refuse m i args) (kernel_at refuse m' i args).
Proof.
  intros near far L m. induction m as [|m IH]; intros [|m'] i args M; cbn [kernel_at]; try apply follows_diverge; [lia|].
  apply kernel_body_follows; [exact L|]. intros j bs. apply IH. lia.
Qed.
Lemma kernel_follows : forall near far i args, near <= far -> follows allowed near far (kernel refuse i args) (kernel refuse i args).
Proof. intros near far i args L s. exact (kernel_at_follows near far L near far i args L s). Qed.

End Depths.

Theorem kernel_deeper : forall refuse i args s d d' o, d <= d' -> kernel refuse i args d s = Some o -> kernel refuse i args d' s = Some o.
Proof.
  intros refuse i args s d d' o L H.
  pose proof (kernel_follows refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d d' i args L s) as F. rewrite H in F.
  destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.
(* Every exception of the kernel for want of storage has its cause: a request for
   an object there can be, which the allocator refused, or a length over a limit. *)
Theorem kernel_refused : forall refuse i args s d t e,
  kernel refuse i args d s = Some (Raised t e) -> storage_failure e = true -> served refuse e.
Proof.
  intros refuse i args s d t e H S.
  pose proof (kernel_follows refuse (fun e => storage_failure e = true -> served refuse e)) as F.
  specialize (F ltac:(intros op k ds x R _; exists op, k, ds; exact R) ltac:(intros x N X; congruence) d d i args (le_n d) s).
  rewrite H in F. exact (proj2 F S).
Qed.
Theorem kernel_ends : forall refuse i args s o, ends (kernel_body refuse (kernel refuse) i args) s o -> ends (kernel refuse i args) s o.
Proof.
  intros refuse i args s o [n R]. exists (S n). intros [|d] L; [lia|]. unfold kernel. cbn [kernel_at].
  assert (N : d <= S d) by lia.
  pose proof (kernel_body_follows refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d (S d) (kernel refuse) (kernel_at refuse d) i args N) as F.
  specialize (F (fun j bs u => kernel_at_follows refuse (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) d (S d) N d d j bs (le_n d) u) s).
  rewrite (R d ltac:(lia)) in F. destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.
