(* Resolve each argument in the current cell generation. A path can begin
   in a partially initialized object. The cut selects the initialized
   owner, which may be shared by multiple argument observations. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeCxxLogic NativeCxxFrames NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation KernelEntry NativeObligations NativeKernelSoundness NativeKernelOwnerStorage
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners
  NativeKernelMemoryImage NativeKernelImageStorage.
Import ListNotations.
Local Open Scope nat_scope.

Definition inspect_place (M : heap) p n :=
  match lookup (root p) M with
  | Some c =>
      if current p c then
        match path_get (firstn n (path p)) (contents c) with
        | Some v => option_map (fun w => (v,w)) (path_get (skipn n (path p)) v)
        | None => None
        end
      else None
  | None => None
  end.

Definition inspect_argument M r n :=
  match r with
  | RVal v => Some (v,v)
  | RLoc p | RMove p => inspect_place M p n
  end.

Definition located_in M owners r w :=
  exists n i v, inspect_argument M r n = Some (v,w) /\ nth_error owners i = Some v.

Lemma inspect_fetch : forall M p n v w,
  inspect_place M p n = Some (v,w) -> fetch M p = Some w.
Proof.
  intros M p n v w R. unfold inspect_place in R. unfold fetch.
  destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (current p c); [|discriminate].
  destruct (path_get (firstn n (path p)) (contents c)) as [u|] eqn:U; [|discriminate].
  destruct (path_get (skipn n (path p)) u) eqn:W; [|discriminate].
  injection R as <- <-. rewrite <- (firstn_skipn n (path p)), path_get_app, U. exact W.
Qed.

Lemma inspect_current : forall s p n v w,
  inspect_place (memory s) p n = Some (v,w) -> ~ expired s p.
Proof.
  intros s p n v w Read Old.
  pose proof (inspect_fetch _ _ _ _ _ Read). pose proof (proj1 (expired_unreadable _ _ Old)). congruence.
Qed.

Lemma inspect_borrow : forall M owners p w,
  (exists n i v, inspect_place M p n = Some (v,w) /\ nth_error owners i = Some v) <->
  borrow M owners p w.
Proof.
  intros M owners p w. split.
  - intros (n & i & v & Read & Slot). unfold inspect_place in Read.
    destruct (lookup (root p) M) as [c|] eqn:C; [|discriminate].
    destruct (current p c) eqn:G; [|discriminate].
    destruct (path_get (firstn n (path p)) (contents c)) as [u|] eqn:U; [|discriminate].
    destruct (path_get (skipn n (path p)) u) eqn:W; [|discriminate].
    injection Read as <- <-.
    exists c,(firstn n (path p)),(skipn n (path p)),u.
    split; [exact C|]. split; [exact G|]. split; [symmetry; apply firstn_skipn|].
    split; [exact U|]. split; [eapply nth_error_In; eassumption|exact W].
  - intros (c & pre & post & v & C & G & Path & Owner & Member & Read).
    apply In_nth_error in Member as [i Slot]. exists (length pre),i,v. split; [|exact Slot].
    unfold inspect_place. rewrite C, G, Path, firstn_app, skipn_app, Nat.sub_diag, firstn_all,
      skipn_all, app_nil_r. cbn [firstn skipn app]. now rewrite Owner, Read.
Qed.

Theorem inspect_exact : forall M owners r w, located_in M owners r w <-> exposes M owners r w.
Proof.
  intros M owners [v|p|p] w; [|apply inspect_borrow|apply inspect_borrow].
  cbn [exposes]. split.
  - intros (n & i & u & Eq & Slot). injection Eq as E F. subst. split; [reflexivity|eapply nth_error_In; eassumption].
  - intros [-> H]. apply In_nth_error in H as [i Slot]. now exists 0,i,w.
Qed.

Definition inputs_at c owners M :=
  located_in M owners (context_argument c) (enc_context (definitions c) (revision c)) /\
  located_in M owners (goal_argument c) (enc_prop (goal c)) /\
  located_in M owners (evidence_argument c) (enc_evid (evidence c)) /\
  located_in M owners (limits_argument c) (enc_limits (limits c)).

Definition observed_inputs c owners im :=
  read_image (machine c) (low_byte_first c) kernel_underlying owners im = true /\
  inputs_at c owners (memory (before c)).

Theorem inputs_exact : forall c owners,
  (exists im, observed_inputs c owners im) <-> backed c owners.
Proof.
  intros c owners. unfold observed_inputs, inputs_at, backed.
  rewrite <- image_exact. split.
  - intros [im [R P]]. rewrite !inspect_exact in P. split; [now exists im|exact P].
  - intros [[im R] P]. exists im. now rewrite !inspect_exact.
Qed.

Theorem observed_supply : forall n c owners im,
  history (State [] n) (before c) -> observed_inputs c owners im -> supplied c.
Proof.
  intros n c owners im H I. apply (from_owners c owners (proj1 (caller_clock _ _ H))).
  apply inputs_exact. now exists im.
Qed.
