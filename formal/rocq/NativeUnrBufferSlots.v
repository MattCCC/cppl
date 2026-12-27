(* A caller can pass a subobject. The argument path can itself end
   in F_facts while its parent is outside the visible part of the store.
   Retain the size bound at that boundary, including through aliases. *)
From Stdlib Require Import List Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxHeapLogic NativeCxxOperands NativeKernelEncoding NativeKernelRepresentation
  NativeKernelAcceptance NativeKernelPublicStack NativeKernelOpenObjects NativeKernelOpenCaller
  NativeKernelPathReplacement NativeKernelProjectionApart NativeObligations
  NativeUnrTarget NativeUnrHost NativeUnrMachine NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferInput NativeUnrBufferDefinitions
  NativeUnrBufferActive NativeUnrBufferRoots NativeUnrBufferDimensions NativeUnrBufferUnwind
  NativeUnrBufferVisible.
From CppL Require NativeUnrContexts NativeKernelDefine NativeUnrBufferEvidence.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Trace the size of a field through a write. Replacing a descendant
   preserves the size. Replacing an ancestor exposes the projected
   payload of the write, including the canonical pair for a map row. *)
Definition field_size (f : sym) prefix v m :=
  exists x, path_get (prefix ++ [PField f]) v = Some x /\ size_of x = Some m.

Definition supplies_size f prefix route w m :=
  (route = prefix ++ [PField f] /\ size_of w = Some m) \/
  exists rest, prefix = route ++ rest /\ field_size f rest (path_written route w) m.

Theorem field_size_source : forall f prefix route w v u m,
  path_set route w v = Some u -> field_size f prefix u m ->
  field_size f prefix v m \/ supplies_size f prefix route w m.
Proof.
  intros f prefix route w v u m Put [y [Get Size]].
  set (q := prefix ++ [PField f]) in *.
  destruct (divergent route q) eqn:D.
  { rewrite (path_write_frame _ _ _ _ Put _ D) in Get. left. now exists y. }
  destruct (NativeUnrContexts.one_within _ _ D) as [[rest Sub]|[rest Sub]].
  - rewrite Sub, (descendant_observation _ _ _ _ rest Put) in Get. right.
    destruct rest as [|st tail _] using rev_ind.
    + rewrite app_nil_r in Sub. rewrite <- Sub in Get. unfold q in Get.
      rewrite leaf_written in Get. injection Get as <-. left. now split.
    + unfold q in Sub. rewrite app_assoc in Sub. apply app_inj_tail in Sub as [Eq <-].
      right. exists tail. split; [exact Eq|]. now exists y.
  - rewrite Sub, NativeKernelDefine.path_set_app in Put.
    destruct (path_get q v) as [x|] eqn:Read; [|discriminate].
    destruct (path_set rest w x) as [z|] eqn:At; [|discriminate].
    unfold q in Get, Put. rewrite (path_write_last _ _ _ _ _ Put) in Get.
    injection Get as <-. destruct rest as [|st tail].
    + injection At as <-. rewrite app_nil_r in Sub. right. left. now split.
    + apply path_write_parts in At as (a & b & _ & _ & SetAt).
      rewrite (size_after_part _ _ _ _ SetAt) in Size. left. now exists x.
Qed.

Section Links.
Context {policy : link_policy}.

Lemma valid_written : forall i W p v, valid i W v -> valid i W (path_written p v).
Proof.
  intros i W p v Good. induction p as [|st tail IH] using rev_ind; [exact Good|].
  rewrite leaf_written. exact (valid_projected _ _ _ _ Good).
Qed.

Lemma valid_leaf : forall i W parent w path, valid i W parent ->
  path_get (path ++ [PField F_facts]) parent = Some w -> fits_count i w.
Proof.
  intros * Good Get. rewrite path_get_app in Get.
  destruct (path_get path parent) as [v|] eqn:Read; [|discriminate].
  cbn [path_get] in Get. destruct (step_get _ _) as [x|] eqn:Field; [|discriminate].
  injection Get as <-. exact (proj2 (proj2 (valid_get _ _ _ _ _ Good Read v (O.nodes_self _))) _ Field).
Qed.

Theorem count_overlap : forall i W route w v u,
  path_set route w v = Some u -> valid i W w -> leaf_count i route w ->
  forall q y, path_get q u = Some y ->
    (forall x, path_get q v = Some x -> leaf_count i q x) -> leaf_count i q y.
Proof.
  intros i W route w v u Put Good Leaf q y Get Old prefix Last m Size.
  subst q. destruct (field_size_source F_facts prefix _ _ _ _ m Put
      (ex_intro _ y (conj Get Size))) as [(x & Before & Count)|[[Eq Count]|(rest & _ & z & At & Count)]].
  - exact (Old x Before prefix eq_refl m Count).
  - exact (Leaf prefix Eq m Count).
  - exact (valid_leaf _ _ _ _ _ (valid_written _ _ route _ Good) At m Count).
Qed.

Definition boundary i := on_inputs i (leaf_count i).

Lemma unsized_arguments : forall i, checking i -> owed i ->
  Forall (fun r => exists v, argument_is (store_at i) v r /\ size_of v = None) (arguments i).
Proof.
  intros [c im|x|c im|x] Check Ow; try contradiction.
  - destruct (caller_supplied c im (proj1 Ow)) as (_ & A & B & C & D & _).
    repeat (apply Forall_cons; [|]); [| | | |constructor].
    all: eexists; split; [eassumption|reflexivity].
  - destruct (open_caller_supplied c im (proj1 Ow)) as (_ & A & B & C & D & _).
    repeat (apply Forall_cons; [|]); [| | | |constructor].
    all: eexists; split; [eassumption|reflexivity].
Qed.

Lemma boundary_entry : forall i, checking i -> owed i -> boundary i (memory (store_at i)).
Proof.
  intros * Check Ow p v (q & path & Here & Root & Route) Read prefix Last.
  destruct (argument_at _ _ Check Ow Here) as (u & Arg & Good).
  assert (No : size_of u = None).
  { pose proof (proj1 (Forall_forall _ _) (unsized_arguments _ Check Ow)) as All.
    destruct Here as [Loc|Move].
    - destruct (All _ Loc) as (w & Installed & No).
      pose proof (proj2 (proj2 (proj2 (NativeUnrEntry.installed _ _ _ (initial_below _ Check Ow) Installed)))) as F.
      rewrite Arg in F. now injection F as ->.
    - destruct (All _ Move) as (w & Installed & No).
      pose proof (proj2 (proj2 (proj2 (NativeUnrEntry.installed _ _ _ (initial_below _ Check Ow) Installed)))) as F.
      rewrite Arg in F. now injection F as ->. }
  unfold fetch in Read, Arg. rewrite Root, Route in Read.
  destruct (lookup _ _) as [c|]; [|discriminate].
  destruct (current p c), (current q c); try discriminate.
  rewrite path_get_app, Arg in Read. rewrite Route in Last.
  destruct path as [|st tail _] using rev_ind.
  - injection Read as <-. intros m Size. congruence.
  - rewrite app_assoc in Last. apply app_inj_tail in Last as [_ ->].
    exact (valid_leaf _ _ _ _ _ (valid_incoming i (initial_world i) _ Good) Read).
Qed.

Lemma boundary_write : forall i W b M p w N,
  boundary i M -> assign b M p w = Some N ->
  valid i W w -> leaf_count i (NativeCxxValue.path p) w ->
  boundary i N.
Proof.
  intros * Old Put A Leaf. refine (inputs_written _ _ _ _ _ _ _ Old Put _).
  intros * Write. exact (count_overlap _ _ _ _ _ _ Write A Leaf).
Qed.
End Links.
