(* Consecutive operations on a single FrameBuffer. The source obtains
   each argument of push_back from a fresh evaluation of operator[].
   Both growth and element construction may allocate or throw.
   Requests on the checker side all use the same platform. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelFrameBuffer NativeKernelFrameBufferAppend
  NativeKernelFrameBufferGrowth NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferAlias NativeKernelFrameBufferCopy NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Inductive edit :=
| Ensure (k : nat)
| Duplicate (k : nat)
| Pop
| Clear.

Inductive changes (xs : list value) (cap : nat) : edit -> list value -> nat -> Prop :=
| ensure k : word k -> changes xs cap (Ensure k) xs (Nat.max cap k)
| duplicate k x : nth_error xs k = Some x -> copying x <> CopyMoved ->
    changes xs cap (Duplicate k) (xs ++ [x]) (Nat.max cap (S (length xs)))
| pop : xs <> [] -> changes xs cap Pop (removelast xs) cap
| clear_all : changes xs cap Clear [] cap.

Definition source_edit E t a op :=
  match op with
  | Ensure k => source_reserve E t a k
  | Duplicate k => indexed_copy E t a k
  | Pop => frame_run E t (object_size E t) fb_pop_back [RLoc (at_cell a)]
  | Clear => frame_run E t (object_size E t) fb_clear [RLoc (at_cell a)]
  end.

Definition checker_edit E f c op :=
  match op with
  | Ensure k => checker_reserve E f c k
  | Duplicate k => vector_copy (scheduled E f) c k
  | Pop => call_method (scheduled E f) kernel_layout MPopBack (RLoc (at_cell c)) []
  | Clear => call_method (scheduled E f) kernel_layout MClear (RLoc (at_cell c)) []
  end.

Definition updated V c g t xs := update c (Cell (S g) (VVec t xs)) V.

Definition applied E t a c M n V m op ys size (s : state) r :=
  r = RVal VUnit /\ below (next s) (memory s) /\
  exists es W, chronological n (next s) es /\
    buffer_rep E t a c s (State W (m + length es)) ys size /\
    (confined M n a (memory s) /\ (forall z, z <> c -> lookup z W = lookup z V)) /\
    forall f, covers f m es ->
      wp (checker_edit E f c op)
        (fun u w => u = State W (m + length es) /\ w = r)
        (fun _ _ => False) (State V m).

Definition can_throw op :=
  match op with Ensure _ | Duplicate _ => True | Pop | Clear => False end.

Definition failed E c M n V m op (s : state) e :=
  can_throw op /\ memory s = M /\ exists es, 0 < length es /\ chronological n (next s) es /\
    forall f, covers f m es ->
      wp (checker_edit E f c op) (fun _ _ => False)
        (fun u d => u = State V (m + length es) /\ same_allocation (Some e) (Some d)) (State V m).

Definition simulates E t M n a V m c op ys size :=
  wp (source_edit E t a op) (applied E t a c M n V m op ys size) (failed E c M n V m op) (State M n).

Lemma stored_below : forall t M a data ys cap n,
  below n M -> below n (stored t M a data ys cap).
Proof.
  intros t M a [b|] ys cap n B; unfold stored; repeat apply below_put; exact B.
Qed.

Lemma trim_edits : forall E t M n a V m c xs cap,
  below n M -> buffer_rep E t a c (State M n) (State V m) xs cap ->
  simulates E t M n a V m c Clear [] cap /\
  (xs <> [] -> simulates E t M n a V m c Pop (removelast xs) cap).
Proof.
  intros E t M n a V m c xs cap B [C [[d H] [g L]]]. cbn [memory] in H, L.
  split.
  - eapply wp_mono; [exact (frame_clear_counted E t _ M n a d xs cap (element_width E t) H)| |intros ? ? []].
    intros s r [-> [T A]]. split; [reflexivity|]. rewrite T, A. split; [now apply stored_below|].
    exists [], (updated V c g t []). split; [apply Nat.le_refl|].
    split.
    + split; [exact C|]. split.
      * exists d. rewrite A. eapply stored_holds; [exact H|cbn; lia|constructor].
      * exists (S g). unfold updated. eapply lookup_update_same; exact L.
    + split.
      { split; [eapply store_cells; exact H|]. intros z Ne. unfold updated. now apply lookup_update_other. }
      intros f _. rewrite Nat.add_0_r.
      eapply wp_mono; [exact (vector_clear_spec (scheduled E f) kernel_layout V m c g t xs L)| |auto].
      intros u w [-> ->]. split; reflexivity.
  - intros Nonempty. eapply wp_mono; [exact (frame_pop_back_counted E t _ M n a d xs cap (element_width E t) H)|
      |intros ? ? [_ [_ Bad]]; contradiction].
    intros s r [-> [_ [T A]]]. split; [reflexivity|]. rewrite T, A. split; [now apply stored_below|].
    exists [], (updated V c g t (removelast xs)). split; [apply Nat.le_refl|].
    split.
    + split; [exact C|]. split.
      * exists d. rewrite A. destruct (snoc_cases _ xs) as [->|[ys [y ->]]]; [contradiction|].
        rewrite removelast_last. pose proof (holds_size _ _ _ _ _ _ _ H) as Len.
        pose proof (holds_elements _ _ _ _ _ _ _ H) as All. apply Forall_app in All.
        eapply stored_holds; [exact H|rewrite length_app in Len; lia|exact (proj1 All)].
      * exists (S g). unfold updated. eapply lookup_update_same; exact L.
    + split.
      { split; [eapply store_cells; exact H|]. intros z Ne. unfold updated. now apply lookup_update_other. }
      intros f _. rewrite Nat.add_0_r.
      eapply wp_mono; [exact (vector_pop_back_spec (scheduled E f) kernel_layout V m c g t xs L Nonempty)| |auto].
      intros u w [-> ->]. split; reflexivity.
Qed.

Lemma ensure_edit : forall E t M n a V m c xs cap k,
  below n M -> buffer_rep E t a c (State M n) (State V m) xs cap -> word k ->
  simulates E t M n a V m c (Ensure k) xs (Nat.max cap k).
Proof.
  intros E t M n a V m c xs cap k B [Bound [[data H] [g L]]] K. cbn [memory] in H, L.
  pose proof (holds_size _ _ _ _ _ _ _ H) as Len.
  eapply wp_mono; [exact (frame_reserve_indexed E t _ M n a data xs cap (RVal (VSize k)) k
    (element_width E t) H B eq_refl K)| |].
  - intros [N p] v [Win [-> [Step Change]]]. cbn [next memory] in Win, Step, Change.
    destruct (reserve_matches_indexed E t m _ _ _ _ n p Len Bound Step Win) as [i [I A]].
    specialize (A 0). destruct A as [A|[[? [? [Bad _]]]|[? [? [Bad _]]]]]; [|discriminate|discriminate].
    split; [reflexivity|]. split.
    + cbn [memory next]. destruct Change as [[_ ->]|[_ [_ [b [Nb ->]]]]].
      * eapply below_later; [exact B|lia].
      * apply relocated_below; [eapply below_later; [exact B|lia]|lia].
    + exists [(i, Some (cap - length xs))], (updated V c g t xs).
      split; [cbn [next chronological]; lia|]. split.
      * split.
        -- pose proof (Forall_inv (serve_held _ _ _ _ (eq_sym A))) as Fit.
           cbn [held object_size frame_view] in Fit.
           destruct (Nat.max_spec cap k) as [[_ ->]|[_ ->]]; assumption.
        -- split; [|exists (S g); unfold updated; eapply lookup_update_same; exact L].
           cbn [memory]. destruct Change as [[Le ->] | [Lt [Mk [b [Nb ->]]]]].
           ++ rewrite Nat.max_l by lia. now exists data.
           ++ rewrite Nat.max_r by lia. exists (Some b). eapply moved_to_holds;
                [exact H|exact B|lia|lia|exact Mk|exact (holds_elements _ _ _ _ _ _ _ H)].
      * split.
        { split; [|intros z Ne; unfold updated; now apply lookup_update_other].
          cbn [memory]. destruct Change as [[_ ->]|[_ [_ [b [Nb ->]]]]].
          - eapply same_cells; exact H.
          - unfold moved_to. eapply replace_cells; [exact H|lia]. }
        intros f [F _]. cbn [length]. rewrite Nat.add_1_r.
        eapply reserve_method; [exact L|reflexivity|exact K|].
        rewrite (scheduled_request _ _ _ _ _ _ _ _ F), <- A. split; reflexivity.
  - intros [N p] e [Win [Step [Same _]]]. cbn [next memory] in Win, Step, Same. subst N.
    destruct (reserve_matches_indexed E t m _ _ _ _ n p Len Bound Step Win) as [i [I A]].
    split; [constructor|]. split; [reflexivity|]. exists [(i, Some (cap - length xs))]. split; [cbn; lia|].
    split; [cbn [next chronological]; lia|].
    intros f [F _]. cbn [length]. rewrite Nat.add_1_r. eapply reserve_method; [exact L|reflexivity|exact K|].
    rewrite (scheduled_request _ _ _ _ _ _ _ _ F). specialize (A 0).
    destruct (serve _ _ _ _) as [d|]; [|destruct A as [A|[[? [? [_ A]]]|[? [? [_ A]]]]]; discriminate].
    split; [reflexivity|exact A].
Qed.

(* When there is no second request, the whole push has exactly the
   allocator behaviour of reserve(size() + 1). The source index
   evaluation already advanced its counter before entering the push. *)
Lemma copy_window : forall E t w cap k q x n p o,
  copying x = CopyOk -> owns_storage x = false ->
  append_window E t w cap k (RLoc q) x (S n) p o ->
  reserve_window E t w cap k n p o.
Proof.
  intros E t w cap k q x n p o Ok Plain [j [a [L [U [R A]]]]].
  assert (Eq : o = a).
  { destruct a as [e|]; [exact A|]. destruct A as [_ <-]. unfold into_result. now rewrite Ok, Plain. }
  subst o. unfold reserve_window. destruct (Z.of_nat k <=? Z.of_nat cap)%Z; [exact R|].
  eapply slots_enclosed; [exact R|lia|lia].
Qed.

#[local] Arguments chain : simpl never.
#[local] Arguments ret : simpl never.
#[local] Arguments then_ : simpl never.
#[local] Arguments load : simpl never.
#[local] Arguments store : simpl never.
#[local] Arguments acquire : simpl never.
#[local] Arguments into : simpl never.

Lemma one_copy : forall E V m c g t xs k x (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  lookup c V = Some (Cell g (VVec t xs)) -> nth_error xs k = Some x ->
  copying x = CopyOk -> owns_storage x = false -> settled kernel_layout t x ->
  (match serve E m 0 [Reserve t (length xs) (Z.of_nat (S (length xs)))] with
   | None => Q (State (updated V c g t (xs ++ [x])) (S m)) (RVal VUnit)
   | Some e => X (State V (S m)) e
   end) ->
  wp (vector_copy E c k) Q X (State V m).
Proof.
  intros E V m c g t xs k x Q X L At Ok Plain Sx Result.
  destruct (vector_index _ m _ _ _ _ _ _ L At) as [G Index].
  assert (T : taken (RLoc (element c g k)) x V V).
  { split; [exact G|]. split; [congruence|reflexivity]. }
  rewrite reserve_append in Result. unfold vector_copy. apply wp_chain.
  eapply wp_mono; [exact Index| |intros ? ? []]. intros z r [-> ->].
  unfold call_method. cbn. unfold append. go. apply wp_acquire_exact.
  - intros A. rewrite A in Result. go.
    eapply wp_into_indexed; [exact T|exact Sx|intros l Eq R|intros l e Eq _ R].
    + unfold copy_tick in Eq. rewrite Ok, Plain, Nat.add_0_r in Eq. subst l.
      go. eapply wp_store; [eapply assign_cell_bump; exact L|]. go. exact Result.
    + unfold into_result in R. rewrite Ok, Plain in R. discriminate.
  - intros e A. rewrite A in Result. exact Result.
Qed.

Lemma duplicate_with_storage : forall E t M n a V m c xs cap k x,
  below n M -> buffer_rep E t a c (State M n) (State V m) xs cap ->
  nth_error xs k = Some x -> copying x <> CopyMoved ->
  simulates E t M n a V m c (Duplicate k) (xs ++ [x]) (Nat.max cap (S (length xs))).
Proof.
  intros E t M n a V m c xs cap k x B [Bound [[data H] [g L]]] At Ready. cbn [memory] in H, L.
  pose proof (holds_size _ _ _ _ _ _ _ H) as Len.
  assert (Lt : k < length xs) by (apply nth_error_Some; congruence).
  destruct data as [b|]; [|assert (cap = 0) by exact (holds_storage _ _ _ _ _ _ _ H); lia].
  assert (Word : word k).
  { eapply word_le; [exact (proj1 (holds_word _ _ _ _ _ _ _ (element_width E t) H))|lia]. }
  assert (Sx : settled kernel_layout t x).
  { eapply Forall_forall; [exact (holds_elements _ _ _ _ _ _ _ H)|eapply nth_error_In; exact At]. }
  pose proof (holds_element _ _ _ _ _ _ _ k H Lt) as F. rewrite At in F.
  unfold simulates. cbn [source_edit]. unfold indexed_copy. apply wp_chain.
  eapply wp_mono; [exact (frame_index_counted E t _ M n a (Some b) xs cap k (element_width E t) H B Word)
    | |intros ? ? [_ [_ Bad]]; lia].
  intros s r [-> [d [D [_ ->]]]]. injection D as <-.
  pose proof (below_later n (S n) M B (Nat.le_succ_diag_r n)) as B1.
  eapply wp_mono; [exact (frame_push_copy_indexed E t _ M (S n) a (Some b) xs cap (slot b k) x
    (element_width E t) H B1 F Ready Sx)| |].
  - intros [N p] v [Win [-> [Time Change]]]. cbn [next memory] in Win, Time, Change.
    destruct (plan_append E t m _ _ _ _ _ _ _ Len Bound Win)
      as [events [Count [TimeOrder [Fit Run]]]].
    split; [reflexivity|]. split.
    + cbn [memory next]. destruct Change as [[_ ->]|[_ [_ [b' [Nb ->]]]]].
      * apply stored_below. eapply below_later; [exact B|lia].
      * unfold NativeKernelFrameBuffer.grown. apply below_app; [apply below_put|lia].
        apply NativeKernelOrderedTableRemovePure.below_dropped. eapply below_later; [exact B|lia].
    + exists events, (updated V c g t (xs ++ [x])).
      split; [exact TimeOrder|]. split.
      * split.
        -- specialize (Fit eq_refl).
           destruct (Nat.max_spec cap (S (length xs))) as [[_ ->]|[_ ->]]; assumption.
        -- split; [|exists (S g); unfold updated; eapply lookup_update_same; exact L].
           cbn [memory]. destruct Change as [[Le ->] | [Eq [Mk [b' [Nb ->]]]]].
           ++ rewrite Nat.max_l by lia. exists (Some b).
              eapply stored_holds; [exact H|rewrite length_app; cbn; lia|].
              apply Forall_app. split; [exact (holds_elements _ _ _ _ _ _ _ H)|constructor; auto].
           ++ rewrite Nat.max_r by lia. exists (Some b'). eapply grown_holds;
                [exact H|exact B1|lia|exact Sx|exact Mk].
      * split.
        { split; [|intros z Ne; unfold updated; now apply lookup_update_other].
          cbn [memory]. destruct Change as [[_ ->]|[_ [_ [b' [Nb ->]]]]].
          - eapply store_cells; exact H.
          - unfold NativeKernelFrameBuffer.grown. eapply replace_cells with (d := Some b); [exact H|lia]. }
        intros f Cover. eapply wp_mono;
          [exact (traced_copy (scheduled E f) V m c g t xs k x None _ L At Ready Sx (Run f _ Cover))| |].
        -- intros u w [_ R]. exact R.
        -- intros u d [_ [Bad|[[? [? [Bad _]]]|[? [? [Bad _]]]]]]; discriminate.
  - intros [N p] e [Win [Time [Same _]]]. cbn [next memory] in Win, Time, Same. subst N.
    destruct (plan_append E t m _ _ _ _ _ _ _ Len Bound Win)
      as [events [Count [TimeOrder [_ Run]]]].
    split; [constructor|]. split; [reflexivity|]. exists events. split; [exact Count|]. split; [exact TimeOrder|].
    intros f Cover. eapply wp_mono;
      [exact (traced_copy (scheduled E f) V m c g t xs k x (Some e) _ L At Ready Sx (Run f _ Cover))|
       intros u w [Bad _]; discriminate|auto].
Qed.

Lemma duplicate_edit : forall E t M n a V m c xs cap k x,
  below n M -> buffer_rep E t a c (State M n) (State V m) xs cap ->
  nth_error xs k = Some x -> copying x = CopyOk -> owns_storage x = false ->
  simulates E t M n a V m c (Duplicate k) (xs ++ [x]) (Nat.max cap (S (length xs))).
Proof.
  intros E t M n a V m c xs cap k x B Rep At Ok Plain.
  eapply duplicate_with_storage; [exact B|exact Rep|exact At|congruence].
Qed.

Theorem edit_step : forall E t M n a V m c xs cap op ys size,
  below n M -> buffer_rep E t a c (State M n) (State V m) xs cap ->
  changes xs cap op ys size -> simulates E t M n a V m c op ys size.
Proof.
  intros E t M n a V m c xs cap op ys size B Rep Step. destruct Step.
  - eapply ensure_edit; eauto.
  - eapply duplicate_with_storage; eauto.
  - now apply (proj2 (trim_edits _ _ _ _ _ _ _ _ _ _ B Rep)).
  - exact (proj1 (trim_edits _ _ _ _ _ _ _ _ _ _ B Rep)).
Qed.
