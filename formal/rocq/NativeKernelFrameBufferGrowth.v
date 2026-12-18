(* FrameBuffer::reserve and push_back from their source, and the representation they keep. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelFrameBuffer NativeKernelFrameBufferAppend.
Import ListNotations.
Local Open Scope exec_scope.

#[local] Arguments chain : simpl never.
#[local] Arguments ret : simpl never.
#[local] Arguments raise : simpl never.
#[local] Arguments undefined : simpl never.
#[local] Arguments load : simpl never.
#[local] Arguments peek : simpl never.
#[local] Arguments store : simpl never.
#[local] Arguments quiet : simpl never.
#[local] Arguments then_ : simpl never.
#[local] Arguments catching : simpl never.
#[local] Arguments with_cell : simpl never.
#[local] Arguments NativeCxxMachine.repeat : simpl never.
#[local] Arguments acquire : simpl never.
#[local] Arguments new_cell : simpl never.
#[local] Arguments free_cell : simpl never.
#[local] Arguments heap_run : simpl never.
#[local] Arguments binary : simpl never.
#[local] Arguments compound : simpl never.
#[local] Arguments store_converted : simpl never.
#[local] Arguments construct_at : simpl never.
#[local] Arguments destroy_at : simpl never.
#[local] Arguments storage : simpl never.
#[local] Arguments deallocate : simpl never.
#[local] Arguments offset : simpl never.
#[local] Arguments pointed : simpl never.
#[local] Arguments block_length : simpl never.
#[local] Arguments copy : simpl never.
#[local] Arguments into : simpl never.
#[local] Arguments truthy : simpl never.
#[local] Arguments limit_max : simpl never.
#[local] Arguments cast : simpl never.
#[local] Arguments terminate : simpl never.
#[local] Arguments index_value : simpl never.
#[local] Arguments local : simpl never.
#[local] Arguments htruth : simpl never.
#[local] Arguments hinto : simpl never.
#[local] Arguments put : simpl never.
#[local] Arguments drop : simpl never.
#[local] Arguments span_of : simpl never.
#[local] Arguments call_member : simpl never.
#[local] Arguments class_of : simpl never.
#[local] Arguments hmethod : simpl never.


Definition moved_to (t : rty) (M : heap) (a : nat) (data : option nat) (b' : nat) (xs : list value) (k : nat) : heap :=
  put a (frame (Some b') (List.length xs) k) (match data with Some b => drop b M | None => M end)
  ++ [(b', Cell 0 (slots t xs k))].

Lemma moved_to_holds : forall t width M n a data xs cap b' ys k,
  holds t width M a data xs cap -> below n M -> n <= b' -> List.length ys <= k -> (Z.of_nat k <= max_frame width)%Z ->
  Forall (settled kernel_layout t) ys -> holds t width (moved_to t M a data b' ys k) a (Some b') ys k.
Proof.
  intros t width M n a data xs cap b' ys k H B Nb Yk Mk F. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  pose proof (holds_storage _ _ _ _ _ _ _ H) as S. pose proof (lookup_below _ _ _ _ B L) as An.
  assert (La : lookup a (match data with Some b => drop b M | None => M end) = Some (Cell g (frame data (List.length xs) cap)))
    by (destruct data as [b|]; [destruct S as [Ab _]; rewrite lookup_drop_other by lia |]; exact L).
  assert (Lb : lookup b' (match data with Some b => drop b M | None => M end) = None)
    by (destruct data as [b|]; [destruct S as [Ab [gb Lb]]; pose proof (lookup_below _ _ _ _ B Lb);
        rewrite lookup_drop_other by lia |]; exact (lookup_none_below _ _ _ B Nb)).
  unfold moved_to. constructor.
  - exists g. apply lookup_app_old. eapply lookup_put_same. exact La.
  - exact Yk.
  - exact Mk.
  - exact F.
  - split; [lia|]. exists 0. rewrite lookup_app_new by (rewrite lookup_put_other by lia; exact Lb). apply lookup_cons_eq.
Qed.
Lemma grown_moved_to : forall t M1 a data b' xs x,
  grown t M1 a data b' (xs ++ [x]) = moved_to t M1 a data b' (xs ++ [x]) (S (List.length xs)).
Proof.
  intros. unfold grown, moved_to, slots. rewrite length_app. cbn [List.length]. rewrite Nat.add_1_r, Nat.sub_diag.
  cbn [List.repeat]. rewrite app_nil_r. reflexivity.
Qed.
Lemma grown_holds : forall t width M1 n a data xs cap b' x,
  holds t width M1 a data xs cap -> below n M1 -> n <= b' -> settled kernel_layout t x ->
  (Z.of_nat (S (List.length xs)) <= max_frame width)%Z ->
  holds t width (grown t M1 a data b' (xs ++ [x])) a (Some b') (xs ++ [x]) (S (List.length xs)).
Proof.
  intros t width M1 n a data xs cap b' x H B Nb Sx Mk. rewrite grown_moved_to.
  eapply moved_to_holds; [exact H | exact B | exact Nb | rewrite length_app; cbn; lia | exact Mk |].
  apply Forall_app. split; [exact (holds_elements _ _ _ _ _ _ _ H) | constructor; auto].
Qed.

(* reserve(requested): nothing when it fits, else storage for exactly requested elements. *)
Definition reserve_window E t width cap k start stop out : Prop :=
  if (Z.of_nat k <=? Z.of_nat cap)%Z then out = None else slots_window E t width k start stop out.

Lemma wider_window : forall E t width k start stop out lo hi,
  slots_window E t width k start stop out -> lo <= start -> stop <= hi ->
  slots_window E t width k lo hi out.
Proof. exact slots_enclosed. Qed.

Lemma reserve_window_result : forall E t width cap k start stop out,
  reserve_window E t width cap k start stop out -> reserve_result E t width cap k out.
Proof.
  intros E t width cap k start stop out. unfold reserve_window, reserve_result.
  destruct (Z.of_nat k <=? Z.of_nat cap)%Z; [auto|]. apply slots_window_result.
Qed.

Theorem frame_reserve_indexed : forall refuse t width M n a data xs cap r k,
  sizeof_ok width -> holds t width M a data xs cap -> below n M -> gives M r (VSize k) -> word k ->
  wp (frame_run refuse t width fb_reserve [RLoc (at_cell a); r])
     (fun s v => reserve_window refuse t width cap k n (next s) None /\ v = RVal VUnit /\ n < next s /\
        (k <= cap /\ memory s = M \/
         cap < k /\ (Z.of_nat k <= max_frame width)%Z /\ exists b', n <= b' < next s /\ memory s = moved_to t M a data b' xs k))
     (fun s e => reserve_window refuse t width cap k n (next s) (Some e) /\ n < next s /\ memory s = M /\ only_allocation e) (State M n).
Proof.
  intros refuse t width M n a data xs cap r k W H B G Wk.
  destruct (holds_word _ _ _ _ _ _ _ W H) as [W1 [W2 [W3 W4]]]. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  pose proof (holds_size _ _ _ _ _ _ _ H) as Hs. pose proof (holds_storage _ _ _ _ _ _ _ H) as Hb.
  assert (An : a < n) by exact (lookup_below _ _ _ _ B L).
  frame_enter fb_reserve. cbn. apply wp_chain.
  eapply wp_hinto_size_gives; [exact G | exact Wk |]. cbn. apply wp_local_plain; [discriminate|]. cbn. go.
  eapply wp_compare_sizes; [exact Wk | exact W1 | reflexivity |]. cbn. go.
  unfold reserve_window. destruct (Z.leb_spec (Z.of_nat k) (Z.of_nat cap)) as [Le|Gt]; cbn; go.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. left. split; [lia | reflexivity].
  - member_call. cbn.
    eapply wp_mono; [exact (frame_allocate_indexed refuse t width ((n, Cell 0 (VSize k)) :: M) (S n) a (RLoc (at_cell n)) k W
        ltac:(apply below_cons; [eapply below_later; [exact B | lia] | lia]) ltac:(lia) ltac:(cbn; apply fetch_top) Wk) | |
      intros [M3 n3] e [R [Hm3 [Hn3 Ae]]]; cbn in Hm3, Hn3; subst M3; cbn;
      split; [reflexivity|]; split; [eapply wider_window; [exact R | cbn; lia | cbn; lia]|]; split; [lia|]; split; [reflexivity | exact Ae]].
    intros [M3 n3] v [R [Mk [Hn3 [b' [Hb1 [Hb2 [Hm3 ->]]]]]]]. cbn in Hn3, Hb1, Hb2, Hm3. subst M3. go.
    member_call. cbn.
    eapply wp_mono; [eapply (frame_relocate_spec refuse t width _ _ a data xs cap (at_cell n3) (at_cell n) b' 0
        (List.repeat vacant (k - List.length xs)) k W);
      [ eapply holds_moved; [exact H | look; reflexivity
        | intros b0 E0; subst data; destruct Hb as [_ [gb0 Lb0]]; pose proof (lookup_below _ _ _ _ B Lb0); look; reflexivity]
      | apply below_cons; [apply below_cons; [apply below_app; [eapply below_later; [exact B | lia] | lia] | lia] | lia]
      | apply fetch_top
      | rewrite fetch_cons_other by (cbn; lia); apply fetch_top
      | look; rewrite <- repeat_app; replace (List.length xs + (k - List.length xs)) with k by lia; reflexivity
      | lia
      | destruct data as [b0|]; [| discriminate]; destruct Hb as [_ [gb0 Lb0]];
        pose proof (lookup_below _ _ _ _ B Lb0); intros E0; injection E0 as ->; lia
      | rewrite repeat_length; lia
      | exact Mk ] | | intros ? ? []].
    intros [M4 n4] v [-> [Hn4 Hm4]]. cbn in Hn4, Hm4. subst M4.
    destruct data as [b|].
    + destruct Hb as [Ab [gb Lb]]. assert (Bb : b < n) by exact (lookup_below _ _ _ _ B Lb).
      go. norm. cbn. split; [reflexivity|]. go.
      split; [reflexivity|]. split; [eapply wider_window; [exact R | cbn; lia | cbn; lia]|]. split; [reflexivity|]. split; [lia|]. right. split; [lia|].
      split; [exact Mk|]. exists b'. split; [lia|]. unfold moved_to.
      assert (D : b <> a /\ b <> b' /\ exists d, lookup b M = Some d) by (split; [exact Ab|]; split; [lia | eexists; exact Lb]).
      exact (relocated_memory M a (Some b) b' _ _ _ _ L (lookup_none_below n M b' B ltac:(lia)) ltac:(lia) D).
    + go. norm. cbn. split; [reflexivity|]. go.
      split; [reflexivity|]. split; [eapply wider_window; [exact R | cbn; lia | cbn; lia]|]. split; [reflexivity|]. split; [lia|]. right. split; [lia|].
      split; [exact Mk|]. exists b'. split; [lia|]. unfold moved_to.
      exact (relocated_memory M a None b' _ _ _ _ L (lookup_none_below n M b' B ltac:(lia)) ltac:(lia) I).
Qed.

Theorem frame_reserve_recorded : forall refuse t width M n a data xs cap r k,
  sizeof_ok width -> holds t width M a data xs cap -> below n M -> gives M r (VSize k) -> word k ->
  wp (frame_run refuse t width fb_reserve [RLoc (at_cell a); r])
     (fun s v => reserve_result refuse t width cap k None /\ v = RVal VUnit /\ n <= next s /\
        (k <= cap /\ memory s = M \/
         cap < k /\ (Z.of_nat k <= max_frame width)%Z /\ exists b', n <= b' < next s /\ memory s = moved_to t M a data b' xs k))
     (fun s e => reserve_result refuse t width cap k (Some e) /\ n <= next s /\ memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E t width M n a data xs cap r k W H B G K.
  eapply wp_mono; [exact (frame_reserve_indexed E t width M n a data xs cap r k W H B G K)| |].
  - intros s v [R [U [N P]]]. split; [eapply reserve_window_result; exact R|]. auto with arith.
  - intros s e [R [N P]]. split; [eapply reserve_window_result; exact R|]. auto with arith.
Qed.

Theorem frame_reserve_spec : forall refuse t width M n a data xs cap r k,
  sizeof_ok width -> holds t width M a data xs cap -> below n M -> gives M r (VSize k) -> word k ->
  wp (frame_run refuse t width fb_reserve [RLoc (at_cell a); r])
     (fun s v => v = RVal VUnit /\ n <= next s /\
        (k <= cap /\ memory s = M \/
         cap < k /\ (Z.of_nat k <= max_frame width)%Z /\ exists b', n <= b' < next s /\ memory s = moved_to t M a data b' xs k))
     (fun s e => n <= next s /\ memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E t width M n a data xs cap r k W H B G K.
  eapply wp_mono; [exact (frame_reserve_recorded E t width M n a data xs cap r k W H B G K)| |];
    intros s v [_ P]; exact P.
Qed.

(* push_back(const T&) and push_back(T&&) are append. *)
Theorem frame_push_copy_indexed : forall refuse t width M n a data xs cap q x,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  fetch M q = Some x -> copying x <> CopyMoved -> settled kernel_layout t x ->
  wp (frame_run refuse t width fb_push_copy [RLoc (at_cell a); RLoc q])
     (fun s v => append_window refuse t width cap (S (List.length xs)) (RLoc q) x n (next s) None /\ v = RVal VUnit /\ n <= next s /\
        (List.length xs < cap /\ memory s = stored t M a data (xs ++ [x]) cap \/
         List.length xs = cap /\ (Z.of_nat (S (List.length xs)) <= max_frame width)%Z /\
         exists b', n <= b' < next s /\ memory s = grown t M a data b' (xs ++ [x])))
     (fun s e => append_window refuse t width cap (S (List.length xs)) (RLoc q) x n (next s) (Some e) /\ n <= next s /\ memory s = M /\ throws (RLoc q) x e) (State M n).
Proof.
  intros refuse t width M n a data xs cap q x W H B F C Sx.
  destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  frame_enter fb_push_copy. cbn. go. member_call. cbn.
  eapply wp_mono; [exact (frame_append_indexed refuse t width M n a data xs cap (RLoc q) x M W H B
                            (conj F (conj C eq_refl)) Sx I) | |].
  - intros s v [R [-> P]]. go. split; [exact R|]. split; [reflexivity | exact P].
  - intros s e P. exact P.
Qed.

Theorem frame_push_copy_recorded : forall refuse t width M n a data xs cap q x,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  fetch M q = Some x -> copying x <> CopyMoved -> settled kernel_layout t x ->
  wp (frame_run refuse t width fb_push_copy [RLoc (at_cell a); RLoc q])
     (fun s v => append_result refuse t width cap (S (List.length xs)) (RLoc q) x None /\ v = RVal VUnit /\ n <= next s /\
        (List.length xs < cap /\ memory s = stored t M a data (xs ++ [x]) cap \/
         List.length xs = cap /\ (Z.of_nat (S (List.length xs)) <= max_frame width)%Z /\
         exists b', n <= b' < next s /\ memory s = grown t M a data b' (xs ++ [x])))
     (fun s e => append_result refuse t width cap (S (List.length xs)) (RLoc q) x (Some e) /\ n <= next s /\ memory s = M /\ throws (RLoc q) x e) (State M n).
Proof.
  intros E t width M n a data xs cap q x W H B F C Sx.
  eapply wp_mono; [exact (frame_push_copy_indexed E t width M n a data xs cap q x W H B F C Sx)| |].
  all: intros s v [R P]; split; [eapply append_window_result; exact R|exact P].
Qed.
Theorem frame_push_copy_spec : forall refuse t width M n a data xs cap q x,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  fetch M q = Some x -> copying x <> CopyMoved -> settled kernel_layout t x ->
  wp (frame_run refuse t width fb_push_copy [RLoc (at_cell a); RLoc q])
     (fun s v => v = RVal VUnit /\ n <= next s /\
        (List.length xs < cap /\ memory s = stored t M a data (xs ++ [x]) cap \/
         List.length xs = cap /\ (Z.of_nat (S (List.length xs)) <= max_frame width)%Z /\
         exists b', n <= b' < next s /\ memory s = grown t M a data b' (xs ++ [x])))
     (fun s e => n <= next s /\ memory s = M /\ throws (RLoc q) x e) (State M n).
Proof.
  intros E t width M n a data xs cap q x W H B F C Sx.
  eapply wp_mono; [exact (frame_push_copy_recorded E t width M n a data xs cap q x W H B F C Sx)| |];
    intros s v [_ P]; exact P.
Qed.

Theorem frame_push_move_indexed : forall refuse t width M n a data xs cap q x M1,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  taken (RMove q) x M M1 -> settled kernel_layout t x -> keeps (RMove q) a data ->
  wp (frame_run refuse t width fb_push_move [RLoc (at_cell a); RMove q])
     (fun s v => append_window refuse t width cap (S (List.length xs)) (RMove q) x n (next s) None /\ v = RVal VUnit /\ n <= next s /\
        (List.length xs < cap /\ memory s = stored t M1 a data (xs ++ [x]) cap \/
         List.length xs = cap /\ (Z.of_nat (S (List.length xs)) <= max_frame width)%Z /\
         exists b', n <= b' < next s /\ memory s = grown t M1 a data b' (xs ++ [x])))
     (fun s e => append_window refuse t width cap (S (List.length xs)) (RMove q) x n (next s) (Some e) /\ n <= next s /\ memory s = M /\ throws (RMove q) x e) (State M n).
Proof.
  intros refuse t width M n a data xs cap q x M1 W H B T Sx K.
  destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  frame_enter fb_push_move. cbn. go. member_call. cbn.
  eapply wp_mono; [exact (frame_append_indexed refuse t width M n a data xs cap (RMove q) x M1 W H B T Sx K) | |].
  - intros s v [R [-> P]]. go. split; [exact R|]. split; [reflexivity | exact P].
  - intros s e P. exact P.
Qed.


Theorem frame_push_move_recorded : forall refuse t width M n a data xs cap q x M1,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  taken (RMove q) x M M1 -> settled kernel_layout t x -> keeps (RMove q) a data ->
  wp (frame_run refuse t width fb_push_move [RLoc (at_cell a); RMove q])
     (fun s v => append_result refuse t width cap (S (List.length xs)) (RMove q) x None /\ v = RVal VUnit /\ n <= next s /\
        (List.length xs < cap /\ memory s = stored t M1 a data (xs ++ [x]) cap \/
         List.length xs = cap /\ (Z.of_nat (S (List.length xs)) <= max_frame width)%Z /\
         exists b', n <= b' < next s /\ memory s = grown t M1 a data b' (xs ++ [x])))
     (fun s e => append_result refuse t width cap (S (List.length xs)) (RMove q) x (Some e) /\ n <= next s /\ memory s = M /\ throws (RMove q) x e) (State M n).
Proof.
  intros E t width M n a data xs cap q x M1 W H B T Sx K.
  eapply wp_mono; [exact (frame_push_move_indexed E t width M n a data xs cap q x M1 W H B T Sx K)| |].
  all: intros s v [R P]; split; [eapply append_window_result; exact R|exact P].
Qed.
Theorem frame_push_move_spec : forall refuse t width M n a data xs cap q x M1,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  taken (RMove q) x M M1 -> settled kernel_layout t x -> keeps (RMove q) a data ->
  wp (frame_run refuse t width fb_push_move [RLoc (at_cell a); RMove q])
     (fun s v => v = RVal VUnit /\ n <= next s /\
        (List.length xs < cap /\ memory s = stored t M1 a data (xs ++ [x]) cap \/
         List.length xs = cap /\ (Z.of_nat (S (List.length xs)) <= max_frame width)%Z /\
         exists b', n <= b' < next s /\ memory s = grown t M1 a data b' (xs ++ [x])))
     (fun s e => n <= next s /\ memory s = M /\ throws (RMove q) x e) (State M n).
Proof.
  intros E t width M n a data xs cap q x M1 W H B T Sx K.
  eapply wp_mono; [exact (frame_push_move_recorded E t width M n a data xs cap q x M1 W H B T Sx K)| |];
    intros s v [_ P]; exact P.
Qed.

(* Every member function that changes the buffer leaves it a representation again. *)
Lemma appended_holds : forall t width M1 n a data xs cap x s,
  holds t width M1 a data xs cap -> below n M1 -> settled kernel_layout t x ->
  (List.length xs < cap /\ memory s = stored t M1 a data (xs ++ [x]) cap \/
   List.length xs = cap /\ (Z.of_nat (S (List.length xs)) <= max_frame width)%Z /\
   exists b', n <= b' < next s /\ memory s = grown t M1 a data b' (xs ++ [x])) ->
  exists data' cap', holds t width (memory s) a data' (xs ++ [x]) cap'.
Proof.
  intros t width M1 n a data xs cap x s H B Sx [[Lt Hm] | [Eq [Mk [b' [Nb Hm]]]]]; rewrite Hm.
  - exists data, cap. eapply stored_holds; [exact H | rewrite length_app; cbn; lia |].
    apply Forall_app. split; [exact (holds_elements _ _ _ _ _ _ _ H) | constructor; auto].
  - exists (Some b'), (S (List.length xs)). eapply grown_holds; [exact H | exact B | lia | exact Sx | exact Mk].
Qed.
Corollary frame_append_keeps : forall refuse t width M n a data xs cap r x M1,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  taken r x M M1 -> settled kernel_layout t x -> keeps r a data ->
  wp (frame_run refuse t width fb_append [RLoc (at_cell a); r])
     (fun s v => v = RVal VUnit /\ exists data' cap', holds t width (memory s) a data' (xs ++ [x]) cap')
     (fun s e => memory s = M /\ throws r x e) (State M n).
Proof.
  intros refuse t width M n a data xs cap r x M1 W H B T Sx K. destruct (taken_keeps _ _ _ _ _ _ T K) as [LA LB].
  eapply wp_mono; [exact (frame_append_spec refuse t width M n a data xs cap r x M1 W H B T Sx K) | |].
  - intros s v [R [_ P]]. split; [exact R|].
    exact (appended_holds _ _ _ _ _ _ _ _ _ _ (holds_moved _ _ _ _ _ _ _ _ H LA LB) (taken_below _ _ _ _ _ T B) Sx P).
  - intros s e [_ P]. exact P.
Qed.
Corollary frame_push_copy_keeps : forall refuse t width M n a data xs cap q x,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  fetch M q = Some x -> copying x <> CopyMoved -> settled kernel_layout t x ->
  wp (frame_run refuse t width fb_push_copy [RLoc (at_cell a); RLoc q])
     (fun s v => v = RVal VUnit /\ exists data' cap', holds t width (memory s) a data' (xs ++ [x]) cap')
     (fun s e => memory s = M /\ throws (RLoc q) x e) (State M n).
Proof.
  intros refuse t width M n a data xs cap q x W H B F C Sx.
  eapply wp_mono; [exact (frame_push_copy_spec refuse t width M n a data xs cap q x W H B F C Sx) | |].
  - intros s v [R [_ P]]. split; [exact R|]. exact (appended_holds _ _ _ _ _ _ _ _ _ _ H B Sx P).
  - intros s e [_ P]. exact P.
Qed.
Corollary frame_push_move_keeps : forall refuse t width M n a data xs cap q x M1,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  taken (RMove q) x M M1 -> settled kernel_layout t x -> keeps (RMove q) a data ->
  wp (frame_run refuse t width fb_push_move [RLoc (at_cell a); RMove q])
     (fun s v => v = RVal VUnit /\ exists data' cap', holds t width (memory s) a data' (xs ++ [x]) cap')
     (fun s e => memory s = M /\ throws (RMove q) x e) (State M n).
Proof.
  intros refuse t width M n a data xs cap q x M1 W H B T Sx K. destruct (taken_keeps _ _ _ _ _ _ T K) as [LA LB].
  eapply wp_mono; [exact (frame_push_move_spec refuse t width M n a data xs cap q x M1 W H B T Sx K) | |].
  - intros s v [R [_ P]]. split; [exact R|].
    exact (appended_holds _ _ _ _ _ _ _ _ _ _ (holds_moved _ _ _ _ _ _ _ _ H LA LB) (taken_below _ _ _ _ _ T B) Sx P).
  - intros s e [_ P]. exact P.
Qed.
Corollary frame_reserve_keeps : forall refuse t width M n a data xs cap r k,
  sizeof_ok width -> holds t width M a data xs cap -> below n M -> gives M r (VSize k) -> word k ->
  wp (frame_run refuse t width fb_reserve [RLoc (at_cell a); r])
     (fun s v => v = RVal VUnit /\ exists data' cap', holds t width (memory s) a data' xs cap' /\ k <= cap')
     (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros refuse t width M n a data xs cap r k W H B G Wk.
  eapply wp_mono; [exact (frame_reserve_spec refuse t width M n a data xs cap r k W H B G Wk) | |].
  - intros s v [R [_ [[Le Hm] | [Lt [Mk [b' [Nb Hm]]]]]]]; (split; [exact R | rewrite Hm]).
    + exists data, cap. split; [exact H | exact Le].
    + exists (Some b'), k. split; [| lia].
      eapply moved_to_holds; [exact H | exact B | lia | pose proof (holds_size _ _ _ _ _ _ _ H); lia | exact Mk | exact (holds_elements _ _ _ _ _ _ _ H)].
  - intros s e [_ P]. exact P.
Qed.
Corollary frame_pop_back_keeps : forall refuse t width M n a data xs cap,
  sizeof_ok width -> holds t width M a data xs cap ->
  wp (frame_run refuse t width fb_pop_back [RLoc (at_cell a)])
     (fun s r => r = RVal VUnit /\ xs <> [] /\ holds t width (memory s) a data (removelast xs) cap)
     (fun s e => memory s = M /\ e = OtherException /\ xs = []) (State M n).
Proof.
  intros refuse t width M n a data xs cap W H.
  eapply wp_mono; [exact (frame_pop_back_spec refuse t width M n a data xs cap W H) | | auto].
  intros s r [R [N Hm]]. split; [exact R|]. split; [exact N|]. rewrite Hm.
  destruct (snoc_cases _ xs) as [->|[ys [y ->]]]; [contradiction|]. rewrite removelast_last.
  pose proof (holds_size _ _ _ _ _ _ _ H) as Sz. pose proof (holds_elements _ _ _ _ _ _ _ H) as F.
  rewrite length_app in Sz. apply Forall_app in F. destruct F as [F _].
  eapply stored_holds; [exact H | cbn in Sz; lia | exact F].
Qed.
Corollary frame_clear_keeps : forall refuse t width M n a data xs cap,
  sizeof_ok width -> holds t width M a data xs cap ->
  wp (frame_run refuse t width fb_clear [RLoc (at_cell a)])
     (fun s r => r = RVal VUnit /\ holds t width (memory s) a data [] cap) (fun _ _ => False) (State M n).
Proof.
  intros refuse t width M n a data xs cap W H.
  eapply wp_mono; [exact (frame_clear_spec refuse t width M n a data xs cap W H) | | auto].
  intros s r [R Hm]. split; [exact R|]. rewrite Hm. eapply stored_holds; [exact H | cbn; lia | constructor].
Qed.
