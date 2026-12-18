(* FrameBuffer::append from its source: the growth step of push_back. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelFrameBuffer.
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

(* append(value): construct at the end, growing to exactly size_ + 1 first when full. *)
(* A copied element can request its own storage after the array has
   been allocated. A move consumes only its source. *)
Definition into_result (E : platform) n r x : option exception_kind :=
  match r with
  | RLoc _ =>
      match copying x with
      | CopyOk => if owns_storage x then serve E n 0 (copy_needs x) else None
      | CopyEmptyBox =>
          match serve E n 0 (copy_needs x) with
          | Some e => Some e
          | None => Some InvalidBoxFailure
          end
      | CopyMoved => None
      end
  | _ => None
  end.

(* A copy which acquires storage consumes one allocator counter even
   when a request fails. Neither a move nor a scalar copy consumes one. *)
Definition copy_tick r x : nat :=
  match r with
  | RLoc _ =>
      match copying x with
      | CopyOk => if owns_storage x then 1 else 0
      | CopyEmptyBox => 1
      | CopyMoved => 0
      end
  | _ => 0
  end.

Lemma wp_into_indexed : forall E layout t r x M M1 (Q : state -> value -> Prop) (X : state -> exception_kind -> Prop) n,
  taken r x M M1 -> settled layout t x ->
  (forall m, m = n + copy_tick r x -> into_result E n r x = None -> Q (State M1 m) x) ->
  (forall m e, m = n + copy_tick r x -> throws r x e -> into_result E n r x = Some e -> X (State M m) e) ->
  wp (into E layout t r) Q X (State M n).
Proof.
  intros E layout t [v|q|q] x M M1 Q X n T Sx HQ HX; cbn [taken] in T; [contradiction | |].
  - destruct T as [F [C ->]]. rewrite into_plain by exact (proj1 Sx). apply wp_chain.
    unfold obtain. apply wp_chain. eapply wp_load; [exact F | exact (proj1 (proj1 (proj2 Sx)))|].
    unfold copy, into_result, copy_tick in *. destruct (copying x) eqn:Cx; [| |contradiction].
    + destruct (owns_storage x).
      * apply wp_chain. apply wp_acquire_exact.
        -- intros R. apply wp_ret. rewrite initialize_settled by exact Sx. apply wp_ret, HQ; [lia|exact R].
        -- intros e R. apply HX; [lia|left; exact (serve_kind _ _ _ _ _ R)|exact R].
      * apply wp_ret. rewrite initialize_settled by exact Sx. apply wp_ret, HQ; [lia|reflexivity].
    + apply wp_chain. apply wp_acquire_exact.
      * intros R. apply wp_raise, HX; [lia | right; auto|rewrite R; reflexivity].
      * intros e R. apply HX; [lia |left; exact (serve_kind _ _ _ _ _ R)|rewrite R; reflexivity].
  - destruct T as [F A]. eapply wp_into_move; [exact F|exact Sx|]. destruct (is_scalar x).
    + subst. apply HQ; [cbn; lia|reflexivity].
    + exists M1. split; [exact A|]. apply HQ; [cbn; lia|reflexivity].
Qed.

Lemma wp_into_recorded : forall E layout t r x M M1 (Q : state -> value -> Prop) (X : state -> exception_kind -> Prop) n,
  taken r x M M1 -> settled layout t x ->
  (forall m, n <= m <= S n -> into_result E n r x = None -> Q (State M1 m) x) ->
  (forall m e, n <= m <= S n -> throws r x e -> into_result E n r x = Some e -> X (State M m) e) ->
  wp (into E layout t r) Q X (State M n).
Proof.
  intros E layout t r x M M1 Q X n T Sx HQ HX.
  assert (L : copy_tick r x <= 1).
  { unfold copy_tick. destruct r; try lia. destruct (copying x); try lia. destruct (owns_storage x); lia. }
  eapply wp_into_indexed; [exact T|exact Sx|intros m Eq|intros m e Eq].
  - apply HQ. lia.
  - apply HX. lia.
Qed.

Definition append_result (E : platform) t width cap k r x out : Prop :=
  exists a, reserve_result E t width cap k a /\
  match a with
  | Some e => out = Some e
  | None => exists j, into_result E j r x = out
  end.

(* The array request, if any, is strictly before the construction of
   the element at j. Neither request can borrow another call's result. *)
Definition append_window E t width cap k r x start stop out : Prop :=
  exists j a, start <= j /\ j <= stop /\
    (if (Z.of_nat k <=? Z.of_nat cap)%Z then a = None
     else slots_window E t width k start j a) /\
    match a with
    | Some e => out = Some e
    | None => j + copy_tick r x <= stop /\ into_result E j r x = out
    end.

Lemma append_window_result : forall E t width cap k r x start stop out,
  append_window E t width cap k r x start stop out -> append_result E t width cap k r x out.
Proof.
  intros E t width cap k r x start stop out [j [a [_ [_ [R H]]]]].
  exists a. split.
  - unfold reserve_result. destruct (Z.of_nat k <=? Z.of_nat cap)%Z; [exact R|].
    eapply slots_window_result. exact R.
  - destruct a; [exact H|]. exists j. exact (proj2 H).
Qed.

Lemma slots_enclosed : forall E t width k start j out lo hi,
  slots_window E t width k start j out -> lo <= start -> j <= hi -> slots_window E t width k lo hi out.
Proof.
  intros E t width k start j out lo hi. unfold slots_window.
  destruct (max_frame width <? Z.of_nat k)%Z; [auto|].
  intros [i [I R]] L H. exists i. split; [lia|exact R].
Qed.

Local Ltac no_growth Res :=
  lazymatch type of Res with
  | into_result _ ?index _ _ = _ =>
      exists index, None; split; [lia|]; split; [cbn; lia|]; split;
      [rewrite (proj2 (Z.leb_le _ _)) by lia; reflexivity | split; [cbn [next copy_tick]; lia|exact Res]]
  end.
Local Ltac full :=
  rewrite (proj2 (Z.leb_gt _ _)) by lia.

Theorem frame_append_indexed : forall refuse t width M n a data xs cap r x M1,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  taken r x M M1 -> settled kernel_layout t x -> keeps r a data ->
  wp (frame_run refuse t width fb_append [RLoc (at_cell a); r])
     (fun s v => append_window refuse t width cap (S (List.length xs)) r x n (next s) None /\ v = RVal VUnit /\ n <= next s /\
        (List.length xs < cap /\ memory s = stored t M1 a data (xs ++ [x]) cap \/
         List.length xs = cap /\ (Z.of_nat (S (List.length xs)) <= max_frame width)%Z /\
         exists b', n <= b' < next s /\ memory s = grown t M1 a data b' (xs ++ [x])))
     (fun s e => append_window refuse t width cap (S (List.length xs)) r x n (next s) (Some e) /\ n <= next s /\ memory s = M /\ throws r x e) (State M n).
Proof.
  intros refuse t width M n a data xs cap r x M1 W H B T Sx K.
  destruct (holds_word _ _ _ _ _ _ _ W H) as [W1 [W2 [W3 W4]]]. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  pose proof (holds_size _ _ _ _ _ _ _ H) as Hs. pose proof (holds_storage _ _ _ _ _ _ _ H) as Hb.
  pose proof (holds_max _ _ _ _ _ _ _ H) as Hm. pose proof (max_frame_word _ W) as Mw. pose proof (max_frame_nonneg _ W) as Mp.
  assert (An : a < n) by exact (lookup_below _ _ _ _ B L).
  assert (Sn : source r < n) by
    (destruct r; cbn in T; [contradiction | | ]; destruct T as [F _]; eapply fetch_root; eauto).
  destruct (taken_keeps _ _ _ _ _ _ T K) as [LA LB]. pose proof (taken_below _ _ _ _ _ T B) as B1.
  assert (La1 : lookup a M1 = Some (Cell g (frame data (List.length xs) cap))) by (rewrite LA; exact L).
  destruct r as [v|q|q]; [contradiction | |].
  all: frame_enter fb_append; cbn; go.
  all: eapply wp_compare_sizes; [exact W3 | exact W1 | reflexivity |]; cbn; go.
  all: destruct (Z.ltb_spec (Z.of_nat (List.length xs)) (Z.of_nat cap)) as [Lt|Ge]; cbn; go.
  1, 3: (destruct data as [b|]; [|cbn in Hb; lia]; destruct Hb as [Ab [gb Lb]];
    assert (Bb : b < n) by exact (lookup_below _ _ _ _ B Lb);
    cbn; eapply wp_offset; [look; reflexivity | len |];
    replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length xs))) with (List.length xs) by lia; go;
    rewrite (slots_vacant t xs cap) in Lb by lia;
    eapply wp_construct_slot; [look; reflexivity | len |];
    (eapply wp_into_indexed; [exact T | exact Sx | intros m Hm' Res | intros m e Hm' Ht Res]; cbn [copy_tick] in Hm');
    [ do 3 eexists; split; [cbn [memory]; rewrite LB by reflexivity; exact Lb |];
      split; [apply nth_error_app_at |]; split; [apply list_set_app |]; cbn [memory next]; go;
      eapply wp_increment_put; [look; reflexivity | reflexivity | exact W4 | reflexivity |]; go;
      cbn; split; [no_growth Res|]; split; [reflexivity |]; split; [lia |]; left; split; [lia |];
      unfold stored; rewrite (put_swap a b) by auto; rewrite slots_snoc, length_app, Nat.add_1_r; reflexivity
    | cbn; split; [no_growth Res|]; split; [lia |]; split; [reflexivity | exact Ht] ]).
  (* Full: check max_size, allocate size_ + 1, construct the new element, then relocate. *)
  all: assert (Ec : List.length xs = cap) by lia.
  all: member_call; cbn.
  all: eapply wp_mono; [exact (frame_max_size_spec refuse t width M n W) | | intros ? ? []].
  all: intros [M2 n2] v [Hm2 [Hn2 ->]]; cbn in Hm2, Hn2; subst M2; go.
  all: eapply wp_compare_ints; [reflexivity | apply in_kind_size; exact W3 | apply in_range; cbn; lia | reflexivity |]; cbn; go.
  all: destruct (Z.eqb_spec (Z.of_nat (List.length xs)) (max_frame width)) as [Eq|Ne]; cbn; go.
  1, 3: (cbn; split; [exists n, (Some (ArrayLengthFailure None)); split; [apply Nat.le_refl|]; split; [cbn; lia|]; split; [full; unfold slots_window; rewrite (proj2 (Z.ltb_lt _ _)) by lia; reflexivity | reflexivity] |]; split; [lia|]; split; [reflexivity|]; cbn; first [reflexivity | left; reflexivity]).
  all: eapply wp_arith_ints; [eapply arith_exact; [reflexivity | apply in_kind_size; exact W3 | apply in_range; cbn; lia
    | reflexivity | replace (Z.of_nat (List.length xs) + 1)%Z with (Z.of_nat (S (List.length xs))) by lia;
      apply in_kind_size; exact W4 | discriminate] | exact I |].
  all: cbv beta; go.
  all: eapply (wp_hinto_size_gives _ _ _ (S (List.length xs))); [cbn [gives]; unfold VSize; f_equal; lia | exact W4 |]; go.
  all: member_call; cbn.
  all: (eapply wp_mono; [exact (frame_allocate_indexed refuse t width ((n2, Cell 0 (VSize (S (List.length xs)))) :: M) (S n2) a
          (RLoc (at_cell n2)) (S (List.length xs)) W ltac:(apply below_cons; [eapply below_later; [exact B | lia] | lia])
          ltac:(lia) ltac:(cbn; apply fetch_top) W4) | |
        intros [M3 n3] e [A [Hm3 [Hn3 Ae]]]; cbn in Hm3, Hn3; subst M3; cbn;
        split; [reflexivity|]; split; [exists n3, (Some e); split; [lia|]; split; [cbn; lia|]; split; [full; eapply slots_enclosed; [exact A|lia|cbn; lia] | reflexivity]|];
        split; [lia|]; split; [reflexivity|]; cbn; auto]).
  all: intros [M3 n3] v [A [Mk [Hn3 [b' [Hb1 [Hb2 [Hm3 ->]]]]]]]; cbn in Hn3, Hb1, Hb2, Hm3; subst M3; go.
  all: eapply wp_offset; [look; reflexivity | len |].
  all: replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length xs))) with (List.length xs) by lia; go.
  all: eapply wp_construct_slot; [look; reflexivity | len |].
  all: (eapply wp_into_indexed; [eapply (taken_frame _ _ _ _ [_; _] [_]); [exact T | apply lookup_pair_none; cbn [source] in *; lia]
        | exact Sx | intros m Hm' Res | intros m e Hm' Ht Res]; cbn [copy_tick] in Hm').
  (* The element throws: the fresh storage is given back and the buffer is as it was. *)
  2, 4: (cbn; go; eapply (wp_deallocate_drop _ b' 0 t (S (List.length xs))); [look; reflexivity |];
         rewrite drop_cons_ne by lia; rewrite drop_cons_ne by lia;
         rewrite drop_app_new by (eapply lookup_none_below; [exact B | lia]); go;
         cbn; split; [reflexivity|]; split; [reflexivity|]; split; [exists (S n3), None; split; [lia|]; split; [cbn; lia|]; split; [full; eapply slots_enclosed; [exact A|lia|cbn; lia]|]; split; [cbn [next copy_tick]; lia|exact Res]|];
         split; [lia|]; split; [reflexivity | exact Ht]).
  all: do 3 eexists; split; [cbn [memory app]; look; reflexivity |].
  all: split; [apply nth_error_repeat_snoc |]; split; [apply list_set_repeat_snoc |].
  all: cbn [memory next app]; rewrite put_cons_ne by lia; rewrite put_cons_ne by lia;
       rewrite put_app_new by (eapply lookup_none_below; [exact B1 | lia]); go.
  all: member_call; cbn.
  all: (eapply wp_mono; [eapply (frame_relocate_spec refuse t width _ _ a data xs cap (at_cell n3) (at_cell n2) b' 0 [x]
          (S (List.length xs)) W);
          [ eapply holds_moved; [exact H | look; reflexivity
            | intros b0 E0; subst data; destruct Hb as [_ [gb0 Lb0]]; pose proof (lookup_below _ _ _ _ B Lb0);
              assert (Lb0' : lookup b0 M1 = Some (Cell gb0 (slots t xs cap))) by (rewrite (LB b0 eq_refl); exact Lb0);
              look; reflexivity]
          | apply below_cons; [apply below_cons; [apply below_app; [eapply below_later; [exact B1 | lia] | lia] | lia] | lia]
          | apply fetch_top
          | rewrite fetch_cons_other by (cbn; lia); apply fetch_top
          | look; reflexivity
          | lia
          | destruct data as [b0|]; [| discriminate]; destruct Hb as [_ [gb0 Lb0]];
            pose proof (lookup_below _ _ _ _ B Lb0); intros E0; injection E0 as ->; lia
          | cbn; lia
          | exact Mk ] | | intros ? ? []]).
  all: intros [M4 n4] v [-> [Hn4 Hm4]]; cbn in Hn4, Hm4; subst M4.
  all: destruct data as [b|].
  1, 3: (destruct Hb as [Ab [gb Lb]]; assert (Bb : b < n) by exact (lookup_below _ _ _ _ B Lb);
            assert (Lb1 : lookup b M1 = Some (Cell gb (slots t xs cap))) by (rewrite (LB b eq_refl); exact Lb)).
  all: norm; go.
  all: eapply wp_increment_put; [look; reflexivity | reflexivity | exact W4 | reflexivity |].
  all: norm; go.
  all: split; [reflexivity|]; split; [reflexivity|]; go.
  all: split; [exists (S n3), None; split; [lia|]; split; [cbn; lia|]; split; [full; eapply slots_enclosed; [exact A|lia|cbn; lia]|]; split; [cbn [next copy_tick]; lia|exact Res]|]; split; [reflexivity|]; split; [lia|]; right; split; [lia|]; split; [exact Mk|];
       exists b'; split; [lia|].
  all: unfold grown; rewrite length_app; cbn [List.length]; rewrite Nat.add_1_r.
  all: lazymatch goal with
       | |- context [drop ?b _] =>
           assert (D : b <> a /\ b <> b' /\ exists d, lookup b M1 = Some d)
             by (split; [assumption|]; split; [lia | eexists; eassumption]);
           exact (relocated_memory M1 a (Some b) b' _ _ _ _ La1 (lookup_none_below n M1 b' B1 ltac:(lia)) ltac:(lia) D)
       | _ => exact (relocated_memory M1 a None b' _ _ _ _ La1 (lookup_none_below n M1 b' B1 ltac:(lia)) ltac:(lia) I)
       end.
Qed.

Theorem frame_append_recorded : forall refuse t width M n a data xs cap r x M1,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  taken r x M M1 -> settled kernel_layout t x -> keeps r a data ->
  wp (frame_run refuse t width fb_append [RLoc (at_cell a); r])
     (fun s v => append_result refuse t width cap (S (List.length xs)) r x None /\ v = RVal VUnit /\ n <= next s /\
        (List.length xs < cap /\ memory s = stored t M1 a data (xs ++ [x]) cap \/
         List.length xs = cap /\ (Z.of_nat (S (List.length xs)) <= max_frame width)%Z /\
         exists b', n <= b' < next s /\ memory s = grown t M1 a data b' (xs ++ [x])))
     (fun s e => append_result refuse t width cap (S (List.length xs)) r x (Some e) /\ n <= next s /\ memory s = M /\ throws r x e) (State M n).
Proof.
  intros E t width M n a data xs cap r x M1 W H B T Sx K.
  eapply wp_mono; [exact (frame_append_indexed E t width M n a data xs cap r x M1 W H B T Sx K)| |].
  all: intros s v [R P]; split; [eapply append_window_result; exact R|exact P].
Qed.

Theorem frame_append_spec : forall refuse t width M n a data xs cap r x M1,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  taken r x M M1 -> settled kernel_layout t x -> keeps r a data ->
  wp (frame_run refuse t width fb_append [RLoc (at_cell a); r])
     (fun s v => v = RVal VUnit /\ n <= next s /\
        (List.length xs < cap /\ memory s = stored t M1 a data (xs ++ [x]) cap \/
         List.length xs = cap /\ (Z.of_nat (S (List.length xs)) <= max_frame width)%Z /\
         exists b', n <= b' < next s /\ memory s = grown t M1 a data b' (xs ++ [x])))
     (fun s e => n <= next s /\ memory s = M /\ throws r x e) (State M n).
Proof.
  intros E t width M n a data xs cap r x M1 W H B T Sx K.
  eapply wp_mono; [exact (frame_append_recorded E t width M n a data xs cap r x M1 W H B T Sx K)| |];
    intros s v [_ P]; exact P.
Qed.
