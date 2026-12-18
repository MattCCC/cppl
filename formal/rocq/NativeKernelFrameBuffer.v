(* FrameBuffer from its source: run by NativeCxxHeap on the trees of
   frame_buffer.hpp in kernel_program, every member function keeps the buffer
   a representation of a list and does to it what the vector operation of
   NativeCxxMachine does, for every element type, element values and pattern
   of allocation failure. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth.
Import ListNotations.
Local Open Scope exec_scope.

Definition frame_file : string := "kernel/include/cppl/kernel/frame_buffer.hpp"%string.
Definition frame_function (name : string) : positive := kernel_named frame_file name 0.
Definition frame_overload (name : string) (nth : nat) : positive := kernel_named frame_file name nth.

Definition fb_destructor := Eval vm_compute in frame_function "FrameBuffer::~".
Definition fb_size := Eval vm_compute in frame_function "FrameBuffer::size".
Definition fb_capacity := Eval vm_compute in frame_function "FrameBuffer::capacity".
Definition fb_data := Eval vm_compute in frame_function "FrameBuffer::data".
Definition fb_index := Eval vm_compute in frame_function "FrameBuffer::operator[]".
Definition fb_max_size := Eval vm_compute in frame_function "FrameBuffer::max_size".
Definition fb_reserve := Eval vm_compute in frame_function "FrameBuffer::reserve".
Definition fb_push_copy := Eval vm_compute in frame_overload "FrameBuffer::push_back" 0.
Definition fb_push_move := Eval vm_compute in frame_overload "FrameBuffer::push_back" 1.
Definition fb_pop_back := Eval vm_compute in frame_function "FrameBuffer::pop_back".
Definition fb_clear := Eval vm_compute in frame_function "FrameBuffer::clear".
Definition fb_allocate := Eval vm_compute in frame_function "FrameBuffer::allocate".
Definition fb_relocate := Eval vm_compute in frame_function "FrameBuffer::relocate".
Definition fb_append := Eval vm_compute in frame_function "FrameBuffer::append".
Definition fb_span := Eval vm_compute in frame_function "FrameBuffer::operator std::span".

Definition s_frame := Eval vm_compute in kernel_sym "FrameBuffer".
Definition s_allocator := Eval vm_compute in kernel_sym "allocator_".
Definition s_data := Eval vm_compute in kernel_sym "data_".
Definition s_size := Eval vm_compute in kernel_sym "size_".
Definition s_capacity := Eval vm_compute in kernel_sym "capacity_".

(* FrameBuffer<T> for an element type t with sizeof(T) = width. *)
Definition frame_run (refuse : platform) (t : rty) (width : Z) : positive -> list rv -> exec rv :=
  heap_run kernel_names kernel_layout refuse [("T"%string, t)] width natural_order kernel_functions.

Lemma natural_steady : forall near far, near <= far -> forall a b,
  follows (fun _ => True) near far (natural_order a b) (natural_order a b).
Proof. intros near far L a b. apply (orders_natural (fun _ => True) near far). Qed.
(* A member function runs as its body. *)
Ltac frame_enter i :=
  unfold frame_run; eapply (wp_heap_enter kernel_names kernel_layout _ _ _ natural_order natural_steady kernel_functions i);
  [vm_compute; reflexivity|].

Definition function_of (i : positive) : func :=
  match table_lookup i kernel_functions with Some f => f | None => Func "" "" false "" false false false [] [] [] TyAuto [] None end.
Ltac function_body i :=
  let f := eval vm_compute in (function_of i) in
  replace (table_lookup i kernel_functions) with (Some f) by (vm_compute; reflexivity).
#[local] Arguments wp : simpl never.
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

(* The object, its storage and the representation. *)
Definition frame (data : option nat) (size cap : nat) : value :=
  VObj s_frame [(s_allocator, VUnit); (s_data, VPtr (option_map (fun b => slot b 0) data));
                (s_size, VSize size); (s_capacity, VSize cap)].
Definition slots (t : rty) (xs : list value) (cap : nat) : value :=
  VVec t (xs ++ List.repeat vacant (cap - List.length xs)).
Definition max_frame (width : Z) : Z := Z.min (2 ^ 63 - 1) ((2 ^ 64 - 1) / width).
Definition sizeof_ok (width : Z) : Prop := (1 <= width <= 2 ^ 64 - 1)%Z.

(* The buffer in cell a holds xs: in storage b, exactly the first length xs
   slots alive, or without storage and capacity. *)
Record holds (t : rty) (width : Z) (M : heap) (a : nat) (data : option nat) (xs : list value) (cap : nat) : Prop := {
  holds_object : exists g, lookup a M = Some (Cell g (frame data (List.length xs) cap));
  holds_size : List.length xs <= cap;
  holds_max : (Z.of_nat cap <= max_frame width)%Z;
  holds_elements : Forall (settled kernel_layout t) xs;
  holds_storage : match data with
                  | None => cap = 0
                  | Some b => b <> a /\ exists g, lookup b M = Some (Cell g (slots t xs cap))
                  end }.

Lemma max_frame_word : forall width, sizeof_ok width -> (max_frame width < 2 ^ 63)%Z.
Proof. intros. unfold max_frame. lia. Qed.
Lemma holds_word : forall t width M a data xs cap, sizeof_ok width -> holds t width M a data xs cap ->
  word cap /\ word (S cap) /\ word (List.length xs) /\ word (S (List.length xs)).
Proof.
  intros t width M a data xs cap W H. pose proof (max_frame_word _ W). pose proof (holds_max _ _ _ _ _ _ _ H).
  pose proof (holds_size _ _ _ _ _ _ _ H). unfold word. repeat split; lia.
Qed.

Lemma wp_hinto_size : forall refuse M q k (Q : state -> value -> Prop) E n,
  fetch M q = Some (VSize k) -> word k -> Q (State M n) (VSize k) ->
  wp (hinto kernel_layout refuse (RInt (KU 64)) (RLoc q)) Q E (State M n).
Proof.
  intros. unfold hinto, hobtain, obtain. apply wp_chain. apply wp_chain. eapply wp_load; [exact H | reflexivity |].
  apply wp_copy_any. unfold copied. cbn. unfold initialize. cbn.
  rewrite convert_in_kind by (apply in_kind_size; exact H0). (first [exact H1 | apply wp_ret; exact H1 | apply wp_raise; exact H1 | (cbv [read]; apply wp_ret; exact H1)]).
Qed.

Lemma wp_hinto_size_gives : forall refuse M r k (Q : state -> value -> Prop) E n,
  gives M r (VSize k) -> word k -> Q (State M n) (VSize k) ->
  wp (hinto kernel_layout refuse (RInt (KU 64)) r) Q E (State M n).
Proof.
  intros refuse M [v|q|q] k Q E n G W H; cbn in G; [subst v | eapply wp_hinto_size; eauto | contradiction].
  unfold hinto, hobtain, obtain. apply wp_chain_ret. unfold initialize. cbn.
  rewrite convert_in_kind by (apply in_kind_size; exact W). (first [exact H | apply wp_ret; exact H | apply wp_raise; exact H | (cbv [read]; apply wp_ret; exact H)]).
Qed.


Lemma lookup_none_below : forall n M b, below n M -> n <= b -> lookup b M = None.
Proof. intros n M b B L. destruct (lookup b M) eqn:E; [|reflexivity]. specialize (B _ _ E). lia. Qed.
Ltac look :=
  repeat (first [ rewrite lookup_cons_eq | rewrite lookup_cons_ne by lia | rewrite lookup_update_other by lia
                | rewrite lookup_put_other by lia | erewrite lookup_put_same by (look; reflexivity)
                | erewrite lookup_update_same by (look; reflexivity)
                | rewrite lookup_drop_other by lia | erewrite lookup_app_old by (look; reflexivity)
                | rewrite lookup_app_new by (eapply lookup_none_below; [eassumption | lia])
                | match goal with Hl : lookup ?x ?m = _ |- context [lookup ?x ?m] => rewrite Hl end ]).
Ltac fetch_tac := cbn [memory]; unfold fetch; cbn [root path version at_cell member slot app current]; look; cbn;
  rewrite ?nth_error_app_at; reflexivity.
Ltac load_tac := eapply wp_load; [fetch_tac | reflexivity |]; cbn.
Ltac go1 :=
  lazymatch goal with
  | |- wp (chain (ret _) _) _ _ _ => apply wp_chain_ret
  | |- wp (chain _ _) _ _ _ => apply wp_chain
  | |- wp (then_ _ _) _ _ _ => apply wp_then
  | |- wp (quiet _) _ _ _ => apply wp_quiet
  | |- wp (ret _) _ _ _ => apply wp_ret
  | |- wp (raise _) _ _ _ => apply wp_raise
  | |- wp (located (RLoc _) _) _ _ _ => apply wp_located
  | |- wp (htruth (RVal (VBool _))) _ _ _ => apply wp_htruth_bool
  | |- wp (load _) _ _ _ => load_tac
  | |- wp (of_option (index_value _)) _ _ _ => eapply wp_of_option; [apply index_size |]
  | |- wp (limit_max (RInt _)) _ _ _ => unfold limit_max
  | |- wp (of_option (Some _)) _ _ _ => eapply wp_of_option; [reflexivity |]
  | |- wp (cast (RInt _) (VInt _ _)) _ _ _ => unfold cast
  | |- wp (hinto _ _ RAny (RVal _)) _ _ _ => apply wp_hinto_value
  | |- wp (hinto _ _ RPtr (RVal _)) _ _ _ => apply wp_hinto_value
  | |- wp (hinto _ _ (RInt (KU 64)) (RVal (VInt (KI 32) _))) _ _ _ => apply wp_hinto_value
  | |- wp (catching _ _) _ _ _ => apply wp_catching
  | |- wp (copy _ (VInt _ _)) _ _ _ => unfold copy
  | |- wp (local (VInt _ _) _) _ _ _ => apply wp_local_plain; [discriminate|]
  | |- wp (local (VPtr _) _) _ _ _ => apply wp_local_plain; [discriminate|]
  | |- wp (local (VSize _) _) _ _ _ => apply wp_local_plain; [discriminate|]
  end.
Ltac go := repeat (first [go1 | progress cbn]; cbn).
(* A call of a member function: the object, which is this one, and its class. *)
Lemma wp_this : forall a (Q : state -> place -> Prop) E s, Q s (at_cell a) -> wp (pointed (VPtr (Some (at_cell a)))) Q E s.
Proof. intros. apply wp_ret. assumption. Qed.
Lemma wp_member : forall call c i a args fs M n (Q : state -> rv -> Prop) E, fetch M (at_cell a) = Some (VObj c fs) ->
  wp (call i (RLoc (at_cell a) :: args)) Q E (State M n) -> wp (call_member call c i (RLoc (at_cell a)) args) Q E (State M n).
Proof.
  intros. unfold call_member. apply wp_chain. eapply wp_peek; [exact H|]. cbv beta iota. rewrite Pos.eqb_refl. assumption.
Qed.
Ltac member_call := repeat (first [go1 | apply wp_this | eapply wp_member; [fetch_tac |]]; cbn).
Lemma slots_length : forall t xs cap, List.length xs <= cap -> exists ys, slots t xs cap = VVec t ys /\ List.length ys = cap.
Proof. intros. eexists. split; [reflexivity|]. rewrite length_app, repeat_length. lia. Qed.

Ltac norm := repeat (first [rewrite put_cons_ne by lia | rewrite drop_cons_ne by lia | rewrite put_put]).
Ltac len := repeat (first [rewrite length_app | rewrite length_map | rewrite repeat_length | progress cbn [List.length]]); lia.

(* Observers. *)
Theorem frame_size_spec : forall refuse t width M n a data xs cap,
  sizeof_ok width -> holds t width M a data xs cap ->
  wp (frame_run refuse t width fb_size [RLoc (at_cell a)])
     (fun s r => s = State M n /\ r = RVal (VSize (List.length xs))) (fun _ _ => False) (State M n).
Proof.
  intros refuse t width M n a data xs cap W H.
  destruct (holds_word _ _ _ _ _ _ _ W H) as [W1 [W2 [W3 W4]]]. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  frame_enter fb_size. cbn. go.
  eapply wp_hinto_size; [fetch_tac | exact W3 |]. go. auto.
Qed.
Theorem frame_capacity_spec : forall refuse t width M n a data xs cap,
  sizeof_ok width -> holds t width M a data xs cap ->
  wp (frame_run refuse t width fb_capacity [RLoc (at_cell a)])
     (fun s r => s = State M n /\ r = RVal (VSize cap)) (fun _ _ => False) (State M n).
Proof.
  intros refuse t width M n a data xs cap W H.
  destruct (holds_word _ _ _ _ _ _ _ W H) as [W1 [W2 [W3 W4]]]. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  frame_enter fb_capacity. cbn. go.
  eapply wp_hinto_size; [fetch_tac | exact W1 |]. go. auto.
Qed.
Theorem frame_data_spec : forall refuse t width M n a data xs cap,
  holds t width M a data xs cap ->
  wp (frame_run refuse t width fb_data [RLoc (at_cell a)])
     (fun s r => s = State M n /\ r = RVal (VPtr (option_map (fun b => slot b 0) data))) (fun _ _ => False) (State M n).
Proof.
  intros refuse t width M n a data xs cap H.
  destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  frame_enter fb_data. cbn. go.
  eapply wp_hinto_pointer; [fetch_tac |]. go. auto.
Qed.

(* operator[] gives the element, or throws InvalidFrameAccess past the end. *)
Theorem frame_index_counted : forall refuse t width M n a data xs cap i,
  sizeof_ok width -> holds t width M a data xs cap -> below n M -> word i ->
  wp (frame_run refuse t width fb_index [RLoc (at_cell a); RVal (VSize i)])
     (fun s r => s = State M (S n) /\ exists b, data = Some b /\ i < List.length xs /\ r = RLoc (slot b i))
     (fun s e => s = State M (S n) /\ e = OtherException /\ List.length xs <= i) (State M n).
Proof.
  intros refuse t width M n a data xs cap i W H B Wi.
  destruct (holds_word _ _ _ _ _ _ _ W H) as [W1 [W2 [W3 W4]]]. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  pose proof (holds_size _ _ _ _ _ _ _ H) as Hs. pose proof (holds_storage _ _ _ _ _ _ _ H) as Hb.
  assert (An : a < n) by (eapply lookup_below; eauto).
  frame_enter fb_index. cbn. apply wp_chain.
  eapply wp_hinto_size_gives; [reflexivity | exact Wi |]. cbn.
  apply wp_local_plain; [discriminate|]. cbn. go.
  eapply wp_compare_sizes; [exact Wi | exact W3 | reflexivity |]. cbn. go.
  destruct (Z.leb_spec (Z.of_nat (List.length xs)) (Z.of_nat i)) as [Le|Gt]; cbn; go.
  - cbn. repeat split; lia.
  - destruct data as [b|]; [|lia]. destruct Hb as [Ab [gb Lb]].
    assert (Bn : b < n) by (eapply lookup_below; eauto).
    destruct (slots_length t xs cap Hs) as [ys [Ys Ly]]. rewrite Ys in Lb.
    cbn. eapply wp_offset; [look; reflexivity | rewrite Ly; lia |].
    replace (Z.to_nat (Z.of_nat 0 + Z.of_nat i)) with i by lia.
    go. eapply wp_pointed_slot; [look; reflexivity | lia |]. go.
    cbn. split; [reflexivity|]. split; [reflexivity|]. exists b. repeat split; lia.
Qed.

Theorem frame_index_spec : forall refuse t width M n a data xs cap i,
  sizeof_ok width -> holds t width M a data xs cap -> below n M -> word i ->
  wp (frame_run refuse t width fb_index [RLoc (at_cell a); RVal (VSize i)])
     (fun s r => memory s = M /\ exists b, data = Some b /\ i < List.length xs /\ r = RLoc (slot b i))
     (fun s e => memory s = M /\ e = OtherException /\ List.length xs <= i) (State M n).
Proof.
  intros refuse t width M n a data xs cap i W H B Wi.
  eapply wp_mono; [exact (frame_index_counted refuse t width M n a data xs cap i W H B Wi)| |].
  all: intros s r [-> P]; split; [reflexivity|exact P].
Qed.

Lemma snoc_cases : forall A (l : list A), l = [] \/ exists l' x, l = l' ++ [x].
Proof. intros A l. induction l as [|a l IH] using rev_ind; [left; reflexivity | right; eauto]. Qed.
Lemma slots_snoc : forall t xs x cap,
  slots t (xs ++ [x]) cap = VVec t (xs ++ x :: List.repeat vacant (cap - S (List.length xs))).
Proof. intros. unfold slots. rewrite length_app, <- app_assoc, Nat.add_1_r. reflexivity. Qed.
Lemma slots_vacant : forall t xs cap, List.length xs < cap ->
  slots t xs cap = VVec t (xs ++ vacant :: List.repeat vacant (cap - S (List.length xs))).
Proof. intros. unfold slots. replace (cap - List.length xs) with (S (cap - S (List.length xs))) by lia. reflexivity. Qed.
Lemma slots_empty : forall t cap, slots t [] cap = VVec t (List.repeat vacant cap).
Proof. intros. unfold slots. cbn. rewrite Nat.sub_0_r. reflexivity. Qed.

(* The store with the buffer in cell a holding xs, all else as in M. *)
Definition stored (t : rty) (M : heap) (a : nat) (data : option nat) (xs : list value) (cap : nat) : heap :=
  let M' := put a (frame data (List.length xs) cap) M in
  match data with Some b => put b (slots t xs cap) M' | None => M' end.

Lemma stored_self : forall t width M a data xs cap, holds t width M a data xs cap -> stored t M a data xs cap = M.
Proof.
  intros t width M a data xs cap H. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  pose proof (holds_storage _ _ _ _ _ _ _ H) as S. unfold stored. rewrite (put_same _ _ _ _ L).
  destruct data as [b|]; [|reflexivity]. destruct S as [_ [gb Lb]]. exact (put_same _ _ _ _ Lb).
Qed.
Lemma stored_holds : forall t width M a data xs cap ys, holds t width M a data xs cap ->
  List.length ys <= cap -> Forall (settled kernel_layout t) ys -> holds t width (stored t M a data ys cap) a data ys cap.
Proof.
  intros t width M a data xs cap ys H Ys F. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  pose proof (holds_storage _ _ _ _ _ _ _ H) as S. pose proof (holds_max _ _ _ _ _ _ _ H) as X.
  unfold stored. destruct data as [b|]; constructor; auto.
  - destruct S as [Ab [gb Lb]]. exists g. rewrite lookup_put_other by auto. eapply lookup_put_same; eauto.
  - destruct S as [Ab [gb Lb]]. split; [exact Ab|]. exists gb. eapply lookup_put_same. rewrite lookup_put_other by auto. exact Lb.
  - exists g. eapply lookup_put_same; eauto.
Qed.
Lemma stored_step : forall t M a b xs cap v w, a <> b ->
  put b v (put a w (stored t M a (Some b) xs cap)) = put b v (put a w M).
Proof. intros. unfold stored. rewrite (put_swap a b) by auto. rewrite !put_put. reflexivity. Qed.

Theorem frame_pop_back_counted : forall refuse t width M n a data xs cap,
  sizeof_ok width -> holds t width M a data xs cap ->
  wp (frame_run refuse t width fb_pop_back [RLoc (at_cell a)])
     (fun s r => r = RVal VUnit /\ xs <> [] /\ next s = n /\ memory s = stored t M a data (removelast xs) cap)
     (fun s e => memory s = M /\ e = OtherException /\ xs = []) (State M n).
Proof.
  intros refuse t width M n a data xs cap W H.
  destruct (holds_word _ _ _ _ _ _ _ W H) as [W1 [W2 [W3 W4]]]. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  pose proof (holds_size _ _ _ _ _ _ _ H) as Hs. pose proof (holds_storage _ _ _ _ _ _ _ H) as Hb.
  pose proof (holds_elements _ _ _ _ _ _ _ H) as F.
  frame_enter fb_pop_back. cbn. go.
  eapply wp_compare_size_int; [exact W3 | lia | reflexivity |]. cbn. go.
  destruct (snoc_cases _ xs) as [->|[ys [y ->]]].
  - cbn. go. cbn. auto.
  - rewrite length_app, Nat.add_1_r in *. cbn [List.length] in *.
    rewrite (proj2 (Z.eqb_neq _ _)) by lia. cbn. go.
    destruct data as [b|]; [|lia]. destruct Hb as [Ab [gb Lb]]. rewrite slots_snoc in Lb.
    eapply wp_decrement_put; [look; reflexivity | reflexivity | exact W3 | reflexivity |]. cbn. go.
    eapply wp_offset; [look; reflexivity | rewrite length_app; cbn; rewrite repeat_length; lia |].
    replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length ys))) with (List.length ys) by lia. go.
    eapply wp_destroy_slot; [look; reflexivity | apply nth_error_app_at | | apply list_set_app |].
    + apply Forall_app in F. destruct F as [_ F]. inversion F. eapply settled_occupied; eauto.
    + go. cbn. split; [reflexivity|]. split; [intros E; destruct ys; discriminate|].
      split; [reflexivity|]. rewrite removelast_last. unfold stored. rewrite (slots_vacant t ys cap) by lia.
      reflexivity.
Qed.

Theorem frame_pop_back_spec : forall refuse t width M n a data xs cap,
  sizeof_ok width -> holds t width M a data xs cap ->
  wp (frame_run refuse t width fb_pop_back [RLoc (at_cell a)])
     (fun s r => r = RVal VUnit /\ xs <> [] /\ memory s = stored t M a data (removelast xs) cap)
     (fun s e => memory s = M /\ e = OtherException /\ xs = []) (State M n).
Proof.
  intros E t width M n a data xs cap W H.
  eapply wp_mono; [exact (frame_pop_back_counted E t width M n a data xs cap W H)| |auto].
  intros s r [-> [N [_ R]]]. auto.
Qed.

Theorem frame_clear_counted : forall refuse t width M n a data xs cap,
  sizeof_ok width -> holds t width M a data xs cap ->
  wp (frame_run refuse t width fb_clear [RLoc (at_cell a)])
     (fun s r => r = RVal VUnit /\ next s = n /\ memory s = stored t M a data [] cap) (fun _ _ => False) (State M n).
Proof.
  intros refuse t width M n a data xs cap W H.
  destruct (holds_word _ _ _ _ _ _ _ W H) as [W1 [W2 [W3 W4]]]. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  pose proof (holds_size _ _ _ _ _ _ _ H) as Hs. pose proof (holds_storage _ _ _ _ _ _ _ H) as Hb.
  pose proof (holds_elements _ _ _ _ _ _ _ H) as F.
  frame_enter fb_clear. cbn. go.
  destruct data as [b|].
  - destruct Hb as [Ab [gb Lb]].
    eapply (wp_repeat (fun k s => exists ys zs, k = List.length ys /\ xs = ys ++ zs /\ s = State (stored t M a (Some b) ys cap) n)
      _ _ _ _ _ (List.length xs)).
    + exists xs, []. rewrite app_nil_r. split; [reflexivity|]. split; [reflexivity|]. rewrite (stored_self _ _ _ _ _ _ _ H). reflexivity.
    + intros k s [ys [zs [-> [-> ->]]]]. rewrite length_app in Hs.
      assert (Wy : word (List.length ys)) by (eapply word_le; [exact W1 | lia]).
      unfold stored. cbn. go. eapply wp_compare_size_int; [exact Wy | lia | reflexivity |]. cbn. go.
      destruct (snoc_cases _ ys) as [->|[ys' [y ->]]].
      * cbn. go. cbn. repeat split; reflexivity.
      * rewrite slots_snoc. rewrite length_app, Nat.add_1_r in *. cbn [List.length] in *.
        rewrite (proj2 (Z.eqb_neq _ _)) by lia. cbn. go.
        eapply wp_decrement_put; [look; reflexivity | reflexivity | exact Wy | reflexivity |]. cbn. go.
        eapply wp_offset; [look; reflexivity | rewrite length_app; cbn; rewrite repeat_length; lia |].
        replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length ys'))) with (List.length ys') by lia. go.
        eapply wp_destroy_slot; [look; reflexivity | apply nth_error_app_at | | apply list_set_app |].
        -- apply Forall_app in F. destruct F as [F _]. apply Forall_app in F. destruct F as [_ F]. inversion F.
           eapply settled_occupied; eauto.
        -- go. exists (List.length ys'). split; [lia|]. exists ys', (y :: zs). split; [reflexivity|]. split; [rewrite <- app_assoc; reflexivity|].
           unfold stored. rewrite (put_swap a b) by auto. rewrite !put_put. rewrite (slots_vacant t ys' cap) by lia.
           reflexivity.
  - subst cap. destruct xs; [|cbn in Hs; lia].
    eapply (wp_repeat (fun _ s => s = State M n) _ _ _ _ _ 0); [reflexivity|]. intros k s ->. go.
    eapply wp_compare_size_int; [exact W3 | lia | reflexivity |]. cbn. go. cbn. split; [reflexivity|].
    split; [reflexivity|]. unfold stored. cbn. symmetry. exact (put_same _ _ _ _ L).
Qed.

Theorem frame_clear_spec : forall refuse t width M n a data xs cap,
  sizeof_ok width -> holds t width M a data xs cap ->
  wp (frame_run refuse t width fb_clear [RLoc (at_cell a)])
     (fun s r => r = RVal VUnit /\ memory s = stored t M a data [] cap) (fun _ _ => False) (State M n).
Proof.
  intros E t width M n a data xs cap W H.
  eapply wp_mono; [exact (frame_clear_counted E t width M n a data xs cap W H)| |auto].
  intros s r [-> [_ R]]. auto.
Qed.

Theorem frame_destructor_counted : forall refuse t width M n a data xs cap,
  sizeof_ok width -> holds t width M a data xs cap ->
  wp (frame_run refuse t width fb_destructor [RLoc (at_cell a)])
     (fun s r => r = RVal VUnit /\ next s = n /\
        memory s = match data with Some b => drop b (put a (frame data 0 cap) M) | None => M end)
     (fun _ _ => False) (State M n).
Proof.
  intros refuse t width M n a data xs cap W H.
  destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  pose proof (holds_size _ _ _ _ _ _ _ H) as Hs. pose proof (holds_storage _ _ _ _ _ _ _ H) as Hb.
  frame_enter fb_destructor. cbn. go. member_call. cbn.
  eapply wp_mono; [exact (frame_clear_counted refuse t width M n a data xs cap W H) | | intros ? ? []].
  intros [M0 n0] r [-> [Same Hm]]. cbn in Same, Hm. subst M0 n0. unfold stored.
  destruct data as [b|].
  - destruct Hb as [Ab [gb Lb]]. cbn. go. apply wp_pointer_test. go. cbn. go.
    rewrite slots_empty. eapply wp_deallocate_drop; [look; reflexivity |]. go. cbn. split; [reflexivity|]. split; [reflexivity|].
    rewrite drop_put_same. reflexivity.
  - cbn. go. apply wp_pointer_test. go. cbn. go. cbn. split; [reflexivity|]. split; [reflexivity|].
    subst cap. destruct xs; [|cbn in Hs; lia]. exact (put_same _ _ _ _ L).
Qed.

Theorem frame_destructor_spec : forall refuse t width M n a data xs cap,
  sizeof_ok width -> holds t width M a data xs cap ->
  wp (frame_run refuse t width fb_destructor [RLoc (at_cell a)])
     (fun s r => r = RVal VUnit /\
        memory s = match data with Some b => drop b (put a (frame data 0 cap) M) | None => M end)
     (fun _ _ => False) (State M n).
Proof.
  intros refuse t width M n a data xs cap W H.
  eapply wp_mono; [exact (frame_destructor_counted refuse t width M n a data xs cap W H)| |auto].
  intros s r [-> [_ R]]. auto.
Qed.
Lemma quot_bytes : forall width, sizeof_ok width -> (0 <= (2 ^ 64 - 1) ÷ width <= 2 ^ 64 - 1)%Z.
Proof.
  intros width W. unfold sizeof_ok in W. rewrite Z.quot_div_nonneg by lia. split; [apply Z.div_pos; lia|].
  apply Z.div_le_upper_bound; lia.
Qed.
(* max_size() is min(PTRDIFF_MAX, SIZE_MAX / sizeof(T)). *)
Theorem frame_max_size_spec : forall refuse t width M n,
  sizeof_ok width ->
  wp (frame_run refuse t width fb_max_size [])
     (fun s r => memory s = M /\ n <= next s /\ r = RVal (VInt (KU 64) (max_frame width))) (fun _ _ => False) (State M n).
Proof.
  intros refuse t width M n W. pose proof (quot_bytes _ W) as Q. cbn in Q.
  assert (D : (18446744073709551615 ÷ width = (2 ^ 64 - 1) / width)%Z)
    by (rewrite Z.quot_div_nonneg; [reflexivity | lia | unfold sizeof_ok in W; lia]).
  frame_enter fb_max_size. cbn. go.
  eapply wp_arith_ints; [eapply arith_exact; [reflexivity | apply in_range; cbn; lia
    | apply in_range; cbn; unfold sizeof_ok in W; cbn in W; lia
    | cbn; rewrite (proj2 (Z.eqb_neq width 0)) by (unfold sizeof_ok in W; lia); reflexivity
    | apply in_range; cbn; lia | discriminate] | exact I |].
  cbn. go. unfold max_frame. rewrite <- D.
  destruct (Z.ltb_spec 9223372036854775807 (18446744073709551615 ÷ width)) as [Lt|Ge]; cbn; go.
  - try apply wp_hinto_value. go. cbn. split; [reflexivity|]. split; [reflexivity|]. go. split; [reflexivity|]. split; [cbn; lia|]. f_equal. f_equal. lia.
  - go. apply wp_hinto_value. go. try rewrite convert_in_kind by (apply in_range; cbn; lia). go.
    split; [reflexivity|]. split; [reflexivity|]. go. split; [reflexivity|]. split; [cbn; lia|]. f_equal. f_equal. lia.
Qed.
Definition moved (x : value) : value := if is_scalar x then x else moved_from x.
Lemma moved_from_occupied : forall x, is_vacant (moved_from x) = false.
Proof. intros x. destruct x; cbn; try reflexivity; destruct c; reflexivity. Qed.
Lemma moved_occupied : forall t x, settled kernel_layout t x -> is_vacant (moved x) = false.
Proof. intros t x S. unfold moved. destruct (is_scalar x); [eapply settled_occupied; eauto | apply moved_from_occupied]. Qed.
Lemma max_frame_word' : forall width k, sizeof_ok width -> (Z.of_nat k <= max_frame width)%Z -> word k /\ word (S k).
Proof. intros. pose proof (max_frame_word _ H). unfold word. lia. Qed.
Lemma fetch_cons_other : forall m c M q, root q <> m -> fetch ((m, c) :: M) q = fetch M q.
Proof. intros. apply fetch_there. exact H. Qed.
Lemma nth_error_map_app : forall (f : value -> value) l y r, nth_error (map f l ++ y :: r) (List.length l) = Some y.
Proof. intros. rewrite <- (length_map f l). apply nth_error_app_at. Qed.
Lemma list_set_map_app : forall (f : value -> value) l x y r,
  list_set (List.length l) x (map f l ++ y :: r) = Some (map f l ++ x :: r).
Proof. intros. rewrite <- (length_map f l). apply list_set_app. Qed.
Ltac fetch_tac' := cbn [memory]; unfold fetch; cbn [root path version at_cell member slot app current]; look; cbn;
  rewrite nth_error_map_app; reflexivity.

Theorem frame_relocate_spec : forall refuse t width M n a data xs cap q1 q2 b' g' rest k,
  sizeof_ok width -> holds t width M a data xs cap -> below n M ->
  fetch M q1 = Some (VPtr (Some (slot b' 0))) -> fetch M q2 = Some (VSize k) ->
  lookup b' M = Some (Cell g' (VVec t (List.repeat vacant (List.length xs) ++ rest))) ->
  b' <> a -> data <> Some b' -> List.length xs + List.length rest = k -> (Z.of_nat k <= max_frame width)%Z ->
  wp (frame_run refuse t width fb_relocate [RLoc (at_cell a); RLoc q1; RLoc q2])
     (fun s r => r = RVal VUnit /\ n <= next s /\
        memory s = put a (frame (Some b') (List.length xs) k)
                     (put b' (VVec t (xs ++ rest)) (match data with Some b => drop b M | None => M end)))
     (fun _ _ => False) (State M n).
Proof.
  intros refuse t width M n a data xs cap q1 q2 b' g' rest k W H B F1 F2 Lf Ab' Db' Lk Mk.
 
  destruct (holds_word _ _ _ _ _ _ _ W H) as [W1 [W2 [W3 W4]]]. destruct (holds_object _ _ _ _ _ _ _ H) as [g L].
  pose proof (holds_size _ _ _ _ _ _ _ H) as Hs. pose proof (holds_storage _ _ _ _ _ _ _ H) as Hb.
  pose proof (holds_elements _ _ _ _ _ _ _ H) as Fx. destruct (max_frame_word' _ _ W Mk) as [Wk Wk'].
  assert (An : a < n) by (eapply lookup_below; eauto). assert (Bn : b' < n) by (eapply lookup_below; eauto).
  assert (R1 : root q1 < n) by (eapply fetch_root; eauto). assert (R2 : root q2 < n) by (eapply fetch_root; eauto).
  clear H. frame_enter fb_relocate. cbn. go.
  eapply wp_hinto_pointer; [exact F1 |]. go.
  eapply wp_hinto_size; [rewrite fetch_cons_other by (cbn; lia); exact F2 | exact Wk |]. go.
  set (Ps := fun N : heap => (S n, Cell 0 (VSize k)) :: (n, Cell 0 (VPtr (Some (slot b' 0)))) :: N).
  destruct data as [b|].
  - destruct Hb as [Ab [gb Lb]]. assert (Bb : b < n) by (eapply lookup_below; eauto).
    assert (Bb' : b <> b') by (intros ->; apply Db'; reflexivity). clear Db'.
    eapply (wp_repeat (fun k0 s => exists ys zs, k0 = List.length zs /\ xs = ys ++ zs /\
      s = State ((S (S n), Cell 0 (VSize (List.length ys))) :: Ps
                   (put b' (VVec t (ys ++ List.repeat vacant (List.length zs) ++ rest))
                   (put b (VVec t (map moved ys ++ zs ++ List.repeat vacant (cap - List.length xs))) M))) (S (S (S n))))
      _ _ _ _ _ (List.length xs)).
    + exists [], xs. split; [reflexivity|]. split; [reflexivity|]. unfold Ps. cbn. do 3 f_equal.
      rewrite (put_same b gb) by exact Lb. rewrite (put_same b' g') by exact Lf. reflexivity.
    + intros k0 s [ys [zs [-> [Ex ->]]]]. unfold Ps. go.
      assert (Ly : List.length xs = List.length ys + List.length zs) by (rewrite Ex, length_app; reflexivity).
      assert (Wy : word (List.length ys)) by (eapply word_le; [exact W3 | lia]).
      eapply wp_compare_sizes; [exact Wy | exact W3 | reflexivity |]. cbn. go.
      destruct zs as [|z zs].
      * rewrite app_nil_r in Ex. subst ys. rewrite Z.ltb_irrefl. cbn. go. split; [reflexivity|].
        go. eapply wp_hinto_size; [fetch_tac | exact W3 |]. go.
        eapply (wp_repeat (fun k1 s => exists ys zs, k1 = List.length ys /\ xs = ys ++ zs /\
          s = State ((S (S (S n)), Cell 0 (VSize (List.length ys))) :: Ps
                       (put b' (VVec t (xs ++ rest))
                       (put b (VVec t (map moved ys ++ List.repeat vacant (cap - List.length ys))) M))) (S (S (S (S n)))))
          _ _ _ _ _ (List.length xs)).
        -- exists xs, []. rewrite app_nil_r. split; [reflexivity|]. split; [reflexivity|]. unfold Ps. cbn. reflexivity.
        -- intros k1 s [ys [zs [-> [Ex ->]]]]. unfold Ps. go.
           assert (Ly' : List.length xs = List.length ys + List.length zs) by (rewrite Ex, length_app; reflexivity).
           assert (Wy' : word (List.length ys)) by (eapply word_le; [exact W3 | lia]).
           eapply wp_compare_size_int; [exact Wy' | lia | reflexivity |]. cbn. go.
           destruct (snoc_cases _ ys) as [->|[ys' [y ->]]].
           ++ cbn. go. split; [reflexivity|]. go. apply wp_pointer_test. go. cbn. go.
              rewrite Nat.sub_0_r. eapply wp_deallocate_drop; [look; reflexivity |]. go.
              norm. rewrite (drop_put b' b) by auto. rewrite drop_put_same.
              eapply wp_hassign_pointer; [fetch_tac | fetch_tac | eapply assign_field_put; [look; reflexivity | reflexivity] |]. go.
              norm. eapply wp_hassign_size; [fetch_tac | fetch_tac | exact Wk | eapply assign_field_put; [look; reflexivity | reflexivity] |]. go.
              norm. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [cbn; lia|]. reflexivity.
           ++ rewrite length_app, Nat.add_1_r in *. cbn [List.length] in *.
              rewrite (proj2 (Z.eqb_neq _ _)) by lia. cbn. go.
              eapply wp_arith_ints; [eapply arith_exact; [reflexivity | apply in_kind_size; exact Wy' | apply in_range; cbn; lia
                | reflexivity | replace (Z.of_nat (S (List.length ys')) - 1)%Z with (Z.of_nat (List.length ys')) by lia; apply in_kind_size; eapply word_le; [exact Wy' | lia] | discriminate] | exact I |].
              cbv beta. replace (Z.of_nat (S (List.length ys')) - 1)%Z with (Z.of_nat (List.length ys')) by lia. go.
              eapply wp_offset; [look; reflexivity | rewrite length_app, length_map, length_app, repeat_length; cbn [List.length]; lia |].
              replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length ys'))) with (List.length ys') by lia. go.
              assert (Sy : settled kernel_layout t y) by
                (rewrite Ex in Fx; apply Forall_app in Fx; destruct Fx as [Fx _]; apply Forall_app in Fx;
                 destruct Fx as [_ Fx]; inversion Fx; assumption).
              rewrite map_app. cbn [map]. rewrite <- app_assoc. cbn [app].
              replace (cap - List.length ys') with (S (cap - S (List.length ys'))) by lia. cbn [List.repeat].
              eapply wp_destroy_slot; [look; reflexivity | apply nth_error_map_app | exact (moved_occupied _ _ Sy)
                | apply list_set_map_app |].
              go. norm. eapply wp_decrement_at; [fetch_tac | exact Wy' | apply assign_cell_here |]. go.
              exists (List.length ys'). split; [lia|]. exists ys', (y :: zs). split; [reflexivity|].
              split; [rewrite Ex, <- app_assoc; reflexivity|]. unfold Ps. norm.
              rewrite (put_swap b b') by auto. rewrite put_put.
              replace (cap - List.length ys') with (S (cap - S (List.length ys'))) by lia. reflexivity.
      * cbn [List.length] in Ly. rewrite (proj2 (Z.ltb_lt _ _)) by lia. cbn. go.
        assert (Sz : settled kernel_layout t z) by
          (rewrite Ex in Fx; apply Forall_app in Fx; destruct Fx as [_ Fx]; inversion Fx; assumption).
        eapply wp_offset; [look; reflexivity | len |].
        replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length ys))) with (List.length ys) by lia. go.
        eapply wp_offset; [look; reflexivity | len |].
        replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length ys))) with (List.length ys) by lia. go.
        eapply wp_pointed_slot; [look; reflexivity | len |].
        go. cbn [List.length List.repeat app].
        eapply wp_construct_slot; [look; reflexivity | len |].
        eapply wp_into_move; [fetch_tac' | exact Sz |].
        destruct (is_scalar z) eqn:Sc.
        -- do 3 eexists. split; [cbn [memory]; look; reflexivity|]. split; [apply nth_error_app_at|].
           split; [apply list_set_app|]. go. norm.
           eapply wp_increment_at; [fetch_tac | eapply word_le; [exact W3 | lia] | apply assign_cell_here |]. go.
           exists (List.length zs). split; [cbn; lia|]. exists (ys ++ [z]), zs. split; [reflexivity|].
           split; [rewrite Ex, <- app_assoc; reflexivity|]. unfold Ps.
           rewrite length_app, map_app, <- !app_assoc. cbn [app map List.length]. rewrite Nat.add_1_r.
           replace (moved z) with z by (unfold moved; rewrite Sc; reflexivity). reflexivity.
        -- eexists. split; [eapply assign_slot_put; [look; reflexivity | apply list_set_map_app] |].
           do 3 eexists. split; [cbn [memory]; look; reflexivity|]. split; [apply nth_error_app_at|].
           split; [apply list_set_app|]. go. norm.
           eapply wp_increment_at; [fetch_tac | eapply word_le; [exact W3 | lia] | apply assign_cell_here |]. go.
           exists (List.length zs). split; [cbn; lia|]. exists (ys ++ [z]), zs. split; [reflexivity|].
           split; [rewrite Ex, <- app_assoc; reflexivity|]. unfold Ps. norm.
           rewrite (put_swap b b') by auto. rewrite !put_put.
           rewrite length_app, map_app, <- !app_assoc. cbn [app map List.length]. rewrite Nat.add_1_r.
           replace (moved z) with (moved_from z) by (unfold moved; rewrite Sc; reflexivity). reflexivity.
  - subst cap. destruct xs; [|cbn in Hs; lia]. clear Db'.
    eapply (wp_repeat (fun _ s => s = State ((S (S n), Cell 0 (VSize 0)) :: Ps M) (S (S (S n)))) _ _ _ _ _ 0); [reflexivity|].
    intros k0 s ->. unfold Ps. go. eapply wp_compare_sizes; [exact W3 | exact W3 | reflexivity |]. cbn. go.
    split; [reflexivity|]. go. eapply wp_hinto_size; [fetch_tac | exact W3 |]. go.
    eapply (wp_repeat (fun _ s => s = State ((S (S (S n)), Cell 0 (VSize 0)) :: Ps M) (S (S (S (S n))))) _ _ _ _ _ 0); [reflexivity|].
    intros k1 s ->. unfold Ps. go. eapply wp_compare_size_int; [exact W3 | lia | reflexivity |]. cbn. go.
    split; [reflexivity|]. go. apply wp_pointer_test. go. cbn. go.
    eapply wp_hassign_pointer; [fetch_tac | fetch_tac | eapply assign_field_put; [look; reflexivity | reflexivity] |]. go.
    norm. eapply wp_hassign_size; [fetch_tac | fetch_tac | exact Wk | eapply assign_field_put; [look; reflexivity | reflexivity] |]. go.
    norm. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [cbn; lia|].
    cbn in Lf. rewrite (put_same _ _ _ _ Lf). reflexivity.
Qed.
Lemma frame_bytes : forall width k, sizeof_ok width -> (Z.of_nat k <= max_frame width)%Z -> (Z.of_nat k * width <= 2 ^ 64 - 1)%Z.
Proof.
  intros width k W K. unfold sizeof_ok in W. unfold max_frame in K.
  assert (Z.of_nat k <= (2 ^ 64 - 1) / width)%Z by lia.
  pose proof (Z.mul_div_le (2 ^ 64 - 1) width ltac:(lia)). nia.
Qed.
(* The counter of the heap evaluator includes local cells. Retain the
   actual allocator decision without imposing a numbering on the checker. *)
Definition slots_result (E : platform) t width k out : Prop :=
  if (max_frame width <? Z.of_nat k)%Z then out = Some (ArrayLengthFailure None)
  else exists i, serve E i 0 [Slots t width (Z.of_nat k)] = out.

Definition reserve_result E t width cap k out : Prop :=
  if (Z.of_nat k <=? Z.of_nat cap)%Z then out = None else slots_result E t width k out.

Lemma wp_acquire_exact : forall E ds (Q : state -> unit -> Prop) (X : state -> exception_kind -> Prop) M n,
  (serve E n 0 ds = None -> Q (State M (S n)) tt) ->
  (forall e, serve E n 0 ds = Some e -> X (State M (S n)) e) ->
  wp (acquire E ds) Q X (State M n).
Proof.
  intros E ds Q X M n HQ HX. destruct (serve E n 0 ds) as [e|] eqn:R.
  - apply (wp_now_raises _ _ (State M (S n)) e); [|apply HX; reflexivity].
    intros d. unfold acquire. cbn [memory next]. rewrite R. reflexivity.
  - apply (wp_now _ _ (State M (S n)) tt); [|apply HQ; reflexivity].
    intros d. unfold acquire. cbn [memory next]. rewrite R. reflexivity.
Qed.

Lemma wp_storage_recorded : forall E width t k (Q : state -> value -> Prop) (X : state -> exception_kind -> Prop) M n,
  (serve E n 0 [Slots t width (Z.of_nat k)] = None ->
   Q (State (M ++ [(S n, Cell 0 (VVec t (List.repeat vacant k)))]) (S (S n))) (VPtr (Some (slot (S n) 0)))) ->
  (forall e, serve E n 0 [Slots t width (Z.of_nat k)] = Some e -> X (State M (S n)) e) ->
  wp (storage E width t (VSize k)) Q X (State M n).
Proof.
  intros E width t k Q X M n HQ HX. unfold storage, VSize. apply wp_chain.
  apply wp_acquire_exact; [|exact HX]. intros R. cbv beta. apply wp_chain. apply wp_new_cell.
  cbn [memory next]. rewrite Nat2Z.id. apply wp_ret. exact (HQ R).
Qed.

(* allocate(count) returns storage for count elements, none of them alive. *)
(* Only a request made during this call can explain its result. An
   explicit array length exception never consults the allocator. *)
Definition slots_window (E : platform) t width k start stop out : Prop :=
  if (max_frame width <? Z.of_nat k)%Z then out = Some (ArrayLengthFailure None)
  else exists i, start <= i < stop /\ serve E i 0 [Slots t width (Z.of_nat k)] = out.

Lemma slots_window_result : forall E t width k start stop out,
  slots_window E t width k start stop out -> slots_result E t width k out.
Proof.
  intros E t width k start stop out. unfold slots_window, slots_result.
  destruct (max_frame width <? Z.of_nat k)%Z; [auto|]. intros [i [_ R]]. now exists i.
Qed.

Theorem frame_allocate_indexed : forall refuse t width M n a r k,
  sizeof_ok width -> below n M -> a < n -> gives M r (VSize k) -> word k ->
  wp (frame_run refuse t width fb_allocate [RLoc (at_cell a); r])
     (fun s v => slots_window refuse t width k n (next s) None /\ (Z.of_nat k <= max_frame width)%Z /\ n <= next s /\ exists b, n <= b /\ b < next s /\
        memory s = M ++ [(b, Cell 0 (VVec t (List.repeat vacant k)))] /\ v = RVal (VPtr (Some (slot b 0))))
     (fun s e => slots_window refuse t width k n (next s) (Some e) /\ memory s = M /\ n <= next s /\ only_allocation e) (State M n).
Proof.
  intros refuse t width M n a r k W B An G Wk.
  frame_enter fb_allocate. cbn. apply wp_chain.
  eapply wp_hinto_size_gives; [exact G | exact Wk |]. cbn. apply wp_local_plain; [discriminate|]. cbn. go.
  member_call. cbn.
  eapply wp_mono; [exact (frame_max_size_spec refuse t width ((n, Cell 0 (VSize k)) :: M) (S n) W) | | intros ? ? []].
  intros [M1 n1] v [Hm [Hn ->]]. cbn in Hm, Hn. subst M1. go.
  pose proof (max_frame_word _ W) as Mw. assert (Mp : (0 <= max_frame width)%Z) by (unfold max_frame, sizeof_ok in *; apply Z.min_glb; [lia | apply Z.div_pos; lia]).
  eapply wp_compare_ints; [reflexivity | apply in_kind_size; exact Wk | apply in_range; cbn; lia | reflexivity |]. cbn. go.
  unfold slots_window. destruct (Z.ltb_spec (max_frame width) (Z.of_nat k)) as [Gt|Le]; cbn; go.
  - cbn. repeat split; lia.
  - apply wp_storage_recorded; [intros R | intros e R].
    + go. cbn. split; [reflexivity|]. split; [exists n1; split; [cbn; lia | exact R]|]. split; [exact Le|]. split; [lia|]. exists (S n1). repeat split; try lia.
    + cbn. split; [reflexivity|]. split; [exists n1; split; [cbn; lia | exact R]|]. split; [reflexivity|]. split; [lia | exact (serve_kind _ _ _ _ _ R)].
Qed.

Theorem frame_allocate_recorded : forall refuse t width M n a r k,
  sizeof_ok width -> below n M -> a < n -> gives M r (VSize k) -> word k ->
  wp (frame_run refuse t width fb_allocate [RLoc (at_cell a); r])
     (fun s v => slots_result refuse t width k None /\ (Z.of_nat k <= max_frame width)%Z /\ n <= next s /\ exists b, n <= b /\ b < next s /\
        memory s = M ++ [(b, Cell 0 (VVec t (List.repeat vacant k)))] /\ v = RVal (VPtr (Some (slot b 0))))
     (fun s e => slots_result refuse t width k (Some e) /\ memory s = M /\ n <= next s /\ only_allocation e) (State M n).
Proof.
  intros E t width M n a r k W B L G K.
  eapply wp_mono; [exact (frame_allocate_indexed E t width M n a r k W B L G K)| |].
  all: intros s v [R P]; split; [eapply slots_window_result; exact R | exact P].
Qed.

Theorem frame_allocate_spec : forall refuse t width M n a r k,
  sizeof_ok width -> below n M -> a < n -> gives M r (VSize k) -> word k ->
  wp (frame_run refuse t width fb_allocate [RLoc (at_cell a); r])
     (fun s v => (Z.of_nat k <= max_frame width)%Z /\ n <= next s /\ exists b, n <= b /\ b < next s /\
        memory s = M ++ [(b, Cell 0 (VVec t (List.repeat vacant k)))] /\ v = RVal (VPtr (Some (slot b 0))))
     (fun s e => memory s = M /\ n <= next s /\ only_allocation e) (State M n).
Proof.
  intros E t width M n a r k W B L G K.
  eapply wp_mono; [exact (frame_allocate_recorded E t width M n a r k W B L G K)| |];
    intros s v [_ P]; exact P.
Qed.

Lemma relocated_memory : forall M1 a data b' f v w c,
  lookup a M1 = Some c -> lookup b' M1 = None -> b' <> a ->
  match data with Some b => b <> a /\ b <> b' /\ exists d, lookup b M1 = Some d | None => True end ->
  put a f (put b' v (match data with Some b => drop b (M1 ++ [(b', Cell 0 w)]) | None => M1 ++ [(b', Cell 0 w)] end))
  = put a f (match data with Some b => drop b M1 | None => M1 end) ++ [(b', Cell 0 v)].
Proof.
  intros M1 a data b' f v w c La Lb' Ab D. destruct data as [b|].
  - destruct D as [Ba [Bb [d Lb]]]. rewrite (drop_app_old _ _ _ _ Lb).
    rewrite put_app_new by (rewrite lookup_drop_other by auto; exact Lb').
    rewrite (put_app_old _ _ _ _ c) by (rewrite lookup_drop_other by auto; exact La). reflexivity.
  - rewrite put_app_new by exact Lb'. rewrite (put_app_old _ _ _ _ c) by exact La. reflexivity.
Qed.
(* Growth: the buffer in cell a holds ys in new storage b', exactly full. *)
Definition grown (t : rty) (M : heap) (a : nat) (data : option nat) (b' : nat) (ys : list value) : heap :=
  put a (frame (Some b') (List.length ys) (List.length ys)) (match data with Some b => drop b M | None => M end)
  ++ [(b', Cell 0 (VVec t ys))].
(* Moving out of the buffer's own object or storage is not covered. *)
Definition keeps (r : rv) (a : nat) (data : option nat) : Prop :=
  match r with RMove q => root q <> a /\ (forall b, data = Some b -> root q <> b) | _ => True end.

Lemma taken_keeps : forall r x M M1 a data, taken r x M M1 -> keeps r a data ->
  lookup a M1 = lookup a M /\ (forall b, data = Some b -> lookup b M1 = lookup b M).
Proof.
  intros [v|q|q] x M M1 a data T K; cbn in T, K; [contradiction | destruct T as [_ [_ ->]]; auto |].
  destruct K as [Ka Kb]. split; [eapply (taken_other (RMove q)); [exact T | cbn; auto] |].
  intros b E. eapply (taken_other (RMove q)); [exact T | cbn; apply not_eq_sym, Kb, E].
Qed.
Lemma holds_moved : forall t width M M' a data xs cap, holds t width M a data xs cap ->
  lookup a M' = lookup a M -> (forall b, data = Some b -> lookup b M' = lookup b M) -> holds t width M' a data xs cap.
Proof.
  intros t width M M' a data xs cap H LA LB. destruct H as [O Sz Mx F St]. constructor; auto.
  - rewrite LA. exact O.
  - destruct data as [b|]; [|exact St]. destruct St as [Ab [g Lb]]. split; [exact Ab|]. exists g. rewrite LB; auto.
Qed.
Lemma repeat_snoc : forall (v : value) k, List.repeat v (S k) = List.repeat v k ++ [v].
Proof. intros v k. induction k as [|k IH]; cbn; [reflexivity|]. f_equal. exact IH. Qed.
Lemma nth_error_repeat_snoc : forall (v : value) k, nth_error (List.repeat v (S k)) k = Some v.
Proof. intros v k. induction k as [|k IH]; [reflexivity|]. exact IH. Qed.
Lemma lookup_pair_none : forall a b c x y, a <> b -> a <> c -> lookup a [(b, x); (c, y)] = None.
Proof. intros. cbn. rewrite (proj2 (Nat.eqb_neq _ _) H), (proj2 (Nat.eqb_neq _ _) H0). reflexivity. Qed.
Lemma fetch_top : forall a g v M, fetch ((a, Cell g v) :: M) (at_cell a) = Some v.
Proof. intros. unfold at_cell. rewrite fetch_here. reflexivity. Qed.
Lemma list_set_repeat_snoc : forall (v x : value) k, list_set k x (List.repeat v (S k)) = Some (List.repeat v k ++ [x]).
Proof. intros. rewrite repeat_snoc. rewrite <- (repeat_length v k) at 1. apply list_set_app. Qed.
Lemma max_frame_nonneg : forall width, sizeof_ok width -> (0 <= max_frame width)%Z.
Proof. intros. unfold max_frame, sizeof_ok in *. apply Z.min_glb; [lia | apply Z.div_pos; lia]. Qed.


(* FrameBuffer() = default: no storage, nothing alive. *)
Lemma frame_fresh : fresh kernel_layout 8 (RClass s_frame) = Some (frame None 0 0).
Proof. vm_compute. reflexivity. Qed.
Lemma frame_blank : blank kernel_layout 8 (RClass s_frame) = Some (frame None 0 0).
Proof. vm_compute. reflexivity. Qed.
Lemma frame_empty_holds : forall t width M a g, sizeof_ok width ->
  lookup a M = Some (Cell g (frame None 0 0)) -> holds t width M a None [] 0.
Proof. intros. constructor; [exists g; exact H0 | cbn; lia | apply max_frame_nonneg; exact H | constructor | reflexivity]. Qed.
Lemma wp_span_of_block : forall M b g t ys k (Q : state -> value -> Prop) E n,
  lookup b M = Some (Cell g (VVec t ys)) -> k <= List.length ys -> Q (State M n) (VSpan (at_cell b) 0 k) ->
  wp (span_of (VPtr (Some (slot b 0))) (VSize k)) Q E (State M n).
Proof.
  intros M b g t ys k Q E n L K H. unfold span_of, slot, VSize. apply wp_chain. eapply wp_block_length; [exact L |].
  cbn. rewrite (proj2 (Z.leb_le 0 (Z.of_nat k))) by lia. rewrite (proj2 (Z.leb_le (Z.of_nat k) _)) by lia.
  rewrite Nat2Z.id. apply wp_ret. exact H.
Qed.
(* operator std::span<const T>: the live prefix. *)
Theorem frame_span_spec : forall refuse t width M n a data xs cap,
  holds t width M a data xs cap ->
  wp (frame_run refuse t width fb_span [RLoc (at_cell a)])
     (fun s r => s = State M n /\
        r = RVal (match data with Some b => VSpan (at_cell b) 0 (List.length xs) | None => null_span end))
     (fun _ _ => False) (State M n).
Proof.
  intros refuse t width M n a data xs cap H.
  destruct (holds_object _ _ _ _ _ _ _ H) as [g L]. pose proof (holds_size _ _ _ _ _ _ _ H) as Hs.
  pose proof (holds_storage _ _ _ _ _ _ _ H) as Hb.
  frame_enter fb_span. cbn. go.
  apply wp_copy_any. unfold copied. cbn. go. apply wp_copy_any. unfold copied. cbn. go.
  destruct data as [b|].
  - destruct Hb as [_ [gb Lb]]. eapply wp_span_of_block; [exact Lb | unfold slots; rewrite length_app; lia |]. go. auto.
  - subst cap. destruct xs; [|cbn in Hs; lia]. unfold span_of. cbn. go. auto.
Qed.

(* An element of the buffer is read where operator[] gives it. *)
Lemma holds_element : forall t width M a b xs cap i, holds t width M a (Some b) xs cap -> i < List.length xs ->
  fetch M (slot b i) = nth_error xs i.
Proof.
  intros t width M a b xs cap i H I. destruct (holds_storage _ _ _ _ _ _ _ H) as [_ [g L]].
  rewrite (fetch_slot _ _ _ _ _ _ L). apply nth_error_app1. exact I.
Qed.

(* The vector operations of NativeCxxMachine, on a vector that is the whole object of cell c. *)
Lemma assign_cell_bump : forall M a g v w, lookup a M = Some (Cell g v) ->
  assign true M (at_cell a) w = Some (update a (Cell (S g) w) M).
Proof. intros. unfold assign. cbn. rewrite H. reflexivity. Qed.
Lemma vector_size_spec : forall refuse layout V m c g t xs,
  lookup c V = Some (Cell g (VVec t xs)) ->
  wp (call_method refuse layout MSize (RLoc (at_cell c)) [])
     (fun s r => s = State V m /\ r = RVal (VSize (List.length xs))) (fun _ _ => False) (State V m).
Proof. intros refuse layout V m c g t xs L. unfold call_method. cbn. go. split; reflexivity. Qed.
Lemma vector_pop_back_spec : forall refuse layout V m c g t xs,
  lookup c V = Some (Cell g (VVec t xs)) -> xs <> [] ->
  wp (call_method refuse layout MPopBack (RLoc (at_cell c)) [])
     (fun s r => r = RVal VUnit /\ s = State (update c (Cell (S g) (VVec t (removelast xs))) V) m)
     (fun _ _ => False) (State V m).
Proof.
  intros refuse layout V m c g t xs L N. destruct xs as [|x xs]; [contradiction|].
  unfold call_method. cbn. go. eapply wp_store; [eapply assign_cell_bump; exact L |]. go. split; reflexivity.
Qed.
Lemma vector_clear_spec : forall refuse layout V m c g t xs,
  lookup c V = Some (Cell g (VVec t xs)) ->
  wp (call_method refuse layout MClear (RLoc (at_cell c)) [])
     (fun s r => r = RVal VUnit /\ s = State (update c (Cell (S g) (VVec t [])) V) m) (fun _ _ => False) (State V m).
Proof.
  intros refuse layout V m c g t xs L. unfold call_method. cbn. go.
  eapply wp_store; [eapply assign_cell_bump; exact L |]. go. split; reflexivity.
Qed.
Lemma vector_reserve_spec : forall refuse layout V m c g t xs r k,
  lookup c V = Some (Cell g (VVec t xs)) -> gives V r (VSize k) ->
  wp (call_method refuse layout MReserve (RLoc (at_cell c)) [r])
     (fun s v => v = RVal VUnit /\ s = State (update c (Cell (S g) (VVec t xs)) V) (S m))
     (fun s e => s = State V (S m) /\ only_allocation e) (State V m).
Proof.
  intros refuse layout V m c g t xs r k L G. unfold call_method. cbn. apply wp_chain.
  eapply wp_read; [exact G | intros ? ? Hx; exact Hx | reflexivity |]. cbn. go.
  apply wp_acquire; [|intros e A; split; [reflexivity | exact A]]. go.
  eapply wp_store; [eapply assign_cell_bump; exact L |]. go. split; reflexivity.
Qed.
Lemma storage_throws : forall r x e, only_allocation e -> throws r x e.
Proof. intros [v|q|q] x e A; cbn; auto. Qed.
(* The strong guarantee: an exception leaves the store as it was. *)
Lemma vector_push_back_spec : forall refuse layout V m c g t xs r x V1,
  lookup c V = Some (Cell g (VVec t xs)) -> taken r x V V1 -> settled layout t x -> c <> source r ->
  wp (call_method refuse layout MPushBack (RLoc (at_cell c)) [r])
     (fun s v => v = RVal VUnit /\ memory s = update c (Cell (S g) (VVec t (xs ++ [x]))) V1)
     (fun s e => memory s = V /\ throws r x e) (State V m).
Proof.
  intros refuse layout V m c g t xs r x V1 L T Sx Sc. unfold call_method. cbn. unfold append. go.
  apply wp_acquire; [|intros e A; split; [reflexivity | exact (storage_throws r x e A)]]. go.
  eapply wp_into_taken; [exact T | exact Sx | intros m' Hm | intros m' e Hm Ht; split; [reflexivity | exact Ht]]. go.
  eapply wp_store; [eapply assign_cell_bump; rewrite (taken_other _ _ _ _ _ T Sc); exact L |]. go. split; reflexivity.
Qed.

