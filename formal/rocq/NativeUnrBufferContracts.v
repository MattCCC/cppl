(* What a run of each member function of FrameBuffer does, step by step, from
   the parsed text of kernel/include/cppl/kernel/frame_buffer.hpp.

   Place under the M7 theorem. The host that is to replace the library
   sequence of NativeUnrHost.source_host by this text (tools/formal/UNR.md,
   "The host of a container's text") shows a whole member call as one
   operation of that sequence. For that it needs, of every call client code
   makes, that the run of the text ends, meets no Fault, and leaves the
   buffer and the rest of the store as the library operation would. The
   theorems named `_contract` say so, in the form `does m h Q` of
   NativeUnrBufferLogic: from EVERY continuation and frame stack, every run
   of m from the store h is finite, has only defined events, and ends in a
   return or an exception with the notes, the store and the result Q
   describes. No run is assumed to end and none is left out.

   The invariant is `buffer_at t a g data xs cap h`: the client cell a holds,
   at generation g, the header the class declares; the header names storage
   whose first length xs slots hold xs and whose other slots are vacant, or
   no storage and no capacity; the elements are settled values of the element
   type; and the capacity is one the allocator can have granted. Nothing
   else is asked of the store: other client cells, the automatic objects of
   callers and other storage are arbitrary, and an argument may be an
   element of the same buffer. Every contract gives the invariant back, for
   the new contents after a return and for the old after an exception.

   What a contract fixes beside the result:
   - the notes (NativeUnrBufferMachine.noted): the accesses the library
     sequence makes too, and every question to the allocator with its answer,
     in source order. A member function asks at (operation, asked): the
     client clock at which the call began and the number of its request;
   - the client store: only the buffer's cell changes, and its generation
     advances exactly at the normal return of pop_back, clear, reserve and
     push_back, which is where the library sequence stores the sequence;
   - the storage: after growth the old storage is gone and one new is there;
     after a refusal, or when making the element throws after a grant,
     nothing but what was there before (the handler of append returns the
     fresh storage); the destructor leaves none;
   - the automatic objects of the call are gone.

   Where the text and the library operation differ, the contract states the
   text's outcome and the difference is listed here; none is a premise.
   - pop_back on an empty buffer and operator[] out of range throw
     InvalidFrameAccess (OtherException). The library operation is undefined
     there. (pop_back_contract, index_contract.)
   - reserve(k) and append throw the length error without asking the
     allocator when k exceeds max_size(), which is
     NativeKernelFrameBuffer.max_frame (object_size E t), the greatest count
     whose bytes fit both std::size_t and the greatest distance. The library
     operation refuses by the platform's max_size E t, which is never larger
     (granted_fits, fits_frame). This is trust row frame-length. For append
     the refusal needs length xs = max_frame, which no granted capacity
     reaches when an element has two bytes or more (append_refusal_unreached).
   - Growth is exact: the count asked for is the count needed, as Slots.
     The library operation asks for what the platform's policy says.

   Elements must be settled because relocation loads every one of them: a
   buffer holding a moved-from object of a class cannot grow here (it can in
   C++, where the move constructor decides), which is stricter and not
   laxer. The object push_back(const T&) copies need not be settled: the
   element is what the conversion of its copy gives (`argument_copy`,
   NativeUnrBufferLogic.coerce_elemental), and append looks at the object
   only where it makes the element (`makes`). *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelFrameBuffer NativeUnrTarget NativeUnrBufferMachine NativeUnrBufferLibrary NativeUnrBufferSource
  NativeUnrBufferCode NativeUnrBufferLogic.
Import ListNotations.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* Tactics: one step of the machine at a time. *)
Ltac tidy := cbv beta iota zeta delta [local with_auto lands VSize]; cbn [looked peeked wrote is_seen app option_map].
(* The store written out after an operation that changes it as a whole. *)
Ltac stores := cbv beta iota delta [pushed started claimed refused ticked];
  cbn [autos next memory client blocks operation asked].
Ltac auto_fetch := first [ eassumption | apply fetch_auto_top | apply fetch_auto_next; [lia | auto_fetch] ].
Ltac fetches :=
  cbn [spot_fetch member_spot client autos blocks memory];
  first [ eassumption
        | erewrite fetch_field by eassumption; reflexivity
        | auto_fetch ].
(* A look at the object a member function is called on (set below). *)
Ltac this_step := fail.
Ltac go1 :=
  lazymatch goal with
  | |- reach _ _ (BRunning ?c ?K _) _ =>
      lazymatch c with
      | BEnter _ _ => apply reach_enter
      | BLeave _ => lazymatch K with
                    | BNoexcept :: _ => apply reach_leave_noexcept
                    | BHandler _ :: _ => apply reach_leave_handler
                    | BAutomatic _ :: _ => eapply reach_leave_auto; [apply popped_top|]
                    end
      | BBegin _ _ => apply reach_begin; stores
      | BPeek (Raw (at_cell _)) _ => this_step
      | BTurn None => apply reach_turn_again
      | BTurn (Some _) => apply reach_turn_leave
      | BReturn _ => apply reach_return
      | BRaise _ => apply reach_raise
      | BLoad _ _ => eapply reach_load; [fetches | reflexivity | ]
      | BPeek _ _ => eapply reach_peek; [fetches | ]
      | truth (HVal _) _ => rewrite truth_bool
      | into_own _ (RInt _) (HVal (VInt _ _)) _ => rewrite into_own_int
      | into_own _ RPtr (HVal (VPtr _)) _ => rewrite into_own_pointer
      | into_own _ (RInt _) (HLoc _) _ => eapply reach_into_int_loc; [fetches | ]
      | into_own _ RPtr (HLoc _) _ => eapply reach_into_pointer_loc; [fetches | ]
      | into_own _ RAny (HVal (VInt _ _)) _ => rewrite into_own_any_int
      | limit_max (RInt (KU _)) _ => rewrite limit_unsigned
      | limit_max (RInt (KI _)) _ => rewrite limit_signed
      | cmp_less (VInt _ _) (VInt _ _) _ => rewrite cmp_less_int
      | cast (RInt _) (VInt (KI _) _) _ => rewrite cast_signed
      | copy (VInt _ _) _ => rewrite copy_int
      | combine BNe (VPtr (Some _)) (VPtr None) _ => rewrite combine_set
      | combine BNe (VPtr None) (VPtr None) _ => rewrite combine_null
      end
  | |- reach _ _ (BUnwound _ (BAutomatic _ :: _) _) _ => eapply reach_unwind_auto; [apply popped_top|]
  | |- reach _ _ (BUnwound _ (BTurns _ _ :: _) _) _ => apply reach_unwind_turns
  | |- reach _ _ (BUnwound _ (BCaller _ :: _) _) _ => apply reach_unwind_caller
  end; tidy.
Ltac go := repeat go1.
Ltac open := cbn [kernel_ops real_ops o_into o_truth o_combine o_compound o_assign o_cast o_limit o_less o_arm
  o_element o_construct o_destroy o_allocate o_deallocate o_span o_fresh o_blank]; tidy.
(* A comparison of two integers that have their values in the common type. *)
Ltac compare := erewrite combine_compares;
  [ | reflexivity | first [reflexivity | apply in_kind_size; eassumption]
    | first [reflexivity | apply in_kind_size; eassumption] | reflexivity ]; tidy.
Ltac returns := apply reach_here; eexists _, (Normal _); split; [reflexivity|].
Ltac throws := apply reach_here; eexists _, (Thrown _); split; [reflexivity|].

Section Contracts.
Variable E : platform.
Local Abbreviation L := kernel_layout.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation enter := (kernel_buffer E).
Local Abbreviation body := (member_body kernel_names E kernel_functions kernel_ops).
Local Abbreviation reaches := (reach E enter).
Local Abbreviation does := (bwp E enter).

Lemma header_parts_header : forall t data n cap,
  header_parts F (header F t data n cap) = Some (t, data, Z.to_nat (Z.of_nat n)).
Proof. intros t [b|] n cap; reflexivity. Qed.
Lemma proper_header : forall t data n cap, proper (header F t data n cap) = true.
Proof. intros t [b|] n cap; reflexivity. Qed.
Lemma update_over_put : forall a c g v w M, lookup a M = Some (Cell g w) -> update a c (put a v M) = update a c M.
Proof. intros a c g v w M H. rewrite <- (update_put a g v w M H). apply update_update. Qed.

(* ------------------------------------------------------------------------ *)
(* A call of client code on the buffer in cell a (NativeUnrBufferSource.
   member_call) around what the member function does. The record of the call
   begins with what the library sequence does before the operation and ends
   with the structural change it makes. *)
Definition opening (seen asks : bool) (a : nat) (v : value) : list note :=
  (if seen then [Looked (Seen (Raw (at_cell a))) v] else []) ++ (if asks then [Began (at_cell a)] else []).
Definition renewed (a g : nat) (v : value) (h : hstore) : hstore :=
  HStore (State (update a (Cell (S g) v) (memory (client h))) (next (client h))) (autos h) (blocks h)
    (operation h) (asked h).
Lemma member_call_rule : forall i (seen asks structural : bool) a args t data n cap g M c A B op q
    (Q Q' : list note -> hstore -> ending hrv -> Prop),
  lookup a M = Some (Cell g (header F t data n cap)) ->
  does (body t i (HLoc (Raw (at_cell a)) :: args))
    (if asks then started (HStore (State M c) A B op q) else HStore (State M c) A B op q) Q ->
  (forall ns h' r, Q ns h' r ->
     match r with
     | Thrown e => Q' (opening seen asks a (header F t data n cap) ++ ns) h' (Thrown e)
     | Normal x =>
         if structural then
           exists g' v, lookup a (memory (client h')) = Some (Cell g' v) /\
             Q' (opening seen asks a (header F t data n cap) ++ ns ++ [Wrote true (Seen (Raw (at_cell a))) v])
                (renewed a g' v h') (Normal x)
         else Q' (opening seen asks a (header F t data n cap) ++ ns) h' (Normal x)
     end) ->
  does (member_call F i seen asks structural (at_cell a) args) (HStore (State M c) A B op q) Q'.
Proof.
  intros i seen asks structural a args t data n cap g M c A B op q Q Q' Hc W Post k K.
  unfold member_call, sequel, load, peek.
  assert (Rest : forall (R : list note -> bconfig -> Prop),
    (forall ns h' r, Q ns h' r -> reaches (lands
        (fun r0 => (if structural then renew (at_cell a) else done tt) (fun _ => done r0 k)) K h' r)
        (fun ms => R ((if asks then [Began (at_cell a)] else []) ++ ns ++ ms))) ->
    reaches (BRunning (match header_parts F (header F t data n cap) with
       | Some (t0, _, _) => fun k0 => (if asks then start (at_cell a) else done tt)
           (fun _ => call t0 i (HLoc (Raw (at_cell a)) :: args)
              (fun r0 => (if structural then renew (at_cell a) else done tt) (fun _ => done r0 k0)))
       | None => fault Library end k) K (HStore (State M c) A B op q)) R).
  { intros R Next. rewrite header_parts_header. cbv beta iota. destruct asks.
    - unfold start. apply reach_start. unfold call.
      eapply reach_called; [reflexivity | exact W |]. intros ns h' r HQ. exact (Next ns h' r HQ).
    - unfold done at 1. unfold call.
      eapply reach_called; [reflexivity | exact W |]. intros ns h' r HQ. exact (Next ns h' r HQ). }
  assert (Fin : forall ns h' r, Q ns h' r -> reaches (lands
        (fun r0 => (if structural then renew (at_cell a) else done tt) (fun _ => done r0 k)) K h' r)
        (fun ms y => exists h1 r1, y = lands k K h1 r1 /\
           Q' (opening seen asks a (header F t data n cap) ++ ns ++ ms) h1 r1)).
  { intros ns h' r HQ. specialize (Post ns h' r HQ). destruct r as [x|e]; cbn [lands].
    - destruct structural.
      + destruct Post as (g' & v & Lk & HQ'). unfold renew, sequel, peek, store, done.
        eapply reach_peek; [exact (fetch_cell _ _ _ _ Lk)|]. cbn [peeked is_seen app].
        eapply reach_write; [cbn [spot_assign]; rewrite (assign_whole _ _ _ _ v Lk); reflexivity|].
        cbn [wrote is_seen app]. apply reach_here.
        exists (renewed a g' v h'), (Normal x). split; [reflexivity | exact HQ'].
      + unfold done. apply reach_here. exists h', (Normal x). split; [reflexivity | rewrite app_nil_r; exact Post].
    - apply reach_here. exists h', (Thrown e). split; [reflexivity | rewrite app_nil_r; exact Post]. }
  destruct seen.
  - eapply reach_load; [exact (fetch_cell _ _ _ _ Hc) | apply proper_header |]. cbn [looked is_seen app].
    apply Rest. intros ns h' r HQ. apply (reach_mono _ _ _ _ _ (Fin ns h' r HQ)).
    intros ms y (h1 & r1 & -> & H). exists h1, r1. split; [reflexivity|].
    unfold opening in H. destruct asks; cbn [app] in H |- *; exact H.
  - eapply reach_peek; [exact (fetch_cell _ _ _ _ Hc)|]. cbn [peeked is_seen app].
    apply Rest. intros ns h' r HQ. apply (reach_mono _ _ _ _ _ (Fin ns h' r HQ)).
    intros ms y (h1 & r1 & -> & H). exists h1, r1. split; [reflexivity|].
    unfold opening in H. destruct asks; cbn [app] in H |- *; exact H.
Qed.

(* The buffer in client cell a holds xs with room for cap: its header names
   storage b whose first length xs slots are alive and the rest vacant, or no
   storage and no room. The storage is no larger than an object can be, which
   is what the allocator granted. *)
Definition buffer_at (t : rty) (a g : nat) (data : option nat) (xs : list value) (cap : nat) (h : hstore) : Prop :=
  lookup a (memory (client h)) = Some (Cell g (header F t data (List.length xs) cap)) /\
  List.length xs <= cap /\ (Z.of_nat cap * object_size E t <= difference_max)%Z /\
  Forall (settled L t) xs /\
  match data with
  | None => cap = 0
  | Some b => b < next (blocks h) /\ exists gb, lookup b (memory (blocks h)) = Some (Cell gb (slots t xs cap))
  end.

Lemma fits_word : forall t cap, (Z.of_nat cap * object_size E t <= difference_max)%Z -> word cap.
Proof.
  intros t cap H. pose proof (object_positive E t). unfold word. unfold difference_max, size_bits in H.
  assert (Z.of_nat cap <= Z.of_nat cap * object_size E t)%Z by nia. lia.
Qed.

(* size(). *)
Lemma size_body : forall t a g data n cap M c A B op q,
  lookup a M = Some (Cell g (header F t data n cap)) -> word n ->
  does (body t 89 [HLoc (Raw (at_cell a))]) (HStore (State M c) A B op q)
    (fun ns h' r => ns = [] /\ h' = HStore (State M c) A B op q /\ r = Normal (HVal (VSize n))).
Proof.
  intros t a g data n cap M c A B op q Hc W k K. rewrite code_89_eq. unfold code_89. open.
  go. rewrite convert_size by exact W. go. returns. auto.
Qed.
Theorem size_contract : forall t a g data xs cap M c A B op q,
  buffer_at t a g data xs cap (HStore (State M c) A B op q) ->
  does (member_call F 89 true false false (at_cell a) []) (HStore (State M c) A B op q)
    (fun ns h' r => ns = [Looked (Seen (Raw (at_cell a))) (header F t data (List.length xs) cap)] /\
                    h' = HStore (State M c) A B op q /\ r = Normal (HVal (VSize (List.length xs)))).
Proof.
  intros t a g data xs cap M c A B op q (Hc & Le & Fit & _ & _).
  eapply member_call_rule;
    [exact Hc | apply (size_body t a g data (List.length xs) cap); [exact Hc | exact (word_le _ _ (fits_word _ _ Fit) Le)] |].
  intros ns h' r (-> & -> & ->). cbn [opening app]. auto.
Qed.

(* The header with the pointer it holds written out, and the members of a
   header after one of them was written. *)
Ltac expand H := unfold header in H; cbn [option_map] in H.
Lemma reach_bump_size : forall op a (kont : hrv -> bcommand) K M n A B opn q g t data s s' cap
    (R : list note -> bconfig -> Prop),
  lookup a M = Some (Cell g (header F t data s cap)) -> word s -> word s' ->
  exact_result op (Z.of_nat s) 1 = Some (Z.of_nat s') -> match op with BAdd | BSub => True | _ => False end ->
  reaches (BRunning (kont (HLoc (Raw (member (at_cell a) 129%positive)))) K
    (HStore (State (put a (header F t data s' cap) M) n) A B opn q)) R ->
  reaches (BRunning (compound L op (member_spot (Raw (at_cell a)) 129%positive) (HVal (VInt (KI 32) 1)) kont) K
    (HStore (State M n) A B opn q)) R.
Proof.
  intros op a kont K M n A B opn q g t data s s' cap R Hc Ws Ws' Ex Op H.
  eapply reach_bump_field; [exact Hc | reflexivity | exact Ws | exact Ws' | exact Ex | exact Op | reflexivity | exact H].
Qed.

(* operator std::span<const T>(). *)
Lemma span_body : forall t a g data xs cap M c A B m op q,
  buffer_at t a g data xs cap (HStore (State M c) A (State B m) op q) ->
  does (body t 92 [HLoc (Raw (at_cell a))]) (HStore (State M c) A (State B m) op q)
    (fun ns h' r => ns = [] /\ h' = HStore (State M c) A (State B m) op q /\
       r = Normal (HVal match data with Some b => VSpan (at_cell b) 0 (List.length xs) | None => null_span end)).
Proof.
  intros t a g data xs cap M c A B m op q (Hc & Le & Fit & _ & Hd) k K. cbn [client memory blocks] in Hc, Hd.
  rewrite code_92_eq. unfold code_92. open. destruct data as [b|]; expand Hc.
  - destruct Hd as (_ & gb & Hb). go.
    eapply reach_span; [exact (fetch_cell _ _ _ _ Hb) | rewrite length_app; lia |]. go. returns. auto.
  - subst cap. destruct xs; [|cbn [List.length] in Le; lia]. go. rewrite span_null. go. returns. auto.
Qed.
Theorem span_contract : forall t a g data xs cap M c A B m op q,
  buffer_at t a g data xs cap (HStore (State M c) A (State B m) op q) ->
  does (member_call F 92 true false false (at_cell a) []) (HStore (State M c) A (State B m) op q)
    (fun ns h' r => ns = [Looked (Seen (Raw (at_cell a))) (header F t data (List.length xs) cap)] /\
       h' = HStore (State M c) A (State B m) op q /\
       r = Normal (HVal match data with Some b => VSpan (at_cell b) 0 (List.length xs) | None => null_span end)).
Proof.
  intros t a g data xs cap M c A B m op q H. pose proof H as (Hc & _).
  eapply member_call_rule; [exact Hc | exact (span_body _ _ _ _ _ _ _ _ _ _ _ _ _ H) |].
  intros ns h' r (-> & -> & ->). cbn [opening app]. auto.
Qed.

(* operator[](std::size_t). Out of range it throws InvalidFrameAccess. *)
Lemma index_body : forall t a g data xs cap i M c A n B m op q,
  buffer_at t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) -> word i ->
  does (body t 93 [HLoc (Raw (at_cell a)); HVal (VSize i)]) (HStore (State M c) (State A n) (State B m) op q)
    (fun ns h' r => ns = [] /\ h' = HStore (State M c) (State A (S n)) (State B m) op q /\
       ((i < List.length xs /\ exists b, data = Some b /\ r = Normal (HLoc (Slot (slot b i)))) \/
        (List.length xs <= i /\ r = Thrown OtherException))).
Proof.
  intros t a g data xs cap i M c A n B m op q (Hc & Le & Fit & _ & Hd) W k K. cbn [client memory blocks] in Hc, Hd.
  assert (Wn : word (List.length xs)) by exact (word_le _ _ (fits_word _ _ Fit) Le).
  rewrite code_93_eq. unfold code_93. open. go. rewrite convert_size by exact W. tidy. go. compare. go.
  destruct (Z.leb_spec (Z.of_nat (List.length xs)) (Z.of_nat i)); tidy.
  - go. throws. split; [reflexivity|]. split; [reflexivity|]. right. split; [lia | reflexivity].
  - destruct data as [b|]; [|subst cap; lia]. expand Hc. destruct Hd as (_ & gb & Hb).
    eapply reach_element; [fetches | fetches | exact (fetch_cell _ _ _ _ Hb) | rewrite length_app; lia
                          | reflexivity | reflexivity |]. tidy. go. returns.
    split; [reflexivity|]. split; [reflexivity|]. left. split; [lia|]. exists b. auto.
Qed.
Theorem index_contract : forall t a g data xs cap i M c A n B m op q,
  buffer_at t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) -> word i ->
  does (member_call F 93 true false false (at_cell a) [HVal (VSize i)])
    (HStore (State M c) (State A n) (State B m) op q)
    (fun ns h' r => ns = [Looked (Seen (Raw (at_cell a))) (header F t data (List.length xs) cap)] /\
       h' = HStore (State M c) (State A (S n)) (State B m) op q /\
       ((i < List.length xs /\ exists b, data = Some b /\ r = Normal (HLoc (Slot (slot b i)))) \/
        (List.length xs <= i /\ r = Thrown OtherException))).
Proof.
  intros t a g data xs cap i M c A n B m op q H W. pose proof H as (Hc & _).
  eapply member_call_rule; [exact Hc | exact (index_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H W) |].
  intros ns h' r (-> & -> & [(Lt & b & -> & ->)|(Ge & ->)]); cbn [opening app]; split; auto.
  - split; [reflexivity|]. left. split; [exact Lt|]. exists b. auto.
Qed.

(* pop_back(). On an empty buffer it throws InvalidFrameAccess. *)
Lemma pop_back_body : forall t a g data xs cap M c A B m op q,
  buffer_at t a g data xs cap (HStore (State M c) A (State B m) op q) ->
  does (body t 98 [HLoc (Raw (at_cell a))]) (HStore (State M c) A (State B m) op q)
    (fun ns h' r => ns = [] /\
       (xs = [] -> h' = HStore (State M c) A (State B m) op q /\ r = Thrown OtherException) /\
       (xs <> [] -> exists b, data = Some b /\ r = Normal (HVal VUnit) /\
          h' = HStore (State (put a (header F t data (List.length (removelast xs)) cap) M) c) A
                 (State (put b (slots t (removelast xs) cap) B) m) op q)).
Proof.
  intros t a g data xs cap M c A B m op q (Hc & Le & Fit & Hs & Hd) k K. cbn [client memory blocks] in Hc, Hd.
  assert (Wn : word (List.length xs)) by exact (word_le _ _ (fits_word _ _ Fit) Le).
  rewrite code_98_eq. unfold code_98. open. go. compare. go.
  destruct (snoc_cases _ xs) as [->|(ys & x & ->)].
  - change (Z.of_nat (List.length (@nil value)) =? 0)%Z with true. tidy. go. throws.
    split; [reflexivity|]. split; [auto | intros N; contradiction].
  - assert (Len : List.length (ys ++ [x]) = S (List.length ys)) by (rewrite length_app; cbn [List.length]; lia).
    rewrite Len in *. destruct (Z.eqb_spec (Z.of_nat (S (List.length ys))) 0); [lia|]. tidy.
    destruct data as [b|]; [|subst cap; lia]. destruct Hd as (_ & gb & Hb). rewrite slots_snoc in Hb.
    eapply (reach_bump_size BSub) with (s' := List.length ys);
      [exact Hc | exact Wn | exact (word_le _ _ Wn (Nat.le_succ_diag_r _))
      | cbn [exact_result]; f_equal; lia | exact I |]. tidy.
    pose proof (lookup_put_same a (header F t (Some b) (List.length ys) cap) M g _ Hc) as Hc'. expand Hc'.
    go.
    eapply reach_offset; [exact (fetch_cell _ _ _ _ Hb) | rewrite length_app; cbn [List.length]; lia |].
    replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length ys))) with (List.length ys) by lia.
    apply Forall_app in Hs. destruct Hs as [_ Hx]. inversion Hx as [|x' l' Sx _]; subst.
    eapply reach_destroy; [exact Hb | apply nth_error_app_at | exact (settled_occupied _ _ _ Sx) | apply list_set_app |].
    rewrite <- (slots_vacant t ys cap) by lia. tidy. returns.
    split; [reflexivity|]. split; [intros N; destruct ys; discriminate N|]. intros _. exists b.
    split; [reflexivity|]. split; [reflexivity|]. rewrite removelast_last. reflexivity.
Qed.
Theorem pop_back_contract : forall t a g data xs cap M c A B m op q,
  buffer_at t a g data xs cap (HStore (State M c) A (State B m) op q) ->
  does (member_call F 98 true false true (at_cell a) []) (HStore (State M c) A (State B m) op q)
    (fun ns h' r =>
       (xs = [] -> ns = [Looked (Seen (Raw (at_cell a))) (header F t data 0 cap)] /\
                   h' = HStore (State M c) A (State B m) op q /\ r = Thrown OtherException) /\
       (xs <> [] -> exists b, data = Some b /\ r = Normal (HVal VUnit) /\
          ns = [Looked (Seen (Raw (at_cell a))) (header F t data (List.length xs) cap);
                Wrote true (Seen (Raw (at_cell a))) (header F t data (List.length (removelast xs)) cap)] /\
          h' = HStore (State (update a (Cell (S g) (header F t data (List.length (removelast xs)) cap)) M) c) A
                 (State (put b (slots t (removelast xs) cap) B) m) op q /\
          buffer_at t a (S g) data (removelast xs) cap h')).
Proof.
  intros t a g data xs cap M c A B m op q H. pose proof H as (Hc & Le & Fit & Hs & Hd).
  cbn [client memory blocks next] in Hc, Hd.
  eapply member_call_rule; [exact Hc | exact (pop_back_body _ _ _ _ _ _ _ _ _ _ _ _ _ H) |].
  intros ns h' r (-> & Empty & Full). destruct (snoc_cases _ xs) as [->|(ys & x & ->)].
  - destruct (Empty eq_refl) as (-> & ->). cbn [opening app List.length]. split; [auto | intros N; contradiction].
  - destruct (Full ltac:(intros N; destruct ys; discriminate N)) as (b & -> & -> & ->).
    destruct Hd as (Lt & gb & Hb). rewrite removelast_last.
    exists g, (header F t (Some b) (List.length ys) cap). split.
    + cbn [client memory]. exact (lookup_put_same _ _ _ _ _ Hc).
    + split; [intros N; destruct ys; discriminate N|]. intros _. exists b. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. unfold renewed. cbn [client memory next autos blocks operation asked].
      rewrite (update_over_put _ _ _ _ _ _ Hc). split; [reflexivity|].
      apply Forall_app in Hs. rewrite length_app in Le. cbn [List.length] in Le.
      split; [exact (lookup_update_same _ _ _ _ Hc)|]. split; [lia|]. split; [exact Fit|]. split; [apply Hs|].
      split; [exact Lt|]. exists gb. exact (lookup_put_same _ _ _ _ _ Hb).
Qed.

Lemma reach_this : forall a (kont : value -> bcommand) K M n A B op q g t data s cap (R : list note -> bconfig -> Prop),
  lookup a M = Some (Cell g (header F t data s cap)) ->
  reaches (BRunning (kont (VObj 20%positive
      [(127%positive, allocator_value t); (128%positive, VPtr (option_map (fun b => slot b 0) data));
       (129%positive, VSize s); (130%positive, VSize cap)])) K (HStore (State M n) A B op q)) R ->
  reaches (BRunning (BPeek (Raw (at_cell a)) kont) K (HStore (State M n) A B op q)) R.
Proof. intros a kont K M n A B op q g t data s cap R Hc H. eapply reach_peek; [exact (fetch_cell _ _ _ _ Hc)|]. exact H. Qed.
Ltac this_step ::= eapply reach_this; [eassumption|].

(* clear(): pop_back() while there is an element. *)
Lemma clear_body : forall t a g data xs cap M c A B m op q,
  buffer_at t a g data xs cap (HStore (State M c) A (State B m) op q) ->
  does (body t 99 [HLoc (Raw (at_cell a))]) (HStore (State M c) A (State B m) op q)
    (fun ns h' r => ns = [] /\ r = Normal (HVal VUnit) /\
       h' = HStore (State (put a (header F t data 0 cap) M) c) A
              (State match data with Some b => put b (slots t [] cap) B | None => B end m) op q).
Proof.
  intros t a g data xs cap M c A B m op q (Hc & Le & Fit & Hs & Hd) k K. cbn [client memory blocks next] in Hc, Hd.
  pose proof (fits_word _ _ Fit) as Wc.
  rewrite code_99_eq. unfold code_99. open. go. apply reach_loop.
  match goal with |- reach _ _ (BRunning ?turn (BTurns ?turn ?kk :: ?KK) _) ?R =>
    set (T := turn); set (After := kk) end.
  destruct data as [b|].
  - destruct Hd as (Lt & gb & Hb).
    assert (Loop : forall ys M1 B1,
      lookup a M1 = Some (Cell g (header F t (Some b) (List.length ys) cap)) ->
      lookup b B1 = Some (Cell gb (slots t ys cap)) -> List.length ys <= cap -> Forall (settled L t) ys ->
      reaches (BRunning (After HNext) (BNoexcept :: K)
        (HStore (State (put a (header F t (Some b) 0 cap) M1) c) A (State (put b (slots t [] cap) B1) m) op q))
        (fun ns y => exists h' r, y = lands k K h' r /\ ns = [] /\ r = Normal (HVal VUnit) /\
           h' = HStore (State (put a (header F t (Some b) 0 cap) M) c) A (State (put b (slots t [] cap) B) m) op q) ->
      reaches (BRunning T (BTurns T After :: BNoexcept :: K) (HStore (State M1 c) A (State B1 m) op q))
        (fun ns y => exists h' r, y = lands k K h' r /\ ns = [] /\ r = Normal (HVal VUnit) /\
           h' = HStore (State (put a (header F t (Some b) 0 cap) M) c) A (State (put b (slots t [] cap) B) m) op q)).
    { induction ys as [|x ys IH] using rev_ind; intros M1 B1 H1 H2 Le1 S1 Fin.
      - unfold T at 1. go. compare. go. change (Z.of_nat (List.length (@nil value)) =? 0)%Z with true.
        cbn [negb]. tidy. go. change (List.length (@nil value)) with 0 in H1.
        rewrite (put_same _ _ _ _ H1), (put_same _ _ _ _ H2) in Fin. exact Fin.
      - assert (Len : List.length (ys ++ [x]) = S (List.length ys)) by (rewrite length_app; cbn [List.length]; lia).
        rewrite Len in *. assert (Wn : word (S (List.length ys))) by exact (word_le _ _ Wc Le1).
        unfold T at 1. go. compare. go.
        destruct (Z.eqb_spec (Z.of_nat (S (List.length ys))) 0); [lia|]. cbn [negb]. tidy.
        rewrite slots_snoc in H2.
        eapply (reach_bump_size BSub) with (s' := List.length ys);
          [exact H1 | exact Wn | exact (word_le _ _ Wn (Nat.le_succ_diag_r _))
          | cbn [exact_result]; f_equal; lia | exact I |]. tidy.
        pose proof (lookup_put_same a (header F t (Some b) (List.length ys) cap) M1 g _ H1) as H1'.
        go.
        eapply reach_offset; [exact (fetch_cell _ _ _ _ H2) | rewrite length_app; cbn [List.length]; lia |].
        replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length ys))) with (List.length ys) by lia.
        apply Forall_app in S1. destruct S1 as [Sy Sx]. inversion Sx as [|x' l' Sx' _]; subst.
        eapply reach_destroy; [exact H2 | apply nth_error_app_at | exact (settled_occupied _ _ _ Sx') | apply list_set_app |].
        rewrite <- (slots_vacant t ys cap) by lia. tidy. go.
        apply IH; [exact H1' | exact (lookup_put_same _ _ _ _ _ H2) | lia | exact Sy |].
        rewrite !put_put. exact Fin. }
    apply (Loop xs M B Hc Hb Le Hs). unfold After. tidy. go. returns. auto.
  - subst cap. destruct xs; [|cbn [List.length] in Le; lia].
    unfold T at 1. go. compare. go. change (Z.of_nat (List.length (@nil value)) =? 0)%Z with true.
    cbn [negb]. tidy. go. unfold After. tidy. go. returns.
    change (List.length (@nil value)) with 0 in Hc. rewrite (put_same _ _ _ _ Hc). auto.
Qed.
Theorem clear_contract : forall t a g data xs cap M c A B m op q,
  buffer_at t a g data xs cap (HStore (State M c) A (State B m) op q) ->
  does (member_call F 99 true false true (at_cell a) []) (HStore (State M c) A (State B m) op q)
    (fun ns h' r => r = Normal (HVal VUnit) /\
       ns = [Looked (Seen (Raw (at_cell a))) (header F t data (List.length xs) cap);
             Wrote true (Seen (Raw (at_cell a))) (header F t data 0 cap)] /\
       h' = HStore (State (update a (Cell (S g) (header F t data 0 cap)) M) c) A
              (State match data with Some b => put b (slots t [] cap) B | None => B end m) op q /\
       buffer_at t a (S g) data [] cap h').
Proof.
  intros t a g data xs cap M c A B m op q H. pose proof H as (Hc & Le & Fit & Hs & Hd).
  cbn [client memory blocks next] in Hc, Hd.
  eapply member_call_rule; [exact Hc | exact (clear_body _ _ _ _ _ _ _ _ _ _ _ _ _ H) |].
  intros ns h' r (-> & -> & ->). exists g, (header F t data 0 cap). split.
  - cbn [client memory]. exact (lookup_put_same _ _ _ _ _ Hc).
  - split; [reflexivity|]. split; [reflexivity|]. unfold renewed. cbn [client memory next autos blocks operation asked].
    rewrite (update_over_put _ _ _ _ _ _ Hc). split; [reflexivity|].
    split; [exact (lookup_update_same _ _ _ _ Hc)|]. split; [cbn [List.length]; lia|]. split; [exact Fit|].
    split; [constructor|]. destruct data as [b|]; [|exact Hd]. destruct Hd as (Lt & gb & Hb).
    split; [exact Lt|]. exists gb. exact (lookup_put_same _ _ _ _ _ Hb).
Qed.

(* ~FrameBuffer(): clear(), then the storage goes back to the allocator. The
   header still names it; the object's lifetime ends with this call. *)
Lemma destructor_body : forall t a g data xs cap M c A B m op q,
  buffer_at t a g data xs cap (HStore (State M c) A (State B m) op q) ->
  does (body t 88 [HLoc (Raw (at_cell a))]) (HStore (State M c) A (State B m) op q)
    (fun ns h' r => ns = [] /\ r = Normal (HVal VUnit) /\
       h' = HStore (State (put a (header F t data 0 cap) M) c) A
              (State match data with Some b => drop b B | None => B end m) op q).
Proof.
  intros t a g data xs cap M c A B m op q H k K. pose proof H as (Hc & Le & Fit & Hs & Hd).
  cbn [client memory blocks next] in Hc, Hd.
  rewrite code_88_eq. unfold code_88. open. go.
  eapply reach_called; [reflexivity | exact (clear_body _ _ _ _ _ _ _ _ _ _ _ _ _ H) |].
  intros ns h' r (-> & -> & ->). tidy.
  pose proof (lookup_put_same a (header F t data 0 cap) M g _ Hc) as Hc'.
  destruct data as [b|].
  - destruct Hd as (Lt & gb & Hb). pose proof (lookup_put_same b (slots t [] cap) B gb _ Hb) as Hb'.
    rewrite slots_empty in Hb' |- *. go.
    eapply reach_release; [exact Hb' | apply repeat_length | apply forallb_vacant |]. tidy.
    rewrite drop_put_same. go. returns. auto.
  - go. returns. auto.
Qed.
Theorem destructor_contract : forall t a g data xs cap M c A B m op q,
  buffer_at t a g data xs cap (HStore (State M c) A (State B m) op q) ->
  does (member_call F 88 false false false (at_cell a) []) (HStore (State M c) A (State B m) op q)
    (fun ns h' r => ns = [] /\ r = Normal (HVal VUnit) /\
       h' = HStore (State (put a (header F t data 0 cap) M) c) A
              (State match data with Some b => drop b B | None => B end m) op q).
Proof.
  intros t a g data xs cap M c A B m op q H. pose proof H as (Hc & _).
  eapply member_call_rule; [exact Hc | exact (destructor_body _ _ _ _ _ _ _ _ _ _ _ _ _ H) |].
  intros ns h' r (-> & -> & ->). cbn [opening app]. auto.
Qed.

(* FrameBuffer() = default: the header of an empty buffer without storage. *)
Lemma constructor_body : forall t h,
  does (body t 83 []) h (fun ns h' r => ns = [] /\ h' = h /\ r = Normal (HVal (header F t None 0 0))).
Proof. intros t h k K. rewrite code_83_eq. unfold code_83. open. go. returns. auto. Qed.

(* max_size(): what fits in the greatest size and the greatest distance. *)
Lemma in_kind_object : forall t, in_kind (KU 64) (object_size E t) = true.
Proof.
  intros t. apply in_range. pose proof (object_positive E t). pose proof (object_bounded E t).
  unfold difference_max, size_bits in *. cbn [lowest highest]. lia.
Qed.
Lemma arm_distance : forall z (m : bprog hrv) (k : hrv -> bcommand),
  take_arm
    (arm_rule_of (ECast (TyName "std::size_t"%string []) (EId "distance"%string [])) (Some (RInt (KU 64)))
       match declared RAny (VInt (KU 64) z) with RAny => None | _ => Some (declared RAny (VInt (KU 64) z)) end)
    (arm_copy_of (Some (RInt (KU 64)))
       match declared RAny (VInt (KU 64) z) with RAny => None | _ => Some (declared RAny (VInt (KU 64) z)) end
       (Some Prvalue) (Some Lvalue)) m k = m k.
Proof. reflexivity. Qed.
Lemma arm_bytes : forall z (m : bprog hrv) (k : hrv -> bcommand),
  take_arm
    (arm_rule_of (EId "bytes"%string [])
       match declared RAny (VInt (KU 64) z) with RAny => None | _ => Some (declared RAny (VInt (KU 64) z)) end
       (Some (RInt (KU 64))))
    (arm_copy_of
       match declared RAny (VInt (KU 64) z) with RAny => None | _ => Some (declared RAny (VInt (KU 64) z)) end
       (Some (RInt (KU 64))) (Some Lvalue) (Some Prvalue)) m k = m (fun r => obtain r (fun v => k (HVal v))).
Proof. reflexivity. Qed.
Lemma max_size_body : forall t C A n B op q,
  does (body t 94 []) (HStore C (State A n) B op q)
    (fun ns h' r => ns = [] /\ h' = HStore C (State A (S (S n))) B op q /\
       r = Normal (HVal (VInt (KU 64) (max_frame (object_size E t))))).
Proof.
  intros t C A n B op q k K. rewrite code_94_eq. unfold code_94. open.
  pose proof (object_positive E t) as Pos. pose proof (object_bounded E t) as Bound.
  unfold difference_max, size_bits in Bound.
  go. rewrite combine_divides by (first [reflexivity | apply in_kind_object | lia]). tidy. go.
  pose proof (quotient_bounds (2 ^ 64 - 1) (object_size E t) ltac:(lia) Pos) as Quot.
  destruct (Z.ltb_spec (2 ^ (64 - 1) - 1) ((2 ^ 64 - 1) / object_size E t)); tidy.
  - rewrite arm_distance. tidy. go. returns. split; [reflexivity|]. split; [reflexivity|].
    unfold max_frame. rewrite Z.min_l by lia. reflexivity.
  - rewrite arm_bytes. tidy. unfold obtain, sequel, load. go. returns. split; [reflexivity|]. split; [reflexivity|].
    unfold max_frame. rewrite Z.min_r by lia. unfold convert. rewrite in_range by (cbn [lowest highest]; lia).
    reflexivity.
Qed.

(* A count or a pointer passed to a member function: a value, or what an
   object the caller named holds. *)
Definition size_arg (h : hstore) (r : hrv) (k : nat) : Prop :=
  match r with
  | HVal v => v = VSize k
  | HLoc l => is_seen l = false /\ spot_fetch h l = Some (VSize k)
  | HMove _ => False
  end.
Lemma reach_size_arg : forall r k (kont : value -> bcommand) K h (R : list note -> bconfig -> Prop),
  size_arg h r k -> word k ->
  reaches (BRunning (kont (VSize k)) K h) R -> reaches (BRunning (into_own L (RInt (KU 64)) r kont) K h) R.
Proof.
  intros r k kont K h R Arg W H.
  destruct r as [v|l|l]; cbn [size_arg] in Arg; [subst v | destruct Arg as [Sl Fl] | contradiction].
  - rewrite into_own_size by exact W. exact H.
  - eapply reach_into_int_loc; [exact Fl|]. unfold looked. rewrite Sl. cbn [app].
    rewrite convert_size by exact W. exact H.
Qed.

Lemma frame_ok : forall t, sizeof_ok (object_size E t).
Proof.
  intros t. pose proof (object_positive E t). pose proof (object_bounded E t).
  unfold sizeof_ok, difference_max, size_bits in *. lia.
Qed.
Lemma in_kind_max_frame : forall t, in_kind (KU 64) (max_frame (object_size E t)) = true.
Proof.
  intros t. pose proof (max_frame_nonneg _ (frame_ok t)). pose proof (max_frame_word _ (frame_ok t)).
  apply in_range. cbn [lowest highest]. lia.
Qed.

(* allocate(count): FrameLengthError beyond max_size(), else what the
   allocator says to one request, the next of the operation in progress. *)
Lemma allocate_body : forall t l r k M c A n B m op q,
  size_arg (HStore (State M c) (State A n) (State B m) op q) r k -> word k ->
  does (body t 100 [HLoc l; r]) (HStore (State M c) (State A n) (State B m) op q)
    (fun ns h' r' =>
       if (max_frame (object_size E t) <? Z.of_nat k)%Z then
         ns = [] /\ r' = Thrown (ArrayLengthFailure None) /\
         h' = HStore (State M c) (State A (S (S (S n)))) (State B m) op q
       else
         match serve E op q [Slots t (object_size E t) (Z.of_nat k)] with
         | Some e => ns = [Claimed op q [Slots t (object_size E t) (Z.of_nat k)] (Some e)] /\ r' = Thrown e /\
                     h' = HStore (State M c) (State A (S (S (S n)))) (State B m) op (S q)
         | None => ns = [Claimed op q [Slots t (object_size E t) (Z.of_nat k)] None] /\
                   r' = Normal (HVal (VPtr (Some (slot m 0)))) /\
                   h' = HStore (State M c) (State A (S (S (S n))))
                          (State ((m, Cell 0 (VVec t (List.repeat vacant k))) :: B) (S m)) op (S q)
         end).
Proof.
  intros t l r k M c A n B m op q Arg W kk K. rewrite code_100_eq. unfold code_100. open.
  eapply reach_size_arg; [exact Arg | exact W |]. tidy. go.
  eapply reach_called; [reflexivity | apply max_size_body |]. intros ns h' r0 (-> & -> & ->). tidy.
  erewrite combine_compares;
    [| reflexivity | apply in_kind_size; exact W | apply in_kind_max_frame | reflexivity].
  tidy. go. destruct (Z.ltb_spec (max_frame (object_size E t)) (Z.of_nat k)); tidy.
  - go. throws. auto.
  - go. apply reach_claim; stores; [intros e Se | intros Sn].
    + go. throws. rewrite Se. auto.
    + rewrite Nat2Z.id. go. returns. rewrite Sn. auto.
Qed.

(* Two blocks of storage, the old one and the fresh one, after writes to both. *)
Lemma lookup_old : forall b f gb vo0 vo vf B, b <> f -> lookup b B = Some (Cell gb vo0) ->
  lookup b (put f vf (put b vo B)) = Some (Cell gb vo).
Proof. intros b f gb vo0 vo vf B N H. rewrite lookup_put_other by exact N. exact (lookup_put_same _ _ _ _ _ H). Qed.
Lemma lookup_new : forall b f gf vf0 vo vf B, b <> f -> lookup f B = Some (Cell gf vf0) ->
  lookup f (put f vf (put b vo B)) = Some (Cell gf vf).
Proof.
  intros b f gf vf0 vo vf B N H. apply lookup_put_same with (w := vf0). rewrite lookup_put_other by auto. exact H.
Qed.
Lemma list_set_same : forall (l : list value) i x, nth_error l i = Some x -> list_set i x l = Some l.
Proof.
  induction l as [|y l IH]; intros [|i] x H; cbn in *; try discriminate.
  - injection H as ->. reflexivity.
  - rewrite (IH _ _ H). reflexivity.
Qed.
(* std::construct_at(q, std::move(p[0])) for two slots of different storage:
   a scalar stays where it was, anything else is left moved from. *)
Lemma reach_move_slot : forall b i f j (kont : value -> bcommand) K C A B m op q gb gf t us vs z us' vs'
    (R : list note -> bconfig -> Prop),
  b <> f ->
  lookup b B = Some (Cell gb (VVec t us)) -> nth_error us i = Some z -> settled L t z ->
  list_set i (moved z) us = Some us' ->
  lookup f B = Some (Cell gf (VVec t vs)) -> nth_error vs j = Some vacant -> list_set j z vs = Some vs' ->
  reaches (BRunning (kont (VPtr (Some (slot f j)))) K
    (HStore C A (State (put f (VVec t vs') (put b (VVec t us') B)) m) op q)) R ->
  reaches (BRunning (construct_at L (VPtr (Some (slot f j))) (HMove (Slot (slot b i))) kont) K
    (HStore C A (State B m) op q)) R.
Proof.
  intros b i f j kont K C A B m op q gb gf t us vs z us' vs' R N Hb Nb Sz Sb Hf Nf Sf H.
  eapply construct_open; [exact (fetch_cell _ _ _ _ Hf) | apply nth_error_Some; congruence |].
  eapply reach_bwp;
    [apply bwp_into with (Q := fun ns h' r => ns = [] /\ r = Normal z /\
       h' = HStore C A (State (put b (VVec t us') B) m) op q) |].
  - cbn [taking]. exists z, (HStore C A (State (put b (VVec t us') B) m) op q).
    split; [exact (eq_trans (fetch_slot _ _ _ _ _ i Hb) Nb)|]. split; [exact Sz|]. unfold moved in Sb.
    destruct (is_scalar z) eqn:Sc.
    + rewrite (list_set_same _ _ _ Nb) in Sb. injection Sb as <-. rewrite (put_same _ _ _ _ Hb).
      split; [reflexivity|]. cbn [looked is_seen app]. auto.
    + split; [exact (slot_assigned _ _ _ _ _ _ _ _ _ _ _ _ _ Hb Sb)|]. cbn [looked wrote is_seen app]. auto.
  - intros ns h' r (-> & -> & ->). cbn [lands app].
    eapply reach_fill; [rewrite lookup_put_other by auto; exact Hf | exact Nf | exact Sf | exact H].
Qed.
(* data_ = fresh and capacity_ = capacity. *)
Lemma reach_assign_data : forall a la (kont : hrv -> bcommand) K M n A B op q g t data s cap f
    (R : list note -> bconfig -> Prop),
  lookup a M = Some (Cell g (header F t data s cap)) ->
  spot_fetch (HStore (State M n) A B op q) la = Some (VPtr (Some (slot f 0))) -> is_seen la = false ->
  reaches (BRunning (kont (HLoc (Raw (member (at_cell a) 128%positive)))) K
    (HStore (State (put a (header F t (Some f) s cap) M) n) A B op q)) R ->
  reaches (BRunning (assign_to L (member_spot (Raw (at_cell a)) 128%positive) (HLoc la) kont) K
    (HStore (State M n) A B op q)) R.
Proof.
  intros a la kont K M n A B op q g t data s cap f R Hc Fl Sl H.
  eapply reach_assign_field;
    [exact Hc | reflexivity | exact Fl | exact Sl | exact I | exact I | reflexivity | reflexivity | reflexivity | exact H].
Qed.
Lemma reach_assign_capacity : forall a la (kont : hrv -> bcommand) K M n A B op q g t data s cap k
    (R : list note -> bconfig -> Prop),
  lookup a M = Some (Cell g (header F t data s cap)) ->
  spot_fetch (HStore (State M n) A B op q) la = Some (VSize k) -> is_seen la = false -> word k ->
  reaches (BRunning (kont (HLoc (Raw (member (at_cell a) 130%positive)))) K
    (HStore (State (put a (header F t data s k) M) n) A B op q)) R ->
  reaches (BRunning (assign_to L (member_spot (Raw (at_cell a)) 130%positive) (HLoc la) kont) K
    (HStore (State M n) A B op q)) R.
Proof.
  intros a la kont K M n A B op q g t data s cap k R Hc Fl Sl W H.
  eapply reach_assign_field;
    [exact Hc | reflexivity | exact Fl | exact Sl | exact I | exact I | exact (adapt_size L cap k W) | reflexivity
    | reflexivity | exact H].
Qed.
(* i + 1 and i - 1 for a size. *)
Lemma combine_size_step : forall op s s' (k : value -> bcommand), word s -> word s' ->
  exact_result op (Z.of_nat s) 1 = Some (Z.of_nat s') -> match op with BAdd | BSub => True | _ => False end ->
  combine op (VInt (KU 64) (Z.of_nat s)) (VInt (KI 32) 1) k = k (VInt (KU 64) (Z.of_nat s')).
Proof.
  intros op s s' k W W' Ex Op.
  rewrite (combine_exact op (KU 64) _ (KI 32) 1 (KU 64) (Z.of_nat s'));
    [reflexivity | reflexivity | apply in_kind_size; exact W | reflexivity | exact Ex | apply in_kind_size; exact W'
    | exact Op].
Qed.

(* relocate(fresh, capacity). The fresh storage f holds nothing in its first
   length xs slots (what lies behind them, rest, stays). Every element is
   moved over in order, which leaves the old storage holding moved-from
   objects; these are destroyed from the last to the first, the old storage
   goes back to the allocator, and the header names the fresh one.

   Two loops, two invariants (the ones of NativeKernelFrameBuffer.
   frame_relocate_spec, here over steps): with xs = ys ++ zs moved so far,
     fresh = ys ++ vacant^|zs| ++ rest,  old = moved ys ++ zs ++ vacant^(cap - |xs|);
   and with ys still to destroy,
     fresh = xs ++ rest,                 old = moved ys ++ vacant^(cap - |ys|). *)
Lemma relocate_body : forall t a g data xs cap f gf rest k jf jk M c A n B m op q,
  buffer_at t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) ->
  lookup f B = Some (Cell gf (VVec t (List.repeat vacant (List.length xs) ++ rest))) -> data <> Some f ->
  fetch A (at_cell jf) = Some (VPtr (Some (slot f 0))) -> fetch A (at_cell jk) = Some (VSize k) ->
  jf < n -> jk < n -> word k ->
  does (body t 101 [HLoc (Raw (at_cell a)); HLoc (Auto (at_cell jf)); HLoc (Auto (at_cell jk))])
    (HStore (State M c) (State A n) (State B m) op q)
    (fun ns h' r => ns = [] /\ r = Normal (HVal VUnit) /\
       h' = HStore (State (put a (header F t (Some f) (List.length xs) k) M) c) (State A (S (S (S (S n)))))
              (State (put f (VVec t (xs ++ rest)) match data with Some b => drop b B | None => B end) m) op q).
Proof.
  intros t a g data xs cap f gf rest k jf jk M c A n B m op q (Hc & Le & Fit & Hs & Hd) Hf Nf Ff Fk Ljf Ljk Wk kk K.
  cbn [client memory blocks next] in Hc, Hd.
  pose proof (fits_word _ _ Fit) as Wc. assert (Wn : word (List.length xs)) by exact (word_le _ _ Wc Le).
  rewrite code_101_eq. unfold code_101. open. go.
  rewrite (convert_size k Wk). change (convert (KU 64) 0) with 0%Z.
  apply reach_loop.
  match goal with |- reach _ _ (BRunning ?turn (BTurns ?turn ?kk :: ?KK) _) ?R =>
    set (T := turn); set (After := kk); set (Ks := KK); set (Post := R) end.
  destruct data as [b|].
  - destruct Hd as (Lt & gb & Hb). assert (Nbf : b <> f) by congruence. unfold slots in Hb.
    assert (Loop1 : forall zs ys Bx, xs = ys ++ zs ->
      Bx = put f (VVec t (ys ++ List.repeat vacant (List.length zs) ++ rest))
             (put b (VVec t (map moved ys ++ zs ++ List.repeat vacant (cap - List.length xs))) B) ->
      reaches (BRunning (After HNext) Ks (HStore (State M c)
          (State ((S (S n), Cell 0 (VSize (List.length xs))) :: (S n, Cell 0 (VSize k)) ::
                  (n, Cell 0 (VPtr (Some (slot f 0)))) :: A) (S (S (S n))))
          (State (put f (VVec t (xs ++ rest))
                   (put b (VVec t (map moved xs ++ List.repeat vacant (cap - List.length xs))) B)) m) op q)) Post ->
      reaches (BRunning T (BTurns T After :: Ks) (HStore (State M c)
          (State ((S (S n), Cell 0 (VSize (List.length ys))) :: (S n, Cell 0 (VSize k)) ::
                  (n, Cell 0 (VPtr (Some (slot f 0)))) :: A) (S (S (S n))))
          (State Bx m) op q)) Post).
    { induction zs as [|z zs IH]; intros ys Bx Exs EB Fin; subst Bx.
      - rewrite app_nil_r in Exs. subst ys.
        unfold T at 1. go. compare. go. rewrite Z.ltb_irrefl. go. exact Fin.
      - assert (Lxs : List.length xs = List.length ys + S (List.length zs))
          by (rewrite Exs, length_app; reflexivity).
        assert (Wy : word (List.length ys)) by (apply (word_le _ _ Wn); lia).
        assert (Wy' : word (S (List.length ys))) by (apply (word_le _ _ Wn); lia).
        assert (Sz : settled L t z)
          by (rewrite Exs in Hs; apply Forall_app in Hs; destruct Hs as [_ Hz]; inversion Hz; assumption).
        pose proof (lookup_old b f gb _
          (VVec t (map moved ys ++ (z :: zs) ++ List.repeat vacant (cap - List.length xs)))
          (VVec t (ys ++ List.repeat vacant (List.length (z :: zs)) ++ rest)) B Nbf Hb) as Ho.
        pose proof (lookup_new b f gf _
          (VVec t (map moved ys ++ (z :: zs) ++ List.repeat vacant (cap - List.length xs)))
          (VVec t (ys ++ List.repeat vacant (List.length (z :: zs)) ++ rest)) B Nbf Hf) as Hn.
        unfold T at 1. go. compare. go.
        rewrite (proj2 (Z.ltb_lt (Z.of_nat (List.length ys)) (Z.of_nat (List.length xs)))) by lia. go.
        eapply reach_offset;
          [exact (fetch_cell _ _ _ _ Hn) | rewrite !length_app, repeat_length; cbn [List.length]; lia |].
        replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length ys))) with (List.length ys) by lia.
        eapply reach_element; [fetches | fetches | exact (fetch_cell _ _ _ _ Ho)
                              | rewrite !length_app, length_map; cbn [List.length]; lia | reflexivity | reflexivity |].
        tidy.
        eapply reach_move_slot; [exact Nbf | exact Ho | apply nth_error_map_app | exact Sz | apply list_set_map_app
                                | exact Hn | apply nth_error_app_at | apply list_set_app |].
        eapply (reach_bump_auto _ _ _ BAdd) with (s' := S (List.length ys));
          [exact Wy | exact Wy' | cbn [exact_result]; f_equal; lia | exact I |].
        tidy. go.
        replace (S (List.length ys)) with (List.length (ys ++ [z])) by (rewrite length_app; cbn [List.length]; lia).
        apply (IH (ys ++ [z]) _); [rewrite <- app_assoc; exact Exs | | exact Fin].
        rewrite (put_swap b f) by exact Nbf. rewrite !put_put. rewrite map_app, <- !app_assoc. reflexivity. }
    apply (Loop1 xs [] B eq_refl).
    { cbn [map app]. rewrite (put_same _ _ _ _ Hb). rewrite (put_same _ _ _ _ Hf). reflexivity. }
    clear Loop1. unfold After, Ks. tidy. go. rewrite (convert_size _ Wn).
    apply reach_loop.
    match goal with |- reach _ _ (BRunning ?turn (BTurns ?turn ?kk :: ?KK) _) ?R =>
      set (T2 := turn); set (After2 := kk); set (Ks2 := KK); set (Post2 := R) end.
    assert (Loop2 : forall ys Bx, List.length ys <= cap -> Forall (settled L t) ys ->
      Bx = put f (VVec t (xs ++ rest))
             (put b (VVec t (map moved ys ++ List.repeat vacant (cap - List.length ys))) B) ->
      reaches (BRunning (After2 HNext) Ks2 (HStore (State M c)
          (State ((S (S (S n)), Cell 0 (VSize 0)) :: (S n, Cell 0 (VSize k)) ::
                  (n, Cell 0 (VPtr (Some (slot f 0)))) :: A) (S (S (S (S n)))))
          (State (put f (VVec t (xs ++ rest)) (put b (VVec t (List.repeat vacant cap)) B)) m) op q)) Post2 ->
      reaches (BRunning T2 (BTurns T2 After2 :: Ks2) (HStore (State M c)
          (State ((S (S (S n)), Cell 0 (VSize (List.length ys))) :: (S n, Cell 0 (VSize k)) ::
                  (n, Cell 0 (VPtr (Some (slot f 0)))) :: A) (S (S (S (S n)))))
          (State Bx m) op q)) Post2).
    { induction ys as [|y ys IH] using rev_ind; intros Bx Ly Sy EB Fin; subst Bx.
      - unfold T2 at 1. go. compare. go. change (Z.of_nat (List.length (@nil value)) =? 0)%Z with true.
        cbn [negb]. tidy. go. cbn [List.length map app]. rewrite Nat.sub_0_r. exact Fin.
      - assert (Len : List.length (ys ++ [y]) = S (List.length ys)) by (rewrite length_app; cbn [List.length]; lia).
        rewrite Len in *.
        assert (Wy : word (S (List.length ys))) by exact (word_le _ _ Wc Ly).
        assert (Wy0 : word (List.length ys)) by (apply (word_le _ _ Wc); lia).
        apply Forall_app in Sy. destruct Sy as [Sys Sy]. inversion Sy as [|y' l' Sy' _]; subst.
        assert (Ho : lookup b (put f (VVec t (xs ++ rest))
            (put b (VVec t (map moved (ys ++ [y]) ++ List.repeat vacant (cap - S (List.length ys)))) B))
          = Some (Cell gb (VVec t (map moved ys ++ moved y :: List.repeat vacant (cap - S (List.length ys))))))
          by (rewrite (lookup_old b f gb _ _ _ B Nbf Hb), map_app, <- app_assoc; reflexivity).
        unfold T2 at 1. go. compare. go.
        destruct (Z.eqb_spec (Z.of_nat (S (List.length ys))) 0); [lia|]. cbn [negb]. tidy. go.
        rewrite (combine_size_step BSub (S (List.length ys)) (List.length ys))
          by (first [assumption | exact I | (cbn [exact_result]; f_equal; lia)]).
        eapply reach_offset;
          [exact (fetch_cell _ _ _ _ Ho) | rewrite !length_app, length_map; cbn [List.length]; lia |].
        replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length ys))) with (List.length ys) by lia.
        eapply reach_destroy; [exact Ho | apply nth_error_map_app | exact (moved_occupied _ _ Sy')
                              | apply list_set_map_app |].
        tidy.
        eapply (reach_bump_auto _ _ _ BSub) with (s' := List.length ys);
          [exact Wy | exact Wy0 | cbn [exact_result]; f_equal; lia | exact I |].
        tidy. go.
        apply (IH _ ltac:(lia) Sys); [| exact Fin].
        rewrite (put_swap b f) by exact Nbf. rewrite put_put.
        replace (cap - List.length ys) with (S (cap - S (List.length ys))) by lia. reflexivity. }
    apply (Loop2 xs _ Le Hs eq_refl). clear Loop2. unfold After2, Ks2. tidy. go.
    pose proof (lookup_old b f gb _ (VVec t (List.repeat vacant cap)) (VVec t (xs ++ rest)) B Nbf Hb) as Ho.
    eapply reach_release; [exact Ho | apply repeat_length | apply forallb_vacant |].
    rewrite drop_put by (intros Eq; apply Nbf; symmetry; exact Eq). rewrite drop_put_same. tidy. go.
    eapply reach_assign_data; [exact Hc | fetches | reflexivity |]. tidy.
    eapply reach_assign_capacity; [exact (lookup_put_same _ _ _ _ _ Hc) | fetches | reflexivity | exact Wk |].
    rewrite put_put. tidy. go. unfold Post2, Post. returns. auto.
  - subst cap. destruct xs; [|cbn [List.length] in Le; lia]. cbn [List.length List.repeat app] in Hf.
    unfold T at 1. go. compare. go. change (0 <? Z.of_nat (List.length (@nil value)))%Z with false.
    tidy. go. unfold After, Ks. tidy. go.
    change (convert (KU 64) (Z.of_nat (List.length (@nil value)))) with 0%Z.
    apply reach_loop. go. compare. go. change (negb (0 =? 0)%Z) with false. tidy. go.
    eapply reach_assign_data; [exact Hc | fetches | reflexivity |]. tidy.
    eapply reach_assign_capacity; [exact (lookup_put_same _ _ _ _ _ Hc) | fetches | reflexivity | exact Wk |].
    rewrite put_put. tidy. go. unfold Post. returns. cbn [app List.length]. rewrite (put_same _ _ _ _ Hf). auto.
Qed.

(* What the allocator granted is no larger than an object can be: the bound
   buffer_at keeps for every capacity. *)
Lemma granted_fits : forall op q t k, serve E op q [Slots t (object_size E t) (Z.of_nat k)] = None ->
  (Z.of_nat k * object_size E t <= difference_max)%Z.
Proof.
  intros op q t k H. cbn [serve demand_of] in H.
  destruct ((Z.of_nat k * object_size E t <? 0) || (size_max <? Z.of_nat k * object_size E t))%Z; [discriminate|].
  cbn [bytes] in H. destruct (Z.ltb_spec difference_max (Z.of_nat k * object_size E t)); [discriminate | assumption].
Qed.
(* A buffer is not touched by what happens to automatic objects, to the
   record of the operation, or by new storage. *)
Lemma buffer_at_claimed : forall t a g data xs cap M c A B m op q c' A' v op' q',
  buffer_at t a g data xs cap (HStore (State M c) A (State B m) op q) ->
  buffer_at t a g data xs cap (HStore (State M c') A' (State ((m, v) :: B) (S m)) op' q').
Proof.
  intros t a g data xs cap M c A B m op q c' A' v op' q' (Hc & Le & Fit & Hs & Hd).
  unfold buffer_at. cbn [client memory blocks next] in *. repeat (split; [assumption|]).
  destruct data as [b|]; [|exact Hd].
  destruct Hd as (Lt & gb & Hb). split; [lia|]. exists gb. rewrite lookup_cons_ne by lia. exact Hb.
Qed.
Lemma buffer_at_same : forall t a g data xs cap M c c' A A' B m op q op' q',
  buffer_at t a g data xs cap (HStore (State M c) A (State B m) op q) ->
  buffer_at t a g data xs cap (HStore (State M c') A' (State B m) op' q').
Proof. intros t a g data xs cap M c c' A A' B m op q op' q' H. exact H. Qed.

(* reserve(requested). Nothing below the capacity; beyond max_size() the
   length error, before the allocator is asked; else one request for exactly
   requested slots, and on a grant the elements move over. *)
Lemma reserve_body : forall t a g data xs cap r M c A n B m op q,
  buffer_at t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) -> word r ->
  does (body t 95 [HLoc (Raw (at_cell a)); HVal (VSize r)]) (HStore (State M c) (State A n) (State B m) op q)
    (fun ns h' res =>
       if r <=? cap then
         ns = [] /\ res = Normal (HVal VUnit) /\ h' = HStore (State M c) (State A (1 + n)) (State B m) op q
       else if (max_frame (object_size E t) <? Z.of_nat r)%Z then
         ns = [] /\ res = Thrown (ArrayLengthFailure None) /\
         h' = HStore (State M c) (State A (4 + n)) (State B m) op q
       else
         match serve E op q [Slots t (object_size E t) (Z.of_nat r)] with
         | Some e => ns = [Claimed op q [Slots t (object_size E t) (Z.of_nat r)] (Some e)] /\ res = Thrown e /\
                     h' = HStore (State M c) (State A (4 + n)) (State B m) op (S q)
         | None => ns = [Claimed op q [Slots t (object_size E t) (Z.of_nat r)] None] /\ res = Normal (HVal VUnit) /\
                   h' = HStore (State (put a (header F t (Some m) (List.length xs) r) M) c) (State A (9 + n))
                          (State ((m, Cell 0 (slots t xs r)) :: match data with Some b => drop b B | None => B end)
                             (S m)) op (S q)
         end).
Proof.
  intros t a g data xs cap r M c A n B m op q H Wr kk K. pose proof H as (Hc & Le & Fit & Hs & Hd).
  cbn [client memory blocks next] in Hc, Hd. pose proof (fits_word _ _ Fit) as Wc.
  rewrite code_95_eq. unfold code_95. open. go. rewrite (convert_size r Wr). go. compare. go.
  destruct (Nat.leb_spec r cap) as [Lr|Lr].
  - rewrite (proj2 (Z.leb_le (Z.of_nat r) (Z.of_nat cap))) by lia. tidy. go. returns. auto.
  - rewrite (proj2 (Z.leb_gt (Z.of_nat r) (Z.of_nat cap))) by lia. tidy. go.
    eapply reach_called; [reflexivity | apply (allocate_body t _ _ r); [split; [reflexivity | fetches] | exact Wr] |].
    intros ns h' res HQ. revert HQ.
    destruct (Z.ltb_spec (max_frame (object_size E t)) (Z.of_nat r)) as [Big|Fits].
    + intros (-> & -> & ->). tidy. go. throws. auto.
    + destruct (serve E op q [Slots t (object_size E t) (Z.of_nat r)]) as [e|] eqn:Sv.
      * intros (-> & -> & ->). tidy. go. throws. auto.
      * intros (-> & -> & ->). tidy. go.
        eapply reach_called;
          [reflexivity
          | eapply relocate_body with (rest := List.repeat vacant (r - List.length xs)) (gf := 0) (k := r);
            [eapply buffer_at_claimed; exact H
            | rewrite lookup_cons_eq; do 3 f_equal; rewrite <- repeat_app; f_equal; lia
            | destruct data as [b|]; [destruct Hd as (Lt & _); intros Eq; injection Eq as ->; lia | discriminate]
            | apply fetch_auto_top
            | apply fetch_auto_next; [lia | apply fetch_auto_top]
            | lia | lia | exact Wr]
          |].
        intros ns h' res (-> & -> & ->). tidy. go. returns.
        split; [reflexivity|]. split; [reflexivity|]. unfold slots.
        destruct data as [b|]; [destruct Hd as (Lt & _); rewrite drop_cons_ne by lia|];
          cbn [put]; rewrite Nat.eqb_refl; reflexivity.
Qed.

Theorem reserve_contract : forall t a g data xs cap r M c A n B m op q,
  buffer_at t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) -> word r ->
  does (member_call F 95 true true true (at_cell a) [HVal (VSize r)])
    (HStore (State M c) (State A n) (State B m) op q)
    (fun ns h' res =>
       let hdr := header F t data (List.length xs) cap in
       let ask := [Slots t (object_size E t) (Z.of_nat r)] in
       if r <=? cap then
         res = Normal (HVal VUnit) /\
         ns = [Looked (Seen (Raw (at_cell a))) hdr; Began (at_cell a); Wrote true (Seen (Raw (at_cell a))) hdr] /\
         h' = HStore (State (update a (Cell (S g) hdr) M) (S c)) (State A (1 + n)) (State B m) c 0 /\
         buffer_at t a (S g) data xs cap h'
       else if (max_frame (object_size E t) <? Z.of_nat r)%Z then
         res = Thrown (ArrayLengthFailure None) /\
         ns = [Looked (Seen (Raw (at_cell a))) hdr; Began (at_cell a)] /\
         h' = HStore (State M (S c)) (State A (4 + n)) (State B m) c 0 /\ buffer_at t a g data xs cap h'
       else
         match serve E c 0 ask with
         | Some e =>
             res = Thrown e /\
             ns = [Looked (Seen (Raw (at_cell a))) hdr; Began (at_cell a); Claimed c 0 ask (Some e)] /\
             h' = HStore (State M (S c)) (State A (4 + n)) (State B m) c 1 /\ buffer_at t a g data xs cap h'
         | None =>
             res = Normal (HVal VUnit) /\
             ns = [Looked (Seen (Raw (at_cell a))) hdr; Began (at_cell a); Claimed c 0 ask None;
                   Wrote true (Seen (Raw (at_cell a))) (header F t (Some m) (List.length xs) r)] /\
             h' = HStore (State (update a (Cell (S g) (header F t (Some m) (List.length xs) r)) M) (S c))
                    (State A (9 + n))
                    (State ((m, Cell 0 (slots t xs r)) :: match data with Some b => drop b B | None => B end) (S m))
                    c 1 /\
             buffer_at t a (S g) (Some m) xs r h'
         end).
Proof.
  intros t a g data xs cap r M c A n B m op q H Wr. pose proof H as (Hc & Le & Fit & Hs & Hd).
  cbn [client memory blocks next] in Hc, Hd.
  eapply member_call_rule;
    [exact Hc | exact (reserve_body t a g data xs cap r M (S c) A n B m c 0 (buffer_at_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) Wr) |].
  intros ns h' res. cbv zeta. destruct (Nat.leb_spec r cap) as [Lr|Lr].
  - intros (-> & -> & ->). exists g, (header F t data (List.length xs) cap). split; [exact Hc|].
    split; [reflexivity|]. split; [reflexivity|]. unfold renewed. cbn [client memory next autos blocks operation asked].
    split; [reflexivity|]. split; [exact (lookup_update_same _ _ _ _ Hc)|]. repeat (split; [assumption|]). exact Hd.
  - destruct (Z.ltb_spec (max_frame (object_size E t)) (Z.of_nat r)) as [Big|Fits].
    + intros (-> & -> & ->). cbn [opening app]. repeat (split; [reflexivity|]). exact H.
    + destruct (serve E c 0 [Slots t (object_size E t) (Z.of_nat r)]) as [e|] eqn:Sv.
      * intros (-> & -> & ->). cbn [opening app]. repeat (split; [reflexivity|]). exact H.
      * intros (-> & -> & ->). exists g, (header F t (Some m) (List.length xs) r). split.
        -- cbn [client memory]. exact (lookup_put_same _ _ _ _ _ Hc).
        -- split; [reflexivity|]. split; [reflexivity|]. unfold renewed.
           cbn [client memory next autos blocks operation asked]. rewrite (update_over_put _ _ _ _ _ _ Hc).
           split; [reflexivity|]. unfold buffer_at. cbn [client memory next autos blocks operation asked].
           split; [exact (lookup_update_same _ _ _ _ Hc)|]. split; [lia|].
           split; [exact (granted_fits _ _ _ _ Sv)|]. split; [exact Hs|]. split; [lia|]. exists 0.
           apply lookup_cons_eq.
Qed.

(* ------------------------------------------------------------------------ *)
(* append and push_back. *)

(* A capacity the allocator granted is within max_size(). *)
Lemma fits_frame : forall t cap, (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  (Z.of_nat cap <= max_frame (object_size E t))%Z.
Proof.
  intros t cap H. pose proof (object_positive E t) as P. unfold max_frame, difference_max, size_bits in *.
  apply Z.min_glb; [nia|]. apply Z.div_le_lower_bound; nia.
Qed.
Lemma list_set_repeat_last : forall (v x : value) k,
  list_set k x (List.repeat v (S k)) = Some (List.repeat v k ++ [x]).
Proof.
  intros v x k. rewrite repeat_snoc. pose proof (list_set_app _ (List.repeat v k) x v []) as H.
  rewrite repeat_length in H. exact H.
Qed.

(* Cells newer than a place leave what lies there as it is. *)
Lemma lookup_under : forall (T M : list (nat * cell)) a, Forall (fun x => fst x <> a) T ->
  lookup a (T ++ M) = lookup a M.
Proof.
  induction T as [|[b cb] T IH]; intros M a H; [reflexivity|]. inversion H as [|x l Hx Hl]; subst. cbn [app].
  cbn [fst] in Hx. rewrite lookup_cons_ne by congruence. exact (IH _ _ Hl).
Qed.
Lemma update_under : forall (T M : list (nat * cell)) a cl, Forall (fun x => fst x <> a) T ->
  update a cl (T ++ M) = T ++ update a cl M.
Proof.
  induction T as [|[b cb] T IH]; intros M a cl H; [reflexivity|]. inversion H as [|x l Hx Hl]; subst.
  cbn [app update]. cbn [fst] in Hx. rewrite (proj2 (Nat.eqb_neq a b)) by congruence. rewrite (IH _ _ _ Hl).
  reflexivity.
Qed.
Lemma fetch_under : forall (T M : list (nat * cell)) p, Forall (fun x => fst x <> root p) T ->
  fetch (T ++ M) p = fetch M p.
Proof. intros T M p H. unfold fetch. rewrite (lookup_under _ _ _ H). reflexivity. Qed.
Lemma assign_under : forall (T M M' : list (nat * cell)) b p v, Forall (fun x => fst x <> root p) T ->
  assign b M p v = Some M' -> assign b (T ++ M) p v = Some (T ++ M').
Proof.
  intros T M M' b p v H As. unfold assign in *. rewrite (lookup_under _ _ _ H).
  destruct (lookup (root p) M) as [cl|]; [|discriminate]. destruct (current p cl); [|discriminate].
  destruct (path_set (NativeCxxValue.path p) v (contents cl)); [|discriminate]. injection As as <-.
  rewrite (update_under _ _ _ _ H). reflexivity.
Qed.
Lemma newer_apart : forall (T : list (nat * cell)) n a, Forall (fun x => n <= fst x) T -> a < n ->
  Forall (fun x => fst x <> a) T.
Proof. intros T n a H Lt. eapply Forall_impl; [|exact H]. cbn beta. intros x Hx. lia. Qed.

(* A spot in what was there when automatic objects were numbered from n and
   storage from m. *)
Fixpoint old_spot (n m : nat) (l : spot) : Prop :=
  match l with Auto p => root p < n | Slot p => root p < m | Raw _ => True | Seen l => old_spot n m l end.
Lemma spot_fetch_under : forall l M c T A n' N B m' op q n m c0 n0 m0 op0 q0,
  old_spot n m l -> Forall (fun x => n <= fst x) T -> Forall (fun x => m <= fst x) N ->
  spot_fetch (HStore (State M c) (State (T ++ A) n') (State (N ++ B) m') op q) l
  = spot_fetch (HStore (State M c0) (State A n0) (State B m0) op0 q0) l.
Proof.
  induction l as [p|p|p|l IH]; intros M c T A n' N B m' op q n m c0 n0 m0 op0 q0 Old HT HN;
    cbn [spot_fetch old_spot autos blocks client memory] in *.
  - apply fetch_under. exact (newer_apart _ _ _ HT Old).
  - apply fetch_under. exact (newer_apart _ _ _ HN Old).
  - reflexivity.
  - exact (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Old HT HN).
Qed.

(* How an append takes its element from the argument w: with the notes ns,
   leaving the client clock at c' and the automatic objects as A', and giving
   rw (the element, or the exception of a copy). It does so whatever newer
   automatic objects T and newer storage N the member function has made by
   then, which is what lets one premise serve both paths of append: with
   room the element is taken at once, without room after the fresh storage
   was granted. A value is no argument of append (it takes a reference). *)
Definition argument (t : rty) (w : hrv) (M : list (nat * cell)) (c : nat) (A : list (nat * cell)) (n : nat)
    (B : list (nat * cell)) (m : nat) (ns : list note) (c' : nat) (A' : list (nat * cell))
    (rw : ending value) : Prop :=
  match w with HVal _ => False | _ => True end /\
  match rw with Normal x => settled L t x | Thrown _ => True end /\
  forall T n' N m' op q (Q : list note -> hstore -> ending value -> Prop),
    Forall (fun x => n <= fst x) T -> Forall (fun x => m <= fst x) N ->
    Q ns (HStore (State M c') (State (T ++ A') n') (State (N ++ B) m') op q) rw ->
    taking E L t w (HStore (State M c) (State (T ++ A) n') (State (N ++ B) m') op q) Q.

(* A copy: what it asks at the client clock c and what it gives
   (NativeUnrBufferLibrary.copy, and NativeCxxMachine.copy on the other side). *)
Definition copy_asks (v : value) : bool :=
  match copying v with CopyOk => owns_storage v | CopyEmptyBox => true | CopyMoved => false end.
Definition copy_notes (c : nat) (v : value) : list note :=
  if copy_asks v then [Acquired c (copy_needs v) (serve E c 0 (copy_needs v))] else [].
Definition copy_clock (c : nat) (v : value) : nat := if copy_asks v then S c else c.
(* w is the element the copy converts to, where the copy returns. *)
Definition copy_gives (c : nat) (v w : value) : ending value :=
  if copy_asks v then
    match serve E c 0 (copy_needs v) with
    | Some e => Thrown e
    | None => match copying v with CopyEmptyBox => Thrown InvalidBoxFailure | _ => Normal w end
    end
  else Normal w.
Definition copy_returns (c : nat) (v : value) : bool :=
  match copy_gives c v v with Normal _ => true | Thrown _ => false end.
Lemma copy_thrown : forall c v w, copy_returns c v = false -> exists e, copy_gives c v w = Thrown e.
Proof.
  intros c v w. unfold copy_returns, copy_gives. destruct (copy_asks v); [|discriminate].
  destruct (serve E c 0 (copy_needs v)) as [e|]; [intros _; exists e; reflexivity|].
  destruct (copying v); try discriminate. intros _. eexists. reflexivity.
Qed.
Lemma copy_returned : forall c v w, copy_returns c v = true -> copy_gives c v w = Normal w.
Proof.
  intros c v w. unfold copy_returns, copy_gives. destruct (copy_asks v); [|reflexivity].
  destruct (serve E c 0 (copy_needs v)); [discriminate|]. destruct (copying v); try discriminate; reflexivity.
Qed.
(* push_back(const T&): the argument is any object that was there before the
   call, an element of the same buffer included. It need not be settled: it is
   read, copied, and what the copy returns is converted to the element w. *)
Lemma argument_copy : forall t l v w M c A n B m,
  spot_fetch (HStore (State M c) (State A n) (State B m) 0 0) l = Some v -> old_spot n m l ->
  proper v = true -> copying v <> CopyMoved -> t <> RSpan ->
  match copy_gives c v w with Normal _ => converted L t v w | Thrown _ => True end ->
  argument t (HLoc l) M c A n B m (looked l v ++ copy_notes c v) (copy_clock c v) A (copy_gives c v w).
Proof.
  intros t l v w M c A n B m Fl Old Pv Cp Ns Cw. split; [exact I|]. split.
  - revert Cw. unfold copy_gives. destruct (copy_asks v); [|intros Cw; exact (proj2 (proj2 Cw))].
    destruct (serve E c 0 (copy_needs v)); [intros _; exact I|].
    destruct (copying v); [intros Cw; exact (proj2 (proj2 Cw)) | intros _; exact I | intros Cw; exact (proj2 (proj2 Cw))].
  - intros T n' N m' op q Q HT HN HQ. cbn [taking]. exists v.
    split; [exact (eq_trans (spot_fetch_under l M c T A n' N B m' op q n m c n m 0 0 Old HT HN) Fl)|].
    split; [exact Pv|]. split; [exact Ns|]. unfold ticked. cbn [client next memory autos blocks operation asked].
    revert Cw HQ. unfold copy_notes, copy_clock, copy_gives, copy_asks.
    destruct (copying v); [destruct (owns_storage v) | | contradiction];
      try destruct (serve E c 0 (copy_needs v)); cbv beta iota; intros Cw HQ;
      first [exact HQ | (rewrite app_nil_r in HQ; exact HQ)
            | (exists w; split; [exact Cw | exact HQ])
            | (exists w; split; [exact Cw | rewrite app_nil_r in HQ; exact HQ])].
Qed.
(* push_back(T&&) of a prvalue: the argument is the temporary j the call made;
   a scalar stays, anything else is left moved from. *)
Lemma argument_move : forall t j gj v M c A n B m,
  lookup j A = Some (Cell gj v) -> j < n -> settled L t v ->
  argument t (HMove (Auto (at_cell j))) M c A n B m [] c
    (if is_scalar v then A else put j (moved_from v) A) (Normal v).
Proof.
  intros t j gj v M c A n B m Lk Lt Sv. split; [exact I|]. split; [exact Sv|].
  intros T n' N m' op q Q HT HN HQ. cbn [taking].
  pose proof (newer_apart T n j HT Lt) as Fresh.
  assert (Fv : spot_fetch (HStore (State M c) (State (T ++ A) n') (State (N ++ B) m') op q) (Auto (at_cell j))
               = Some v).
  { cbn [spot_fetch autos memory]. rewrite (fetch_under T A (at_cell j) Fresh). exact (fetch_cell _ _ _ _ Lk). }
  exists v. destruct (is_scalar v) eqn:Sc.
  - exists (HStore (State M c) (State (T ++ A) n') (State (N ++ B) m') op q).
    split; [exact Fv|]. split; [exact Sv|]. split; [reflexivity | exact HQ].
  - exists (HStore (State M c) (State (T ++ put j (moved_from v) A) n') (State (N ++ B) m') op q).
    split; [exact Fv|]. split; [exact Sv|]. split; [|exact HQ].
    cbn [spot_assign autos memory next client blocks operation asked].
    rewrite (assign_under T A (put j (moved_from v) A) false (at_cell j) (moved_from v) Fresh);
      [reflexivity|]. rewrite (assign_cell _ _ _ _ _ Lk). rewrite (update_put _ _ _ _ _ Lk). reflexivity.
Qed.

(* Where append makes the element: with room, or without it below the length
   of the largest frame once the allocator has granted the storage for one
   more. Elsewhere it throws before it looks at its argument. *)
Definition makes (t : rty) (xs : list value) (cap op q : nat) : bool :=
  (List.length xs <? cap) ||
  (negb (Z.of_nat (List.length xs) =? max_frame (object_size E t))%Z &&
   match serve E op q [Slots t (object_size E t) (Z.of_nat (S (List.length xs)))] with
   | None => true
   | Some _ => false
   end).
Lemma makes_room : forall t xs cap op q, List.length xs < cap -> makes t xs cap op q = true.
Proof. intros t xs cap op q Room. unfold makes. rewrite (proj2 (Nat.ltb_lt _ _) Room). reflexivity. Qed.
Lemma makes_granted : forall t xs cap op q,
  Z.of_nat (List.length xs) <> max_frame (object_size E t) ->
  serve E op q [Slots t (object_size E t) (Z.of_nat (S (List.length xs)))] = None -> makes t xs cap op q = true.
Proof.
  intros t xs cap op q More Sv. unfold makes. rewrite Sv, (proj2 (Z.eqb_neq _ _) More). apply orb_true_r.
Qed.

(* What append leaves: see append_code for the paths. *)
Definition appended (t : rty) (a : nat) (data : option nat) (xs : list value) (cap : nat)
    (M : list (nat * cell)) (c : nat) (A : list (nat * cell)) (n : nat) (B : list (nat * cell)) (m op q : nat)
    (ns : list note) (c' : nat) (A' : list (nat * cell)) (rw : ending value)
    (ms : list note) (h' : hstore) (res : ending hrv) : Prop :=
  if List.length xs <? cap then
    ms = ns /\
    match rw with
    | Thrown e => res = Thrown e /\ h' = HStore (State M c') (State A' n) (State B m) op q
    | Normal x => res = Normal (HVal VUnit) /\ exists b, data = Some b /\
        h' = HStore (State (put a (header F t data (S (List.length xs)) cap) M) c') (State A' n)
               (State (put b (slots t (xs ++ [x]) cap) B) m) op q
    end
  else if (Z.of_nat (List.length xs) =? max_frame (object_size E t))%Z then
    ms = [] /\ res = Thrown (ArrayLengthFailure None) /\ h' = HStore (State M c) (State A (2 + n)) (State B m) op q
  else
    let ask := [Slots t (object_size E t) (Z.of_nat (S (List.length xs)))] in
    match serve E op q ask with
    | Some e => ms = [Claimed op q ask (Some e)] /\ res = Thrown e /\
                h' = HStore (State M c) (State A (6 + n)) (State B m) op (S q)
    | None =>
        ms = Claimed op q ask None :: ns /\
        match rw with
        | Thrown e => res = Thrown e /\ h' = HStore (State M c') (State A' (7 + n)) (State B (S m)) op (S q)
        | Normal x => res = Normal (HVal VUnit) /\
            h' = HStore (State (put a (header F t (Some m) (S (List.length xs)) (S (List.length xs))) M) c')
                   (State A' (11 + n))
                   (State ((m, Cell 0 (slots t (xs ++ [x]) (S (List.length xs)))) ::
                           match data with Some b => drop b B | None => B end) (S m)) op (S q)
        end
    end.

(* append(value). With room: the element is made in the next slot and the
   size grows. Without: the length error at max_size(), before the allocator
   is asked; else one request for exactly one slot more. Refused, nothing has
   changed. Granted, the element is made in the fresh storage first, so an
   argument that is an element of this buffer is still alive when it is read;
   if making it throws, the handler returns the fresh storage and rethrows,
   and the buffer is as it was; else the old elements move over, the old
   storage is returned and the size grows. *)
Lemma append_code : forall t a g data xs cap w M c A n B m op q ns c' A' rw,
  buffer_at t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) ->
  (makes t xs cap op q = true -> argument t w M c A n B m ns c' A' rw) ->
  does (code_102 E t kernel_ops (Raw (at_cell a)) w) (HStore (State M c) (State A n) (State B m) op q)
    (appended t a data xs cap M c A n B m op q ns c' A' rw).
Proof.
  intros t a g data xs cap w M c A n B m op q ns c' A' rw H Made kk K.
  pose proof H as (Hc & Le & Fit & Hs & Hd). cbn [client memory blocks next] in Hc, Hd.
  pose proof (fits_word _ _ Fit) as Wc. assert (Wn : word (List.length xs)) by exact (word_le _ _ Wc Le).
  unfold appended, code_102. open. go. compare. go.
  destruct (Nat.ltb_spec (List.length xs) cap) as [Room|Full].
  - destruct (Made (makes_room t xs cap op q Room)) as (_ & _ & Arg).
    rewrite (proj2 (Z.ltb_lt (Z.of_nat (List.length xs)) (Z.of_nat cap))) by lia. tidy.
    destruct data as [b|]; [|subst cap; lia]. destruct Hd as (Lt & gb & Hb).
    rewrite (slots_vacant t xs cap Room) in Hb. go.
    eapply reach_offset; [exact (fetch_cell _ _ _ _ Hb) | rewrite length_app; cbn [List.length]; lia |].
    replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length xs))) with (List.length xs) by lia.
    eapply construct_open; [exact (fetch_cell _ _ _ _ Hb) | rewrite length_app; cbn [List.length]; lia |].
    eapply reach_bwp;
      [apply bwp_into with (Q := fun ms h' r => ms = ns /\ r = rw /\
         h' = HStore (State M c') (State A' n) (State B m) op q);
       apply (Arg [] n [] m op q); [constructor | constructor | auto] |].
    intros ms h' r (-> & -> & ->). destruct rw as [x|e]; cbn [lands].
    + eapply reach_fill; [exact Hb | apply nth_error_app_at | apply list_set_app |].
      eapply (reach_bump_size BAdd) with (s' := S (List.length xs));
        [exact Hc | exact Wn | exact (word_le _ _ Wc Room) | cbn [exact_result]; f_equal; lia | exact I |].
      tidy. go. returns. rewrite app_nil_r. split; [reflexivity|]. split; [reflexivity|]. exists b.
      split; [reflexivity|]. rewrite slots_snoc. reflexivity.
    + throws. rewrite app_nil_r. auto.
  - assert (Eq : List.length xs = cap) by lia.
    rewrite (proj2 (Z.ltb_ge (Z.of_nat (List.length xs)) (Z.of_nat cap))) by lia. tidy. go.
    eapply reach_called; [reflexivity | apply max_size_body |]. intros ns0 h0 r0 (-> & -> & ->). tidy.
    erewrite combine_compares; [| reflexivity | apply in_kind_size; exact Wn | apply in_kind_max_frame | reflexivity].
    tidy. go.
    pose proof (fits_frame _ _ Fit) as Frame. pose proof (max_frame_word _ (frame_ok t)) as Top.
    destruct (Z.eqb_spec (Z.of_nat (List.length xs)) (max_frame (object_size E t))) as [Last|More]; tidy.
    + go. throws. auto.
    + assert (Wn1 : word (S (List.length xs))) by (unfold word; lia).
      go. rewrite (combine_size_step BAdd (List.length xs) (S (List.length xs)))
        by (first [assumption | exact I | (cbn [exact_result]; f_equal; lia)]).
      tidy. go. rewrite (convert_size _ Wn1).
      eapply reach_called;
        [reflexivity
        | apply (allocate_body t _ _ (S (List.length xs))); [split; [reflexivity | fetches] | exact Wn1] |].
      intros ns0 h0 r0.
      rewrite (proj2 (Z.ltb_ge (max_frame (object_size E t)) (Z.of_nat (S (List.length xs))))) by lia.
      destruct (serve E op q [Slots t (object_size E t) (Z.of_nat (S (List.length xs)))]) as [e|] eqn:Sv.
      * intros (-> & -> & ->). tidy. go. throws. auto.
      * destruct (Made (makes_granted t xs cap op q More Sv)) as (_ & _ & Arg).
        intros (-> & -> & ->). tidy. go.
        eapply reach_offset;
          [exact (fetch_cell _ _ _ _ (lookup_cons_eq _ _ _)) | rewrite repeat_length; lia |].
        replace (Z.to_nat (Z.of_nat 0 + Z.of_nat (List.length xs))) with (List.length xs) by lia.
        eapply construct_open; [exact (fetch_cell _ _ _ _ (lookup_cons_eq _ _ _)) | rewrite repeat_length; lia |].
        eapply reach_bwp;
          [apply bwp_into with (Q := fun ms h' r => ms = ns /\ r = rw /\
             h' = HStore (State M c')
                    (State ((6 + n, Cell 0 (VPtr (Some (slot m 0)))) ::
                            (2 + n, Cell 0 (VSize (S (List.length xs)))) :: A') (7 + n))
                    (State ((m, Cell 0 (VVec t (List.repeat vacant (S (List.length xs))))) :: B) (S m)) op (S q));
           apply (Arg [(6 + n, Cell 0 (VPtr (Some (slot m 0)))); (2 + n, Cell 0 (VSize (S (List.length xs))))]
                    (7 + n) [(m, Cell 0 (VVec t (List.repeat vacant (S (List.length xs)))))] (S m) op (S q));
           [repeat constructor; cbn [fst]; lia | repeat constructor | auto] |].
        intros ms h' r (-> & -> & ->). destruct rw as [x|e]; cbn [lands].
        -- eapply reach_fill;
             [apply lookup_cons_eq | apply nth_error_repeat_snoc | apply list_set_repeat_last |].
           cbn [put]. rewrite Nat.eqb_refl. cbn [generation]. tidy. go.
           eapply reach_called;
             [reflexivity
             | eapply relocate_body with (rest := [x]) (gf := 0) (k := S (List.length xs));
               [eapply buffer_at_claimed; exact H
               | apply lookup_cons_eq
               | destruct data as [b|]; [destruct Hd as (Lt & _); intros Eq'; injection Eq' as ->; lia | discriminate]
               | apply fetch_auto_top
               | apply fetch_auto_next; [lia | apply fetch_auto_top]
               | lia | lia | exact Wn1]
             |].
           intros ms h' r (-> & -> & ->). tidy.
           eapply (reach_bump_size BAdd) with (s' := S (List.length xs));
             [exact (lookup_put_same _ _ _ _ _ Hc) | exact Wn | exact Wn1 | cbn [exact_result]; f_equal; lia
             | exact I |].
           rewrite put_put. tidy. go. returns. rewrite app_nil_r. split; [reflexivity|]. split; [reflexivity|].
           unfold slots. rewrite length_app. cbn [List.length].
           replace (S (List.length xs) - (List.length xs + 1)) with 0 by lia. cbn [List.repeat]. rewrite app_nil_r.
           destruct data as [b|]; [destruct Hd as (Lt & _); rewrite drop_cons_ne by lia|];
             cbn [put]; rewrite Nat.eqb_refl; reflexivity.
        -- eapply reach_unwind_handler; [reflexivity|]. tidy. go.
           eapply reach_release; [apply lookup_cons_eq | apply repeat_length | apply forallb_vacant |].
           cbn [drop]. rewrite Nat.eqb_refl. tidy. go. throws. rewrite app_nil_r. auto.
Qed.

(* A buffer that grew by one element, and one that is where it was while
   storage was claimed and returned. *)
Lemma buffer_at_grown : forall t a g data xs x cap h,
  lookup a (memory (client h)) = Some (Cell g (header F t data (S (List.length xs)) cap)) ->
  S (List.length xs) <= cap -> (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  Forall (settled L t) xs -> settled L t x ->
  match data with
  | None => cap = 0
  | Some b => b < next (blocks h) /\
      exists gb, lookup b (memory (blocks h)) = Some (Cell gb (slots t (xs ++ [x]) cap))
  end ->
  buffer_at t a g data (xs ++ [x]) cap h.
Proof.
  intros t a g data xs x cap h Hc Le Fit Hs Sx Hd. unfold buffer_at. rewrite length_app. cbn [List.length].
  rewrite Nat.add_1_r. split; [exact Hc|]. split; [exact Le|]. split; [exact Fit|].
  split; [apply Forall_app; split; [exact Hs | constructor; [exact Sx | constructor]]|]. exact Hd.
Qed.
Lemma buffer_at_later : forall t a g data xs cap M c A B m op q c' A' m' op' q',
  buffer_at t a g data xs cap (HStore (State M c) A (State B m) op q) -> m <= m' ->
  buffer_at t a g data xs cap (HStore (State M c') A' (State B m') op' q').
Proof.
  intros t a g data xs cap M c A B m op q c' A' m' op' q' (Hc & Le & Fit & Hs & Hd) Lm.
  unfold buffer_at. cbn [client memory blocks next] in *. repeat (split; [assumption|]).
  destruct data as [b|]; [|exact Hd]. destruct Hd as (Lt & Hb). split; [lia | exact Hb].
Qed.

(* push_back(const T&): append(value). *)
Lemma push_back_copy_body : forall t a g data xs cap l M c A n B m op q ns c' rw,
  buffer_at t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) ->
  (makes t xs cap op q = true -> argument t (HLoc l) M c A n B m ns c' A rw) ->
  does (body t 96 [HLoc (Raw (at_cell a)); HLoc l]) (HStore (State M c) (State A n) (State B m) op q)
    (appended t a data xs cap M c A n B m op q ns c' A rw).
Proof.
  intros t a g data xs cap l M c A n B m op q ns c' rw H Arg kk K. pose proof H as (Hc & _).
  cbn [client memory] in Hc. rewrite code_96_eq. unfold code_96. open. go.
  eapply reach_called; [reflexivity | rewrite code_102_copy; eapply append_code; [exact H | exact Arg] |].
  intros ms h1 res. unfold appended.
  destruct (Nat.ltb_spec (List.length xs) cap) as [Room|Full].
  - intros (-> & Ap). destruct rw as [x|e].
    + destruct Ap as (-> & b & -> & ->). cbn [lands]. returns. rewrite ?app_nil_r. eauto 10.
    + destruct Ap as (-> & ->). cbn [lands]. throws. rewrite ?app_nil_r. eauto 10.
  - destruct (Z.eqb_spec (Z.of_nat (List.length xs)) (max_frame (object_size E t))) as [Last|More].
    + intros (-> & -> & ->). cbn [lands]. throws. eauto 10.
    + cbv zeta. destruct (serve E op q [Slots t (object_size E t) (Z.of_nat (S (List.length xs)))]) as [e|].
      * intros (-> & -> & ->). cbn [lands]. throws. eauto 10.
      * intros (-> & Ap). destruct rw as [x|e].
        -- destruct Ap as (-> & ->). cbn [lands]. returns. rewrite ?app_nil_r. eauto 10.
        -- destruct Ap as (-> & ->). cbn [lands]. throws. rewrite ?app_nil_r. eauto 10.
Qed.
(* push_back(T&&) of a prvalue: the temporary the parameter binds to is an
   automatic object of the call, moved from by append and gone at the return. *)
Lemma push_back_move_body : forall t a g data xs cap v M c A n B m op q,
  buffer_at t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) -> settled L t v ->
  does (body t 97 [HLoc (Raw (at_cell a)); HVal v]) (HStore (State M c) (State A n) (State B m) op q)
    (appended t a data xs cap M c A (S n) B m op q [] c A (Normal v)).
Proof.
  intros t a g data xs cap v M c A n B m op q H Sv kk K. pose proof H as (Hc & _).
  cbn [client memory] in Hc. rewrite code_97_eq. unfold code_97. open. go.
  assert (Top : exists c0, (if is_scalar v then (n, Cell 0 v) :: A else put n (moved_from v) ((n, Cell 0 v) :: A))
                           = (n, c0) :: A).
  { destruct (is_scalar v); [eexists; reflexivity|]. cbn [put]. rewrite Nat.eqb_refl. eexists; reflexivity. }
  destruct Top as (c0 & Top).
  eapply reach_called;
    [reflexivity
    | rewrite code_102_move; eapply append_code;
      [eapply buffer_at_later; [exact H | apply Nat.le_refl]
      | intros _; exact (argument_move t n 0 v M c _ (S n) B m (lookup_cons_eq _ _ _) (Nat.lt_succ_diag_r n) Sv)] |].
  rewrite Top. intros ms h1 res. unfold appended.
  destruct (Nat.ltb_spec (List.length xs) cap) as [Room|Full].
  - intros (-> & -> & b & -> & ->). cbn [lands]. go. returns. rewrite ?app_nil_r. eauto 10.
  - destruct (Z.eqb_spec (Z.of_nat (List.length xs)) (max_frame (object_size E t))) as [Last|More].
    + intros (-> & -> & ->). cbn [lands]. go. throws. eauto 10.
    + cbv zeta. destruct (serve E op q [Slots t (object_size E t) (Z.of_nat (S (List.length xs)))]) as [e|].
      * intros (-> & -> & ->). cbn [lands]. go. throws. eauto 10.
      * intros (-> & -> & ->). cbn [lands]. go. returns. rewrite ?app_nil_r. eauto 10.
Qed.

(* push_back as client code can tell it. The notes are those of the library
   sequence (it reads the buffer, begins an operation that may ask for
   storage, takes the element, replaces the buffer) with the member
   function's own question to the allocator between them; the automatic
   objects of the call are gone, with n' the names it used up. In every
   outcome the buffer is represented again: with the element at its end after
   a return, as it was after an exception. *)
Definition pushed_back (t : rty) (a g : nat) (data : option nat) (xs : list value) (cap : nat)
    (M : list (nat * cell)) (c : nat) (A B : list (nat * cell)) (m : nat)
    (ns : list note) (c' : nat) (rw : ending value) (ms : list note) (h' : hstore) (res : ending hrv) : Prop :=
  let hdr := header F t data (List.length xs) cap in
  let ask := [Slots t (object_size E t) (Z.of_nat (S (List.length xs)))] in
  let seen := Seen (Raw (at_cell a)) in
  exists n',
  if List.length xs <? cap then
    match rw with
    | Thrown e => res = Thrown e /\ ms = Looked seen hdr :: Began (at_cell a) :: ns /\
        h' = HStore (State M c') (State A n') (State B m) c 0 /\ buffer_at t a g data xs cap h'
    | Normal x => res = Normal (HVal VUnit) /\ exists b, data = Some b /\
        ms = Looked seen hdr :: Began (at_cell a) :: ns ++
             [Wrote true seen (header F t data (S (List.length xs)) cap)] /\
        h' = HStore (State (update a (Cell (S g) (header F t data (S (List.length xs)) cap)) M) c') (State A n')
               (State (put b (slots t (xs ++ [x]) cap) B) m) c 0 /\
        buffer_at t a (S g) data (xs ++ [x]) cap h'
    end
  else if (Z.of_nat (List.length xs) =? max_frame (object_size E t))%Z then
    res = Thrown (ArrayLengthFailure None) /\ ms = [Looked seen hdr; Began (at_cell a)] /\
    h' = HStore (State M (S c)) (State A n') (State B m) c 0 /\ buffer_at t a g data xs cap h'
  else
    match serve E c 0 ask with
    | Some e => res = Thrown e /\ ms = [Looked seen hdr; Began (at_cell a); Claimed c 0 ask (Some e)] /\
        h' = HStore (State M (S c)) (State A n') (State B m) c 1 /\ buffer_at t a g data xs cap h'
    | None =>
        match rw with
        | Thrown e => res = Thrown e /\
            ms = Looked seen hdr :: Began (at_cell a) :: Claimed c 0 ask None :: ns /\
            h' = HStore (State M c') (State A n') (State B (S m)) c 1 /\ buffer_at t a g data xs cap h'
        | Normal x => res = Normal (HVal VUnit) /\
            ms = Looked seen hdr :: Began (at_cell a) :: Claimed c 0 ask None :: ns ++
                 [Wrote true seen (header F t (Some m) (S (List.length xs)) (S (List.length xs)))] /\
            h' = HStore (State (update a (Cell (S g) (header F t (Some m) (S (List.length xs)) (S (List.length xs)))) M) c')
                   (State A n')
                   (State ((m, Cell 0 (slots t (xs ++ [x]) (S (List.length xs)))) ::
                           match data with Some b => drop b B | None => B end) (S m)) c 1 /\
            buffer_at t a (S g) (Some m) (xs ++ [x]) (S (List.length xs)) h'
        end
    end.

Lemma push_back_rule : forall i args t a g data xs cap M c A n B m op q n0 ns c' rw,
  buffer_at t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) ->
  (makes t xs cap c 0 = true -> match rw with Normal x => settled L t x | Thrown _ => True end) ->
  does (body t i (HLoc (Raw (at_cell a)) :: args)) (HStore (State M (S c)) (State A n) (State B m) c 0)
    (appended t a data xs cap M (S c) A n0 B m c 0 ns c' A rw) ->
  does (member_call F i true true true (at_cell a) args) (HStore (State M c) (State A n) (State B m) op q)
    (pushed_back t a g data xs cap M c A B m ns c' rw).
Proof.
  intros i args t a g data xs cap M c A n B m op q n0 ns c' rw H Sx Body.
  pose proof H as (Hc & Le & Fit & Hs & Hd). cbn [client memory blocks next] in Hc, Hd.
  eapply member_call_rule; [exact Hc | exact Body |].
  intros ms h' res. unfold appended, pushed_back. cbv zeta.
  destruct (Nat.ltb_spec (List.length xs) cap) as [Room|Full].
  - intros (-> & Ap). destruct rw as [x|e].
    + destruct Ap as (-> & b & -> & ->). destruct Hd as (Lt & gb & Hb).
      exists g, (header F t (Some b) (S (List.length xs)) cap).
      split; [exact (lookup_put_same _ _ _ _ _ Hc)|]. eexists. split; [reflexivity|]. exists b.
      split; [reflexivity|]. split; [reflexivity|]. unfold renewed.
      cbn [client memory next autos blocks operation asked]. rewrite (update_over_put _ _ _ _ _ _ Hc).
      split; [reflexivity|].
      apply buffer_at_grown; cbn [client memory next autos blocks operation asked];
        [exact (lookup_update_same _ _ _ _ Hc) | lia | exact Fit | exact Hs
        | exact (Sx (makes_room t xs cap c 0 Room))
        | split; [exact Lt | exists gb; exact (lookup_put_same _ _ _ _ _ Hb)]].
    + destruct Ap as (-> & ->). cbn [opening app]. eexists. repeat (split; [reflexivity|]).
      eapply buffer_at_later; [exact H | apply Nat.le_refl].
  - destruct (Z.eqb_spec (Z.of_nat (List.length xs)) (max_frame (object_size E t))) as [Last|More].
    + intros (-> & -> & ->). cbn [opening app]. eexists. repeat (split; [reflexivity|]).
      eapply buffer_at_later; [exact H | apply Nat.le_refl].
    + destruct (serve E c 0 [Slots t (object_size E t) (Z.of_nat (S (List.length xs)))]) as [e|] eqn:Sv.
      * intros (-> & -> & ->). cbn [opening app]. eexists. repeat (split; [reflexivity|]).
        eapply buffer_at_later; [exact H | apply Nat.le_refl].
      * intros (-> & Ap). destruct rw as [x|e].
        -- destruct Ap as (-> & ->).
           exists g, (header F t (Some m) (S (List.length xs)) (S (List.length xs))).
           split; [exact (lookup_put_same _ _ _ _ _ Hc)|]. eexists. split; [reflexivity|].
           split; [reflexivity|]. unfold renewed. cbn [client memory next autos blocks operation asked].
           rewrite (update_over_put _ _ _ _ _ _ Hc). split; [reflexivity|].
           apply buffer_at_grown; cbn [client memory next autos blocks operation asked];
             [exact (lookup_update_same _ _ _ _ Hc) | lia | exact (granted_fits _ _ _ _ Sv) | exact Hs
             | exact (Sx (makes_granted t xs cap c 0 More Sv))
             | split; [lia | exists 0; apply lookup_cons_eq]].
        -- destruct Ap as (-> & ->). cbn [opening app]. eexists. repeat (split; [reflexivity|]).
           eapply buffer_at_later; [exact H | apply Nat.le_succ_diag_r].
Qed.

(* push_back(const T&) with any object that was there before the call as its
   argument, an element of this buffer included: the element is a copy, made
   as the library sequence makes it (it may ask for storage at the client
   clock after the operation's own, and may throw), and then converted. The
   object is looked at only where the element is made; there it must be one
   that can be read and copied, and convert to an element w if the copy
   returns. It need not be settled: w is what the buffer then holds. *)
Theorem push_back_copy_contract : forall t a g data xs cap l v w M c A n B m op q,
  buffer_at t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) ->
  (makes t xs cap c 0 = true ->
     spot_fetch (HStore (State M c) (State A n) (State B m) op q) l = Some v /\ old_spot n m l /\
     proper v = true /\ copying v <> CopyMoved /\ t <> RSpan /\
     match copy_gives (S c) v w with Normal _ => converted L t v w | Thrown _ => True end) ->
  does (member_call F 96 true true true (at_cell a) [HLoc l]) (HStore (State M c) (State A n) (State B m) op q)
    (pushed_back t a g data xs cap M c A B m (looked l v ++ copy_notes (S c) v) (copy_clock (S c) v)
       (copy_gives (S c) v w)).
Proof.
  intros t a g data xs cap l v w M c A n B m op q H Src.
  assert (Arg : makes t xs cap c 0 = true ->
                argument t (HLoc l) M (S c) A n B m (looked l v ++ copy_notes (S c) v) (copy_clock (S c) v) A
                  (copy_gives (S c) v w)).
  { intros Mk. destruct (Src Mk) as (Fl & Old & Pv & Cp & Ns & Cw).
    apply argument_copy; [|exact Old | exact Pv | exact Cp | exact Ns | exact Cw].
    exact (eq_trans (spot_fetch_under l M (S c) [] A n [] B m 0 0 n m c n m op q Old (Forall_nil _) (Forall_nil _))
             Fl). }
  eapply push_back_rule; [exact H | intros Mk; exact (proj1 (proj2 (Arg Mk))) |].
  eapply push_back_copy_body; [eapply buffer_at_later; [exact H | apply Nat.le_refl] | exact Arg].
Qed.
(* push_back(T&&) with a prvalue: the element is the value itself. *)
Theorem push_back_move_contract : forall t a g data xs cap v M c A n B m op q,
  buffer_at t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) -> settled L t v ->
  does (member_call F 97 true true true (at_cell a) [HVal v]) (HStore (State M c) (State A n) (State B m) op q)
    (pushed_back t a g data xs cap M c A B m [] (S c) (Normal v)).
Proof.
  intros t a g data xs cap v M c A n B m op q H Sv.
  eapply push_back_rule; [exact H | intros _; exact Sv |].
  eapply push_back_move_body; [eapply buffer_at_later; [exact H | apply Nat.le_refl] | exact Sv].
Qed.

(* ------------------------------------------------------------------------ *)
(* frame-length: where the question a member function asks its allocator is
   the one the library operation asks, with the same answer. E' is any
   platform with the sizes and the allocator of E that answers, for the
   operation at clock op, as the buffer's state says: `spare` is capacity -
   size and `grown` the count needed. The lemmas hold for every such
   platform, so nothing here depends on how one is made. *)
Definition answers_as (E' : platform) (op : nat) (t : rty) (room : nat) : Prop :=
  object_size E' t = object_size E t /\ object_alignment E' t = object_alignment E t /\
  max_size E' t = max_size E t /\ NativeCxxPlatform.spare E' op = Z.of_nat room /\
  (forall w, NativeCxxPlatform.grown E' op w = w) /\
  (forall i r, NativeCxxPlatform.refuses E' op i r = NativeCxxPlatform.refuses E op i r).

(* append without room, up to the platform's max_size: the same bytes are
   asked for and the same answer is given. *)
Lemma append_asks_alike : forall E' op q t n, answers_as E' op t 0 -> (Z.of_nat (S n) <= max_size E t)%Z ->
  serve E' op q [Append t (S n)] = serve E op q [Slots t (object_size E t) (Z.of_nat (S n))].
Proof.
  intros E' op q t n (Sz & Al & Mx & Sp & Gr & Rf) Le.
  pose proof (object_positive E t) as Pos. pose proof (max_size_bytes E t) as [M0 M1].
  cbn [serve demand_of]. unfold NativeCxxPlatform.room, NativeCxxPlatform.array, NativeCxxPlatform.capacity_for.
  rewrite Mx, Sp, Sz, Al, Gr. cbn [pred].
  destruct (Z.ltb_spec (max_size E t) (Z.of_nat (S n))); [lia|].
  destruct (Z.leb_spec (Z.of_nat (S n)) (Z.min (Z.of_nat n + Z.of_nat 0) (difference_max / object_size E t)));
    [lia|].
  rewrite Z.min_l by lia. rewrite Z.max_id.
  destruct (Z.ltb_spec (Z.of_nat (S n) * object_size E t) 0); [nia|].
  destruct (Z.ltb_spec size_max (Z.of_nat (S n) * object_size E t)); [nia|].
  cbn [orb bytes]. rewrite Rf. reflexivity.
Qed.
(* append with room: neither asks. *)
Lemma append_room_alike : forall E' op q t n cap, answers_as E' op t (cap - n) -> n < cap ->
  (Z.of_nat cap * object_size E t <= difference_max)%Z -> serve E' op q [Append t (S n)] = None.
Proof.
  intros E' op q t n cap (Sz & Al & Mx & Sp & Gr & Rf) Lt Fit.
  pose proof (object_positive E t) as Pos. pose proof (max_size_largest E t) as Lg.
  assert (Q : (Z.of_nat cap <= difference_max / object_size E t)%Z) by (apply Z.div_le_lower_bound; nia).
  cbn [serve demand_of]. unfold NativeCxxPlatform.room. rewrite Mx, Sp, Sz. cbn [pred].
  destruct (Z.ltb_spec (max_size E t) (Z.of_nat (S n))); [lia|].
  destruct (Z.leb_spec (Z.of_nat (S n))
              (Z.min (Z.of_nat n + Z.of_nat (cap - n)) (difference_max / object_size E t))); [reflexivity | lia].
Qed.
(* reserve beyond the capacity, up to the platform's max_size. *)
Lemma reserve_asks_alike : forall E' op q t n cap k, answers_as E' op t (cap - n) -> n <= cap -> cap < k ->
  (Z.of_nat cap * object_size E t <= difference_max)%Z -> (Z.of_nat k <= max_size E t)%Z ->
  serve E' op q [Reserve t n (Z.of_nat k)] = serve E op q [Slots t (object_size E t) (Z.of_nat k)].
Proof.
  intros E' op q t n cap k (Sz & Al & Mx & Sp & Gr & Rf) Ln Lk Fit Le.
  pose proof (object_positive E t) as Pos. pose proof (max_size_bytes E t) as [M0 M1].
  cbn [serve demand_of]. unfold NativeCxxPlatform.room, NativeCxxPlatform.array, NativeCxxPlatform.capacity_for.
  rewrite Mx, Sp, Sz, Al, Gr.
  destruct (Z.ltb_spec (max_size E t) (Z.of_nat k)); [lia|].
  destruct (Z.leb_spec (Z.of_nat k) (Z.min (Z.of_nat n + Z.of_nat (cap - n)) (difference_max / object_size E t)));
    [lia|].
  rewrite Z.min_l by lia. rewrite Z.max_id.
  destruct (Z.ltb_spec (Z.of_nat k * object_size E t) 0); [nia|].
  destruct (Z.ltb_spec size_max (Z.of_nat k * object_size E t)); [nia|].
  cbn [orb bytes]. rewrite Rf. reflexivity.
Qed.
(* reserve within the capacity: neither asks. *)
Lemma reserve_room_alike : forall E' op q t n cap k, answers_as E' op t (cap - n) -> n <= cap -> k <= cap ->
  (Z.of_nat cap * object_size E t <= difference_max)%Z -> serve E' op q [Reserve t n (Z.of_nat k)] = None.
Proof.
  intros E' op q t n cap k (Sz & Al & Mx & Sp & Gr & Rf) Ln Lk Fit.
  pose proof (object_positive E t) as Pos. pose proof (max_size_largest E t) as Lg.
  assert (Q : (Z.of_nat cap <= difference_max / object_size E t)%Z) by (apply Z.div_le_lower_bound; nia).
  cbn [serve demand_of]. unfold NativeCxxPlatform.room. rewrite Mx, Sp, Sz.
  destruct (Z.ltb_spec (max_size E t) (Z.of_nat k)); [lia|].
  destruct (Z.leb_spec (Z.of_nat k) (Z.min (Z.of_nat n + Z.of_nat (cap - n)) (difference_max / object_size E t)));
    [reflexivity | lia].
Qed.
(* The refusal append makes itself needs a buffer of max_size() elements. A
   capacity the allocator granted is below that when an element has two
   bytes or more, so no run meets it then; with one byte it would take
   2^63 - 1 elements. *)
Lemma append_refusal_unreached : forall t cap, (2 <= object_size E t)%Z ->
  (Z.of_nat cap * object_size E t <= difference_max)%Z -> (Z.of_nat cap < max_frame (object_size E t))%Z.
Proof.
  intros t cap Two Fit. pose proof (object_bounded E t) as Bound.
  unfold max_frame, difference_max, size_bits in *. apply Z.min_glb_lt; [nia|].
  apply Z.lt_le_trans with (Z.of_nat cap + 1)%Z; [lia|]. apply Z.div_le_lower_bound; nia.
Qed.

End Contracts.
