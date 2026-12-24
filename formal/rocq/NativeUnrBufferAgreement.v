(* The member functions of FrameBuffer against the library operations they
   stand for.

   Place under the M7 theorem. NativeUnrHost.source_host holds a FrameBuffer
   as a sequence `VVec t xs` and runs NativeUnrLibrary.call_method on it. The
   host that runs frame_buffer.hpp from its text (tools/formal/UNR.md, "The
   host of a container's text") shows a whole member call as that one
   operation. NativeUnrBufferContracts says what the text does to the header
   and the storage. Here the same runs are compared with the library
   operation: on the store client code sees (NativeUnrBufferMachine.view),
   the evaluator's operation NativeCxxMachine.call_method gives exactly the
   view of the store the text ends in, with the same result or the same
   exception and at the same client clock. NativeUnrRealize.
   realizes_call_method turns the evaluator's outcome into a run of the
   machine of source_host, for every amount of fuel, which is why each
   statement is for every d.

   The platform E' of the library operation is any platform that answers, at
   the client clock of the operation, as the buffer's state says
   (NativeUnrBufferContracts.answers_as: `spare` is capacity - size, `grown`
   the count asked for, the allocator that of E). Nothing is said about how
   such a platform is made; NativeUnrAdaptive.adaptive makes it.

   Premises beyond the representation of the buffer:
   - The platform is addressable (NativeCxxAddressSpace.addressable, the
     section's `Space`): it grants no block of 2^62 bytes or more. This is a
     premise about the allocator, not about a run, and it is used in one
     place only: storage the allocator granted holds fewer than max_size E t
     elements (granted_below), which is what `kept` records of every buffer.
   - reserve beyond the capacity is compared only for a count up to
     max_size E t. Above it the library refuses by max_size and the text by
     its own max_size() or by the bytes of the request (trust row
     frame-length; NativeUnrBufferContracts, header). A push_back needs no
     such premise: one element more than a capacity below max_size E t is
     within it (kept_push_fits).
   - push_back(const T&) is compared when the library reads at the place of
     its argument the value the text reads at its spot. The host shows that
     where it resolves the place (NativeUnrBufferMachine.resolve). The
     object need not be settled, and it is looked at only where the element
     is made (NativeUnrBufferContracts.makes): there it can be read and
     copied and converts if its copy returns (`push_back_copy_agrees`), or
     the library operation is undefined (`push_back_copy_wrong`).
   - `owned a = true` and `kept`, below.
   Where the library operation is undefined (pop_back on an empty buffer,
   operator[] past the end) the text throws InvalidFrameAccess. Both are
   stated; nothing is owed to an undefined run of source_host.

   `owned` is the set of client cells the host holds as buffers; the view
   shows a sequence for those cells only. `kept` is the host's invariant
   about them: the cells of client code have names below the counter, every
   owned cell is the only one of its name and is a represented buffer
   (`buffer_at`), no two owned cells name the same storage, and the capacity
   of each is zero or below max_size E t. Names are not asked to be distinct
   of the other cells, because a caller of Context::define may hand over a
   store that has one twice (NativeUnrBufferStarts.names_may_repeat). `kept`
   gives `others_apart`
   (kept_apart), which makes the view of the whole store follow from the
   view of one cell: what the other cells show depends neither on this
   buffer's storage nor on storage that is not handed out yet. Every
   theorem about a member function that changes the store gives `kept`
   back (kept_renewed), so the host needs it at its start and across the
   steps of client code only (NativeUnrBufferClient).

   Without the last clause the statements are false: were the storage of
   this buffer also named by the header in another owned cell, a clear here
   would change what client code sees there, and the library operation
   changes one cell only.

   A result that points into the storage is not a value of client code.
   `handed` is what client code is given for it: the place of the element in
   the buffer, or a span over the buffer, and only when the result lies in
   the storage the header names and below its size. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelFrameBuffer NativeUnrTarget NativeUnrBufferMachine NativeUnrBufferLibrary NativeUnrBufferSource
  NativeUnrBufferCode NativeUnrBufferLogic NativeUnrBufferContracts.
From CppL Require NativeCxxAddressSpace.
Import ListNotations.
Local Open Scope list_scope.
(* The evaluator's operations, by their full names: NativeUnrBufferLibrary
   gives the same names to the programs of the buffer machine. *)
Module X := NativeCxxMachine.

Section Agreement.
(* E is the platform the text runs on, E' the one the library operation asks. *)
Variables E E' : platform.
(* The client cells that hold a buffer (NativeUnrBufferMachine.view). *)
Variable owned : nat -> bool.
(* The allocator of the text's platform grants no block of 2^62 bytes or
   more. Only the theorems about a member function that is granted storage
   use it (reserve, push_back): there it puts the new capacity below the
   limit of the platform for a sequence, which `kept` records. *)
Hypothesis Space : NativeCxxAddressSpace.addressable E.
Local Abbreviation L := kernel_layout.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation does := (bwp E (kernel_buffer E)).
Local Abbreviation library := (X.call_method E' L).
Local Abbreviation view := (NativeUnrBufferMachine.view F owned).

(* ------------------------------------------------------------------------ *)
(* The view of a store, cell by cell: the cell named x. *)
Definition seen (B : list (nat * cell)) (x : nat) (cl : cell) : cell :=
  Cell (generation cl) (if owned x then shown F B (contents cl) else contents cl).
Lemma view_cells : forall h, view h =
  State (map (fun x => (fst x, seen (memory (blocks h)) (fst x) (snd x))) (memory (client h))) (next (client h)).
Proof. reflexivity. Qed.
Lemma lookup_cells : forall (f : nat -> cell -> cell) a M,
  lookup a (map (fun x => (fst x, f (fst x) (snd x))) M) = option_map (f a) (lookup a M).
Proof.
  intros f a M. induction M as [|[b c] M IH]; [reflexivity|]. cbn [map lookup fst snd].
  destruct (Nat.eqb_spec a b) as [->|Ne]; [reflexivity | exact IH].
Qed.
Lemma lookup_in : forall a (M : list (nat * cell)) c, lookup a M = Some c -> In (a, c) M.
Proof.
  intros a M c. induction M as [|[b d] M IH]; [discriminate|]. cbn [lookup].
  destruct (Nat.eqb_spec a b) as [->|Ne]; intros H; [injection H as ->; left; reflexivity | right; exact (IH H)].
Qed.
Lemma keys_update : forall a c (M : list (nat * cell)), map fst (update a c M) = map fst M.
Proof.
  intros a c M. induction M as [|[b d] M IH]; [reflexivity|]. cbn [update].
  destruct (Nat.eqb a b); cbn [map fst]; [reflexivity | f_equal; exact IH].
Qed.
Lemma in_update_other : forall a c x cl (M : list (nat * cell)), In (x, cl) (update a c M) -> x <> a -> In (x, cl) M.
Proof.
  intros a c x cl M. induction M as [|[b d] M IH]; [intros []|]. cbn [update].
  destruct (Nat.eqb_spec a b) as [->|Ne]; intros [H|H] Nx.
  - injection H as <- _. contradiction.
  - right. exact H.
  - left. exact H.
  - right. exact (IH H Nx).
Qed.
(* The store has one cell named a, or none. *)
Definition once (a : nat) (M : list (nat * cell)) : Prop := NoDup (filter (Nat.eqb a) (map fst M)).
Lemma once_among : forall a M, owned a = true -> NoDup (filter owned (map fst M)) -> once a M.
Proof.
  intros a M Own H. unfold once. induction (map fst M) as [|x l IH]; [constructor|]. cbn [filter] in *.
  destruct (Nat.eqb_spec a x) as [<-|Ne].
  - rewrite Own in H. inversion H as [|? ? Nin H']; subst. constructor; [|exact (IH H')].
    intros I. apply Nin. apply filter_In in I as [I _]. apply filter_In. split; [exact I | exact Own].
  - destruct (owned x); [|exact (IH H)]. inversion H as [|? ? Nin H']; subst. exact (IH H').
Qed.
Lemma once_head : forall a c M, once a ((a, c) :: M) -> ~ In a (map fst M).
Proof.
  intros a c M H I. unfold once in H. cbn [map fst filter] in H. rewrite Nat.eqb_refl in H.
  inversion H as [|? ? Nin _]; subst. apply Nin. apply filter_In. split; [exact I | apply Nat.eqb_refl].
Qed.
Lemma once_tail : forall a b c M, once a ((b, c) :: M) -> once a M.
Proof.
  intros a b c M H. unfold once in *. cbn [map fst filter] in H. destruct (Nat.eqb a b); [|exact H].
  inversion H; assumption.
Qed.

(* A header is seen as the sequence of its live elements. *)
Lemma view_header : forall B t data n cap w, sequence_of F B (header F t data n cap) = Some w ->
  shown F B (header F t data n cap) = w.
Proof. intros B t data n cap w H. unfold shown. rewrite H. reflexivity. Qed.
Lemma sequence_represented : forall B t data xs cap,
  match data with
  | None => cap = 0
  | Some b => exists gb, lookup b B = Some (Cell gb (slots t xs cap))
  end -> List.length xs <= cap ->
  sequence_of F B (header F t data (List.length xs) cap) = Some (VVec t xs).
Proof.
  intros B t data xs cap Hd Le. unfold sequence_of. rewrite header_parts_header, Nat2Z.id.
  destruct data as [b|]; cbv beta iota.
  - destruct Hd as (gb & Hb). rewrite Hb. unfold slots. cbv beta iota.
    rewrite firstn_app, Nat.sub_diag, firstn_all. cbn [firstn]. rewrite app_nil_r. reflexivity.
  - subst cap. destruct xs; [reflexivity | cbn [List.length] in Le; lia].
Qed.
Lemma view_represented : forall B t data xs cap,
  match data with
  | None => cap = 0
  | Some b => exists gb, lookup b B = Some (Cell gb (slots t xs cap))
  end -> List.length xs <= cap ->
  shown F B (header F t data (List.length xs) cap) = VVec t xs.
Proof. intros B t data xs cap Hd Le. apply view_header, sequence_represented; assumption. Qed.

(* Client code sees a represented buffer as its sequence, at the generation
   of its cell. *)
Theorem view_buffer : forall t a g data xs cap h, owned a = true -> buffer_at E t a g data xs cap h ->
  lookup a (memory (view h)) = Some (Cell g (VVec t xs)).
Proof.
  intros t a g data xs cap h Own (Hc & Le & _ & _ & Hd). rewrite view_cells. cbn [memory]. rewrite lookup_cells, Hc.
  cbn [option_map]. unfold seen. rewrite Own. cbn [generation contents]. f_equal. f_equal.
  apply view_represented; [|exact Le]. destruct data as [b|]; [exact (proj2 Hd) | exact Hd].
Qed.
(* The value the default constructor gives is the empty sequence. *)
Lemma view_constructed : forall B t, shown F B (header F t None 0 0) = VVec t [].
Proof. intros B t. exact (view_represented B t None [] 0 eq_refl (Nat.le_refl 0)). Qed.
(* FrameBuffer() = default: what it returns is seen, whatever the storage, as
   the object source_host declares a sequence with (NativeCxxMachine.fresh). *)
Theorem constructor_agrees : forall t h f,
  does (member_body kernel_names E kernel_functions kernel_ops t 83 []) h (fun ns h' res =>
    ns = [] /\ h' = h /\ exists v, res = Normal (HVal v) /\
      forall B, NativeCxxMachine.fresh L (S f) (RVec t) = Some (shown F B v)).
Proof.
  intros t h f. eapply bwp_mono; [exact (constructor_body E t h)|].
  intros ns h' res (-> & -> & ->). split; [reflexivity|]. split; [reflexivity|]. eexists. split; [reflexivity|].
  intros B. rewrite view_constructed. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The other cells. What they show does not depend on the storage `data` of
   the buffer in cell a, nor on storage that is not handed out yet. *)
Definition others_apart (a : nat) (data : option nat) (h : hstore) : Prop :=
  once a (memory (client h)) /\
  forall x cl, In (x, cl) (memory (client h)) -> x <> a ->
    forall B', (forall b, Some b <> data -> b < next (blocks h) -> lookup b B' = lookup b (memory (blocks h))) ->
      seen B' x cl = seen (memory (blocks h)) x cl.

(* It holds of a store in which every other cell that holds a buffer holds
   the header of one with storage of its own. A cell that holds no buffer is
   seen as it lies, whatever the storage. *)
Lemma sequence_header : forall B t data n cap,
  sequence_of F B (header F t data n cap) =
  match data with
  | None => Some (VVec t [])
  | Some b => match lookup b B with Some (Cell _ (VVec _ ys)) => Some (VVec t (firstn n ys)) | _ => None end
  end.
Proof.
  intros B t data n cap. unfold sequence_of. rewrite header_parts_header, Nat2Z.id. destruct data; reflexivity.
Qed.
Lemma view_header_apart : forall B B' t data n cap,
  (forall b, data = Some b -> lookup b B' = lookup b B) ->
  shown F B' (header F t data n cap) = shown F B (header F t data n cap).
Proof.
  intros B B' t data n cap H. unfold shown. rewrite !sequence_header.
  destruct data as [b|]; [rewrite (H b eq_refl)|]; reflexivity.
Qed.
Lemma others_apart_intro : forall a data h,
  once a (memory (client h)) ->
  (forall x cl, In (x, cl) (memory (client h)) -> x <> a -> owned x = true ->
     exists t data2 n cap, contents cl = header F t data2 n cap /\
       forall b, data2 = Some b -> Some b <> data /\ b < next (blocks h)) ->
  others_apart a data h.
Proof.
  intros a data h ND Cells. split; [exact ND|]. intros x cl I Nx B' Keep. unfold seen.
  destruct (owned x) eqn:Own; [|reflexivity].
  destruct (Cells x cl I Nx Own) as (t & data2 & n & cap & -> & Other). f_equal.
  apply view_header_apart. intros b Eq. destruct (Other b Eq) as (Nb & Lt). exact (Keep b Nb Lt).
Qed.

Lemma cells_updated : forall (f f' : nat -> cell -> cell) a c M,
  once a M -> (forall x cl, In (x, cl) M -> x <> a -> f' x cl = f x cl) ->
  map (fun x => (fst x, f' (fst x) (snd x))) (update a c M) =
  update a (f' a c) (map (fun x => (fst x, f (fst x) (snd x))) M).
Proof.
  intros f f' a c M. induction M as [|[b d] M IH]; intros ND Same; [reflexivity|].
  cbn [update map fst snd]. destruct (Nat.eqb_spec a b) as [->|Ne]; cbn [map fst snd].
  - pose proof (once_head _ _ _ ND) as Nin.
    f_equal. apply map_ext_in. intros [x cl] I. cbn [fst snd]. f_equal. apply (Same x cl); [right; exact I|].
    intros ->. apply Nin. exact (in_map fst _ _ I).
  - f_equal.
    + f_equal. apply (Same b d); [left; reflexivity | auto].
    + apply IH; [exact (once_tail _ _ _ _ ND) | intros x cl I; apply Same; right; exact I].
Qed.

(* The view after the buffer's cell was replaced and storage changed only
   where the others do not look. *)
Lemma view_renewed : forall a data g' v' w M c c' A A' B m B' m' op q op' q',
  owned a = true ->
  others_apart a data (HStore (State M c) A (State B m) op q) ->
  (forall b, Some b <> data -> b < m -> lookup b B' = lookup b B) ->
  shown F B' v' = w ->
  view (HStore (State (update a (Cell g' v') M) c') A' (State B' m') op' q') =
  State (update a (Cell g' w) (memory (view (HStore (State M c) A (State B m) op q)))) c'.
Proof.
  intros a data g' v' w M c c' A A' B m B' m' op q op' q' Own (ND & Apart) Keep <-.
  rewrite !view_cells. cbn [client blocks memory next]. f_equal.
  rewrite (cells_updated (seen B) (seen B') a (Cell g' v') M ND).
  - unfold seen at 1. rewrite Own. reflexivity.
  - intros x cl I Ne. exact (Apart x cl I Ne B' Keep).
Qed.
Lemma others_apart_renewed : forall a data data' g' v' M c c' A A' B m B' m' op q op' q',
  others_apart a data (HStore (State M c) A (State B m) op q) ->
  (forall b, Some b <> data -> b < m -> lookup b B' = lookup b B) -> m <= m' ->
  (forall b, data' = Some b -> data = Some b \/ m <= b) ->
  others_apart a data' (HStore (State (update a (Cell g' v') M) c') A' (State B' m') op' q').
Proof.
  intros a data data' g' v' M c c' A A' B m B' m' op q op' q' (ND & Apart) Keep Le Fresh.
  cbn [client blocks memory next] in ND, Apart. split; cbn [client blocks memory next].
  - unfold once. rewrite keys_update. exact ND.
  - intros x cl I Ne B'' Keep'. apply in_update_other in I; [|exact Ne].
    rewrite (Apart x cl I Ne B' Keep). apply (Apart x cl I Ne B''). intros b Nb Lt.
    rewrite <- (Keep b Nb Lt). apply Keep'; [|lia].
    intros Eq. destruct (Fresh b (eq_sym Eq)) as [Old|New]; [apply Nb; symmetry; exact Old | lia].
Qed.
(* Nothing but clocks and counters moved. *)
Lemma others_apart_later : forall a data M c c' A A' B m m' op q op' q',
  others_apart a data (HStore (State M c) A (State B m) op q) -> m <= m' ->
  others_apart a data (HStore (State M c') A' (State B m') op' q').
Proof.
  intros a data M c c' A A' B m m' op q op' q' (ND & Apart) Le.
  cbn [client blocks memory next] in ND, Apart. split; cbn [client blocks memory next]; [exact ND|].
  intros x cl I Ne B' Keep. apply (Apart x cl I Ne B'). intros b Nb Lt. apply Keep; [exact Nb | lia].
Qed.

(* ------------------------------------------------------------------------ *)
(* The invariant of the host. The cells of client code have names below its
   clock, each cell that holds a buffer is the only one of its name and holds
   a represented one, no two of them name the same storage, and the capacity
   of each is none or below the limit of the platform for a sequence. Nothing
   is asked of a cell
   that holds no buffer: client code writes there what it likes. Every
   theorem below about a member function that changes the store gives the
   invariant back.

   The last clause is what makes an append agree with the library operation
   with no premise about the count: a buffer that is full takes one more
   element within the limit (`kept_push_fits`). A capacity is none at the
   declaration and is otherwise a count the allocator granted, which is below
   the limit on an addressable platform
   (NativeCxxAddressSpace.granted_below). Without the clause a buffer of
   max_size E t elements would be represented, and there the text and the
   library operation end an append with different exceptions
   (NativeUnrBufferAnswers.full_differs). *)
Definition kept (h : hstore) : Prop :=
  NoDup (filter owned (map fst (memory (client h)))) /\
  (forall x cl, In (x, cl) (memory (client h)) -> x < next (client h)) /\
  (forall x cl, In (x, cl) (memory (client h)) -> owned x = true ->
     exists t data xs cap, buffer_at E t x (generation cl) data xs cap h) /\
  (forall x y cx cy t t' b n n' k k', In (x, cx) (memory (client h)) -> In (y, cy) (memory (client h)) ->
     owned x = true -> owned y = true ->
     contents cx = header F t (Some b) n k -> contents cy = header F t' (Some b) n' k' -> x = y) /\
  (forall x cl t data n cap, In (x, cl) (memory (client h)) -> owned x = true ->
     contents cl = header F t data n cap -> cap = 0 \/ (Z.of_nat cap < max_size E t)%Z).

Lemma in_lookup : forall a c (M : list (nat * cell)), once a M -> In (a, c) M -> lookup a M = Some c.
Proof.
  intros a c M. induction M as [|[b d] M IH]; intros ND I; [destruct I|]. cbn [lookup].
  destruct I as [Eq|I].
  - injection Eq as -> ->. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec a b) as [->|Ne]; [|exact (IH (once_tail _ _ _ _ ND) I)].
    exfalso. apply (once_head _ _ _ ND). exact (in_map fst _ _ I).
Qed.
Lemma in_update_same : forall a c cl (M : list (nat * cell)),
  once a M -> In (a, cl) (update a c M) -> cl = c.
Proof.
  intros a c cl M. induction M as [|[b d] M IH]; intros ND I; [destruct I|]. cbn [update] in I.
  destruct (Nat.eqb_spec a b) as [->|Ne].
  - destruct I as [Eq|I]; [congruence|]. exfalso. apply (once_head _ _ _ ND). exact (in_map fst _ _ I).
  - destruct I as [Eq|I]; [congruence | exact (IH (once_tail _ _ _ _ ND) I)].
Qed.
(* A header names its storage. *)
Lemma header_names : forall t t' data data' n n' k k',
  header F t data n k = header F t' data' n' k' -> data = data'.
Proof.
  intros t t' data data' n n' k k' H. apply (f_equal (header_parts F)) in H.
  rewrite !header_parts_header in H. congruence.
Qed.
(* And its element type and its capacity. *)
Lemma header_capacity : forall t t' data data' n n' k k',
  header F t data n k = header F t' data' n' k' -> t = t' /\ k = k'.
Proof.
  intros t t' data data' n n' k k' H. unfold header, allocator_value, VSize in H. injection H. intros.
  split; [assumption | apply Nat2Z.inj; assumption].
Qed.
(* The content of a cell that holds a represented buffer. *)
Lemma kept_content : forall h x cl t g data xs cap, kept h -> owned x = true -> In (x, cl) (memory (client h)) ->
  buffer_at E t x g data xs cap h -> contents cl = header F t data (List.length xs) cap.
Proof.
  intros h x cl t g data xs cap (ND & _) Ox I (Hc & _). rewrite (in_lookup _ _ _ (once_among _ _ Ox ND) I) in Hc.
  injection Hc as ->. reflexivity.
Qed.
(* The invariant gives what the theorems about one buffer ask of the other
   cells. *)
Lemma kept_apart : forall h t a g data xs cap, kept h -> owned a = true ->
  buffer_at E t a g data xs cap h -> others_apart a data h.
Proof.
  intros h t a g data xs cap K Own H. pose proof K as (ND & _ & Rep & Dis & _). pose proof H as (Hc & _).
  apply others_apart_intro; [exact (once_among _ _ Own ND)|]. intros x cl I Nx Ox.
  destruct (Rep x cl I Ox) as (t2 & data2 & xs2 & cap2 & H2).
  pose proof (kept_content _ _ _ _ _ _ _ _ K Ox I H2) as Ecl.
  exists t2, data2, (List.length xs2), cap2. split; [exact Ecl|]. intros b ->. split.
  - intros Eq. apply Nx. symmetry in Eq. subst data.
    exact (Dis x a cl _ t2 t b _ _ _ _ I (lookup_in _ _ _ Hc) Ox Own Ecl eq_refl).
  - destruct H2 as (_ & _ & _ & _ & Lt & _). exact Lt.
Qed.
(* The invariant after the buffer's cell was replaced and storage changed
   only where the other buffers do not look. The new capacity is none or
   below the limit: it is the old one, or one the allocator granted. *)
Lemma kept_renewed : forall a t g data xs cap data' g' v' M c c' A A' B m B' m' op q op' q',
  kept (HStore (State M c) A (State B m) op q) -> owned a = true ->
  buffer_at E t a g data xs cap (HStore (State M c) A (State B m) op q) ->
  (exists t' xs' cap', buffer_at E t' a g' data' xs' cap'
     (HStore (State (update a (Cell g' v') M) c') A' (State B' m') op' q') /\
     (cap' = 0 \/ (Z.of_nat cap' < max_size E t')%Z)) ->
  (forall b, Some b <> data -> b < m -> lookup b B' = lookup b B) -> c <= c' -> m <= m' ->
  (forall b, data' = Some b -> data = Some b \/ m <= b) ->
  kept (HStore (State (update a (Cell g' v') M) c') A' (State B' m') op' q').
Proof.
  intros a t g data xs cap data' g' v' M c c' A A' B m B' m' op q op' q' K Own H (t' & xs' & cap' & H' & W')
    Keep Lc Lm Fresh.
  pose proof K as (ND & Bel & Rep & Dis & Sp). cbn [client blocks memory next] in ND, Bel, Rep, Dis, Sp.
  pose proof H as (Hc & _). cbn [client memory] in Hc.
  pose proof H' as (Hc' & _). cbn [client memory] in Hc'.
  rewrite (lookup_update_same a _ M _ Hc) in Hc'. injection Hc' as Ev'.
  assert (Old : forall x cl, In (x, cl) (update a (Cell g' v') M) -> x <> a -> In (x, cl) M)
    by (intros x cl I Nx; exact (in_update_other _ _ _ _ _ I Nx)).
  assert (New : forall cl, In (a, cl) (update a (Cell g' v') M) -> cl = Cell g' v')
    by (intros cl I; exact (in_update_same _ _ _ _ (once_among _ _ Own ND) I)).
  (* The storage of another buffer is not that of this one. *)
  assert (Other : forall x cl tx b nx kx, In (x, cl) M -> x <> a -> owned x = true ->
            contents cl = header F tx (Some b) nx kx -> Some b <> data).
  { intros x cl tx b nx kx I Nx Ox Ecl Eq. apply Nx. symmetry in Eq. subst data.
    exact (Dis x a cl _ tx t b _ _ _ _ I (lookup_in _ _ _ Hc) Ox Own Ecl eq_refl). }
  (* A cell other than a keeps its buffer. *)
  assert (Stay : forall x cl tx dx xsx capx, In (x, cl) M -> x <> a -> owned x = true ->
            buffer_at E tx x (generation cl) dx xsx capx (HStore (State M c) A (State B m) op q) ->
            buffer_at E tx x (generation cl) dx xsx capx
              (HStore (State (update a (Cell g' v') M) c') A' (State B' m') op' q')).
  { intros x cl tx dx xsx capx I Nx Ox Hx.
    pose proof (kept_content _ _ _ _ _ _ _ _ K Ox I Hx) as Ecl.
    destruct Hx as (Hx & Lex & Fitx & Sx & Dx). cbn [client blocks memory next] in Hx, Dx.
    unfold buffer_at. cbn [client blocks memory next]. rewrite (lookup_update_other a x _ M Nx).
    split; [exact Hx|]. split; [exact Lex|]. split; [exact Fitx|]. split; [exact Sx|].
    destruct dx as [b|]; [|exact Dx]. destruct Dx as (Lt & gb & Hb). split; [lia|]. exists gb.
    rewrite Keep; [exact Hb | exact (Other x cl tx b _ _ I Nx Ox Ecl) | exact Lt]. }
  (* The new storage of a is that of no other buffer. *)
  assert (Mixed : forall y cy ty b ny ky, In (y, cy) (update a (Cell g' v') M) -> y <> a -> owned y = true ->
            data' = Some b -> contents cy = header F ty (Some b) ny ky -> False).
  { intros y cy ty b ny ky Iy Ny Oy D Ey. pose proof (Old y cy Iy Ny) as Iy0.
    destruct (Rep y cy Iy0 Oy) as (t2 & d2 & xs2 & cap2 & H2).
    pose proof (kept_content _ _ _ _ _ _ _ _ K Oy Iy0 H2) as Ecy. rewrite Ey in Ecy.
    pose proof (header_names _ _ _ _ _ _ _ _ Ecy) as D2. subst d2.
    destruct H2 as (_ & _ & _ & _ & Lt & _). cbn [blocks next] in Lt.
    destruct (Fresh b D) as [Was|Fr]; [|lia].
    exact (Other y cy ty b ny ky Iy0 Ny Oy Ey (eq_sym Was)). }
  split; [cbn [client memory]; rewrite keys_update; exact ND|]. split; [|split; [|split]].
  4: { cbn [client memory]. intros x cl tx dx nx kx I Ox Ex. destruct (Nat.eq_dec x a) as [->|Nx].
       - rewrite (New cl I) in Ex. cbn [contents] in Ex. rewrite Ev' in Ex.
         destruct (header_capacity _ _ _ _ _ _ _ _ Ex) as (<- & <-). exact W'.
       - exact (Sp x cl tx dx nx kx (Old x cl I Nx) Ox Ex). }
  - cbn [client memory next]. intros x cl I. destruct (Nat.eq_dec x a) as [->|Nx].
    + pose proof (Bel a _ (lookup_in _ _ _ Hc)). lia.
    + pose proof (Bel x cl (Old x cl I Nx)). lia.
  - cbn [client memory]. intros x cl I Ox. destruct (Nat.eq_dec x a) as [->|Nx].
    + rewrite (New cl I). cbn [generation]. exists t', data', xs', cap'. exact H'.
    + pose proof (Old x cl I Nx) as I0. destruct (Rep x cl I0 Ox) as (tx & dx & xsx & capx & Hx).
      exists tx, dx, xsx, capx. exact (Stay x cl tx dx xsx capx I0 Nx Ox Hx).
  - cbn [client memory]. intros x y cx cy tx ty b n n' k k' Ix Iy Ox Oy Ex Ey.
    destruct (Nat.eq_dec x a) as [->|Nx], (Nat.eq_dec y a) as [->|Ny]; [reflexivity| | |].
    + exfalso. rewrite (New cx Ix) in Ex. cbn [contents] in Ex. rewrite Ev' in Ex.
      exact (Mixed y cy ty b n' k' Iy Ny Oy (header_names _ _ _ _ _ _ _ _ Ex) Ey).
    + exfalso. rewrite (New cy Iy) in Ey. cbn [contents] in Ey. rewrite Ev' in Ey.
      exact (Mixed x cx tx b n k Ix Nx Ox (header_names _ _ _ _ _ _ _ _ Ey) Ex).
    + exact (Dis x y cx cy tx ty b n n' k k' (Old x cx Ix Nx) (Old y cy Iy Ny) Ox Oy Ex Ey).
Qed.
(* Nothing but clocks and counters moved. *)
Lemma kept_later : forall M c c' A A' B m m' op q op' q',
  kept (HStore (State M c) A (State B m) op q) -> c <= c' -> m <= m' ->
  kept (HStore (State M c') A' (State B m') op' q').
Proof.
  intros M c c' A A' B m m' op q op' q' (ND & Bel & Rep & Dis) Lc Lm.
  cbn [client blocks memory next] in ND, Bel, Rep, Dis. unfold kept. cbn [client blocks memory next].
  split; [exact ND|]. split; [intros x cl I; pose proof (Bel x cl I); lia|]. split; [|exact Dis].
  intros x cl I Ox. destruct (Rep x cl I Ox) as (t & data & xs & cap & H).
  exists t, data, xs, cap. exact (buffer_at_later E t x _ data xs cap M c A B m op q c' A' m' op' q' H Lm).
Qed.
(* The capacity of a buffer the host holds, and what it gives an append: room,
   or one more element within the limit of the platform. *)
Lemma kept_within : forall h t a g data xs cap, kept h -> owned a = true ->
  buffer_at E t a g data xs cap h -> cap = 0 \/ (Z.of_nat cap < max_size E t)%Z.
Proof.
  intros h t a g data xs cap K Own H. pose proof K as (_ & _ & _ & _ & Sp). pose proof H as (Hc & _).
  exact (Sp a _ t data (List.length xs) cap (lookup_in _ _ _ Hc) Own eq_refl).
Qed.
Lemma kept_push_fits : forall h t a g data xs cap, kept h -> owned a = true ->
  buffer_at E t a g data xs cap h ->
  List.length xs < cap \/ (Z.of_nat (S (List.length xs)) <= max_size E t)%Z.
Proof.
  intros h t a g data xs cap K Own H. pose proof H as (_ & Le & _).
  exact (NativeCxxAddressSpace.push_fits E t (List.length xs) cap Le (kept_within h t a g data xs cap K Own H)).
Qed.

(* ------------------------------------------------------------------------ *)
(* The library operations on a store in which cell a holds a sequence. *)
Lemma load_proper : forall s p v d, fetch (memory s) p = Some v -> proper v = true ->
  X.load p d s = Some (Returned s v).
Proof. intros s p v d H P. unfold X.load. rewrite H. destruct v; try discriminate; reflexivity. Qed.

Lemma library_size : forall s a g t xs d, lookup a (memory s) = Some (Cell g (VVec t xs)) ->
  library MSize (RLoc (at_cell a)) [] d s = Some (Returned s (RVal (VSize (List.length xs)))).
Proof.
  intros s a g t xs d H. cbn [X.call_method X.read]. unfold X.chain, X.load.
  rewrite (fetch_cell _ _ _ _ H). reflexivity.
Qed.
Lemma library_clear : forall s a g t xs d, lookup a (memory s) = Some (Cell g (VVec t xs)) ->
  library MClear (RLoc (at_cell a)) [] d s =
  Some (Returned (State (update a (Cell (S g) (VVec t [])) (memory s)) (next s)) (RVal VUnit)).
Proof.
  intros s a g t xs d H. cbn [X.call_method X.located]. unfold X.chain, X.load, X.store.
  rewrite (fetch_cell _ _ _ _ H). cbv beta iota. rewrite (assign_cell_bump _ _ _ _ _ H). reflexivity.
Qed.
Lemma library_pop_back : forall s a g t x xs d, lookup a (memory s) = Some (Cell g (VVec t (x :: xs))) ->
  library MPopBack (RLoc (at_cell a)) [] d s =
  Some (Returned (State (update a (Cell (S g) (VVec t (removelast (x :: xs)))) (memory s)) (next s)) (RVal VUnit)).
Proof.
  intros s a g t x xs d H. cbn [X.call_method X.located]. unfold X.chain, X.load, X.store.
  rewrite (fetch_cell _ _ _ _ H). cbv beta iota. rewrite (assign_cell_bump _ _ _ _ _ H). reflexivity.
Qed.
Lemma library_pop_back_empty : forall s a g t d, lookup a (memory s) = Some (Cell g (VVec t [])) ->
  library MPopBack (RLoc (at_cell a)) [] d s = Some Undefined.
Proof.
  intros s a g t d H. cbn [X.call_method X.located]. unfold X.chain, X.load.
  rewrite (fetch_cell _ _ _ _ H). reflexivity.
Qed.
Lemma library_subscript : forall s a g t xs i d, lookup a (memory s) = Some (Cell g (VVec t xs)) ->
  X.subscript (RLoc (at_cell a)) (VSize i) d s =
  Some (if i <? List.length xs then Returned s (RLoc (Place a (Some g) [PIdx i])) else Undefined).
Proof.
  intros s a g t xs i d H. unfold X.subscript, X.chain, X.of_option, X.index_value, VSize, X.load, X.part.
  rewrite (proj2 (Z.leb_le 0 (Z.of_nat i))) by lia. cbv beta iota. unfold X.ret. rewrite Nat2Z.id.
  rewrite (fetch_cell _ _ _ _ H). cbv beta iota. destruct (i <? List.length xs); [|reflexivity].
  cbn [root at_cell]. rewrite H. reflexivity.
Qed.
Lemma library_span : forall s a g t xs d, lookup a (memory s) = Some (Cell g (VVec t xs)) ->
  X.into E' L RSpan (RLoc (at_cell a)) d s = Some (Returned s (VSpan (Place a (Some g) []) 0 (List.length xs))).
Proof.
  intros s a g t xs d H. cbn [X.into]. unfold X.chain, X.load, X.part.
  rewrite (fetch_cell _ _ _ _ H). cbv beta iota. cbn [root at_cell]. rewrite H. reflexivity.
Qed.
Lemma library_reserve : forall s a g t xs r d, lookup a (memory s) = Some (Cell g (VVec t xs)) -> word r ->
  library MReserve (RLoc (at_cell a)) [RVal (VSize r)] d s =
  Some match serve E' (next s) 0 [Reserve t (List.length xs) (Z.of_nat r)] with
       | Some e => Raised (State (memory s) (S (next s))) e
       | None => Returned (State (update a (Cell (S g) (VVec t xs)) (memory s)) (S (next s))) (RVal VUnit)
       end.
Proof.
  intros s a g t xs r d H W. cbn [X.call_method X.located X.read].
  unfold VSize, X.chain, X.ret, X.load, X.acquire, X.store.
  rewrite (fetch_cell _ _ _ _ H). cbv beta iota. rewrite (convert_size r W).
  destruct (serve E' (next s) 0 [Reserve t (List.length xs) (Z.of_nat r)]); [reflexivity|].
  cbn [memory next]. rewrite (assign_cell_bump _ _ _ _ _ H). reflexivity.
Qed.
(* push_back: the storage for the element comes first, then the element, then
   the sequence is replaced. *)
Lemma library_push_back : forall s a g t xs arg d, lookup a (memory s) = Some (Cell g (VVec t xs)) ->
  library MPushBack (RLoc (at_cell a)) [arg] d s =
  match serve E' (next s) 0 [Append t (S (List.length xs))] with
  | Some e => Some (Raised (State (memory s) (S (next s))) e)
  | None =>
      match X.into E' L t arg d (State (memory s) (S (next s))) with
      | Some (Returned s1 x) =>
          match assign true (memory s1) (at_cell a) (VVec t (xs ++ [x])) with
          | Some m1 => Some (Returned (State m1 (next s1)) (RVal VUnit))
          | None => Some Undefined
          end
      | Some (Raised s1 e) => Some (Raised s1 e)
      | Some Undefined => Some Undefined
      | Some Terminated => Some Terminated
      | None => None
      end
  end.
Proof.
  intros s a g t xs arg d H. cbn [X.call_method X.located].
  unfold X.append, X.chain, X.load, X.acquire, X.store, X.ret.
  rewrite (fetch_cell _ _ _ _ H). cbv beta iota.
  destruct (serve E' (next s) 0 [Append t (S (List.length xs))]); [reflexivity|].
  destruct (X.into E' L t arg d (State (memory s) (S (next s)))) as [[s1 x|s1 e| |]|]; try reflexivity.
  destruct (assign true (memory s1) (at_cell a) (VVec t (xs ++ [x]))); reflexivity.
Qed.
(* The element the library takes from an lvalue is a copy, converted where
   the copy returns (NativeCxxMachine.into), and from a prvalue the value
   itself where it is settled. *)
Lemma library_copy : forall s p v w t d, fetch (memory s) p = Some v -> proper v = true ->
  copying v <> CopyMoved -> t <> RSpan ->
  match copy_gives E' (next s) v w with Normal _ => converted L t v w | Thrown _ => True end ->
  X.into E' L t (RLoc p) d s =
  Some (if copy_asks v then
          match serve E' (next s) 0 (copy_needs v) with
          | Some e => Raised (State (memory s) (S (next s))) e
          | None => match copying v with
                    | CopyEmptyBox => Raised (State (memory s) (S (next s))) InvalidBoxFailure
                    | _ => Returned (State (memory s) (S (next s))) w
                    end
          end
        else Returned s w).
Proof.
  intros s p v w t d Fv Pv Cp Ns Cw.
  assert (Into : X.into E' L t (RLoc p) = X.chain (X.obtain E' (RLoc p)) (fun w => X.initialize E' L t w)).
  { destruct t; try reflexivity. contradiction. }
  rewrite Into. unfold X.obtain, X.chain. rewrite (load_proper s p v d Fv Pv). cbv beta iota.
  revert Cw. unfold X.copy, copy_gives, copy_asks.
  destruct (copying v); [destruct (owns_storage v) | | exfalso; apply Cp; reflexivity];
    unfold X.chain, X.acquire, X.ret, X.raise;
    try destruct (serve E' (next s) 0 (copy_needs v)); cbv beta iota; intros Cw;
    try rewrite (machine_initialize_converted L E' t v w _ _ Cw); reflexivity.
Qed.
(* An object that is gone, cannot be read or cannot be copied, or one that
   does not convert once its copy has returned, gives the library no element:
   the operation has no meaning there, as the text has none. *)
Lemma library_copy_wrong : forall s p t d, t <> RSpan ->
  match fetch (memory s) p with
  | None => True
  | Some v => proper v = false \/ copying v = CopyMoved \/
      (ranged t v = false /\ copy_returns E' (next s) v = true /\ coerce L conversion_depth t v = None)
  end ->
  X.into E' L t (RLoc p) d s = Some Undefined.
Proof.
  intros s p t d Ns Bad.
  assert (Into : X.into E' L t (RLoc p) = X.chain (X.obtain E' (RLoc p)) (fun w => X.initialize E' L t w)).
  { destruct t; try reflexivity. contradiction. }
  rewrite Into. unfold X.obtain, X.chain. revert Bad.
  destruct (fetch (memory s) p) as [v|] eqn:Fv; intros Bad.
  2: { unfold X.load. rewrite Fv. reflexivity. }
  destruct (proper v) eqn:Pv.
  2: { unfold X.load. rewrite Fv. destruct v; try discriminate Pv; reflexivity. }
  rewrite (load_proper s p v d Fv Pv). cbv beta iota.
  destruct Bad as [Bad|[Cm|(R & Cr & Co)]]; [discriminate Bad| |].
  - unfold X.copy. rewrite Cm. reflexivity.
  - revert Cr. unfold copy_returns, copy_gives, copy_asks, X.copy.
    destruct (copying v); [destruct (owns_storage v) | | ];
      unfold X.chain, X.acquire, X.ret, X.raise;
      try destruct (serve E' (next s) 0 (copy_needs v)); cbv beta iota; try discriminate; intros _;
      first [reflexivity | (rewrite (machine_initialize_unranged L E' t v R), Co; reflexivity)].
Qed.
Lemma library_value : forall s v t d, settled L t v -> X.into E' L t (RVal v) d s = Some (Returned s v).
Proof.
  intros s v t d Sv.
  assert (Into : X.into E' L t (RVal v) = X.chain (X.obtain E' (RVal v)) (fun w => X.initialize E' L t w)).
  { destruct t; reflexivity. }
  rewrite Into. unfold X.obtain, X.chain, X.ret. rewrite (NativeCxxHeapLogic.initialize_settled E' L t v Sv).
  reflexivity.
Qed.

(* max_size() of the text is never below the platform's max_size. *)
Lemma max_size_frame : forall t, (max_size E t <= max_frame (object_size E t))%Z.
Proof.
  intros t. pose proof (object_positive E t) as Pos. pose proof (max_size_bytes E t) as [_ Mb].
  pose proof (max_size_distance E t) as Md. unfold max_frame. unfold difference_max, size_max, size_bits in *.
  apply Z.min_glb; [lia|]. apply Z.div_le_lower_bound; [lia | nia].
Qed.

(* ------------------------------------------------------------------------ *)
(* What client code is given for the result of a member function of the
   buffer in cell a at generation g, whose header names the storage `data`
   with n live elements. A number or nothing is itself. A reference to a
   slot is the place of that element in the buffer and a span over the
   storage a span over the buffer, when they lie in the storage the header
   names and below its size. Anything else has no meaning for client code. *)
Definition handed (a g : nat) (data : option nat) (n : nat) (r : hrv) : option rv :=
  match r with
  | HVal (VInt k z) => Some (RVal (VInt k z))
  | HVal VUnit => Some (RVal VUnit)
  | HVal (VSpan p f k) =>
      match data, p with
      | Some b', Place b None [] =>
          if Nat.eqb b b' && Nat.leb (f + k) n then Some (RVal (VSpan (Place a (Some g) []) f k)) else None
      (* The span of a buffer without storage is made from a null pointer. *)
      | None, Place O None [PNull] =>
          match f, k with O, O => Some (RVal (VSpan (Place a (Some g) []) 0 0)) | _, _ => None end
      | _, _ => None
      end
  | HLoc (Slot (Place b None [PIdx i])) =>
      match data with
      | Some b' => if Nat.eqb b b' && Nat.ltb i n then Some (RLoc (Place a (Some g) [PIdx i])) else None
      | None => None
      end
  | _ => None
  end.

(* Nothing client code can see has changed. *)
Definition same_seen (h h' : hstore) : Prop := client h' = client h /\ blocks h' = blocks h.
Lemma view_same : forall h h', same_seen h h' -> view h' = view h.
Proof. intros h h' (C & B). unfold NativeUnrBufferMachine.view. rewrite C, B. reflexivity. Qed.
Lemma buffer_at_seen : forall t a g data xs cap h h', same_seen h h' ->
  buffer_at E t a g data xs cap h -> buffer_at E t a g data xs cap h'.
Proof. intros t a g data xs cap h h' (C & B) H. unfold buffer_at in *. rewrite C, B. exact H. Qed.
Lemma others_apart_seen : forall a data h h', same_seen h h' -> others_apart a data h -> others_apart a data h'.
Proof. intros a data h h' (C & B) H. unfold others_apart in *. rewrite C, B. exact H. Qed.
Lemma kept_seen : forall h h', same_seen h h' -> kept h -> kept h'.
Proof.
  intros h h' (C & B) (ND & Bel & Rep & Dis). unfold kept. rewrite C. split; [exact ND|]. split; [exact Bel|].
  split; [|exact Dis]. intros x cl I Ox. destruct (Rep x cl I Ox) as (t & data & xs & cap & H).
  exists t, data, xs, cap. exact (buffer_at_seen t x _ data xs cap h h' (conj C B) H).
Qed.

(* ------------------------------------------------------------------------ *)
(* The member functions that read. *)
Theorem size_agrees : forall t a g data xs cap h, owned a = true -> buffer_at E t a g data xs cap h ->
  does (member_call F 89 true false false (at_cell a) []) h (fun ns h' res =>
    h' = h /\ res = Normal (HVal (VSize (List.length xs))) /\
    handed a g data (List.length xs) (HVal (VSize (List.length xs))) = Some (RVal (VSize (List.length xs))) /\
    forall d, library MSize (RLoc (at_cell a)) [] d (view h) =
              Some (Returned (view h') (RVal (VSize (List.length xs))))).
Proof.
  intros t a g data xs cap [[M c] A B op q] Own H.
  eapply bwp_mono; [exact (size_contract E t a g data xs cap M c A B op q H)|].
  intros ns h' res (_ & -> & ->). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros d. exact (library_size _ a g t xs d (view_buffer t a g data xs cap _ Own H)).
Qed.

(* operator[]: within the size, the reference is handed over as the place of
   the element; past the end the text throws where the library operation is
   undefined. *)
Theorem index_agrees : forall t a g data xs cap i h, owned a = true -> buffer_at E t a g data xs cap h -> word i ->
  does (member_call F 93 true false false (at_cell a) [HVal (VSize i)]) h (fun ns h' res =>
    same_seen h h' /\
    if i <? List.length xs then
      exists r, res = Normal r /\ handed a g data (List.length xs) r = Some (RLoc (Place a (Some g) [PIdx i])) /\
        forall d, X.subscript (RLoc (at_cell a)) (VSize i) d (view h) =
                  Some (Returned (view h') (RLoc (Place a (Some g) [PIdx i])))
    else
      res = Thrown OtherException /\
      forall d, X.subscript (RLoc (at_cell a)) (VSize i) d (view h) = Some Undefined).
Proof.
  intros t a g data xs cap i [[M c] [A n] [B m] op q] Own H W.
  eapply bwp_mono; [exact (index_contract E t a g data xs cap i M c A n B m op q H W)|].
  intros ns h' res (_ & -> & Out).
  assert (Same : same_seen (HStore (State M c) (State A n) (State B m) op q)
                   (HStore (State M c) (State A (S n)) (State B m) op q)) by (split; reflexivity).
  split; [exact Same|]. rewrite (view_same _ _ Same).
  pose proof (view_buffer t a g data xs cap _ Own H) as V.
  destruct Out as [(Lt & b & -> & ->)|(Ge & ->)].
  - rewrite (proj2 (Nat.ltb_lt _ _) Lt). eexists. split; [reflexivity|]. split.
    + unfold handed, slot. rewrite Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) Lt). reflexivity.
    + intros d. rewrite (library_subscript _ a g t xs i d V), (proj2 (Nat.ltb_lt _ _) Lt). reflexivity.
  - rewrite (proj2 (Nat.ltb_ge _ _) Ge). split; [reflexivity|].
    intros d. rewrite (library_subscript _ a g t xs i d V), (proj2 (Nat.ltb_ge _ _) Ge). reflexivity.
Qed.

(* operator std::span<const T>(): the span over the storage is handed over
   as the span over the buffer the library conversion gives. *)
Theorem span_agrees : forall t a g data xs cap h, owned a = true -> buffer_at E t a g data xs cap h ->
  does (member_call F 92 true false false (at_cell a) []) h (fun ns h' res =>
    h' = h /\ exists r, res = Normal r /\
      handed a g data (List.length xs) r = Some (RVal (VSpan (Place a (Some g) []) 0 (List.length xs))) /\
      forall d, X.into E' L RSpan (RLoc (at_cell a)) d (view h) =
                Some (Returned (view h') (VSpan (Place a (Some g) []) 0 (List.length xs)))).
Proof.
  intros t a g data xs cap [[M c] A [B m] op q] Own H.
  eapply bwp_mono; [exact (span_contract E t a g data xs cap M c A B m op q H)|].
  intros ns h' res (_ & -> & ->). split; [reflexivity|]. eexists. split; [reflexivity|]. split.
  - destruct H as (_ & Le & _ & _ & Hd). destruct data as [b|].
    + unfold handed, at_cell. rewrite Nat.eqb_refl. cbn [Nat.add].
      rewrite (proj2 (Nat.leb_le _ _) (Nat.le_refl _)). reflexivity.
    + subst cap. destruct xs; [reflexivity | cbn [List.length] in Le; lia].
  - intros d. exact (library_span _ a g t xs d (view_buffer t a g data xs cap _ Own H)).
Qed.

(* ------------------------------------------------------------------------ *)
(* The member functions that change the buffer without asking for storage. *)
Theorem pop_back_agrees : forall t a g data xs cap h, kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  does (member_call F 98 true false true (at_cell a) []) h (fun ns h' res =>
    match xs with
    | [] => h' = h /\ res = Thrown OtherException /\
        forall d, library MPopBack (RLoc (at_cell a)) [] d (view h) = Some Undefined
    | _ :: _ => res = Normal (HVal VUnit) /\ buffer_at E t a (S g) data (removelast xs) cap h' /\
        kept h' /\
        forall d, library MPopBack (RLoc (at_cell a)) [] d (view h) = Some (Returned (view h') (RVal VUnit))
    end).
Proof.
  intros t a g data xs cap [[M c] A [B m] op q] K Own H. pose proof (kept_apart _ _ _ _ _ _ _ K Own H) as Ap.
  pose proof (kept_within _ _ _ _ _ _ _ K Own H) as Within.
  eapply bwp_mono; [exact (pop_back_contract E t a g data xs cap M c A B m op q H)|].
  intros ns h' res (Empty & Full). pose proof (view_buffer t a g data xs cap _ Own H) as V.
  destruct xs as [|x xs].
  - destruct (Empty eq_refl) as (_ & -> & ->). split; [reflexivity|]. split; [reflexivity|].
    intros d. exact (library_pop_back_empty _ a g t d V).
  - destruct (Full ltac:(discriminate)) as (b & -> & -> & _ & -> & H').
    split; [reflexivity|]. split; [exact H'|].
    assert (Keep : forall b', Some b' <> Some b -> b' < m ->
              lookup b' (put b (slots t (removelast (x :: xs)) cap) B) = lookup b' B).
    { intros b' Nb _. apply lookup_put_other. intros ->. apply Nb. reflexivity. }
    split.
    + eapply kept_renewed; [exact K | exact Own | exact H | eexists _, _, _; split; [exact H' | exact Within] | exact Keep
                           | apply Nat.le_refl | apply Nat.le_refl | intros b' Eq; left; exact Eq].
    + intros d. rewrite (library_pop_back _ a g t x xs d V).
      rewrite (view_renewed a (Some b) (S g) _ (VVec t (removelast (x :: xs))) M c c A A B m _ m op q op q
                 Own Ap Keep); [reflexivity|].
      destruct H' as (_ & Le' & _ & _ & Hd'). exact (view_represented _ t (Some b) _ cap (proj2 Hd') Le').
Qed.

Theorem clear_agrees : forall t a g data xs cap h, kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  does (member_call F 99 true false true (at_cell a) []) h (fun ns h' res =>
    res = Normal (HVal VUnit) /\ buffer_at E t a (S g) data [] cap h' /\ kept h' /\
    forall d, library MClear (RLoc (at_cell a)) [] d (view h) = Some (Returned (view h') (RVal VUnit))).
Proof.
  intros t a g data xs cap [[M c] A [B m] op q] K Own H. pose proof (kept_apart _ _ _ _ _ _ _ K Own H) as Ap.
  pose proof (kept_within _ _ _ _ _ _ _ K Own H) as Within.
  eapply bwp_mono; [exact (clear_contract E t a g data xs cap M c A B m op q H)|].
  intros ns h' res (-> & _ & -> & H'). pose proof (view_buffer t a g data xs cap _ Own H) as V.
  split; [reflexivity|]. split; [exact H'|].
  assert (Keep : forall b', Some b' <> data -> b' < m ->
            lookup b' (match data with Some b => put b (slots t [] cap) B | None => B end) = lookup b' B).
  { intros b' Nb _. destruct data as [b|]; [|reflexivity]. apply lookup_put_other. intros ->. apply Nb. reflexivity. }
  split.
  - eapply kept_renewed; [exact K | exact Own | exact H | eexists _, _, _; split; [exact H' | exact Within] | exact Keep
                         | apply Nat.le_refl | apply Nat.le_refl | intros b' Eq; left; exact Eq].
  - intros d. rewrite (library_clear _ a g t xs d V).
    rewrite (view_renewed a data (S g) _ (VVec t []) M c c A A B m _ m op q op q Own Ap Keep); [reflexivity|].
    destruct H' as (_ & Le' & _ & _ & Hd').
    apply (view_represented _ t data [] cap); [|exact Le']. destruct data as [b|]; [exact (proj2 Hd') | exact Hd'].
Qed.

(* The destructor: the other cells show what they showed. The host ends the
   cell of the buffer after it. *)
Theorem destructor_agrees : forall t a g data xs cap h, kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  does (member_call F 88 false false false (at_cell a) []) h (fun ns h' res =>
    res = Normal (HVal VUnit) /\ next (view h') = next (view h) /\
    forall x, x <> a -> lookup x (memory (view h')) = lookup x (memory (view h))).
Proof.
  intros t a g data xs cap [[M c] A [B m] op q] K Own H.
  destruct (kept_apart _ _ _ _ _ _ _ K Own H) as (ND & Apart).
  eapply bwp_mono; [exact (destructor_contract E t a g data xs cap M c A B m op q H)|].
  intros ns h' res (_ & -> & ->). split; [reflexivity|]. split; [reflexivity|].
  intros x Nx. rewrite !view_cells. cbn [client blocks memory next]. rewrite !lookup_cells.
  rewrite (lookup_put_other a x _ M Nx). destruct (lookup x M) as [cl|] eqn:Lx; [|reflexivity].
  cbn [option_map]. f_equal.
  apply (Apart x cl (lookup_in _ _ _ Lx) Nx). intros b' Nb _.
  destruct data as [b|]; [|reflexivity]. apply lookup_drop_other. intros ->. apply Nb. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* reserve. The library operation asks at the client clock of the call, as
   the text does, and both tick it once whether storage is needed or not. An
   exception leaves the buffer, its capacity and its generation as they
   were. Compared for a count within the capacity or up to max_size E t. *)
Theorem reserve_agrees : forall t a g data xs cap r h,
  kept h -> owned a = true -> buffer_at E t a g data xs cap h -> word r ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  (r <= cap \/ (Z.of_nat r <= max_size E t)%Z) ->
  does (member_call F 95 true true true (at_cell a) [HVal (VSize r)]) h (fun ns h' res =>
    match res with
    | Normal r0 =>
        r0 = HVal VUnit /\
        buffer_at E t a (S g) (if r <=? cap then data else Some (next (blocks h))) xs
          (if r <=? cap then cap else r) h' /\
        kept h' /\
        forall d, library MReserve (RLoc (at_cell a)) [RVal (VSize r)] d (view h) =
                  Some (Returned (view h') (RVal VUnit))
    | Thrown e =>
        buffer_at E t a g data xs cap h' /\ kept h' /\ memory (view h') = memory (view h) /\
        forall d, library MReserve (RLoc (at_cell a)) [RVal (VSize r)] d (view h) = Some (Raised (view h') e)
    end).
Proof.
  intros t a g data xs cap r [[M c] [A n] [B m] op q] K Own H W Ans Mx. cbn [client next] in Ans.
  pose proof (kept_apart _ _ _ _ _ _ _ K Own H) as Ap.
  pose proof (kept_within _ _ _ _ _ _ _ K Own H) as Within.
  pose proof H as (Hc & Le & Fit & Hs & Hd). cbn [client blocks memory next] in Hc, Hd.
  pose proof (view_buffer t a g data xs cap _ Own H) as V.
  eapply bwp_mono; [exact (reserve_contract E t a g data xs cap r M c A n B m op q H W)|].
  intros ns h' res. cbv zeta. cbn [blocks next].
  destruct (Nat.leb_spec r cap) as [Lr|Lr].
  - intros (-> & _ & -> & H'). split; [reflexivity|]. split; [exact H'|].
    assert (Keep : forall b', Some b' <> data -> b' < m -> lookup b' B = lookup b' B) by (intros; reflexivity).
    split.
    + eapply kept_renewed; [exact K | exact Own | exact H | eexists _, _, _; split; [exact H' | exact Within] | exact Keep
                           | apply Nat.le_succ_diag_r | apply Nat.le_refl | intros b' Eq; left; exact Eq].
    + intros d. rewrite (library_reserve _ a g t xs r d V W).
      change (next (view (HStore (State M c) (State A n) (State B m) op q))) with c.
      rewrite (reserve_room_alike E E' c 0 t (List.length xs) cap r Ans Le Lr Fit).
      rewrite (view_renewed a data (S g) _ (VVec t xs) M c (S c) (State A n) _ B m B m op q c 0 Own Ap Keep);
        [reflexivity|].
      apply view_represented; [|exact Le]. destruct data as [b|]; [exact (proj2 Hd) | exact Hd].
  - destruct (Z.ltb_spec (max_frame (object_size E t)) (Z.of_nat r)) as [Big|Fits].
    + exfalso. pose proof (max_size_frame t). destruct Mx as [Mx|Mx]; lia.
    + assert (Mr : (Z.of_nat r <= max_size E t)%Z) by (destruct Mx as [Mx|Mx]; [lia | exact Mx]).
      pose proof (reserve_asks_alike E E' c 0 t (List.length xs) cap r Ans Le Lr Fit Mr) as Alike.
      destruct (serve E c 0 [Slots t (object_size E t) (Z.of_nat r)]) as [e|] eqn:Sv.
      * intros (-> & _ & -> & H'). split; [exact H'|].
        split; [eapply kept_later; [exact K | apply Nat.le_succ_diag_r | apply Nat.le_refl]|]. split; [reflexivity|].
        intros d. rewrite (library_reserve _ a g t xs r d V W).
        change (next (view (HStore (State M c) (State A n) (State B m) op q))) with c.
        rewrite Alike. reflexivity.
      * intros (-> & _ & -> & H'). split; [reflexivity|]. split; [exact H'|].
        assert (Keep : forall b', Some b' <> data -> b' < m ->
                  lookup b' ((m, Cell 0 (slots t xs r)) :: match data with Some b => drop b B | None => B end)
                  = lookup b' B).
        { intros b' Nb Lt. rewrite lookup_cons_ne by lia. destruct data as [b|]; [|reflexivity].
          apply lookup_drop_other. intros ->. apply Nb. reflexivity. }
        split.
        -- (* The storage was granted, so it holds fewer than max_size
              elements: the one use of the premise on the platform. *)
           pose proof (NativeCxxAddressSpace.granted_below E Space t c 0 r Sv) as Granted.
           eapply kept_renewed; [exact K | exact Own | exact H
                                | eexists _, _, _; split; [exact H' | right; exact Granted] | exact Keep
                                | apply Nat.le_succ_diag_r | apply Nat.le_succ_diag_r |].
           intros b' Eq. injection Eq as <-. right. apply Nat.le_refl.
        -- intros d. rewrite (library_reserve _ a g t xs r d V W).
           change (next (view (HStore (State M c) (State A n) (State B m) op q))) with c.
           rewrite Alike.
           rewrite (view_renewed a data (S g) _ (VVec t xs) M c (S c) (State A n) _ B m _ (S m) op q c 1
                      Own Ap Keep); [reflexivity|].
           destruct H' as (_ & Le' & _ & _ & Hd'). exact (view_represented _ t (Some m) xs r (proj2 Hd') Le').
Qed.

(* reserve(k) for a count of any integer type. C++ converts the argument to
   std::size_t where the call is made, so the member function is entered
   with the converted count, and that is what the host hands it. The
   library operation reads its argument and converts it the same way
   (NativeCxxMachine.call_method), so on the argument as source_host has it
   the operation ends as on the converted count. An argument that is no
   integer is not covered: the library operation is undefined there. *)
Definition count_of (z : Z) : nat := Z.to_nat (convert (KU 64) z).
Lemma convert_word : forall z, (0 <= convert (KU 64) z < 2 ^ 64)%Z.
Proof.
  intros z. unfold convert, in_kind, modular. destruct ((0 <=? z) && (z <? 2 ^ 64))%Z eqn:In.
  - apply andb_prop in In as (Lo & Hi). apply Z.leb_le in Lo. apply Z.ltb_lt in Hi. lia.
  - apply Z.mod_pos_bound. reflexivity.
Qed.
Lemma count_word : forall z, word (count_of z).
Proof. intros z. pose proof (convert_word z). unfold word, count_of. rewrite Z2Nat.id by lia. lia. Qed.
(* The count of an argument that is a std::size_t already is that value. *)
Lemma count_size : forall r, word r -> count_of (Z.of_nat r) = r.
Proof. intros r W. unfold count_of. rewrite (convert_size r W). apply Nat2Z.id. Qed.
Lemma chain_returned : forall A B (m : X.exec A) (f : A -> X.exec B) d s t x,
  m d s = Some (Returned t x) -> X.chain m f d s = f x d t.
Proof. intros A B m f d s t x H. unfold X.chain. rewrite H. reflexivity. Qed.
Lemma library_reserve_count : forall s obj arg l z d,
  X.read arg d s = Some (Returned s (VInt l z)) ->
  library MReserve obj [arg] d s = library MReserve obj [RVal (VSize (count_of z))] d s.
Proof.
  intros s obj arg l z d R. pose proof (convert_word z) as W. cbn [X.call_method].
  rewrite (chain_returned _ _ (X.read arg) _ d s s (VInt l z) R).
  rewrite (chain_returned _ _ (X.read (RVal (VSize (count_of z)))) _ d s s (VSize (count_of z)) eq_refl).
  unfold VSize, count_of. cbv beta iota. rewrite Z2Nat.id by lia.
  rewrite (convert_in_kind (KU 64) (convert (KU 64) z)) by (apply in_range; cbn [lowest highest]; lia).
  reflexivity.
Qed.
(* An argument is read as an integer where it is one, or names a place that
   holds one. *)
Lemma read_value : forall v d s, X.read (RVal v) d s = Some (Returned s v).
Proof. reflexivity. Qed.
Lemma read_place : forall p v d s, fetch (memory s) p = Some v -> proper v = true ->
  X.read (RLoc p) d s = Some (Returned s v) /\ X.read (RMove p) d s = Some (Returned s v).
Proof. intros p v d s Fv Pv. split; exact (load_proper s p v d Fv Pv). Qed.
Theorem reserve_count_agrees : forall t a g data xs cap arg l z h,
  kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  (forall d, X.read arg d (view h) = Some (Returned (view h) (VInt l z))) ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  (count_of z <= cap \/ (Z.of_nat (count_of z) <= max_size E t)%Z) ->
  does (member_call F 95 true true true (at_cell a) [HVal (VSize (count_of z))]) h (fun ns h' res =>
    match res with
    | Normal r0 =>
        r0 = HVal VUnit /\
        buffer_at E t a (S g) (if count_of z <=? cap then data else Some (next (blocks h))) xs
          (if count_of z <=? cap then cap else count_of z) h' /\
        kept h' /\
        forall d, library MReserve (RLoc (at_cell a)) [arg] d (view h) = Some (Returned (view h') (RVal VUnit))
    | Thrown e =>
        buffer_at E t a g data xs cap h' /\ kept h' /\ memory (view h') = memory (view h) /\
        forall d, library MReserve (RLoc (at_cell a)) [arg] d (view h) = Some (Raised (view h') e)
    end).
Proof.
  intros t a g data xs cap arg l z h K Own H R Ans Mx.
  eapply bwp_mono; [exact (reserve_agrees t a g data xs cap (count_of z) h K Own H (count_word z) Ans Mx)|].
  intros ns h' [r0|e].
  - intros (Er & H' & K' & Lib). split; [exact Er|]. split; [exact H'|]. split; [exact K'|].
    intros d. rewrite (library_reserve_count _ _ arg l z d (R d)). exact (Lib d).
  - intros (H' & K' & Mem & Lib). split; [exact H'|]. split; [exact K'|]. split; [exact Mem|].
    intros d. rewrite (library_reserve_count _ _ arg l z d (R d)). exact (Lib d).
Qed.

(* ------------------------------------------------------------------------ *)
(* push_back. After a return the buffer holds the element v at its end, at
   the next generation, and the library operation on what client code saw
   gives what client code sees now. After an exception the buffer, its
   capacity and its generation are as they were and the library operation
   throws the same exception at the same clock. *)
Definition pushed_agrees (t : rty) (a g : nat) (data : option nat) (xs : list value) (cap : nat) (v : value)
    (arg : rv) (h : hstore) (ns : list note) (h' : hstore) (res : ending hrv) : Prop :=
  match res with
  | Normal r0 =>
      r0 = HVal VUnit /\
      (exists data' cap', buffer_at E t a (S g) data' (xs ++ [v]) cap' h' /\ kept h') /\
      forall d, library MPushBack (RLoc (at_cell a)) [arg] d (view h) = Some (Returned (view h') (RVal VUnit))
  | Thrown e =>
      buffer_at E t a g data xs cap h' /\ kept h' /\ memory (view h') = memory (view h) /\
      forall d, library MPushBack (RLoc (at_cell a)) [arg] d (view h) = Some (Raised (view h') e)
  end.

(* What NativeUnrBufferContracts.pushed_back says of the text is this, when
   the library takes its element from `arg` as the text took it: rw, at the
   clock c'. With room no storage is asked for. Without, the count asked for
   is within max_size E t, because the capacity is below it (kept_push_fits),
   so the library and the text refuse alike. *)
Lemma pushed_back_agrees : forall t a g data xs cap v arg M c A n B m op q ns c' rw ms h' res,
  kept (HStore (State M c) (State A n) (State B m) op q) -> owned a = true ->
  buffer_at E t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) ->
  answers_as E E' c t (cap - List.length xs) ->
  match rw with Normal x => x = v | Thrown _ => True end ->
  (serve E' c 0 [Append t (S (List.length xs))] = None ->
   forall d, X.into E' L t arg d
       (State (memory (view (HStore (State M c) (State A n) (State B m) op q))) (S c)) =
     Some match rw with
          | Normal x => Returned (State (memory (view (HStore (State M c) (State A n) (State B m) op q))) c') x
          | Thrown e => Raised (State (memory (view (HStore (State M c) (State A n) (State B m) op q))) c') e
          end) ->
  c <= c' ->
  pushed_back E t a g data xs cap M c A B m ns c' rw ms h' res ->
  pushed_agrees t a g data xs cap v arg (HStore (State M c) (State A n) (State B m) op q) ms h' res.
Proof.
  intros t a g data xs cap v arg M c A n B m op q ns c' rw ms h' res K Own H Ans Elem Into Lc.
  pose proof (kept_apart _ _ _ _ _ _ _ K Own H) as Ap.
  pose proof (kept_within _ _ _ _ _ _ _ K Own H) as Within.
  pose proof (kept_push_fits _ _ _ _ _ _ _ K Own H) as Mx.
  set (h := HStore (State M c) (State A n) (State B m) op q) in *.
  pose proof H as (Hc & Le & Fit & Hs & Hd).
  pose proof (view_buffer t a g data xs cap h Own H) as V.
  assert (Lib : forall d, library MPushBack (RLoc (at_cell a)) [arg] d (view h) =
     match serve E' c 0 [Append t (S (List.length xs))] with
     | Some e => Some (Raised (State (memory (view h)) (S c)) e)
     | None =>
         match rw with
         | Normal x =>
             Some (Returned (State (update a (Cell (S g) (VVec t (xs ++ [x]))) (memory (view h))) c') (RVal VUnit))
         | Thrown e => Some (Raised (State (memory (view h)) c') e)
         end
     end).
  { intros d. rewrite (library_push_back (view h) a g t xs arg d V).
    change (next (view h)) with c. destruct (serve E' c 0 [Append t (S (List.length xs))]) eqn:Sa; [reflexivity|].
    rewrite (Into eq_refl d). destruct rw as [x|e]; [|reflexivity].
    cbn [memory next]. rewrite (assign_cell_bump _ _ _ _ _ V). reflexivity. }
  unfold pushed_back, pushed_agrees. cbv zeta. intros (n' & P). revert P.
  destruct (Nat.ltb_spec (List.length xs) cap) as [Room|Full].
  - rewrite (append_room_alike E E' c 0 t (List.length xs) cap Ans Room Fit) in Lib. destruct rw as [x|e].
    + intros (-> & b & -> & _ & -> & H'). subst x. split; [reflexivity|].
      assert (Keep : forall b', Some b' <> Some b -> b' < m ->
                lookup b' (put b (slots t (xs ++ [v]) cap) B) = lookup b' B).
      { intros b' Nb _. apply lookup_put_other. intros ->. apply Nb. reflexivity. }
      split.
      * exists (Some b), cap. split; [exact H'|].
        eapply kept_renewed; [exact K | exact Own | exact H | eexists _, _, _; split; [exact H' | exact Within] | exact Keep
                             | exact Lc | apply Nat.le_refl | intros b' Eq; left; exact Eq].
      * intros d. rewrite (Lib d).
        rewrite (view_renewed a (Some b) (S g) _ (VVec t (xs ++ [v])) M c c' (State A n) _ B m _ m op q c 0
                   Own Ap Keep); [reflexivity|].
        destruct H' as (_ & Le' & _ & _ & Hd').
        replace (header F t (Some b) (S (List.length xs)) cap)
          with (header F t (Some b) (List.length (xs ++ [v])) cap) by (rewrite last_length; reflexivity).
        exact (view_represented _ t (Some b) (xs ++ [v]) cap (proj2 Hd') Le').
    + intros (-> & _ & -> & H'). split; [exact H'|].
      split; [eapply kept_later; [exact K | exact Lc | apply Nat.le_refl]|]. split; [reflexivity|].
      intros d. rewrite (Lib d). reflexivity.
  - assert (Mr : (Z.of_nat (S (List.length xs)) <= max_size E t)%Z) by (destruct Mx as [Mx|Mx]; [lia | exact Mx]).
    destruct (Z.eqb_spec (Z.of_nat (List.length xs)) (max_frame (object_size E t))) as [Last|More].
    + exfalso. pose proof (max_size_frame t). lia.
    + assert (Ans0 : answers_as E E' c t 0) by (replace 0 with (cap - List.length xs) by lia; exact Ans).
      rewrite (append_asks_alike E E' c 0 t (List.length xs) Ans0 Mr) in Lib.
      destruct (serve E c 0 [Slots t (object_size E t) (Z.of_nat (S (List.length xs)))]) as [e|] eqn:Sv.
      * intros (-> & _ & -> & H'). split; [exact H'|].
        split; [eapply kept_later; [exact K | apply Nat.le_succ_diag_r | apply Nat.le_refl]|]. split; [reflexivity|].
        intros d. rewrite (Lib d). reflexivity.
      * destruct rw as [x|e].
        -- intros (-> & _ & -> & H'). subst x. split; [reflexivity|].
           assert (Keep : forall b', Some b' <> data -> b' < m ->
                     lookup b' ((m, Cell 0 (slots t (xs ++ [v]) (S (List.length xs)))) ::
                                match data with Some b => drop b B | None => B end) = lookup b' B).
           { intros b' Nb Lt. rewrite lookup_cons_ne by lia. destruct data as [b|]; [|reflexivity].
             apply lookup_drop_other. intros ->. apply Nb. reflexivity. }
           split.
           ++ exists (Some m), (S (List.length xs)). split; [exact H'|].
              (* Granted storage holds fewer than max_size elements. *)
              pose proof (NativeCxxAddressSpace.granted_below E Space t c 0 (S (List.length xs)) Sv) as Granted.
              eapply kept_renewed; [exact K | exact Own | exact H
                                   | eexists _, _, _; split; [exact H' | right; exact Granted] | exact Keep
                                   | exact Lc | apply Nat.le_succ_diag_r |].
              intros b' Eq. injection Eq as <-. right. apply Nat.le_refl.
           ++ intros d. rewrite (Lib d).
              rewrite (view_renewed a data (S g) _ (VVec t (xs ++ [v])) M c c' (State A n) _ B m _ (S m) op q c 1
                         Own Ap Keep); [reflexivity|].
              destruct H' as (_ & Le' & _ & _ & Hd').
              replace (header F t (Some m) (S (List.length xs)) (S (List.length xs)))
                with (header F t (Some m) (List.length (xs ++ [v])) (S (List.length xs)))
                by (rewrite last_length; reflexivity).
              exact (view_represented _ t (Some m) (xs ++ [v]) (S (List.length xs)) (proj2 Hd') Le').
        -- intros (-> & _ & -> & H'). split; [exact H'|].
           split; [eapply kept_later; [exact K | exact Lc | apply Nat.le_succ_diag_r]|]. split; [reflexivity|].
           intros d. rewrite (Lib d). reflexivity.
Qed.

(* The library asks as the text does: with room, or where its request for one
   more element is granted, append makes the element, and the other way
   round. *)
Lemma library_asks_made : forall t xs cap c,
  answers_as E E' c t (cap - List.length xs) ->
  (List.length xs < cap \/ (Z.of_nat (S (List.length xs)) <= max_size E t)%Z) ->
  serve E' c 0 [Append t (S (List.length xs))] = None -> makes E t xs cap c 0 = true.
Proof.
  intros t xs cap c Ans Mx Sa.
  destruct (Nat.ltb_spec (List.length xs) cap) as [Room|Full]; [exact (makes_room E t xs cap c 0 Room)|].
  assert (Mr : (Z.of_nat (S (List.length xs)) <= max_size E t)%Z) by (destruct Mx as [Mx|Mx]; [lia | exact Mx]).
  assert (Ans0 : answers_as E E' c t 0) by (replace 0 with (cap - List.length xs) by lia; exact Ans).
  rewrite (append_asks_alike E E' c 0 t (List.length xs) Ans0 Mr) in Sa.
  apply makes_granted; [|exact Sa]. pose proof (max_size_frame t). lia.
Qed.
Lemma made_library_asks : forall t xs cap c,
  answers_as E E' c t (cap - List.length xs) -> (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  (List.length xs < cap \/ (Z.of_nat (S (List.length xs)) <= max_size E t)%Z) ->
  makes E t xs cap c 0 = true -> serve E' c 0 [Append t (S (List.length xs))] = None.
Proof.
  intros t xs cap c Ans Fit Mx Mk. destruct (Nat.ltb_spec (List.length xs) cap) as [Room|Full].
  - exact (append_room_alike E E' c 0 t (List.length xs) cap Ans Room Fit).
  - assert (Mr : (Z.of_nat (S (List.length xs)) <= max_size E t)%Z) by (destruct Mx as [Mx|Mx]; [lia | exact Mx]).
    assert (Ans0 : answers_as E E' c t 0) by (replace 0 with (cap - List.length xs) by lia; exact Ans).
    rewrite (append_asks_alike E E' c 0 t (List.length xs) Ans0 Mr).
    revert Mk. unfold makes. rewrite (proj2 (Nat.ltb_ge _ _) Full). cbn [orb].
    destruct (serve E c 0 [Slots t (object_size E t) (Z.of_nat (S (List.length xs)))]); [|reflexivity].
    rewrite andb_false_r. discriminate.
Qed.

(* push_back(const T&). The library reads the argument at its place p and
   finds the value v the text finds at its spot l; it copies it at the clock
   after the operation's own, where E' answers as E does, and converts what
   the copy returns to the element w. The object is looked at only where the
   element is made (NativeUnrBufferContracts.makes): where the request is
   refused, nothing is asked of it. *)
Theorem push_back_copy_agrees : forall t a g data xs cap l p v w h,
  kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  (makes E t xs cap (next (client h)) 0 = true ->
     spot_fetch h l = Some v /\ old_spot (next (autos h)) (next (blocks h)) l /\ proper v = true /\
     copying v <> CopyMoved /\ t <> RSpan /\ fetch (memory (view h)) p = Some v /\
     match copy_gives E (S (next (client h))) v w with Normal _ => converted L t v w | Thrown _ => True end) ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  (forall ds, serve E' (S (next (client h))) 0 ds = serve E (S (next (client h))) 0 ds) ->
  does (member_call F 96 true true true (at_cell a) [HLoc l]) h (pushed_agrees t a g data xs cap w (RLoc p) h).
Proof.
  intros t a g data xs cap l p v w [[M c] [A n] [B m] op q] K Own H Src Ans Same.
  pose proof (kept_push_fits _ t a g data xs cap K Own H) as Mx.
  cbn [client autos blocks next] in Src, Ans, Same.
  eapply bwp_mono.
  { apply (push_back_copy_contract E t a g data xs cap l v w M c A n B m op q H). intros Mk.
    destruct (Src Mk) as (Fl & Old & Pv & Cp & Ns & _ & Cw).
    exact (conj Fl (conj Old (conj Pv (conj Cp (conj Ns Cw))))). }
  intros ms h' res P.
  eapply (pushed_back_agrees t a g data xs cap w (RLoc p) M c A n B m op q _ _ (copy_gives E (S c) v w));
    [exact K | exact Own | exact H | exact Ans | | | | exact P].
  - unfold copy_gives. destruct (copy_asks v); [|reflexivity].
    destruct (serve E (S c) 0 (copy_needs v)); [exact I|]. destruct (copying v); [reflexivity | exact I | reflexivity].
  - intros Sa d. destruct (Src (library_asks_made t xs cap c Ans Mx Sa)) as (Fl & Old & Pv & Cp & Ns & Fp & Cw).
    rewrite (library_copy (State (memory (view (HStore (State M c) (State A n) (State B m) op q))) (S c))
               p v w t d Fp Pv Cp Ns).
    + cbn [next memory]. rewrite (Same (copy_needs v)).
      unfold copy_gives, copy_clock. destruct (copy_asks v); [|reflexivity].
      destruct (serve E (S c) 0 (copy_needs v)); [reflexivity|]. destruct (copying v); reflexivity.
    + cbn [next]. revert Cw. unfold copy_gives. rewrite (Same (copy_needs v)). exact (fun x => x).
  - unfold copy_clock. destruct (copy_asks v); lia.
Qed.
(* Where append makes the element and the object at p gives none, the library
   operation has no meaning: on the library machine the call is a fault, as
   the text is on the host. *)
Theorem push_back_copy_wrong : forall t a g data xs cap p h,
  kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  (forall ds, serve E' (S (next (client h))) 0 ds = serve E (S (next (client h))) 0 ds) ->
  makes E t xs cap (next (client h)) 0 = true -> t <> RSpan ->
  match fetch (memory (view h)) p with
  | None => True
  | Some v => proper v = false \/ copying v = CopyMoved \/
      (ranged t v = false /\ copy_returns E (S (next (client h))) v = true /\
       coerce L conversion_depth t v = None)
  end ->
  forall d, library MPushBack (RLoc (at_cell a)) [RLoc p] d (view h) = Some Undefined.
Proof.
  intros t a g data xs cap p h K Own H Ans Same Mk Ns Bad d.
  pose proof (kept_push_fits h t a g data xs cap K Own H) as Mx.
  pose proof H as (Hc & Le & Fit & Hs & Hd).
  pose proof (view_buffer t a g data xs cap h Own H) as V.
  rewrite (library_push_back (view h) a g t xs (RLoc p) d V).
  change (next (view h)) with (next (client h)).
  rewrite (made_library_asks t xs cap (next (client h)) Ans Fit Mx Mk).
  rewrite (library_copy_wrong (State (memory (view h)) (S (next (client h)))) p t d Ns); [reflexivity|].
  revert Bad. cbn [memory next]. destruct (fetch (memory (view h)) p) as [v|]; intros Bad; [|exact I].
  destruct Bad as [B|[B|(R & Cr & Co)]]; [left; exact B | right; left; exact B | right; right].
  split; [exact R|]. split; [|exact Co]. revert Cr. unfold copy_returns, copy_gives.
  rewrite (Same (copy_needs v)). exact (fun x => x).
Qed.

(* push_back(T&&) of a prvalue: the element is the value itself. *)
Theorem push_back_move_agrees : forall t a g data xs cap v h,
  kept h -> owned a = true -> buffer_at E t a g data xs cap h -> settled L t v ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  does (member_call F 97 true true true (at_cell a) [HVal v]) h (pushed_agrees t a g data xs cap v (RVal v) h).
Proof.
  intros t a g data xs cap v [[M c] [A n] [B m] op q] K Own H Sv Ans. cbn [client next] in Ans.
  eapply bwp_mono; [exact (push_back_move_contract E t a g data xs cap v M c A n B m op q H Sv)|].
  intros ms h' res P.
  eapply (pushed_back_agrees t a g data xs cap v (RVal v) M c A n B m op q _ _ (Normal v));
    [exact K | exact Own | exact H | exact Ans | reflexivity | | | exact P].
  - intros _ d. exact (library_value _ v t d Sv).
  - lia.
Qed.

End Agreement.
