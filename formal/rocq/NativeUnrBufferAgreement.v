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
   - push_back without room and reserve beyond the capacity are compared
     only for a count up to max_size E t. Above it the library refuses by
     max_size and the text by its own max_size() or by the bytes of the
     request (trust row frame-length; NativeUnrBufferContracts, header).
   - push_back(const T&) is compared when the library reads at the place of
     its argument the value the text reads at its spot. The host shows that
     where it resolves the place (NativeUnrBufferMachine.resolve).
   - `others_apart`, below.
   Where the library operation is undefined (pop_back on an empty buffer,
   operator[] past the end) the text throws InvalidFrameAccess. Both are
   stated; nothing is owed to an undefined run of source_host.

   `others_apart` is the invariant that makes the view of the whole store
   follow from the view of one cell: what the other cells of client code
   show does not depend on this buffer's storage nor on storage that is not
   handed out yet, and the cells of client code have distinct names. It
   holds where the other cells hold values without a buffer in them or
   buffers with storage of their own (others_apart_intro), and every theorem
   about a member function that changes the store gives it back.

   Without it the statements are false: were the storage of this buffer also
   named by the header in another cell, a clear here would change what
   client code sees there, and the library operation changes one cell only.

   A result that points into the storage is not a value of client code.
   `handed` is what client code is given for it: the place of the element in
   the buffer, or a span over the buffer, and only when the result lies in
   the storage the header names and below its size. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelFrameBuffer NativeUnrTarget NativeUnrBufferMachine NativeUnrBufferLibrary NativeUnrBufferSource
  NativeUnrBufferCode NativeUnrBufferLogic NativeUnrBufferContracts.
Import ListNotations.
Local Open Scope list_scope.
(* The evaluator's operations, by their full names: NativeUnrBufferLibrary
   gives the same names to the programs of the buffer machine. *)
Module X := NativeCxxMachine.

Section Agreement.
(* E is the platform the text runs on, E' the one the library operation asks. *)
Variables E E' : platform.
Local Abbreviation L := kernel_layout.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation does := (bwp E (kernel_buffer E)).
Local Abbreviation library := (X.call_method E' L).

(* ------------------------------------------------------------------------ *)
(* The view of a store, cell by cell. *)
Definition seen_cell (B : list (nat * cell)) (cl : cell) : cell :=
  Cell (generation cl) (view_value F B (contents cl)).
Lemma view_cells : forall h, view F h =
  State (map (fun x => (fst x, seen_cell (memory (blocks h)) (snd x))) (memory (client h))) (next (client h)).
Proof. reflexivity. Qed.
Lemma lookup_cells : forall (f : cell -> cell) a M,
  lookup a (map (fun x => (fst x, f (snd x))) M) = option_map f (lookup a M).
Proof.
  intros f a M. induction M as [|[b c] M IH]; [reflexivity|]. cbn [map lookup fst snd].
  destruct (Nat.eqb a b); [reflexivity | exact IH].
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

(* A header is seen as the sequence of its live elements. *)
Lemma view_header : forall B t data n cap w, sequence_of F B (header F t data n cap) = Some w ->
  view_value F B (header F t data n cap) = w.
Proof. intros B t data n cap w H. unfold header in *. cbn [view_value]. rewrite H. reflexivity. Qed.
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
  view_value F B (header F t data (List.length xs) cap) = VVec t xs.
Proof. intros B t data xs cap Hd Le. apply view_header, sequence_represented; assumption. Qed.

(* Client code sees a represented buffer as its sequence, at the generation
   of its cell. *)
Theorem view_buffer : forall t a g data xs cap h, buffer_at E t a g data xs cap h ->
  lookup a (memory (view F h)) = Some (Cell g (VVec t xs)).
Proof.
  intros t a g data xs cap h (Hc & Le & _ & _ & Hd). rewrite view_cells. cbn [memory]. rewrite lookup_cells, Hc.
  cbn [option_map]. unfold seen_cell. cbn [generation contents]. f_equal. f_equal.
  apply view_represented; [|exact Le]. destruct data as [b|]; [exact (proj2 Hd) | exact Hd].
Qed.
(* The value the default constructor gives is the empty sequence. *)
Lemma view_constructed : forall B t, view_value F B (header F t None 0 0) = VVec t [].
Proof. intros B t. exact (view_represented B t None [] 0 eq_refl (Nat.le_refl 0)). Qed.
(* FrameBuffer() = default: what it returns is seen, whatever the storage, as
   the object source_host declares a sequence with (NativeCxxMachine.fresh). *)
Theorem constructor_agrees : forall t h f,
  does (member_body kernel_names E kernel_functions kernel_ops t 83 []) h (fun ns h' res =>
    ns = [] /\ h' = h /\ exists v, res = Normal (HVal v) /\
      forall B, NativeCxxMachine.fresh L (S f) (RVec t) = Some (view_value F B v)).
Proof.
  intros t h f. eapply bwp_mono; [exact (constructor_body E t h)|].
  intros ns h' res (-> & -> & ->). split; [reflexivity|]. split; [reflexivity|]. eexists. split; [reflexivity|].
  intros B. rewrite view_constructed. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The other cells. What they show does not depend on the storage `data` of
   the buffer in cell a, nor on storage that is not handed out yet. *)
Definition others_apart (a : nat) (data : option nat) (h : hstore) : Prop :=
  NoDup (map fst (memory (client h))) /\
  forall x cl, In (x, cl) (memory (client h)) -> x <> a ->
    forall B', (forall b, Some b <> data -> b < next (blocks h) -> lookup b B' = lookup b (memory (blocks h))) ->
      view_value F B' (contents cl) = view_value F (memory (blocks h)) (contents cl).

(* It holds of a store in which every other cell holds a value that is seen
   the same whatever the storage (no header in it), or the header of a buffer
   with storage of its own. The buffers of the kernel are whole objects of
   their cells, so its stores are of this kind. *)
Definition plain (v : value) : Prop := forall B B', view_value F B v = view_value F B' v.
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
  view_value F B' (header F t data n cap) = view_value F B (header F t data n cap).
Proof.
  intros B B' t data n cap H.
  assert (S : sequence_of F B' (header F t data n cap) = sequence_of F B (header F t data n cap)).
  { rewrite !sequence_header. destruct data as [b|]; [rewrite (H b eq_refl)|]; reflexivity. }
  destruct (sequence_of F B (header F t data n cap)) as [w|] eqn:Sq.
  - rewrite (view_header B' t data n cap w S), (view_header B t data n cap w Sq). reflexivity.
  - unfold header in *. cbn [view_value]. rewrite S, ?Sq. reflexivity.
Qed.
Lemma others_apart_intro : forall a data h,
  NoDup (map fst (memory (client h))) ->
  (forall x cl, In (x, cl) (memory (client h)) -> x <> a ->
     plain (contents cl) \/
     exists t data2 n cap, contents cl = header F t data2 n cap /\
       forall b, data2 = Some b -> Some b <> data /\ b < next (blocks h)) ->
  others_apart a data h.
Proof.
  intros a data h ND Cells. split; [exact ND|]. intros x cl I Nx B' Keep.
  destruct (Cells x cl I Nx) as [P|(t & data2 & n & cap & -> & Other)]; [apply P|].
  apply view_header_apart. intros b Eq. destruct (Other b Eq) as (Nb & Lt). exact (Keep b Nb Lt).
Qed.

Lemma cells_updated : forall (f f' : cell -> cell) a c M,
  NoDup (map fst M) -> (forall x cl, In (x, cl) M -> x <> a -> f' cl = f cl) ->
  map (fun x => (fst x, f' (snd x))) (update a c M) = update a (f' c) (map (fun x => (fst x, f (snd x))) M).
Proof.
  intros f f' a c M. induction M as [|[b d] M IH]; intros ND Same; [reflexivity|].
  cbn [map fst] in ND. inversion ND as [|? ? Nin ND']; subst.
  cbn [update map fst snd]. destruct (Nat.eqb_spec a b) as [->|Ne]; cbn [map fst snd].
  - f_equal. apply map_ext_in. intros [x cl] I. cbn [fst snd]. f_equal. apply (Same x cl); [right; exact I|].
    intros ->. apply Nin. exact (in_map fst _ _ I).
  - f_equal.
    + f_equal. apply (Same b d); [left; reflexivity | auto].
    + apply IH; [exact ND' | intros x cl I; apply Same; right; exact I].
Qed.

(* The view after the buffer's cell was replaced and storage changed only
   where the others do not look. *)
Lemma view_renewed : forall a data g' v' w M c c' A A' B m B' m' op q op' q',
  others_apart a data (HStore (State M c) A (State B m) op q) ->
  (forall b, Some b <> data -> b < m -> lookup b B' = lookup b B) ->
  view_value F B' v' = w ->
  view F (HStore (State (update a (Cell g' v') M) c') A' (State B' m') op' q') =
  State (update a (Cell g' w) (memory (view F (HStore (State M c) A (State B m) op q)))) c'.
Proof.
  intros a data g' v' w M c c' A A' B m B' m' op q op' q' (ND & Apart) Keep <-.
  rewrite !view_cells. cbn [client blocks memory next]. f_equal.
  rewrite (cells_updated (seen_cell B) (seen_cell B') a (Cell g' v') M ND); [reflexivity|].
  intros x cl I Ne. unfold seen_cell. f_equal. exact (Apart x cl I Ne B' Keep).
Qed.
Lemma others_apart_renewed : forall a data data' g' v' M c c' A A' B m B' m' op q op' q',
  others_apart a data (HStore (State M c) A (State B m) op q) ->
  (forall b, Some b <> data -> b < m -> lookup b B' = lookup b B) -> m <= m' ->
  (forall b, data' = Some b -> data = Some b \/ m <= b) ->
  others_apart a data' (HStore (State (update a (Cell g' v') M) c') A' (State B' m') op' q').
Proof.
  intros a data data' g' v' M c c' A A' B m B' m' op q op' q' (ND & Apart) Keep Le Fresh.
  cbn [client blocks memory next] in ND, Apart. split; cbn [client blocks memory next].
  - rewrite keys_update. exact ND.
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
(* The element the library takes from an lvalue is a copy, and from a prvalue
   the value itself (NativeCxxMachine.into on a settled value). *)
Lemma library_copy : forall s p v t d, fetch (memory s) p = Some v -> settled L t v -> copying v <> CopyMoved ->
  X.into E' L t (RLoc p) d s =
  Some (if copy_asks v then
          match serve E' (next s) 0 (copy_needs v) with
          | Some e => Raised (State (memory s) (S (next s))) e
          | None => match copying v with
                    | CopyEmptyBox => Raised (State (memory s) (S (next s))) InvalidBoxFailure
                    | _ => Returned (State (memory s) (S (next s))) v
                    end
          end
        else Returned s v).
Proof.
  intros s p v t d Fv Sv Cp. pose proof Sv as (Ns & (Pv & _) & _).
  assert (Into : X.into E' L t (RLoc p) = X.chain (X.obtain E' (RLoc p)) (fun w => X.initialize E' L t w)).
  { destruct t; try reflexivity. contradiction. }
  rewrite Into. unfold X.obtain, X.chain. rewrite (load_proper s p v d Fv Pv). cbv beta iota.
  unfold X.copy, copy_asks.
  destruct (copying v); [destruct (owns_storage v) | | exfalso; apply Cp; reflexivity];
    unfold X.chain, X.acquire, X.ret, X.raise;
    try destruct (serve E' (next s) 0 (copy_needs v)); cbv beta iota;
    rewrite ?(NativeCxxHeapLogic.initialize_settled E' L t v Sv); reflexivity.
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
Lemma view_same : forall h h', same_seen h h' -> view F h' = view F h.
Proof. intros h h' (C & B). unfold view. rewrite C, B. reflexivity. Qed.
Lemma buffer_at_seen : forall t a g data xs cap h h', same_seen h h' ->
  buffer_at E t a g data xs cap h -> buffer_at E t a g data xs cap h'.
Proof. intros t a g data xs cap h h' (C & B) H. unfold buffer_at in *. rewrite C, B. exact H. Qed.
Lemma others_apart_seen : forall a data h h', same_seen h h' -> others_apart a data h -> others_apart a data h'.
Proof. intros a data h h' (C & B) H. unfold others_apart in *. rewrite C, B. exact H. Qed.

(* ------------------------------------------------------------------------ *)
(* The member functions that read. *)
Theorem size_agrees : forall t a g data xs cap h, buffer_at E t a g data xs cap h ->
  does (member_call F 89 true false false (at_cell a) []) h (fun ns h' res =>
    h' = h /\ res = Normal (HVal (VSize (List.length xs))) /\
    handed a g data (List.length xs) (HVal (VSize (List.length xs))) = Some (RVal (VSize (List.length xs))) /\
    forall d, library MSize (RLoc (at_cell a)) [] d (view F h) =
              Some (Returned (view F h') (RVal (VSize (List.length xs))))).
Proof.
  intros t a g data xs cap [[M c] A B op q] H.
  eapply bwp_mono; [exact (size_contract E t a g data xs cap M c A B op q H)|].
  intros ns h' res (_ & -> & ->). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros d. exact (library_size _ a g t xs d (view_buffer t a g data xs cap _ H)).
Qed.

(* operator[]: within the size, the reference is handed over as the place of
   the element; past the end the text throws where the library operation is
   undefined. *)
Theorem index_agrees : forall t a g data xs cap i h, buffer_at E t a g data xs cap h -> word i ->
  does (member_call F 93 true false false (at_cell a) [HVal (VSize i)]) h (fun ns h' res =>
    same_seen h h' /\
    if i <? List.length xs then
      exists r, res = Normal r /\ handed a g data (List.length xs) r = Some (RLoc (Place a (Some g) [PIdx i])) /\
        forall d, X.subscript (RLoc (at_cell a)) (VSize i) d (view F h) =
                  Some (Returned (view F h') (RLoc (Place a (Some g) [PIdx i])))
    else
      res = Thrown OtherException /\
      forall d, X.subscript (RLoc (at_cell a)) (VSize i) d (view F h) = Some Undefined).
Proof.
  intros t a g data xs cap i [[M c] [A n] [B m] op q] H W.
  eapply bwp_mono; [exact (index_contract E t a g data xs cap i M c A n B m op q H W)|].
  intros ns h' res (_ & -> & Out).
  assert (Same : same_seen (HStore (State M c) (State A n) (State B m) op q)
                   (HStore (State M c) (State A (S n)) (State B m) op q)) by (split; reflexivity).
  split; [exact Same|]. rewrite (view_same _ _ Same).
  pose proof (view_buffer t a g data xs cap _ H) as V.
  destruct Out as [(Lt & b & -> & ->)|(Ge & ->)].
  - rewrite (proj2 (Nat.ltb_lt _ _) Lt). eexists. split; [reflexivity|]. split.
    + unfold handed, slot. rewrite Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) Lt). reflexivity.
    + intros d. rewrite (library_subscript _ a g t xs i d V), (proj2 (Nat.ltb_lt _ _) Lt). reflexivity.
  - rewrite (proj2 (Nat.ltb_ge _ _) Ge). split; [reflexivity|].
    intros d. rewrite (library_subscript _ a g t xs i d V), (proj2 (Nat.ltb_ge _ _) Ge). reflexivity.
Qed.

(* operator std::span<const T>(): the span over the storage is handed over
   as the span over the buffer the library conversion gives. *)
Theorem span_agrees : forall t a g data xs cap h, buffer_at E t a g data xs cap h ->
  does (member_call F 92 true false false (at_cell a) []) h (fun ns h' res =>
    h' = h /\ exists r, res = Normal r /\
      handed a g data (List.length xs) r = Some (RVal (VSpan (Place a (Some g) []) 0 (List.length xs))) /\
      forall d, X.into E' L RSpan (RLoc (at_cell a)) d (view F h) =
                Some (Returned (view F h') (VSpan (Place a (Some g) []) 0 (List.length xs)))).
Proof.
  intros t a g data xs cap [[M c] A [B m] op q] H.
  eapply bwp_mono; [exact (span_contract E t a g data xs cap M c A B m op q H)|].
  intros ns h' res (_ & -> & ->). split; [reflexivity|]. eexists. split; [reflexivity|]. split.
  - destruct H as (_ & Le & _ & _ & Hd). destruct data as [b|].
    + unfold handed, at_cell. rewrite Nat.eqb_refl. cbn [Nat.add].
      rewrite (proj2 (Nat.leb_le _ _) (Nat.le_refl _)). reflexivity.
    + subst cap. destruct xs; [reflexivity | cbn [List.length] in Le; lia].
  - intros d. exact (library_span _ a g t xs d (view_buffer t a g data xs cap _ H)).
Qed.

(* ------------------------------------------------------------------------ *)
(* The member functions that change the buffer without asking for storage. *)
Theorem pop_back_agrees : forall t a g data xs cap h, buffer_at E t a g data xs cap h -> others_apart a data h ->
  does (member_call F 98 true false true (at_cell a) []) h (fun ns h' res =>
    match xs with
    | [] => h' = h /\ res = Thrown OtherException /\
        forall d, library MPopBack (RLoc (at_cell a)) [] d (view F h) = Some Undefined
    | _ :: _ => res = Normal (HVal VUnit) /\ buffer_at E t a (S g) data (removelast xs) cap h' /\
        others_apart a data h' /\
        forall d, library MPopBack (RLoc (at_cell a)) [] d (view F h) = Some (Returned (view F h') (RVal VUnit))
    end).
Proof.
  intros t a g data xs cap [[M c] A [B m] op q] H Ap.
  eapply bwp_mono; [exact (pop_back_contract E t a g data xs cap M c A B m op q H)|].
  intros ns h' res (Empty & Full). pose proof (view_buffer t a g data xs cap _ H) as V.
  destruct xs as [|x xs].
  - destruct (Empty eq_refl) as (_ & -> & ->). split; [reflexivity|]. split; [reflexivity|].
    intros d. exact (library_pop_back_empty _ a g t d V).
  - destruct (Full ltac:(discriminate)) as (b & -> & -> & _ & -> & H').
    split; [reflexivity|]. split; [exact H'|].
    assert (Keep : forall b', Some b' <> Some b -> b' < m ->
              lookup b' (put b (slots t (removelast (x :: xs)) cap) B) = lookup b' B).
    { intros b' Nb _. apply lookup_put_other. intros ->. apply Nb. reflexivity. }
    split.
    + eapply others_apart_renewed; [exact Ap | exact Keep | apply Nat.le_refl | intros b' Eq; left; exact Eq].
    + intros d. rewrite (library_pop_back _ a g t x xs d V).
      rewrite (view_renewed a (Some b) (S g) _ (VVec t (removelast (x :: xs))) M c c A A B m _ m op q op q Ap Keep);
        [reflexivity|].
      destruct H' as (_ & Le' & _ & _ & Hd'). exact (view_represented _ t (Some b) _ cap (proj2 Hd') Le').
Qed.

Theorem clear_agrees : forall t a g data xs cap h, buffer_at E t a g data xs cap h -> others_apart a data h ->
  does (member_call F 99 true false true (at_cell a) []) h (fun ns h' res =>
    res = Normal (HVal VUnit) /\ buffer_at E t a (S g) data [] cap h' /\ others_apart a data h' /\
    forall d, library MClear (RLoc (at_cell a)) [] d (view F h) = Some (Returned (view F h') (RVal VUnit))).
Proof.
  intros t a g data xs cap [[M c] A [B m] op q] H Ap.
  eapply bwp_mono; [exact (clear_contract E t a g data xs cap M c A B m op q H)|].
  intros ns h' res (-> & _ & -> & H'). pose proof (view_buffer t a g data xs cap _ H) as V.
  split; [reflexivity|]. split; [exact H'|].
  assert (Keep : forall b', Some b' <> data -> b' < m ->
            lookup b' (match data with Some b => put b (slots t [] cap) B | None => B end) = lookup b' B).
  { intros b' Nb _. destruct data as [b|]; [|reflexivity]. apply lookup_put_other. intros ->. apply Nb. reflexivity. }
  split.
  - eapply others_apart_renewed; [exact Ap | exact Keep | apply Nat.le_refl | intros b' Eq; left; exact Eq].
  - intros d. rewrite (library_clear _ a g t xs d V).
    rewrite (view_renewed a data (S g) _ (VVec t []) M c c A A B m _ m op q op q Ap Keep); [reflexivity|].
    destruct H' as (_ & Le' & _ & _ & Hd').
    apply (view_represented _ t data [] cap); [|exact Le']. destruct data as [b|]; [exact (proj2 Hd') | exact Hd'].
Qed.

(* The destructor: the other cells show what they showed. The host ends the
   cell of the buffer after it. *)
Theorem destructor_agrees : forall t a g data xs cap h, buffer_at E t a g data xs cap h -> others_apart a data h ->
  does (member_call F 88 false false false (at_cell a) []) h (fun ns h' res =>
    res = Normal (HVal VUnit) /\ next (view F h') = next (view F h) /\
    forall x, x <> a -> lookup x (memory (view F h')) = lookup x (memory (view F h))).
Proof.
  intros t a g data xs cap [[M c] A [B m] op q] H (ND & Apart).
  eapply bwp_mono; [exact (destructor_contract E t a g data xs cap M c A B m op q H)|].
  intros ns h' res (_ & -> & ->). split; [reflexivity|]. split; [reflexivity|].
  intros x Nx. rewrite !view_cells. cbn [client blocks memory next]. rewrite !lookup_cells.
  rewrite (lookup_put_other a x _ M Nx). destruct (lookup x M) as [cl|] eqn:Lx; [|reflexivity].
  cbn [option_map]. unfold seen_cell. f_equal. f_equal.
  apply (Apart x cl (lookup_in _ _ _ Lx) Nx). intros b' Nb _.
  destruct data as [b|]; [|reflexivity]. apply lookup_drop_other. intros ->. apply Nb. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* reserve. The library operation asks at the client clock of the call, as
   the text does, and both tick it once whether storage is needed or not. An
   exception leaves the buffer, its capacity and its generation as they
   were. Compared for a count within the capacity or up to max_size E t. *)
Theorem reserve_agrees : forall t a g data xs cap r h,
  buffer_at E t a g data xs cap h -> others_apart a data h -> word r ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  (r <= cap \/ (Z.of_nat r <= max_size E t)%Z) ->
  does (member_call F 95 true true true (at_cell a) [HVal (VSize r)]) h (fun ns h' res =>
    match res with
    | Normal r0 =>
        r0 = HVal VUnit /\
        buffer_at E t a (S g) (if r <=? cap then data else Some (next (blocks h))) xs
          (if r <=? cap then cap else r) h' /\
        others_apart a (if r <=? cap then data else Some (next (blocks h))) h' /\
        forall d, library MReserve (RLoc (at_cell a)) [RVal (VSize r)] d (view F h) =
                  Some (Returned (view F h') (RVal VUnit))
    | Thrown e =>
        buffer_at E t a g data xs cap h' /\ others_apart a data h' /\ memory (view F h') = memory (view F h) /\
        forall d, library MReserve (RLoc (at_cell a)) [RVal (VSize r)] d (view F h) = Some (Raised (view F h') e)
    end).
Proof.
  intros t a g data xs cap r [[M c] [A n] [B m] op q] H Ap W Ans Mx. cbn [client next] in Ans.
  pose proof H as (Hc & Le & Fit & Hs & Hd). cbn [client blocks memory next] in Hc, Hd.
  pose proof (view_buffer t a g data xs cap _ H) as V.
  eapply bwp_mono; [exact (reserve_contract E t a g data xs cap r M c A n B m op q H W)|].
  intros ns h' res. cbv zeta. cbn [blocks next].
  destruct (Nat.leb_spec r cap) as [Lr|Lr].
  - intros (-> & _ & -> & H'). split; [reflexivity|]. split; [exact H'|].
    assert (Keep : forall b', Some b' <> data -> b' < m -> lookup b' B = lookup b' B) by (intros; reflexivity).
    split.
    + eapply others_apart_renewed; [exact Ap | exact Keep | apply Nat.le_refl | intros b' Eq; left; exact Eq].
    + intros d. rewrite (library_reserve _ a g t xs r d V W).
      change (next (view F (HStore (State M c) (State A n) (State B m) op q))) with c.
      rewrite (reserve_room_alike E E' c 0 t (List.length xs) cap r Ans Le Lr Fit).
      rewrite (view_renewed a data (S g) _ (VVec t xs) M c (S c) (State A n) _ B m B m op q c 0 Ap Keep);
        [reflexivity|].
      apply view_represented; [|exact Le]. destruct data as [b|]; [exact (proj2 Hd) | exact Hd].
  - destruct (Z.ltb_spec (max_frame (object_size E t)) (Z.of_nat r)) as [Big|Fits].
    + exfalso. pose proof (max_size_frame t). destruct Mx as [Mx|Mx]; lia.
    + assert (Mr : (Z.of_nat r <= max_size E t)%Z) by (destruct Mx as [Mx|Mx]; [lia | exact Mx]).
      pose proof (reserve_asks_alike E E' c 0 t (List.length xs) cap r Ans Le Lr Fit Mr) as Alike.
      destruct (serve E c 0 [Slots t (object_size E t) (Z.of_nat r)]) as [e|] eqn:Sv.
      * intros (-> & _ & -> & H'). split; [exact H'|].
        split; [eapply others_apart_later; [exact Ap | apply Nat.le_refl]|]. split; [reflexivity|].
        intros d. rewrite (library_reserve _ a g t xs r d V W).
        change (next (view F (HStore (State M c) (State A n) (State B m) op q))) with c.
        rewrite Alike. reflexivity.
      * intros (-> & _ & -> & H'). split; [reflexivity|]. split; [exact H'|].
        assert (Keep : forall b', Some b' <> data -> b' < m ->
                  lookup b' ((m, Cell 0 (slots t xs r)) :: match data with Some b => drop b B | None => B end)
                  = lookup b' B).
        { intros b' Nb Lt. rewrite lookup_cons_ne by lia. destruct data as [b|]; [|reflexivity].
          apply lookup_drop_other. intros ->. apply Nb. reflexivity. }
        split.
        -- eapply others_apart_renewed; [exact Ap | exact Keep | apply Nat.le_succ_diag_r |].
           intros b' Eq. injection Eq as <-. right. apply Nat.le_refl.
        -- intros d. rewrite (library_reserve _ a g t xs r d V W).
           change (next (view F (HStore (State M c) (State A n) (State B m) op q))) with c.
           rewrite Alike.
           rewrite (view_renewed a data (S g) _ (VVec t xs) M c (S c) (State A n) _ B m _ (S m) op q c 1 Ap Keep);
             [reflexivity|].
           destruct H' as (_ & Le' & _ & _ & Hd'). exact (view_represented _ t (Some m) xs r (proj2 Hd') Le').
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
      (exists data' cap', buffer_at E t a (S g) data' (xs ++ [v]) cap' h' /\ others_apart a data' h') /\
      forall d, library MPushBack (RLoc (at_cell a)) [arg] d (view F h) = Some (Returned (view F h') (RVal VUnit))
  | Thrown e =>
      buffer_at E t a g data xs cap h' /\ others_apart a data h' /\ memory (view F h') = memory (view F h) /\
      forall d, library MPushBack (RLoc (at_cell a)) [arg] d (view F h) = Some (Raised (view F h') e)
  end.

(* What NativeUnrBufferContracts.pushed_back says of the text is this, when
   the library takes its element from `arg` as the text took it: rw, at the
   clock c'. Compared with room, or without for a count up to max_size E t. *)
Lemma pushed_back_agrees : forall t a g data xs cap v arg M c A n B m op q ns c' rw ms h' res,
  buffer_at E t a g data xs cap (HStore (State M c) (State A n) (State B m) op q) ->
  others_apart a data (HStore (State M c) (State A n) (State B m) op q) ->
  answers_as E E' c t (cap - List.length xs) ->
  (List.length xs < cap \/ (Z.of_nat (S (List.length xs)) <= max_size E t)%Z) ->
  match rw with Normal x => x = v | Thrown _ => True end ->
  (forall d, X.into E' L t arg d
       (State (memory (view F (HStore (State M c) (State A n) (State B m) op q))) (S c)) =
     Some match rw with
          | Normal x => Returned (State (memory (view F (HStore (State M c) (State A n) (State B m) op q))) c') x
          | Thrown e => Raised (State (memory (view F (HStore (State M c) (State A n) (State B m) op q))) c') e
          end) ->
  pushed_back E t a g data xs cap M c A B m ns c' rw ms h' res ->
  pushed_agrees t a g data xs cap v arg (HStore (State M c) (State A n) (State B m) op q) ms h' res.
Proof.
  intros t a g data xs cap v arg M c A n B m op q ns c' rw ms h' res H Ap Ans Mx Elem Into.
  set (h := HStore (State M c) (State A n) (State B m) op q) in *.
  pose proof H as (Hc & Le & Fit & Hs & Hd).
  pose proof (view_buffer t a g data xs cap h H) as V.
  assert (Lib : forall d, library MPushBack (RLoc (at_cell a)) [arg] d (view F h) =
     match serve E' c 0 [Append t (S (List.length xs))] with
     | Some e => Some (Raised (State (memory (view F h)) (S c)) e)
     | None =>
         match rw with
         | Normal x =>
             Some (Returned (State (update a (Cell (S g) (VVec t (xs ++ [x]))) (memory (view F h))) c') (RVal VUnit))
         | Thrown e => Some (Raised (State (memory (view F h)) c') e)
         end
     end).
  { intros d. rewrite (library_push_back (view F h) a g t xs arg d V).
    change (next (view F h)) with c. destruct (serve E' c 0 [Append t (S (List.length xs))]); [reflexivity|].
    rewrite (Into d). destruct rw as [x|e]; [|reflexivity].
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
        eapply others_apart_renewed; [exact Ap | exact Keep | apply Nat.le_refl | intros b' Eq; left; exact Eq].
      * intros d. rewrite (Lib d).
        rewrite (view_renewed a (Some b) (S g) _ (VVec t (xs ++ [v])) M c c' (State A n) _ B m _ m op q c 0 Ap Keep);
          [reflexivity|].
        destruct H' as (_ & Le' & _ & _ & Hd').
        replace (header F t (Some b) (S (List.length xs)) cap)
          with (header F t (Some b) (List.length (xs ++ [v])) cap) by (rewrite last_length; reflexivity).
        exact (view_represented _ t (Some b) (xs ++ [v]) cap (proj2 Hd') Le').
    + intros (-> & _ & -> & H'). split; [exact H'|].
      split; [eapply others_apart_later; [exact Ap | apply Nat.le_refl]|]. split; [reflexivity|].
      intros d. rewrite (Lib d). reflexivity.
  - assert (Mr : (Z.of_nat (S (List.length xs)) <= max_size E t)%Z) by (destruct Mx as [Mx|Mx]; [lia | exact Mx]).
    destruct (Z.eqb_spec (Z.of_nat (List.length xs)) (max_frame (object_size E t))) as [Last|More].
    + exfalso. pose proof (max_size_frame t). lia.
    + assert (Ans0 : answers_as E E' c t 0) by (replace 0 with (cap - List.length xs) by lia; exact Ans).
      rewrite (append_asks_alike E E' c 0 t (List.length xs) Ans0 Mr) in Lib.
      destruct (serve E c 0 [Slots t (object_size E t) (Z.of_nat (S (List.length xs)))]) as [e|] eqn:Sv.
      * intros (-> & _ & -> & H'). split; [exact H'|].
        split; [eapply others_apart_later; [exact Ap | apply Nat.le_refl]|]. split; [reflexivity|].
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
              eapply others_apart_renewed; [exact Ap | exact Keep | apply Nat.le_succ_diag_r |].
              intros b' Eq. injection Eq as <-. right. apply Nat.le_refl.
           ++ intros d. rewrite (Lib d).
              rewrite (view_renewed a data (S g) _ (VVec t (xs ++ [v])) M c c' (State A n) _ B m _ (S m) op q c 1
                         Ap Keep); [reflexivity|].
              destruct H' as (_ & Le' & _ & _ & Hd').
              replace (header F t (Some m) (S (List.length xs)) (S (List.length xs)))
                with (header F t (Some m) (List.length (xs ++ [v])) (S (List.length xs)))
                by (rewrite last_length; reflexivity).
              exact (view_represented _ t (Some m) (xs ++ [v]) (S (List.length xs)) (proj2 Hd') Le').
        -- intros (-> & _ & -> & H'). split; [exact H'|].
           split; [eapply others_apart_later; [exact Ap | apply Nat.le_succ_diag_r]|]. split; [reflexivity|].
           intros d. rewrite (Lib d). reflexivity.
Qed.

(* push_back(const T&). The library reads the argument at its place p and
   finds the value v the text finds at its spot l; it copies it at the clock
   after the operation's own, where E' answers as E does. *)
Theorem push_back_copy_agrees : forall t a g data xs cap l p v h,
  buffer_at E t a g data xs cap h -> others_apart a data h ->
  spot_fetch h l = Some v -> old_spot (next (autos h)) (next (blocks h)) l -> settled L t v ->
  copying v <> CopyMoved -> fetch (memory (view F h)) p = Some v ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  (forall ds, serve E' (S (next (client h))) 0 ds = serve E (S (next (client h))) 0 ds) ->
  (List.length xs < cap \/ (Z.of_nat (S (List.length xs)) <= max_size E t)%Z) ->
  does (member_call F 96 true true true (at_cell a) [HLoc l]) h (pushed_agrees t a g data xs cap v (RLoc p) h).
Proof.
  intros t a g data xs cap l p v [[M c] [A n] [B m] op q] H Ap Fl Old Sv Cp Fp Ans Same Mx.
  cbn [client autos blocks next] in Old, Ans, Same.
  eapply bwp_mono; [exact (push_back_copy_contract E t a g data xs cap l v M c A n B m op q H Fl Old Sv Cp)|].
  intros ms h' res P.
  eapply (pushed_back_agrees t a g data xs cap v (RLoc p) M c A n B m op q _ _ (copy_gives E (S c) v));
    [exact H | exact Ap | exact Ans | exact Mx | | | exact P].
  - unfold copy_gives. destruct (copy_asks v); [|reflexivity].
    destruct (serve E (S c) 0 (copy_needs v)); [exact I|]. destruct (copying v); [reflexivity | exact I | reflexivity].
  - intros d.
    rewrite (library_copy (State (memory (view F (HStore (State M c) (State A n) (State B m) op q))) (S c))
               p v t d Fp Sv Cp).
    cbn [next memory]. rewrite (Same (copy_needs v)).
    unfold copy_gives, copy_clock. destruct (copy_asks v); [|reflexivity].
    destruct (serve E (S c) 0 (copy_needs v)); [reflexivity|]. destruct (copying v); reflexivity.
Qed.

(* push_back(T&&) of a prvalue: the element is the value itself. *)
Theorem push_back_move_agrees : forall t a g data xs cap v h,
  buffer_at E t a g data xs cap h -> others_apart a data h -> settled L t v ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  (List.length xs < cap \/ (Z.of_nat (S (List.length xs)) <= max_size E t)%Z) ->
  does (member_call F 97 true true true (at_cell a) [HVal v]) h (pushed_agrees t a g data xs cap v (RVal v) h).
Proof.
  intros t a g data xs cap v [[M c] [A n] [B m] op q] H Ap Sv Ans Mx. cbn [client next] in Ans.
  eapply bwp_mono; [exact (push_back_move_contract E t a g data xs cap v M c A n B m op q H Sv)|].
  intros ms h' res P.
  eapply (pushed_back_agrees t a g data xs cap v (RVal v) M c A n B m op q _ _ (Normal v));
    [exact H | exact Ap | exact Ans | exact Mx | reflexivity | | exact P].
  intros d. exact (library_value _ v t d Sv).
Qed.

End Agreement.
