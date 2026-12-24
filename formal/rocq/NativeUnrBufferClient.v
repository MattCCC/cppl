(* The store of the host of FrameBuffer under the steps of client code.

   Place under the M7 theorem. The host that runs frame_buffer.hpp from its
   text (tools/formal/UNR.md, "The host of a container's text") keeps a
   buffer as a header in a client cell and its elements in storage of the
   allocator. NativeUnrHost.source_host keeps it as a sequence. The two are
   compared on `view owned h`, the store client code sees, in which the
   cells of `owned` show sequences. NativeUnrBufferAgreement and
   NativeUnrBufferRuns do that for a member call. This module does it for
   everything else a step of the machine of source_host does with its
   store: it reads a place, writes a place, reads the generation of a cell,
   moves the clock, begins a cell and ends the newest one
   (NativeUnrMachine.perform, unwind).

   For each of these the host has an operation on its own store, and two
   things are proved of it. The view of the store after it is what the
   operation of source_host makes of the view before it, and it fails
   exactly when that one fails. And it keeps `kept`, the invariant the
   theorems about member calls ask for and give back; a write into an
   element of a buffer keeps it where the elements stay settled. So from a
   store with `kept` every such step of client code and every member call
   that ends leads to a store with `kept`, seen by client code as
   source_host holds it.

   - A read is a read of the view. `resolve` is where the value lies in the
     host's own store, which a member function needs for an argument it
     takes by reference: `resolve_reads` proves that the value there is the
     value client code reads, for every place but the one of a whole buffer
     (`resolve_whole`: client code reads the sequence there), and
     `resolve_none` that a place without a spot reads as nothing.
   - A write is `assigned`. In a cell that holds no buffer it writes the
     place as it lies (`assigned_view`). In a live element of a buffer it
     writes the storage, and a structural change moves the generation of
     the buffer's cell on as well; it is the write of source_host into its
     sequence, and fails where that fails: a generation that has passed, an
     index past the size, a path the element does not have
     (`assigned_inside`). It keeps `kept` exactly when the elements the
     buffer then shows are settled (`kept_settled`), which is what growth
     needs of them: relocation moves every element. The place of a whole
     buffer has no write (`assigned_whole`): copy and move are deleted.
     source_host has one, and the host needs that the kernel's text never
     does it.
   - A cell begins with `declared`. A cell that begins as a buffer holds
     the header the default constructor returns and joins the set
     (`also`); client code sees the empty sequence there
     (`buffer_declared_view`).
   - The newest cell ends with `retired`. A buffer's cell ends after its
     destructor has run: `destructor_ends` joins the two, and the other
     cells show what they showed although the storage is gone.

   What is not here: the host itself. No statement is about a run of
   client code, only about one operation on a store. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelFrameBuffer NativeUnrTarget
  NativeUnrBufferMachine NativeUnrBufferLibrary NativeUnrBufferSource NativeUnrBufferCode NativeUnrBufferLogic
  NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferAnswers.
Import ListNotations.
Local Open Scope list_scope.

Section Client.
(* The platform the text runs on. *)
Variable E : platform.
(* The client cells the host holds as buffers (NativeUnrBufferMachine.view). *)
Variable owned : nat -> bool.
Local Abbreviation L := kernel_layout.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation does := (bwp E (kernel_buffer E)).
Local Abbreviation view := (NativeUnrBufferMachine.view F owned).
Local Abbreviation kept := (NativeUnrBufferAgreement.kept E owned).
Local Abbreviation seen := (NativeUnrBufferAgreement.seen owned).

(* ------------------------------------------------------------------------ *)
(* A cell as client code sees it. *)
Lemma view_lookup : forall h a,
  lookup a (memory (view h)) = option_map (seen (memory (blocks h)) a) (lookup a (memory (client h))).
Proof. intros h a. rewrite view_cells. cbn [memory]. exact (lookup_cells (seen (memory (blocks h))) a _). Qed.
Lemma seen_plain : forall B x cl, owned x = false -> seen B x cl = cl.
Proof. intros B x [g v] Own. unfold NativeUnrBufferAgreement.seen. rewrite Own. reflexivity. Qed.
(* A cell that holds no buffer is seen as it lies. *)
Theorem view_plain : forall h a, owned a = false -> lookup a (memory (view h)) = lookup a (memory (client h)).
Proof.
  intros h a Own. rewrite view_lookup. destruct (lookup a (memory (client h))) as [cl|]; [|reflexivity].
  cbn [option_map]. rewrite (seen_plain _ _ _ Own). reflexivity.
Qed.
(* Every cell is seen at its generation, so a place is current in the view
   exactly when it is current in the store. `Part` and `Anchor` of the
   machine of source_host read nothing else. *)
Theorem view_current : forall h p,
  match lookup (root p) (memory (view h)), lookup (root p) (memory (client h)) with
  | Some c, Some c' => generation c = generation c' /\ current p c = current p c'
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros h p. rewrite view_lookup. destruct (lookup (root p) (memory (client h))) as [cl|]; cbn [option_map]; [|exact I].
  split; reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* Reads. *)
Theorem fetch_plain : forall h p, owned (root p) = false ->
  fetch (memory (view h)) p = fetch (memory (client h)) p.
Proof. intros h p Own. unfold fetch. rewrite (view_plain h (root p) Own). reflexivity. Qed.

Lemma nth_error_firstn_below : forall (A : Type) n (l : list A) i, i < n -> nth_error (firstn n l) i = nth_error l i.
Proof.
  intros A n. induction n as [|n IH]; intros l i Lt; [lia|]. destruct l as [|x l]; [reflexivity|].
  destruct i as [|i]; [reflexivity|]. cbn [firstn nth_error]. apply IH. lia.
Qed.
Lemma nth_error_firstn_beyond : forall (A : Type) n (l : list A) i, n <= i -> nth_error (firstn n l) i = None.
Proof.
  intros A n. induction n as [|n IH]; intros l i Le; [destruct i; reflexivity|].
  destruct l as [|x l]; [destruct i; reflexivity|]. destruct i as [|i]; [lia|]. cbn [firstn nth_error]. apply IH. lia.
Qed.
(* What a header that shows a sequence holds. *)
Lemma sequence_shape : forall B v w, sequence_of F B v = Some w ->
  exists t data n zs, header_parts F v = Some (t, data, n) /\ w = VVec t zs /\
    match data with
    | None => zs = []
    | Some b => exists gb tb ys, lookup b B = Some (Cell gb (VVec tb ys)) /\ zs = firstn n ys
    end.
Proof.
  intros B v w H. unfold sequence_of in H. destruct (header_parts F v) as [[[t data] n]|]; [|discriminate].
  destruct data as [b|].
  - destruct (lookup b B) as [[gb vb]|] eqn:Lb; [|discriminate]. destruct vb; try discriminate.
    injection H as <-. eexists t, (Some b), n, _. split; [reflexivity|]. split; [reflexivity|].
    eexists _, _, _. split; [exact Lb | reflexivity].
  - injection H as <-. exists t, None, n, []. repeat split.
Qed.

(* A place without a spot reads as nothing: its cell is gone or its
   generation has passed, it is past the size of the buffer, or it is no
   element. *)
Theorem resolve_none : forall h p, resolve F owned h p = None -> fetch (memory (view h)) p = None.
Proof.
  intros h p. unfold resolve, fetch. rewrite view_lookup.
  destruct (lookup (root p) (memory (client h))) as [c|]; [|reflexivity]. cbn [option_map].
  change (current p (seen (memory (blocks h)) (root p) c)) with (current p c).
  destruct (current p c); [|reflexivity].
  unfold NativeUnrBufferAgreement.seen. cbn [contents]. destruct (owned (root p)); [|discriminate].
  unfold shown. destruct (sequence_of F (memory (blocks h)) (contents c)) as [w|] eqn:Sq; [|discriminate].
  destruct (sequence_shape _ _ _ Sq) as (t & data & n & zs & Hp & -> & Hz). rewrite Hp.
  destruct (NativeCxxValue.path p) as [|st rest]; [discriminate|].
  destruct st as [f|j|i| | | |j| ]; try (intros _; reflexivity).
  destruct data as [b|].
  - destruct Hz as (gb & tb & ys & _ & ->). destruct (Nat.ltb_spec i n) as [Lt|Ge]; [discriminate|]. intros _.
    cbn [path_get step_get]. rewrite (nth_error_firstn_beyond _ n ys i Ge). reflexivity.
  - subst zs. intros _. cbn [path_get step_get]. destruct i; reflexivity.
Qed.

(* The read lemma. Where a place has a spot, the value at the spot is the
   value client code reads at the place. The place of a whole buffer is the
   exception, `resolve_whole`. *)
Theorem resolve_reads : forall h p l, resolve F owned h p = Some l ->
  owned (root p) = false \/ NativeCxxValue.path p <> [] ->
  fetch (memory (view h)) p = spot_fetch h l.
Proof.
  intros h p l. unfold resolve, fetch. rewrite view_lookup.
  destruct (lookup (root p) (memory (client h))) as [c|] eqn:Lc; [|discriminate]. cbn [option_map].
  change (current p (seen (memory (blocks h)) (root p) c)) with (current p c).
  destruct (current p c) eqn:Cur; [|discriminate].
  unfold NativeUnrBufferAgreement.seen. cbn [contents].
  assert (Lies : fetch (memory (client h)) p = path_get (NativeCxxValue.path p) (contents c))
    by (unfold fetch; rewrite Lc, Cur; reflexivity).
  destruct (owned (root p)) eqn:Own.
  - unfold shown. destruct (sequence_of F (memory (blocks h)) (contents c)) as [w|] eqn:Sq.
    + destruct (sequence_shape _ _ _ Sq) as (t & data & n & zs & Hp & -> & Hz). rewrite Hp.
      destruct (NativeCxxValue.path p) as [|st rest].
      * intros _ [Ne|Ne]; [discriminate | exfalso; apply Ne; reflexivity].
      * destruct st as [f|j|i| | | |j| ]; try discriminate. destruct data as [b|]; [|discriminate].
        destruct (Nat.ltb_spec i n) as [Lt|Ge]; [|discriminate]. intros Eq _. injection Eq as <-.
        destruct Hz as (gb & tb & ys & Hb & ->). cbn [spot_fetch]. unfold fetch.
        cbn [root version NativeCxxValue.path]. rewrite Hb. cbn [current version contents path_get step_get].
        rewrite (nth_error_firstn_below _ n ys i Lt). reflexivity.
    + intros Eq _. injection Eq as <-. cbn [spot_fetch]. symmetry. exact Lies.
  - intros Eq _. injection Eq as <-. cbn [spot_fetch]. symmetry. exact Lies.
Qed.
(* At the place of a whole buffer the cell holds the header and client code
   reads the sequence. *)
Theorem resolve_whole : forall h p l t g data xs cap, resolve F owned h p = Some l ->
  owned (root p) = true -> NativeCxxValue.path p = [] -> buffer_at E t (root p) g data xs cap h ->
  l = Raw p /\ fetch (memory (view h)) p = Some (VVec t xs).
Proof.
  intros h p l t g data xs cap R Own Pp H. pose proof (view_buffer E owned t (root p) g data xs cap h Own H) as V.
  pose proof H as (Hc & _). unfold resolve in R. rewrite Hc in R. cbv beta iota in R. rewrite Own, Pp in R.
  destruct (current p (Cell g (header F t data (List.length xs) cap))) eqn:Cur; [|discriminate R].
  split.
  - destruct (sequence_of F (memory (blocks h)) (contents (Cell g (header F t data (List.length xs) cap))));
      injection R as <-; reflexivity.
  - unfold fetch. rewrite V, Pp.
    change (current p (Cell g (VVec t xs))) with (current p (Cell g (header F t data (List.length xs) cap))).
    rewrite Cur. reflexivity.
Qed.
(* A spot in storage lies in storage that was handed out. *)
Theorem resolve_old : forall h p l n, kept h -> resolve F owned h p = Some l -> old_spot n (next (blocks h)) l.
Proof.
  intros h p l n K. unfold resolve.
  destruct (lookup (root p) (memory (client h))) as [c|] eqn:Lc; [|discriminate].
  destruct (current p c); [|discriminate].
  destruct (owned (root p)) eqn:Own; [|intros Eq; injection Eq as <-; exact I].
  destruct (sequence_of F (memory (blocks h)) (contents c)) as [w|]; [|intros Eq; injection Eq as <-; exact I].
  destruct (NativeCxxValue.path p) as [|st rest]; [intros Eq; injection Eq as <-; exact I|].
  destruct st as [f|j|i| | | |j| ]; try discriminate.
  destruct (header_parts F (contents c)) as [[[t data] m]|] eqn:Hp; [|discriminate].
  destruct data as [b|]; [|discriminate]. destruct (i <? m); [|discriminate]. intros Eq. injection Eq as <-.
  cbn [old_spot root]. pose proof K as (_ & _ & Rep & _).
  destruct (Rep (root p) c (lookup_in _ _ _ Lc) Own) as (t' & data' & xs' & cap' & H').
  pose proof (kept_content E owned h (root p) c t' _ data' xs' cap' K Own (lookup_in _ _ _ Lc) H') as Ec.
  rewrite Ec, header_parts_header in Hp. injection Hp as _ Ed _. subst data'.
  destruct H' as (_ & _ & _ & _ & Lt & _). exact Lt.
Qed.
(* What NativeUnrBufferRuns.push_back_copy_runs asks of the argument of
   push_back(const T&): the host resolves the place of the argument, the
   member function reads at the spot what the library reads at the place. *)
Corollary resolve_argument : forall h p l v, kept h -> resolve F owned h p = Some l ->
  owned (root p) = false \/ NativeCxxValue.path p <> [] -> spot_fetch h l = Some v ->
  fetch (memory (view h)) p = Some v /\ old_spot (next (autos h)) (next (blocks h)) l.
Proof.
  intros h p l v K R Ok Fl. split; [rewrite (resolve_reads h p l R Ok); exact Fl | exact (resolve_old h p l _ K R)].
Qed.

(* ------------------------------------------------------------------------ *)
(* Writes. In a cell that holds no buffer the host writes the place as it
   lies. In a live element of a buffer it writes the storage, where the
   element is; a structural change also moves the generation of the
   buffer's cell on (`renewed`), as the write of source_host does to the
   cell of its sequence. The place of a whole buffer has no write. *)
Definition renewed (a : nat) (h : hstore) : option hstore :=
  match lookup a (memory (client h)) with
  | Some c => spot_assign true h (Raw (at_cell a)) (contents c)
  | None => None
  end.
Definition assigned (b : bool) (h : hstore) (p : place) (v : value) : option hstore :=
  match resolve F owned h p with
  | Some (Raw q) => if owned (root p) then None else spot_assign b h (Raw q) v
  | Some (Slot q) =>
      match spot_assign false h (Slot q) v with
      | Some h1 => if b then renewed (root p) h1 else Some h1
      | None => None
      end
  | _ => None
  end.
(* Outside the buffers that is the write of the place as it lies. *)
Lemma assigned_plain : forall b h p v, owned (root p) = false -> assigned b h p v = spot_assign b h (Raw p) v.
Proof.
  intros b h p v Own. unfold assigned, resolve. rewrite Own.
  destruct (lookup (root p) (memory (client h))) as [c|] eqn:Lc.
  - destruct (current p c) eqn:Cur; [reflexivity|].
    cbn [spot_assign]. unfold assign. rewrite Lc, Cur. reflexivity.
  - cbn [spot_assign]. unfold assign. rewrite Lc. reflexivity.
Qed.

Lemma cells_update : forall (f : nat -> cell -> cell) a c M,
  map (fun x => (fst x, f (fst x) (snd x))) (update a c M) =
  update a (f a c) (map (fun x => (fst x, f (fst x) (snd x))) M).
Proof.
  intros f a c M. induction M as [|[b d] M IH]; [reflexivity|]. cbn [update map fst snd].
  destruct (Nat.eqb_spec a b) as [->|Ne]; cbn [map fst snd]; [reflexivity | f_equal; exact IH].
Qed.
(* The write lemma. Outside the buffers the host's write is the write of
   source_host on the view: it fails where that fails and the view of its
   result is that result. *)
Theorem assigned_view : forall b h p v, owned (root p) = false ->
  option_map view (assigned b h p v) =
  option_map (fun M => State M (next (view h))) (assign b (memory (view h)) p v).
Proof.
  intros b h p v Own. rewrite (assigned_plain b h p v Own). cbn [spot_assign]. unfold assign.
  rewrite (view_plain h (root p) Own).
  destruct (lookup (root p) (memory (client h))) as [c|]; [|reflexivity].
  destruct (current p c); [|reflexivity].
  destruct (path_set (NativeCxxValue.path p) v (contents c)) as [w|]; [|reflexivity].
  cbn [option_map]. f_equal. rewrite !view_cells. cbn [client blocks memory next].
  rewrite (cells_update (seen (memory (blocks h)))), (seen_plain _ _ _ Own). reflexivity.
Qed.
(* The host writes only where `resolve` finds the place. *)
Lemma assigned_resolved : forall b h p v h', assigned b h p v = Some h' -> exists l, resolve F owned h p = Some l.
Proof.
  intros b h p v h'. unfold assigned. destruct (resolve F owned h p) as [l|]; [|discriminate].
  intros _. exists l. reflexivity.
Qed.
(* The place of a whole buffer has no write. *)
Theorem assigned_whole : forall b h p v, owned (root p) = true -> NativeCxxValue.path p = [] ->
  assigned b h p v = None.
Proof.
  intros b h p v Own Pp. unfold assigned, resolve. rewrite Own, Pp.
  destruct (lookup (root p) (memory (client h))) as [c|]; [|reflexivity].
  destruct (current p c); [|reflexivity].
  destruct (sequence_of F (memory (blocks h)) (contents c)); reflexivity.
Qed.
(* A cell that holds no buffer may hold anything. *)
Lemma kept_other : forall a c' M c A B m op q, owned a = false ->
  kept (HStore (State M c) A (State B m) op q) -> kept (HStore (State (update a c' M) c) A (State B m) op q).
Proof.
  intros a c' M c A B m op q Own (ND & Bel & Rep & Dis & Sp).
  cbn [client blocks memory next] in ND, Bel, Rep, Dis, Sp.
  assert (Old : forall x cl, In (x, cl) (update a c' M) -> owned x = true -> In (x, cl) M).
  { intros x cl I Ox. apply (in_update_other a c' x cl M I). intros ->. rewrite Own in Ox. discriminate. }
  unfold NativeUnrBufferAgreement.kept. cbn [client blocks memory next].
  split; [rewrite keys_update; exact ND|]. split; [|split; [|split]].
  4: { intros x cl t data n cap I Ox. exact (Sp x cl t data n cap (Old x cl I Ox) Ox). }
  - intros x cl I. assert (Ix : In x (map fst M)) by (rewrite <- (keys_update a c' M); exact (in_map fst _ _ I)).
    apply in_map_iff in Ix as ([x' cl'] & Ex & I'). cbn [fst] in Ex. subst x'. exact (Bel x cl' I').
  - intros x cl I Ox. destruct (Rep x cl (Old x cl I Ox) Ox) as (t & data & xs & cap & H).
    exists t, data, xs, cap. unfold buffer_at in *. cbn [client blocks memory next] in *.
    rewrite lookup_update_other; [exact H|]. intros ->. rewrite Own in Ox. discriminate.
  - intros x y cx cy t t' b n n' k k' Ix Iy Ox Oy.
    exact (Dis x y cx cy t t' b n n' k k' (Old x cx Ix Ox) (Old y cy Iy Oy) Ox Oy).
Qed.
Theorem assigned_kept : forall b h p v h', kept h -> owned (root p) = false ->
  assigned b h p v = Some h' -> kept h'.
Proof.
  intros b [[M c] A [B m] op q] p v h' K Own. rewrite (assigned_plain b _ p v Own).
  cbn [spot_assign client autos blocks operation asked memory next]. unfold assign.
  destruct (lookup (root p) M) as [cl|]; [|discriminate]. destruct (current p cl); [|discriminate].
  destruct (path_set (NativeCxxValue.path p) v (contents cl)) as [w|]; [|discriminate].
  intros Eq. injection Eq as <-. exact (kept_other _ _ M c A B m op q Own K).
Qed.

(* A write into a live element. In the sequence client code sees and in the
   storage that holds it the same element is replaced, or neither is. *)
Lemma update_same : forall a c (M : list (nat * cell)), lookup a M = Some c -> update a c M = M.
Proof.
  intros a c M. induction M as [|[b d] M IH]; intros H; [reflexivity|]. cbn [lookup] in H. cbn [update].
  destruct (Nat.eqb_spec a b) as [->|Ne]; [injection H as ->; reflexivity | f_equal; exact (IH H)].
Qed.
Lemma list_set_inside : forall (A : Type) i (a : A) xs ys, i < List.length xs ->
  exists xs', list_set i a xs = Some xs' /\ List.length xs' = List.length xs /\
    list_set i a (xs ++ ys) = Some (xs' ++ ys).
Proof.
  intros A i. induction i as [|i IH]; intros a xs ys Lt; (destruct xs as [|x xs]; [cbn [List.length] in Lt; lia|]).
  - exists (a :: xs). repeat split.
  - cbn [List.length] in Lt. destruct (IH a xs ys ltac:(lia)) as (xs' & S1 & Len & S2).
    exists (x :: xs'). cbn [list_set app List.length]. rewrite S1, S2, Len. repeat split.
Qed.
Lemma element_set : forall t xs ys i rest v, i < List.length xs ->
  match path_set (PIdx i :: rest) v (VVec t xs) with
  | Some w => exists xs', w = VVec t xs' /\ List.length xs' = List.length xs /\
      path_set (PIdx i :: rest) v (VVec t (xs ++ ys)) = Some (VVec t (xs' ++ ys))
  | None => path_set (PIdx i :: rest) v (VVec t (xs ++ ys)) = None
  end.
Proof.
  intros t xs ys i rest v Lt. cbn [path_set step_get step_set]. rewrite (nth_error_app1 xs ys Lt).
  destruct (nth_error xs i) as [u|] eqn:Nu; [|apply nth_error_None in Nu; lia].
  destruct (path_set rest v u) as [u'|]; [|reflexivity].
  destruct (list_set_inside _ i u' xs ys Lt) as (xs' & S1 & Len & S2). rewrite S1, S2. cbn [option_map].
  exists xs'. split; [reflexivity|]. split; [exact Len | reflexivity].
Qed.
(* Every cell that holds a buffer shows a sequence of settled elements. *)
Lemma kept_settled : forall h a g t zs, kept h -> owned a = true ->
  lookup a (memory (view h)) = Some (Cell g (VVec t zs)) -> Forall (settled L t) zs.
Proof.
  intros h a g t zs K Own Lv. pose proof K as (_ & _ & Rep & _).
  rewrite view_lookup in Lv. destruct (lookup a (memory (client h))) as [cl|] eqn:Lc; [|discriminate Lv].
  destruct (Rep a cl (lookup_in _ _ _ Lc) Own) as (t' & data & xs & cap & H).
  pose proof (view_buffer E owned t' a _ data xs cap h Own H) as Vb. rewrite view_lookup, Lc in Vb.
  cbn [option_map] in Lv, Vb. rewrite Vb in Lv. injection Lv as _ <- <-.
  destruct H as (_ & _ & _ & Stl & _). exact Stl.
Qed.

(* The write lemma for an element. At a place inside a cell that holds a
   buffer the host's write is the write of source_host on the view: it
   fails where that fails, and the view of its result is that result. It
   keeps the invariant if the elements the cell then shows are settled,
   and by `kept_settled` only then. *)
Theorem assigned_inside : forall b h p v, kept h -> owned (root p) = true -> NativeCxxValue.path p <> [] ->
  match assign b (memory (view h)) p v with
  | None => assigned b h p v = None
  | Some M' => exists h', assigned b h p v = Some h' /\ view h' = State M' (next (view h)) /\
      ((forall g t zs, lookup (root p) M' = Some (Cell g (VVec t zs)) -> Forall (settled L t) zs) -> kept h')
  end.
Proof.
  intros b [[M c] A [B m] op q] p v K Own Ne. set (h := HStore (State M c) A (State B m) op q) in *.
  destruct (lookup (root p) M) as [[g hv]|] eqn:Lc.
  2: { assert (Av : assign b (memory (view h)) p v = None).
       { unfold assign. rewrite view_lookup. subst h. cbn [client memory]. rewrite Lc. reflexivity. }
       rewrite Av. unfold assigned, resolve. subst h. cbn [client memory]. rewrite Lc. reflexivity. }
  destruct (current p (Cell g hv)) eqn:Cur.
  2: { assert (Av : assign b (memory (view h)) p v = None).
       { unfold assign. rewrite view_lookup. subst h. cbn [client blocks memory]. rewrite Lc. cbn [option_map].
         change (current p (seen B (root p) (Cell g hv))) with (current p (Cell g hv)). rewrite Cur. reflexivity. }
       rewrite Av. unfold assigned, resolve. subst h. cbn [client memory]. rewrite Lc, Cur. reflexivity. }
  pose proof K as (ND & _ & Rep & _).
  destruct (Rep (root p) (Cell g hv) (lookup_in _ _ _ Lc) Own) as (t & data & xs & cap & H).
  cbn [generation] in H.
  pose proof (kept_content E owned h (root p) (Cell g hv) t g data xs cap K Own (lookup_in _ _ _ Lc) H) as Ecl.
  cbn [contents] in Ecl. subst hv.
  pose proof (view_buffer E owned t (root p) g data xs cap h Own H) as Vb.
  pose proof H as (_ & Le & Fit & _ & Hd). cbn [blocks memory next] in Hd.
  (* The write of source_host, on the sequence. *)
  assert (Av : assign b (memory (view h)) p v =
               match path_set (NativeCxxValue.path p) v (VVec t xs) with
               | Some w => Some (update (root p) (Cell (if b then S g else g) w) (memory (view h)))
               | None => None
               end).
  { unfold assign. rewrite Vb.
    change (current p (Cell g (VVec t xs))) with (current p (Cell g (header F t data (List.length xs) cap))).
    rewrite Cur. reflexivity. }
  rewrite Av. clear Av.
  (* Where the host finds the place. *)
  assert (Rs : resolve F owned h p =
               match NativeCxxValue.path p with
               | [] => Some (Raw p)
               | PIdx i :: rest =>
                   match data with
                   | Some bk => if Nat.ltb i (List.length xs) then Some (Slot (Place bk None (PIdx i :: rest))) else None
                   | None => None
                   end
               | _ :: _ => None
               end).
  { unfold resolve. subst h. cbn [client blocks memory]. rewrite Lc, Cur, Own. cbn [contents].
    rewrite (sequence_represented B t data xs cap); [|destruct data; [exact (proj2 Hd) | exact Hd] | exact Le].
    rewrite header_parts_header, Nat2Z.id. destruct (NativeCxxValue.path p) as [|[] rest]; reflexivity. }
  unfold assigned. rewrite Rs. clear Rs.
  destruct (NativeCxxValue.path p) as [|st rest] eqn:Pp; [exfalso; exact (Ne eq_refl)|].
  destruct st as [f|j|i| | | |j| ]; try reflexivity.
  destruct data as [bk|].
  2: { subst cap. destruct xs; [|cbn [List.length] in Le; lia]. destruct i; reflexivity. }
  destruct Hd as (Ltb & gb & Hb).
  change (bk < m) in Ltb. change (lookup bk B = Some (Cell gb (slots t xs cap))) in Hb.
  destruct (Nat.ltb_spec i (List.length xs)) as [Lt|Ge].
  2: { cbn [path_set step_get]. rewrite (proj2 (nth_error_None xs i) Ge). reflexivity. }
  pose proof (element_set t xs (List.repeat vacant (cap - List.length xs)) i rest v Lt) as Es.
  assert (Wb : spot_assign false h (Slot (Place bk None (PIdx i :: rest))) v =
               match path_set (PIdx i :: rest) v (slots t xs cap) with
               | Some w => Some (HStore (State M c) A (State (update bk (Cell gb w) B) m) op q)
               | None => None
               end).
  { subst h. cbn [spot_assign client autos blocks operation asked memory next]. unfold assign.
    cbn [root version NativeCxxValue.path]. rewrite Hb. cbn [contents generation].
    destruct (path_set (PIdx i :: rest) v (slots t xs cap)); reflexivity. }
  rewrite Wb. clear Wb. unfold slots.
  destruct (path_set (PIdx i :: rest) v (VVec t xs)) as [w|] eqn:Ps; [|rewrite Es; reflexivity].
  destruct Es as (xs' & -> & Len & Es). rewrite Es.
  set (B' := update bk (Cell gb (VVec t (xs' ++ List.repeat vacant (cap - List.length xs)))) B).
  set (g' := if b then S g else g).
  set (hd := header F t (Some bk) (List.length xs) cap) in *.
  assert (Keep : forall b0, Some b0 <> Some bk -> b0 < m -> lookup b0 B' = lookup b0 B).
  { intros b0 Nb _. apply lookup_update_other. intros ->. apply Nb. reflexivity. }
  assert (Hb' : lookup bk B' = Some (Cell gb (slots t xs' cap))).
  { unfold B', slots. rewrite Len. exact (lookup_update_same bk _ B _ Hb). }
  exists (HStore (State (update (root p) (Cell g' hd) M) c) A (State B' m) op q).
  split; [|split].
  - unfold g'. destruct b.
    + unfold renewed. cbn [client memory]. rewrite Lc. cbn [contents spot_assign client autos blocks operation asked memory next].
      unfold assign. cbn [root version NativeCxxValue.path at_cell]. rewrite Lc. reflexivity.
    + rewrite (update_same (root p) (Cell g hd) M Lc). reflexivity.
  - subst h. cbn [next].
    refine (view_renewed owned (root p) (Some bk) g' hd (VVec t xs') M c c A A B m B' m op q op q Own _ Keep _).
    + exact (kept_apart E owned _ t (root p) g (Some bk) xs cap K Own H).
    + unfold hd. rewrite <- Len. apply view_represented; [exists gb; exact Hb' | rewrite Len; exact Le].
  - intros Stl. subst h.
    refine (kept_renewed E owned (root p) t g (Some bk) xs cap (Some bk) g' hd M c c A A B m B' m op q op q
              K Own H _ Keep (Nat.le_refl c) (Nat.le_refl m) _).
    + exists t, xs', cap. split; [|exact (kept_within E owned _ t (root p) g (Some bk) xs cap K Own H)].
      unfold buffer_at. cbn [client blocks memory next].
      rewrite (lookup_update_same (root p) _ M _ Lc). unfold hd. rewrite Len.
      split; [reflexivity|]. split; [exact Le|]. split; [exact Fit|]. split.
      * apply (Stl g'). rewrite view_cells. cbn [client blocks memory].
        rewrite (lookup_update_same (root p) _ _ (Cell g (VVec t xs))); [reflexivity|].
        rewrite <- Vb, view_cells. reflexivity.
      * split; [exact Ltb | exists gb; exact Hb'].
    + intros b0 Eq. left. exact Eq.
Qed.
(* So the host's write is the write of source_host at every place but that
   of a whole buffer. *)
Theorem assigned_shows : forall b h p v, kept h -> owned (root p) = false \/ NativeCxxValue.path p <> [] ->
  option_map view (assigned b h p v) =
  option_map (fun M => State M (next (view h))) (assign b (memory (view h)) p v).
Proof.
  intros b h p v K Ok. destruct (owned (root p)) eqn:Own; [|exact (assigned_view b h p v Own)].
  destruct Ok as [Ok|Ne]; [discriminate Ok|].
  pose proof (assigned_inside b h p v K Own Ne) as H.
  destruct (assign b (memory (view h)) p v) as [M'|]; [|rewrite H; reflexivity].
  destruct H as (h' & -> & Vh & _). cbn [option_map]. rewrite Vh. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The clock. *)
Theorem ticked_view : forall h, view (ticked h) = State (memory (view h)) (S (next (view h))).
Proof. reflexivity. Qed.
Theorem ticked_kept : forall h, kept h -> kept (ticked h).
Proof.
  intros [[M c] A [B m] op q] K.
  exact (kept_later E owned M c (S c) A A B m m op q op q K (Nat.le_succ_diag_r c) (Nat.le_refl m)).
Qed.

(* ------------------------------------------------------------------------ *)
(* The set of buffers may change where no cell is. A cell that ended leaves
   it so, and a name that was never given may join it. *)
Lemma view_owned : forall owned' h, (forall x cl, In (x, cl) (memory (client h)) -> owned' x = owned x) ->
  NativeUnrBufferMachine.view F owned' h = view h.
Proof.
  intros owned' h Same. unfold NativeUnrBufferMachine.view. f_equal. apply map_ext_in. intros [x cl] I.
  unfold seen_cell. cbn [fst snd]. rewrite (Same x cl I). reflexivity.
Qed.
Lemma names_same : forall owned' (M : list (nat * cell)), (forall x cl, In (x, cl) M -> owned' x = owned x) ->
  forall x, In x (map fst M) -> owned' x = owned x.
Proof.
  intros owned' M Same x I. apply in_map_iff in I as ([y cl] & <- & I). exact (Same y cl I).
Qed.
Lemma kept_owned : forall owned' h, (forall x cl, In (x, cl) (memory (client h)) -> owned' x = owned x) ->
  kept h -> NativeUnrBufferAgreement.kept E owned' h.
Proof.
  intros owned' h Same (ND & Bel & Rep & Dis & Sp).
  split; [rewrite (filter_ext_in owned' owned _ (names_same owned' _ Same)); exact ND|]. split; [exact Bel|]. split; [|split].
  - intros x cl I Ox. rewrite (Same x cl I) in Ox. exact (Rep x cl I Ox).
  - intros x y cx cy t t' b n n' k k' Ix Iy Ox Oy. rewrite (Same x cx Ix) in Ox. rewrite (Same y cy Iy) in Oy.
    exact (Dis x y cx cy t t' b n n' k k' Ix Iy Ox Oy).
  - intros x cl t data n cap I Ox. rewrite (Same x cl I) in Ox. exact (Sp x cl t data n cap I Ox).
Qed.
(* A store in which the host holds no buffer. *)
Lemma kept_none : forall h,
  (forall x cl, In (x, cl) (memory (client h)) -> x < next (client h)) ->
  (forall x cl, In (x, cl) (memory (client h)) -> owned x = false) -> kept h.
Proof.
  intros h Bel Plain. split; [|split; [exact Bel | split; [|split]]].
  - rewrite (filter_ext_in owned (fun _ => false)).
    + clear. induction (map fst (memory (client h))) as [|x l IH]; [constructor | exact IH].
    + intros x I. apply in_map_iff in I as ([y cl] & <- & I). exact (Plain y cl I).
  - intros x cl I Ox. rewrite (Plain x cl I) in Ox. discriminate.
  - intros x y cx cy t t' b n n' k k' Ix _ Ox. rewrite (Plain x cx Ix) in Ox. discriminate.
  - intros x cl t data n cap I Ox. rewrite (Plain x cl I) in Ox. discriminate.
Qed.

(* ------------------------------------------------------------------------ *)
(* A cell begins, under the name the counter gives. *)
Definition declared (v : value) (h : hstore) : hstore :=
  HStore (State ((next (client h), Cell 0 v) :: memory (client h)) (S (next (client h)))) (autos h) (blocks h)
    (operation h) (asked h).

(* Under a set of buffers that differs from `owned` at the new name only. *)
Lemma view_declared : forall owned' v w h,
  (forall x cl, In (x, cl) (memory (client h)) -> x < next (client h)) ->
  (forall x, x < next (client h) -> owned' x = owned x) ->
  (if owned' (next (client h)) then shown F (memory (blocks h)) v else v) = w ->
  NativeUnrBufferMachine.view F owned' (declared v h) =
  State ((next (view h), Cell 0 w) :: memory (view h)) (S (next (view h))).
Proof.
  intros owned' v w h Bel Same <-. unfold NativeUnrBufferMachine.view, declared, seen_cell.
  cbn [client blocks memory next map fst snd generation contents]. f_equal. f_equal.
  apply map_ext_in. intros [x cl] I. cbn [fst snd]. rewrite (Same x (Bel x cl I)). reflexivity.
Qed.
Lemma kept_declared : forall owned' v h, kept h ->
  (forall x, x < next (client h) -> owned' x = owned x) ->
  (owned' (next (client h)) = true -> exists t, v = header F t None 0 0) ->
  NativeUnrBufferAgreement.kept E owned' (declared v h).
Proof.
  intros owned' v [[M c] A [B m] op q] (ND & Bel & Rep & Dis & Sp) Same New.
  cbn [client blocks memory next] in ND, Bel, Rep, Dis, Sp, Same, New.
  unfold NativeUnrBufferAgreement.kept, declared. cbn [client blocks memory next autos operation asked map fst].
  split; [|split; [|split; [|split]]].
  5: { (* A buffer begins without storage; the others are as they were. *)
       intros x cl t data n cap [Eq|I] Ox Hx.
       - injection Eq as <- <-. destruct (New Ox) as (t0 & ->). cbn [contents] in Hx.
         destruct (header_capacity _ _ _ _ _ _ _ _ Hx) as (_ & <-). left. reflexivity.
       - pose proof (Bel x cl I) as Lt. rewrite (Same x Lt) in Ox. exact (Sp x cl t data n cap I Ox Hx). }
  - assert (Rest : NoDup (filter owned' (map fst M))).
    { rewrite (filter_ext_in owned' owned); [exact ND|]. intros x I. apply in_map_iff in I as ([y cl] & <- & I).
      exact (Same y (Bel y cl I)). }
    cbn [filter]. destruct (owned' c); [|exact Rest]. constructor; [|exact Rest].
    intros I. apply filter_In in I as [I _]. apply in_map_iff in I as ([x cl] & Ex & I). cbn [fst] in Ex. subst x.
    pose proof (Bel c cl I). lia.
  - intros x cl [Eq|I]; [injection Eq as <- _; lia | pose proof (Bel x cl I); lia].
  - intros x cl [Eq|I] Ox.
    + injection Eq as <- <-. destruct (New Ox) as (t & ->). exists t, None, [], 0. cbn [generation].
      apply buffer_at_fresh. cbn [client memory lookup]. rewrite Nat.eqb_refl. reflexivity.
    + pose proof (Bel x cl I) as Lt. rewrite (Same x Lt) in Ox.
      destruct (Rep x cl I Ox) as (t & data & xs & cap & H). exists t, data, xs, cap.
      unfold buffer_at in *. cbn [client blocks memory next lookup] in *.
      rewrite (proj2 (Nat.eqb_neq x c)) by lia. exact H.
  - intros x y cx cy t t' b n n' k k' [Ex|Ix] [Ey|Iy] Ox Oy Hx Hy.
    + injection Ex as <- _. injection Ey as <- _. reflexivity.
    + exfalso. injection Ex as <- <-. destruct (New Ox) as (t0 & ->). cbn [contents] in Hx.
      pose proof (header_names _ _ _ _ _ _ _ _ Hx). discriminate.
    + exfalso. injection Ey as <- <-. destruct (New Oy) as (t0 & ->). cbn [contents] in Hy.
      pose proof (header_names _ _ _ _ _ _ _ _ Hy). discriminate.
    + pose proof (Bel x cx Ix) as Lx. pose proof (Bel y cy Iy) as Ly.
      rewrite (Same x Lx) in Ox. rewrite (Same y Ly) in Oy.
      exact (Dis x y cx cy t t' b n n' k k' Ix Iy Ox Oy Hx Hy).
Qed.

(* A cell that holds no buffer begins: the `Begin` of source_host. *)
Theorem declared_view : forall v h, owned (next (client h)) = false ->
  view (declared v h) = State ((next (view h), Cell 0 v) :: memory (view h)) (S (next (view h))).
Proof.
  intros v h Own. unfold NativeUnrBufferMachine.view, declared, seen_cell.
  cbn [client blocks memory next map fst snd generation contents]. rewrite Own. reflexivity.
Qed.
Theorem declared_kept : forall v h, kept h -> owned (next (client h)) = false -> kept (declared v h).
Proof.
  intros v h K Own. apply (kept_declared owned v h K); [intros; reflexivity|].
  intros Ox. rewrite Own in Ox. discriminate.
Qed.
(* A buffer begins: its cell holds what the default constructor returns
   (NativeUnrBufferAgreement.constructor_agrees) and joins the set. Client
   code sees the `Begin` of source_host with the empty sequence. *)
Definition also (a x : nat) : bool := Nat.eqb x a || owned x.
Theorem buffer_declared_view : forall t h, kept h ->
  NativeUnrBufferMachine.view F (also (next (client h))) (declared (header F t None 0 0) h) =
  State ((next (view h), Cell 0 (VVec t [])) :: memory (view h)) (S (next (view h))).
Proof.
  intros t h (_ & Bel & _). apply view_declared; [exact Bel | |].
  - intros x Lt. unfold also. rewrite (proj2 (Nat.eqb_neq x (next (client h)))) by lia. reflexivity.
  - unfold also. rewrite Nat.eqb_refl. cbn [orb]. apply view_constructed.
Qed.
Theorem buffer_declared_kept : forall t h, kept h ->
  NativeUnrBufferAgreement.kept E (also (next (client h))) (declared (header F t None 0 0) h).
Proof.
  intros t h K. apply (kept_declared _ _ h K).
  - intros x Lt. unfold also. rewrite (proj2 (Nat.eqb_neq x (next (client h)))) by lia. reflexivity.
  - intros _. exists t. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The newest cell ends. *)
Definition retired (a : nat) (h : hstore) : option hstore :=
  match release a (client h) with
  | Some s => Some (HStore s (autos h) (blocks h) (operation h) (asked h))
  | None => None
  end.
Lemma retired_head : forall a h, retired a h =
  match memory (client h) with
  | (b, _) :: M =>
      if Nat.eqb a b then Some (HStore (State M (next (client h))) (autos h) (blocks h) (operation h) (asked h))
      else None
  | [] => None
  end.
Proof.
  intros a h. unfold retired, release. destruct (memory (client h)) as [|[b cl] M]; [reflexivity|].
  destruct (Nat.eqb a b); reflexivity.
Qed.
(* It is the `release` of source_host, and fails where that fails. *)
Theorem retired_view : forall a h, option_map view (retired a h) = release a (view h).
Proof.
  intros a [[M c] A B op q]. rewrite retired_head. unfold release, NativeUnrBufferMachine.view.
  cbn [client blocks memory next autos operation asked]. destruct M as [|[b cl] M]; [reflexivity|].
  cbn [map seen_cell fst]. destruct (Nat.eqb a b); reflexivity.
Qed.
(* The invariant without the newest cell, where the storage of the buffers
   that stay is as it was. *)
Lemma kept_tail : forall a cl M c A A' B B' m op q op' q',
  kept (HStore (State ((a, cl) :: M) c) A (State B m) op q) ->
  (forall x cx t b n k, In (x, cx) M -> owned x = true -> contents cx = header F t (Some b) n k ->
     lookup b B' = lookup b B) ->
  kept (HStore (State M c) A' (State B' m) op' q').
Proof.
  intros a cl M c A A' B B' m op q op' q' K Keep. pose proof K as (ND & Bel & Rep & Dis & Sp).
  cbn [client blocks memory next map fst filter] in ND, Bel, Rep, Dis, Sp.
  assert (Other : forall x cx, In (x, cx) M -> owned x = true -> x <> a).
  { intros x cx I Ox ->. rewrite Ox in ND. inversion ND as [|? ? Nin _]; subst.
    apply Nin. apply filter_In. split; [exact (in_map fst _ _ I) | exact Ox]. }
  assert (ND' : NoDup (filter owned (map fst M))).
  { destruct (owned a); [inversion ND; assumption | exact ND]. }
  unfold NativeUnrBufferAgreement.kept. cbn [client blocks memory next].
  split; [exact ND'|]. split; [intros x cx I; exact (Bel x cx (or_intror I))|]. split; [|split].
  3: { intros x cx t data n cap I. exact (Sp x cx t data n cap (or_intror I)). }
  - intros x cx I Ox. destruct (Rep x cx (or_intror I) Ox) as (t & data & xs & cap & H).
    pose proof (kept_content E owned _ x cx t _ data xs cap K Ox (or_intror I) H) as Ecx.
    exists t, data, xs, cap. destruct H as (Hc & Le & Fit & Sx & Hd). cbn [client blocks memory next lookup] in Hc, Hd.
    rewrite (proj2 (Nat.eqb_neq x a) (Other x cx I Ox)) in Hc.
    unfold buffer_at. cbn [client blocks memory next].
    split; [exact Hc|]. split; [exact Le|]. split; [exact Fit|]. split; [exact Sx|].
    destruct data as [b|]; [|exact Hd]. destruct Hd as (Lt & gb & Hb). split; [exact Lt|]. exists gb.
    rewrite (Keep x cx t b _ _ I Ox Ecx). exact Hb.
  - intros x y cx cy t t' b n n' k k' Ix Iy. exact (Dis x y cx cy t t' b n n' k k' (or_intror Ix) (or_intror Iy)).
Qed.
Theorem retired_kept : forall a h h', kept h -> retired a h = Some h' -> kept h'.
Proof.
  intros a [[M c] A [B m] op q] h' K. rewrite retired_head. cbn [client blocks memory next autos operation asked].
  destruct M as [|[b cl] M]; [discriminate|]. destruct (Nat.eqb a b); [|discriminate].
  intros Eq. injection Eq as <-. apply (kept_tail b cl M c A A B B m op q op q K). intros. reflexivity.
Qed.

(* A buffer ends: its destructor runs, then its cell ends. Where source_host
   ends the cell, the host ends it too, the other cells show what they
   showed, and the invariant holds of what is left. Where source_host
   cannot end the cell (it is not the newest), neither can the host. *)
Theorem destructor_ends : forall t a g data xs cap h, kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  does (member_call F 88 false false false (at_cell a) []) h (fun ns h' res =>
    res = Normal (HVal VUnit) /\
    match release a (view h) with
    | Some s => exists h'', retired a h' = Some h'' /\ view h'' = s /\ kept h''
    | None => retired a h' = None
    end).
Proof.
  intros t a g data xs cap [[M c] A [B m] op q] K Own H.
  pose proof (kept_apart E owned _ t a g data xs cap K Own H) as (ND & Apart).
  pose proof K as (_ & _ & _ & Dis & _). cbn [client blocks memory next] in ND, Apart, Dis.
  eapply bwp_mono; [exact (destructor_contract E t a g data xs cap M c A B m op q H)|].
  intros ns h' res (_ & -> & ->). split; [reflexivity|].
  rewrite <- retired_view, !retired_head. cbn [client blocks memory next autos operation asked].
  destruct M as [|[b cl] M0]; [reflexivity|]. cbn [put].
  destruct (Nat.eqb a b) eqn:Eab; cbv beta iota; rewrite ?Eab; [|reflexivity].
  apply Nat.eqb_eq in Eab. subst b.
  set (B' := match data with Some b0 => drop b0 B | None => B end).
  assert (Keep : forall b', Some b' <> data -> lookup b' B' = lookup b' B).
  { intros b' Nb. unfold B'. destruct data as [b0|]; [|reflexivity]. apply lookup_drop_other.
    intros ->. apply Nb. reflexivity. }
  pose proof (kept_content E owned _ a cl t g data xs cap K Own (or_introl eq_refl) H) as Ecl.
  pose proof (once_head _ _ _ ND) as Nin.
  assert (Other : forall x cx, In (x, cx) M0 -> x <> a).
  { intros x cx I ->. apply Nin. exact (in_map fst _ _ I). }
  eexists. split; [reflexivity|]. split.
  - cbn [option_map]. unfold NativeUnrBufferMachine.view. cbn [client blocks memory next]. f_equal.
    apply map_ext_in. intros [x cx] I.
    change ((x, seen B' x cx) = (x, seen B x cx)). f_equal.
    exact (Apart x cx (or_intror I) (Other x cx I) B' (fun b' Nb _ => Keep b' Nb)).
  - apply (kept_tail a cl M0 c A A B B' m op q op q K). intros x cx tx b0 n k I Ox Ecx. apply Keep.
    intros Ed. apply (Other x cx I). rewrite <- Ed in Ecl.
    exact (Dis x a cx cl tx t b0 n _ k _ (or_intror I) (or_introl eq_refl) Ox Own Ecx Ecl).
Qed.

End Client.
