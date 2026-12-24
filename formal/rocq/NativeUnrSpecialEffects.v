(* What a move and an assignment leave of a store, as relations that can be put
   one after the other.

   `leaves l u h h'`: h' is h with u for the object at l. `exchanged l u m w B h
   h'`: h' is h with u at l and w at m and without the cells B, the end of an
   assignment to the object at l, which owned B, from the one at m. In both the
   names of some automatic objects are used up. They compose (`leaves_then`,
   `exchanged_then`), and what is left of a part is left of the whole
   (`leaves_part`, `exchanged_part`). `topped k v g h` is h under one automatic
   object that holds v: what a run does to older objects it does under it
   (`leaves_topped`, `exchanged_topped`), and its end gives h back
   (`popped_topped`). *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic
  NativeCxxHeap NativeCxxHeapLogic NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require NativeCxxFrames.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues
  NativeUnrSpecialStores NativeUnrSpecialEnd NativeUnrSpecialCopy.
Import ListNotations.
Local Open Scope list_scope.
Local Abbreviation path := NativeCxxValue.path.

(* ------------------------------------------------------------------------ *)
(* Writing back what was read changes nothing. *)
Lemma field_set_same : forall f fs v, field_get f fs = Some v -> field_set f v fs = Some fs.
Proof.
  intros f fs v. induction fs as [|[g x] fs IH]; intros G; [discriminate|]. cbn [field_get field_set] in *.
  destruct (Pos.eqb f g); [injection G as ->; reflexivity | rewrite (IH G); reflexivity].
Qed.
Lemma entry_set_same : forall A (l : list A) i x, nth_error l i = Some x -> list_set i x l = Some l.
Proof.
  intros A l. induction l as [|y l IH]; intros [|i] x N; try discriminate; cbn [nth_error list_set] in *;
    [injection N as ->; reflexivity | rewrite (IH i x N); reflexivity].
Qed.
Lemma step_set_same : forall st v u, step_get st v = Some u -> step_set st u v = Some v.
Proof.
  intros st v u G. destruct st as [f|i|i| | | |i|]; destruct v as [k z|e z|s|c fs|t xs|t [x|]|t e [|] x|x|j x|[x|]|o|o k z rs|p|p|p j n|p j|c|xs| | |k];
    try discriminate G; cbn [step_get step_set] in *.
  - rewrite (field_set_same _ _ _ G). reflexivity.
  - destruct (Nat.eqb i j); [injection G as ->; reflexivity | discriminate].
  - rewrite (entry_set_same _ _ _ _ G). reflexivity.
  - injection G as ->. reflexivity.
  - injection G as ->. reflexivity.
  - injection G as ->. reflexivity.
  - injection G as ->. reflexivity.
  - destruct (nth_error rs i) as [[a b]|] eqn:N; [|discriminate]. injection G as <-. unfold VPair. cbn [fst snd].
    rewrite (entry_set_same _ _ _ _ N). reflexivity.
Qed.
Lemma path_set_same : forall p v u, path_get p v = Some u -> path_set p u v = Some v.
Proof.
  induction p as [|st p IH]; intros v u G; cbn [path_get path_set] in *; [injection G as ->; reflexivity|].
  destruct (step_get st v) as [x|] eqn:S; [|discriminate]. rewrite (IH _ _ G). exact (step_set_same _ _ _ S).
Qed.
Theorem putting_same : forall h l v, spot_fetch h l = Some v -> version (spot_place l) = None -> putting 0 l v h = Some h.
Proof.
  intros h l v F V. rewrite fetch_is in F. destruct (fetch_inv _ _ _ F V) as (g & x & L & G). unfold putting.
  rewrite (rewritten_intro 0 _ _ _ g x x L V (path_set_same _ _ _ G)). cbn [Nat.add].
  rewrite (NativeCxxFrames.update_self _ _ _ L), with_same. reflexivity.
Qed.

(* A member in the middle of an object. *)
Lemma field_get_middle : forall f pre post v, ~ In f (map fst pre) -> field_get f (pre ++ (f, v) :: post) = Some v.
Proof.
  intros f pre post v. induction pre as [|[g x] pre IH]; intros N; cbn [app field_get]; [rewrite Pos.eqb_refl; reflexivity|].
  destruct (Pos.eqb_spec f g) as [->|_]; [destruct N; left; reflexivity|]. apply IH. intros I0. apply N. right. exact I0.
Qed.
Lemma field_set_middle : forall f pre post v u, ~ In f (map fst pre) ->
  field_set f u (pre ++ (f, v) :: post) = Some (pre ++ (f, u) :: post).
Proof.
  intros f pre post v u. induction pre as [|[g x] pre IH]; intros N; cbn [app field_set]; [rewrite Pos.eqb_refl; reflexivity|].
  destruct (Pos.eqb_spec f g) as [->|_]; [destruct N; left; reflexivity|]. rewrite IH; [reflexivity|]. intros I0. apply N. right. exact I0.
Qed.
Lemma middle_once : forall f (pre post : list (sym * value)) (v : value), NoDup (map fst (pre ++ (f, v) :: post)) -> ~ In f (map fst pre).
Proof.
  intros f pre post v N. rewrite map_app in N. cbn [map fst] in N. apply NoDup_remove_2 in N. intros I0. apply N, in_or_app. left. exact I0.
Qed.
Lemma middle_names : forall f (pre post : list (sym * value)) (v u : value),
  map fst (pre ++ (f, u) :: post) = map fst (pre ++ (f, v) :: post).
Proof. intros f pre post v u. rewrite !map_app. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* One object replaced. *)
Definition leaves (l : spot) (u : value) (h h' : hstore) : Prop :=
  exists n k h1, putting n l u h = Some h1 /\ h' = later k h1.
Lemma later_zero : forall h, later 0 h = h.
Proof. intros [C [A n] B op q]. reflexivity. Qed.
Lemma settled_later : forall k h l v, settled_at h l v -> settled_at (later k h) l v.
Proof. intros k h l v S. apply (aged_settled h); [apply aged_later; exists k; reflexivity | exact S]. Qed.
Lemma settled_other : forall n h l m u w h', putting n l u h = Some h' -> version (spot_place l) = None -> distinct l m ->
  settled_at h m w -> settled_at h' m w.
Proof.
  intros n h l m u w h' P V D (F & S & O & W). split; [rewrite (putting_other _ _ _ _ _ _ P V W D); exact F|]. split; [exact S|].
  split; [rewrite (proj1 (putting_clocks _ _ _ _ _ P)); exact O | exact W].
Qed.
Lemma settled_without : forall X h l v, aside l X -> settled_at h l v -> settled_at (without X h) l v.
Proof. intros X h l v A (F & S & O & V). split; [rewrite (fetch_without _ _ _ A); exact F|]. split; [exact S|]. split; [exact O | exact V]. Qed.

Lemma leaves_put : forall n l u h h', putting n l u h = Some h' -> leaves l u h h'.
Proof. intros n l u h h' P. exists n, 0, h'. split; [exact P | symmetry; apply later_zero]. Qed.
Lemma leaves_here : forall h l u, settled_at h l u -> leaves l u h h.
Proof. intros h l u (F & _ & _ & V). exact (leaves_put 0 l u h h (putting_same h l u F V)). Qed.
Lemma leaves_later : forall k l u h h', leaves l u h h' -> leaves l u h (later k h').
Proof. intros k l u h h' (n & j & a & P & ->). exists n, (k + j), a. split; [exact P | apply later_later]. Qed.
Lemma leaves_then : forall l u w h h1 h2, version (spot_place l) = None -> leaves l u h h1 -> leaves l w h1 h2 -> leaves l w h h2.
Proof.
  intros l u w h h1 h2 V (n & k & a & P1 & ->) (m & j & b & P2 & ->). rewrite putting_later in P2.
  destruct (putting m l w a) as [b'|] eqn:P3; [|discriminate]. injection P2 as <-.
  rewrite (putting_again _ _ _ _ _ _ _ V P1) in P3. exists (m + n), (j + k), b'. split; [exact P3 | apply later_later].
Qed.
Lemma leaves_part : forall h l v st o u w h', settled_at h l v -> step_get st v = Some o -> step_set st u v = Some w ->
  leaves (part_spot l st) u h h' -> leaves l w h h'.
Proof.
  intros h l v st o u w h' (F & _ & _ & V) G S (n & k & a & P & ->). rewrite (putting_part n l st u v h F V) in P by congruence.
  rewrite S in P. exists n, k, a. split; [exact P | reflexivity].
Qed.
Lemma leaves_member : forall h l c fs f o u gs h', settled_at h l (VObj c fs) -> field_get f fs = Some o -> field_set f u fs = Some gs ->
  leaves (member_spot l f) u h h' -> leaves l (VObj c gs) h h'.
Proof.
  intros h l c fs f o u gs h' S G Gs L. rewrite member_part in L. apply (leaves_part h l (VObj c fs) (PField f) o u (VObj c gs) h' S G); [|exact L].
  cbn [step_set]. rewrite Gs. reflexivity.
Qed.
Lemma leaves_settled : forall h l o u h', settled_at h l o -> fits o u -> leaves l u h h' -> settled_at h' l u.
Proof. intros h l o u h' S Ft (n & k & a & P & ->). apply settled_later. exact (settled_put _ _ _ _ _ _ S Ft P). Qed.
Lemma leaves_members : forall h l c olds news h', settled_at h l (VObj c olds) -> leaves l (VObj c news) h h' ->
  map fst news = map fst olds -> settled_at h' l (VObj c news).
Proof. intros h l c olds news h' S L N. exact (leaves_settled h l _ _ h' S (fits_members c olds news N) L). Qed.
Lemma leaves_other : forall h l m u w h', leaves l u h h' -> version (spot_place l) = None -> distinct l m ->
  settled_at h m w -> settled_at h' m w.
Proof. intros h l m u w h' (n & k & a & P & ->) V D S. apply settled_later. exact (settled_other _ _ _ _ _ _ _ P V D S). Qed.
Lemma leaves_numbered : forall h l u h', leaves l u h h' -> version (spot_place l) = None -> numbered h -> numbered h'.
Proof. intros h l u h' (n & k & a & P & ->) V N. exact (numbered_putting _ _ _ _ _ P V N). Qed.
Lemma leaves_clocks : forall h l u h', leaves l u h h' ->
  next (autos h) <= next (autos h') /\ next (blocks h') = next (blocks h) /\ next (client h') = next (client h) /\
  operation h' = operation h /\ asked h' = asked h.
Proof.
  intros h l u h' (n & k & a & P & ->). destruct (putting_clocks _ _ _ _ _ P) as (A & B & C & D & F).
  cbn [later autos blocks client operation asked next]. rewrite A, B, C, D, F. repeat split; lia.
Qed.
(* In the words of the statements. *)
Lemma leaves_put_at : forall l u h h', version (spot_place l) = None -> leaves l u h h' ->
  exists h1, put_at l u h h1 /\ aged h1 h'.
Proof.
  intros l u h h' V (n & k & a & P & ->). exists a. split; [apply (put_at_is _ _ _ _ V); exists n; exact P | apply aged_later; exists k; reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
(* The storage after a write elsewhere. *)
Lemma putting_cells : forall n l u h h' X a, putting n l u h = Some h' -> version (spot_place l) = None -> aside l X -> In a X ->
  lookup a (memory (blocks h')) = lookup a (memory (blocks h)).
Proof.
  intros n l u h h' X a P V A I0. destruct (putting_some _ _ _ _ _ P) as (M & R & ->). destruct (kind l) eqn:K; try reflexivity.
  destruct (rewritten_inv _ _ _ _ _ R V) as (g & x & y & _ & _ & ->). cbn [with_heap blocks memory heap_of].
  apply lookup_update_other. intros ->. exact (aside_root _ _ A K I0).
Qed.
Lemma leaves_cells : forall l u h h' X a, leaves l u h h' -> version (spot_place l) = None -> aside l X -> In a X ->
  lookup a (memory (blocks h')) = lookup a (memory (blocks h)).
Proof. intros l u h h' X a (n & k & b & P & ->) V A I0. exact (putting_cells _ _ _ _ _ _ _ P V A I0). Qed.

(* ------------------------------------------------------------------------ *)
(* Two objects replaced and some cells given back. *)
Definition exchanged (l : spot) (u : value) (m : spot) (w : value) (B : list nat) (h h' : hstore) : Prop :=
  exists n j k h1 h2, putting n m w h = Some h1 /\ putting j l u h1 = Some h2 /\ h' = later k (without B h2).
Lemma exchanged_then : forall l m u1 u2 w1 w2 B1 B2 h h1 h2, version (spot_place l) = None -> version (spot_place m) = None ->
  distinct l m -> aside l B1 -> aside m B1 ->
  exchanged l u1 m w1 B1 h h1 -> exchanged l u2 m w2 B2 h1 h2 -> exchanged l u2 m w2 (B1 ++ B2) h h2.
Proof.
  intros l m u1 u2 w1 w2 B1 B2 h h1 h2 V W D Al Am (n1 & j1 & k1 & a1 & a2 & P1 & P2 & ->) (n2 & j2 & k2 & b1 & b2 & Q1 & Q2 & ->).
  rewrite putting_later, (putting_without _ _ _ _ _ Am) in Q1.
  destruct (putting n2 m w2 a2) as [a3|] eqn:P3; [|discriminate]. injection Q1 as <-.
  rewrite putting_later, (putting_without _ _ _ _ _ Al) in Q2.
  destruct (putting j2 l u2 a3) as [a4|] eqn:P4; [|discriminate]. injection Q2 as <-.
  destruct (putting_swap j1 n2 l m u1 w2 a1 a2 a3 V W D P2 P3) as (a2' & P2' & P3').
  rewrite (putting_again _ _ _ _ _ _ _ W P1) in P2'. rewrite (putting_again _ _ _ _ _ _ _ V P3') in P4.
  exists (n2 + n1), (j2 + j1), (k2 + k1), a2', a4. split; [exact P2'|]. split; [exact P4|].
  rewrite <- later_without, later_later, without_without. reflexivity.
Qed.
Lemma exchanged_left : forall h l m u w h', settled_at h l u -> version (spot_place m) = None -> distinct l m -> leaves m w h h' ->
  exchanged l u m w [] h h'.
Proof.
  intros h l m u w h' S W D (n & k & a & P & ->). exists n, 0, k, a, a. split; [exact P|].
  destruct (settled_other _ _ _ _ _ _ _ P W (distinct_sym _ _ D) S) as (F & _ & _ & V).
  split; [exact (putting_same _ _ _ F V) | rewrite without_nil; reflexivity].
Qed.
Lemma exchanged_right : forall h l m u w h', settled_at h m w -> leaves l u h h' -> exchanged l u m w [] h h'.
Proof.
  intros h l m u w h' (F & _ & _ & W) (n & k & a & P & ->). exists 0, n, k, h, a. split; [exact (putting_same _ _ _ F W)|].
  split; [exact P | rewrite without_nil; reflexivity].
Qed.
Lemma exchanged_settled : forall h l m o p u w B h', settled_at h l o -> settled_at h m p -> fits o u -> fits p w -> distinct l m ->
  aside l B -> aside m B -> exchanged l u m w B h h' -> settled_at h' l u /\ settled_at h' m w.
Proof.
  intros h l m o p u w B h' Sl Sm Fu Fw D Al Am (n & j & k & a & b & P & Q & ->).
  pose proof (proj2 (proj2 (proj2 Sl))) as V. pose proof (proj2 (proj2 (proj2 Sm))) as W.
  pose proof (settled_other _ _ _ _ _ _ _ P W (distinct_sym _ _ D) Sl) as Sl1. pose proof (settled_put _ _ _ _ _ _ Sm Fw P) as Sm1.
  split; apply settled_later.
  - exact (settled_without _ _ _ _ Al (settled_put _ _ _ _ _ _ Sl1 Fu Q)).
  - exact (settled_without _ _ _ _ Am (settled_other _ _ _ _ _ _ _ Q V D Sm1)).
Qed.
Lemma exchanged_part : forall h l m vl vm st st' ol om u w ul um B h', settled_at h l vl -> settled_at h m vm -> distinct l m ->
  step_get st vl = Some ol -> step_set st u vl = Some ul -> step_get st' vm = Some om -> step_set st' w vm = Some um ->
  exchanged (part_spot l st) u (part_spot m st') w B h h' -> exchanged l ul m um B h h'.
Proof.
  intros h l m vl vm st st' ol om u w ul um B h' Sl Sm D Gl Pl Gm Pm (n & j & k & a & b & P & Q & ->).
  destruct Sm as (Fm & _ & _ & W). rewrite (putting_part n m st' w vm h Fm W) in P by congruence. rewrite Pm in P.
  destruct (settled_other _ _ _ _ _ _ _ P W (distinct_sym _ _ D) Sl) as (Fl & _ & _ & V).
  rewrite (putting_part j l st u vl a Fl V) in Q by congruence. rewrite Pl in Q. exists n, j, k, a, b. auto.
Qed.
Lemma exchanged_member : forall h l m c d fs gs f g ol om u w fs' gs' B h', settled_at h l (VObj c fs) -> settled_at h m (VObj d gs) ->
  distinct l m -> field_get f fs = Some ol -> field_set f u fs = Some fs' -> field_get g gs = Some om -> field_set g w gs = Some gs' ->
  exchanged (member_spot l f) u (member_spot m g) w B h h' -> exchanged l (VObj c fs') m (VObj d gs') B h h'.
Proof.
  intros h l m c d fs gs f g ol om u w fs' gs' B h' Sl Sm D Gl Pl Gm Pm H. rewrite !member_part in H.
  apply (exchanged_part h l m (VObj c fs) (VObj d gs) (PField f) (PField g) ol om u w (VObj c fs') (VObj d gs') B h' Sl Sm D Gl); [|exact Gm | |exact H];
    cbn [step_set]; [rewrite Pl | rewrite Pm]; reflexivity.
Qed.
Lemma exchanged_numbered : forall h l m u w B h', exchanged l u m w B h h' -> version (spot_place l) = None -> version (spot_place m) = None ->
  numbered h -> numbered h'.
Proof.
  intros h l m u w B h' (n & j & k & a & b & P & Q & ->) V W N. apply numbered_later, numbered_without.
  exact (numbered_putting _ _ _ _ _ Q V (numbered_putting _ _ _ _ _ P W N)).
Qed.
Lemma exchanged_cells : forall h l m u w B h' X a, exchanged l u m w B h h' -> version (spot_place l) = None -> version (spot_place m) = None ->
  aside l X -> aside m X -> In a X -> ~ In a B -> lookup a (memory (blocks h')) = lookup a (memory (blocks h)).
Proof.
  intros h l m u w B h' X a (n & j & k & c & b & P & Q & ->) V W Al Am I0 N. cbn [later without blocks memory].
  fold (cleared B (memory (blocks b))). rewrite (lookup_cleared _ _ _ N).
  rewrite (putting_cells _ _ _ _ _ _ _ Q V Al I0). exact (putting_cells _ _ _ _ _ _ _ P W Am I0).
Qed.

(* One object replaced and some cells given back: the end of the assignment of
   a new object. *)
Definition replaces (l : spot) (u : value) (B : list nat) (h h' : hstore) : Prop :=
  exists n k h1, putting n l u h = Some h1 /\ h' = later k (without B h1).
Lemma replaces_leaves : forall l u h h', leaves l u h h' -> replaces l u [] h h'.
Proof. intros l u h h' (n & k & a & P & ->). exists n, k, a. split; [exact P | rewrite without_nil; reflexivity]. Qed.
Lemma replaces_later : forall k l u B h h', replaces l u B h h' -> replaces l u B h (later k h').
Proof. intros k l u B h h' (n & j & a & P & ->). exists n, (k + j), a. split; [exact P | apply later_later]. Qed.
Lemma replaces_then : forall l u w B1 B2 h h1 h2, version (spot_place l) = None -> aside l B1 ->
  replaces l u B1 h h1 -> replaces l w B2 h1 h2 -> replaces l w (B1 ++ B2) h h2.
Proof.
  intros l u w B1 B2 h h1 h2 V A (n & k & a & P1 & ->) (m & j & b & P2 & ->). rewrite putting_later, (putting_without _ _ _ _ _ A) in P2.
  destruct (putting m l w a) as [b'|] eqn:P3; [|discriminate]. injection P2 as <-. rewrite (putting_again _ _ _ _ _ _ _ V P1) in P3.
  exists (m + n), (j + k), b'. split; [exact P3|]. rewrite <- later_without, later_later, without_without. reflexivity.
Qed.
Lemma replaces_member : forall h l c fs f o u gs B h', settled_at h l (VObj c fs) -> field_get f fs = Some o -> field_set f u fs = Some gs ->
  replaces (member_spot l f) u B h h' -> replaces l (VObj c gs) B h h'.
Proof.
  intros h l c fs f o u gs B h' S G Gs (n & k & a & P & ->). rewrite (putting_member n h l c fs f o u S G), Gs in P. exists n, k, a. auto.
Qed.
Lemma replaces_settled : forall h l o u B h', settled_at h l o -> fits o u -> aside l B -> replaces l u B h h' -> settled_at h' l u.
Proof.
  intros h l o u B h' S Ft A (n & k & a & P & ->). apply settled_later. exact (settled_without _ _ _ _ A (settled_put _ _ _ _ _ _ S Ft P)).
Qed.
Lemma replaces_other : forall h l m u w B h', replaces l u B h h' -> version (spot_place l) = None -> distinct l m -> aside m B ->
  settled_at h m w -> settled_at h' m w.
Proof.
  intros h l m u w B h' (n & k & a & P & ->) V D A S. apply settled_later.
  exact (settled_without _ _ _ _ A (settled_other _ _ _ _ _ _ _ P V D S)).
Qed.

(* ------------------------------------------------------------------------ *)
(* A younger automatic object. *)
Definition topped (k : nat) (v : value) (g : nat) (h : hstore) : hstore :=
  HStore (client h) (State ((next (autos h), Cell g v) :: memory (autos h)) (k + S (next (autos h)))) (blocks h) (operation h) (asked h).
Definition top (n : nat) : spot := Auto (at_cell n).
Lemma pushed_topped : forall v h, pushed v h = topped 0 v 0 h.
Proof. reflexivity. Qed.
Lemma later_topped : forall j k v g h, later j (topped k v g h) = topped (j + k) v g h.
Proof. intros j k v g h. unfold later, topped. cbn [client autos blocks memory next operation asked]. rewrite Nat.add_assoc. reflexivity. Qed.
Lemma popped_topped : forall n k v g h, next (autos h) = n -> popped n (topped k v g h) = Some (later (S k) h).
Proof.
  intros n k v g h <-. unfold popped, release, topped, later. cbn [client autos blocks memory next operation asked].
  rewrite Nat.eqb_refl, Nat.add_succ_r. reflexivity.
Qed.
Lemma fetch_topped : forall k v g h l, outer (next (autos h)) l -> spot_fetch (topped k v g h) l = spot_fetch h l.
Proof.
  intros k v g h l O. rewrite !fetch_is. destruct (kind l) eqn:K; try reflexivity. cbn [heap_of topped autos memory].
  unfold fetch. rewrite lookup_cons_ne by (pose proof (outer_root _ _ O K); lia). reflexivity.
Qed.
Lemma settled_topped : forall k v g h l w, settled_at h l w -> settled_at (topped k v g h) l w.
Proof.
  intros k v g h l w (F & S & O & V). split; [rewrite (fetch_topped _ _ _ _ _ O); exact F|]. split; [exact S|]. split; [|exact V].
  apply (outer_le (next (autos h))); [cbn; lia | exact O].
Qed.
Lemma settled_top : forall n k v g h, next (autos h) = n -> settled_at (topped k v g h) (top n) v.
Proof.
  intros n k v g h <-. split; [|split; [reflexivity|]; split; [cbn; lia | reflexivity]].
  rewrite fetch_is. cbn [top kind heap_of topped autos memory spot_place]. unfold fetch. cbn [at_cell root path].
  rewrite lookup_cons_eq. reflexivity.
Qed.
Lemma putting_top : forall n i k u v g h, next (autos h) = n -> putting i (top n) u (topped k v g h) = Some (topped k u (i + g) h).
Proof.
  intros n i k u v g h <-. unfold putting, top, rewritten. cbn [kind spot_place heap_of topped autos memory at_cell root path version].
  rewrite lookup_cons_eq. cbn [current version path_set contents generation]. rewrite update_cons_eq. reflexivity.
Qed.
Lemma putting_topped : forall n l u k v g h, outer (next (autos h)) l ->
  putting n l u (topped k v g h) = option_map (topped k v g) (putting n l u h).
Proof.
  intros n l u k v g h O. unfold putting. destruct (kind l) eqn:K; cbn [heap_of topped autos blocks client memory].
  - pose proof (outer_root _ _ O K) as Lt. unfold rewritten. rewrite lookup_cons_ne by lia.
    destruct (lookup (root (spot_place l)) (memory (autos h))) as [c|]; [|reflexivity].
    destruct (current (spot_place l) c); [|reflexivity]. destruct (path_set _ _ _); [|reflexivity].
    rewrite update_cons_ne by lia. reflexivity.
  - destruct (rewritten _ _ _ _); reflexivity.
  - destruct (rewritten _ _ _ _); reflexivity.
Qed.
Lemma putting_top_member : forall n i k c fs f o u gs g h, next (autos h) = n -> field_get f fs = Some o -> field_set f u fs = Some gs ->
  putting i (member_spot (top n) f) u (topped k (VObj c fs) g h) = Some (topped k (VObj c gs) (i + g) h).
Proof.
  intros n i k c fs f o u gs g h N G S. rewrite (putting_member _ _ _ _ _ f o u (settled_top n k (VObj c fs) g h N) G), S.
  exact (putting_top _ _ _ _ _ _ _ N).
Qed.
Lemma distinct_top : forall h l n, next (autos h) = n -> outer n l -> distinct l (top n).
Proof. intros h l n <- O. exact (newest_distinct h l O). Qed.
Lemma leaves_topped : forall k v g h l u h', outer (next (autos h)) l -> leaves l u (topped k v g h) h' ->
  exists j h1, h' = topped j v g h1 /\ leaves l u h h1 /\ next (autos h1) = next (autos h).
Proof.
  intros k v g h l u h' O (n & i & a & P & ->). rewrite (putting_topped _ _ _ _ _ _ _ O) in P.
  destruct (putting n l u h) as [b|] eqn:Pb; [|discriminate]. injection P as <-. exists (i + k), b. split; [apply later_topped|].
  split; [exact (leaves_put _ _ _ _ _ Pb) | exact (proj1 (putting_clocks _ _ _ _ _ Pb))].
Qed.
(* The younger object is the source of an assignment. *)
Lemma exchanged_topped : forall k v g h n l u w B h', next (autos h) = n -> outer n l ->
  exchanged l u (top n) w B (topped k v g h) h' ->
  exists j i g' h1, h' = topped j w g' (without B h1) /\ putting i l u h = Some h1 /\ next (autos h1) = n.
Proof.
  intros k v g h n l u w B h' N O (i & j & q & a & b & P & Q & ->). rewrite (putting_top _ _ _ _ _ _ _ N) in P. injection P as <-.
  rewrite putting_topped in Q by (rewrite N; exact O). destruct (putting j l u h) as [h1|] eqn:P1; [|discriminate]. injection Q as <-.
  exists (q + k), j, (i + g), h1. split; [|split; [exact P1 | rewrite (proj1 (putting_clocks _ _ _ _ _ P1)); exact N]].
  rewrite <- later_topped. reflexivity.
Qed.
