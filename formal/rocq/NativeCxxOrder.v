(* Following operands in any order (NativeCxxOperands): the evaluation from left
   to right as before, and each operand that may be tried on its own, which must
   throw nothing but what the expression may and leave the store as it was. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxLogic.
Import ListNotations.
Local Open Scope exec_scope.

Lemma wp_store_now : forall (Q : state -> list (nat * cell) -> Prop) E s, Q s (memory s) -> wp store_now Q E s.
Proof. intros Q E s H. exists (Returned s (memory s)). split; [exists 0; intros d _; reflexivity | exact H]. Qed.
Lemma without_one : forall p ps M N R, assign false M p VMoved = Some N -> without ps N = R -> without (p :: ps) M = R.
Proof. intros p ps M N R A H. cbn [without]. rewrite A. exact H. Qed.
Lemma wp_steady : forall ps M N (Q : state -> unit -> Prop) E s,
  without ps M = Some N -> without ps (memory s) = Some N -> Q s tt -> wp (steady ps M) Q E s.
Proof.
  intros ps M N Q E s H H' K. exists (Returned s tt). split; [|exact K]. exists 0. intros d _. unfold steady. rewrite H, H'.
  rewrite (proj2 (heap_same_iff _ _) eq_refl). reflexivity.
Qed.
Lemma wp_steady_here : forall M (Q : state -> unit -> Prop) E s, memory s = M -> Q s tt -> wp (steady [] M) Q E s.
Proof. intros M Q E s H K. eapply wp_steady; [reflexivity | cbn [without]; rewrite H; reflexivity | exact K]. Qed.
Lemma wp_take_away : forall ps N (Q : state -> unit -> Prop) E s,
  without ps (memory s) = Some N -> Q (State N (next s)) tt -> wp (take_away ps) Q E s.
Proof.
  intros ps N Q E s H K. exists (Returned (State N (next s)) tt). split; [|exact K]. exists 0. intros d _. unfold take_away.
  rewrite H. reflexivity.
Qed.
Lemma wp_read_whole : forall r (Q : state -> unit -> Prop) E s, readable (memory s) r = true -> Q s tt -> wp (read_whole r) Q E s.
Proof. intros r Q E s H K. exists (Returned s tt). split; [|exact K]. exists 0. intros d _. unfold read_whole. rewrite H. reflexivity. Qed.

Fixpoint all_alone (X : state -> exception_kind -> Prop) (s : state) (us : list (list (exec rv) * operand)) : Prop :=
  match us with [] => True | (ms, m) :: us => wp (alone ms m) (fun _ _ => True) X s /\ all_alone X s us end.
Lemma all_alone_nth : forall X s us i ms m, all_alone X s us -> nth_error us i = Some (ms, m) ->
  wp (alone ms m) (fun _ _ => True) X s.
Proof.
  intros X s us. induction us as [|[ms0 m0] us IH]; intros [|i] ms m H E; try discriminate; destruct H as [H0 H].
  - injection E as <- <-. exact H0.
  - exact (IH i ms m H E).
Qed.
(* A successful store check is an observation. It changes neither
   the value of an operand nor the state delivered to the next one.
   The kernel proofs establish the checks even where execution itself
   allows effects. In particular a failed check proves nothing. *)
Lemma checked_sequence : forall A us (k : list rv -> exec A) d s o,
  all_spent us = [] ->
  in_turn true us k d s = Some o ->
  match o with
  | Returned _ _ | Raised _ _ => in_turn false us k d s = Some o
  | _ => True
  end.
Proof.
  intros A us. induction us as [|[role run names] us IH]; intros k d s o H R.
  - destruct o; exact R || exact I.
  - cbn [all_spent spent] in H. destruct names; [cbn [joined] in H|discriminate].
    cbn [in_turn act kind] in R |- *.
    destruct role; cbv beta iota zeta delta [watched store_now chain places_named ret steady without act spent] in R;
      unfold chain; destruct (run d s) as [[t r|t e| |]|] eqn:U;
      try (injection R as <-; exact I || reflexivity); try discriminate.
    all: try (destruct (heap_same _ _) eqn:B in R; [|injection R as <-; exact I]).
    all: eapply IH; [exact H|exact R].
Qed.

Lemma wp_sequence : forall A us (k : list rv -> exec A) Q E s,
  wp (in_turn true us k) Q E s ->
  wp (in_turn (match all_spent us with [] => false | _ => true end) us k) Q E s.
Proof.
  intros A us k Q E s H. destruct (all_spent us) eqn:S; [|exact H].
  destruct H as (o & [n R] & P). exists o. split; [|exact P].
  exists n. intros d L. pose proof (checked_sequence _ us k d s o S (R d L)) as K.
  destruct o; contradiction || exact K.
Qed.

Lemma wp_attempt : forall ms u E s, wp (alone ms u) (fun _ _ => True) E s ->
  wp (attempt ms u) (fun _ _ => True) E s.
Proof.
  intros ms [r m names] E s H. destruct ms; [destruct names|]; try exact H.
  destruct H as (o & [n R] & P). exists o. split; [|exact P].
  exists n. intros d L. specialize (R d L).
  cbv beta iota zeta delta [attempt alone watched store_now chain places_named ret steady without act spent] in R |- *.
  destruct (m d s) as [[t a|t e| |]|]; try exact R.
  destruct (heap_same _ _) in R; [exact R|injection R as <-; contradiction].
Qed.

Theorem wp_tried : forall E A us (k : exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) s,
  all_alone X s us -> wp k Q X s -> wp (tried E us k) Q X s.
Proof.
  intros E A us k Q X s H K. unfold wp, ends, tried. destruct (nth_error us (turn E (next s))) as [[ms m]|] eqn:N; [|exact K].
  destruct (wp_attempt _ _ _ _ (all_alone_nth X s us _ ms m H N)) as (o & [d R] & P).
  destruct o as [t []|t e| |]; try contradiction.
  - destruct K as (o & [d' R'] & K). exists o. split; [|exact K]. exists (Nat.max d d'). intros n L.
    rewrite (R n) by lia. apply R'. lia.
  - exists (Raised t e). split; [|exact P]. exists d. intros n L. rewrite (R n L). reflexivity.
Qed.
Theorem wp_among : forall E A fixed us (k : list rv -> exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) s,
  free fixed us = false ->
  all_alone X s (trials fixed us) -> wp (in_turn true us k) Q X s -> wp (among E fixed us k) Q X s.
Proof.
  intros E A fixed us k Q X s F H K. unfold among. rewrite F.
  exact (wp_tried E A _ _ Q X _ H (wp_sequence _ _ _ _ _ _ K)).
Qed.

(* ------------------------------------------------------------------------ *)
(* Operands in any order.

   The platform's choice is a number, and every order of the operands is the
   choice of some number (each_order_chosen). The rule below therefore speaks of all
   of them: each operand is followed once, from any counter in the store the
   group starts in, and must leave that store as it was. The value it gives
   from one counter is then the value it gives in every order that starts it
   there, since a computation has one outcome, and so is the distance it moves
   the counter. The distances add up to the same in every order, so the rest
   is followed from one counter. *)

Lemma ends_unique : forall A (m : exec A) s o o', ends m s o -> ends m s o' -> o = o'.
Proof.
  intros A m s o o' [a H] [b H']. pose proof (H (Nat.max a b) (Nat.le_max_l _ _)) as R.
  rewrite (H' (Nat.max a b) (Nat.le_max_r _ _)) in R. injection R as <-. reflexivity.
Qed.

Lemma taken_out_perm : forall X (xs : list X) i x rest, taken_out i xs = Some (x, rest) -> Permutation (x :: rest) xs.
Proof.
  intros X xs. induction xs as [|y xs IH]; intros [|i] x rest H; cbn [taken_out] in H; try discriminate.
  - injection H as <- <-. reflexivity.
  - destruct (taken_out i xs) as [[z zs]|] eqn:T; [|discriminate]. injection H as <- <-.
    transitivity (y :: z :: zs); [apply perm_swap | apply perm_skip, (IH i z zs T)].
Qed.
Lemma taken_out_some : forall X (xs : list X) i, i < List.length xs -> exists x rest, taken_out i xs = Some (x, rest).
Proof.
  intros X xs. induction xs as [|y xs IH]; intros [|i] L; cbn [List.length] in L; try lia; cbn [taken_out].
  - exists y, xs. reflexivity.
  - destruct (IH i) as (x & rest & T); [lia|]. rewrite T. exists x, (y :: rest). reflexivity.
Qed.
Lemma taken_out_middle : forall X (l1 l2 : list X) y, taken_out (List.length l1) (l1 ++ y :: l2) = Some (y, l1 ++ l2).
Proof.
  intros X l1 l2 y. induction l1 as [|x l1 IH]; cbn [List.length List.app taken_out]; [reflexivity|]. rewrite IH. reflexivity.
Qed.
Lemma ordered_step : forall X m code (xs : list X),
  ordered (S m) code xs =
  match taken_out (code mod S m) xs with Some (x, rest) => x :: ordered m (code / S m) rest | None => [] end.
Proof. reflexivity. Qed.
Lemma ordered_perm : forall X m code (xs : list X), List.length xs = m -> Permutation (ordered m code xs) xs.
Proof.
  intros X m. induction m as [|m IH]; intros code xs L; cbn [ordered].
  - destruct xs; [constructor | discriminate].
  - destruct (taken_out_some _ xs (code mod S m)) as (x & rest & T); [rewrite L; apply Nat.mod_upper_bound; discriminate|].
    rewrite T. pose proof (taken_out_perm _ _ _ _ _ T) as P. rewrite <- P. constructor. apply IH.
    apply Permutation_length in P. cbn [List.length] in P. lia.
Qed.
(* Every order of the operands is one the platform may choose. *)
Theorem each_order_chosen : forall X (xs p : list X), Permutation p xs -> exists code, ordered (List.length xs) code xs = p.
Proof.
  intros X xs p. revert xs. induction p as [|y p IH]; intros xs P.
  - apply Permutation_nil in P. subst xs. exists 0. reflexivity.
  - destruct (Permutation_vs_cons_inv (Permutation_sym P)) as (l1 & l2 & ->).
    apply Permutation_cons_app_inv in P. destruct (IH _ P) as (code & C).
    rewrite length_app in C. rewrite length_app. cbn [List.length]. rewrite Nat.add_succ_r.
    exists (List.length l1 + code * S (List.length l1 + List.length l2)). rewrite ordered_step.
    assert (Hm : (List.length l1 + code * S (List.length l1 + List.length l2)) mod S (List.length l1 + List.length l2) = List.length l1)
      by (rewrite Nat.Div0.mod_add; apply Nat.mod_small; lia).
    assert (Hd : (List.length l1 + code * S (List.length l1 + List.length l2)) / S (List.length l1 + List.length l2) = code)
      by (rewrite Nat.div_add by lia; rewrite Nat.div_small by lia; reflexivity).
    rewrite Hm, Hd, taken_out_middle, C. reflexivity.
Qed.

Lemma indexed_length : forall X (xs : list X) k, List.length (indexed k xs) = List.length xs.
Proof. intros X xs. induction xs as [|x xs IH]; intros k; cbn [indexed List.length]; [reflexivity | rewrite IH; reflexivity]. Qed.
Lemma indexed_in : forall X (xs : list X) k i x, In (i, x) (indexed k xs) <-> k <= i /\ nth_error xs (i - k) = Some x.
Proof.
  intros X xs. induction xs as [|y xs IH]; intros k i x; cbn [indexed In].
  - split; [contradiction | intros [_ H]; destruct (i - k); discriminate].
  - rewrite IH. split.
    + intros [H | [L H]].
      * injection H as <- <-. split; [lia | rewrite Nat.sub_diag; reflexivity].
      * split; [lia|]. replace (i - k) with (S (i - S k)) by lia. exact H.
    + intros [L H]. destruct (i - k) as [|d] eqn:D.
      * left. injection H as <-. f_equal. lia.
      * right. split; [lia|]. replace (i - S k) with d by lia. exact H.
Qed.

Lemma indexed_first : forall X (xs : list X) k, map fst (indexed k xs) = seq k (List.length xs).
Proof. intros X xs. induction xs as [|x xs IH]; intros k; cbn [indexed map fst List.length seq]; [reflexivity | rewrite IH; reflexivity]. Qed.

(* The counter d further on. Kept apart from the sums of a program, which the
   proofs of a group leave as they are. *)
Fixpoint further (d c : nat) : nat := match d with O => c | S d => further d (S c) end.
Lemma further_add : forall d c, further d c = d + c.
Proof. intros d. induction d as [|d IH]; intros c; cbn [further Nat.add]; [reflexivity | rewrite IH; lia]. Qed.

(* The store is as it was and the counter d further on. The rest holds of d, of
   what was given and of the store as it stands, however it came to be written. *)
Definition moved {A} (M : heap) (j : nat) (R : heap -> nat -> A -> Prop) : state -> A -> Prop :=
  fun t a => memory t = M /\ exists d, next t = further d j /\ R (memory t) d a.
Lemma moved_at : forall A M j (R : heap -> nat -> A -> Prop) N d a j',
  N = M -> j' = further d j -> R N d a -> moved M j R (State N j') a.
Proof. intros A M j R N d a j' Same H K. split; [exact Same | exists d; split; [exact H | exact K]]. Qed.
Lemma moved_later : forall A M j (R : heap -> nat -> A -> Prop) N a j',
  N = M -> j <= j' -> R N (j' - j) a -> moved M j R (State N j') a.
Proof. intros A M j R N a j' Same L K. apply moved_at with (d := j' - j); [exact Same | rewrite further_add; lia | exact K]. Qed.
(* From any later counter in the same store. *)
Definition anywhere {A} (m : exec A) (R : heap -> nat -> A -> Prop) (X : state -> exception_kind -> Prop) (M : heap) (n : nat) : Prop :=
  forall j, n <= j -> wp m (moved M j R) X (State M j).

(* An operand that only names an object or is a constant throws nothing. *)
Definition raising (X : state -> exception_kind -> Prop) (u : operand) : state -> exception_kind -> Prop :=
  match kind u with Action => X | _ => fun _ _ => False end.
(* The operands from left to right, each from any counter, and then the rest
   from the counter c moved on by as much as each of them moved its own. *)
Fixpoint staged {A} (X : state -> exception_kind -> Prop) (M : heap) (n c : nat) (us : list operand)
    (K : list rv -> exec A) (Q : state -> A -> Prop) : Prop :=
  match us with
  | [] => wp (K []) Q X (State M c)
  | u :: us => anywhere (act u) (fun N d r => staged X N n (further d c) us (fun rs => K (r :: rs)) Q) (raising X u) M n
  end.
(* An operand on its own. *)
Definition safe (X : state -> exception_kind -> Prop) (M : heap) (n : nat) (u : operand) : Prop :=
  anywhere (act u) (fun _ _ _ => True) X M n.
(* An operand after the first that acts, on its own: when it is evaluated
   before that one, nothing is known of what that one gives. *)
Fixpoint safely (X : state -> exception_kind -> Prop) (M : heap) (n : nat) (acted : bool) (us : list operand) : Prop :=
  match us with
  | [] => True
  | u :: us => (if acted then safe X M n u else True) /\ safely X M n (match kind u with Action => true | _ => acted end) us
  end.

(* What an operand gives from some counter, and how far it moves the counter. *)
Definition gave (M : heap) (n : nat) (u : operand) (g : rv * nat) : Prop :=
  exists j, n <= j /\ ends (act u) (State M j) (Returned (State M (snd g + j)) (fst g)).
Fixpoint total (gs : list (rv * nat)) : nat := match gs with [] => 0 | g :: gs => snd g + total gs end%list.
Lemma total_perm : forall gs gs', Permutation gs gs' -> total gs = total gs'.
Proof. intros gs gs' P. induction P; cbn [total]; lia. Qed.

Lemma staged_gave : forall A X M n us (K : list rv -> exec A) Q c gs,
  staged X M n c us K Q -> Forall2 (gave M n) us gs -> wp (K (map fst gs)) Q X (State M (total gs + c)).
Proof.
  intros A X M n us. induction us as [|u us IH]; intros K Q c gs St F.
  - inversion F. exact St.
  - inversion F as [|u' [r d] us' gs' (j & L & R) Fs]; subst. cbn [staged] in St. cbn [fst snd] in R.
    destruct (St j L) as (o & R' & P). rewrite (ends_unique _ _ _ _ _ R' R) in P.
    destruct P as (_ & d' & Ed & P). cbn [next] in Ed. rewrite further_add in Ed.
    assert (d' = d) by lia. subst d'. rewrite further_add in P. cbn [memory] in P.
    specialize (IH _ _ _ _ P Fs). cbn [map fst snd total].
    replace (d + total gs' + c) with (total gs' + (d + c)) by lia. exact IH.
Qed.
Lemma staged_safe : forall A X M n us (K : list rv -> exec A) Q acted c,
  safely X M n acted us -> (acted = false -> staged X M n c us K Q) -> Forall (safe X M n) us.
Proof.
  intros A X M n us. induction us as [|u us IH]; intros K Q acted c Sf C; [constructor|].
  cbn [safely] in Sf. destruct Sf as [T Sf]. destruct acted.
  - constructor; [exact T|]. apply (IH K Q true c); [destruct (kind u); exact Sf | discriminate].
  - specialize (C eq_refl). cbn [staged] in C. constructor.
    + intros j L. eapply wp_mono; [exact (C j L) | intros t a (H1 & d & H2 & _); split; [exact H1 | exists d; split; [exact H2 | exact I]] |].
      intros t e H. unfold raising in H. destruct (kind u); [contradiction | contradiction | exact H].
    + unfold raising in C. destruct (kind u) eqn:Ku.
      1, 2: destruct (C n (le_n n)) as ([t r|t e| |] & _ & P); try contradiction;
            destruct P as (Hm & d & _ & P); rewrite Hm in P; apply (IH (fun rs => K (r :: rs)) Q false (further d c)); [exact Sf | intros _; exact P].
      apply (IH K Q true c); [exact Sf | discriminate].
Qed.

(* The operands of p one after another from the counter c: what each gave and
   how far it moved the counter, and the counter they leave. *)
Inductive followed (M : heap) : list (nat * operand) -> nat -> list (nat * (rv * nat)) -> nat -> Prop :=
| followed_none : forall c, followed M [] c [] c
| followed_one : forall i u p c r d fs c',
    ends (act u) (State M c) (Returned (State M (d + c)) r) -> followed M p (d + c) fs c' ->
    followed M ((i, u) :: p) c ((i, (r, d)) :: fs) c'.
Definition kept (f : nat * (rv * nat)) : nat * rv := (fst f, fst (snd f)).

Lemma wp_each : forall A X M n p got (k : list (nat * rv) -> exec A) Q c,
  Forall (fun iu => safe X M n (snd iu)) p -> n <= c ->
  (forall fs c', followed M p c fs c' -> wp (k (rev_append (map kept fs) got)) Q X (State M c')) ->
  wp (each p got k) Q X (State M c).
Proof.
  intros A X M n p. induction p as [|[i u] p IH]; intros got k Q c Sf L K; cbn [each].
  - exact (K [] c (followed_none M c)).
  - apply wp_chain. inversion Sf as [|iu p' Su Sp]; subst. cbn [snd] in Su.
    destruct (Su c L) as (o & R & P). exists o. split; [exact R|].
    destruct o as [[M' c'] r|t e| |]; try exact P.
    destruct P as (EM & d & Ec & _). cbn [memory next] in EM, Ec. rewrite further_add in Ec. subst M' c'.
    apply IH; [exact Sp | lia |].
    intros fs c' F. exact (K ((i, (r, d)) :: fs) c' (followed_one M i u p c r d fs c' R F)).
Qed.
Lemma followed_total : forall M p c fs c', followed M p c fs c' -> c' = total (map snd fs) + c.
Proof.
  intros M p c fs c' F. induction F as [c | i u p c r d fs c' R F IH]; [reflexivity|].
  cbn [map snd total]. lia.
Qed.
Lemma followed_gave : forall M n p c fs c', followed M p c fs c' -> n <= c ->
  Forall2 (fun iu f => fst f = fst iu /\ gave M n (snd iu) (snd f)) p fs.
Proof.
  intros M n p c fs c' F. induction F as [c | i u p c r d fs c' R F IH]; intros L; constructor.
  - split; [reflexivity | exists c; split; [exact L | exact R]].
  - apply IH. lia.
Qed.
Lemma indexed_facts : forall (R : operand -> rv * nat -> Prop) us k fs,
  Forall2 (fun iu f => fst f = fst iu /\ R (snd iu) (snd f)) (indexed k us) fs ->
  Forall2 R us (map snd fs) /\ map fst fs = seq k (List.length us).
Proof.
  intros R us. induction us as [|u us IH]; intros k fs F; cbn [indexed] in F.
  - inversion F. split; [constructor | reflexivity].
  - inversion F as [|iu f p fs' (Hi & Hg) Fs]; subst. destruct (IH _ _ Fs) as [G Ix].
    cbn [fst snd] in Hi, Hg. cbn [map List.length seq]. split; [constructor; assumption | rewrite Hi, Ix; reflexivity].
Qed.

Lemma found_in : forall got i r, NoDup (map fst got) -> In (i, r) got -> found i got = Some r.
Proof.
  intros got. induction got as [|[j q] got IH]; intros i r N H; [contradiction|].
  cbn [found]. cbn [map fst] in N. inversion N as [|x l Nin N']; subst. destruct H as [H|H].
  - injection H as -> ->. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec i j) as [->|Ne]; [|exact (IH i r N' H)].
    exfalso. apply Nin. exact (in_map fst got (j, r) H).
Qed.
Lemma gathered_found : forall got rs i0,
  (forall k r, nth_error rs k = Some r -> found (i0 + k) got = Some r) ->
  gathered (List.length rs) i0 got = Some rs.
Proof.
  intros got rs. induction rs as [|r rs IH]; intros i0 H; cbn [List.length gathered]; [reflexivity|].
  pose proof (H 0 r eq_refl) as F. rewrite Nat.add_0_r in F. rewrite F, (IH (S i0)); [reflexivity|].
  intros k q E. rewrite <- (H (S k) q E). f_equal. lia.
Qed.
(* What the operands gave in the order they were followed, in the order they
   are written: the results the group passes on. *)
Lemma followed_gathered : forall (R : operand -> rv * nat -> Prop) us p fs,
  Permutation p (indexed 0 us) ->
  Forall2 (fun iu f => fst f = fst iu /\ R (snd iu) (snd f)) p fs ->
  exists gs, Forall2 R us gs /\ total gs = total (map snd fs) /\
    gathered (List.length us) 0 (rev_append (map kept fs) []) = Some (map fst gs).
Proof.
  intros R us p fs P G.
  destruct (@Permutation_Forall2 _ _ _ _ _ _ P G) as (fs' & Pf & G').
  destruct (indexed_facts _ _ _ _ G') as [Gs Ix].
  exists (map snd fs'). split; [exact Gs|]. split; [exact (total_perm _ _ (Permutation_map snd (Permutation_sym Pf)))|].
  assert (N : NoDup (map fst (rev (map kept fs)))).
  { apply (Permutation_NoDup (l := seq 0 (List.length us))); [|apply seq_NoDup].
    rewrite <- Ix, map_rev, map_map.
    transitivity (map fst fs); [exact (Permutation_map fst (Permutation_sym Pf)) | apply Permutation_rev]. }
  replace (List.length us) with (List.length (map fst (map snd fs'))).
  2: { rewrite !length_map. apply (f_equal (@List.length nat)) in Ix. rewrite length_map, length_seq in Ix. exact Ix. }
  apply gathered_found. intros k r Hk. cbn [Nat.add]. rewrite rev_append_rev, app_nil_r.
  rewrite map_map, nth_error_map in Hk. destruct (nth_error fs' k) as [f|] eqn:Hf; [|discriminate Hk].
  cbn [option_map] in Hk. injection Hk as <-.
  assert (Ek : fst f = k).
  { pose proof (map_nth_error fst k fs' Hf) as Hi. rewrite Ix in Hi.
    assert (Lk : k < List.length us).
    { rewrite <- (length_seq (List.length us) 0). apply nth_error_Some. rewrite Hi. discriminate. }
    apply nth_error_nth with (d := 0) in Hi. rewrite seq_nth in Hi by exact Lk. cbn [Nat.add] in Hi. symmetry. exact Hi. }
  apply found_in; [exact N|]. apply -> in_rev. rewrite <- Ek.
  exact (in_map kept fs f (Permutation_in f (Permutation_sym Pf) (nth_error_In _ _ Hf))).
Qed.

(* The operands of a group without moves, in whichever order the platform takes:
   each is safe on its own, and the rest follows the operands in every order,
   from the counter the last of them leaves. *)
Theorem wp_followed : forall E A us (K : list rv -> exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) M n,
  free false us = true -> Forall (safe X M n) us ->
  (forall p fs c', Permutation p (indexed 0 us) -> followed M p (S n) fs c' ->
     wp (match gathered (List.length us) 0 (rev_append (map kept fs) []) with Some rs => K rs | None => undefined end) Q X (State M c')) ->
  wp (among E false us K) Q X (State M n).
Proof.
  intros E A us K Q X M n F Safe C. unfold among. rewrite F.
  change (wp (in_any_order (turn E n) us K) Q X (State M (S n))). unfold in_any_order.
  set (p := ordered (List.length us) (turn E n) (indexed 0 us)).
  assert (P : Permutation p (indexed 0 us)) by (apply ordered_perm, indexed_length).
  assert (V : forall i u, In (i, u) p -> nth_error us i = Some u).
  { intros i u H. apply (Permutation_in _ P), indexed_in in H. rewrite Nat.sub_0_r in H. exact (proj2 H). }
  apply wp_each with (n := n); [| lia |].
  - apply Forall_forall. intros [i u] H. cbn [snd]. exact (proj1 (Forall_forall _ _) Safe u (nth_error_In _ _ (V i u H))).
  - intros fs c' Fd. exact (C p fs c' P Fd).
Qed.
(* The rest follows whatever each operand can give, from the counter they
   leave together. *)
Theorem wp_each_order : forall E A us (K : list rv -> exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) M n,
  free false us = true -> Forall (safe X M n) us ->
  (forall gs, Forall2 (gave M n) us gs -> wp (K (map fst gs)) Q X (State M (total gs + S n))) ->
  wp (among E false us K) Q X (State M n).
Proof.
  intros E A us K Q X M n F Safe C. apply wp_followed; [exact F | exact Safe |].
  intros p fs c' P Fd. rewrite (followed_total _ _ _ _ _ Fd).
  destruct (followed_gathered (gave M n) us p fs P (followed_gave M n _ _ _ _ Fd ltac:(lia))) as (gs & Gs & T & Gd).
  rewrite Gd, <- T. exact (C gs Gs).
Qed.
(* The same from the operands followed from left to right. *)
Theorem wp_any_order : forall E A us (K : list rv -> exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) M n,
  free false us = true -> safely X M n false us -> staged X M n (S n) us K Q ->
  wp (among E false us K) Q X (State M n).
Proof.
  intros E A us K Q X M n F Sf C. apply wp_each_order; [exact F | exact (staged_safe _ _ _ _ _ _ _ _ _ Sf (fun _ => C)) |].
  intros gs Gs. exact (staged_gave _ _ _ _ _ _ _ _ _ C Gs).
Qed.

(* Operands that leave the state as it was, counter and all: each of them is
   then followed from the state the group starts them in, whatever the order. *)
Definition still (X : state -> exception_kind -> Prop) (M : heap) (n : nat) (u : operand) : Prop :=
  forall j, n <= j -> wp (act u) (fun t _ => t = State M j) X (State M j).
Lemma followed_still : forall X M n p c fs c',
  followed M p c fs c' -> n <= c -> Forall (fun iu => still X M n (snd iu)) p ->
  c' = c /\
  Forall2 (fun iu f => fst f = fst iu /\ snd (snd f) = 0 /\ ends (act (snd iu)) (State M c) (Returned (State M c) (fst (snd f)))) p fs.
Proof.
  intros X M n p c fs c' F. induction F as [c | i u p c r d fs c' R F IH]; intros L St; [split; [reflexivity | constructor]|].
  inversion St as [|iu p' Su Sp]; subst. cbn [snd] in Su.
  destruct (Su c L) as (o & R' & P). rewrite (ends_unique _ _ _ _ _ R' R) in P.
  injection P as P. assert (d = 0) by lia. subst d. cbn [Nat.add] in *.
  destruct (IH L Sp) as [-> Fs]. split; [reflexivity|]. constructor; [|exact Fs].
  cbn [fst snd]. split; [reflexivity | split; [reflexivity | exact R]].
Qed.
Theorem wp_still_order : forall E A us (K : list rv -> exec A) (Q : state -> A -> Prop) (X : state -> exception_kind -> Prop) M n,
  free false us = true -> Forall (still X M n) us ->
  (forall rs, Forall2 (fun u r => ends (act u) (State M (S n)) (Returned (State M (S n)) r)) us rs ->
     wp (K rs) Q X (State M (S n))) ->
  wp (among E false us K) Q X (State M n).
Proof.
  intros E A us K Q X M n F St C. apply wp_followed; [exact F | |].
  - apply Forall_forall. intros u H j L.
    eapply wp_mono; [exact (proj1 (Forall_forall _ _) St u H j L) | | intros t e K'; exact K'].
    intros t a ->. exact (moved_at _ M j _ M 0 a j eq_refl eq_refl I).
  - intros p fs c' P Fd.
    assert (Sp : Forall (fun iu => still X M n (snd iu)) p).
    { apply Forall_forall. intros [i u] H. cbn [snd]. apply (proj1 (Forall_forall _ _) St).
      apply (Permutation_in _ P), indexed_in in H. exact (nth_error_In _ _ (proj2 H)). }
    destruct (followed_still X M n _ _ _ _ Fd ltac:(lia) Sp) as [-> Fs].
    destruct (followed_gathered (fun u g => snd g = 0 /\ ends (act u) (State M (S n)) (Returned (State M (S n)) (fst g))) us p fs P Fs)
      as (gs & Gs & _ & Gd).
    rewrite Gd. apply C. clear -Gs. induction Gs as [|u g us gs [_ H] Gs IH]; cbn [map]; constructor; assumption.
Qed.
