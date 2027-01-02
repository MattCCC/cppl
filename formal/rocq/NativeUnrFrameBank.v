(* Install the live client headers in a single word bank. The allocator
   and padding are untouched, as are all addresses outside the fields. *)
From Stdlib Require Import List ZArith Arith Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxRepresentation NativeX86Wide NativeX86Linear NativeKernelFrameBuffer
  NativeKernelBufferPointers NativeKernelBufferRange NativeKernelBufferHeader
  NativeKernelBufferResident NativeKernelBufferLedger NativeUnrBufferMachine NativeUnrBufferContracts.
From CppL Require NativeUnrFrameRepresentation NativeUnrFrameMapped NativeUnrFramePlacement.
Import ListNotations.
Local Open Scope Z_scope.
Module R := NativeUnrFrameRepresentation.
Module P := NativeUnrFrameMapped.
Module M := NativeUnrFramePlacement.

Definition locations bs names (addr : nat -> Z) :=
  (forall a, In a names -> header_fits (addr a) /\ In (header_region (addr a)) bs) /\
  (forall a b, In a names -> In b names -> a <> b -> headers_apart (addr a) (addr b)).

Definition installed bs f E own h addr (n : bank) a :=
  forall cl, lookup a (memory (client h)) = Some cl -> own a = true ->
  exists t data xs cap rest, let g := generation cl in let p := P.pointer f data in
    buffer_at E t a g data xs cap h /\ (forall i, R.indexed own h a g t data xs cap i) /\
    Permutation (M.regions bs f h) (P.together f data (addr a) rest) /\
    resident_buffer E t (R.projected h g data xs cap) (next (blocks h)) data xs cap (addr a) p rest n /\
    R.contents_at E h t data xs cap (addr a) p rest n.

Definition untargeted (names : list nat) (addr : nat -> Z) own h z :=
  forall a cl, In a names -> lookup a (memory (client h)) = Some cl -> own a = true ->
    z <> addr a + 8 /\ z <> addr a + 16 /\ z <> addr a + 24.

Definition simultaneous bs f E own h names addr (m n : bank) :=
  data_words n /\
  (forall a, In a names -> installed bs f E own h addr n a) /\
  forall z, untargeted names addr own h z -> n z = m z.

Local Lemma keep : forall bs f E own h addr m a u q len cap,
  installed bs f E own h addr m a -> headers_apart (addr a) u ->
  data_words (header_set m u q len cap) ->
  installed bs f E own h addr (header_set m u q len cap) a.
Proof.
  intros * Old Apart Bank cl Read Own.
  destruct (Old cl Read Own) as (t & data & xs & k & rest & At & Index & All & Resident & _).
  pose proof (resident_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Resident Apart Bank) as Next.
  exists t,data,xs,k,rest. split; [exact At|]. split; [exact Index|].
  split; [exact All|]. exact (conj Next (R.at_address _ _ _ _ _ _ _ _ _ _ _ _ At Next)).
Qed.

Lemma assemble : forall bs f E own h names addr m,
  P.mapped bs f E own h -> NoDup names -> locations bs names addr -> data_words m ->
  exists n, simultaneous bs f E own h names addr m n.
Proof.
  intros bs f E own h names addr m Images Unique.
  induction Unique as [|a names Fresh Unique IH]; intros [Given Apart] Words.
  - exists m. split; [exact Words|]. split; [intros b []|reflexivity].
  - assert (Rest : locations bs names addr).
    { split; [intros b Used; exact (Given b (or_intror Used))|].
      intros b c B C. exact (Apart b c (or_intror B) (or_intror C)). }
    destruct (IH Rest Words) as (n & Bank & All & Other).
    assert (Outside : forall z, untargeted (a :: names) addr own h z -> n z = m z).
    { intros z Safe. apply Other. intros b cl Used. exact (Safe b cl (or_intror Used)). }
    destruct (lookup a (memory (client h))) as [cl|] eqn:Read;
      destruct (own a) eqn:Own.
    2-4: exists n; split; [exact Bank|]; split; [|exact Outside];
      intros b [<-|Used]; [intros c Head Live; congruence|exact (All b Used)].
    destruct (Given a (or_introl eq_refl)) as [Fits Member].
    destruct (Images _ _ Read Own) as (t & data & xs & k & At & Index & Image).
    destruct (Image _ Fits Member) as (rest & Perm & Array & Write).
    destruct (Write n Bank) as [Resident [Slots _]].
    pose proof (proj1 (proj2 (proj2 (proj2 Resident)))) as Next.
    exists (header_set n (addr a) (P.pointer f data) (length xs) k).
    split; [exact Next|]. split.
    + intros b [<-|Used].
      * intros c Eq _. rewrite Read in Eq. injection Eq as <-.
        exists t,data,xs,k,rest. split; [exact At|]. split; [exact Index|].
        exact (conj Perm (conj Resident Slots)).
      * refine (keep _ _ _ _ _ _ _ _ _ _ _ _ (All b Used) _ Next).
        apply Apart; [now right|now left|intro Eq; subst b; contradiction].
    + intros z Safe. destruct (Safe a cl (or_introl eq_refl) Read Own) as (P1 & P2 & P3).
      rewrite (header_other _ _ _ _ _ _ P1 P2 P3). exact (Outside z Safe).
Qed.
