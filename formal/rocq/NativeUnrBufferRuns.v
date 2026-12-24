(* The member functions of FrameBuffer against the runs of source_host.

   Place under the M7 theorem. NativeUnrBufferAgreement compares the run of
   each member function with the evaluator's library operation on the store
   client code sees. NativeUnrRealize proves that the machine of source_host
   reaches the evaluator's outcome from the library program. Put together:
   where the text of a member function ends, the machine of source_host
   comes from the program NativeUnrLibrary.call_method (or subscript, or the
   conversion to a span) to what follows it, with the result client code is
   handed and in the store client code sees then; or it is unwinding the
   same exception in that store, with the cause of a failure of storage on
   the way. That is what the host of the text shows for the last step of a
   member call.

   `machine` is the platform the machine of source_host asks and E' the
   evaluator's. They answer alike, as NativeUnrRealize asks. The three
   lemmas `method_runs`, `subscript_runs` and `span_runs` carry every
   theorem of NativeUnrBufferAgreement over; the theorems after them do it
   for each member function, and keep the premises of that module. Each
   takes the host's invariant `kept` about the cells it holds as buffers
   (`owned`) and gives it back for the store the call ends in, so a host
   can go on from there. Nothing is said where the library operation is
   undefined.

   `Space` is the one premise about the platform that runs the text
   (NativeCxxAddressSpace.addressable: no block of 2^62 bytes or more is
   granted). The theorems of the members that may ask for storage take it,
   reserve and the two push_back; with it `kept` bounds every capacity below
   max_size E t, so a push_back has no premise on its count. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeUnrTarget NativeUnrBufferMachine
  NativeUnrBufferLibrary NativeUnrBufferSource NativeUnrBufferLogic NativeUnrBufferContracts
  NativeUnrBufferAgreement.
From CppL Require NativeCxxLogic NativeCxxAddressSpace NativeUnrMachine NativeUnrLibrary NativeUnrRealize.
Import ListNotations.
Local Open Scope list_scope.

Section Runs.
(* E runs the text, E' is the evaluator's platform, `machine` the one the
   machine of source_host asks. *)
Variables E E' machine : platform.
Hypothesis alike : forall op i ds, serve E' op i ds = serve machine op i ds.
Variable enter : positive -> list rv -> NativeUnrMachine.command.
Variable open : NativeUnrMachine.lambda -> list rv -> NativeUnrMachine.command.
(* The client cells that hold a buffer (NativeUnrBufferMachine.view). *)
Variable owned : nat -> bool.
(* The platform of the text grants no block of 2^62 bytes or more. *)
Hypothesis Space : NativeCxxAddressSpace.addressable E.
Local Abbreviation L := kernel_layout.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation does := (bwp E (kernel_buffer E)).
Local Abbreviation view := (NativeUnrBufferMachine.view F owned).
Local Abbreviation kept := (NativeUnrBufferAgreement.kept E owned).
(* From the program, in the store s, the machine reaches the outcome. *)
Local Abbreviation arrives := (NativeUnrRealize.reaches machine enter open).

Lemma method_runs : forall m obj args s o,
  (forall d, NativeCxxMachine.call_method E' L m obj args d s = Some o) ->
  arrives (Some o) (NativeUnrLibrary.call_method L m obj args) s.
Proof.
  intros m obj args s o H. rewrite <- (H 0).
  exact (NativeUnrRealize.realizes_call_method machine E' alike enter open 0 L m obj args s).
Qed.
Lemma subscript_runs : forall r i s o,
  (forall d, NativeCxxMachine.subscript r i d s = Some o) ->
  arrives (Some o) (NativeUnrLibrary.subscript r i) s.
Proof.
  intros r i s o H. rewrite <- (H 0).
  exact (NativeUnrRealize.realizes_subscript machine enter open 0 r i s).
Qed.
Lemma span_runs : forall r s o,
  (forall d, NativeCxxMachine.into E' L RSpan r d s = Some o) ->
  arrives (Some o) (NativeUnrLibrary.into L RSpan r) s.
Proof.
  intros r s o H. rewrite <- (H 0).
  exact (NativeUnrRealize.realizes_into machine E' alike enter open 0 L RSpan r s).
Qed.

(* size(). *)
Theorem size_runs : forall t a g data xs cap h, kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  does (member_call F 89 true false false (at_cell a) []) h (fun ns h' res =>
    kept h' /\
    arrives (Some (Returned (view h') (RVal (VSize (List.length xs)))))
      (NativeUnrLibrary.call_method L MSize (RLoc (at_cell a)) []) (view h)).
Proof.
  intros t a g data xs cap h K Own H.
  eapply bwp_mono; [exact (size_agrees E E' owned t a g data xs cap h Own H)|].
  intros ns h' res (-> & _ & _ & Lib). split; [exact K | exact (method_runs _ _ _ _ _ Lib)].
Qed.
(* operator[] within the size: the place of the element in the buffer. *)
Theorem index_runs : forall t a g data xs cap i h, kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  word i -> i < List.length xs ->
  does (member_call F 93 true false false (at_cell a) [HVal (VSize i)]) h (fun ns h' res =>
    kept h' /\
    arrives (Some (Returned (view h') (RLoc (Place a (Some g) [PIdx i]))))
      (NativeUnrLibrary.subscript (RLoc (at_cell a)) (VSize i)) (view h)).
Proof.
  intros t a g data xs cap i h K Own H W Lt.
  eapply bwp_mono; [exact (index_agrees E owned t a g data xs cap i h Own H W)|].
  intros ns h' res (Same & Out). rewrite (proj2 (Nat.ltb_lt _ _) Lt) in Out.
  destruct Out as (r & _ & _ & Lib).
  split; [exact (kept_seen E owned h h' Same K) | exact (subscript_runs _ _ _ _ Lib)].
Qed.
(* operator std::span<const T>(): the span over the buffer. *)
Theorem span_converts : forall t a g data xs cap h, kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  does (member_call F 92 true false false (at_cell a) []) h (fun ns h' res =>
    kept h' /\
    arrives (Some (Returned (view h') (VSpan (Place a (Some g) []) 0 (List.length xs))))
      (NativeUnrLibrary.into L RSpan (RLoc (at_cell a))) (view h)).
Proof.
  intros t a g data xs cap h K Own H.
  eapply bwp_mono; [exact (span_agrees E E' owned t a g data xs cap h Own H)|].
  intros ns h' res (-> & r & _ & _ & Lib). split; [exact K | exact (span_runs _ _ _ Lib)].
Qed.
(* pop_back() on a buffer that is not empty. *)
Theorem pop_back_runs : forall t a g data x xs cap h,
  kept h -> owned a = true -> buffer_at E t a g data (x :: xs) cap h ->
  does (member_call F 98 true false true (at_cell a) []) h (fun ns h' res =>
    kept h' /\
    arrives (Some (Returned (view h') (RVal VUnit)))
      (NativeUnrLibrary.call_method L MPopBack (RLoc (at_cell a)) []) (view h)).
Proof.
  intros t a g data x xs cap h K Own H.
  eapply bwp_mono; [exact (pop_back_agrees E E' owned t a g data (x :: xs) cap h K Own H)|].
  intros ns h' res (_ & _ & K' & Lib). split; [exact K' | exact (method_runs _ _ _ _ _ Lib)].
Qed.
(* clear(). *)
Theorem clear_runs : forall t a g data xs cap h, kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  does (member_call F 99 true false true (at_cell a) []) h (fun ns h' res =>
    kept h' /\
    arrives (Some (Returned (view h') (RVal VUnit)))
      (NativeUnrLibrary.call_method L MClear (RLoc (at_cell a)) []) (view h)).
Proof.
  intros t a g data xs cap h K Own H.
  eapply bwp_mono; [exact (clear_agrees E E' owned t a g data xs cap h K Own H)|].
  intros ns h' res (_ & _ & K' & Lib). split; [exact K' | exact (method_runs _ _ _ _ _ Lib)].
Qed.
(* What a member function that may ask for storage ends in. *)
Definition ended (h' : hstore) (res : ending hrv) : outcome state rv :=
  match res with Normal _ => Returned (view h') (RVal VUnit) | Thrown e => Raised (view h') e end.
(* reserve(k). *)
Theorem reserve_runs : forall t a g data xs cap r h,
  kept h -> owned a = true -> buffer_at E t a g data xs cap h -> word r ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  (r <= cap \/ (Z.of_nat r <= max_size E t)%Z) ->
  does (member_call F 95 true true true (at_cell a) [HVal (VSize r)]) h (fun ns h' res =>
    kept h' /\
    arrives (Some (ended h' res))
      (NativeUnrLibrary.call_method L MReserve (RLoc (at_cell a)) [RVal (VSize r)]) (view h)).
Proof.
  intros t a g data xs cap r h K Own H W Ans Mx.
  eapply bwp_mono; [exact (reserve_agrees E E' owned Space t a g data xs cap r h K Own H W Ans Mx)|].
  intros ns h' res P. unfold ended. destruct res as [r0|e].
  - destruct P as (_ & _ & K' & Lib). split; [exact K' | exact (method_runs _ _ _ _ _ Lib)].
  - destruct P as (_ & K' & _ & Lib). split; [exact K' | exact (method_runs _ _ _ _ _ Lib)].
Qed.
(* reserve(k) for a count of any integer type, converted to std::size_t
   where the call is made: the machine of source_host comes from the
   library program on the argument as it has it. `reserve_runs` is the case
   of a count that is a std::size_t already (count_size). *)
Theorem reserve_count_runs : forall t a g data xs cap arg l z h,
  kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  (forall d, NativeCxxMachine.read arg d (view h) = Some (Returned (view h) (VInt l z))) ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  (count_of z <= cap \/ (Z.of_nat (count_of z) <= max_size E t)%Z) ->
  does (member_call F 95 true true true (at_cell a) [HVal (VSize (count_of z))]) h (fun ns h' res =>
    kept h' /\
    arrives (Some (ended h' res))
      (NativeUnrLibrary.call_method L MReserve (RLoc (at_cell a)) [arg]) (view h)).
Proof.
  intros t a g data xs cap arg l z h K Own H R Ans Mx.
  eapply bwp_mono;
    [exact (reserve_count_agrees E E' owned Space t a g data xs cap arg l z h K Own H R Ans Mx)|].
  intros ns h' res P. unfold ended. destruct res as [r0|e].
  - destruct P as (_ & _ & K' & Lib). split; [exact K' | exact (method_runs _ _ _ _ _ Lib)].
  - destruct P as (_ & K' & _ & Lib). split; [exact K' | exact (method_runs _ _ _ _ _ Lib)].
Qed.
(* push_back(const T&). The object pushed need not be settled, and it is
   looked at only where the element is made: there it is one that can be read
   and copied, and converts to an element w if the copy returns. *)
Theorem push_back_copy_runs : forall t a g data xs cap l p v w h,
  kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  (makes E t xs cap (next (client h)) 0 = true ->
     spot_fetch h l = Some v /\ old_spot (next (autos h)) (next (blocks h)) l /\
     NativeCxxLogic.proper v = true /\
     copying v <> CopyMoved /\ t <> RSpan /\ fetch (memory (view h)) p = Some v /\
     match copy_gives E (S (next (client h))) v w with Normal _ => converted L t v w | Thrown _ => True end) ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  (forall ds, serve E' (S (next (client h))) 0 ds = serve E (S (next (client h))) 0 ds) ->
  does (member_call F 96 true true true (at_cell a) [HLoc l]) h (fun ns h' res =>
    kept h' /\
    arrives (Some (ended h' res))
      (NativeUnrLibrary.call_method L MPushBack (RLoc (at_cell a)) [RLoc p]) (view h)).
Proof.
  intros t a g data xs cap l p v w h K Own H Src Ans Same.
  eapply bwp_mono;
    [exact (push_back_copy_agrees E E' owned Space t a g data xs cap l p v w h K Own H Src Ans Same)|].
  intros ns h' res P. unfold ended, pushed_agrees in *. destruct res as [r0|e].
  - destruct P as (_ & (data' & cap' & _ & K') & Lib). split; [exact K' | exact (method_runs _ _ _ _ _ Lib)].
  - destruct P as (_ & K' & _ & Lib). split; [exact K' | exact (method_runs _ _ _ _ _ Lib)].
Qed.
(* Where the element is made and the object gives none (it is gone, cannot be
   read or copied, or does not convert once its copy has returned), the
   library machine faults. *)
Theorem push_back_copy_faults : forall t a g data xs cap p h,
  kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  (forall ds, serve E' (S (next (client h))) 0 ds = serve E (S (next (client h))) 0 ds) ->
  makes E t xs cap (next (client h)) 0 = true -> t <> RSpan ->
  match fetch (memory (view h)) p with
  | None => True
  | Some v => NativeCxxLogic.proper v = false \/ copying v = CopyMoved \/
      (ranged t v = false /\ copy_returns E (S (next (client h))) v = true /\
       coerce L conversion_depth t v = None)
  end ->
  arrives (Some Undefined) (NativeUnrLibrary.call_method L MPushBack (RLoc (at_cell a)) [RLoc p]) (view h).
Proof.
  intros t a g data xs cap p h K Own H Ans Same Mk Ns Bad. apply method_runs. intros d.
  exact (push_back_copy_wrong E E' owned t a g data xs cap p h K Own H Ans Same Mk Ns Bad d).
Qed.
(* push_back(const T&) of whatever lies at the place. For an element type of
   which every value converts by a conversion alone, and to a settled value
   (a class is one), the call needs no fact about the object pushed: the
   library machine faults, or the text ends, keeps the buffers and ends as
   the library operation does. *)
Theorem push_back_copy_any : forall t a g data xs cap l p h,
  kept h -> owned a = true -> buffer_at E t a g data xs cap h ->
  elemental t = true -> unranged t = true ->
  spot_fetch h l = fetch (memory (view h)) p -> old_spot (next (autos h)) (next (blocks h)) l ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  (forall ds, serve E' (S (next (client h))) 0 ds = serve E (S (next (client h))) 0 ds) ->
  arrives (Some Undefined) (NativeUnrLibrary.call_method L MPushBack (RLoc (at_cell a)) [RLoc p]) (view h) \/
  does (member_call F 96 true true true (at_cell a) [HLoc l]) h (fun ns h' res =>
    kept h' /\
    arrives (Some (ended h' res))
      (NativeUnrLibrary.call_method L MPushBack (RLoc (at_cell a)) [RLoc p]) (view h)).
Proof.
  intros t a g data xs cap l p h K Own H El Un Fl Old Ans Same.
  assert (Ns : t <> RSpan) by (intros ->; discriminate El).
  destruct (makes E t xs cap (next (client h)) 0) eqn:Mk.
  2: { right. apply (push_back_copy_runs t a g data xs cap l p VUnit VUnit h K Own H);
         [|exact Ans | exact Same].
       intros Mk'. rewrite Mk in Mk'. discriminate Mk'. }
  destruct (fetch (memory (view h)) p) as [v|] eqn:Fp.
  2: { left. apply (push_back_copy_faults t a g data xs cap p h K Own H Ans Same Mk Ns). rewrite Fp. exact I. }
  destruct (NativeCxxLogic.proper v) eqn:Pv.
  2: { left. apply (push_back_copy_faults t a g data xs cap p h K Own H Ans Same Mk Ns). rewrite Fp.
       left. exact Pv. }
  assert (Cm : copying v = CopyMoved \/ copying v <> CopyMoved)
    by (destruct (copying v); (left; reflexivity) || (right; discriminate)).
  destruct Cm as [Cm|Cm].
  { left. apply (push_back_copy_faults t a g data xs cap p h K Own H Ans Same Mk Ns). rewrite Fp.
    right. left. exact Cm. }
  destruct (copy_returns E (S (next (client h))) v) eqn:Cr.
  2: { right. apply (push_back_copy_runs t a g data xs cap l p v v h K Own H);
         [|exact Ans | exact Same].
       intros _. destruct (copy_thrown E (S (next (client h))) v v Cr) as (e & Ce). rewrite Ce.
       exact (conj Fl (conj Old (conj Pv (conj Cm (conj Ns (conj Fp I)))))). }
  destruct (coerce L conversion_depth t v) as [w|] eqn:Co.
  2: { left. apply (push_back_copy_faults t a g data xs cap p h K Own H Ans Same Mk Ns). rewrite Fp.
       right. right. split; [exact (unranged_all t v Un)|]. split; [exact Cr | exact Co]. }
  right. apply (push_back_copy_runs t a g data xs cap l p v w h K Own H); [|exact Ans | exact Same].
  intros _. rewrite (copy_returned E (S (next (client h))) v w Cr).
  exact (conj Fl (conj Old (conj Pv (conj Cm (conj Ns (conj Fp
    (converted_elemental L t v w El (unranged_all t v Un) Co))))))).
Qed.
(* push_back(T&&) of a prvalue. *)
Theorem push_back_move_runs : forall t a g data xs cap v h,
  kept h -> owned a = true -> buffer_at E t a g data xs cap h -> settled L t v ->
  answers_as E E' (next (client h)) t (cap - List.length xs) ->
  does (member_call F 97 true true true (at_cell a) [HVal v]) h (fun ns h' res =>
    kept h' /\
    arrives (Some (ended h' res))
      (NativeUnrLibrary.call_method L MPushBack (RLoc (at_cell a)) [RVal v]) (view h)).
Proof.
  intros t a g data xs cap v h K Own H Sv Ans.
  eapply bwp_mono; [exact (push_back_move_agrees E E' owned Space t a g data xs cap v h K Own H Sv Ans)|].
  intros ns h' res P. unfold ended, pushed_agrees in *. destruct res as [r0|e].
  - destruct P as (_ & (data' & cap' & _ & K') & Lib). split; [exact K' | exact (method_runs _ _ _ _ _ Lib)].
  - destruct P as (_ & K' & _ & Lib). split; [exact K' | exact (method_runs _ _ _ _ _ Lib)].
Qed.

End Runs.
