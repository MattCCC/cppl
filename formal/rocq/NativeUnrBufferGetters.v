(* capacity() and data(): the two member functions of FrameBuffer that
   nothing in the kernel's text calls.

   Place under the M7 theorem. NativeUnrBufferCode.kernel_members_covered
   lists the member functions of the class and kernel_uses_covered what
   client code does with a buffer. These two are in the first list, no
   client code calls them and no other member function does. The library
   of source_host has no operation for either (NativeCxxMachine.method), so
   the host owes nothing for them and no theorem of
   NativeUnrBufferAgreement speaks of them. Their contracts are here so
   that every member function of the class, run from its text, has one:
   each returns what the header holds and changes nothing.

   The pointer data() returns is the place of the first slot of the
   storage, or null. It is no value of client code and
   NativeUnrBufferAgreement.handed gives nothing for it. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelFrameBuffer NativeUnrTarget NativeUnrBufferMachine NativeUnrBufferLibrary NativeUnrBufferSource
  NativeUnrBufferCode NativeUnrBufferLogic NativeUnrBufferContracts.
Import ListNotations.
Local Open Scope list_scope.

Lemma code_90_eq : forall E t o l, member_body kernel_names E kernel_functions o t 90 [HLoc l] = code_90 E t o l.
Proof. same. Qed.
Lemma code_91_eq : forall E t o l, member_body kernel_names E kernel_functions o t 91 [HLoc l] = code_91 E t o l.
Proof. same. Qed.

Section Getters.
Variable E : platform.
Local Abbreviation L := kernel_layout.
Local Abbreviation F := kernel_anatomy.
Local Abbreviation body := (member_body kernel_names E kernel_functions kernel_ops).
Local Abbreviation does := (bwp E (kernel_buffer E)).

(* capacity(). *)
Lemma capacity_body : forall t a g data n cap M c A B op q,
  lookup a M = Some (Cell g (header F t data n cap)) -> word cap ->
  does (body t 90 [HLoc (Raw (at_cell a))]) (HStore (State M c) A B op q)
    (fun ns h' r => ns = [] /\ h' = HStore (State M c) A B op q /\ r = Normal (HVal (VSize cap))).
Proof.
  intros t a g data n cap M c A B op q Hc W k K. rewrite code_90_eq. unfold code_90. open.
  go. rewrite convert_size by exact W. go. returns. auto.
Qed.
Theorem capacity_contract : forall t a g data xs cap M c A B op q,
  buffer_at E t a g data xs cap (HStore (State M c) A B op q) ->
  does (member_call F 90 true false false (at_cell a) []) (HStore (State M c) A B op q)
    (fun ns h' r => ns = [Looked (Seen (Raw (at_cell a))) (header F t data (List.length xs) cap)] /\
                    h' = HStore (State M c) A B op q /\ r = Normal (HVal (VSize cap))).
Proof.
  intros t a g data xs cap M c A B op q (Hc & Le & Fit & _ & _).
  eapply member_call_rule;
    [exact Hc | apply (capacity_body t a g data (List.length xs) cap); [exact Hc | exact (fits_word E _ _ Fit)] |].
  intros ns h' r (-> & -> & ->). cbn [opening app]. auto.
Qed.

(* data(). *)
Lemma data_body : forall t a g data n cap M c A B op q,
  lookup a M = Some (Cell g (header F t data n cap)) ->
  does (body t 91 [HLoc (Raw (at_cell a))]) (HStore (State M c) A B op q)
    (fun ns h' r => ns = [] /\ h' = HStore (State M c) A B op q /\
       r = Normal (HVal (VPtr (option_map (fun b => slot b 0) data)))).
Proof.
  intros t a g data n cap M c A B op q Hc k K. rewrite code_91_eq. unfold code_91. open.
  go. returns. auto.
Qed.
Theorem data_contract : forall t a g data xs cap M c A B op q,
  buffer_at E t a g data xs cap (HStore (State M c) A B op q) ->
  does (member_call F 91 true false false (at_cell a) []) (HStore (State M c) A B op q)
    (fun ns h' r => ns = [Looked (Seen (Raw (at_cell a))) (header F t data (List.length xs) cap)] /\
       h' = HStore (State M c) A B op q /\ r = Normal (HVal (VPtr (option_map (fun b => slot b 0) data)))).
Proof.
  intros t a g data xs cap M c A B op q (Hc & _).
  eapply member_call_rule; [exact Hc | apply (data_body t a g data (List.length xs) cap); exact Hc |].
  intros ns h' r (-> & -> & ->). cbn [opening app]. auto.
Qed.

End Getters.
