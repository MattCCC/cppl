(* Time spent entering the matched universal introduction prefix. A
   function parameter occupies a fresh cell before each push. The
   first binder therefore cannot use the entry counter itself. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder NativeCxxPlatform NativeKernelFrameBufferContext
  NativeKernelFrameBufferLayers NativeKernelFrameBufferNested NativeKernelValidationClock.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.
Fixpoint introduction_ticks E (ts : list ty) h n m : Prop :=
  match ts with
  | [] => n <= m
  | T :: rest => exists i j, n < i /\ paid_push E h (enc_ty T) i j /\
      introduction_ticks E rest (S h) j m
  end.

Lemma introductions_later : forall ts E h n m, introduction_ticks E ts h n m ->
  forall l, m <= l -> introduction_ticks E ts h n l.
Proof.
  induction ts; intros E h n m Run l Bound; cbn [introduction_ticks] in *; [lia|].
  destruct Run as [i [j [Lo [Paid Tail]]]]. exists i, j.
  split; [exact Lo|]. split; [exact Paid|]. eapply IHts; eassumption.
Qed.

Definition timed_intro E ts G n m r :=
  (passed r /\ introduction_ticks E ts (length (G : list ty)) n m) \/ refused r.

Definition intro_case E ts Q e :=
  forall ds L G H ctx pl pa q k lim depth N n,
  proof_state ds L G H (RLoc ctx) (RLoc lim) pl pa N n ->
  fetch N q = Some (enc_of_prop (quantified ts Q)) -> prop_fits (quantified ts Q) ->
  away (RLoc q) pl pa ->
  fetch N k = Some (enc_evid (introductions ts e)) -> fits_evid (introductions ts e) ->
  away (RLoc k) pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  wp (kernel E (check_function "check_under" 0)
       [RLoc ctx; RLoc (at_cell pl); RLoc (at_cell pa); RLoc q; RLoc k; RLoc lim;
        RVal (VInt (KU 32) (Z.of_nat depth))])
    (fun s r => n <= next s /\ framed N pl pa (locals_value G) (premises_value H) s /\
      timed_intro E ts G n (next s) r)
    (disturbed_post N n pl pa substitution_fails) (State N n).

Lemma intro_nil : forall E, check_under_at E -> forall Q e, intro_case E [] Q e.
Proof.
  intros E Under Q e ds L G H ctx pl pa q k lim depth N n Start A F X B R Y D.
  eapply wp_mono; [exact (Under ds L G H (RLoc ctx) pl pa (RLoc q) (RLoc k) (RLoc lim)
    depth Q e N n Start A F X B R Y D)| |auto].
  intros s r [Time [Frame Check]]. split; [exact Time|]. split; [exact Frame|].
  destruct Check as [[Yes _]|No]; [left; now split|now right].
Qed.

Lemma call_introduction : forall E ts Q e, intro_case E ts Q e ->
  forall ds L G H ctx pl pa q k lim depth N n (P : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  proof_state ds L G H (RLoc ctx) (RLoc lim) pl pa N n ->
  fetch N q = Some (enc_of_prop (quantified ts Q)) -> prop_fits (quantified ts Q) ->
  away (RLoc q) pl pa ->
  fetch N k = Some (enc_evid (introductions ts e)) -> fits_evid (introductions ts e) ->
  away (RLoc k) pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  (forall gl ga m r, n <= m -> timed_intro E ts G n m r ->
     P (State (update pl (Cell gl (locals_value G)) (update pa (Cell ga (premises_value H)) N)) m) r) ->
  (forall gl vl ga va m x, n <= m -> substitution_fails x ->
     X (State (update pl (Cell gl vl) (update pa (Cell ga va) N)) m) x) ->
  wp (kernel E (check_function "check_under" 0)
       [RLoc ctx; RLoc (at_cell pl); RLoc (at_cell pa); RLoc q; RLoc k; RLoc lim;
        RVal (VInt (KU 32) (Z.of_nat depth))]) P X (State N n).
Proof.
  intros E ts Q e IH ds L G H ctx pl pa q k lim depth N n P X Start A F U B R Y D KQ KE.
  eapply wp_mono; [exact (IH ds L G H ctx pl pa q k lim depth N n Start A F U B R Y D)| |].
  - intros [M m] r [Hm [(gl & ga & EM) V]]. cbn [memory next] in *. subst M. auto.
  - intros [M m] x [Hm [(gl & vl & ga & va & EM) V]]. cbn [memory next] in *. subst M. auto.
Qed.
