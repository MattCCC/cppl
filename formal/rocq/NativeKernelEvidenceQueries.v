(* Validation below check_under has a live premise stack. Select type
   query order using the size of the actual proposition in this frame.
   Even on an exception the premise stack keeps its generation. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions NativeKernelEvidence NativeTypeAdmission
  NativeKernelChecker NativeKernelUnder NativeKernelSizes NativeKernelValidation NativeCxxPlatform NativeCxxOperandSelection
  NativeKernelBranchOrder NativeKernelWalkInputs NativeKernelMotiveInput NativeKernelValidationFrames NativeKernelCheckRefinement.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition nested_validation (E : platform) (pick : selection) (args : list rv) : exec rv :=
  match args with
  | [_; _; b; _; _] =>
      with_input_height b (fun h => validation_frames E pick h args)
  | _ => undefined
  end.

Lemma away_local : forall r l p, away r l p -> away r l l.
Proof. intros [] l a; cbn [away]; intuition. Qed.

Lemma proof_locals : forall ds L G H pc pd pl pa N n,
  proof_state ds L G H pc pd pl pa N n -> alone_state ds L G pc pd pl N n.
Proof.
  intros ds L G H pc pd pl pa N n (B & C & D & M & _ & Frame & _ & F & K & _ & _ & X & Y).
  exact (conj B (conj C (conj D (conj M (conj Frame (conj F (conj K
    (conj (away_local _ _ _ X) (away_local _ _ _ Y))))))))).
Qed.

Definition validated_frame ds G P N n pl pa :=
  fun (t : state) r =>
    n <= next t /\ (exists gl, memory t = update pl (Cell gl (locals_value G)) N) /\
    lookup pa (memory t) = lookup pa N /\ validated ds G P r.

Definition interrupted_frame N n pl pa :=
  fun (t : state) x =>
    n <= next t /\ (exists gl vl, memory t = update pl (Cell gl vl) N) /\
    lookup pa (memory t) = lookup pa N /\ only_allocation x.

Theorem validate_among_premises : forall E pick ds L G H pc pl pa b pd depth P N n,
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_prop P) ->
  fits_prop P -> away b pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  wp (nested_validation E pick
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))])
    (validated_frame ds G P N n pl pa) (interrupted_frame N n pl pa) (State N n).
Proof.
  intros E pick ds L G H pc pl pa b pd depth P N n Frame Gb Fb Ab D.
  pose proof Frame as (_ & _ & _ & _ & Different & _).
  assert (Start : forall f Q X,
     wp (f (S (argument_nodes N b))) Q X (State N n) ->
     wp (with_input_height b f) Q X (State N n)).
  { intros f Q X (o & End & Post). exists o. split; [exact End|exact Post]. }
  unfold nested_validation. apply Start.
  assert (Size : native_prop_size P < S (argument_nodes N b)).
  { rewrite (given_nodes _ _ _ Gb). pose proof (validation_height P). lia. }
  eapply (invoke_validation _ _ (validate_with_queries describe_kind_holds E pick _)
    ds L G pc pl b pd depth P N n _ _ Size
    (proof_locals _ _ _ _ _ _ _ _ _ _ Frame) Gb Fb (away_local _ _ _ Ab) D).
  - intros gl m r Time V. split; [exact Time|]. split; [now exists gl|].
    split; [apply lookup_update_away; congruence|exact V].
  - intros gl vl m x Time X. split; [exact Time|]. split; [now exists gl,vl|].
    split; [apply lookup_update_away; congruence|exact X].
Qed.

Lemma nested_call : forall E pick ds L G H pc pl pa b pd depth P N n
    (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_prop P) ->
  fits_prop P -> away b pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  (forall gl ga m r, n <= m -> validated ds G P r ->
     Q (State (update pl (Cell gl (locals_value G)) (update pa (Cell ga (premises_value H)) N)) m) r) ->
  (forall gl vl ga va m x, n <= m -> only_allocation x ->
     X (State (update pl (Cell gl vl) (update pa (Cell ga va) N)) m) x) ->
  wp (nested_validation E pick
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))]) Q X (State N n).
Proof.
  intros E pick ds L G H pc pl pa b pd depth P N n Q X Frame Gb Fb Ab D KQ KX.
  pose proof Frame as (_ & _ & _ & _ & _ & _ & [ga Old] & _).
  eapply wp_mono; [exact (validate_among_premises E pick _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Gb Fb Ab D)| |].
  - intros [M m] r [Time [[gl Store] [_ V]]]. cbn [memory] in Store. subst M.
    specialize (KQ gl ga m r Time V). now rewrite (update_self _ _ _ Old) in KQ.
  - intros [M m] x [Time [(gl & vl & Store) [_ F]]]. cbn [memory] in Store. subst M.
    specialize (KX gl vl ga (premises_value H) m x Time F). now rewrite (update_self _ _ _ Old) in KX.
Qed.

Definition validation_target E (order : option selection) :=
  match order with
  | Some pick => nested_validation E pick
  | None => kernel E (check_function "validate_proposition" 0)
  end.

Lemma invoke_query : forall E order, validate_at E -> forall ds L G H pc pl pa b pd depth P N n
    (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  proof_state ds L G H pc pd pl pa N n -> gives N b (enc_prop P) ->
  fits_prop P -> away b pl pa -> (Z.of_nat depth < 4294967296)%Z ->
  (forall gl ga m r, n <= m -> validated ds G P r ->
     Q (State (update pl (Cell gl (locals_value G)) (update pa (Cell ga (premises_value H)) N)) m) r) ->
  (forall gl vl ga va m x, n <= m -> only_allocation x ->
     X (State (update pl (Cell gl vl) (update pa (Cell ga va) N)) m) x) ->
  wp (validation_target E order
        [pc; RLoc (at_cell pl); b; pd; RVal (VInt (KU 32) (Z.of_nat depth))]) Q X (State N n).
Proof.
  intros E [pick|] V ds L G H pc pl pa b pd depth P N n Q X S0 Gb Fb Ab D KQ KX.
  - exact (nested_call E pick _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S0 Gb Fb Ab D KQ KX).
  - exact (call_validate E (S (native_prop_size P)) (validate_at_below _ _ V)
      ds L G H pc pl pa b pd depth P N n Q X (Nat.lt_succ_diag_r _) S0 Gb Fb Ab D KQ KX).
Qed.
