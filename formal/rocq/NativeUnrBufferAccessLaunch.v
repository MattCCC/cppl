(* The public call is made with four checked arguments. Borrowing one
   keeps a caller place. Materializing one gives it an ordinary fresh
   cell. None of these cells can be the offending receiver. *)
From Stdlib Require Import List Bool Arith ZArith Relations String.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessGrant
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeKernelEncoding NativeUnrBufferReview NativeUnrBufferProtection NativeUnrMarks NativeUnrBufferInput NativeUnrBufferCalls
  NativeUnrBufferAgreement NativeUnrBufferClosures NativeUnrBufferStructural NativeUnrBufferWholeStore
  NativeUnrBufferDecl NativeUnrBufferAccessMembers NativeUnrBufferAccessHandles
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferStatements NativeUnrBufferAccessBinding
  NativeUnrBufferAccessPlans NativeUnrBufferRoots NativeUnrBufferCountOrigin NativeUnrBufferCounts.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrCalls NativeUnrArgumentPositions KernelEntry NativeKernelGuardWalks NativeKernelGuardEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module W := NativeUnrBufferWholeUses.
Module A := NativeUnrBufferAccessArithmetic.
Module Survey := NativeUnrMarksSurvey.
Module Args := NativeUnrArgumentPositions.

Definition public_names c p e l : links :=
  [("limits", LRef (RClass C_CoreLimits) l); ("proof", LRef (RClass C_ProofTerm) e);
   ("proposition", LRef (RClass C_Proposition) p); ("context", LRef (RClass C_Context) c)].

Lemma public_scope : forall c p e l,
  @respects stack_only unobserved _ (bound_body c p e l).
Proof.
  intros. unfold bound_body. apply body_scope.
  - exact (@all_bodies stack_only unobserved _ _ _ NativeKernelGuardWalks.check_tree_is eq_refl).
  - repeat (apply linked_cons; [|exact I]). apply linked_empty.
Qed.

Lemma public_arguments : forall i, checking i ->
  symbol i = KernelEntry.entry_point /\ exists c p e l, arguments i = [c;p;e;l].
Proof.
  intros [| | |] Check; try contradiction; (split; [reflexivity|do 4 eexists; reflexivity]).
Qed.

Section Handles.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation held := (handle i z).
Local Abbreviation mutable := (A.write_target i a).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation regular := (@respects stack_only unobserved _).
Local Abbreviation public := (parameters z i a NativeKernelGuardWalks.check_scope).

Lemma caller_place : checking i -> owed i -> next (store_at i) <= a -> forall p,
  In (RLoc p) (arguments i) \/ In (RMove p) (arguments i) -> writes p.
Proof.
  intros * Check Ow Fresh p Here.
  assert (Under : under_argument i p).
  { exists p,[]. split; [exact Here|]. split; [reflexivity|now rewrite app_nil_r]. }
  split; [now right|]. apply Nat.lt_neq.
  exact (Nat.lt_le_trans _ _ _ (argument_low _ _ Check Ow Under) Fresh).
Qed.

Lemma public_values : checking i -> owed i -> next (store_at i) <= a ->
  Forall (fun r => gives r /\ mutable r) (arguments i).
Proof.
  intros Check Ow Fresh. apply Forall_forall. intros [v|p|p] Here.
  - destruct (proj1 (Forall_forall _ _) (checking_trees _ Check Ow) _ Here)
      as (u & Read & Tree & _). specialize (Read 0). injection Read as <-.
    split; [|intros q Eq; discriminate]. apply linkfree_permitted. intros w Inside Alias.
    pose proof (Tree w Inside) as Plain.
    destruct w; try contradiction.
    match goal with t : option place |- _ => destruct t; contradiction end.
  - pose proof (caller_place Check Ow Fresh p (or_introl Here)) as Right.
    split; [exact (writable_read i a _ Right)|intros q Eq; injection Eq as <-; exact Right].
  - split; [exact (caller_place Check Ow Fresh _ (or_intror Here))|intros q Eq; discriminate].
Qed.

Lemma public_bindings : forall c p e l, writes c -> writes p -> writes e -> writes l ->
  public (public_names c p e l).
Proof.
  intros * C P E L. unfold public_names.
  apply add_parameter; [|exact I|exact (writable_read i a _ L)].
  apply add_parameter; [|exact I|exact (writable_read i a _ E)].
  apply add_parameter; [|exact I|exact (writable_read i a _ P)].
  apply add_parameter; [apply parameters_empty|exact I|exact (writable_read i a _ C)].
Qed.

Definition public_body := forall c p e l,
  public (public_names c p e l) -> writes c -> writes p -> writes e -> writes l ->
  checked (bound_body c p e l) (fun _ => True).

Lemma public_program : forall c p e l,
  Forall (fun r => gives r /\ mutable r) [c;p;e;l] -> public_body ->
  checked (top_call [c;p;e;l]) (fun _ => True).
Proof.
  intros * Values Body. rewrite top_arguments.
  destruct (Forall_inv Values) as [C MC]. apply Forall_inv_tail in Values.
  destruct (Forall_inv Values) as [P MP]. apply Forall_inv_tail in Values.
  destruct (Forall_inv Values) as [E ME]. apply Forall_inv_tail in Values.
  destruct (Forall_inv Values) as [L ML].
  apply reference_result; [exact C| |].
  - intro. repeat (apply reference_scope; intro). apply public_scope.
  - intros x [_ [RC _]]. apply reference_result; [exact P| |].
    + intro. repeat (apply reference_scope; intro). apply public_scope.
    + intros y [_ [RP _]]. apply reference_result; [exact E| |].
      * intro. apply reference_scope. apply public_scope.
      * intros u [_ [RE _]]. apply reference_result; [exact L|apply public_scope|].
        intros v [_ [RL _]]. apply Body; [apply public_bindings| | | |]; auto.
Qed.
End Handles.

Lemma public_start {refs : reference_policy} {track : route} : forall z i a,
  (forall n, checking i -> owed i -> NativeUnrKernelMembers.fit (NativeUnrTarget.environment i) ->
    next (store_at i) <= a -> public_body z i a n) ->
  forall n, @excludes refs (FirstPrefix z) i a n (launched i (symbol i)).
Proof.
  intros z i a Body n G sigma Try.
  pose proof Try as (Check & Ow & Fit & Fresh & _).
  destruct (public_arguments i Check) as [Symbol (c & p & e & l & Args)].
  pose proof (public_values i a Check Ow Fresh) as Values. rewrite Args in Values.
  unfold launched in Try. rewrite Symbol,Args in Try.
  destruct (continue_command _ _ _ _ _ _ _ _ Try (fun q H => match H with end) I)
    as (m & E & pick & ev & y & Le & Step & Pending).
  injection Step as _ <-. rewrite top_enter in Pending.
  refine (public_program z i a m c p e l Values (Body m Check Ow Fit Fresh)
    [Caller Return] Return _ _ _ _ _ _ Pending).
  + apply catch_caller, catch_nil.
  + intros r _. apply protect_return, return_out.
  + intros. exact I.
Qed.

Theorem stays_body {refs : reference_policy} : stays <-> forall z i a n, checking i -> owed i ->
  NativeUnrKernelMembers.fit (NativeUnrTarget.environment i) -> next (store_at i) <= a -> public_body z i a n.
Proof.
  split.
  - intros Stays * Check Ow Fit Fresh c p e l Env C P E L K k Catch Next Tail s G sigma Try.
    destruct Try as (_ & _ & _ & _ & _ & _ & m & _ & Suffix).
    destruct (distance_suffix _ _ _ _ Suffix) as (u & _ & H & tau & cmd & J & t & q & _ & Hit & _).
    exact (proj1 client_targets (proj1 NativeUnrBufferCounts.stays_access Stays) _ _ _ _ _ _ _ Check Ow Fit Hit).
  - intros Body. apply (proj2 stays_first_prefix). intros i a n z.
    exact (public_start z i a (Body z i a) n).
Qed.
