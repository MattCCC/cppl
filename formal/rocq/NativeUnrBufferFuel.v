(* The only ordinary destructor in the function table is Scope::~Scope.
   Follow its conversion and increment on the actual receiver. During
   unwinding a throwing conversion cannot reach the caller. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxMachine NativeCxxSemantics
  NativeCxxInteger NativeCxxPlatform NativeKernelProgram NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform
  NativeUnrBufferJoin NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferHandlers
  NativeUnrBufferDimensions.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrMarks NativeUnrRun NativeUnrCalls NativeUnrRunWithin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).

Definition entered_flag p := NativeCxxValue.member p 106%positive.
Definition fuel_at p := NativeCxxValue.member p 105%positive.
Definition left_at p := NativeCxxValue.member p 104%positive.
Definition finish_cleanup := Leave (Return (RVal VUnit)).
Definition increase p :=
  L.compound kernel_layout BAdd (left_at p) (RVal (VInt (KI 32) 1)) (fun _ => finish_cleanup).
Definition fuel_scope := Scope
  ["detail::BuilderFuel::Scope::";"detail::BuilderFuel::";"detail::";""]
  "detail::BuilderFuel::Scope" "kernel/include/cppl/kernel/builder_fuel.hpp" [].
Definition increase_statement := SExpr (EUn UPreInc (EMember (EId "fuel_" []) "remaining_")).
Definition arm p stmt :=
  Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables NativeUnrRun.kernel_marks
    fuel_scope (ByValue RUnit) None [("this",LRef RAny p)] stmt (fun _ => L.done CNext).
Definition condition_cont p (yes : bool) :=
  L.then_ (L.then_ (if yes then arm p increase_statement else arm p SSkip)
    (L.done CNext)) (L.done CNext)
    (fun c => Text.returned (ByValue RUnit) c (fun r => Leave (Return r))).

Local Ltac dispatch_scope n p :=
  let prog := eval vm_compute in (kernel_function n) in
  let code := match prog with Some ?f => f end in
  let Decl := fresh "Decl" in
  assert (Decl : kernel_function n = Some code) by (vm_compute; reflexivity);
  rewrite NativeUnrCalls.same_entered;
  pose proof (NativeUnrRunWithin.entered_function n code 0%N [RLoc p] Decl) as Loaded;
  cbn [NativeUnrMarks.variant] in Loaded;
  rewrite Loaded; clear Loaded Decl.

Lemma fuel_body : forall p,
  enter 25 [RLoc p] = Enter Noexcept
    (Text.truth (casts kernel_tables) (RLoc (entered_flag p)) (condition_cont p)).
Proof.
  intro p. dispatch_scope 25%positive p. reflexivity.
Qed.

Definition increment_code p := match condition_cont p true with
  | Peek _ k => k | _ => fun _ => Stuck Access end.

Lemma condition_result : forall p yes, condition_cont p yes =
  if yes then Peek (fuel_at p) (increment_code p) else finish_cleanup.
Proof. intros p []; reflexivity. Qed.

Lemma actual_increment : forall p v,
  increment_code p v = increase (match v with VRef q => q | _ => fuel_at p end).
Proof. intros p []; reflexivity. Qed.

Lemma flag_body : forall p,
  enter 28 [RLoc p] = Enter Noexcept
    (L.into kernel_layout (RInt KBool) (RLoc (entered_flag p))
      (fun v => Leave (Return (RVal v)))).
Proof. intro p. dispatch_scope 28%positive p. reflexivity. Qed.

Section Cleanup.
Variable i : invocation.
Hypothesis Check : checking i.
Hypothesis Ow : owed i.

Definition visited x := exists G sigma, led i G (sigma,x).
Definition response := reply_at (environment i) 0.
Local Abbreviation E := (replying (environment i) (fun _ => response)).

Lemma proceed : forall x ev y, visited x ->
  (forall n, NativeUnrMachine.step E enter open n x = Some (ev,y)) -> visited y.
Proof.
  intros x ev y (G & sigma & Run) Next.
  exists (ghosted G x), (rest_of x sigma). refine (LedNext i _ _ response ev _ Run _).
  unfold stepping, pace. cbn [snd fst]. rewrite Next. reflexivity.
Qed.

Lemma no_fault : forall c K s op, visited (Running c K s) ->
  perform E enter open 0 c K s <> wrong op.
Proof.
  intros c K s op (G & sigma & Run) Bad.
  apply (checking_fault _ _ _ _ _ _ op Check Ow Run).
  destruct c; try exact Bad. discriminate.
Qed.

Lemma read_next : forall p k K s, visited (Running (Load p k) K s) ->
  exists v, fetch (memory s) p = Some v /\ visited (Running (k v) K s).
Proof.
  intros p k K s At. pose proof (no_fault _ _ _ Access At) as Ok.
  cbn [perform] in Ok. destruct (fetch (memory s) p) as [v|] eqn:Read; [|contradiction].
  exists v. split; [reflexivity|]. refine (proceed _ (Action Access) _ At _).
  intro n. cbn [NativeUnrMachine.step perform]. rewrite Read.
  destruct v; first [reflexivity|contradiction].
Qed.

Lemma resume : forall c K s, visited (Running (Leave c) (Noexcept :: K) s) ->
  visited (Running c K s).
Proof. intros * At. exact (proceed _ (Action Control) _ At (fun _ => eq_refl)). Qed.

Lemma discharged : forall x K s, visited (Unwound x (Noexcept :: K) s) -> False.
Proof.
  intros x K s At. destruct (proceed _ (Action Unwind) (Stopped Terminated) At
    (fun _ => eq_refl)) as (G & sigma & Ended).
  exact (checking_safe _ _ _ Check Ow Ended (or_intror eq_refl)).
Qed.

Lemma paid_next : forall ds c K s, visited (Running (Acquire ds c) (Noexcept :: K) s) ->
  visited (Running c (Noexcept :: K) (tick s)).
Proof.
  intros ds c K s At.
  pose proof (proceed _ (RequestAt (next s) 0 ds)
    (match serve E (next s) 0 ds with
     | Some e => Unwound e (Noexcept :: K) (tick s)
     | None => Running c (Noexcept :: K) (tick s) end) At (fun _ => eq_refl)) as Go.
  destruct (serve _ _ _ _) as [e|]; [exact (False_rect _ (discharged _ _ _ Go))|exact Go].
Qed.
Lemma cannot_stick : forall op K s, visited (Running (Stuck op) K s) -> False.
Proof. intros op K s At. exact (no_fault _ _ _ op At eq_refl). Qed.

Lemma no_raise : forall e K s, visited (Running (Raise e) (Noexcept :: K) s) -> False.
Proof.
  intros * At. apply (discharged e K s). exact (proceed _ (Action Throw) _ At (fun _ => eq_refl)).
Qed.

Lemma calls : forall j args k K s, visited (Running (Invoke j args k) K s) ->
  visited (Running (enter j args) (Caller k :: K) s).
Proof. intros * At. exact (proceed _ (Action Control) _ At (fun _ => eq_refl)). Qed.

Lemma noexcept_body : forall c K s, visited (Running (Enter Noexcept c) K s) ->
  visited (Running c (Noexcept :: K) s).
Proof. intros * At. exact (proceed _ (Action Control) _ At (fun _ => eq_refl)). Qed.

Lemma copy_next : forall v k K s, visited (Running (L.copy v k) (Noexcept :: K) s) ->
  exists t, memory t = memory s /\ visited (Running (k v) (Noexcept :: K) t).
Proof.
  intros v k K s At. unfold L.copy in At. destruct (copying v).
  - destruct (owns_storage v).
    + exists (tick s). split; [reflexivity|]. exact (paid_next (copy_needs v) _ _ _ At).
    + now exists s.
  - exfalso. apply (no_raise InvalidBoxFailure K (tick s)). exact (paid_next (copy_needs v) _ _ _ At).
  - exact (False_rect _ (cannot_stick _ _ _ At)).
Qed.

Lemma flag_read : forall p k K s, visited (Running (Invoke 28 [RLoc p] k) K s) ->
  exists t w, memory t = memory s /\ visited (Running (k (RVal w)) K t).
Proof.
  intros p k K s At. apply calls in At. rewrite flag_body in At. apply noexcept_body in At.
  cbn [L.into L.obtain L.sequel L.load] in At.
  destruct (read_next _ _ _ _ At) as (v & _ & Found).
  destruct (copy_next _ _ _ _ Found) as (t & Same & Got).
  cbn [L.initialize] in Got. unfold L.given in Got.
  destruct (coerce _ _ _ _) as [w|]; [|exact (False_rect _ (cannot_stick _ _ _ Got))].
  exists t,w. split; [exact Same|].
  exact (proceed _ (Action Control) _ (resume _ _ _ Got) (fun _ => eq_refl)).
Qed.

Lemma truth_next : forall v k K s, visited (Running (L.truthy v k) K s) ->
  exists yes, visited (Running (k yes) K s).
Proof.
  intros v k K s At. destruct v; try solve [exfalso; exact (cannot_stick _ _ _ At)].
  all: try match goal with t : ikind |- _ => destruct t end.
  all: first [eexists; exact At|exfalso; exact (cannot_stick _ _ _ At)].
Qed.

Lemma fuel_branch : forall p K s,
  visited (Running (Text.truth (casts kernel_tables) (RLoc (entered_flag p)) (condition_cont p)) K s) ->
  exists t yes, memory t = memory s /\ visited (Running (condition_cont p yes) K t).
Proof.
  intros p K s At. cbn [Text.truth L.read L.sequel L.load] in At.
  destruct (read_next _ _ _ _ At) as (v & _ & T).
  destruct v; try solve [exists s; destruct (truth_next _ _ _ _ T) as [yes Next]; now exists yes].
  assert (Casts : casts kernel_tables = [(9%positive,28%positive)]) by (vm_compute; reflexivity).
  rewrite Casts in T. cbn [for_class] in T.
  destruct (Pos.eqb _ _) eqn:C; [|exact (False_rect _ (cannot_stick _ _ _ T))].
  destruct (flag_read _ _ _ _ T) as (t & w & Same & Truth).
  destruct (truth_next _ _ _ _ Truth) as (yes & Go). now exists t,yes.
Qed.

Definition same_dimensions s t :=
  forall q, dimension (fetch (memory s) q) = dimension (fetch (memory t) q).

Lemma peek_next : forall p k K s, visited (Running (Peek p k) K s) ->
  exists v, fetch (memory s) p = Some v /\ visited (Running (k v) K s).
Proof.
  intros p k K s At. pose proof (no_fault _ _ _ Access At) as Ok.
  cbn [perform] in Ok. destruct (fetch (memory s) p) as [v|] eqn:Read; [|contradiction].
  exists v. split; [reflexivity|]. refine (proceed _ (Action Access) _ At _).
  intro n. cbn [NativeUnrMachine.step perform]. rewrite Read. reflexivity.
Qed.

Lemma store_number : forall p k z l y c K s,
  fetch (memory s) p = Some (VInt k z) ->
  visited (Running (Write false p (VInt l y) c) K s) ->
  exists t, same_dimensions s t /\ visited (Running c K t).
Proof.
  intros p k z l y c K s Read At. pose proof (no_fault _ _ _ Access At) as Ok.
  cbn [perform] in Ok. destruct (assign _ _ _ _) as [M|] eqn:Write; [|contradiction].
  exists (State M (next s)). split.
  - intro q. symmetry. exact (integer_size _ _ _ _ _ _ _ Read Write q).
  - refine (proceed _ (ChangeCell false p (VInt l y)) _ At _).
    intro n. cbn [NativeUnrMachine.step perform]. rewrite Write. reflexivity.
Qed.

Lemma increased : forall p K s, visited (Running (increase p) K s) ->
  exists t, same_dimensions s t /\ visited (Running finish_cleanup K t).
Proof.
  intros p K s At. cbn [increase L.compound L.read L.sequel L.done L.load] in At.
  destruct (read_next _ _ _ _ At) as (x & Read & Go).
  destruct x as [k z| | | | | | | | | | | | | | | | | | | |];
    try solve [exfalso; exact (cannot_stick _ _ _ Go)].
  cbn [L.binary L.integer] in Go.
  destruct (arith BAdd k z (KI 32) 1) as [[l y]|] eqn:Add; [|exact (False_rect _ (cannot_stick _ _ _ Go))].
  destruct (peek_next _ _ _ _ Go) as (old & Peeked & Written).
  rewrite Read in Peeked. injection Peeked as <-.
  exact (store_number _ _ _ _ _ _ _ _ Read Written).
Qed.

Lemma cleanup_finished : forall p K s,
  visited (Running (enter 25 [RLoc p]) K s) ->
  exists t, same_dimensions s t /\ visited (Running (Return (RVal VUnit)) K t).
Proof.
  intros p K s At. rewrite fuel_body in At. apply noexcept_body in At.
  destruct (fuel_branch p _ _ At) as (u & yes & Same & Go).
  rewrite condition_result in Go. destruct yes.
  - destruct (peek_next _ _ _ _ Go) as (v & _ & Found).
    rewrite actual_increment in Found.
    destruct (increased _ _ _ Found) as (t & Preserved & Done).
    exists t. split; [intro q; now rewrite <- Same; apply Preserved|exact (resume _ _ _ Done)].
  - exists u. split; [intro q; now rewrite Same|exact (resume _ _ _ Go)].
Qed.

Theorem fuel_discharged : forall ex p K s,
  visited (Unwound ex (fuel_cleanup p :: K) s) ->
  exists t, same_dimensions s t /\ visited (Unwound ex K t).
Proof.
  intros ex p K s At.
  pose proof (proceed _ (Action Destroy)
    (Running (Invoke 25 [RLoc p] (fun _ => Cleaned)) (Unwinding ex :: K) s) At
    (fun _ => eq_refl)) as Invoked.
  destruct (cleanup_finished _ _ _ (calls _ _ _ _ _ Invoked)) as (t & Same & Returned).
  pose proof (proceed _ (Action Control) (Running Cleaned (Unwinding ex :: K) t)
    Returned (fun _ => eq_refl)) as Done.
  exists t. split; [exact Same|exact (proceed _ (Action Destroy) _ Done (fun _ => eq_refl))].
Qed.

End Cleanup.
