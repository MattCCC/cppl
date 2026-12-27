(* The sorted-range check in the captured FrameBuffer host. The private
   comparison sees the current client view and the concrete allocator.
   No history, future policy or matching label is an input to the check. *)
From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeSourceOctets NativeUnrTarget NativeUnrScope
  KernelEntry NativeObligations NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrAnswering NativeUnrRealize
  NativeUnrSortedHost NativeUnrSortedAnswering NativeUnrBufferMachine NativeUnrBufferSource
  NativeUnrBufferHost NativeUnrKernelMembers NativeUnrBufferEndpoint NativeUnrBufferClosed NativeUnrBufferExecution.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation plain := NativeUnrBufferEndpoint.host.

Definition valid (x : stage point) :=
  match x with
  | Within _ (E, (_, PRunning c K own h)) =>
      checked E enter open (Running c K (view kernel_anatomy own h))
  | _ => True
  end.
Definition fail (x : stage point) :=
  match x with
  | Calling _ _ _ _ => x
  | Within _ (E, (sigma, _)) => Within point (E, (sigma, PStopped Undefined))
  end.
Definition sorted_buffer := guarded plain valid fail.

Theorem live_buffer : forall x, live plain x -> valid x.
Proof.
  intros [i sigma pi|[E [tau p]]] L; [exact I|]. destruct p as [c K own h| | |]; try exact I.
  destruct (answering_prefix point stepP exitP initial observes clock policy smaller reflects fit
    buffer_refined _ L) as (i & [rho x] & (Here & _ & _ & [Time Seen] & _) & Checks).
  cbn [fst snd] in Time, Seen, Here. subst rho E.
  inversion Seen as [cmd stack holds st T| | |]; subst.
  exact (Checks (reply_at (allocator (environment i)))).
Qed.
Theorem failed_inspection : forall E sigma c K own h,
  ~ checked E enter open (Running c K (view kernel_anatomy own h)) ->
  forall e y, transition sorted_buffer (Within point (E, (sigma, PRunning c K own h))) e y <->
    e = Fault Library /\ y = Within point (E, (sigma, PStopped Undefined)).
Proof. intros E sigma c K own h Bad e y. apply failed_step. exact Bad. Qed.

Theorem same_starts : forall octets f s, start sorted_buffer octets f s <-> start plain octets f s.
Proof. intros. reflexivity. Qed.
Theorem same_buffer_paths : forall f s, start plain source_octets f s -> forall es t,
  NativeUnrTarget.path sorted_buffer s es t <-> NativeUnrTarget.path plain s es t.
Proof.
  intros f s S es t. exact (same_paths plain valid fail live_buffer s es t (live_start plain f s S)).
Qed.
Theorem sorted_buffer_refined : m7 sorted_buffer.
Proof. exact (guarded_m7 plain valid fail live_buffer buffer_refined). Qed.

(* Every source call retains an actual label, and that same labelled
   start completes on the guarded host for all subsequent choices. *)
Theorem sorted_calls : forall i sigma, owed i -> fit (environment i) ->
  made_plainly point stepP exitP initial fit (context_given i) ->
  exists pi, start sorted_buffer source_octets (symbol i) (Calling point i sigma pi) /\
    represented (NativeUnrEveryPlatform.answered i pi) /\
    completes sorted_buffer (NativeUnrEveryPlatform.answered i pi) (Calling point i sigma pi).
Proof.
  intros i sigma O Fit Made. destruct (buffer_starts i sigma O Fit Made) as (pi & S).
  assert (Pub : symbol i = entry_point \/ symbol i = define_point)
    by (destruct i; first [left; reflexivity|right; reflexivity]).
  destruct (proj2 (proj1 sorted_buffer_refined _ Pub) _ S) as (j & A & _ & R & C).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in A. injection A as <-.
  exists pi. exact (conj S (conj R C)).
Qed.
