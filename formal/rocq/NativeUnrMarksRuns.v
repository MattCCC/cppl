(* The marks, met by runs of the host.

   NativeUnrMarksSurvey reads off the text of the kernel where an object of a
   marked class begins, ends and has a member called. Here the runs of
   NativeUnrScenarios are computed once more, one step after the other, and
   every call of a member of a marked class is taken down with the place it is
   called on. Each run keeps the discipline a host of the class's text relies
   on (runs_keep_marks): the constructor is called on a place that holds no
   object of the class yet, every other member on the place of an object whose
   constructor was called and whose destructor was not, and the destructor
   once, so that no object is left when the run has ended. In the run that the
   refusal of the allocator ends the destructors are called while the machine
   unwinds (unwinding_destroys, runs_meet_marks).

   These are runs, not a proof about every run: what holds of every text is
   the shape of NativeUnrMarksSurvey, and of the text of the kernel its
   survey. *)
From Stdlib Require Import List String ZArith Bool Arith.
From CppL Require Import NativeUnrTarget Syntax Checker Certificate Linear NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxRepresentation NativeKernelObjects NativeKernelEncoding NativeKernelRepresentation NativeKernelImageStorage
  NativeKernelSubtractionInputs NativeKernelPublicStack NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrMachine NativeUnrHistory NativeUnrWitness NativeUnrHost NativeUnrCalls NativeUnrClosed NativeUnrScenarios.
From CppL Require NativeCxxOperands NativeUnrMarks.
Module Marks := NativeUnrMarks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* A member of a marked class called: what it is to the library, the place it
   is called on, and whether the machine was unwinding. A member called on what
   is no place is astray. *)
Inductive met : Type :=
| Met (r : Marks.role) (p : place) (unwinding : bool)
| Astray (i : positive).

Section Meetings.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Variable M : Marks.marks.
Definition meeting (x : config) : list met :=
  match x with
  | Running (Invoke i args _) K _ =>
      match Marks.mark_at M i with
      | Some mk =>
          match args with
          | RLoc p :: _ => [Met (Marks.mark_role mk) p (match K with Unwinding _ :: _ => true | _ => false end)]
          | _ => [Astray i]
          end
      | None => []
      end
  | _ => []
  end.
(* The members met in the first n steps with the first pick. *)
Fixpoint meetings (n : nat) (x : config) : list met :=
  meeting x ++ match n with
               | O => []
               | S n => match step E enter open 0 x with Some (_, y) => meetings n y | None => [] end
               end.

(* The number of steps to the first configuration that meets a test, among the
   first n. *)
Fixpoint steps_to (test : config -> bool) (n : nat) (x : config) : nat :=
  match n with
  | O => O
  | S n => if test x then O else match step E enter open 0 x with Some (_, y) => S (steps_to test n y) | None => O end
  end.
(* The destructor of a marked class, called on a place while the machine
   unwinds. *)
Definition destroys_unwinding (x : config) : bool :=
  match x with
  | Running (Invoke j [RLoc _] _) (Unwinding _ :: _) _ =>
      match Marks.mark_at M j with Some mk => Marks.role_eqb (Marks.mark_role mk) Marks.Destroys | None => false end
  | _ => false
  end.
Lemma destroys_unwinding_exact : forall x, destroys_unwinding x = true ->
  exists j p k e K s mk, x = Running (Invoke j [RLoc p] k) (Unwinding e :: K) s /\
    Marks.mark_at M j = Some mk /\ Marks.mark_role mk = Marks.Destroys.
Proof.
  intros [c K s|e K s|o] H; try discriminate H.
  destruct c as [| | | | | | | | | | | | | | | | |j args k| | | |]; try discriminate H.
  destruct args as [|[v|p|q] [|a args]]; try discriminate H.
  destruct K as [|[a|h| |last|e|turn k'|k'] K]; try discriminate H. cbn [destroys_unwinding] in H.
  destruct (Marks.mark_at M j) as [mk|] eqn:A; [|discriminate H]. apply Marks.role_eqb_eq in H.
  exists j, p, k, e, K, s, mk. split; [reflexivity|]. exact (conj A H).
Qed.
End Meetings.

(* The discipline. `live` are the places whose constructor was called and whose
   destructor was not; the result is what is left of them at the end, and none
   where a call breaks the discipline. *)
Fixpoint without (p : place) (l : list place) : list place :=
  match l with
  | [] => []
  | q :: l => if NativeCxxOperands.place_same p q then l else q :: without p l
  end.
Fixpoint kept (live : list place) (ms : list met) : option (list place) :=
  match ms with
  | [] => Some live
  | Astray _ :: _ => None
  | Met r p _ :: ms =>
      let alive := existsb (NativeCxxOperands.place_same p) live in
      match r with
      | Marks.Constructs => if alive then None else kept (p :: live) ms
      | Marks.Destroys => if alive then kept (without p live) ms else None
      | _ => if alive then kept live ms else None
      end
  end.

(* The members a run of the host meets. *)
Definition host_marks : Marks.marks := Marks.program_marks (symbols captured) (functions captured).
Definition met_by (n : nat) (i : invocation) : list met :=
  meetings (NativeUnrTarget.environment i) (entered captured) (opened captured) host_marks n (launched i (symbol i)).
(* The run has returned or thrown within n steps, has kept the discipline and
   has left no object. *)
Definition keeps (n : nat) (i : invocation) : bool :=
  match after_steps n i, kept [] (met_by n i) with
  | Stopped (Returned _ _ | Raised _ _), Some [] => true
  | _, _ => false
  end.
(* The same without the places: what each member called is to the library, and
   whether the machine was unwinding. *)
Definition roles_met (n : nat) (i : invocation) : list (Marks.role * bool) :=
  flat_map (fun m => match m with Met r _ u => [(r, u)] | Astray _ => [] end) (met_by n i).

Lemma after_steps_runs : forall n i, exists es,
  runs (NativeUnrTarget.environment i) (entered captured) (opened captured) (launched i (symbol i)) es (after_steps n i).
Proof. intros n i. apply drive_runs. Qed.
(* An allocator that grants what the guard of the entry asks for, with which a
   run of check begins, and nothing after. *)
Definition after_the_guard : platform := spent_from 50.
(* A run of the host that the refusal of the allocator ends calls the
   destructor of a marked class on its way out: the machine unwinds, and the
   frame of the object holds the call. *)
Theorem unwinding_destroys : exists c im es j p k e K s mk fs t,
  (forall sigma, start source_host source_octets entry_point (before_call (Check c im) sigma)) /\
  runs (NativeUnrTarget.environment (Check c im)) (entered captured) (opened captured) (launched (Check c im) entry_point) es
    (Running (Invoke j [RLoc p] k) (Unwinding e :: K) s) /\
  Marks.mark_at host_marks j = Some mk /\ Marks.mark_role mk = Marks.Destroys /\
  runs (NativeUnrTarget.environment (Check c im)) (entered captured) (opened captured)
    (Running (Invoke j [RLoc p] k) (Unwinding e :: K) s) fs (Stopped (Raised t AllocationFailure)).
Proof.
  destruct (asks_begins after_the_guard 1) as [im B]; [vm_compute; reflexivity|]. set (i := Check (asks after_the_guard 1) im).
  set (n := steps_to (NativeUnrTarget.environment i) (entered captured) (opened captured) (destroys_unwinding host_marks) 1000
              (launched i (symbol i))).
  assert (D : destroys_unwinding host_marks (after_steps n i) = true) by (vm_compute; reflexivity).
  assert (H : match drive (NativeUnrTarget.environment i) (entered captured) (opened captured) 1000 (after_steps n i) with
              | Stopped o => runs_out o | _ => false end = true) by (vm_compute; reflexivity).
  destruct (after_steps_runs n i) as [es R].
  apply destroys_unwinding_exact in D as (j & p & k & e & K & s & mk & X & A & Ro). rewrite X in R, H.
  destruct (drive_runs (NativeUnrTarget.environment i) (entered captured) (opened captured) 1000
    (Running (Invoke j [RLoc p] k) (Unwinding e :: K) s)) as [fs F].
  destruct (drive (NativeUnrTarget.environment i) (entered captured) (opened captured) 1000
    (Running (Invoke j [RLoc p] k) (Unwinding e :: K) s)) as [| |[t r|t x| |]]; try discriminate H.
  destruct x; try discriminate H.
  exists (asks after_the_guard 1), im, es, j, p, k, e, K, s, mk, fs, t. exact (conj B (conj R (conj A (conj Ro F)))).
Qed.

(* The runs of NativeUnrScenarios: check publishing a goal, refusing another,
   ended by the refusal of the allocator and coming to a group that is
   arranged; define; and check under the Context define left. Each keeps the
   discipline. *)
Theorem runs_keep_marks : forall im,
  keeps 800 (Check (asks plain_platform 0) im) = true /\ keeps 1000 (Check (asks plain_platform 1) im) = true /\
  keeps 1000 (Check (asks after_the_guard 1) im) = true /\ keeps 2000 (Check asks_sum im) = true /\
  keeps 400 (Define offer) = true /\ keeps 1500 (Check asks_five im) = true.
Proof. intros im. split; [|split; [|split; [|split; [|split]]]]; vm_compute; reflexivity. Qed.
(* What each of them meets, in the order of the run. For these goals, which are
   equations proved by reflexivity, check makes its buffer of locals, hands it
   as a std::span to type_of for each of the two sides, clears it and makes its
   buffer of assumptions, and destroys the two: at the end of their scopes, or
   while the machine unwinds in the run that the refusal of the allocator ends.
   The run of define makes no object of a marked class. *)
Definition met_in_check (unwinding : bool) : list (Marks.role * bool) :=
  [(Marks.Constructs, false); (Marks.Spans, false); (Marks.Spans, false); (Marks.Method "clear", false);
   (Marks.Constructs, false); (Marks.Destroys, unwinding); (Marks.Destroys, unwinding)].
Theorem runs_meet_marks : forall im,
  roles_met 800 (Check (asks plain_platform 0) im) = met_in_check false /\
  roles_met 1000 (Check (asks plain_platform 1) im) = met_in_check false /\
  roles_met 1000 (Check (asks after_the_guard 1) im) = met_in_check true /\ roles_met 2000 (Check asks_sum im) = met_in_check false /\
  roles_met 400 (Define offer) = [] /\ roles_met 1500 (Check asks_five im) = met_in_check false.
Proof. intros im. split; [|split; [|split; [|split; [|split]]]]; vm_compute; reflexivity. Qed.
(* The guard of the entry (RFC 0069) makes no object of a marked class: where
   the allocator refuses its first request, or an object has a gap, the run
   meets none. *)
Theorem guard_meets_no_marks : forall im,
  keeps 1000 (Check (asks (example_platform true) 1) im) = true /\ roles_met 1000 (Check (asks (example_platform true) 1) im) = [] /\
  roles_met 200 (CheckGap gap_in_goal im) = [] /\ roles_met 200 (CheckGap gap_in_evidence im) = [] /\
  roles_met 200 (DefineGap bodiless) = [].
Proof. intros im. split; [|split; [|split; [|split]]]; vm_compute; reflexivity. Qed.
