(* What a run asks the platform for, and a platform that grants it.
   The evaluator gives a call its outcome and keeps no record of the storage
   asked for on the way. The machine of NativeUnrMachine performs the same text
   one operation after the other and shows every request as an event. So the
   requests of a run are those of the machine's run of its text, and a storage
   exception of the evaluator is the answer to one of them (NativeUnrRealize).
   Where the platform serves each of them, no storage exception ends the run.
   Nothing here says that a run ends. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxSemantics NativeKernelProgram NativeUnrMachine NativeUnrRealize NativeUnrProgram NativeUnrRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The program p of the machine does what m computes, from every store and at
   every depth: p is a text of m. *)
Definition performs (E : platform) (m : exec rv) (p : L.prog rv) : Prop :=
  forall near, realizes E kernel_enter kernel_open near m p.

(* The run of p from s with the picks of sigma, as far as it goes, asks for the
   storage ds as the part-th request of its operation op. *)
Definition asks_for (E : platform) (p : L.prog rv) (sigma : nat -> nat) (s : state) (op part : nat) (ds : list need) : Prop :=
  exists es x, drawn E kernel_enter kernel_open sigma 0 (Running (p Return) [] s) es x /\ In (RequestAt op part ds) es.

(* What a platform must do for a run of p from s: serve every request that this
   run makes, so that no length in it is above a limit and the allocator refuses
   none of it. Of a request that the run does not make nothing is asked, nor
   that the run returns. NativeKernelGrantedCheck.meagre does it for a run of
   check and refuses every request of any other operation. *)
Definition grants (E : platform) (p : L.prog rv) (s : state) : Prop :=
  exists sigma, forall op part ds, asks_for E p sigma s op part ds -> serve E op part ds = None.

(* A storage exception of the evaluator answers a request of the run. *)
Theorem refused_request : forall E m p s, performs E m p ->
  forall d t e, m d s = Some (Raised t e) -> storage_failure e = true ->
  forall sigma, exists op part ds, asks_for E p sigma s op part ds /\ serve E op part ds = Some e.
Proof.
  intros E m p s Runs d t e End Fail sigma. pose proof (Runs d s) as R. rewrite End in R.
  destruct (leads_drawn _ _ _ _ _ _ (R Return []) sigma 0) as (es & Run & Paid).
  destruct (Paid Fail) as (op & part & ds & Seen & Said). exists op, part, ds. split; [|exact Said].
  exists es, (Unwound e [] t). exact (conj Run Seen).
Qed.
Theorem granted_outcome : forall E m p s, performs E m p -> grants E p s ->
  forall d t e, m d s = Some (Raised t e) -> storage_failure e = false.
Proof.
  intros E m p s Runs [sigma Grant] d t e End. destruct (storage_failure e) eqn:Fail; [exfalso|reflexivity].
  destruct (refused_request E m p s Runs d t e End Fail sigma) as (op & part & ds & Ask & Said).
  rewrite (Grant op part ds Ask) in Said. discriminate Said.
Qed.

(* Where the order number of E names a trial, the evaluator runs one operand of
   a group on its own first. No run of the machine does that, so what the trial
   asks for is no request of the text. choosing_as E has the answers and the
   orders of E (NativeUnrRun.answers_alike, orders_alike) and names no trial. *)
Definition names_no_trial (E : platform) : Prop := forall n, widest <= turn E n.
Theorem choosing_names_no_trial : forall E, names_no_trial (choosing_as E).
Proof. exact tries_none. Qed.

(* Every call of the kernel is performed by its own text, at every entry of the
   function (NativeUnrMarks). NativeUnrRun.kernel_entered says it of the
   evaluator on choosing_as E; here the evaluator is on E itself. *)
Lemma kernel_at_performed : forall E, names_no_trial E -> forall near depth i code args,
  realizes E kernel_enter kernel_open near (kernel_at E depth i args)
    (Text.call (Marks.variant (Marks.mk_limit kernel_marks) i code) args).
Proof.
  intros E Trials near depth. induction depth as [|depth IH]; intros i code args; [apply realizes_diverge|]. cbn [kernel_at]. unfold kernel_body.
  destruct (kernel_function i) as [f|] eqn:F; [|apply realizes_undefined].
  destruct (kernel_function_entry i f code F) as [Unmarked Entry].
  apply (realizes_invoke E kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks near _ _ args
    (Text.run_function kernel_names kernel_global kernel_layout kernel_tables kernel_marks code f args)).
  - exact (realizes_run_function E E (fun _ _ _ => eq_refl) widest ltac:(unfold widest; lia) Trials (fun _ _ _ _ _ => eq_refl)
      kernel_enter kernel_names kernel_global kernel_layout kernel_tables kernel_marks near _ IH kernel_marked kernel_tabled code f args
      (kernel_function_plain i f F)).
  - unfold kernel_enter, Text.function_body, Text.function_program. rewrite Unmarked, (kernel_entry_untabled i f code F), Entry.
    cbn [fst snd]. rewrite F. reflexivity.
Qed.
Theorem kernel_performed : forall E, names_no_trial E -> forall i code args,
  performs E (kernel E i args) (Text.call (Marks.variant (Marks.mk_limit kernel_marks) i code) args).
Proof. intros E Trials i code args near s. exact (kernel_at_performed E Trials near near i code args s). Qed.

(* ------------------------------------------------------------------------ *)
(* Platforms that grant a run.                                               *)

(* An allocator that refuses nothing grants a run whose lengths are within the
   limits of the library and of objects. *)
Definition refuses_nothing (E : platform) : Prop := forall op i r, refuses E op i r = false.
Definition within_limits (E : platform) (op : nat) (d : need) : Prop :=
  match demand_of E op d with Invalid _ _ => False | Enough => True | Ask r => (bytes r <= difference_max)%Z end.
Lemma unrefused_serve : forall E, refuses_nothing E -> forall op ds i, Forall (within_limits E op) ds -> serve E op i ds = None.
Proof.
  intros E None op ds. induction ds as [|d ds IH]; intros i F; [reflexivity|]. inversion F as [|x l D F']; subst. cbn [serve].
  unfold within_limits in D. destruct (demand_of E op d) as [a l| |r]; [contradiction | exact (IH _ F') |].
  destruct (Z.ltb_spec difference_max (bytes r)); [exfalso; lia|]. rewrite None. exact (IH _ F').
Qed.
Theorem unrefused_grants : forall E p s, refuses_nothing E ->
  (exists sigma, forall op part ds, asks_for E p sigma s op part ds -> Forall (within_limits E op) ds) -> grants E p s.
Proof.
  intros E p s None [sigma Within]. exists sigma. intros op part ds Ask. exact (unrefused_serve E None op ds part (Within op part ds Ask)).
Qed.

(* A computed run: the first n steps with the first pick everywhere come to the
   end, and E serves each request on the way. The test counts them. *)
Fixpoint counted (E : platform) (n asked : nat) (x : config) : option nat :=
  match n with
  | O => None
  | S n => match step E kernel_enter kernel_open 0 x with
           | Some (RequestAt op part ds, y) => match serve E op part ds with None => counted E n (S asked) y | Some _ => None end
           | Some (_, y) => counted E n asked y
           | None => Some asked
           end
  end.
Lemma counted_served : forall E n asked x k, counted E n asked x = Some k ->
  forall t es y, drawn E kernel_enter kernel_open (fun _ => 0) t x es y ->
  forall op part ds, In (RequestAt op part ds) es -> serve E op part ds = None.
Proof.
  intros E n. induction n as [|n IH]; intros asked x k Count t es y Run op part ds Seen; [discriminate Count|]. cbn [counted] in Count.
  inversion Run as [t' x'|t' x' e z es' y' Move Rest]; subst; [contradiction Seen|]. cbv beta in Move. rewrite Move in Count.
  destruct Seen as [->|Seen].
  - destruct (serve E op part ds); [discriminate Count | reflexivity].
  - destruct e; try exact (IH _ _ _ Count _ _ _ Rest _ _ _ Seen).
    match type of Count with match ?S with _ => _ end = _ => destruct S; [discriminate Count|] end.
    exact (IH _ _ _ Count _ _ _ Rest _ _ _ Seen).
Qed.
Theorem counted_grants : forall E p s n k, counted E n 0 (Running (p Return) [] s) = Some k -> grants E p s.
Proof.
  intros E p s n k Count. exists (fun _ => 0). intros op part ds (es & x & Run & Seen).
  exact (counted_served E n 0 _ k Count 0 es x Run op part ds Seen).
Qed.
