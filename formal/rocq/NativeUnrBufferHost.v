(* The host of FrameBuffer as a machine, and its steps of client code.

   Place under the M7 theorem. NativeUnrAnswering proves m7 for a machine P
   that answers its own questions, from a relation `seen_as` to the machine
   A of NativeUnrHost.source_host and the lemma `simulated`: each step of P
   is doomed, silent or shown in A. This module is that P for the kernel's
   FrameBuffer. It keeps a buffer as a header in a client cell and its
   elements in storage of the allocator (NativeUnrBufferMachine.hstore), and
   A keeps it as a sequence of the library.

   The machine. Its commands, frames and events are those of
   NativeUnrMachine, so client code is the same program in both. Besides
   the stopped one it has two kinds of configuration.
   - Client code runs (PRunning, PUnwound): the command, the frames, the
     cells `own` that hold a buffer, and the store. Each command does to the
     store what NativeUnrBufferClient gives the host for it. A read goes to
     the spot `resolve` finds, a write is `assigned`, a cell begins with
     `declared` and ends with `retired`, the clock moves with `ticked`.
   - A member function runs (PInside): the call that is pending and a
     configuration of NativeUnrBufferMachine, which runs the text.
   A call `Invoke i args` is one of three things, by `join own i args`: a
   function of client code or of the library on a cell the host does not
   hold (the host does as A does), a member function of the class on a
   buffer it holds (the host runs `j_text` of `member own h i args` and, when
   that returns, hands client code what `j_back` makes of the result), or
   nothing the class gives client code. `join` and `member` are parameters:
   which calls the machine of source_host makes for a member function, and
   with which arguments, is fixed where its programs are written.

   What P cannot follow. `strayb own x` says of a configuration x of A that
   client code does there what the class does not give it: a read at the
   place of a whole buffer, a write at a place in a cell that holds a
   buffer, or a call that `join` says is lacking. It is a boolean, so a
   proof can ask it. P has a step there all the same; nothing is proved of
   it. A `Part` and an `Anchor` are no strays, wherever they are: they read
   the generation of a cell, which is that of the cell the header lies in.

   What is proved.
   - `client_follows`: seen as a configuration of A that does not stray, a
     step of client code is the step of A on the platform E, with the same
     event, and what follows is seen as what follows in A. The invariant
     carried is `tidy`: NativeUnrBufferAgreement.kept and every name of
     `own` below the counter. Every command is covered but a call of a member
     function on a held buffer, including a call the host leaves to A.
   - `inside_silent`: a step of the text inside a member call that ends
     well (`ends_well`) is a step A does not take. It goes down in `under`,
     the order of NativeUnrBufferBound, which is well-founded.
   - `host_simulated`: these two in the form of NativeUnrAdaptive, over the
     picks: every step but the first and the last of a member call is
     doomed (A strays), silent or shown.
   - `pstep_stops`, `pfault_stops`, `stopped_seen`, `timed`, `bare_sees`:
     P stops only where it shows an outcome, a fault ends it as undefined,
     a stopped P is seen as A stopped the same way, P knows A's clock, and
     a store without buffers begins the relation.

   What is not here. The first and the last step of a member call: that A
   takes its `Invoke` when P enters the text with `ends_well`, and that A
   comes through its library program to what `j_back` returns. Both need
   the `join` of the kernel and the theorems of NativeUnrBufferRuns. And
   that no run of the kernel's text strays, which is a fact about A. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram NativeKernelFrameBuffer NativeUnrTarget
  NativeUnrBufferMachine NativeUnrBufferLibrary NativeUnrBufferSource NativeUnrBufferCode NativeUnrBufferLogic
  NativeUnrBufferContracts NativeUnrBufferAgreement NativeUnrBufferAnswers NativeUnrBufferBound
  NativeUnrBufferClient NativeUnrPlatforms NativeUnrBufferReply.
From CppL Require NativeUnrAdaptive.
From CppL Require Import NativeUnrMachine.
Import ListNotations.
Local Open Scope list_scope.

Local Abbreviation F := kernel_anatomy.

(* What a call of a function is to the host. *)
Inductive joined : Type :=
| JOutside      (* no function of the class on a buffer the host holds *)
| JLacking      (* on a buffer the host holds, and nothing the class gives *)
| JMember.      (* a member function of the class on a buffer the host holds *)

(* A member call: the text the host runs, the spare capacity of the buffer
   as the call begins, and what client code gets when the text returns in
   a store with a result: the result as client code names it, the cells
   that hold a buffer then, and the store. None where the result is nothing
   client code can name (NativeUnrBufferAgreement.handed): that is a fault. *)
Record joint := Joint {
  j_text : bcommand;
  j_room : nat;
  j_back : hstore -> hrv -> option (rv * (nat -> bool) * hstore) }.

(* A call in progress: the function and its arguments, what follows the
   call, and the host as the call began. *)
Record pending := Pending {
  p_index : positive;
  p_args : list rv;
  p_next : rv -> command;
  p_frames : list frame;
  p_held : nat -> bool;
  p_store : hstore }.

Inductive pconfig : Type :=
| PRunning (c : command) (K : list frame) (own : nat -> bool) (h : hstore)
| PUnwound (e : exception_kind) (K : list frame) (own : nat -> bool) (h : hstore)
| PInside (m : pending) (x : bconfig)
| PStopped (o : outcome state rv).

Definition pwrong (op : NativeUnrTarget.operation) : event * pconfig := (Fault op, PStopped Undefined).
(* The place of a whole buffer. *)
Definition whole (own : nat -> bool) (p : place) : bool :=
  own (root p) && match NativeCxxValue.path p with [] => true | _ :: _ => false end.
Lemma whole_false : forall own p, whole own p = false -> own (root p) = false \/ NativeCxxValue.path p <> [].
Proof.
  intros own p H. unfold whole in H. destruct (own (root p)); [|left; reflexivity]. right.
  destruct (NativeCxxValue.path p); [discriminate H | discriminate].
Qed.
(* The cells that hold a buffer, and whether client code is at a pick. *)
Definition held (y : pconfig) : nat -> bool :=
  match y with
  | PRunning _ _ own _ | PUnwound _ _ own _ => own
  | PInside m _ => p_held m
  | PStopped _ => fun _ => false
  end.
Definition parranges (y : pconfig) : bool := match y with PRunning (Arrange _) _ _ _ => true | _ => false end.
(* A store in which the host holds no buffer. *)
Definition bare (s : state) : hstore := HStore s (State [] 0) (State [] 0) 0 0.

Section Host.
Variable E : platform.
(* The bodies of the functions and lambdas of client code, as A has them,
   and of the member functions of the class. *)
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Variable text : rty -> positive -> list hrv -> bcommand.
Variable join : (nat -> bool) -> positive -> list rv -> joined.
Variable member : (nat -> bool) -> hstore -> positive -> list rv -> joint.

Definition joint_of (m : pending) : joint := member (p_held m) (p_store m) (p_index m) (p_args m).

(* ------------------------------------------------------------------------ *)
(* The steps. Those of client code are NativeUnrMachine.perform and unwind
   with the host's operations on its own store. *)
Definition punwind (e : exception_kind) (K : list frame) (own : nat -> bool) (h : hstore) : event * pconfig :=
  match K with
  | [] => (Action Unwind, PStopped (Raised (view F own h) e))
  | Automatic a :: K => match retired a h with
                        | Some h' => (EndCell a, PUnwound e K own h') | None => pwrong Destroy end
  | Handler f :: K => match f e with
                      | Some c => (if storage_failure e then CatchStorage else Action Control, PRunning c K own h)
                      | None => (Action Unwind, PUnwound e K own h) end
  | Noexcept :: _ | Unwinding _ :: _ => (Action Unwind, PStopped Terminated)
  | Destructor last :: K => (Action Destroy, PRunning last (Unwinding e :: K) own h)
  | Turns _ _ :: K | Caller _ :: K => (Action Unwind, PUnwound e K own h)
  end.

Definition pperform (pick : nat) (c : command) (K : list frame) (own : nat -> bool) (h : hstore) : event * pconfig :=
  match c with
  | Load p k => if whole own p then pwrong Access else
      match resolve F own h p with
      | Some l => match spot_fetch h l with
                  | Some VMoved | Some (VUninit _) | None => pwrong Access
                  | Some v => (Action Access, PRunning (k v) K own h) end
      | None => pwrong Access end
  | Peek p k => if whole own p then pwrong Access else
      match resolve F own h p with
      | Some l => match spot_fetch h l with
                  | Some v => (Action Access, PRunning (k v) K own h) | None => pwrong Access end
      | None => pwrong Access end
  | Write b p v k => match assigned own b h p v with
      | Some h' => (ChangeCell b p v, PRunning k K own h') | None => pwrong Access end
  (* The generation of a cell is that of the cell the header lies in. *)
  | Part p st k => match lookup (root p) (memory (client h)) with
      | Some c => if current p c then (Action Access, PRunning (k (extend (generation c) p st)) K own h)
                  else pwrong Access
      | None => pwrong Access end
  | Anchor p k => match lookup (root p) (memory (client h)) with
      | Some c => if current p c
          then (Action Access, PRunning (k (Place (root p)
                 (Some match version p with Some g => g | None => generation c end) (NativeCxxValue.path p))) K own h)
          else pwrong Access
      | None => pwrong Access end
  | Acquire ds k => (RequestAt (next (client h)) 0 ds,
      match serve E (next (client h)) 0 ds with
      | Some e => PUnwound e K own (ticked h) | None => PRunning k K own (ticked h) end)
  | Issue k => (Tick, PRunning (k (next (client h))) K own (ticked h))
  | Choose k => (Tick, PRunning (k (turn E (next (client h)))) K own (ticked h))
  | Arrange k => (Action Control, PRunning (k pick) K own h)
  (* What an operand may not change is what client code sees. *)
  | Inspect k _ => (Action Access, PRunning (k (memory (view F own h))) K own h)
  | Unchanged M k => if heap_same (memory (view F own h)) M then (Action Access, PRunning k K own h) else pwrong Access
  | Begin v k => (BeginCell v,
      PRunning (k (at_cell (next (client h)))) (Automatic (next (client h)) :: K) own (declared v h))
  | Enter f k => (Action Control, PRunning k (f :: K) own h)
  | Leave k => match K with
      | Automatic a :: K => match retired a h with
                            | Some h' => (EndCell a, PRunning k K own h') | None => pwrong Destroy end
      | (Handler _ | Noexcept | Destructor _) :: K => (Action Control, PRunning k K own h)
      | _ => pwrong Control end
  | Cleaned => match K with
      | Unwinding e :: K => (Action Destroy, PUnwound e K own h) | _ => pwrong Control end
  | Loop turn k => (Action Control, PRunning turn (Turns turn k :: K) own h)
  | Turn leaving => match K with
      | Turns turn k :: K => (Action Control, match leaving with
          | None => PRunning turn (Turns turn k :: K) own h | Some c => PRunning (k c) K own h end)
      | _ => pwrong Control end
  (* The join. *)
  | Invoke i args k => match join own i args with
      | JOutside => (Action Control, PRunning (enter i args) (Caller k :: K) own h)
      | JMember => (Action Control,
          PInside (Pending i args k K own h) (BRunning (j_text (member own h i args)) [] h))
      | JLacking => pwrong Control end
  | Apply f args k => (Action Control, PRunning (open f args) (Caller k :: K) own h)
  | Return r => match K with
      | [] => (Action Control, PStopped (Returned (view F own h) r))
      | Caller k :: K => (Action Control, PRunning (k r) K own h)
      | _ => pwrong Control end
  | Raise e => (Action Throw, PUnwound e K own h)
  | Stuck op => pwrong op
  end.

(* Inside a member call the text runs. A text that ends badly ends the
   host; one that returns or throws hands over to client code. *)
Definition inside (m : pending) (x : bconfig) : pconfig :=
  match x with
  | BStopped Undefined => PStopped Undefined
  | BStopped Terminated => PStopped Terminated
  | _ => PInside m x
  end.
Definition pleave (m : pending) (x : bconfig) : option (event * pconfig) :=
  match x with
  | BStopped (Returned h r) =>
      match j_back (joint_of m) h r with
      | Some (r', own', h') => Some (Action Control, PRunning (p_next m r') (p_frames m) own' h')
      | None => Some (pwrong Control)
      end
  | BStopped (Raised h e) => Some (Action Unwind, PUnwound e (p_frames m) (p_held m) h)
  | BStopped Undefined => Some (pwrong Control)
  | BStopped Terminated => Some (Action Unwind, PStopped Terminated)
  | _ => match bstep E text x with Some (e, x') => Some (e, inside m x') | None => None end
  end.

Definition pstep (pick : nat) (y : pconfig) : option (event * pconfig) :=
  match y with
  | PRunning c K own h => Some (pperform pick c K own h)
  | PUnwound e K own h => Some (punwind e K own h)
  | PInside m x => pleave m x
  | PStopped _ => None
  end.

(* The host stops only with an outcome, and a fault ends it as undefined. *)
Theorem pstep_stops : forall pick y, pstep pick y = None -> exists o, y = PStopped o.
Proof.
  intros pick [c K own h|e K own h|m x|o] H; cbn [pstep] in H; [discriminate H | discriminate H | | exists o; reflexivity].
  exfalso. destruct x as [c K h|e K h|[h r|h e| |]]; cbn [pleave] in H.
  - destruct (bstep E text (BRunning c K h)) as [[e0 x']|] eqn:S; [discriminate H | cbn [bstep] in S; discriminate S].
  - destruct (bstep E text (BUnwound e K h)) as [[e0 x']|] eqn:S; [discriminate H | cbn [bstep] in S; discriminate S].
  - destruct (j_back (joint_of m) h r) as [[[r' own'] h']|]; discriminate H.
  - discriminate H.
  - discriminate H.
  - discriminate H.
Qed.
Theorem pfault_stops : forall pick y op y', pstep pick y = Some (Fault op, y') -> y' = PStopped Undefined.
Proof.
  intros pick [c K own h|e K own h|m x|o] op y' H; cbn [pstep] in H; [| | |discriminate H].
  - injection H as H. destruct c; cbn [pperform] in H;
      repeat match type of H with context [match ?t with _ => _ end] => destruct t eqn:? end;
      unfold pwrong in H; first [discriminate H | injection H as _ <-; reflexivity].
  - injection H as H. destruct K as [|[] K]; cbn [punwind] in H;
      repeat match type of H with context [match ?t with _ => _ end] => destruct t eqn:? end;
      unfold pwrong in H; first [discriminate H | injection H as _ <-; reflexivity].
  - destruct x as [c K h|e K h|[h r|h e| |]]; cbn [pleave] in H.
    + destruct (bstep E text (BRunning c K h)) as [[e0 x']|] eqn:S; [|discriminate H]. injection H as -> <-.
      rewrite (bfault_stops E text _ _ _ S). reflexivity.
    + destruct (bstep E text (BUnwound e K h)) as [[e0 x']|] eqn:S; [|discriminate H]. injection H as -> <-.
      rewrite (bfault_stops E text _ _ _ S). reflexivity.
    + destruct (j_back (joint_of m) h r) as [[[r' own'] h']|]; [discriminate H|].
      unfold pwrong in H. injection H as _ <-. reflexivity.
    + discriminate H.
    + unfold pwrong in H. injection H as _ <-. reflexivity.
    + discriminate H.
Qed.

(* ------------------------------------------------------------------------ *)
(* How the host is seen. Client code is the same command on the same
   frames, in the store client code sees. Inside a member call A has taken
   the `Invoke` and waits at its library program, in the store the call
   began in; the text has come from its beginning to where it is, and from
   there it ends by returning or throwing, with no fault. *)
Lemma view_next : forall own h, next (view F own h) = next (client h).
Proof. reflexivity. Qed.

Definition tidy (own : nat -> bool) (h : hstore) : Prop :=
  kept E own h /\ forall x, own x = true -> x < next (client h).
Definition ends_well (x : bconfig) : Prop :=
  exists fs ms h' r, bruns E text x fs ms (finish h' r) /\ Forall defined fs.

Inductive sees : pconfig -> config -> Prop :=
| SeesRunning c K own h : tidy own h -> sees (PRunning c K own h) (Running c K (view F own h))
| SeesUnwound e K own h : tidy own h -> sees (PUnwound e K own h) (Unwound e K (view F own h))
| SeesInside m x : tidy (p_held m) (p_store m) -> join (p_held m) (p_index m) (p_args m) = JMember ->
    (exists es ns, bruns E text (BRunning (j_text (joint_of m)) [] (p_store m)) es ns x) -> ends_well x ->
    sees (PInside m x)
      (Running (enter (p_index m) (p_args m)) (Caller (p_next m) :: p_frames m) (view F (p_held m) (p_store m)))
| SeesStopped o : sees (PStopped o) (Stopped o).

(* Where A does what the class does not give client code. *)
Definition strayb (own : nat -> bool) (x : config) : bool :=
  match x with
  | Running (Load p _) _ _ | Running (Peek p _) _ _ => whole own p
  | Running (Write _ p _ _) _ _ => own (root p)
  | Running (Invoke i args _) _ _ => match join own i args with JLacking => true | _ => false end
  | _ => false
  end.
Definition strays_at (own : nat -> bool) (x : config) : Prop := strayb own x = true.

(* The invariant under the host's operations. *)
Lemma tidy_ticked : forall own h, tidy own h -> tidy own (ticked h).
Proof.
  intros own h [Kp Bd]. split; [exact (ticked_kept E own h Kp)|]. intros x Ox. pose proof (Bd x Ox).
  cbn [ticked client next]. lia.
Qed.
Lemma tidy_declared : forall own v h, tidy own h -> own (next (client h)) = false /\ tidy own (declared v h).
Proof.
  intros own v h [Kp Bd]. assert (Own : own (next (client h)) = false).
  { destruct (own (next (client h))) eqn:Ox; [|reflexivity]. pose proof (Bd _ Ox). lia. }
  split; [exact Own|]. split; [exact (declared_kept E own v h Kp Own)|].
  intros x Ox. pose proof (Bd x Ox). cbn [declared client next]. lia.
Qed.
Lemma tidy_retired : forall own a h h', tidy own h -> retired a h = Some h' -> tidy own h'.
Proof.
  intros own a h h' [Kp Bd] R. split; [exact (retired_kept E own a h h' Kp R)|].
  unfold retired in R. destruct (release a (client h)) as [s|] eqn:Rl; [|discriminate R]. injection R as <-.
  cbn [client]. rewrite (release_next a (client h) s Rl). exact Bd.
Qed.
(* A write outside the buffers. *)
Lemma tidy_assigned : forall own b h p v h' M, tidy own h -> own (root p) = false ->
  assigned own b h p v = Some h' -> assign b (memory (view F own h)) p v = Some M ->
  view F own h' = State M (next (view F own h)) /\ tidy own h'.
Proof.
  intros own b h p v h' M [Kp Bd] Own As Av.
  pose proof (assigned_shows E own b h p v Kp (or_introl Own)) as Sh. rewrite As, Av in Sh. cbn [option_map] in Sh.
  assert (Vh : view F own h' = State M (next (view F own h))) by congruence.
  split; [exact Vh|]. split; [exact (assigned_kept E own b h p v h' Kp Own As)|].
  intros x Ox. pose proof (f_equal next Vh) as Nx. cbn [next] in Nx. rewrite !view_next in Nx.
  rewrite Nx. exact (Bd x Ox).
Qed.

(* ------------------------------------------------------------------------ *)
(* A step of client code. *)
Definition agree (a : event * pconfig) (b : event * config) : Prop := fst a = fst b /\ sees (snd a) (snd b).
Lemma agree_wrong : forall op, agree (pwrong op) (wrong op).
Proof. intros op. split; [reflexivity | constructor]. Qed.
Lemma agree_running : forall e c K own h s, tidy own h -> s = view F own h ->
  agree (e, PRunning c K own h) (e, Running c K s).
Proof. intros e c K own h s T ->. split; [reflexivity | constructor; exact T]. Qed.
Lemma agree_unwound : forall e x K own h s, tidy own h -> s = view F own h ->
  agree (e, PUnwound x K own h) (e, Unwound x K s).
Proof. intros e x K own h s T ->. split; [reflexivity | constructor; exact T]. Qed.

Lemma client_unwind : forall e K own h, tidy own h -> agree (punwind e K own h) (unwind e K (view F own h)).
Proof.
  intros e K own h T. destruct K as [|[a|hd| |last|ex|turn k'|k'] K]; cbn [punwind unwind].
  - split; [reflexivity | constructor].
  - pose proof (retired_view own a h) as Rv.
    destruct (retired a h) as [h'|] eqn:Rt; destruct (release a (view F own h)) as [t|] eqn:Rl;
      cbn [option_map] in Rv; try discriminate Rv; [|apply agree_wrong].
    injection Rv as <-. apply agree_unwound; [exact (tidy_retired own a h h' T Rt) | reflexivity].
  - destruct (hd e) as [c|]; [apply agree_running | apply agree_unwound]; solve [exact T | reflexivity].
  - split; [reflexivity | constructor].
  - apply agree_running; [exact T | reflexivity].
  - split; [reflexivity | constructor].
  - apply agree_unwound; [exact T | reflexivity].
  - apply agree_unwound; [exact T | reflexivity].
Qed.

Lemma client_perform : forall pick c K own h, tidy own h -> strayb own (Running c K (view F own h)) = false ->
  (forall i args k, c = Invoke i args k -> join own i args <> JMember) ->
  agree (pperform pick c K own h) (perform E enter open pick c K (view F own h)).
Proof.
  intros pick c K own h T Ns Cl. pose proof T as [Kp Bd].
  destruct c as [p k|p k|b p v k|p st k|p k|ds k|k|k|k|k ask|M k|v k|f k|k| |turn k|leaving|i args k|f args k|r|e|op];
    cbn [pperform perform strayb] in *.
  - rewrite Ns. pose proof (whole_false _ _ Ns) as Ok. destruct (resolve F own h p) as [l|] eqn:R.
    + rewrite (resolve_reads own h p l R Ok). destruct (spot_fetch h l) as [w|]; [|apply agree_wrong].
      destruct w; first [apply agree_wrong | apply agree_running; [exact T | reflexivity]].
    + rewrite (resolve_none own h p R). apply agree_wrong.
  - rewrite Ns. pose proof (whole_false _ _ Ns) as Ok. destruct (resolve F own h p) as [l|] eqn:R.
    + rewrite (resolve_reads own h p l R Ok). destruct (spot_fetch h l) as [w|]; [|apply agree_wrong].
      apply agree_running; [exact T | reflexivity].
    + rewrite (resolve_none own h p R). apply agree_wrong.
  - pose proof (assigned_shows E own b h p v Kp (or_introl Ns)) as Sh.
    destruct (assigned own b h p v) as [h'|] eqn:As; destruct (assign b (memory (view F own h)) p v) as [M'|] eqn:Av;
      cbn [option_map] in Sh; try discriminate Sh; [|apply agree_wrong].
    destruct (tidy_assigned own b h p v h' M' T Ns As Av) as [Vh Th].
    apply agree_running; [exact Th | symmetry; exact Vh].
  - pose proof (view_current own h p) as Vc. revert Vc.
    destruct (lookup (root p) (memory (view F own h))) as [c|]; destruct (lookup (root p) (memory (client h))) as [c'|];
      intros Vc; try contradiction; [|apply agree_wrong].
    destruct Vc as [Eg Ec]. rewrite Ec, Eg.
    destruct (current p c'); [apply agree_running; [exact T | reflexivity] | apply agree_wrong].
  - pose proof (view_current own h p) as Vc. revert Vc.
    destruct (lookup (root p) (memory (view F own h))) as [c|]; destruct (lookup (root p) (memory (client h))) as [c'|];
      intros Vc; try contradiction; [|apply agree_wrong].
    destruct Vc as [Eg Ec]. rewrite Ec, Eg.
    destruct (current p c'); [apply agree_running; [exact T | reflexivity] | apply agree_wrong].
  - change (next (view F own h)) with (next (client h)). change (tick (view F own h)) with (view F own (ticked h)).
    destruct (serve E (next (client h)) 0 ds) as [x|]; [apply agree_unwound | apply agree_running];
      solve [exact (tidy_ticked own h T) | reflexivity].
  - change (next (view F own h)) with (next (client h)). change (tick (view F own h)) with (view F own (ticked h)).
    apply agree_running; [exact (tidy_ticked own h T) | reflexivity].
  - change (next (view F own h)) with (next (client h)). change (tick (view F own h)) with (view F own (ticked h)).
    apply agree_running; [exact (tidy_ticked own h T) | reflexivity].
  - apply agree_running; [exact T | reflexivity].
  - apply agree_running; [exact T | reflexivity].
  - destruct (heap_same (memory (view F own h)) M); [apply agree_running; [exact T | reflexivity] | apply agree_wrong].
  - destruct (tidy_declared own v h T) as [Own Td]. change (next (view F own h)) with (next (client h)).
    apply agree_running; [exact Td | symmetry; exact (declared_view own v h Own)].
  - apply agree_running; [exact T | reflexivity].
  - destruct K as [|[a|hd| |last|ex|turn k'|k'] K]; try apply agree_wrong;
      try (apply agree_running; [exact T | reflexivity]).
    pose proof (retired_view own a h) as Rv.
    destruct (retired a h) as [h'|] eqn:Rt; destruct (release a (view F own h)) as [t|] eqn:Rl;
      cbn [option_map] in Rv; try discriminate Rv; [|apply agree_wrong].
    injection Rv as <-. apply agree_running; [exact (tidy_retired own a h h' T Rt) | reflexivity].
  - destruct K as [|[a|hd| |last|ex|turn k'|k'] K]; try apply agree_wrong.
    apply agree_unwound; [exact T | reflexivity].
  - apply agree_running; [exact T | reflexivity].
  - destruct K as [|[a|hd| |last|ex|turn0 k'|k'] K]; try apply agree_wrong.
    destruct leaving; apply agree_running; solve [exact T | reflexivity].
  - destruct (join own i args) eqn:J.
    + apply agree_running; [exact T | reflexivity].
    + discriminate Ns.
    + exfalso. exact (Cl i args k eq_refl J).
  - apply agree_running; [exact T | reflexivity].
  - destruct K as [|[a|hd| |last|ex|turn k'|k'] K]; try apply agree_wrong.
    + split; [reflexivity | constructor].
    + apply agree_running; [exact T | reflexivity].
  - apply agree_unwound; [exact T | reflexivity].
  - apply agree_wrong.
Qed.

(* Client code runs, and is not at a member function of a held buffer. *)
Definition outside (y : pconfig) : bool :=
  match y with
  | PRunning (Invoke i args _) _ own _ => match join own i args with JMember => false | _ => true end
  | PRunning _ _ _ _ | PUnwound _ _ _ _ => true
  | PInside _ _ | PStopped _ => false
  end.

(* The simulation of a step of client code. Seen as a configuration of A
   that does not stray, the host takes the step A takes on E, and is seen
   as what A is then. *)
Theorem client_follows : forall pick y x e y', sees y x -> outside y = true -> strayb (held y) x = false ->
  pstep pick y = Some (e, y') -> exists x', step E enter open pick x = Some (e, x') /\ sees y' x'.
Proof.
  intros pick y x e y' Sn Out Ns St.
  destruct Sn as [c K own h T|ex K own h T|m bx T J Hi Ew|o]; cbn [held] in Ns; try discriminate Out.
  - cbn [pstep] in St. injection St as St.
    assert (Cl : forall i args k, c = Invoke i args k -> join own i args <> JMember).
    { intros i args k -> J. cbn [outside] in Out. rewrite J in Out. discriminate Out. }
    destruct (client_perform pick c K own h T Ns Cl) as [Ev Se]. rewrite St in Ev, Se. cbn [fst snd] in Ev, Se.
    exists (snd (perform E enter open pick c K (view F own h))). split; [|exact Se].
    cbn [step]. rewrite Ev. destruct (perform E enter open pick c K (view F own h)); reflexivity.
  - cbn [pstep] in St. injection St as St.
    destruct (client_unwind ex K own h T) as [Ev Se]. rewrite St in Ev, Se. cbn [fst snd] in Ev, Se.
    exists (snd (unwind ex K (view F own h))). split; [|exact Se].
    cbn [step]. rewrite Ev. destruct (unwind ex K (view F own h)); reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* A step of the text inside a member call that ends well: the text takes
   it with no fault, is one step nearer its end, and still ends well. *)
Lemma finish_stopped : forall h r, bstep E text (finish h r) = None.
Proof. intros h r. destruct r; reflexivity. Qed.
Lemma inner_step : forall m x e y', ends_well x -> (forall o, x <> BStopped o) -> pleave m x = Some (e, y') ->
  exists x', bstep E text x = Some (e, x') /\ y' = PInside m x' /\ ends_well x' /\ defined e.
Proof.
  intros m x e y' (fs & ms & h' & r & R & D) Run Pl.
  assert (Pl' : match bstep E text x with Some (e0, x') => Some (e0, inside m x') | None => None end = Some (e, y')).
  { destruct x as [c K h|ex K h|o]; [exact Pl | exact Pl | exfalso; exact (Run o eq_refl)]. }
  clear Pl. inversion R as [w Ew Ef|w a v rs qs w' S' R']; subst.
  - exfalso. destruct r; exact (Run _ eq_refl).
  - rewrite S' in Pl'. injection Pl' as <- <-. inversion D as [|? ? Da Drs]; subst.
    exists v. split; [exact S'|]. split; [|split; [|exact Da]].
    + destruct v as [c1 K1 h1|e1 K1 h1|o1]; [reflexivity | reflexivity |].
      inversion R' as [w|w b u ts ps w' S2 R2]; subst; [|discriminate S2].
      destruct r; reflexivity.
    + exists rs, qs, h', r. split; [exact R' | exact Drs].
Qed.

(* ------------------------------------------------------------------------ *)
(* The host with the picks it has left, as NativeUnrPlatforms.drawing is A
   with its picks: a step that arranges takes the first of them. *)
Definition pdrawing : Type := (nat -> nat) * pconfig.
Definition ppace (y : pdrawing) : option (event * pdrawing) :=
  match pstep (fst y 0) (snd y) with
  | Some (e, z) => Some (e, ((if parranges (snd y) then fun n => fst y (S n) else fst y), z))
  | None => None
  end.
Definition seen_as (y : pdrawing) (d : drawing) : Prop := fst y = fst d /\ sees (snd y) (snd d).
(* The time of A, and what the host says the platform of A says: what E
   says while client code runs, and the reply read off the header during a
   member call. *)
Definition time (y : pdrawing) : nat :=
  match snd y with
  | PRunning _ _ _ h | PUnwound _ _ _ h => next (client h)
  | PInside m _ => next (client (p_store m))
  | PStopped o => clock_of (Stopped o)
  end.
Definition pol (y : pdrawing) (n : nat) : reply :=
  match snd y with
  | PInside m _ => member_pol E (next (client (p_store m))) (j_room (joint_of m)) n
  | _ => reply_at E n
  end.
(* The order of the steps A does not take. *)
Definition inner (y : pdrawing) : option (platform * bconfig) :=
  match snd y with PInside _ x => Some (E, x) | _ => None end.
Definition under : pdrawing -> pdrawing -> Prop := NativeUnrBufferBound.below (fun _ => text) pdrawing inner.

Theorem under_ends : well_founded under.
Proof. exact (NativeUnrBufferBound.below_ends (fun _ => text) pdrawing inner). Qed.
Theorem timed : forall y d, seen_as y d -> count d = time y.
Proof.
  intros [sigma py] [tau x] [_ Sn]. cbn [fst snd] in Sn. unfold count, time. cbn [snd]. destruct Sn; reflexivity.
Qed.
Theorem stopped_seen : forall y d o, seen_as y d -> snd y = PStopped o -> snd d = Stopped o.
Proof. intros [sigma py] [tau x] o [_ Sn] Ey. cbn [snd] in *. subst py. inversion Sn. reflexivity. Qed.
(* A store without a buffer begins the relation. *)
Lemma bare_view : forall s, view F (fun _ => false) (bare s) = s.
Proof.
  intros [M n]. unfold view, bare. cbn [client blocks memory next]. f_equal.
  induction M as [|[x [g v]] M IH]; [reflexivity|]. cbn [map]. rewrite IH. reflexivity.
Qed.
Theorem bare_sees : forall sigma c K s,
  (forall x cl, In (x, cl) (memory s) -> x < next s) ->
  seen_as (sigma, PRunning c K (fun _ => false) (bare s)) (sigma, Running c K s).
Proof.
  intros sigma c K s Bel. split; [reflexivity|]. cbn [snd]. rewrite <- (bare_view s) at 2. constructor. split.
  - apply kept_none; [exact Bel | intros; reflexivity].
  - intros x Ox. discriminate Ox.
Qed.

(* On the platform E the machine with its picks takes the step of E. *)
Lemma pace_here : forall d, pace E enter open (reply_at E (count d)) d =
  match step E enter open (fst d 0) (snd d) with
  | Some (e, y) => Some (e, (rest_of (snd d) (fst d), y))
  | None => None
  end.
Proof.
  intros [sigma x]. unfold pace, count. cbn [fst snd].
  rewrite <- (step_now E enter open (reply_at E) (sigma 0) x), replying_same. reflexivity.
Qed.

(* A step of client code over the picks: A takes it where the platform
   says what E says, and the picks left are the same. *)
Theorem client_shown : forall y d e y', seen_as y d -> outside (snd y) = true ->
  strayb (held (snd y)) (snd d) = false -> ppace y = Some (e, y') ->
  exists d', pace E enter open (reply_at E (count d)) d = Some (e, d') /\ seen_as y' d'.
Proof.
  intros [sigma py] [tau x] e y' [Es Sn] Out Ns St. cbn [fst snd] in Es, Sn, Out, Ns. subst tau.
  unfold ppace in St. cbn [fst snd] in St.
  destruct (pstep (sigma 0) py) as [[e0 z]|] eqn:Ps; [|discriminate St]. injection St as <- <-.
  destruct (client_follows (sigma 0) py x e0 z Sn Out Ns Ps) as (x' & Sx & Sz).
  exists (rest_of x sigma, x'). split.
  - rewrite pace_here. cbn [fst snd]. rewrite Sx. reflexivity.
  - split; [|exact Sz]. cbn [fst snd]. unfold rest_of.
    destruct Sn as [c K own h T|ex K own h T|m bx T J Hi Ew|o]; try discriminate Out; reflexivity.
Qed.

(* A step of the text inside a member call over the picks: A stays where
   it is, the host is below where it was, and the step is no fault. *)
Theorem inside_silent : forall y d e y' m bx, seen_as y d -> snd y = PInside m bx -> (forall o, bx <> BStopped o) ->
  ppace y = Some (e, y') -> seen_as y' d /\ under y' y /\ defined e.
Proof.
  intros [sigma py] [tau x] e y' m bx [Es Sn] Ey Run St. cbn [fst snd] in Es, Sn, Ey. subst py tau.
  inversion Sn as [| |m0 x0 T J Hi Ew|]; subst.
  unfold ppace in St. cbn [fst snd pstep parranges] in St.
  destruct (pleave m bx) as [[e0 z]|] eqn:Pl; [|discriminate St]. injection St as <- <-.
  destruct (inner_step m bx e0 z Ew Run Pl) as (x' & S & -> & Ew' & De).
  split; [|split; [|exact De]].
  - split; [reflexivity|]. cbn [snd]. constructor; [exact T | exact J | | exact Ew'].
    destruct Hi as (es & ns & R). exists (es ++ [e0]), (ns ++ noted E bx).
    exact (bruns_trans E text _ _ _ _ _ _ _ R (bruns_one E text _ _ _ S)).
  - destruct Ew as (fs & ms & h' & r & R & _).
    refine (proj1 (NativeUnrBufferBound.below_step (fun _ => text) pdrawing inner
                     (sigma, PInside m bx) (sigma, PInside m x') E bx e0 x' (List.length fs) eq_refl eq_refl S _)).
    exists fs, ms, (finish h' r). split; [exact R|]. split; [apply finish_stopped | reflexivity].
Qed.

(* The first and the last step of a member call. *)
Definition joins (y : pconfig) : bool :=
  match y with
  | PRunning (Invoke i args _) _ own _ => match join own i args with JMember => true | _ => false end
  | PInside _ (BStopped _) => true
  | _ => false
  end.
Lemma outside_joins : forall c K own h, joins (PRunning c K own h) = false -> outside (PRunning c K own h) = true.
Proof.
  intros c K own h H. destruct c; try reflexivity. cbn [joins outside] in *.
  destruct (join own i args); [reflexivity | reflexivity | discriminate H].
Qed.

(* The lemma `simulated` of NativeUnrAdaptive for every step but those two.
   `bad` is what A must not reach and `seen` how an event of the host
   stands to the events of A; all that is asked of them is that a stray is
   bad and that an event stands for itself. *)
Theorem host_simulated : forall (seen : pdrawing -> event -> list event -> Prop) (bad : drawing -> Prop),
  (forall y e, seen y e [e]) ->
  (forall y d, seen_as y d -> strays_at (held (snd y)) (snd d) -> bad d) ->
  forall y d e y', seen_as y d -> ppace y = Some (e, y') -> joins (snd y) = false ->
  NativeUnrAdaptive.doomed drawing reply event count (pace E enter open) bad pdrawing pol y d \/
  NativeUnrAdaptive.silent drawing pdrawing seen_as under y y' d \/
  NativeUnrAdaptive.shown drawing reply event count (pace E enter open) pdrawing event seen_as seen (pol y) y e y' d.
Proof.
  intros seen bad One Stray [sigma py] [tau x] e y' Sn St Nj. cbn [snd] in Nj.
  destruct py as [c K own h|ex K own h|m bx|o].
  - destruct (strayb own x) eqn:Sb.
    + left. exists [], (tau, x). split; [constructor | exact (Stray _ _ Sn Sb)].
    + right. right.
      destruct (client_shown _ _ e y' Sn (outside_joins c K own h Nj) Sb St) as (d' & Pd & Sd).
      exists [e], d'. split; [discriminate|]. split; [|split; [exact Sd | apply One]].
      econstructor; [exact Pd | constructor].
  - destruct (strayb own x) eqn:Sb.
    + left. exists [], (tau, x). split; [constructor | exact (Stray _ _ Sn Sb)].
    + right. right. destruct (client_shown _ _ e y' Sn eq_refl Sb St) as (d' & Pd & Sd).
      exists [e], d'. split; [discriminate|]. split; [|split; [exact Sd | apply One]].
      econstructor; [exact Pd | constructor].
  - right. left. assert (Run : forall o, bx <> BStopped o).
    { intros o ->. cbn [joins] in Nj. discriminate Nj. }
    destruct (inside_silent _ _ e y' m bx Sn eq_refl Run St) as (Sd & Un & _). split; [exact Sd | exact Un].
  - unfold ppace in St. cbn [fst snd pstep] in St. discriminate St.
Qed.

End Host.
