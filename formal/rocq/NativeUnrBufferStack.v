(* The stack at a call of a constructor or destructor. Check the command
   and its stored continuations independently of the values in memory.
   Only Begin puts an Automatic on the stack. The right to construct
   expires on the very next step. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelEncoding NativeKernelLinearState NativeKernelArgumentOwners NativeKernelPublicStack NativeKernelOpenCaller NativeKernelSourceDispatch
  NativeKernelProgram NativeUnrTarget NativeUnrMachine NativeUnrPlatforms NativeUnrHost NativeUnrEveryPlatform
  NativeUnrScope NativeUnrBufferAgreement NativeUnrBufferJoin NativeUnrKernelMembers
  NativeUnrBufferEndpoint NativeUnrBufferEnd NativeUnrBufferPush.
From CppL Require NativeKernelBoxes NativeCxxLogic NativeKernelReachedTokens NativeUnrRun NativeUnrSource NativeUnrLibrary.
From CppL Require Export NativeUnrBufferReview.
From CppL Require NativeUnrTableMachine NativeUnrTableStored NativeUnrTableAgreement.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation begins := (Marks.mark_begins marks).
Local Abbreviation member_of := (Marks.mark_member marks).

(* A token is consumed by the immediate continuation. A read or peek
   justifies conversion at the same place. During an exchange the first
   store passes a different token to the second store. *)
Record origin := Origin {
  new_at :> place -> Prop;
  observed : list rv -> Prop;
  sampled : place -> value -> Prop;
  pending_exchange : place -> value -> Prop
}.
Definition absent_sample (_ : place) (_ : value) := False.
Definition same_sample p v q w := p = (q : place) /\ v = (w : value).
Definition closed := Origin (fun _ => False) (fun _ => False) absent_sample absent_sample.
Definition new_cell a v := Origin
  (fun p => p = at_cell a /\ exists c, v = VVec (RClass c) []) (fun _ => False)
  absent_sample absent_sample.
Definition observation_of q v args := exists base r n,
  q = NativeCxxValue.member base F_facts /\ size_of v = Some n /\ args = [r;RVal (VSize n)].
Definition loaded q v := Origin (fun _ => False) (observation_of q v) (same_sample q v) absent_sample.
Definition peeked q v := Origin (fun _ => False) (fun _ => False) (same_sample q v) absent_sample.
Definition exchanging q x := Origin (fun _ => False) (fun _ => False) absent_sample (same_sample q x).
Definition observed_in (s : state) args := exists q v,
  fetch (memory s) q = Some v /\ observation_of q v args.

Definition exchange_flag p q y := negb (is_scalar y) && negb (Nat.eqb (root p) (root q)).
Definition exchanged (s : state) q :=
  exists M p y, fetch M q = Some y /\
    assign (exchange_flag p q y) M p y = Some (memory s).

Definition corroborated (fresh : origin) (s : state) :=
  (forall args, observed fresh args -> observed_in s args) /\
  (forall p v, sampled fresh p v -> fetch (memory s) p = Some v) /\
  (forall q x, pending_exchange fresh q x -> exchanged s q).

Lemma read_backed : forall s p v, fetch (memory s) p = Some v ->
  corroborated (loaded p v) s.
Proof.
  intros * Get. split; [intros args Seen; exists p,v; exact (conj Get Seen)|].
  split; [intros q w [<- <-]; exact Get|intros q w []].
Qed.

Definition container_value w :=
  match w with VVec _ _ | VMap _ _ _ _ | VStr _ => True | _ => False end.
Inductive changed : value -> bool -> value -> Prop :=
| Converted : forall layout old v w, adapt layout old v = Some w ->
    changed old (negb (is_scalar w)) w
| Owner : forall old v, has_type (RUniq RAny) old = true ->
    changed old true (VUniq v)
| Moved : forall old, is_scalar old = false -> changed old false (moved_from old)
| ResetShared : forall v, changed (VShared v) false (VShared None)
| Computed : forall t z w, changed (VInt t z) false (VInt t w)
| Initialized : forall t w, changed (VUninit t) false (VInt t w).

Definition constructor_root {watch : monitor} (p : place) :=
  match watch with AfterPlacement base => base <= root p | _ => True end.
Definition constructor_place {watch : monitor} (p : place) :=
  constructor_root p /\ O.whole p.

(* An exchange argument is a subscript result. Keep the final path
   component on both writes, also when the first changed the heap. *)
Definition subscript_place p :=
  exists prefix last, NativeCxxValue.path p = prefix ++ [last] /\
    ((exists j, last = PIdx j) \/ last = PField s_second).
Definition swap_home {review : traversal} (a : nat) :=
  match review with TraceExchange home => home a | _ => True end.
Definition swap_target {review : traversal} p :=
  inspect_code = true -> subscript_place p /\ swap_home (root p).

(* Trace assignments to whole pointer cells and structural replacements.
   Moves and arithmetic updates do not need a writable binding. *)
Definition update_home {review : traversal} (p : place) :=
  match review with TraceUpdates writable _ => writable (root p) | _ => True end.
Definition permitted_update {review : traversal} p (old w : value) :=
  forall before after, old = VPtr before -> w = VPtr (Some after) -> O.whole p -> update_home p.

Definition tracked_class c := negb (Pos.eqb c C_Builder || Pos.eqb c C_Expression).
Definition assignable_optional t :=
  match t with RInt _ | REnum _ => true | RClass c => tracked_class c | _ => false end.
Definition assignment_birth v :=
  match v with
  | VObj c _ => tracked_class c = true
  | VOpt t None => assignable_optional t = true
  | VInt _ _ | VEnum _ _ | VUninit _ | VPtr _ | VStr _ => True
  | _ => False end.

Definition plain_update_field f :=
  negb (Pos.eqb f F_values_ || Pos.eqb f F_variables_ || Pos.eqb f F_ranges_ ||
        Pos.eqb f F_divisions_ || Pos.eqb f F_terms || Pos.eqb f s_first).
Definition writable_assignment p :=
  NativeCxxValue.path p = [] \/ exists pre f,
    NativeCxxValue.path p = pre ++ [PField f] /\ plain_update_field f = true.

Definition assignment_site {review : traversal} p :=
  (O.whole p -> update_home p) /\
  (tracking_updates = true -> writable_assignment p).
Fixpoint structure w : Prop :=
  match w with
  | VMap _ _ _ _ | VObj _ _ => True
  | VOpt _ (Some v) | VExp _ _ true v => structure v
  | _ => False end.
Definition structural_site {review : traversal} b p w :=
  b = true -> structure w -> assignment_site p.

(* In the receiver inspection a successful read makes its place
   available to the continuation. Only structural replacements and
   container operations need the evidence. *)
Definition receiver_value {watch : monitor} p v :=
  match watch with Reading allow => allow p v | _ => True end.
Definition receiver_read {watch : monitor} p :=
  match watch with Reading allow => exists v, allow p v | _ => True end.
Definition container_change rows (written : list (value * value)) :=
  written = [] \/ (exists j pair, written = insert_at j pair rows) \/ exists j, written = remove_at j rows.

Definition same_container {watch : monitor} p w :=
  match w with
  | VMap o k t rows => exists rs, receiver_value p (VMap o k t rs) /\ container_change rs rows
  | VVec t _ => exists xs, receiver_value p (VVec t xs)
  | VStr _ => exists s, receiver_value p (VStr s)
  | _ => True end.
Definition at_store {watch : monitor} p b (P : Prop) :=
  match watch with Reading allow => (b = true -> exists v, allow p v) /\ P | _ => P end.
Lemma checked_store {watch : monitor} : forall p b P,
  (b = true -> receiver_read p) -> P -> at_store p b P.
Proof. intros * Seen Site. destruct watch; try exact Site. now split. Qed.

Lemma store_rest {watch : monitor} : forall p b P, at_store p b P -> P.
Proof. intros * Site. destruct watch; first [exact Site|exact (proj2 Site)]. Qed.

(* No constructor initializer in the capture writes the node or either range field.
   Ordinary assignment and all container operations remain available. *)
Definition range_field f := Pos.eqb f 101 || Pos.eqb f 131.
Definition explicit_member f := negb (range_field f || Pos.eqb f F_node).

(* Use the same table instances as the physical representation. *)
Definition table_field f : option NativeUnrTableMachine.instance :=
  if Pos.eqb f F_values_ then Some NativeUnrTableStored.T_values else
  if Pos.eqb f F_variables_ then Some NativeUnrTableStored.T_variables else
  if Pos.eqb f F_divisions_ then Some NativeUnrTableStored.T_divisions else
  if Pos.eqb f F_ranges_ then Some NativeUnrTableStored.T_ranges else None.

Definition member_initialized f w :=
  forall T, table_field f = Some T -> w = NativeUnrTableAgreement.map_value T [].

Inductive store_site {review : traversal} {watch : monitor} (fresh : origin) : bool -> place -> value -> Prop :=
| Container : forall p w, at_store p true (container_value w) -> same_container p w -> store_site fresh true p w
| MemberInit : forall p f w, constructor_place p -> explicit_member f = true ->
    member_initialized f w -> store_site fresh false (NativeCxxValue.member p f) w
| Replacing : forall b p old w, sampled fresh p old -> at_store p b (changed old b w) ->
    (permitted_update p old w /\ structural_site b p w) -> store_site fresh b p w
| Second : forall q x, pending_exchange fresh q x -> swap_target q -> store_site fresh (negb (is_scalar x)) q x.

(* The only possible calls in a reserve operand are the buffer
   constructor, a Box accessor and the boolean conversion. *)
Definition measurement_call i args :=
  ((i = 83%positive \/ i = 16%positive) \/ i = 18%positive \/ i = 15%positive \/ i = 28%positive) /\
  exists p, args = [RLoc p].

(* The exact traversal recognises a selector at the load of proof.node.
   The projection uses the generation supplied by Part. The pointer
   local can then be read until the first reserve or a rejection. *)
Inductive selection :=
| AtNode (p : place) (v : value)
| AtProjection (q : place)
| AtPointer (a : nat) (q : option place) (last : option (place * value)).
Definition counted q last (args : list rv) :=
  exists r base v n, q = Some base /\ last = Some (NativeCxxValue.member base F_facts,v) /\
    size_of v = Some n /\ args = [r;RVal (VSize n)].

Section Inspection.
Context {review : traversal} {watch : monitor}.

Definition proof_check p :=
  match review with SelectProof P => P p | _ => True end.
Definition picking :=
  match watch with
  | UntilReserve _ => match review with SelectProof _ => true | _ => false end
  | _ => false
  end.
Definition at_read (P Q : Prop) := if picking then P \/ Q else P.
Definition at_begin (P : Prop) := if picking then True else P.
Lemma ordinary_read : forall P Q, P -> at_read P Q.
Proof. unfold at_read. intros. destruct picking; auto. Qed.

Definition may_open a v (k : place -> command) :=
  match watch with
  | Scan _ | BeforeEvidence | Reading _ => True
  | AfterPlacement base => base <= a
  | UntilFacts addr | UntilReserve addr =>
      v = VVec (RClass C_Proposition) [] -> forall ret,
      k (at_cell a) = Invoke 83 [RLoc (at_cell a)] ret -> addr <> a
  end.

Definition when_measuring (P Q : Prop) :=
  match watch with UntilReserve _ => P -> Q | _ => Q end.
Lemma before_any : forall P Q : Prop, Q -> when_measuring P Q.
Proof. unfold when_measuring. destruct watch; auto. Qed.

Definition clear_at x :=
  forall v k K s, x = Running (Begin v k) K s -> may_open (next s) v k.

Definition cleanup_call (last : command) :=
  exists j p, (j = 88%positive \/ j = 25%positive) /\
    last = Invoke j [RLoc p] (fun _ => Cleaned).

Definition inspecting_exit (P Q : Prop) := if exits then P /\ Q else Q.
Lemma exit_rest : forall P Q, inspecting_exit P Q -> Q.
Proof. unfold inspecting_exit. intros P Q. destruct exits; [apply proj2|auto]. Qed.

(* This check distinguishes ordinary parameters from the cells that
   invoke a marked constructor immediately after Begin. *)
Definition unmarked_start c :=
  match c with Invoke j _ _ => begins j = false | _ => True end.

Definition ordinary_birth v c :=
  forall q, v = VPtr q -> match c with Load _ _ => False | _ => True end.

Definition tracked_birth v c := ordinary_birth v c /\ assignment_birth v.

Definition update_watch (choice : nat + (place -> value -> Prop)) : monitor :=
  match choice with inl n => AfterPlacement n | inr allow => Reading allow end.

Definition update_birth (sites : updates) a v (tracked : Prop) :=
  (tracked -> sites a) /\ (non_index v = true -> key_at sites a).

Definition at_install K v k a (P : Prop) :=
  match watch, review with
  | Reading _, TraceUpdates writable _ => P /\ update_birth writable a v (tracked_birth v (k (at_cell a)))
  | AfterPlacement _, TraceUpdates writable _ => P /\ update_birth writable a v (ordinary_birth v (k (at_cell a)))
  | AfterPlacement _, TraceExchange home => P /\ (container_value v -> unmarked_start (k (at_cell a)) -> home a)
  | BeforeEvidence, TraceAt seen _ _ => P /\ exists s, seen (Running (Begin v k) K s) /\ a = next s
  | _,_ => P end.
Lemma install_rest : forall K v k a P, at_install K v k a P -> P.
Proof. unfold at_install. destruct watch, review; intros K v k a P H; first [exact H|exact (proj1 H)]. Qed.

Definition at_operand p k K v (usual : Prop) (project : NativeCxxLogic.heap -> Prop) :=
  match watch, review with
  | AfterPlacement _, TraceExchange home =>
      (forall a, p = at_cell a -> home a -> container_value v) -> usual
  | BeforeEvidence, TraceAt seen _ _ => forall s,
      seen (Running (Load p k) K s) -> fetch (memory s) p = Some v ->
      usual \/ project (memory s)
  | Reading allow, _ => allow p v -> usual
  | _,_ => usual end.
Lemma ordinary_operand : forall p k K v (P : Prop) Q, P -> at_operand p k K v P Q.
Proof.
  unfold at_operand. intros * OK. destruct watch, review; try exact OK; try solve [intro; exact OK].
  intros. left. exact OK.
Qed.

Lemma receiver_operand : forall p k K v (P : Prop) Q,
  (receiver_read p -> P) -> at_operand p k K v P Q.
Proof.
  intros * H. unfold receiver_read in H. unfold at_operand. destruct watch, review;
    first [exact (H I)|intros; exact (H I)|intros; left; exact (H I)|intro Seen;exact (H (ex_intro _ v Seen))].
Qed.

Lemma value_operand : forall p k K v (P : Prop) Q,
  (receiver_value p v -> P) -> at_operand p k K v P Q.
Proof.
  intros * H. unfold receiver_value in H. unfold at_operand. destruct watch, review;
    first [exact H|exact (H I)|intros; exact (H I)|intros; left; exact (H I)].
Qed.

Definition at_peek p (P : Prop) :=
  match watch with Reading allow => (exists v, allow p v) -> P | _ => P end.
Lemma receiver_peek : forall p (P : Prop), (receiver_read p -> P) -> at_peek p P.
Proof. intros * H. unfold receiver_read in H. unfold at_peek. destruct watch; first [exact H|exact (H I)]. Qed.

Fixpoint scoped (K : list frame) (fresh : origin) (c : command) {struct c} : Prop :=
  match c with
  | Load p k => forall v, at_operand p k K v
      (at_read (scoped K (loaded p v) (k v)) (examining K (AtNode p v) (k v)))
      (fun M => projecting K M (k v))
  | Peek p k => forall v, at_peek p (scoped K (peeked p v) (k v))
  | Write b p w k =>
      (store_site fresh b p w /\ scoped K closed k) \/
      exists q x r, sampled fresh q w /\ b = exchange_flag p q w /\ swap_target p /\
        k = Write (negb (is_scalar x)) q x r /\ scoped K (exchanging q x) k
  | Acquire _ k | Unchanged _ k => scoped K closed k
  | Part p st k => forall g, scoped K closed (k (extend g p st))
  | Anchor _ k => forall p, scoped K closed (k p)
  | Issue k | Choose k | Arrange k => forall n, scoped K closed (k n)
  | NativeUnrMachine.Inspect k _ => forall M, scoped K closed (k M)
  | Begin v k => forall a,
      at_install K v k a (at_begin (when_measuring (preparing (Automatic a :: K) (k (at_cell a))) (may_open a v k))) ->
      scoped (Automatic a :: K) (new_cell a v) (k (at_cell a))
  | Enter f k => (match f with Automatic _ => False | _ => True end) /\
      saved K f /\ scoped (f :: K) closed k
  | Leave k => scoped (tl K) closed k
  | Loop turn k => scoped (Turns turn k :: K) closed turn /\ (forall u, scoped K closed (k u))
  | Invoke i args k =>
      (begins i = true -> exists p, args = [RLoc p] /\ fresh p) /\
      (i = 88%positive -> forall p, args = [RLoc p] -> In (Automatic (root p)) K) /\
      calling i args ((tracing = true -> i = 95%positive -> observed fresh args /\
        (forall r n, args = [r;n] -> separate r)) /\
        forall r, scoped K closed (k r))
  | Apply f _ k => applying f (forall r, scoped K closed (k r))
  | _ => True
  end
with saved (K : list frame) (f : frame) {struct f} : Prop :=
  match f with
  | Handler h => forall e, match h e with
      | Some c => inspecting_exit (storage_failure e = false) (scoped K closed c)
      | None => True end
  | Destructor last => inspecting_exit (cleanup_call last)
      (forall e, scoped (Unwinding e :: K) closed last)
  | Turns turn k => scoped (Turns turn k :: K) closed turn /\ (forall u, scoped K closed (k u))
  | Caller k => forall r, scoped K closed (k r)
  | _ => True
  end
with preparing (K : list frame) (c : command) {struct c} : Prop :=
  match c with
  | Load _ k | Peek _ k => forall v, preparing K (k v)
  | Part _ _ k => forall p, preparing K (k p)
  | Enter f k => (match f with Destructor _ => True | _ => False end) /\
      saved K f /\ preparing (f :: K) k
  | Invoke i args k =>
      if Pos.eqb i 95 then forall r, scoped K closed (k r)
      else measurement_call i args /\ forall r, preparing K (k r)
  | Stuck _ => True
  | _ => False
  end
with examining (K : list frame) (mode : selection) (c : command) {struct c} : Prop :=
  match mode with
  | AtNode p v => match c with
    | Part q st k => exists proof j w,
        p = NativeCxxValue.member proof F_node /\ q = p /\ st = PAlt j /\
        v = VAlt j w /\ has_type (RClass C_LinearArithmetic) w = true /\
        proof_check proof /\ forall gen, let r := extend gen q st in examining K (AtProjection r) (k r)
    | Begin u k => u = VPtr None /\ forall a,
        examining (Automatic a :: K) (AtPointer a None None) (k (at_cell a))
    | _ => False
    end
  | AtProjection q => match c with
    | Begin u k => u = VPtr (Some q) /\ forall a,
        examining (Automatic a :: K) (AtPointer a (Some q) None) (k (at_cell a))
    | _ => False
    end
  | AtPointer a q last => match c with
    | Load p k => forall v, (p = at_cell a -> v = VPtr q) ->
        scoped K closed (k v) \/ examining K (AtPointer a q (Some (p,v))) (k v)
    | Choose k => forall n, scoped K closed (k n) \/ examining K (AtPointer a q None) (k n)
    | NativeUnrMachine.Inspect k _ => forall M, scoped K closed (k M) \/ examining K (AtPointer a q None) (k M)
    | Unchanged _ k => scoped K closed k \/ examining K (AtPointer a q None) k
    | Begin _ k => forall b, examining (Automatic b :: K) (AtPointer a q None) (k (at_cell b))
    | Enter f k => (match f with Destructor _ => True | _ => False end) /\
        saved K f /\ examining (f :: K) (AtPointer a q None) k
    | Invoke i args k =>
        if Pos.eqb i 95 then counted q last args /\ forall r, scoped K closed (k r)
        else i = 83%positive /\ (exists p, args = [RLoc p]) /\
          examining K (AtPointer a q None) (k (RVal VUnit))
    | Stuck _ => True
    | _ => False
    end
  end
with projecting (K : list frame) (M : NativeCxxLogic.heap) (c : command) {struct c} : Prop :=
  match c with
  | Load p k => exists v, fetch M p = Some v /\ projecting K M (k v)
  | Part p st k => forall cl, lookup (root p) M = Some cl -> current p cl = true ->
      match st with
      | POwn | PSome => scoped K closed (k (extend (generation cl) p st))
      | _ => projecting K M (k (extend (generation cl) p st))
      end
  | Begin v k => forall s, memory s = M ->
      (match review with TraceAt seen _ _ => seen (Running (Begin v k) K s) | _ => True end) ->
      scoped (Automatic (next s) :: K) (new_cell (next s) v) (k (at_cell (next s)))
  | Invoke i args h => i = 15%positive /\
      ((exists p v cl,
         args = [RLoc p] /\ fetch M p = Some (box v) /\ lookup (root p) M = Some cl /\
         scoped K closed (h (RLoc (extend (generation cl) (NativeCxxValue.member p F_own) POwn)))) \/
       (exists p, args = [RLoc p] /\ fetch M p = Some NativeKernelBoxes.empty_box))
  | Stuck _ => True
  | _ => False end.

Definition avoiding x :=
  forall p k K s v, x = Running (Load p k) K s ->
    fetch (memory s) p = Some v -> ~ examining K (AtNode p v) (k v).
Definition reviewed_at x :=
  match watch, review with
  | BeforeEvidence, TraceAt seen _ _ =>
      seen x /\ forall p k K s v, x = Running (Load p k) K s ->
        fetch (memory s) p = Some v -> scoped K (loaded p v) (k v)
  | AfterPlacement _, TraceExchange home =>
      clear_at x /\
      (forall v k K s, x = Running (Begin v k) K s -> container_value v ->
        unmarked_start (k (at_cell (next s))) -> home (next s)) /\
      (forall a k K s v, x = Running (Load (at_cell a) k) K s ->
        home a -> fetch (memory s) (at_cell a) = Some v -> container_value v)
  | AfterPlacement _, TraceUpdates writable _ =>
      clear_at x /\ (forall v k K s, x = Running (Begin v k) K s ->
        update_birth writable (next s) v (ordinary_birth v (k (at_cell (next s)))))
  | Reading allow, TraceUpdates writable _ =>
      (forall p k K s v, (x = Running (Load p k) K s \/ x = Running (Peek p k) K s) ->
        fetch (memory s) p = Some v -> allow p v) /\
      (forall v k K s, x = Running (Begin v k) K s ->
        update_birth writable (next s) v (tracked_birth v (k (at_cell (next s)))))
  | Reading allow, _ => forall p k K s v,
      (x = Running (Load p k) K s \/ x = Running (Peek p k) K s) ->
      fetch (memory s) p = Some v -> allow p v
  | _,_ => if picking then avoiding x else clear_at x end.
Lemma just_read : forall p k K s v, reviewed_at (Running (Load p k) K s) ->
  fetch (memory s) p = Some v ->
  forall P, at_read P (examining K (AtNode p v) (k v)) -> P.
Proof.
  unfold reviewed_at, at_read, picking. intros p k K s v. destruct watch, review; try exact (fun _ _ _ C => C).
  intros Avoid Look P [Ok | Sel]; [exact Ok|exact (False_rect P (Avoid _ _ _ _ _ eq_refl Look Sel))].
Qed.
Lemma operand_read : forall p k K s v, reviewed_at (Running (Load p k) K s) ->
  fetch (memory s) p = Some v ->
  at_operand p k K v (at_read (scoped K (loaded p v) (k v))
    (examining K (AtNode p v) (k v))) (fun M => projecting K M (k v)) ->
  scoped K (loaded p v) (k v).
Proof.
  unfold reviewed_at, at_read, at_operand, picking.
  intros p k K s v. destruct watch, review; try exact (fun _ _ C => C);
    try solve [intros Seen Get H; apply H; first [exact (Seen p k K s v (or_introl eq_refl) Get)|exact (proj1 Seen p k K s v (or_introl eq_refl) Get)]].
  - intros Avoid Look [Ok | Sel]; [exact Ok|exact (False_rect _ (Avoid _ _ _ _ _ eq_refl Look Sel))].
  - intros [_ Ok] Look _. exact (Ok _ _ _ _ _ eq_refl Look).
  - intros [_ [_ Read]] Look H. apply H. intros a -> Home. exact (Read _ _ _ _ _ eq_refl Home Look).
Qed.
Lemma operand_peek : forall p k K s v, reviewed_at (Running (Peek p k) K s) ->
  fetch (memory s) p = Some v ->
  at_peek p (scoped K (peeked p v) (k v)) -> scoped K (peeked p v) (k v).
Proof.
  intros * Seen Get H. unfold reviewed_at in Seen. unfold at_peek in H. destruct watch; try exact H.
  destruct review; apply H; exists v; first [exact (Seen p k K s v (or_intror eq_refl) Get)|exact (proj1 Seen p k K s v (or_intror eq_refl) Get)].
Qed.
Lemma just_started : forall v k K s, reviewed_at (Running (Begin v k) K s) ->
  at_begin (when_measuring (preparing (Automatic (next s) :: K) (k (at_cell (next s))))
    (may_open (next s) v k)).
Proof.
  unfold reviewed_at, at_begin, picking, when_measuring, clear_at, may_open.
  intros v k K s. destruct watch, review; try exact (fun _ => I).
  all: intro Clear; first [exact (Clear _ _ _ _ eq_refl)|exact (proj1 Clear _ _ _ _ eq_refl)|intro; exact (Clear _ _ _ _ eq_refl)].
Qed.

Lemma installed_at : forall v k K s, reviewed_at (Running (Begin v k) K s) ->
  at_install K v k (next s) (at_begin (when_measuring (preparing (Automatic (next s) :: K)
    (k (at_cell (next s)))) (may_open (next s) v k))).
Proof.
  intros * Review. pose proof (just_started _ _ _ _ Review) as Start.
  unfold at_install, reviewed_at in *. destruct watch, review; try exact Start.
  - split; [exact Start|exists s; exact (conj (proj1 Review) eq_refl)].
  - split; [exact Start|exact (proj1 (proj2 Review) _ _ _ _ eq_refl)].
  - split; [exact Start|exact (proj2 Review _ _ _ _ eq_refl)].
  - split; [exact Start|exact (proj2 Review _ _ _ _ eq_refl)].
Qed.

Fixpoint stacked (K : list frame) : Prop :=
  match K with [] => True | f :: K => saved K f /\ stacked K end.
Fixpoint automatics (K : list frame) : list nat :=
  match K with [] => [] | Automatic a :: K => a :: automatics K | _ :: K => automatics K end.
Definition aligned (K : list frame) (s : state) :=
  exists rest, map fst (memory s) = automatics K ++ rest.
Definition bounded (s : state) :=
  forall a, In a (map fst (memory s)) -> a < next s.
Definition prior (G : O.ghost) (s : state) :=
  forall a, In (Some a) (map fst (O.grants G)) -> a < next s.

Definition arranged (G : O.ghost) (K : list frame) (s : state) :=
  stacked K /\ aligned K s /\ bounded s /\ prior G s.
Definition ordered_by (allow : O.ghost -> place -> state -> Prop) (G : O.ghost) (x : config) :=
  match x with
  | Running c K s => arranged G K s /\
      exists fresh, scoped K fresh c /\ (forall p, fresh p -> allow G p s) /\
        corroborated fresh s
  | Unwound _ K s => arranged G K s
  | Stopped _ => True
  end.

Definition ordered := ordered_by startable.

(* Only Begin can deliver a constructor. Its receiver is exactly the
   address on the clock before the step, never a caller or an older cell. *)
Definition just_born (x : config) G p s :=
  startable G p s /\ p = at_cell (clock_of x) /\ next s = S (clock_of x).

Lemma forget_birth : forall x G y, ordered_by (just_born x) G y -> ordered G y.
Proof.
  intros x G [c K s| |] H; try exact H.
  destruct H as (A & fresh & C & OK & Measured).
  split; [exact A|]. exists fresh. split; [exact C|]. split; [intros p New; exact (proj1 (OK p New))|exact Measured].
Qed.

Lemma running_closed_by : forall allow G K s c,
  arranged G K s -> scoped K closed c -> ordered_by allow G (Running c K s).
Proof.
  intros allow G K s c A C. split; [exact A|]. exists closed. split; [exact C|].
  split; [intros ? []|]. split; [intros ? []|]. split; intros ? ? [].
Qed.

Lemma running_closed : forall G K s c,
  arranged G K s -> scoped K closed c -> ordered G (Running c K s).
Proof.
  exact (running_closed_by startable).
Qed.

Lemma fresh_start : forall G s v p, bounded s -> prior G s ->
  new_cell (next s) v p -> startable G p (born v s).
Proof.
  intros G s v p B P [-> [c ->]]. cbn [startable born memory root at_cell].
  split.
  - exists 0,c. cbn [root at_cell born memory lookup]. rewrite Nat.eqb_refl. reflexivity.
  - split.
    + unfold once. cbn [born memory map fst root at_cell filter]. rewrite Nat.eqb_refl.
      assert (E : filter (Nat.eqb (next s)) (map fst (memory s)) = []).
      { destruct (filter _ _) as [|a l] eqn:Eq; [reflexivity|].
        assert (I : In a (filter (Nat.eqb (next s)) (map fst (memory s)))) by (rewrite Eq; left; reflexivity).
        apply filter_In in I as [I H]. apply Nat.eqb_eq in H. specialize (B a I). lia. }
      rewrite E. constructor; [intros []|constructor].
    + cbn [root at_cell]. intros H. exact (Nat.lt_irrefl _ (P _ H)).
Qed.

Lemma live_slot : forall K s a, aligned K s -> In (Automatic a) K ->
  exists cl, lookup a (memory s) = Some cl.
Proof.
  intros K s a [rest Eq] InK. apply NativeKernelReachedTokens.root_lookup.
  rewrite Eq. apply in_or_app. left. clear Eq.
  induction K as [|f K IH]; [contradiction|]. destruct InK as [->|H]; [left; reflexivity|].
  destruct f; cbn [automatics]; try exact (IH H). right. exact (IH H).
Qed.

Lemma written : forall G K s b p v M, arranged G K s ->
  assign b (memory s) p v = Some M -> arranged G K (State M (next s)).
Proof.
  intros G K s b p v M (S & [rest Eq] & B & P) A.
  unfold assign in A. destruct (lookup _ _) as [cl|]; [|discriminate].
  destruct (current _ _); [|discriminate]. destruct (path_set _ _ _) as [w|]; [|discriminate].
  injection A as <-. split; [exact S|]. split.
  - exists rest. cbn [memory]. rewrite keys_update. exact Eq.
  - split; [unfold bounded; cbn [memory next]; rewrite keys_update; exact B|exact P].
Qed.

Lemma released : forall G K a s t, arranged G (Automatic a :: K) s ->
  X.release a s = Some t -> arranged G K t.
Proof.
  intros G K a [M n] t ([_ S] & [rest Eq] & B & P) R.
  unfold X.release in R. cbn [memory automatics] in R, Eq.
  destruct M as [|[b u] M]; [discriminate|]. destruct (Nat.eqb a b); [|discriminate].
  injection R as <-. injection Eq as _ Eq. split; [exact S|]. split; [exists rest; exact Eq|].
  split; [intros x I; exact (B x (or_intror I))|exact P].
Qed.

Lemma declared_now : forall G K s v k, arranged G K s ->
  scoped (Automatic (next s) :: K) (new_cell (next s) v) (k (at_cell (next s))) ->
  ordered_by (just_born (Running (Begin v k) K s)) (ghosted G (Running (Begin v k) K s))
    (Running (k (at_cell (next s))) (Automatic (next s) :: K) (born v s)).
Proof.
  intros G K s v k (S & [rest Eq] & B & P) C.
  split.
  - split; [exact (conj I S)|]. split.
    + exists rest. cbn [born memory automatics map fst]. rewrite Eq. reflexivity.
    + split.
      * intros a [<-|H]; [apply Nat.lt_succ_diag_r|exact (Nat.lt_lt_succ_r _ _ (B a H))].
      * intros a H. exact (Nat.lt_lt_succ_r _ _ (P a H)).
  - exists (new_cell (next s) v). split; [apply C|]. split.
    2: { split; [intros ? []|]. split; intros ? ? []. }
    intros p New.
    split; [exact (fresh_start _ _ _ _ B P New)|]. split; [exact (proj1 New)|reflexivity].
Qed.

Lemma declared_at : forall G K s v k, arranged G K s ->
  (forall a, scoped (Automatic a :: K) (new_cell a v) (k (at_cell a))) ->
  ordered_by (just_born (Running (Begin v k) K s)) (ghosted G (Running (Begin v k) K s))
    (Running (k (at_cell (next s))) (Automatic (next s) :: K) (born v s)).
Proof. intros. apply declared_now; [assumption|auto]. Qed.

Lemma declared : forall G K s v k, arranged G K s ->
  (forall a, scoped (Automatic a :: K) (new_cell a v) (k (at_cell a))) ->
  ordered (ghosted G (Running (Begin v k) K s))
    (Running (k (at_cell (next s))) (Automatic (next s) :: K) (born v s)).
Proof.
  intros G K s v k A C. exact (forget_birth _ _ _ (declared_at G K s v k A C)).
Qed.

(* At entry the code must respect its stack, including the frame that
   receives its result. A member can borrow only an existing name. *)
Definition entry (x : config) :=
  match x with
  | Running (Invoke i args k) K s =>
      scoped (Caller k :: K) closed (enter i args) /\
      (member_of i = true -> forall a, O.receiver args = Some a -> a < next s)
  | Running (Apply f args k) K _ => scoped (Caller k :: K) closed (open f args)
  | _ => True
  end.

Lemma called_by : forall allow G i args k K s,
  ordered G (Running (Invoke i args k) K s) -> entry (Running (Invoke i args k) K s) ->
  ordered_by allow (ghosted G (Running (Invoke i args k) K s)) (Running (enter i args) (Caller k :: K) s).
Proof.
  intros allow G i args k K s ((S & A & B & P) & fresh & (Ctor & _ & Ret) & Ok & _) [Code Bound].
  apply running_closed_by; [|exact Code].
  split; [exact (conj (proj2 (calling_rest _ _ _ Ret)) S)|]. split; [exact A|]. split; [exact B|].
  unfold ghosted, O.after. destruct (begins i) eqn:Be.
  - destruct (Ctor eq_refl) as (p & -> & New).
    destruct (Ok p New) as [(g & c & L) _].
    intros a [Eq|I]; [|exact (P a I)]. injection Eq as <-.
    exact (B _ (in_map fst _ _ (lookup_in _ _ _ L))).
  - intros a [Eq|I]; [|exact (P a I)]. cbn [fst] in Eq.
    destruct (member_of i); [exact (Bound eq_refl _ Eq)|discriminate].
Qed.

Lemma called : forall G i args k K s,
  ordered G (Running (Invoke i args k) K s) -> entry (Running (Invoke i args k) K s) ->
  ordered (ghosted G (Running (Invoke i args k) K s)) (Running (enter i args) (Caller k :: K) s).
Proof.
  exact (called_by startable).
Qed.

Lemma left_call : forall G K s k G', arranged G (Caller k :: K) s ->
  O.grants G' = tl (O.grants G) -> arranged G' K s.
Proof.
  intros G K s k G' ([_ S] & A & B & P) Eq.
  split; [exact S|]. split; [exact A|]. split; [exact B|].
  unfold prior. rewrite Eq. intros a H. apply P. destruct (O.grants G); [exact H|right; exact H].
Qed.

Lemma advanced : forall G K s G', arranged G K s -> O.grants G' = O.grants G ->
  arranged G' K (tick s).
Proof.
  intros G K s G' (S & A & B & P) Eq. split; [exact S|]. split; [exact A|]. split.
  - intros a H. exact (Nat.lt_lt_succ_r _ _ (B a H)).
  - unfold prior. rewrite Eq. intros a H. exact (Nat.lt_lt_succ_r _ _ (P a H)).
Qed.

Lemma unwind_by : forall allow G ex K s e y, arranged G K s -> unwind ex K s = (e,y) ->
  ordered_by allow (ghosted G (Unwound ex K s)) y.
Proof.
  intros allow G ex [|f K] s e y A St; [injection St as _ <-; exact I|].
  destruct f; cbn [unwind] in St.
  - destruct (X.release a s) eqn:R; injection St as _ <-; [exact (released _ _ _ _ _ A R)|exact I].
  - destruct A as [[H S] Rest]. specialize (H ex).
    destruct (h ex) eqn:E; injection St as _ <-; [apply running_closed_by; [exact (conj S Rest)|exact (exit_rest _ _ H)]|exact (conj S Rest)].
  - injection St as _ <-. exact I.
  - injection St as _ <-. destruct A as [[H S] Rest].
    apply running_closed_by; [exact (conj (conj I S) Rest)|exact (exit_rest _ _ H ex)].
  - injection St as _ <-. exact I.
  - injection St as _ <-. exact (conj (proj2 (proj1 A)) (proj2 A)).
  - injection St as _ <-. eapply left_call; [exact A|reflexivity].
Qed.

Lemma ordered_unwind : forall G ex K s e y, arranged G K s -> unwind ex K s = (e,y) ->
  ordered (ghosted G (Unwound ex K s)) y.
Proof.
  exact (unwind_by startable).
Qed.

Local Ltac take_step St :=
  repeat match type of St with context [match ?v with _ => _ end] => destruct v eqn:? end;
  unfold wrong in St; injection St as _ <-; try exact I.

Theorem birth_if : forall E G x pick e y,
  reviewed_at x -> ordered G x -> entry x -> NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  ordered_by (just_born x) (ghosted G x) y.
Proof.
  intros E G [c K s|ex K s|o] pick e y Clear H En St; cbn [NativeUnrMachine.step] in St; [| |discriminate].
  2: { injection St as St. exact (unwind_by _ _ _ _ _ _ _ H St). }
  injection St as St. destruct H as (A & fresh & C & New).
  destruct c; cbn [perform] in St; cbn [scoped] in C.
  - take_step St; split; try exact A.
    all: match goal with F : fetch _ ?q = Some ?v |- _ =>
      exists (loaded q v); split; [exact (operand_read _ _ _ _ _ Clear F (C v))|];
      split; [intros ? []|exact (read_backed _ _ _ F)] end.
  - take_step St. split; [exact A|].
    match goal with F : fetch _ ?q = Some ?v |- _ =>
      exists (peeked q v); split; [exact (operand_peek _ _ _ _ _ Clear F (C v))|]; split; [intros ? []|];
      split; [intros ? []|]; split; [intros a w [<- <-]; exact F|intros ? ? []] end.
  - take_step St.
    destruct C as [[_ Code]|(q & x & r & Seen & Flag & _ & _ & Code)].
    + apply running_closed_by; [eapply written; [exact A|eassumption]|exact Code].
    + split; [eapply written; [exact A|eassumption]|].
      exists (exchanging q x). split; [exact Code|]. split; [intros ? []|].
      split; [intros ? []|]. split; [intros ? ? []|].
      intros u z [<- <-]. exists (memory s),p,v. split.
      * exact (proj1 (proj2 (proj2 New)) _ _ Seen).
      * rewrite <- Flag. exact Heqo.
  - take_step St. apply running_closed_by; [exact A|apply C].
  - take_step St; (apply running_closed_by; [exact A|apply C]).
  - take_step St; first [apply running_closed_by; [eapply advanced; [exact A|reflexivity]|exact C]
                        |eapply advanced; [exact A|reflexivity]].
  - take_step St. apply running_closed_by; [eapply advanced; [exact A|reflexivity]|apply C].
  - take_step St. apply running_closed_by; [eapply advanced; [exact A|reflexivity]|apply C].
  - take_step St. apply running_closed_by; [exact A|apply C].
  - take_step St. apply running_closed_by; [exact A|apply C].
  - take_step St. apply running_closed_by; [exact A|exact C].
  - take_step St. apply declared_now; [exact A|apply C; exact (installed_at _ _ _ _ Clear)].
  - take_step St. destruct C as [Ok [F C]]. apply running_closed_by; [|exact C].
    split; [exact (conj F (proj1 A))|]. destruct f; [contradiction|..]; exact (proj2 A).
  - destruct K as [|f K]; [injection St as _ <-; exact I|].
    destruct f; take_step St; apply running_closed_by; try exact C;
      first [eapply released; [exact A|eassumption] | exact (conj (proj2 (proj1 A)) (proj2 A))].
  - destruct K as [|[] K]; injection St as _ <-; try exact I.
    exact (conj (proj2 (proj1 A)) (proj2 A)).
  - take_step St. apply running_closed_by; [|exact (proj1 C)]. exact (conj (conj C (proj1 A)) (proj2 A)).
  - destruct K as [|[] K]; try (injection St as _ <-; exact I).
    destruct leaving; injection St as _ <-; apply running_closed_by.
    + exact (conj (proj2 (proj1 A)) (proj2 A)).
    + apply (proj2 (proj1 (proj1 A))).
    + exact A.
    + exact (proj1 (proj1 (proj1 A))).
  - injection St as _ <-. apply called_by; [split; [exact A|exists fresh; exact (conj C New)]|exact En].
  - injection St as _ <-. apply running_closed_by; [|exact En]. split; [exact (conj (applying_rest _ _ C) (proj1 A))|].
    split; [exact (proj1 (proj2 A))|]. split; [exact (proj1 (proj2 (proj2 A)))|].
    intros a [Eq|I]; [discriminate|exact (proj2 (proj2 (proj2 A)) a I)].
  - destruct K as [|[] K]; injection St as _ <-; try exact I.
    apply running_closed_by; [eapply left_call; [exact A|reflexivity]|apply (proj1 (proj1 A))].
  - injection St as _ <-. exact A.
  - injection St as _ <-. exact I.
Qed.

Lemma begun_in : forall allow i, owed i -> included (symbol i) = true ->
  ordered_by allow (O.Ghost (next (store_at i)) [] [(None,O.Shared)]) (launched i (symbol i)).
Proof.
  intros allow i Owed Include. apply running_closed_by.
  - split; [exact I|]. split; [exists (map fst (memory (store_at i))); reflexivity|]. split.
    + intros a InA. destruct (NativeKernelReachedTokens.root_lookup a _ InA) as [cl L].
      assert (B : NativeCxxLogic.below (next (store_at i)) (memory (store_at i))).
      { destruct i as [c im|x|c im|x].
        - exact (proj1 (caller_supplied c im (proj1 Owed))).
        - exact (proj1 Owed).
        - exact (proj1 (open_caller_supplied c im (proj1 Owed))).
        - exact (proj1 Owed). }
      exact (B a cl L).
    + intros a [Eq|[]]. discriminate.
  - assert (No : begins (symbol i) = false) by (destruct i; vm_compute; reflexivity).
    cbn [scoped]. rewrite No. split; [discriminate|]. split; [destruct i; discriminate|].
    apply calling_valid; [exact Include|intros; exact No|destruct i; intros _; vm_compute; discriminate|].
    split; [destruct i; discriminate 2|intros; exact I].
Qed.

End Inspection.

Section Ordinary.
Context {review : traversal} {watch : observation}.

Theorem birth_step : forall E G x pick e y,
  ordered G x -> entry x -> NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  ordered_by (just_born x) (ghosted G x) y.
Proof.
  intros E G x pick ev y. exact (@birth_if review watch _ _ _ _ _ _ (fun _ _ _ _ _ => I)).
Qed.

Theorem ordered_step : forall E G x pick e y,
  ordered G x -> entry x -> NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  ordered (ghosted G x) y.
Proof.
  intros E G x pick e y H En St. exact (forget_birth _ _ _ (birth_step E G x pick e y H En St)).
Qed.

End Ordinary.

Section Inspection.
Context {review : inspection} {watch : observation}.

Lemma begun_by : forall allow i, owed i ->
  ordered_by allow (O.Ghost (next (store_at i)) [] [(None,O.Shared)]) (launched i (symbol i)).
Proof. intros allow i Ow. exact (@begun_in review watch allow i Ow (include_all review _)). Qed.

Lemma ordered_begun : forall i, owed i ->
  ordered (O.Ghost (next (store_at i)) [] [(None,O.Shared)]) (launched i (symbol i)).
Proof.
  exact (begun_by startable).
Qed.

Definition entries := forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> entry (snd d).

(* A held name is never recycled, even after its cell is released.
   In particular no name from the initial memory can be a buffer. *)
Definition unused base G p s :=
  startable G p s /\ O.whole p /\ base <= root p < next s /\ ~ In (root p) (O.objects G).
Definition history base G x :=
  ordered_by (unused base) G x /\ NoDup (O.objects G) /\
  (spoiled x \/ (base <= clock_of x /\
    forall a, In a (O.objects G) -> base <= a < clock_of x)).

Lemma history_ordered : forall base G x, history base G x -> ordered G x.
Proof.
  intros base G [c K s| |] [H _]; try exact H.
  destruct H as (A & fresh & C & OK & Measured).
  split; [exact A|]. exists fresh. split; [exact C|]. split; [intros p New; exact (proj1 (OK p New))|exact Measured].
Qed.

Lemma no_reuse : forall base G j args k K s,
  history base G (Running (Invoke j args k) K s) -> begins j = true ->
  exists p, args = [RLoc p] /\ unused base G p s.
Proof.
  intros base G j args k K s [(_ & fresh & (Ctor & _) & New & _) _] B.
  destruct (Ctor B) as (p & Eq & P). exact (ex_intro _ p (conj Eq (New _ P))).
Qed.

Lemma holds_after : forall base G x, history base G x -> ~ spoiled x ->
  NoDup (O.objects (ghosted G x)) /\
  forall a, In a (O.objects (ghosted G x)) -> base <= a < clock_of x.
Proof.
  intros base G x H Safe. destruct (proj2 H) as [ND End].
  destruct End as [Bad|[B Bound]]; [contradiction|].
  unfold ghosted.
  destruct (O.after_held begins member_of (fun _ => O.Shared) (fun _ => O.Shared) G x)
    as [Eq|(j & p & k & K & s & -> & Beg & Eq)]; rewrite Eq; [exact (conj ND Bound)|].
  destruct (no_reuse base G j _ k K s H Beg)
    as (q & Eq' & _ & _ & Age & Fresh).
  injection Eq' as <-. split; [constructor; assumption|].
  intros a [<-|Old]; [exact Age|exact (Bound _ Old)].
Qed.

Theorem history_step : forall base E G x pick e y,
  history base G x -> entry x -> NativeUnrMachine.step E enter open pick x = Some (e,y) ->
  history base (ghosted G x) y.
Proof.
  intros base E G x pick e y H En St.
  assert (Safe : ~ spoiled x) by (intros [-> | ->]; discriminate).
  destruct (holds_after base G x H Safe) as [ND Held].
  pose proof (birth_step E G x pick e y (history_ordered _ _ _ H) En St) as Birth.
  destruct H as [_ [_ [Bad|[Base _]]]]; [contradiction|].
  split.
  - destruct y as [c K s| |]; try exact Birth.
    destruct Birth as (A & fresh & C & OK & Measured). split; [exact A|]. exists fresh. split; [exact C|]. split; [|exact Measured].
    intros p P. destruct (OK p P) as (Start & -> & N).
    split; [exact Start|]. split; [reflexivity|]. cbn [root at_cell].
    split; [lia|]. intro Old. specialize (Held _ Old). lia.
  - split; [exact ND|].
    assert (Clock : spoiled y \/ clock_of x <= clock_of y).
    { destruct (step_clock enter open E pick x e y St) as [Less|[_ [Bad|Eq]]]; [right; lia|left; exact Bad|right; lia]. }
    destruct Clock as [Bad|Later]; [left; exact Bad|]. right. split; [lia|].
    intros a Old. specialize (Held _ Old). lia.
Qed.

(* Use the prefix invariant at a call before justifying entry. In
   particular a destructor can use its automatic slot without first
   postulating that its receiver exists. *)
Theorem history_prefix : forall i, owed i ->
  (forall G d, led i G d -> history (next (store_at i)) G (snd d) -> entry (snd d)) ->
  forall G d, led i G d -> history (next (store_at i)) G (snd d).
Proof.
  intros i Ow En G d Le. induction Le as [sigma|G d a e d' Le IH St].
  - split; [exact (begun_by _ i Ow)|]. split; [constructor|].
    right. split; [apply Nat.le_refl|intros a []].
  - unfold stepping, pace in St.
    destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:Step; [|discriminate].
    injection St as <- <-. exact (history_step _ _ _ _ _ _ _ IH (En G d Le IH) Step).
Qed.

Theorem history_along : entries -> forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> history (next (store_at i)) G (snd d).
Proof.
  intros En i G d Ow Fit. exact (history_prefix i Ow (fun H y Le _ => En i H y Ow Fit Le) G d).
Qed.

Theorem ordered_along : entries -> forall i G d, owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G d -> ordered G (snd d).
Proof.
  intros En i G d Ow Fit Le. exact (history_ordered _ _ _ (history_along En i G d Ow Fit Le)).
Qed.

Theorem receiver_live : entries -> live_at_end.
Proof.
  intros En i sigma G p k K s Ow Fit Le _.
  destruct (ordered_along En i _ _ Ow Fit Le) as ((_ & A & _) & fresh & (_ & End & _) & _).
  exact (live_slot _ _ _ A (End eq_refl p eq_refl)).
Qed.

Theorem receiver_fresh : entries -> forall i sigma G j p k K s, owed i ->
  NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke j [RLoc p] k) K s) -> begins j = true -> startable G p s.
Proof.
  intros En i sigma G j p k K s Ow Fit Le Be.
  destruct (ordered_along En i _ _ Ow Fit Le) as (_ & fresh & (Ctor & _) & Ok & _).
  destruct (Ctor Be) as [q [Eq New]]. injection Eq as <-. exact (Ok _ New).
Qed.

End Inspection.

Theorem after_stack : entries -> stays -> m7 host.
Proof. intros En. exact (after_push (receiver_live En)). Qed.
