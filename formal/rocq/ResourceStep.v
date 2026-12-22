(* The operational semantics of the 23 operations of the modeled program
   (docs/SPEC.md MEM-011 to MEM-017, MEM-019, MEM-070; RFC 0031 section 5): when an
   operation is memory-defined in a runtime state, and its transitions along
   each edge kind.

   A runtime state is a valuation rho of the logical variables and a machine
   (ResourceModel.v). The transitions exist whether or not the operation is
   defined: an undefined state is never made safe by omitting its transition.
   `defined` states the conditions, and the lemmas at the end name the
   undefined cases: an access through the null pointer, into a released
   block, outside the array object or the block, at another generation, to an
   absent or indeterminate leaf; a release of a released block, by another
   form, or not at the first leaf.

   A call's callee is not executed here: what it does is a behaviour given by
   `call_defined` and `call_step`, of the argument values and the memory, and
   the call rule is sound against what its summary says of that behaviour
   (ResourceCall.v). Nothing here names a C++ construct. *)

From Stdlib Require Import ZArith List Bool Lia String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid.

Open Scope Z_scope.

(* A list updated at an index, padded with d below it. *)
Fixpoint update {A : Type} (d : A) (rho : list A) (i : nat) (v : A) : list A :=
  match i, rho with
  | O, [] => [v]
  | O, _ :: rest => v :: rest
  | S i', [] => d :: update d [] i' v
  | S i', x :: rest => x :: update d rest i' v
  end.

Lemma nth_update : forall (A : Type) (d : A) rho i v j,
  nth j (update d rho i v) d = if Nat.eqb j i then v else nth j rho d.
Proof.
  intros A d rho i. revert rho. induction i as [|i IH]; intros rho v j.
  - destruct rho as [|x rest]; destruct j as [|j]; cbn; try reflexivity. destruct j; reflexivity.
  - destruct rho as [|x rest]; destruct j as [|j]; cbn; try reflexivity.
    + rewrite IH. destruct (Nat.eqb j i); [reflexivity|]. destruct j; reflexivity.
    + apply IH.
Qed.

(* Allocation forms that report failure by an exception: a dynamic
   allocation released by delete, delete[] or operator delete that may not
   return null (the checker's `throws`). *)
Definition acquire_throws (st : storage) (f : rform) (may_null : bool) : bool :=
  match st with
  | Dynamic =>
      negb may_null && match f with DeleteScalar | DeleteArray | OperatorDelete => true | _ => false end
  | _ => false
  end.

(* A fresh block: every leaf absent at generation 0. *)
Definition fresh_alloc (st : storage) (f : rform) (d : string) (n : Z) : allocation :=
  {| al_live := true; al_storage := st; al_form := f; al_dealloc := d; al_size := n;
     al_leaf := fun _ => {| lf_gen := 0; lf_state := Absent; lf_value := 0 |} |}.

(* The leaves [lo, hi) given an object state and values, their generation
   kept: a write, or the beginning of a lifetime. *)
Definition write_leaves (a : allocation) (lo hi : Z) (st : ostate) (vals : Z -> Z) : allocation :=
  set_leaves a lo hi (fun i => {| lf_gen := lf_gen (al_leaf a i); lf_state := st; lf_value := vals i |}).

(* The end of the lifetime of the objects in [lo, hi): absent, at the next
   generation, so no pointer formed before designates what is built there. *)
Definition end_leaves (a : allocation) (lo hi : Z) : allocation :=
  set_leaves a lo hi (fun i => {| lf_gen := S (lf_gen (al_leaf a i)); lf_state := Absent;
                                  lf_value := lf_value (al_leaf a i) |}).

Definition update_mem (M : machine) (b : nat) (a : allocation) : machine :=
  with_mem M (set_block (mc_mem M) b a) (mc_next M).

Fixpoint set_ptrs (M : machine) (ps : list pvar) (vs : list pval) : machine :=
  match ps, vs with
  | p :: ps', v :: vs' => set_ptrs (set_ptr M p v) ps' vs'
  | _, _ => M
  end.

(* The variable naming a version's contents (MEM-062; check_contents.cpp
   contents_of), by the function's table (fn_contents). *)
Fixpoint contents_of (tbl : list (version * lvar)) (v : version) : option lvar :=
  match tbl with
  | [] => None
  | (w, c) :: rest => if Nat.eqb w v then Some c else contents_of rest v
  end.

Section Step.
Context {Abs : Type} (I : interp Abs).

(* target := v, the target's old value kept in saved (MEM-020). *)
Definition rebind (rho : list (val Abs)) (target saved : nat) (v : val Abs) : list (val Abs) :=
  update dflt (update dflt rho saved (nth target rho dflt)) target v.

Fixpoint save_all (rho : list (val Abs)) (targets saved : list nat) : list (val Abs) :=
  match targets, saved with
  | t :: ts, s :: ss => save_all (update dflt rho s (nth t rho dflt)) ts ss
  | _, _ => rho
  end.

Fixpoint assign_all (rho : list (val Abs)) (targets : list nat) (vs : list (val Abs)) : list (val Abs) :=
  match targets, vs with
  | t :: ts, v :: vs' => assign_all (update dflt rho t v) ts vs'
  | _, _ => rho
  end.

(* The callee's behaviour, by its index in the callee list: whether its
   execution is memory-defined from the logical and pointer arguments, the
   memory and the next block, and what it may end in by each edge kind: its
   logical and pointer results, the memory and the next block. *)
Context (call_defined : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).
Context (call_step : nat -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat ->
                     edge_kind -> list (val Abs) -> list pval -> (nat -> option allocation) -> nat -> Prop).

(* ------------------------------------------------------------------------ *)
(* Memory-defined (RFC 0031 section 5, MemoryDefined(S, op)).                *)

(* n leaves at p's offset: p not null, its block live, the leaves within the
   array object p points into and within the block, each of p's generation
   and in a state `need` accepts. *)
Definition access_ok (M : machine) (p : pvar) (n : Z) (need : ostate -> Prop) : Prop :=
  exists b g off lo hi s a, mc_ptr M p = PAddr b g off lo hi s /\ mc_mem M b = Some a /\
    al_live a = true /\ lo <= off /\ off + n <= hi /\ 0 <= off /\ off + n <= al_size a /\
    forall i, off <= i < off + n -> lf_gen (al_leaf a i) = g /\ need (lf_state (al_leaf a i)).

(* Storage for a lifetime: p not null, its block live, the leaves within it. *)
Definition storage_ok (M : machine) (p : pvar) (n : Z) : Prop :=
  exists b g off lo hi s a, mc_ptr M p = PAddr b g off lo hi s /\ mc_mem M b = Some a /\
    al_live a = true /\ 0 <= off /\ off + n <= al_size a.

(* A release: p at the first leaf of a live block, by the block's form. *)
Definition release_ok (M : machine) (p : pvar) (f : rform) (d : string) : Prop :=
  exists b g lo hi s a, mc_ptr M p = PAddr b g 0 lo hi s /\ mc_mem M b = Some a /\
    al_live a = true /\ al_form a = f /\ al_dealloc a = d.

(* Live objects of one generation at p's offset, which a laundered pointer
   designates. *)
Definition launder_ok (M : machine) (p : pvar) (n : Z) : Prop :=
  exists b g off lo hi s a, mc_ptr M p = PAddr b g off lo hi s /\ mc_mem M b = Some a /\
    al_live a = true /\ 0 <= off /\ off + n <= al_size a /\
    forall i, off <= i < off + n ->
      lf_gen (al_leaf a i) = lf_gen (al_leaf a off) /\ lf_state (al_leaf a i) <> Absent.

(* Pointer arithmetic: within the array object, one past its end included. *)
Definition offset_ok (M : machine) (p : pvar) (k : Z) : Prop :=
  exists b g off lo hi s a, mc_ptr M p = PAddr b g off lo hi s /\ mc_mem M b = Some a /\
    al_live a = true /\ lo <= off + k * Z.of_nat s <= hi.

(* A subobject of the element p designates: p at a whole element of a live
   block, and the subobject within that element. *)
Definition member_ok (M : machine) (p : pvar) (lofs n : nat) : Prop :=
  exists b g off lo hi s a, mc_ptr M p = PAddr b g off lo hi s /\ mc_mem M b = Some a /\
    al_live a = true /\ lo <= off /\ off + Z.of_nat s <= hi /\ (lofs + n <= s)%nat.

(* One leaf of the element p designates, where a pointer is stored (MEM-070):
   p at a whole element of a live block, the leaf within that element and
   within the block, of p's generation and in a state `need` accepts. *)
Definition member_leaf_ok (M : machine) (p : pvar) (lf : nat) (need : ostate -> Prop) : Prop :=
  exists b g off lo hi s a, mc_ptr M p = PAddr b g off lo hi s /\ mc_mem M b = Some a /\
    al_live a = true /\ lo <= off /\ off + Z.of_nat s <= hi /\ (lf < s)%nat /\
    0 <= off + Z.of_nat lf /\ off + Z.of_nat lf < al_size a /\
    lf_gen (al_leaf a (off + Z.of_nat lf)) = g /\ need (lf_state (al_leaf a (off + Z.of_nat lf))).

Definition defined (rho : list (val Abs)) (M : machine) (op : operation) : Prop :=
  match op with
  | OAcquire _ _ _ _ _ n _ _ => 0 <= value Abs I rho n
  | OBegin _ p n _ _ _ => storage_ok M p (Z.of_nat n)
  | ORead _ _ p n _ => access_ok M p (Z.of_nat n) (fun s => s = Initialized)
  | OReadPointer _ p _ => access_ok M p 1 (fun s => s = Initialized)
  | OWrite p n _ => access_ok M p (Z.of_nat n) (fun s => s <> Absent)
  | OEnd p n _ => access_ok M p (Z.of_nat n) (fun s => s <> Absent)
  | ORelease p f d => release_ok M p f d
  | OLaunder _ p n _ => launder_ok M p (Z.of_nat n)
  | OOffset _ p k => offset_ok M p (value Abs I rho k)
  | OMember _ p lofs n _ => member_ok M p lofs n
  | OCall k args ptrs _ _ _ =>
      call_defined k (map (eval Abs I rho) args) (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M)
  | ORequire P => holds Abs I rho P
  | OStore p lf _ _ => member_leaf_ok M p lf (fun s => s <> Absent)
  | OReadStored _ p lf _ _ => member_leaf_ok M p lf (fun s => s = Initialized)
  | OAssign _ _ _ | OBranch _ | OTestNull _ | OCopy _ _ | ONull _
  | OAssume _ _ | OReturn _ _ | OUnwind | OTerminate => True
  end.

(* What a read of one leaf gives: the value the leaf holds (MEM-062; memory
   holds integers). A read of several leaves, or through a pointer into no
   block, gives any value. *)
Definition read_value (M : machine) (p : pvar) (n : nat) (x : val Abs) : Prop :=
  n = 1%nat -> forall b g off lo hi s a, mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a ->
  x = VZ (lf_value (al_leaf a off)).

(* What a read of a stored pointer gives (MEM-070): the pointer whose code
   (ResourceModel.penc) the leaf holds. A leaf that holds the code of no
   pointer, or a read through a pointer into no block, gives any value; penc
   is injective, so a leaf that holds a pointer's code gives that pointer. *)
Definition read_stored (M : machine) (p : pvar) (lf : nat) (x : pval) : Prop :=
  forall b g off lo hi s a y, mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a ->
    lf_value (al_leaf a (off + Z.of_nat lf)) = penc y -> x = y.

(* The value a step stores at the leaf p designates. *)
Definition stored_at (M : machine) (p : pvar) (M' : machine) (x : val Abs) : Prop :=
  forall b g off lo hi s a', mc_ptr M p = PAddr b g off lo hi s -> mc_mem M' b = Some a' ->
    VZ (lf_value (al_leaf a' off)) = x.

(* The lowering's correspondence (MEM-062, TCB-RES-008): a store at a version
   a variable names stores that variable's value. The program does not carry
   the value a Write or Begin stores, so this relates the execution to the
   variable the lowering assigned just before; it is a condition on the
   executions the theorems speak of (ResourceComposition.exec), and holds of
   every step of a function whose table names nothing. *)
Definition stores_named (tbl : list (version * lvar)) (rho : list (val Abs)) (M : machine) (op : operation)
    (M' : machine) : Prop :=
  match op with
  | OWrite p _ v => forall c, contents_of tbl v = Some c -> stored_at M p M' (nth c rho dflt)
  | OBegin _ p _ _ Initialized v => forall c, contents_of tbl v = Some c -> stored_at M p M' (nth c rho dflt)
  | _ => True
  end.

(* ------------------------------------------------------------------------ *)
(* Transitions, by edge kind. Return, Unwind and Terminate leave the        *)
(* function and have none.                                                   *)

Inductive step : list (val Abs) -> machine -> operation -> edge_kind -> list (val Abs) -> machine -> Prop :=
| StepAssign : forall rho M t v s,
    step rho M (OAssign t v s) ENormal (rebind rho t s (eval Abs I rho v)) M
| StepBranchTrue : forall rho M c, holds Abs I rho c -> step rho M (OBranch c) ETrue rho M
| StepBranchFalse : forall rho M c, ~ holds Abs I rho c -> step rho M (OBranch c) EFalse rho M
| StepTestNotNull : forall rho M p, is_null (mc_ptr M p) = false -> step rho M (OTestNull p) ENotNull rho M
| StepTestNull : forall rho M p, is_null (mc_ptr M p) = true -> step rho M (OTestNull p) ENull rho M
| StepAcquire : forall rho M res r st f d n s mn,
    step rho M (OAcquire res r st f d n s mn) ENormal rho
      (set_ptr (with_mem M (set_block (mc_mem M) (mc_next M) (fresh_alloc st f d (value Abs I rho n)))
                         (S (mc_next M)))
               res (PAddr (mc_next M) 0 0 0 (value Abs I rho n) s))
| StepAcquireNull : forall rho M res r st f d n s,
    step rho M (OAcquire res r st f d n s true) ENormal rho (set_ptr M res PNull)
| StepAcquireThrow : forall rho M res r st f d n s mn,
    acquire_throws st f mn = true ->
    step rho M (OAcquire res r st f d n s mn) EExceptional rho M
| StepBegin : forall rho M res p n s est v b g off lo hi sp a vals,
    mc_ptr M p = PAddr b g off lo hi sp -> mc_mem M b = Some a ->
    step rho M (OBegin res p n s est v) ENormal rho
      (set_ptr (update_mem M b (write_leaves a off (off + Z.of_nat n) est vals)) res
               (PAddr b (lf_gen (al_leaf a off)) off off (off + Z.of_nat n) s))
| StepRead : forall rho M t sv p n v x, read_value M p n x ->
    step rho M (ORead t sv p n v) ENormal (rebind rho t sv x) M
| StepReadPointer : forall rho M t p v x,
    step rho M (OReadPointer t p v) ENormal rho (set_ptr M t x)
| StepWrite : forall rho M p n v b g off lo hi sp a vals,
    mc_ptr M p = PAddr b g off lo hi sp -> mc_mem M b = Some a ->
    step rho M (OWrite p n v) ENormal rho
      (update_mem M b (write_leaves a off (off + Z.of_nat n) Initialized vals))
| StepEnd : forall rho M p n v b g off lo hi sp a,
    mc_ptr M p = PAddr b g off lo hi sp -> mc_mem M b = Some a ->
    step rho M (OEnd p n v) ENormal rho (update_mem M b (end_leaves a off (off + Z.of_nat n)))
| StepRelease : forall rho M p f d b g off lo hi sp a,
    mc_ptr M p = PAddr b g off lo hi sp -> mc_mem M b = Some a ->
    step rho M (ORelease p f d) ENormal rho (update_mem M b (kill a))
| StepLaunder : forall rho M res p n s b g off lo hi sp a,
    mc_ptr M p = PAddr b g off lo hi sp -> mc_mem M b = Some a ->
    step rho M (OLaunder res p n s) ENormal rho
      (set_ptr M res (PAddr b (lf_gen (al_leaf a off)) off off (off + Z.of_nat n) s))
| StepOffset : forall rho M res p k b g off lo hi sp,
    mc_ptr M p = PAddr b g off lo hi sp ->
    step rho M (OOffset res p k) ENormal rho
      (set_ptr M res (PAddr b g (off + value Abs I rho k * Z.of_nat sp) lo hi sp))
| StepMember : forall rho M res p lofs n s b g off lo hi sp,
    mc_ptr M p = PAddr b g off lo hi sp ->
    step rho M (OMember res p lofs n s) ENormal rho
      (set_ptr M res (PAddr b g (off + Z.of_nat lofs) (off + Z.of_nat lofs)
                            (off + Z.of_nat lofs + Z.of_nat n) s))
| StepCopy : forall rho M res src, step rho M (OCopy res src) ENormal rho (set_ptr M res (mc_ptr M src))
| StepNull : forall rho M res, step rho M (ONull res) ENormal rho (set_ptr M res PNull)
| StepCallNormal : forall rho M k args ptrs rs svs prs vs ps mem' next',
    call_step k (map (eval Abs I rho) args) (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M)
              ENormal vs ps mem' next' ->
    List.length vs = List.length rs -> List.length ps = List.length prs ->
    step rho M (OCall k args ptrs rs svs prs) ENormal
      (assign_all (save_all rho rs svs) rs vs) (set_ptrs (with_mem M mem' next') prs ps)
| StepCallExceptional : forall rho M k args ptrs rs svs prs vs ps mem' next',
    call_step k (map (eval Abs I rho) args) (map (mc_ptr M) ptrs) (mc_mem M) (mc_next M)
              EExceptional vs ps mem' next' ->
    step rho M (OCall k args ptrs rs svs prs) EExceptional (save_all rho rs svs) (with_mem M mem' next')
| StepAssume : forall rho M R b, step rho M (OAssume R b) ENormal rho M
(* Require tests nothing at run time and changes nothing; where its
   proposition does not hold the program is not defined (`defined`). *)
| StepRequire : forall rho M P, step rho M (ORequire P) ENormal rho M
(* A pointer stored at one leaf of the element p designates (MEM-070): the
   leaf initialized, holding the code of the source's value, its generation
   kept. *)
| StepStore : forall rho M p lf src v b g off lo hi sp a,
    mc_ptr M p = PAddr b g off lo hi sp -> mc_mem M b = Some a ->
    step rho M (OStore p lf src v) ENormal rho
      (update_mem M b (write_leaves a (off + Z.of_nat lf) (off + Z.of_nat lf + 1) Initialized
                                    (fun _ => penc (mc_ptr M src))))
(* The pointer the leaf holds read into the target; nothing else changes. *)
| StepReadStored : forall rho M t p lf r v x, read_stored M p lf x ->
    step rho M (OReadStored t p lf r v) ENormal rho (set_ptr M t x).

(* ------------------------------------------------------------------------ *)
(* The undefined cases, named (RFC 0031 section 5: an invalid execution is  *)
(* not made safe by omitting its transition).                               *)

Lemma access_null_undefined : forall M p n need, mc_ptr M p = PNull -> ~ access_ok M p n need.
Proof. intros M p n need H (b & g & off & lo & hi & s & a & P & _). congruence. Qed.

Lemma access_released_undefined : forall M p n need b g off lo hi s a,
  mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a -> al_live a = false ->
  ~ access_ok M p n need.
Proof.
  intros M p n need b g off lo hi s a P A L (b' & g' & off' & lo' & hi' & s' & a' & P' & A' & L' & _).
  rewrite P in P'. injection P' as Eb Eg Eo El Eh Es. subst.
  rewrite A in A'. injection A' as Ea. subst. congruence.
Qed.

(* A pointer formed at an earlier generation of a leaf (a stale pointer after
   the end of a lifetime) accesses nothing. *)
Lemma access_stale_undefined : forall M p n need b g off lo hi s a,
  mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a -> 0 < n ->
  lf_gen (al_leaf a off) <> g -> ~ access_ok M p n need.
Proof.
  intros M p n need b g off lo hi s a P A N G
    (b' & g' & off' & lo' & hi' & s' & a' & P' & A' & _ & _ & _ & _ & _ & Leaves).
  rewrite P in P'. injection P' as Eb Eg Eo El Eh Es. subst.
  rewrite A in A'. injection A' as Ea. subst.
  destruct (Leaves off') as [Gn _]; [lia|]. exact (G Gn).
Qed.

Lemma access_out_of_object_undefined : forall M p n need b g off lo hi s,
  mc_ptr M p = PAddr b g off lo hi s -> (off < lo \/ hi < off + n) -> ~ access_ok M p n need.
Proof.
  intros M p n need b g off lo hi s P B (b' & g' & off' & lo' & hi' & s' & a' & P' & _ & _ & L & H & _).
  rewrite P in P'. injection P' as Eb Eg Eo El Eh Es. subst. lia.
Qed.

Lemma access_out_of_block_undefined : forall M p n need b g off lo hi s a,
  mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a -> (off < 0 \/ al_size a < off + n) ->
  ~ access_ok M p n need.
Proof.
  intros M p n need b g off lo hi s a P A B
    (b' & g' & off' & lo' & hi' & s' & a' & P' & A' & _ & _ & _ & L & H & _).
  rewrite P in P'. injection P' as Eb Eg Eo El Eh Es. subst.
  rewrite A in A'. injection A' as Ea. subst. lia.
Qed.

Lemma read_absent_undefined : forall rho M t sv p n v b g off lo hi s a,
  mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a -> (1 <= n)%nat ->
  lf_state (al_leaf a off) = Absent -> ~ defined rho M (ORead t sv p n v).
Proof.
  intros rho M t sv p n v b g off lo hi s a P A N St
    (b' & g' & off' & lo' & hi' & s' & a' & P' & A' & _ & _ & _ & _ & _ & Leaves).
  rewrite P in P'. injection P' as Eb Eg Eo El Eh Es. subst.
  rewrite A in A'. injection A' as Ea. subst.
  destruct (Leaves off') as [_ Init]; [lia|]. cbv beta in Init. congruence.
Qed.

Lemma read_indeterminate_undefined : forall rho M t sv p n v b g off lo hi s a,
  mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a -> (1 <= n)%nat ->
  lf_state (al_leaf a off) = Indeterminate -> ~ defined rho M (ORead t sv p n v).
Proof.
  intros rho M t sv p n v b g off lo hi s a P A N St
    (b' & g' & off' & lo' & hi' & s' & a' & P' & A' & _ & _ & _ & _ & _ & Leaves).
  rewrite P in P'. injection P' as Eb Eg Eo El Eh Es. subst.
  rewrite A in A'. injection A' as Ea. subst.
  destruct (Leaves off') as [_ Init]; [lia|]. cbv beta in Init. congruence.
Qed.

Lemma write_absent_undefined : forall rho M p n v b g off lo hi s a,
  mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a -> (1 <= n)%nat ->
  lf_state (al_leaf a off) = Absent -> ~ defined rho M (OWrite p n v).
Proof.
  intros rho M p n v b g off lo hi s a P A N St
    (b' & g' & off' & lo' & hi' & s' & a' & P' & A' & _ & _ & _ & _ & _ & Leaves).
  rewrite P in P'. injection P' as Eb Eg Eo El Eh Es. subst.
  rewrite A in A'. injection A' as Ea. subst.
  destruct (Leaves off') as [_ Live]; [lia|]. cbv beta in Live. congruence.
Qed.

Lemma end_absent_undefined : forall rho M p n v b g off lo hi s a,
  mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a -> (1 <= n)%nat ->
  lf_state (al_leaf a off) = Absent -> ~ defined rho M (OEnd p n v).
Proof.
  intros rho M p n v b g off lo hi s a P A N St
    (b' & g' & off' & lo' & hi' & s' & a' & P' & A' & _ & _ & _ & _ & _ & Leaves).
  rewrite P in P'. injection P' as Eb Eg Eo El Eh Es. subst.
  rewrite A in A'. injection A' as Ea. subst.
  destruct (Leaves off') as [_ Live]; [lia|]. cbv beta in Live. congruence.
Qed.

Lemma release_null_undefined : forall rho M p f d, mc_ptr M p = PNull -> ~ defined rho M (ORelease p f d).
Proof. intros rho M p f d H (b & g & lo & hi & s & a & P & _). congruence. Qed.

Lemma release_wrong_form_undefined : forall rho M p f d b g off lo hi s a,
  mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a ->
  (al_form a <> f \/ al_dealloc a <> d) -> ~ defined rho M (ORelease p f d).
Proof.
  intros rho M p f d b g off lo hi s a P A F (b' & g' & lo' & hi' & s' & a' & P' & A' & _ & Fm & Dl).
  rewrite P in P'. injection P' as Eb Eg Eo El Eh Es. subst.
  rewrite A in A'. injection A' as Ea. subst. destruct F; contradiction.
Qed.

Lemma release_not_first_undefined : forall rho M p f d b g off lo hi s,
  mc_ptr M p = PAddr b g off lo hi s -> off <> 0 -> ~ defined rho M (ORelease p f d).
Proof. intros rho M p f d b g off lo hi s P O (b' & g' & lo' & hi' & s' & a' & P' & _). congruence. Qed.

Lemma step_release_inv : forall rho M p f d e rho' M', step rho M (ORelease p f d) e rho' M' ->
  e = ENormal /\ rho' = rho /\ exists b g off lo hi sp a, mc_ptr M p = PAddr b g off lo hi sp /\
    mc_mem M b = Some a /\ M' = update_mem M b (kill a).
Proof.
  intros rho M p f d e rho' M' H. inversion H; subst.
  split; [reflexivity|split; [reflexivity|]]. do 7 eexists. split; [eassumption|split; [eassumption|reflexivity]].
Qed.

(* A second release of a block is undefined: the first leaves it not live,
   whichever pointer to its first leaf the second goes through. *)
Theorem release_twice_undefined : forall rho M p f d rho' M' q f' d' b g off lo hi s a g' lo' hi' s',
  mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a ->
  step rho M (ORelease p f d) ENormal rho' M' ->
  mc_ptr M q = PAddr b g' 0 lo' hi' s' ->
  ~ defined rho' M' (ORelease q f' d').
Proof.
  intros rho M p f d rho' M' q f' d' b g off lo hi s a g' lo' hi' s' P A S Q.
  apply step_release_inv in S as (_ & _ & b0 & g0 & off0 & lo0 & hi0 & sp0 & a0 & P0 & A0 & ->).
  rewrite P in P0. injection P0 as Eb Eg Eo El Eh Es. subst.
  rewrite A in A0. injection A0 as Ea. subst.
  intros (b1 & g1 & lo1 & hi1 & s1 & a1 & Q1 & A1 & L1 & _).
  unfold update_mem, with_mem in Q1, A1. cbn [mc_ptr mc_mem] in Q1, A1.
  rewrite Q in Q1. injection Q1 as Eb Eg El Eh Es. subst.
  rewrite set_block_same in A1. injection A1 as Ea. subst. cbn in L1. discriminate.
Qed.

(* A stored pointer is not written or read through the null pointer, and
   is not read from a leaf that is not initialized. *)
Lemma member_leaf_null_undefined : forall M p lf need, mc_ptr M p = PNull -> ~ member_leaf_ok M p lf need.
Proof. intros M p lf need H (b & g & off & lo & hi & s & a & P & _). congruence. Qed.

Lemma read_stored_uninitialized_undefined : forall rho M t p lf r v b g off lo hi s a,
  mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a ->
  lf_state (al_leaf a (off + Z.of_nat lf)) <> Initialized -> ~ defined rho M (OReadStored t p lf r v).
Proof.
  intros rho M t p lf r v b g off lo hi s a P A St
    (b' & g' & off' & lo' & hi' & s' & a' & P' & A' & _ & _ & _ & _ & _ & _ & _ & Init).
  rewrite P in P'. injection P' as Eb Eg Eo El Eh Es. subst.
  rewrite A in A'. injection A' as Ea. subst. cbv beta in Init. exact (St Init).
Qed.

(* A read of a stored pointer finds the pointer the leaf holds the code of. *)
Lemma read_stored_code : forall M p lf x b g off lo hi s a y,
  read_stored M p lf x -> mc_ptr M p = PAddr b g off lo hi s -> mc_mem M b = Some a ->
  lf_value (al_leaf a (off + Z.of_nat lf)) = penc y -> x = y.
Proof. intros M p lf x b g off lo hi s a y H P A V. exact (H b g off lo hi s a y P A V). Qed.

Lemma offset_out_of_object_undefined : forall rho M r p k b g off lo hi s,
  mc_ptr M p = PAddr b g off lo hi s ->
  (off + value Abs I rho k * Z.of_nat s < lo \/ hi < off + value Abs I rho k * Z.of_nat s) ->
  ~ defined rho M (OOffset r p k).
Proof.
  intros rho M r p k b g off lo hi s P B (b' & g' & off' & lo' & hi' & s' & a' & P' & _ & _ & Bd).
  rewrite P in P'. injection P' as Eb Eg Eo El Eh Es. subst. lia.
Qed.

End Step.
