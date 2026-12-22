(* The resource calculus of the memory safety profile, cppl-resource-0.3.0
   (docs/SPEC.md 32.7, MEM-008 to MEM-022, MEM-070, MEM-071; docs/rfcs/0031
   section 5).

   Each definition here restates one in resource/include/cppl/resource; the
   comment on it names which. This file states the shapes: the resource state,
   the modeled program, the judgment's two sides and the certificate. The
   runtime model, validity, the rules and their soundness are stated over these
   in ResourceRules.v and ResourceSound.v.

   Logical side conditions are propositions of the kernel's own language
   (Syntax.prop), over the function's logical variables, and are decided by the
   kernel's checker, never by this calculus (MEM-020). *)

From Stdlib Require Import ZArith List String Bool Lia.
Import ListNotations.
From CppL Require Import Syntax.

Open Scope Z_scope.

(* The calculus this model states. tests/architecture/formal_model.sh requires
   it to be kResourceCalculusVersion in resource/include/cppl/resource/version.hpp. *)
Definition calculus_version : string := "cppl-resource-0.3.0".

(* ------------------------------------------------------------------------ *)
(* Identities (state.hpp: RegionVar, PointerVar, LogicalVar, Generation,    *)
(* Version). Each is local to one function's certificate.                   *)

Definition region := nat.
Definition pvar := nat.
Definition lvar := nat.
Definition generation := nat.
Definition version := nat.

(* ------------------------------------------------------------------------ *)
(* Permissions (state.hpp: Fraction, is_canonical, half, sum; MEM-010).     *)

Record frac : Type := { fnum : Z; fexp : nat }.  (* fnum / 2^fexp *)

Definition max_exp : nat := 62.

Definition whole : frac := {| fnum := 1; fexp := 0 |}.

Definition is_whole (f : frac) : bool := (fnum f =? 1) && Nat.eqb (fexp f) 0.

Definition frac_canonical (f : frac) : bool :=
  Nat.leb (fexp f) max_exp && (0 <? fnum f) && (fnum f <=? 2 ^ Z.of_nat (fexp f)) &&
  (Nat.eqb (fexp f) 0 || Z.odd (fnum f)).

Definition frac_half (f : frac) : option frac :=
  if frac_canonical f && negb (Nat.eqb (fexp f) max_exp)
  then Some {| fnum := fnum f; fexp := S (fexp f) |}
  else None.

(* Dividing out the factors of two the sum may have, as `sum` does. *)
Fixpoint reduce (fuel : nat) (n : Z) (e : nat) : frac :=
  match fuel, e with
  | S fuel', S e' => if Z.even n then reduce fuel' (n / 2) e' else {| fnum := n; fexp := e |}
  | _, _ => {| fnum := n; fexp := e |}
  end.

Definition frac_sum (f g : frac) : option frac :=
  if frac_canonical f && frac_canonical g then
    let e := Nat.max (fexp f) (fexp g) in
    let n := fnum f * 2 ^ Z.of_nat (e - fexp f) + fnum g * 2 ^ Z.of_nat (e - fexp g) in
    if n <=? 2 ^ Z.of_nat e then Some (reduce e n e) else None
  else None.

(* The value a permission denotes, for the proofs. *)
Definition frac_le_whole (f : frac) : Prop := fnum f <= 2 ^ Z.of_nat (fexp f).

(* ------------------------------------------------------------------------ *)
(* Object state, storage and release (state.hpp; MEM-011, MEM-012).         *)

Inductive ostate : Type := Absent | Indeterminate | Initialized.

Definition ostate_eqb (a b : ostate) : bool :=
  match a, b with
  | Absent, Absent | Indeterminate, Indeterminate | Initialized, Initialized => true
  | _, _ => false
  end.

Inductive storage : Type := Automatic | Temporary | Static | ThreadLocal | Dynamic | Caller.

Inductive rform : Type := ScopeEnd | DeleteScalar | DeleteArray | OperatorDelete | Free | Custom | Unspecified.

Definition rform_eqb (a b : rform) : bool :=
  match a, b with
  | ScopeEnd, ScopeEnd | DeleteScalar, DeleteScalar | DeleteArray, DeleteArray
  | OperatorDelete, OperatorDelete | Free, Free | Custom, Custom | Unspecified, Unspecified => true
  | _, _ => false
  end.

(* ------------------------------------------------------------------------ *)
(* Atoms (state.hpp: Footprint, Chunk, ReleaseToken, Provenance,             *)
(* RegionExtent, Guarded, ResourceState; MEM-009 to MEM-015).               *)

(* Leaves [fp_lo, fp_hi) of a region at one generation; the bounds are terms
   of the mathematical integers z over the logical variables. *)
Record footprint : Type := {
  fp_region : region;
  fp_gen : generation;
  fp_lo : term;
  fp_hi : term
}.

Record chunk : Type := {
  ch_fp : footprint;
  ch_perm : frac;
  ch_state : ostate;
  ch_version : version
}.

(* rl_owned: an authority a stored pointer owned, opened by a read of it
   (MEM-071); a ghost step never drops it (ResourceCheckGhost.v). *)
Record release : Type := {
  rl_region : region;
  rl_form : rform;
  rl_dealloc : string;
  rl_owned : bool
}.

(* A pointer variable's value designates leaf pv_off of a region at a
   generation, inside the array object [pv_lo, pv_hi] of pv_stride-leaf
   elements. *)
Record provenance : Type := {
  pv_ptr : pvar;
  pv_region : region;
  pv_gen : generation;
  pv_off : term;
  pv_lo : term;
  pv_hi : term;
  pv_stride : nat
}.

Record extent : Type := {
  ex_region : region;
  ex_leaves : term;
  ex_storage : storage
}.

Record guarded : Type := {
  gd_ptr : pvar;
  gd_prov : provenance;
  gd_chunks : list chunk;
  gd_releases : list release;
  gd_extents : list extent
}.

(* Whether the pointer a leaf holds is null (state.hpp: Nullness; MEM-070). *)
Inductive nullness : Type := SNotNull | SNull | SMaybeNull.

(* The storage a closed stored pointer owns: ow_leaves leaves of ow_stride-leaf
   elements in one object state, released by one form (state.hpp: Ownership;
   MEM-071). *)
Record ownership : Type := {
  ow_leaves : nat;
  ow_stride : nat;
  ow_state : ostate;
  ow_form : rform;
  ow_dealloc : string
}.

(* A leaf that holds a pointer (state.hpp: Stored; MEM-070, MEM-071): the
   chunk of the leaf, held whole and initialized; while a pointer variable
   holds what the leaf holds, that variable (opened); otherwise whether the
   pointer is null and the storage it owns (closed). *)
Record stored : Type := {
  sd_holder : chunk;
  sd_opened : option pvar;
  sd_nullness : nullness;
  sd_owns : option ownership
}.

Record rstate : Type := {
  rs_chunks : list chunk;
  rs_releases : list release;
  rs_guarded : list guarded;
  rs_provs : list provenance;
  rs_extents : list extent;
  rs_null : list pvar;
  rs_stored : list stored
}.

Definition empty_state : rstate :=
  {| rs_chunks := []; rs_releases := []; rs_guarded := []; rs_provs := []; rs_extents := []; rs_null := [];
     rs_stored := [] |}.

(* ------------------------------------------------------------------------ *)
(* The modeled program (program.hpp; MEM-016, MEM-017, MEM-019).            *)

Inductive edge_kind : Type := ENormal | EExceptional | ETrue | EFalse | ENotNull | ENull.

Record edge : Type := { e_kind : edge_kind; e_target : nat }.

Inductive sorigin : Type := SChecked | SImported | SAsserted.

Record outcome : Type := { oc_state : rstate; oc_facts : list prop }.

Record summary : Type := {
  sm_symbol : string;
  sm_implementation : string;
  sm_origin : sorigin;
  sm_logical : list ty;
  sm_ghosts : list ty;
  sm_pointers : nat;
  sm_regions : nat;
  sm_logical_results : list ty;
  sm_pointer_results : nat;
  sm_fresh : nat;
  sm_pre : rstate;
  sm_preconditions : list prop;
  sm_live : list footprint;
  sm_normal : outcome;
  sm_exceptional : option outcome
}.

(* One operation per node (program.hpp: Operation). *)
Inductive operation : Type :=
| OAssign : lvar -> term -> lvar -> operation                   (* target, value, saved *)
| OBranch : prop -> operation
| OTestNull : pvar -> operation
| OAcquire : pvar -> region -> storage -> rform -> string -> term -> nat -> bool -> operation
    (* result, region, storage, form, deallocator, leaves, stride, may return null *)
| OBegin : pvar -> pvar -> nat -> nat -> ostate -> version -> operation
    (* result, storage, leaves, stride, established, version *)
| ORead : lvar -> lvar -> pvar -> nat -> version -> operation    (* target, saved, pointer, leaves, version *)
| OReadPointer : pvar -> pvar -> version -> operation
| OWrite : pvar -> nat -> version -> operation
| OEnd : pvar -> nat -> version -> operation
| ORelease : pvar -> rform -> string -> operation
| OLaunder : pvar -> pvar -> nat -> nat -> operation             (* result, pointer, leaves, stride *)
| OOffset : pvar -> pvar -> term -> operation                    (* result, pointer, index *)
| OMember : pvar -> pvar -> nat -> nat -> nat -> operation       (* result, pointer, leaf offset, leaves, stride *)
| OCopy : pvar -> pvar -> operation
| ONull : pvar -> operation
| OCall : nat -> list term -> list pvar -> list lvar -> list lvar -> list pvar -> operation
    (* callee, logical arguments, pointer arguments, logical results, saved, pointer results *)
| OAssume : rstate -> string -> operation
| OReturn : list term -> list pvar -> operation
| OUnwind : operation
| OTerminate : operation
| ORequire : prop -> operation                                 (* a proposition the program needs here *)
| OStore : pvar -> nat -> pvar -> version -> operation         (* pointer, leaf, source, version *)
| OReadStored : pvar -> pvar -> nat -> region -> version -> operation.
    (* target, pointer, leaf, the region owned storage opens in, its version *)

Record node : Type := { n_op : operation; n_edges : list edge }.

Record callee : Type := { cl_symbol : string; cl_implementation : string }.

Record function : Type := {
  fn_contract : summary;
  fn_logical : list ty;
  fn_pointers : nat;
  fn_regions : nat;
  fn_versions : nat;
  fn_callees : list callee;
  fn_nodes : list node;
  fn_contents : list (version * lvar)   (* MEM-062: a version and the variable naming its contents *)
}.

(* ------------------------------------------------------------------------ *)
(* The judgment and the certificate (certificate.hpp; MEM-016, MEM-018,     *)
(* MEM-020, MEM-021).                                                       *)

(* The left-hand side of  Gamma ; R |- op : { e -> (Gamma_e ; R_e) }. *)
Record node_state : Type := { ns_context : list prop; ns_resources : rstate }.

Inductive discharge : Type :=
| FromContext : nat -> discharge
| FromEvidence : nat -> discharge.

Inductive ghost : Type :=
| GSplitRange : nat -> term -> ghost
| GJoinRange : nat -> nat -> version -> ghost
| GSplitPerm : nat -> ghost
| GJoinPerm : nat -> nat -> ghost
| GForget : nat -> ghost
| GDropChunk : nat -> ghost
| GDropRelease : nat -> ghost
| GDropGuarded : nat -> ghost
| GRevise : nat -> version -> ghost
| GClose : nat -> option nat -> option nat -> ownership -> ghost   (* stored leaf, chunk, authority, what it owns *)
| GWeaken : nat -> ghost
| GUnhold : nat -> ghost.

Record instantiation : Type := {
  in_regions : list region;
  in_generations : list generation;
  in_fresh : list region;
  in_versions : list version;
  in_logical : list term
}.

Record node_proof : Type := {
  np_input : node_state;
  np_discharges : list discharge;
  np_chunk : option nat;
  np_instantiation : option instantiation
}.

Record edge_proof : Type := {
  ep_node : nat;
  ep_edge : nat;
  ep_infeasible : bool;
  ep_steps : list ghost;
  ep_discharges : list discharge
}.

Record function_certificate : Type := {
  fc_program : function;
  fc_nodes : list node_proof;
  fc_edges : list edge_proof
}.

Record binding : Type := {
  bd_calculus : string;
  bd_kernel : string;
  bd_core : string;
  bd_configuration : string;
  bd_evidence : string
}.

Record certificate : Type := {
  ct_binding : binding;
  ct_imports : list summary;
  ct_functions : list function_certificate
}.

(* ------------------------------------------------------------------------ *)
(* Facts about the permission arithmetic the checker transcribes.           *)

Lemma whole_canonical : frac_canonical whole = true.
Proof. reflexivity. Qed.

Lemma half_whole : frac_half whole = Some {| fnum := 1; fexp := 1 |}.
Proof. reflexivity. Qed.

Lemma sum_halves : frac_sum {| fnum := 1; fexp := 1 |} {| fnum := 1; fexp := 1 |} = Some whole.
Proof. reflexivity. Qed.

Lemma sum_beyond_whole : frac_sum whole {| fnum := 1; fexp := 1 |} = None.
Proof. reflexivity. Qed.
