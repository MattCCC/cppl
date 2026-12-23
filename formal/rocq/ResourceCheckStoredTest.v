(* The checking procedure on programs that store pointers (docs/SPEC.md
   MEM-070, MEM-071), by computation.

   box_program is what a class that owns one object through a pointer member
   does, as the calculus sees it. fill allocates an object, stores the pointer
   to it in the leaf it is given and closes the leaf over the object; drain
   reads the leaf, tests the pointer, releases the object where there is one
   and leaves the leaf holding null; use keeps the leaf in an automatic object
   of its own and calls both, fill's exception included. Stored leaves are
   in a contract's precondition and in its outcomes, are handed over and given
   back at calls, and cross edges; the program takes Store, ReadStored, Close
   over storage and over null, Weaken and Unhold. The procedure accepts it, so
   it is well formed and every prefix of a run of use is memory-defined
   (use_defined).

   The rest is pairs of programs that differ in one thing, the first accepted
   and the second refused by the core with every test of ResourceCheckScope
   passed (pairs_decided): the comparisons of stored leaves at the entry, on
   arrival, at an exit and at a call's hand-over and give-back; the reads and
   the ghost steps of a leaf that owns storage; and what an operation of the
   base calculus may not touch of a stored leaf. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceJudgment ResourceComposition ResourceCall ResourceExit ResourceProgram ResourceStored ResourceStoredRules
  ResourceStoredCall ResourceStoredProgram ResourceCheck ResourceCheckState ResourceCheckScope ResourceCheckProgram
  ResourceCheckUnstored ResourceProgramTest ResourceCheckTest ResourceTestCertificate.

Local Open Scope nat_scope.
Local Open Scope string_scope.

(* ------------------------------------------------------------------------ *)
(* Leaves, states and contracts.                                             *)

Definition one : term := integer 1%Z.

(* What a box owns: one initialized object of one leaf, released by delete. *)
Definition box : ownership :=
  {| ow_leaves := 1; ow_stride := 1; ow_state := Initialized; ow_form := DeleteScalar; ow_dealloc := "" |}.

(* The leaf of region r at version v: closed over a box, or open with p. *)
Definition closed (r : region) (v : version) (n : nullness) : stored :=
  {| sd_holder := leaf_chunk r v; sd_opened := None; sd_nullness := n; sd_owns := Some box |}.

Definition opened (r : region) (v : version) (p : pvar) : stored :=
  {| sd_holder := leaf_chunk r v; sd_opened := Some p; sd_nullness := SNull; sd_owns := None |}.

(* Stored leaves, the provenances fs known. *)
Definition holding (ss : list stored) (fs : list provenance) : rstate :=
  {| rs_chunks := []; rs_releases := []; rs_guarded := []; rs_provs := fs; rs_extents := []; rs_null := [];
     rs_stored := ss |}.

(* A contract of ptrs pointers and regs regions, checked by its certificate,
   that may throw where thrown says what it then leaves. *)
Definition contract (name : string) (ptrs regs : nat) (pre post : rstate) (thrown : option rstate) : summary := {|
  sm_symbol := name; sm_implementation := name; sm_origin := SChecked; sm_logical := []; sm_ghosts := [];
  sm_pointers := ptrs; sm_regions := regs; sm_logical_results := []; sm_pointer_results := 0; sm_fresh := 0;
  sm_pre := pre; sm_preconditions := []; sm_live := []; sm_normal := {| oc_state := post; oc_facts := [] |};
  sm_exceptional := match thrown with Some R => Some {| oc_state := R; oc_facts := [] |} | None => None end |}.

Definition calls (name : string) : callee := {| cl_symbol := name; cl_implementation := name |}.

(* A call of a function of one region, the caller's region 0. *)
Definition for_region (vs : list version) : instantiation :=
  {| in_regions := [0]; in_generations := [0]; in_fresh := []; in_versions := vs; in_logical := [] |}.

(* ------------------------------------------------------------------------ *)
(* A program that stores, closes, hands over, reads and gives up a pointer    *)
(* that owns storage.                                                        *)

Definition fill_fn : function := {|
  fn_contract := contract "fill" 1 1 (held [leaf_chunk 0 0] [leaf_prov 0 0]) (holding [closed 0 2 SMaybeNull] [])
                   (Some (held [leaf_chunk 0 0] []));
  fn_logical := []; fn_pointers := 2; fn_regions := 2; fn_versions := 3; fn_callees := [];
  fn_nodes := [does (OAcquire 1 1 Dynamic DeleteScalar "" one 1 false) [to ENormal 1; to EExceptional 4];
               does (OBegin 1 1 1 1 Initialized 1) (goto 2);
               does (OStore 0 0 1 2) (goto 3);
               does (OReturn [] []) [];
               does OUnwind []];
  fn_contents := [] |}.

Definition fill_hints : list hint :=
  [plain; on 1; stepping [[GClose 0 (Some 0) (Some 0) box; GWeaken 0]] (on 0)].

Definition drain_fn : function := {|
  fn_contract := contract "drain" 1 1 (holding [closed 0 0 SMaybeNull] [leaf_prov 0 0])
                   (holding [closed 0 3 SNull] []) None;
  fn_logical := []; fn_pointers := 2; fn_regions := 2; fn_versions := 4; fn_callees := [];
  fn_nodes := [does (OReadStored 1 0 0 1 1) (goto 1);
               does (OTestNull 1) [to ENotNull 2; to ENull 4];
               does (OEnd 1 1 2) (goto 3);
               does (ORelease 1 DeleteScalar "") (goto 4);
               does (ONull 1) (goto 5);
               does (OStore 0 0 1 3) (goto 6);
               does (OReturn [] []) []];
  fn_contents := [] |}.

(* Node 4 is reached with the object released and with none: it starts from
   what both ways know. *)
Definition drain_hints : list hint :=
  [on 0; stepping [[]; [GUnhold 0]] plain; on 0; stepping [[GUnhold 0]] (on 0);
   from (nstate [] (held [leaf_chunk 0 0] [leaf_prov 0 0])) plain; stepping [[GClose 0 None None box]] (on 0)].

Definition use_fn : function := {|
  fn_contract := contract "use" 0 0 empty_state empty_state None;
  fn_logical := []; fn_pointers := 1; fn_regions := 1; fn_versions := 6;
  fn_callees := [calls "fill"; calls "drain"];
  fn_nodes := [does (OAcquire 0 0 Automatic ScopeEnd "" one 1 false) (goto 1);
               does (OBegin 0 0 1 1 Initialized 1) (goto 2);
               does (OCall 0 [] [0] [] [] []) [to ENormal 3; to EExceptional 4];
               does (OCall 1 [] [0] [] [] []) (goto 4);
               does (OEnd 0 1 5) (goto 5);
               does (ORelease 0 ScopeEnd "") (goto 6);
               does (OReturn [] []) []];
  fn_contents := [] |}.

Definition use_hints : list hint :=
  [plain; on 0; stepping [[]; [GRevise 0 4]] (with_instantiation (for_region [1; 0; 2]) plain);
   stepping [[GUnhold 0; GRevise 0 4]] (with_instantiation (for_region [2; 0; 0; 3]) plain); on 0; on 0].

Definition box_program : program :=
  produced [(fill_fn, fill_hints); (drain_fn, drain_hints); (use_fn, use_hints)] [].

Theorem box_program_checked : accepted box_program = true /\ program_unstored box_program = false.
Proof. split; vm_compute; reflexivity. Qed.

Theorem box_checked_wf : forall {Abs : Type} (I : interp Abs), program_wf_s I box_program.
Proof.
  intros Abs I.
  exact (check_program_wf I test_oracle (test_oracle_sound I) no_definitions _ (proj1 box_program_checked)).
Qed.

(* A run of use, from a memory that holds nothing: whatever it reaches, its
   callees run as their bodies do, is memory-defined. Nothing is assumed. *)
Section Run.
Context {Abs : Type} (I : interp Abs).

Definition no_import_defined (sm : summary) (vals : list (val Abs)) (ps : list pval) (mem : nat -> option allocation)
    (next : nat) : Prop := False.
Definition no_import_step (sm : summary) (vals : list (val Abs)) (ps : list pval) (mem : nat -> option allocation)
    (next : nat) (e : edge_kind) (vs : list (val Abs)) (ps' : list pval) (mem' : nat -> option allocation)
    (next' : nat) : Prop := False.

Lemma nothing_valid : forall rho,
  valid_s I (fun _ => (0, 0)) rho (cmach [] (fun _ => None) 0) empty_state {| fr_chunks := []; fr_tokens := [] |}.
Proof.
  intros rho. exists [], []. split; [split; reflexivity|].
  split; [|repeat split; constructor]. split; [constructor|]. split; [intros b i; cbn; unfold unit_perm; lia|].
  split; constructor.
Qed.

Theorem use_defined : forall fc, nth_error (pg_functions box_program) 2 = Some fc ->
  forall m rho M nd,
  exec I (pstep I box_program no_import_step (fc_program fc)) (fc_program fc)
    0 [] (cmach [] (fun _ => None) 0) m rho M ->
  nth_error (fn_nodes (fc_program fc)) m = Some nd ->
  defined I (pdef I box_program no_import_defined no_import_step (fc_program fc)) rho M (n_op nd).
Proof.
  intros fc Hfc.
  assert (E : contract_of fc = fn_contract use_fn) by (vm_compute in Hfc; injection Hfc as <-; reflexivity).
  apply (checked_entry_defined I box_program no_import_defined no_import_step no_definitions test_oracle
           (test_oracle_sound I) (proj1 box_program_checked) (fun sm => False_ind _)
           fc [] [] [] (fun _ => None) 0 (fun _ => (0, 0)) {| fr_chunks := []; fr_tokens := [] |}
           (nth_error_In _ _ Hfc)); rewrite ?E; try reflexivity.
  - intros b _. reflexivity.
  - exact (nothing_valid []).
  - constructor.
Qed.

End Run.

(* ------------------------------------------------------------------------ *)
(* What the pairs are made of.                                               *)

Definition imported (sm : summary) : summary := {|
  sm_symbol := sm_symbol sm; sm_implementation := sm_implementation sm; sm_origin := SImported;
  sm_logical := sm_logical sm; sm_ghosts := sm_ghosts sm; sm_pointers := sm_pointers sm;
  sm_regions := sm_regions sm; sm_logical_results := sm_logical_results sm;
  sm_pointer_results := sm_pointer_results sm; sm_fresh := sm_fresh sm; sm_pre := sm_pre sm;
  sm_preconditions := sm_preconditions sm; sm_live := sm_live sm; sm_normal := sm_normal sm;
  sm_exceptional := sm_exceptional sm |}.

(* A function of one pointer to region 0, two pointer variables more and nodes
   nds, that requires the leaves pre, returns with post and throws with
   thrown. *)
Definition of_leaf (pre post thrown : list stored) (nds : list node) : function := {|
  fn_contract := contract "of_leaf" 1 1 (holding pre [leaf_prov 0 0]) (holding post []) (Some (holding thrown []));
  fn_logical := []; fn_pointers := 3; fn_regions := 1; fn_versions := 4; fn_callees := []; fn_nodes := nds;
  fn_contents := [] |}.

Definition claims (ss : list stored) : hint := from (nstate [] (holding ss [])) plain.

(* It leaves at once by op, its first node claiming the leaves ss. *)
Definition leaves_at_once (op : operation) (pre ss post : list stored) : program :=
  produced [(of_leaf pre post post [does op []], [claims ss])] [].

(* It takes one edge, with the steps gs, to a return that claims post. *)
Definition passes_on (pre : list stored) (gs : list ghost) (post : list stored) : program :=
  produced [(of_leaf pre post post [does (OCopy 1 1) (goto 1); does (OReturn [] []) []],
             [stepping [gs] plain; claims post])] [].

(* It reads its closed null leaf into pointer 1, stores that and stops, its
   last node claiming the leaves ss. *)
Definition stores_back (ss : list stored) : program :=
  produced [(of_leaf [closed 0 0 SNull] [] [] [does (OReadStored 1 0 0 0 0) (goto 1); does (OStore 0 0 1 1) (goto 2);
                                              does OTerminate []],
             [stepping [[GUnhold 0]] (on 0); on 0; claims ss])] [].

(* A function that holds the leaves have of regions 0 and 1 and calls one that
   requires need of region 0 and leaves gives there; its return claims after. *)
Definition calling (have need gives after : list stored) : program :=
  produced [({| fn_contract := contract "calling" 1 2 (holding have [leaf_prov 0 0]) (holding after []) None;
                fn_logical := []; fn_pointers := 1; fn_regions := 2; fn_versions := 4; fn_callees := [calls "called"];
                fn_nodes := [does (OCall 0 [] [0] [] [] []) (goto 1); does (OReturn [] []) []]; fn_contents := [] |},
             [with_instantiation (for_region [0; 1]) plain; claims after])]
    [imported (contract "called" 1 1 (holding need [leaf_prov 0 0]) (holding gives []) None)].

(* A function for one operation by itself (ResourceTestCertificate.probe), of
   regs regions of its contract; variable 2 names the contents of version 8. *)
Definition blank (regs : nat) : function := {|
  fn_contract := contract "blank" 0 regs empty_state empty_state None; fn_logical := [zint; zint; zint];
  fn_pointers := 4; fn_regions := 4; fn_versions := 9; fn_callees := [calls "called"]; fn_nodes := [];
  fn_contents := [(8, 2)] |}.

Definition alone (op : operation) (h : hint) (R : rstate) : program :=
  probe (blank 0) [] (nstate [] R) op h [ENormal].

(* The ghost steps gs by themselves. *)
Definition stepped (gs : list ghost) (R : rstate) : program :=
  probe (blank 0) [] (nstate [] R) (OCopy 0 0) (stepping [gs] plain) [ENormal].

Definition with_leaves (R : rstate) (ss : list stored) : rstate :=
  {| rs_chunks := rs_chunks R; rs_releases := rs_releases R; rs_guarded := rs_guarded R; rs_provs := rs_provs R;
     rs_extents := rs_extents R; rs_null := rs_null R; rs_stored := ss |}.

Definition with_null (R : rstate) (ps : list pvar) : rstate :=
  {| rs_chunks := rs_chunks R; rs_releases := rs_releases R; rs_guarded := rs_guarded R; rs_provs := rs_provs R;
     rs_extents := rs_extents R; rs_null := ps; rs_stored := rs_stored R |}.

(* The state R in which pointer p guards nothing but its being not null. *)
Definition guarding (p : pvar) (R : rstate) : rstate :=
  {| rs_chunks := rs_chunks R; rs_releases := rs_releases R;
     rs_guarded := [{| gd_ptr := p; gd_prov := leaf_prov p 3; gd_chunks := []; gd_releases := []; gd_extents := [] |}];
     rs_provs := rs_provs R; rs_extents := rs_extents R; rs_null := rs_null R; rs_stored := rs_stored R |}.

Definition chunk_in (s : ostate) (p : frac) (c : chunk) : chunk :=
  {| ch_fp := ch_fp c; ch_perm := p; ch_state := s; ch_version := ch_version c |}.

Definition half : frac := {| fnum := 1; fexp := 1 |}.

(* The leaves [lo, hi) of region 0, and a pointer to leaf off of [0, n)
   there, of elements of s leaves. *)
Definition piece (lo hi : term) (p : frac) (s : ostate) : chunk :=
  {| ch_fp := {| fp_region := 0; fp_gen := 0; fp_lo := lo; fp_hi := hi |}; ch_perm := p; ch_state := s;
     ch_version := 0 |}.

Definition to_leaf (off n : Z) (s : nat) : provenance :=
  {| pv_ptr := 0; pv_region := 0; pv_gen := 0; pv_off := integer off; pv_lo := integer 0%Z; pv_hi := integer n;
     pv_stride := s |}.

(* ------------------------------------------------------------------------ *)
(* The comparisons.                                                          *)

Definition kept : list stored := [closed 0 0 SMaybeNull].
Definition sure : list stored := [closed 0 0 SNotNull].

(* The leaf of region 0 closed over a block of n leaves, of elements of s
   leaves in the state st, which form releases, with d where it names one. *)
Definition over_block (n s : nat) (st : ostate) (form : rform) (d : string) : list stored :=
  [{| sd_holder := leaf_chunk 0 0; sd_opened := None; sd_nullness := SMaybeNull;
      sd_owns := Some {| ow_leaves := n; ow_stride := s; ow_state := st; ow_form := form; ow_dealloc := d |} |}].

Definition comparisons : list pair :=
  let returns := leaves_at_once (OReturn [] []) in
  let throws := leaves_at_once OUnwind in
  let given := [closed 0 1 SNull] in
  let other := closed 1 2 SNotNull in
  let later := [closed 0 1 SNotNull] in
  let owned have need := calling have need given given in
  let block := over_block 2 1 Initialized Custom "give" in
  [by_core "the entry claims the leaves the contract requires" (returns sure sure sure) (returns kept sure sure);
   by_core "the entry claims a leaf at the version the contract requires" (returns later later later)
     (returns sure later later);
   by_core "a node claims a leaf open with the pointer it is open with" (stores_back [opened 0 1 1])
     (stores_back [opened 0 1 2]);
   by_core "a return leaves the leaves the contract states" (returns kept kept kept) (returns kept kept sure);
   by_core "a return drops no leaf" (returns sure sure sure) (returns sure sure []);
   by_core "an unwind leaves the leaves the contract states" (throws kept kept kept) (throws kept kept sure);
   by_core "an unwind drops no leaf" (throws sure sure sure) (throws sure sure []);
   by_core "a node claims the leaves that arrive" (passes_on sure [GWeaken 0] kept) (passes_on sure [] kept);
   by_core "a node claims no more leaves than arrive" (passes_on sure [] sure) (passes_on [] [] sure);
   by_core "a callee is given the leaf it requires, null or not as it says"
     (calling sure sure given given) (calling kept sure given given);
   by_core "a callee is given a leaf that owns as many leaves as it requires" (owned block block)
     (owned (over_block 4 1 Initialized Custom "give") block);
   by_core "a callee is given a leaf that owns elements as it requires" (owned block block)
     (owned (over_block 2 2 Initialized Custom "give") block);
   by_core "a callee is given a leaf that owns objects in the state it requires" (owned block block)
     (owned (over_block 2 1 Indeterminate Custom "give") block);
   by_core "a callee is given a leaf that owns by the form it requires" (owned kept kept)
     (owned (over_block 1 1 Initialized DeleteArray "") kept);
   by_core "a callee is given a leaf that owns by the deallocator it requires" (owned block block)
     (owned (over_block 2 1 Initialized Custom "take") block);
   by_core "a callee is given every leaf it requires" (calling kept kept given given) (calling [] kept given given);
   by_core "a call gives back the leaves its callee leaves"
     (calling kept kept given given) (calling kept kept given [closed 0 1 SMaybeNull]);
   by_core "a leaf handed over is the callee's"
     (calling kept kept given given) (calling kept kept given (kept ++ given));
   by_core "a leaf not handed over stays"
     (calling (kept ++ [other]) kept given (other :: given)) (calling (kept ++ [other]) kept given given)].

(* A contract states closed leaves only, and leaves of its own regions: the
   core asks it of the summaries of callees, for the soundness of the call
   rule, and of a function's outcomes. *)
Definition contracts : list pair :=
  let leaving post thrown := produced [(of_leaf kept post thrown [does OTerminate []], [claims kept])] [] in
  let still_open v := [opened 0 v 0] in
  let given := [closed 0 1 SNull] in
  let called pre post thrown have :=
    probe (blank 0)
      [imported (contract "called" 1 1 (holding pre [leaf_prov 0 0]) (holding post []) (Some (holding thrown [])))]
      (nstate [] (holding have [leaf_prov 0 0])) (OCall 0 [] [0] [] [] [])
      (with_instantiation (for_region [0; 1]) plain) [ENormal; EExceptional] in
  let as_stated := called kept given given kept in
  let open := "a summary's stored leaves closed" in
  let out := "stored leaves in scope" in
  [by_both "a function returns with its leaves closed" [open] (leaving kept kept) (leaving (still_open 0) kept);
   by_both "a function throws with its leaves closed" [open] (leaving kept kept) (leaving kept (still_open 0));
   by_both "a callee requires its leaves closed" [open] as_stated (called (still_open 0) given given (still_open 0));
   by_both "a callee returns with its leaves closed" [open] as_stated (called kept (still_open 1) given kept);
   by_both "a callee throws with its leaves closed" [open] as_stated (called kept given (still_open 1) kept);
   by_both "a callee returns with leaves of its regions" [out] as_stated (called kept [closed 1 1 SNull] given kept);
   by_both "a callee throws with leaves of its regions" [out] as_stated (called kept given [closed 1 1 SNull] kept)].

(* ------------------------------------------------------------------------ *)
(* Store and ReadStored.                                                     *)

Definition reads (t : pvar) (lf : nat) (r : region) (v : version) (R : rstate) : program :=
  alone (OReadStored t 0 lf r v) (on 0) R.

Definition at_leaf (ss : list stored) : rstate := holding ss [leaf_prov 0 0].

Definition reading : list pair :=
  let sure_read := reads 1 0 1 1 (at_leaf sure) in
  let null_read := reads 1 0 1 1 (at_leaf [closed 0 0 SNull]) in
  let open_read := reads 1 0 1 1 (at_leaf [opened 0 0 2]) in
  let on_region r regs := probe (blank regs) [] (nstate [] (at_leaf sure)) (OReadStored 1 0 0 r 1) (on 0) [ENormal] in
  let taken ss g :=
    probe (blank 0) [] (nstate [] (at_leaf ss)) (OReadStored 1 0 0 1 1) (stepping [[g]] (on 0)) [ENormal] in
  let tested g :=
    probe (blank 0) [] (nstate [] (opened_owned (holding [] [leaf_prov 0 0]) 1 1 box 1 true)) (OTestNull 1)
      (stepping [[g]; []] plain) [ENotNull; ENull] in
  (* The leaf at [1, 2) of region 0, and a pointer to leaf off of n there, of
     elements of s leaves. *)
  let second lf off n s :=
    reads 1 lf 1 1 (holding [{| sd_holder := piece one (integer 2%Z) whole Initialized; sd_opened := None;
                                sd_nullness := SNull; sd_owns := Some box |}] [to_leaf off n s]) in
  [by_core "a leaf read is of the element the pointer designates" (second 1 0%Z 2%Z 2) (second 1 0%Z 2%Z 1);
   by_core "a leaf read is within what the pointer reaches" (second 0 1%Z 2%Z 1) (second 0 1%Z 1%Z 1);
   by_core "a leaf read is of the pointer's region" sure_read (reads 1 0 1 1 (holding sure [leaf_prov 0 2]));
   by_core "a leaf read is of the pointer's generation" sure_read
     (reads 1 0 1 1 (holding sure [{| pv_ptr := 0; pv_region := 0; pv_gen := 1; pv_off := integer 0%Z;
                                      pv_lo := integer 0%Z; pv_hi := one; pv_stride := 1 |}]));
   by_core "a leaf read is where the pointer designates" sure_read (reads 1 0 1 1 (holding sure [to_leaf 1%Z 2%Z 1]));
   by_core "a leaf is read through a pointer of known provenance" sure_read (reads 1 0 1 1 (holding sure []));
   by_core "a leaf read is held" sure_read (reads 1 0 1 1 (at_leaf []));
   by_core "a read of a closed leaf writes no pointer that guards" null_read
     (reads 1 0 1 1 (guarding 1 (at_leaf [closed 0 0 SNull])));
   by_core "a read of a closed leaf writes no pointer a leaf is open with"
     (reads 1 0 1 1 (at_leaf [closed 0 0 SNull; opened 1 2 2]))
     (reads 1 0 1 1 (at_leaf [closed 0 0 SNull; opened 1 2 1]));
   by_core "a read of an open leaf writes no pointer that guards" open_read
     (reads 1 0 1 1 (guarding 1 (at_leaf [opened 0 0 2])));
   by_core "a read of an open leaf writes no pointer another leaf is open with"
     (reads 1 0 1 1 (at_leaf [opened 0 0 1; opened 1 2 1])) (reads 1 0 1 1 (at_leaf [opened 0 0 2; opened 1 2 1]));
   by_core "storage opens in a region no chunk is of" sure_read
     (reads 1 0 1 1 (with_leaves (held [leaf_chunk 1 5] [leaf_prov 0 0]) sure));
   by_core "storage opens in a region no leaf is of" (reads 1 0 1 1 (at_leaf (sure ++ [closed 2 5 SNull])))
     (reads 1 0 1 1 (at_leaf (sure ++ [closed 1 5 SNull])));
   by_core "storage opens in a region that is not the contract's" (on_region 1 1) (on_region 1 2);
   by_core "storage opens at a version no variable names" sure_read (reads 1 0 1 8 (at_leaf sure));
   by_core "storage that may be none opens at a version no variable names"
     (reads 1 0 1 1 (at_leaf kept)) (reads 1 0 1 8 (at_leaf kept));
   by_core "storage that may be none is not there before a test" (taken sure (GForget 0)) (taken kept (GForget 0));
   by_core "the authority a leaf owned is not dropped" (taken sure (GDropChunk 0)) (taken sure (GDropRelease 0));
   by_core "the authority a leaf may have owned is not dropped" (tested (GDropChunk 0)) (tested (GDropRelease 0));
   by_core "nor is what holds it" (taken kept (GUnhold 0)) (taken kept (GDropGuarded 0))].

Definition storing : list pair :=
  let store lf v c f := alone (OStore 0 lf 1 v) (on 0) (held [c] [f]) in
  let first c := store 0 3 c (leaf_prov 0 0) in
  let fine := first (leaf_chunk 0 0) in
  let at_second := piece one (integer 2%Z) whole Initialized in
  [by_core "a store is of a leaf held whole" fine (first (chunk_in Initialized half (leaf_chunk 0 0)));
   by_core "a store is to a live object" fine (first (chunk_in Absent whole (leaf_chunk 0 0)));
   by_core "a store is of a leaf of the element" (store 1 3 at_second (to_leaf 0%Z 2%Z 2))
     (store 1 3 at_second (to_leaf 0%Z 2%Z 1));
   by_core "a store is within what the pointer reaches" (store 0 3 at_second (to_leaf 1%Z 2%Z 1))
     (store 0 3 at_second (to_leaf 1%Z 1%Z 1));
   by_core "a store is of a chunk that starts with the leaf" fine
     (first (piece (integer (-1)%Z) one whole Initialized));
   by_core "a store is of a chunk that ends with the leaf" fine
     (first (piece (integer 0%Z) (integer 2%Z) whole Initialized));
   by_core "a store is at a version no variable names" fine (store 0 8 (leaf_chunk 0 0) (leaf_prov 0 0))].

(* ------------------------------------------------------------------------ *)
(* Close, Weaken and Unhold.                                                 *)

(* The leaf of region 0 open with pointer 1, which designates the object of
   region 1: its chunk c, its authority t, the provenance f and the extent x. *)
Definition object_of (r : region) : chunk := leaf_chunk r 1.
Definition authority_of (r : region) (fm : rform) (d : string) : release :=
  {| rl_region := r; rl_form := fm; rl_dealloc := d; rl_owned := false |}.
Definition extent_of (r : region) (st : storage) : extent := {| ex_region := r; ex_leaves := one; ex_storage := st |}.

Definition loose (c : chunk) (t : release) (f : provenance) (xs : list extent) : rstate :=
  {| rs_chunks := [c]; rs_releases := [t]; rs_guarded := []; rs_provs := [f]; rs_extents := xs; rs_null := [];
     rs_stored := [opened 0 0 1] |}.

Definition box_of (form : rform) (d : string) (s : ostate) : ownership :=
  {| ow_leaves := 1; ow_stride := 1; ow_state := s; ow_form := form; ow_dealloc := d |}.

(* A pointer to leaf off of the leaves [lo, n) of the block, of elements of s
   leaves. *)
Definition designates (off lo n : Z) (s : nat) : provenance :=
  {| pv_ptr := 1; pv_region := 1; pv_gen := 0; pv_off := integer off; pv_lo := integer lo; pv_hi := integer n;
     pv_stride := s |}.

Definition closing : list pair :=
  let over o R := stepped [GClose 0 (Some 0) (Some 0) o] R in
  let obj := object_of 1 in
  let auth := authority_of 1 DeleteScalar "" in
  let ptr := leaf_prov 1 1 in
  let block := [extent_of 1 Dynamic] in
  let reaching lo hi := {| ch_fp := {| fp_region := 1; fp_gen := 0; fp_lo := integer lo; fp_hi := integer hi |};
                           ch_perm := whole; ch_state := Initialized; ch_version := 1 |} in
  let named d := loose obj (authority_of 1 Custom d) ptr block in
  let whole_box := loose obj auth ptr block in
  let closes := over box whole_box in
  let on_null oc ot := stepped [GClose 0 oc ot box] (with_null (at_leaf [opened 0 0 1]) [1]) in
  [by_core "the object closed over is held whole" closes
     (over box (loose (chunk_in Initialized half obj) auth ptr block));
   by_core "the object closed over is live" closes (over box (loose (chunk_in Absent whole obj) auth ptr block));
   by_core "the object closed over is in the state the leaf owns"
     (over (box_of DeleteScalar "" Indeterminate) (loose (chunk_in Indeterminate whole obj) auth ptr block))
     (over box (loose (chunk_in Indeterminate whole obj) auth ptr block));
   by_core "the object closed over is the pointer's" closes (over box (loose (object_of 2) auth ptr block));
   by_core "the object closed over is the whole block" closes
     (over box (loose obj auth ptr [{| ex_region := 1; ex_leaves := integer 2%Z; ex_storage := Dynamic |}]));
   by_core "the object closed over starts the block" closes (over box (loose (reaching (-1)%Z 1%Z) auth ptr block));
   by_core "the object closed over ends the block" closes (over box (loose (reaching 0%Z 2%Z) auth ptr block));
   by_core "the pointer closed over designates the start of the block" closes
     (over box (loose obj auth (designates 1 0 1 1) block));
   by_core "the pointer closed over reaches the start of the block" closes
     (over box (loose obj auth (designates 0 1 1 1) block));
   by_core "the pointer closed over reaches the end of the block" closes
     (over box (loose obj auth (designates 0 0 2 1) block));
   by_core "the pointer closed over is of the elements the leaf owns" closes
     (over box (loose obj auth (designates 0 0 1 2) block));
   by_core "the authority closed over is of the block" closes
     (over box (loose obj (authority_of 2 DeleteScalar "") ptr block));
   by_core "the authority closed over is of the form the leaf owns" closes
     (over box (loose obj (authority_of 1 DeleteArray "") ptr block));
   by_core "the authority closed over names the leaf's deallocator"
     (over (box_of Custom "give" Initialized) (named "give")) (over (box_of Custom "give" Initialized) (named "take"));
   by_core "the block closed over is dynamic storage" closes (over box (loose obj auth ptr [extent_of 1 Automatic]));
   by_core "the block closed over is of known extent" closes (over box (loose obj auth ptr []));
   by_core "nothing else is held of the block closed over" closes
     (over box {| rs_chunks := [obj; leaf_chunk 1 2]; rs_releases := [auth]; rs_guarded := []; rs_provs := [ptr];
                  rs_extents := block; rs_null := []; rs_stored := [opened 0 0 1] |});
   by_core "no leaf is held in the block closed over"
     (over box (with_leaves whole_box [opened 0 0 1; closed 2 2 SNull]))
     (over box (with_leaves whole_box [opened 0 0 1; closed 1 2 SNull]));
   by_core "the pointer closed over guards nothing" closes (over box (guarding 1 whole_box));
   by_core "a leaf is closed that is open" closes (over box (with_leaves whole_box [closed 0 0 SNull]));
   by_core "a leaf is closed over an object it could release" closes
     (over (box_of ScopeEnd "" Initialized) (loose obj (authority_of 1 ScopeEnd "") ptr block));
   by_core "a leaf that may hold a pointer to storage is closed over it" (on_null None None)
     (stepped [GClose 0 None None box] (at_leaf [opened 0 0 1]));
   by_core "a leaf that holds null is closed over nothing" (on_null None None)
     (stepped [GClose 0 (Some 0) (Some 0) box] (with_null whole_box [1]));
   by_core "a leaf that holds null is closed over no authority" (on_null None None)
     (stepped [GClose 0 None (Some 0) box] (with_null whole_box [1]));
   by_core "storage is closed over with its authority" closes (stepped [GClose 0 (Some 0) None box] whole_box);
   by_core "a leaf that holds null is closed with a pointer that guards nothing" (on_null None None)
     (stepped [GClose 0 None None box] (guarding 1 (with_null (at_leaf [opened 0 0 1]) [1])))].

Definition weakening : list pair :=
  let weaken s := stepped [GWeaken 0] (at_leaf [s]) in
  let unhold s := stepped [GUnhold 0] (at_leaf [s]) in
  [by_core "a leaf weakened is closed" (weaken (closed 0 0 SNotNull)) (weaken (opened 0 0 1));
   by_core "a leaf weakened is not already" (weaken (closed 0 0 SNull)) (weaken (closed 0 0 SMaybeNull));
   by_core "a leaf let go of owns nothing" (unhold (opened 0 0 1)) (unhold (closed 0 0 SNotNull));
   by_core "a leaf let go of is known to own nothing" (unhold (closed 0 0 SNull)) (unhold (closed 0 0 SMaybeNull));
   by_core "a leaf let go of is of contents no variable names" (unhold (closed 0 0 SNull)) (unhold (closed 0 8 SNull))].

(* ------------------------------------------------------------------------ *)
(* What an operation of the base calculus, or a call, may not touch.         *)

(* Each operation that writes the pointer t, from a leaf of region 0 in the
   state s and a leaf of region 3 open with pointer 2. *)
Definition writing (t : pvar) : list program :=
  let from_leaf s := with_leaves (held [chunk_in s whole (leaf_chunk 0 0)] [leaf_prov 0 0]) [opened 3 7 2] in
  [alone (OBegin t 0 1 1 Initialized 3) (on 0) (from_leaf Absent);
   alone (OReadPointer t 0 0) (on 0) (from_leaf Initialized);
   alone (OLaunder t 0 1 1) (on 0) (from_leaf Initialized);
   alone (OOffset t 0 (integer 0%Z)) (on 0) (from_leaf Initialized);
   alone (OMember t 0 0 1 1) (on 0) (from_leaf Initialized);
   alone (OCopy t 0) plain (from_leaf Initialized);
   alone (ONull t) plain (from_leaf Initialized);
   alone (OAcquire t 1 Automatic ScopeEnd "" one 1 false) plain (from_leaf Initialized)].

Definition writers : list string :=
  ["a Begin"; "a ReadPointer"; "a Launder"; "an Offset"; "a Member"; "a Copy"; "a Null"; "an Acquire"].

(* A leaf whose bounds mention the variable x. *)
Definition leaf_at (x : lvar) : stored :=
  {| sd_holder := {| ch_fp := {| fp_region := 3; fp_gen := 0; fp_lo := Var x; fp_hi := Var x |}; ch_perm := whole;
                     ch_state := Initialized; ch_version := 7 |};
     sd_opened := Some 3; sd_nullness := SNull; sd_owns := None |}.

Definition apart : list pair :=
  let near s := with_leaves (held [leaf_chunk 0 0] [leaf_prov 0 0]) [s] in
  let assigned s := alone (OAssign 0 five 1) plain (near s) in
  let read s := alone (ORead 0 1 0 1 0) (on 0) (near s) in
  let acquired r := alone (OAcquire 1 r Automatic ScopeEnd "" one 1 false) plain (near (opened 3 7 2)) in
  map (fun x => by_core (fst x ++ " writes no pointer a leaf is open with") (fst (snd x)) (snd (snd x)))
    (combine writers (combine (writing 1) (writing 2))) ++
  [by_core "an Assign saves in no variable a leaf's place mentions" (assigned (leaf_at 0)) (assigned (leaf_at 1));
   by_core "a Read saves in no variable a leaf's place mentions" (read (leaf_at 0)) (read (leaf_at 1));
   by_core "an Acquire is of a region no leaf is of" (acquired 1) (acquired 3)].

(* A call for a logical and a pointer result and a fresh region. *)
Definition giving (saved : lvar) (p : pvar) (fresh : region) (s : stored) : program :=
  probe (blank 0)
    [{| sm_symbol := "called"; sm_implementation := "called"; sm_origin := SImported; sm_logical := []; sm_ghosts := [];
        sm_pointers := 0; sm_regions := 0; sm_logical_results := [zint]; sm_pointer_results := 1; sm_fresh := 1;
        sm_pre := empty_state; sm_preconditions := []; sm_live := [];
        sm_normal := {| oc_state := empty_state; oc_facts := [] |}; sm_exceptional := None |}]
    (nstate [] (holding [s] [])) (OCall 0 [] [] [0] [saved] [p])
    (with_instantiation {| in_regions := []; in_generations := []; in_fresh := [fresh]; in_versions := [];
                           in_logical := [] |} plain) [ENormal].

Definition calls_apart : list pair :=
  [by_core "a call writes no pointer a leaf it leaves is open with"
     (giving 1 1 1 (opened 3 7 2)) (giving 1 2 1 (opened 3 7 2));
   by_core "a call saves in no variable the place of a leaf it leaves mentions"
     (giving 1 1 1 (leaf_at 0)) (giving 1 1 1 (leaf_at 1));
   by_core "a call's fresh regions are of no leaf it leaves"
     (giving 1 1 1 (opened 3 7 2)) (giving 1 1 3 (opened 3 7 2))].

Definition pairs : list pair :=
  comparisons ++ contracts ++ reading ++ storing ++ closing ++ weakening ++ apart ++ calls_apart.

Theorem pairs_undecided : undecided no_definitions test_oracle pairs = [].
Proof. vm_compute. reflexivity. Qed.

(* Each is as it says: the first accepted, the second refused by the core. *)
Theorem pairs_decided : forall x, In x pairs ->
  accepted (pr_accepted x) = true /\ check_core test_oracle (pr_refused x) = false /\
  failing (scope_tests no_definitions (pr_refused x)) = pr_fails x.
Proof.
  intros x Hx.
  destruct (undecided_none no_definitions test_oracle pairs pairs_undecided x Hx) as (A & _ & C & F).
  split; [exact A|]. split; [|exact F]. rewrite C.
  assert (N : forallb (fun y => negb (pr_core y)) pairs = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in N. apply negb_true_iff. exact (N x Hx).
Qed.
