(* Each test of ResourceCheckScope refuses, by computation.

   For every test that ResourceCheckProgram.scope_tests asks there are pairs
   of programs that differ in one thing: check_program accepts the first; the
   core accepts the second as well, on which the test, and no other, fails
   (scope_pairs_decided). So the C++ checker's test that it transcribes is not
   implied by the soundness proof's checks nor by the other tests, and a
   mutant without it would accept a program the C++ refuses. every_test_alone
   says that no test asked of any of these programs lacks such a pair.

   Most pairs put one operation by itself to the checker, on a node no edge
   leads to and in a context that holds false (ResourceTestCertificate.trying),
   so that all that is owed follows, no edge has to arrive, and nothing but
   the test in question looks at what is out of scope or used twice. *)

From Stdlib Require Import ZArith List Bool String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceValid ResourceJudgment ResourceProgram
  ResourceCheck ResourceCheckState ResourceCheckScope ResourceCheckProgram ResourceProgramTest ResourceCheckTest
  ResourceTestCertificate ResourceCheckStoredTest.

Local Open Scope nat_scope.
Local Open Scope string_scope.

(* ------------------------------------------------------------------------ *)
(* The oracle and the signatures.                                            *)

(* Where the context holds false, everything owed follows. *)
Definition by_false (n : nat) (G : list prop) (P : prop) : bool := existsb (prop_eqb PFalse) G || test_oracle n G P.

Lemma by_false_sound : forall {Abs : Type} (I : interp Abs), oracle_sound I by_false.
Proof.
  intros Abs I n G P H rho SG. unfold by_false in H. apply orb_true_iff in H as [H|H];
    [|exact (test_oracle_sound I n G P H rho SG)].
  apply existsb_exists in H as (Q & HQ & E). apply prop_eqb_eq in E. subst Q.
  unfold sat in SG. rewrite Forall_forall in SG. contradiction (SG PFalse HQ).
Qed.

(* One definition, of an integer to an integer. *)
Definition signatures (d : nat) : option (list ty * ty) := match d with 0 => Some ([zint], zint) | _ => None end.

Definition byte : ty := TInt 8 false.
Definition small : term := Lit 8 false 5.

(* ------------------------------------------------------------------------ *)
(* What the pairs are made of.                                               *)

Definition unreached (R : rstate) : node_state := nstate [PFalse] R.

(* op by itself from the resources R, its edges of the kinds ks. *)
Definition only (op : operation) (h : hint) (ks : list edge_kind) (R : rstate) : program :=
  probe (blank 0) [] (unreached R) op h ks.

Definition one_edge (op : operation) (h : hint) (R : rstate) : program := only op h [ENormal] R.

(* The blank function, its variables of the types tys. *)
Definition of_types (tys : list ty) : function := {|
  fn_contract := fn_contract (blank 0); fn_logical := tys; fn_pointers := fn_pointers (blank 0);
  fn_regions := fn_regions (blank 0); fn_versions := fn_versions (blank 0); fn_callees := fn_callees (blank 0);
  fn_nodes := []; fn_contents := fn_contents (blank 0) |}.

(* A node that holds R and does nothing. *)
Definition holds (R : rstate) : program := only OTerminate plain [] R.

(* The steps gs by themselves, in a function f that also has the nodes ts. *)
Definition steps_in (f : function) (ts : list trial) (gs : list ghost) (cs : list chunk) : program :=
  trying f [] ({| tr_input := unreached (held cs []); tr_op := OCopy 0 0; tr_hint := stepping [gs] plain;
                  tr_kinds := [ENormal] |} :: ts).

Definition steps (gs : list ghost) (cs : list chunk) : program := steps_in (blank 0) [] gs cs.

(* A node that does op to a leaf of its own, in the state s. *)
Definition doing (s : ostate) (op : operation) : trial :=
  {| tr_input := unreached (held [chunk_in s whole (leaf_chunk 0 0)] [leaf_prov 0 0]); tr_op := op; tr_hint := on 0;
     tr_kinds := [ENormal] |}.

(* One that writes version v to it. *)
Definition establishing (v : version) : trial := doing Initialized (OWrite 0 1 v).

Definition over (r : region) (lo hi : term) (p : frac) (v : version) : chunk :=
  {| ch_fp := {| fp_region := r; fp_gen := 0; fp_lo := lo; fp_hi := hi |}; ch_perm := p; ch_state := Initialized;
     ch_version := v |}.

Definition prov (p : pvar) (r : region) (off lo hi : term) (s : nat) : provenance :=
  {| pv_ptr := p; pv_region := r; pv_gen := 0; pv_off := off; pv_lo := lo; pv_hi := hi; pv_stride := s |}.

(* A state of chunks, authorities, provenances and extents. *)
Definition owning (cs : list chunk) (ts : list release) (fs : list provenance) (xs : list extent) : rstate :=
  {| rs_chunks := cs; rs_releases := ts; rs_guarded := []; rs_provs := fs; rs_extents := xs; rs_null := [];
     rs_stored := [] |}.

Definition guards (g : guarded) : rstate :=
  {| rs_chunks := []; rs_releases := []; rs_guarded := [g]; rs_provs := []; rs_extents := []; rs_null := [];
     rs_stored := [] |}.

Definition instance (rs : list region) (fresh : list region) (vs : list version) (gh : list term) : instantiation :=
  {| in_regions := rs; in_generations := map (fun _ => 0) rs; in_fresh := fresh; in_versions := vs;
     in_logical := gh |}.

Definition nowhere : term := Var 3.
Definition zero : term := integer 0%Z.

(* ------------------------------------------------------------------------ *)
(* The states of a node.                                                     *)

Definition states : list pair :=
  let chunk c := holds (held [c] []) in
  let chunks := by_test "chunks in scope" (chunk (over 3 zero one whole 0)) in
  let authority t := holds (owning [] [t] [] []) in
  let authorities := by_test "authorities in scope" (authority (authority_of 3 Custom "give")) in
  let guarded_by p f c t x := holds (guards {| gd_ptr := p; gd_prov := f; gd_chunks := [c]; gd_releases := [t];
                                               gd_extents := [x] |}) in
  let auth := authority_of 3 DeleteScalar "" in
  let ext := extent_of 3 Dynamic in
  let guarded := by_test "guarded resources in scope" (guarded_by 3 (leaf_prov 3 3) (leaf_chunk 3 0) auth ext) in
  let known f := holds (held [] [f]) in
  let provenances := by_test "provenances in scope" (known (prov 3 3 zero zero one 1)) in
  let extent r n := holds (owning [] [] [] [{| ex_region := r; ex_leaves := n; ex_storage := Dynamic |}]) in
  let leaf c p n o := holds (holding [{| sd_holder := c; sd_opened := p; sd_nullness := n; sd_owns := o |}] []) in
  let leaves := by_test "stored leaves in scope" (leaf (leaf_chunk 3 0) None SNotNull (Some box)) in
  let open_with p n := leaf (leaf_chunk 3 0) (Some p) n None in
  let opens := by_test "stored leaves in scope" (open_with 3 SNull) in
  [chunks (chunk (over 4 zero one whole 0));
   chunks (chunk (over 3 nowhere one whole 0));
   chunks (chunk (over 3 zero nowhere whole 0));
   chunks (chunk (over 3 zero one {| fnum := 2; fexp := 1 |} 0));
   authorities (authority (authority_of 4 Custom "give"));
   authorities (authority (authority_of 3 Custom ""));
   authorities (authority (authority_of 3 DeleteScalar "give"));
   guarded (guarded_by 4 (leaf_prov 4 3) (leaf_chunk 3 0) auth ext);
   guarded (guarded_by 3 (leaf_prov 2 3) (leaf_chunk 3 0) auth ext);
   guarded (guarded_by 3 (leaf_prov 3 4) (leaf_chunk 3 0) auth ext);
   guarded (guarded_by 3 (leaf_prov 3 3) (leaf_chunk 4 0) auth ext);
   guarded (guarded_by 3 (leaf_prov 3 3) (leaf_chunk 3 0) (authority_of 4 DeleteScalar "") ext);
   guarded (guarded_by 3 (leaf_prov 3 3) (leaf_chunk 3 0) auth (extent_of 4 Dynamic));
   provenances (known (prov 4 3 zero zero one 1));
   provenances (known (prov 3 4 zero zero one 1));
   provenances (known (prov 3 3 nowhere zero one 1));
   provenances (known (prov 3 3 zero nowhere one 1));
   provenances (known (prov 3 3 zero zero nowhere 1));
   provenances (known (prov 3 3 zero zero one 0));
   by_test "extents in scope" (extent 3 one) (extent 4 one);
   by_test "extents in scope" (extent 3 one) (extent 3 nowhere);
   by_test "null pointers in scope" (holds (with_null empty_state [3])) (holds (with_null empty_state [4]));
   leaves (leaf (leaf_chunk 4 0) None SNotNull (Some box));
   leaves (leaf (chunk_in Initialized half (leaf_chunk 3 0)) None SNotNull (Some box));
   leaves (leaf (chunk_in Indeterminate whole (leaf_chunk 3 0)) None SNotNull (Some box));
   leaves (leaf (leaf_chunk 3 0) None SNotNull None);
   leaves (leaf (leaf_chunk 3 0) (Some 3) SNull (Some box));
   leaves (leaf (leaf_chunk 3 0) None SNotNull (Some (box_of Custom "" Initialized)));
   opens (open_with 4 SNull);
   opens (open_with 3 SNotNull)].

(* ------------------------------------------------------------------------ *)
(* Summaries, and the index of them.                                        *)

(* An imported summary of one pointer and one region; the rest is given. *)
Definition library (logical ghosts : list ty) (pre : rstate) (needs : list prop) (live : list footprint)
    (results : list ty) (fresh : nat) (normal : outcome) (thrown : option outcome) : summary := {|
  sm_symbol := "called"; sm_implementation := "called"; sm_origin := SImported; sm_logical := logical;
  sm_ghosts := ghosts; sm_pointers := 1; sm_regions := 1; sm_logical_results := results; sm_pointer_results := 0;
  sm_fresh := fresh; sm_pre := pre; sm_preconditions := needs; sm_live := live; sm_normal := normal;
  sm_exceptional := thrown |}.

Definition leaving (R : rstate) (Ps : list prop) : outcome := {| oc_state := R; oc_facts := Ps |}.
Definition nothing : outcome := leaving empty_state [].

(* The same summary, with a pointer result. *)
Definition giving_pointer (sm : summary) : summary := {|
  sm_symbol := sm_symbol sm; sm_implementation := sm_implementation sm; sm_origin := sm_origin sm;
  sm_logical := sm_logical sm; sm_ghosts := sm_ghosts sm; sm_pointers := sm_pointers sm;
  sm_regions := sm_regions sm; sm_logical_results := sm_logical_results sm; sm_pointer_results := 1;
  sm_fresh := sm_fresh sm; sm_pre := sm_pre sm; sm_preconditions := sm_preconditions sm; sm_live := sm_live sm;
  sm_normal := sm_normal sm; sm_exceptional := sm_exceptional sm |}.

Definition named (symbol implementation : string) (origin : sorigin) (sm : summary) : summary := {|
  sm_symbol := symbol; sm_implementation := implementation; sm_origin := origin; sm_logical := sm_logical sm;
  sm_ghosts := sm_ghosts sm; sm_pointers := sm_pointers sm; sm_regions := sm_regions sm;
  sm_logical_results := sm_logical_results sm; sm_pointer_results := sm_pointer_results sm; sm_fresh := sm_fresh sm;
  sm_pre := sm_pre sm; sm_preconditions := sm_preconditions sm; sm_live := sm_live sm; sm_normal := sm_normal sm;
  sm_exceptional := sm_exceptional sm |}.

(* A program that imports sms and calls none of them. *)
Definition importing (sms : list summary) : program := probe (blank 0) sms (unreached empty_state) OTerminate plain [].

Definition leaf_fp (r : region) : footprint := ch_fp (leaf_chunk r 0).

(* The summary of a callee that needs nothing and leaves nothing. *)
Definition idle : summary := library [] [] empty_state [] [] [] 0 nothing None.

Definition summaries : list pair :=
  let requires R := importing [library [] [] R [] [] [] 0 nothing None] in
  let returns pre R := importing [library [] [] pre [] [] [] 1 (leaving R []) None] in
  let throws pre R := importing [library [] [] pre [] [] [] 1 nothing (Some (leaving R []))] in
  let given t := owning [] [t] [] [] in
  let guarding_one t := guards {| gd_ptr := 0; gd_prov := leaf_prov 0 0; gd_chunks := []; gd_releases := [t];
                                  gd_extents := [] |} in
  let closes := by_test "a summary's stored leaves closed" in
  let forms := by_test "a summary's authorities given back in their forms" in
  let any r := authority_of r Unspecified "" in
  let scoped_end := authority_of 0 ScopeEnd "" in
  let deleted := authority_of 0 DeleteScalar "" in
  let under s i o := importing [named s i o idle] in
  let identity := by_test "a summary's identity" (under "called" "body" SImported) in
  let two s i s' i' := importing [named s i SImported idle; named s' i' SAsserted idle] in
  let once := by_test "one summary of an identity" in
  let own_origin o :=
    trying {| fn_contract := named "blank" "blank" o (fn_contract (blank 0)); fn_logical := []; fn_pointers := 0;
              fn_regions := 0; fn_versions := 0; fn_callees := []; fn_nodes := []; fn_contents := [] |} [] [] in
  [identity (under "" "body" SImported);
   identity (under "called" "" SImported);
   closes (requires (holding [closed 0 0 SNull] [])) (requires (holding [opened 0 0 0] []));
   closes (returns empty_state (holding [closed 0 0 SNull] [])) (returns empty_state (holding [opened 0 0 0] []));
   closes (throws empty_state (holding [closed 0 0 SNull] [])) (throws empty_state (holding [opened 0 0 0] []));
   forms (requires (given (any 0))) (requires (given scoped_end));
   forms (requires (guarding_one (any 0))) (requires (guarding_one scoped_end));
   forms (returns empty_state (given deleted)) (returns empty_state (given scoped_end));
   forms (returns (given (any 0)) (given (any 0))) (returns (given deleted) (given (any 0)));
   forms (returns (given (any 0)) (given (any 0))) (returns (given (any 0)) (given (any 1)));
   forms (throws (given (any 0)) (given (any 0))) (throws empty_state (given (any 0)));
   by_test "contracts checked by their certificates" (own_origin SChecked) (own_origin SAsserted);
   by_test "imports not claimed checked" (under "called" "body" SAsserted) (under "called" "body" SChecked);
   once (two "called" "one" "called" "other") (two "called" "one" "called" "one");
   once (two "one" "body" "other" "body") (two "one" "body" "one" "body");
   once (under "blank" "other" SImported) (under "blank" "blank" SImported)].

(* What each part of a summary may name: here variable 0 is a parameter and 1
   a ghost, pointer 0 and region 0 are parameters, variable 2 and pointer 1 are
   results, and region 1 is fresh. *)
Definition naming : list pair :=
  let sum pre needs live normal thrown :=
    importing [giving_pointer (library [zint] [zint] pre needs live [zint] 1 normal thrown)] in
  let requires R := sum R [] [] nothing None in
  let returns R := sum empty_state [] [] (leaving R []) None in
  let throws R := sum empty_state [] [] nothing (Some (leaving R [])) in
  let variable x := held [over 0 zero (Var x) whole 0] [] in
  let pointer p := with_null empty_state [p] in
  let region r := held [leaf_chunk r 0] [] in
  let about x := [PEq zint (Var x) five] in
  let needing x := sum empty_state (about x) [] nothing None in
  let telling x := sum empty_state [] [] (leaving empty_state (about x)) None in
  let telling_thrown x := sum empty_state [] [] nothing (Some (leaving empty_state (about x))) in
  let alive x r := sum empty_state [] [{| fp_region := r; fp_gen := 0; fp_lo := zero; fp_hi := Var x |}] nothing None in
  let chunks := by_test "chunks in scope" in
  let nulls := by_test "null pointers in scope" in
  [chunks (requires (variable 1)) (requires (variable 2));
   nulls (requires (pointer 0)) (requires (pointer 1));
   chunks (requires (region 0)) (requires (region 1));
   by_test "a summary's preconditions in scope" (needing 1) (needing 2);
   by_test "a summary's live places in scope" (alive 1 0) (alive 2 0);
   by_test "a summary's live places in scope" (alive 1 0) (alive 1 1);
   chunks (returns (variable 2)) (returns (variable 3));
   nulls (returns (pointer 1)) (returns (pointer 2));
   chunks (returns (region 1)) (returns (region 2));
   by_test "a summary's facts in scope" (telling 2) (telling 3);
   chunks (throws (variable 1)) (throws (variable 2));
   nulls (throws (pointer 0)) (throws (pointer 1));
   chunks (throws (region 1)) (throws (region 2));
   by_test "a summary's exceptional facts in scope" (telling_thrown 1) (telling_thrown 2)].

(* ------------------------------------------------------------------------ *)
(* A function.                                                               *)

(* A function of a contract sm and the names given, that terminates. *)
Definition of_names (sm : summary) (tys : list ty) (ptrs regs vs : nat) (tbl : list (version * lvar)) : program :=
  trying {| fn_contract := named "own" "own" SChecked sm; fn_logical := tys; fn_pointers := ptrs; fn_regions := regs;
            fn_versions := vs; fn_callees := []; fn_nodes := []; fn_contents := tbl |} [] [].

Definition functions : list pair :=
  let table tbl := of_names idle [zint; zint] 1 1 3 tbl in
  let names := by_test "named versions and their variables the function's" (table [(2, 1)]) in
  let once := by_test "one variable for a version and one version for a variable" (table [(2, 1); (1, 0)]) in
  let with_parameters tys := of_names (library [zint] [byte] empty_state [] [] [] 0 nothing None) tys 1 1 1 [] in
  let parameters :=
    by_test "the parameters the function's first variables" (with_parameters [zint; byte; zint]) in
  let unnamed := by_test "a contract states no named contents" in
  (* Variable 0 names the contents of version 1. *)
  let stating pre normal thrown :=
    of_names (library [] [] pre [] [] [] 0 normal thrown) [zint] 1 1 2 [(1, 0)] in
  let requires v := stating (holding [closed 0 v SNull] []) nothing None in
  let returns v := stating empty_state (leaving (held [leaf_chunk 0 v] []) []) None in
  let throws v := stating empty_state nothing (Some (leaving (held [leaf_chunk 0 v] []) [])) in
  [names (table [(3, 1)]);
   names (table [(2, 2)]);
   once (table [(2, 1); (2, 0)]);
   once (table [(2, 1); (1, 1)]);
   unnamed (requires 0) (requires 1);
   unnamed (returns 0) (returns 1);
   unnamed (throws 0) (throws 1);
   parameters (with_parameters [zint]);
   parameters (with_parameters [byte; zint]);
   by_test "the pointer parameters the function's" (of_names idle [] 1 1 0 []) (of_names idle [] 0 1 0 []);
   by_test "the contract's regions the function's" (of_names idle [] 1 1 0 []) (of_names idle [] 1 0 0 [])].

(* ------------------------------------------------------------------------ *)
(* A node, whatever its operation.                                          *)

(* The propositions that mention the variable x once, at each of the places a
   term or a proposition has for one. *)
Definition about (x : nat) : list prop :=
  let at_five t := PEq zint t five in
  let known := at_five five in
  [PEq zint five (Var x); PAll zint (at_five (Var (S x))); PEx zint (at_five (Var (S x)));
   PImp (at_five (Var x)) PFalse; PImp PFalse (at_five (Var x)); PAnd (at_five (Var x)) known;
   PAnd known (at_five (Var x)); POr (at_five (Var x)) known; POr known (at_five (Var x))] ++
  map at_five [Var x; Call 0 [five; Var x]; Prim AddWrap 0 true [five; Var x]; FPrim FNeg zint [five; Var x];
               Proj zint 0 (Var x); Elem zint (Var x) five; Elem zint five (Var x)].

Definition contexts : list pair :=
  let knowing P := probe (blank 0) [] (nstate [PFalse; P] empty_state) OTerminate plain [] in
  map (fun Ps => by_test "a context in scope" (knowing (fst Ps)) (knowing (snd Ps))) (combine (about 2) (about 3)).

Definition nodes : list pair :=
  let copying ks := only (OCopy 0 0) plain ks empty_state in
  let acquiring st fm mn ks := only (OAcquire 1 1 st fm "" one 1 mn) plain ks empty_state in
  let kinds := by_test "edges of the kinds an operation leaves by, each once" in
  let given := [imported (contract "called" 0 0 empty_state empty_state None)] in
  let call ks := probe (blank 0) given (unreached empty_state) (OCall 0 [] [] [] [] [])
                   (with_instantiation (instance [] [] [] []) plain) ks in
  [by_test "a chunk named where the rule takes one" (only OTerminate plain [] (held [leaf_chunk 0 0] []))
     (only OTerminate (on 0) [] (held [leaf_chunk 0 0] []));
   by_test "an instantiation where a summary is used" (only OTerminate plain [] empty_state)
     (only OTerminate (with_instantiation (instance [] [] [] []) plain) [] empty_state);
   by_test "variables written the function's" (one_edge (OAssign 0 five 1) plain empty_state)
     (one_edge (OAssign 0 five 3) plain empty_state);
   by_test "pointers written the function's" (one_edge (ONull 3) plain empty_state)
     (one_edge (ONull 4) plain empty_state);
   kinds (copying [ENormal]) (copying [ENormal; ENormal]);
   kinds (acquiring Automatic ScopeEnd false [ENormal]) (acquiring Automatic ScopeEnd false [ENormal; EExceptional]);
   kinds (acquiring Dynamic Free true [ENormal; EExceptional]) (acquiring Dynamic Free true [ENormal; ENormal]);
   kinds (call [ENormal; EExceptional]) (call [ENormal; EExceptional; EExceptional])].

(* ------------------------------------------------------------------------ *)
(* An operation.                                                             *)

Definition at_place (R : list chunk) : rstate := held R [leaf_prov 0 0].

Definition operations : list pair :=
  let assigns t v := one_edge (OAssign t v 1) plain in
  let value := by_test "a value of its target's type" (assigns 0 (Call 0 [five]) empty_state) in
  let named_leaf := holding [closed 0 8 SNull] [] in
  let branches x := only (OBranch (PEq zint (Var x) five)) plain [ETrue; EFalse] empty_state in
  let needs x := one_edge (ORequire (PEq zint (Var x) five)) plain empty_state in
  let tests p := only (OTestNull p) plain [ENotNull; ENull] empty_state in
  let acquires r n s := one_edge (OAcquire 1 r Automatic ScopeEnd "" n s false) plain empty_state in
  let acquired st fm d mn ks := only (OAcquire 1 1 st fm d one 1 mn) plain ks empty_state in
  let form := by_test "an acquisition with a release of its storage" in
  let both_ways := [ENormal; EExceptional] in
  let absent := at_place [chunk_in Absent whole (leaf_chunk 0 0); leaf_chunk 2 5] in
  let begins s est v := one_edge (OBegin 1 0 1 s est v) (on 0) absent in
  let live := at_place [leaf_chunk 0 0; leaf_chunk 2 5] in
  let on_live op := one_edge op (on 0) live in
  (* The same, version 5 held by what pointer 1 guards. *)
  let on_guarded op :=
    one_edge op (on 0)
      {| rs_chunks := [leaf_chunk 0 0]; rs_releases := [];
         rs_guarded := [{| gd_ptr := 1; gd_prov := leaf_prov 1 2; gd_chunks := [leaf_chunk 2 5]; gd_releases := [];
                           gd_extents := [] |}];
         rs_provs := [leaf_prov 0 0]; rs_extents := []; rs_null := []; rs_stored := [] |} in
  let stores p v := on_live (OStore 0 0 p v) in
  let opens r v := one_edge (OReadStored 1 0 0 r v) (on 0) (at_leaf (sure ++ [closed 2 5 SNull])) in
  (* Storage opened at version 3, in a function that also has the node t. *)
  let opens_beside t := trying (blank 0) [] [{| tr_input := unreached (at_leaf sure); tr_op := OReadStored 1 0 0 1 3;
                                                tr_hint := on 0; tr_kinds := [ENormal] |}; t] in
  let opened_at_new := by_test "storage opened at a new version" in
  (* op gives variable 0 a value and saves its old one in variable 1, an
     integer, or a byte. *)
  let saves op h R :=
    let in_types tys := probe (of_types tys) [] (unreached R) op h [ENormal] in
    by_test "an old value saved in a variable of its type" (in_types [zint; zint; zint])
      (in_types [zint; byte; zint]) in
  [saves (OAssign 0 five 1) plain empty_state;
   saves (ORead 0 1 0 1 0) (on 0) live;
   value (assigns 0 small empty_state);
   value (assigns 0 nowhere empty_state);
   value (assigns 0 (Call 0 [small]) empty_state);
   value (assigns 0 (Call 1 [five]) empty_state);
   by_test "a variable naming a stored leaf's contents not assigned" (assigns 0 five named_leaf)
     (assigns 2 five named_leaf);
   by_test "a condition in scope" (branches 2) (branches 3);
   by_test "a requirement in scope" (needs 2) (needs 3);
   by_test "a pointer tested the function's" (tests 3) (tests 4);
   by_test "a region acquired the function's" (acquires 3 one 1) (acquires 4 one 1);
   by_test "an acquisition of a stride" (acquires 1 one 1) (acquires 1 one 0);
   by_test "an extent in scope" (acquires 1 (Var 2) 1) (acquires 1 nowhere 1);
   form (acquired Automatic ScopeEnd "" false [ENormal]) (acquired Automatic DeleteScalar "" false [ENormal]);
   form (acquired Automatic ScopeEnd "" false [ENormal]) (acquired Automatic ScopeEnd "" true [ENormal]);
   form (acquired Temporary ScopeEnd "" false [ENormal]) (acquired Temporary ScopeEnd "give" false [ENormal]);
   form (acquired Automatic ScopeEnd "" false [ENormal]) (acquired Static ScopeEnd "" false [ENormal]);
   form (acquired Automatic ScopeEnd "" false [ENormal]) (acquired ThreadLocal ScopeEnd "" false [ENormal]);
   form (acquired Automatic ScopeEnd "" false [ENormal]) (acquired Caller ScopeEnd "" false [ENormal]);
   form (acquired Dynamic DeleteScalar "" false both_ways) (acquired Dynamic ScopeEnd "" false both_ways);
   form (acquired Dynamic DeleteScalar "" false both_ways) (acquired Dynamic Unspecified "" false both_ways);
   form (acquired Dynamic DeleteScalar "" false both_ways) (acquired Dynamic DeleteScalar "give" false both_ways);
   form (acquired Dynamic Custom "give" false both_ways) (acquired Dynamic Custom "" false both_ways);
   form (acquired Dynamic Free "" true both_ways) (acquired Dynamic Free "" false both_ways);
   by_test "objects begun of a stride" (begins 1 Initialized 3) (begins 0 Initialized 3);
   by_test "objects begun in a live state" (begins 1 Indeterminate 3) (begins 1 Absent 3);
   by_test "objects begun at a new version" (begins 1 Initialized 3) (begins 1 Initialized 9);
   by_test "objects begun at a new version" (begins 1 Initialized 3) (begins 1 Initialized 5);
   by_test "a read at the version held" (on_live (ORead 0 1 0 1 0)) (on_live (ORead 0 1 0 1 5));
   by_test "a read at the version held" (on_live (OReadPointer 1 0 0)) (on_live (OReadPointer 1 0 5));
   by_test "a write at a new version" (on_live (OWrite 0 1 3)) (on_live (OWrite 0 1 9));
   by_test "a write at a new version" (on_live (OWrite 0 1 3)) (on_live (OWrite 0 1 5));
   by_test "a write at a new version" (on_guarded (OWrite 0 1 3)) (on_guarded (OWrite 0 1 5));
   by_test "objects ended at a new version" (on_live (OEnd 0 1 3)) (on_live (OEnd 0 1 9));
   by_test "objects ended at a new version" (on_live (OEnd 0 1 3)) (on_live (OEnd 0 1 5));
   by_test "a pointer laundered of a stride" (on_live (OLaunder 1 0 1 1)) (on_live (OLaunder 1 0 1 0));
   by_test "an index in scope" (on_live (OOffset 1 0 (Var 2))) (on_live (OOffset 1 0 nowhere));
   by_test "a member of a stride" (on_live (OMember 1 0 0 1 1)) (on_live (OMember 1 0 0 1 0));
   by_test "a pointer copied the function's" (one_edge (OCopy 1 3) plain empty_state)
     (one_edge (OCopy 1 4) plain empty_state);
   by_test "a pointer stored the function's" (stores 3 3) (stores 4 3);
   by_test "a store at a new version" (stores 1 3) (stores 1 9);
   by_test "a store at a new version" (stores 1 3) (stores 1 5);
   by_test "a region storage opens in the function's" (opens 3 3) (opens 4 3);
   opened_at_new (opens 1 3) (opens 1 9);
   opened_at_new (opens 1 3) (opens 1 5);
   opened_at_new (opens_beside (establishing 4)) (opens_beside (establishing 3));
   opened_at_new (opens_beside (doing Absent (OBegin 1 0 1 1 Initialized 4)))
     (opens_beside (doing Absent (OBegin 1 0 1 1 Initialized 3)));
   opened_at_new (opens_beside (doing Initialized (OEnd 0 1 4))) (opens_beside (doing Initialized (OEnd 0 1 3)));
   opened_at_new (opens_beside (doing Initialized (OStore 0 0 1 4)))
     (opens_beside (doing Initialized (OStore 0 0 1 3)))].

(* ------------------------------------------------------------------------ *)
(* Calls.                                                                    *)

Definition call_pairs : list pair :=
  let calls_by ks sm args ptrs rs i R :=
    probe (blank 0) [sm] (unreached R) (OCall 0 args ptrs rs (map (fun _ => 1) rs) []) (with_instantiation i plain)
      ks in
  let calls_with := calls_by [ENormal] in
  let no_leaf := library [zint] [zint] empty_state [] [] [] 1 nothing None in
  let typed_call a g p r fresh := calls_with no_leaf [a] [p] [] (instance [r] [fresh] [] [g]) empty_state in
  let fine := typed_call five five 3 3 2 in
  let two_arguments a := calls_with (library [zint; zint] [] empty_state [] [] [] 0 nothing None) [five; a] [0] []
                           (instance [0] [] [] []) empty_state in
  (* A callee given the leaf of its region at version 0, which it leaves as
     normal and thrown say; the caller holds the chunks cs. *)
  let given_leaf ks normal thrown vs cs :=
    calls_by ks (library [] [] (held [leaf_chunk 0 0] []) [] [] [] 0 normal thrown) [] [0] [] (instance [0] [] vs [])
      (held cs []) in
  let at_version v := leaving (held [leaf_chunk 0 v] []) [] in
  let taking := given_leaf [ENormal] nothing None in
  let keeping := given_leaf [ENormal] (at_version 0) None in
  let writing := given_leaf [ENormal] (at_version 1) None in
  let throwing := given_leaf [ENormal; EExceptional] nothing (Some (at_version 1)) in
  let closing vs := given_leaf [ENormal] (leaving (holding [closed 0 1 SNull] []) []) None vs [leaf_chunk 0 0] in
  let versions := by_test "a version for each the summary names" in
  let new_ones := by_test "what a callee leaves at new versions" in
  let unnamed := by_test "no version a call names of named contents" in
  let gives T := calls_with (library [] [] empty_state [] [] [T] 0 nothing None) [] [0] [0] (instance [0] [] [] [])
                   empty_state in
  let alive cs := calls_with (library [] [] empty_state [] [leaf_fp 0] [] 0 nothing None) [] [0] []
                    (instance [0] [] [] []) (held cs []) in
  let living := by_test "places the callee needs alive held alive" (alive [leaf_chunk 0 0]) in
  (* A call that saves the old value of variable 0 in variable 1. *)
  let saves tys :=
    probe (of_types tys) [library [] [] empty_state [] [] [zint] 0 nothing None] (unreached empty_state)
      (OCall 0 [] [0] [0] [1] []) (with_instantiation (instance [0] [] [] []) plain) [ENormal] in
  [by_test "arguments of their parameters' types" fine (typed_call small five 3 3 2);
   by_test "arguments of their parameters' types" fine (typed_call nowhere five 3 3 2);
   by_test "arguments of their parameters' types" (two_arguments five) (two_arguments small);
   by_test "ghost arguments of their parameters' types" fine (typed_call five small 3 3 2);
   by_test "pointer arguments the function's" fine (typed_call five five 4 3 2);
   by_test "regions the function's" fine (typed_call five five 3 4 2);
   by_test "fresh regions the function's" fine (typed_call five five 3 3 4);
   versions (taking [0] [leaf_chunk 0 0]) (taking [] [leaf_chunk 0 0]);
   versions (writing [0; 1] [leaf_chunk 0 0]) (writing [0] [leaf_chunk 0 0]);
   versions (throwing [0; 1] [leaf_chunk 0 0]) (throwing [0] [leaf_chunk 0 0]);
   new_ones (keeping [0] [leaf_chunk 0 0]) (writing [0; 0] [leaf_chunk 0 0]);
   new_ones (writing [0; 3] [leaf_chunk 0 0; leaf_chunk 1 5]) (writing [0; 5] [leaf_chunk 0 0; leaf_chunk 1 5]);
   new_ones (writing [0; 3] [leaf_chunk 0 0]) (writing [0; 9] [leaf_chunk 0 0]);
   new_ones (throwing [0; 3] [leaf_chunk 0 0]) (throwing [0; 9] [leaf_chunk 0 0]);
   unnamed (taking [0] [leaf_chunk 0 0]) (taking [8] [leaf_chunk 0 8]);
   unnamed (closing [0; 3]) (closing [0; 8]);
   by_test "results of the summary's types" (gives zint) (gives byte);
   by_test "results' old values saved in variables of their types" (saves [zint; zint; zint])
     (saves [zint; byte; zint]);
   living (alive []);
   living (alive [leaf_chunk 1 0]);
   living (alive [chunk_in Absent whole (leaf_chunk 0 0)])].

(* ------------------------------------------------------------------------ *)
(* Returns and unwinds.                                                      *)

(* A function that owes fresh regions and a result, and may throw. *)
Definition leaving_with (fresh : nat) (thrown : option outcome) : function := {|
  fn_contract := {| sm_symbol := "leaving"; sm_implementation := "leaving"; sm_origin := SChecked; sm_logical := [];
                    sm_ghosts := []; sm_pointers := 0; sm_regions := 1; sm_logical_results := [zint];
                    sm_pointer_results := 1; sm_fresh := fresh; sm_pre := empty_state; sm_preconditions := [];
                    sm_live := []; sm_normal := nothing; sm_exceptional := thrown |};
  fn_logical := [zint]; fn_pointers := 4; fn_regions := 4; fn_versions := 1; fn_callees := []; fn_nodes := [];
  fn_contents := [] |}.

Definition exits : list pair :=
  let leaves f op h := probe f [] (unreached empty_state) op h [] in
  let back fresh := with_instantiation (instance [] fresh [] []) plain in
  let returns v p fresh := leaves (leaving_with (List.length fresh) None) (OReturn [v] [p]) (back fresh) in
  let unwinds fresh := leaves (leaving_with (List.length fresh) (Some nothing)) OUnwind (back fresh) in
  let beside st fresh :=
    trying (leaving_with 1 None) []
      [{| tr_input := unreached empty_state; tr_op := OReturn [five] [0]; tr_hint := back [fresh]; tr_kinds := [] |};
       {| tr_input := unreached empty_state; tr_op := OAcquire 1 2 st ScopeEnd "" one 1 false; tr_hint := plain;
          tr_kinds := [ENormal] |}] in
  let itself i := leaves (leaving_with 0 None) (OReturn [five] [0]) (with_instantiation i plain) in
  let alone := by_test "an exit that instantiates its fresh regions alone" (itself (instance [] [] [] [])) in
  let named_regions rs gs :=
    itself {| in_regions := rs; in_generations := gs; in_fresh := []; in_versions := []; in_logical := [] |} in
  let own := "fresh regions given back the function's own" in
  [alone (named_regions [0] []);
   alone (named_regions [] [0]);
   alone (itself (instance [] [] [0] []));
   alone (itself (instance [] [] [] [five]));
   by_test "fresh regions given back once" (returns five 0 [1; 2]) (returns five 0 [1; 1]);
   by_test "fresh regions given back once" (returns five 0 [1; 2; 3]) (returns five 0 [1; 2; 1]);
   by_test "fresh regions given back once" (unwinds [1; 2]) (unwinds [2; 2]);
   by_test own (returns five 0 [3]) (returns five 0 [4]);
   by_test own (returns five 0 [1]) (returns five 0 [0]);
   by_test own (unwinds [1]) (unwinds [0]);
   by_test own (beside Automatic 1) (beside Automatic 2);
   by_test own (beside Temporary 1) (beside Temporary 2);
   by_test "results of the contract's types" (returns (Var 0) 0 []) (returns small 0 []);
   by_test "results of the contract's types" (returns (Var 0) 0 []) (returns (Var 1) 0 []);
   by_test "pointer results the function's" (returns five 3 []) (returns five 4 []);
   by_test "an unreachable unwind that instantiates nothing" (leaves (leaving_with 0 None) OUnwind plain)
     (leaves (leaving_with 0 None) OUnwind (back []))].

(* ------------------------------------------------------------------------ *)
(* Ghost steps.                                                              *)

Definition ghosts : list pair :=
  let two := integer 2%Z in
  let low v := over 0 zero one whole v in
  let high v := over 0 one two whole v in
  let splits m := steps [GSplitRange 0 m; GDropChunk 0; GDropChunk 0] [low 0] in
  let joins v cs := steps [GJoinRange 0 1 v] cs in
  let then_joins v := steps [GDropChunk 0; GJoinRange 0 1 v] [leaf_chunk 1 5; low 1; high 1] in
  let joined := by_test "a join of two versions at a new version" (joins 3 [low 1; high 2]) in
  let beside v gs cs := steps_in (blank 0) [establishing v] gs cs in
  let shares v w := steps [GJoinPerm 0 1] [over 0 zero one half v; over 0 zero one half w] in
  let revises v := steps [GRevise 0 v] [low 0] in
  let unnamed := by_test "a chunk revised to a version no operation establishes" in
  let names tys := {| fn_contract := fn_contract (blank 0); fn_logical := tys; fn_pointers := 4; fn_regions := 4;
                      fn_versions := 9; fn_callees := []; fn_nodes := []; fn_contents := [(8, 2); (7, 1)] |} in
  let renames tys ts cs := steps_in (names tys) ts [GRevise 0 8] cs in
  let renamed := by_test "a chunk revised to named contents" (renames [zint; zint; zint] [] [low 7]) in
  [by_test "a split in scope" (splits (Var 2)) (splits nowhere);
   by_test "a join of one version at that version" (joins 1 [low 1; high 1]) (joins 3 [low 1; high 1]);
   by_test "a join of one version at that version" (then_joins 1) (then_joins 3);
   joined (joins 9 [low 1; high 2]);
   joined (joins 1 [low 1; high 2]);
   by_test "a join of two versions at a new version" (beside 4 [GJoinRange 0 1 3] [low 1; high 2])
     (beside 3 [GJoinRange 0 1 3] [low 1; high 2]);
   by_test "shares of one version joined" (shares 1 1) (shares 1 2);
   unnamed (revises 3) (revises 9);
   unnamed (beside 4 [GRevise 0 3] [low 0]) (beside 3 [GRevise 0 3] [low 0]);
   renamed (renames [zint; byte; zint] [] [low 7]);
   renamed (renames [zint; zint; zint] [] [low 7; leaf_chunk 1 8]);
   by_test "a chunk revised to named contents" (renames [zint; zint; zint] [establishing 4] [low 7])
     (renames [zint; zint; zint] [establishing 8] [low 7])].

(* ------------------------------------------------------------------------ *)
(* All of them.                                                              *)

Definition scope_pairs : list pair :=
  states ++ summaries ++ naming ++ functions ++ contexts ++ nodes ++ operations ++ call_pairs ++ exits ++ ghosts.

Theorem scope_pairs_undecided : undecided signatures by_false scope_pairs = [].
Proof. vm_compute. reflexivity. Qed.

(* Each is as it says: the procedure accepts the first program, the core the
   second too, which the test named and no other refuses. *)
Theorem scope_pairs_decided : forall x, In x scope_pairs ->
  check_program signatures by_false (pr_accepted x) = true /\ check_core by_false (pr_refused x) = true /\
  failing (scope_tests signatures (pr_refused x)) = [pr_asks x].
Proof.
  intros x Hx.
  destruct (undecided_none signatures by_false scope_pairs scope_pairs_undecided x Hx) as (A & _ & C & F).
  assert (N : forallb (fun y => pr_core y && match pr_fails y with [w] => String.eqb w (pr_asks y) | _ => false end)
                scope_pairs = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in N. specialize (N x Hx). apply andb_true_iff in N as [N1 N2].
  split; [exact A|]. split; [rewrite C; exact N1|]. rewrite F.
  destruct (pr_fails x) as [|w [|w' ws]]; try discriminate N2. apply String.eqb_eq in N2. rewrite N2. reflexivity.
Qed.

(* No test asked of any of these programs is without a program that it alone
   refuses. *)
Definition asked (P : program) : list string := map fst (scope_tests signatures P).

Theorem every_test_alone : forall x w, In x scope_pairs -> In w (asked (pr_accepted x) ++ asked (pr_refused x)) ->
  In w (map pr_asks scope_pairs).
Proof.
  assert (H : forallb (fun x => forallb (fun w => existsb (String.eqb w) (map pr_asks scope_pairs))
                                  (asked (pr_accepted x) ++ asked (pr_refused x))) scope_pairs = true)
    by (vm_compute; reflexivity).
  intros x w Hx Hw. rewrite forallb_forall in H. specialize (H x Hx). cbv beta in H.
  rewrite forallb_forall in H. specialize (H w Hw). apply existsb_exists in H as (w' & Hw' & E).
  apply String.eqb_eq in E. subst w'. exact Hw'.
Qed.
