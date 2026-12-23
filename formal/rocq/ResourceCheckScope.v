(* What the C++ resource checker refuses besides what the soundness of its
   verdict needs (docs/SPEC.md MEM-008, MEM-012, MEM-015, MEM-017 to MEM-021,
   MEM-062, MEM-070, MEM-071; resource/src/check_*.cpp): that every variable,
   pointer variable, region and version a certificate names is the function's,
   that states are well formed, that terms have the types they are used at,
   that what a rule, a call or a step binds afresh is new, that the edges of a
   node are exactly those its operation leaves by, and that no two summaries
   share an identity.

   ResourceCheckProgram.check_program asks these tests of a certificate next
   to check_core, on which alone the theorems of that module rest: a test here
   can only make the procedure refuse more. They are here so that the procedure
   refuses what the C++ checker refuses. The conclusions from what the kernel's
   evidence gives (ResourceCheckTyped) rest on the tests of types besides: on
   those of a function's parameters, of what an Assign, a Read, a call and a
   return evaluate and write, and of the version a Read names.

   Each test is listed with what it asks, in words (tests), so that a test by
   computation says which one refuses a certificate (failing). Its comment
   names the C++ function it transcribes. Where the procedure already asks
   part of a C++ test, the comment says where; where the rest implies it,
   ResourceCheckImplied proves so.

   Not transcribed: the bounds on sizes, depth, work and machine integers
   (kMaxVariables and its like, a generation past 32 bits), which bound the
   checker and not the calculus; the certificate's binding and digest; the
   comparison of library models with the reviewed catalog (MEM-019, RFC 0031
   MSP-053). *)

From Stdlib Require Import ZArith List Bool String.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing Resource ResourceTerms ResourceModel ResourceValid ResourceStep
  ResourceRename ResourceJudgment ResourceInstance ResourceCall ResourceExit ResourceErasure ResourceProgram
  ResourceStored ResourceStoredRules ResourceCheck ResourceCheckState ResourceCheckStored ResourceCheckCall.

Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* Tests with what they ask.                                                 *)

Definition tests : Type := list (string * bool).

Definition passes (ts : tests) : bool := forallb snd ts.

Definition failing (ts : tests) : list string := map fst (filter (fun t => negb (snd t)) ts).

Lemma passes_failing : forall ts, passes ts = true <-> failing ts = [].
Proof.
  intros ts. unfold passes, failing. induction ts as [|[w b] ts IH]; cbn [forallb filter snd].
  - split; reflexivity.
  - destruct b; cbn [negb andb]; [exact IH|]. split; intros H; discriminate H.
Qed.

Definition ask (what : string) (holds : bool) : tests := [(what, holds)].

Fixpoint distinct_b {A : Type} (eqb : A -> A -> bool) (l : list A) : bool :=
  match l with
  | [] => true
  | x :: rest => negb (existsb (eqb x) rest) && distinct_b eqb rest
  end.

(* Whether p holds of the items of two lists in turn, and they are as long. *)
Fixpoint both {A B : Type} (p : A -> B -> bool) (xs : list A) (ys : list B) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => p x y && both p xs' ys'
  | _, _ => false
  end.

(* Whether the list starts with the items of the first. *)
Fixpoint starts_with (xs ys : list ty) : bool :=
  match xs, ys with
  | [], _ => true
  | x :: xs', y :: ys' => ty_eqb x y && starts_with xs' ys'
  | _ :: _, [] => false
  end.

(* ------------------------------------------------------------------------ *)
(* Scopes (check_terms.cpp in_scope; check_state.cpp state_in_scope).        *)

(* The variables of each sort a state may name (Scope). *)
Record scope : Type := { sc_logical : nat; sc_pointers : nat; sc_regions : nat }.

Fixpoint term_in_scope (n : nat) (t : term) : bool :=
  match t with
  | Var i => i <? n
  | Lit _ _ _ | FLit _ _ => true
  | Call _ ts | Prim _ _ _ ts | FPrim _ _ ts => forallb (term_in_scope n) ts
  | Proj _ _ u => term_in_scope n u
  | Elem _ u x => term_in_scope n u && term_in_scope n x
  end.

Fixpoint prop_in_scope (n : nat) (P : prop) : bool :=
  match P with
  | PEq _ a b => term_in_scope n a && term_in_scope n b
  | PAll _ Q | PEx _ Q => prop_in_scope (S n) Q
  | PImp A B | PAnd A B | POr A B => prop_in_scope n A && prop_in_scope n B
  | PFalse => true
  end.

Definition footprint_in_scope (sc : scope) (f : footprint) : bool :=
  (fp_region f <? sc_regions sc) && term_in_scope (sc_logical sc) (fp_lo f) && term_in_scope (sc_logical sc) (fp_hi f).

(* chunk_in_scope: with a permission in lowest terms. *)
Definition chunk_in_scope (sc : scope) (c : chunk) : bool :=
  footprint_in_scope sc (ch_fp c) && frac_canonical (ch_perm c).

(* A deallocator named exactly for a custom release. *)
Definition dealloc_wf (f : rform) (d : string) : bool := Bool.eqb (rform_eqb f Custom) (negb (String.eqb d "")).

Definition release_in_scope (sc : scope) (t : release) : bool :=
  (rl_region t <? sc_regions sc) && dealloc_wf (rl_form t) (rl_dealloc t).

Definition prov_in_scope (sc : scope) (f : provenance) : bool :=
  (pv_ptr f <? sc_pointers sc) && (pv_region f <? sc_regions sc) && (1 <=? pv_stride f) &&
  term_in_scope (sc_logical sc) (pv_off f) && term_in_scope (sc_logical sc) (pv_lo f) &&
  term_in_scope (sc_logical sc) (pv_hi f).

Definition extent_in_scope (sc : scope) (x : extent) : bool :=
  (ex_region x <? sc_regions sc) && term_in_scope (sc_logical sc) (ex_leaves x).

Definition guarded_in_scope (sc : scope) (g : guarded) : bool :=
  (gd_ptr g <? sc_pointers sc) && Nat.eqb (pv_ptr (gd_prov g)) (gd_ptr g) && prov_in_scope sc (gd_prov g) &&
  forallb (chunk_in_scope sc) (gd_chunks g) && forallb (release_in_scope sc) (gd_releases g) &&
  forallb (extent_in_scope sc) (gd_extents g).

(* stored_in_scope: one leaf held whole and initialized; open with a pointer
   variable, of no nullness of its own and owning nothing, or closed with what
   it owns. *)
Definition stored_in_scope (sc : scope) (s : stored) : bool :=
  chunk_in_scope sc (sd_holder s) && is_whole (ch_perm (sd_holder s)) && is_initialized (ch_state (sd_holder s)) &&
  match sd_opened s, sd_owns s with
  | Some q, None => (q <? sc_pointers sc) && nullness_eqb (sd_nullness s) SNull
  | None, Some o => ownership_wf o
  | _, _ => false
  end.

Definition state_tests (sc : scope) (R : rstate) : tests :=
  [("chunks in scope"%string, forallb (chunk_in_scope sc) (rs_chunks R));
   ("authorities in scope"%string, forallb (release_in_scope sc) (rs_releases R));
   ("guarded resources in scope"%string, forallb (guarded_in_scope sc) (rs_guarded R));
   ("provenances in scope"%string, forallb (prov_in_scope sc) (rs_provs R));
   ("extents in scope"%string, forallb (extent_in_scope sc) (rs_extents R));
   ("null pointers in scope"%string, forallb (fun p => p <? sc_pointers sc) (rs_null R));
   ("stored leaves in scope"%string, forallb (stored_in_scope sc) (rs_stored R))].

(* ------------------------------------------------------------------------ *)
(* Versions and regions a state holds.                                       *)

(* Every chunk a state holds, those of its guarded resources and the holders
   of its stored leaves included. *)
Definition all_chunks (R : rstate) : list chunk := held_chunks R ++ map sd_holder (rs_stored R).

Definition holds_version (R : rstate) (v : version) : bool :=
  existsb (fun c => Nat.eqb (ch_version c) v) (all_chunks R).

(* fresh_version: the function's, and held by nothing. *)
Definition fresh_version (f : function) (R : rstate) (v : version) : bool :=
  (v <? fn_versions f) && negb (holds_version R v).

(* The versions a Write, a Begin, an End or a Store establishes, and the
   regions an Acquire of automatic or temporary storage names (facts_of). *)
Definition establishes (op : operation) : list version :=
  match op with
  | OWrite _ _ v | OBegin _ _ _ _ _ v | OEnd _ _ v | OStore _ _ _ v => [v]
  | _ => []
  end.

Definition established (f : function) (v : version) : bool :=
  existsb (fun nd => existsb (Nat.eqb v) (establishes (n_op nd))) (fn_nodes f).

Definition automatic_regions (f : function) : list region :=
  flat_map (fun nd => match n_op nd with
                      | OAcquire _ r Automatic _ _ _ _ _ | OAcquire _ r Temporary _ _ _ _ _ => [r]
                      | _ => []
                      end) (fn_nodes f).

(* join_version: a version a ghost step may give joined contents. That no
   variable names it is check_ghost's to ask at a join; a revision to a
   version that one names is another case. *)
Definition join_version (f : function) (v : version) : bool := (v <? fn_versions f) && negb (established f v).

(* ------------------------------------------------------------------------ *)
(* Types (check_rules.cpp type_of; check_call.cpp typed): the kernel's typing *)
(* (Typing.type_of), over the signatures sig of the definitions the evidence *)
(* is about. A term over a variable the function does not have has no type   *)
(* (ResourceCheckImplied.typed_in_scope).                                    *)

Definition typed (sig : nat -> option (list ty * ty)) (tys : list ty) (t : term) (T : ty) : bool :=
  teq (type_of sig tys t) T.

(* Whether the variable y an old value is saved in is of the type of the
   variable x it saves (check_rules.cpp renames; check_call.cpp results;
   MEM-020). A closure speaks only of the values of its variables' types: a
   byte's 5 saved in a boolean is none of them, and a closure over that
   boolean proves false where an execution arrives. A variable the function
   does not have is asked about by node_tests. *)
Definition same_type (tys : list ty) (x y : lvar) : bool :=
  match nth_error tys x, nth_error tys y with
  | Some T, Some U => ty_eqb T U
  | _, _ => true
  end.

(* ------------------------------------------------------------------------ *)
(* Summaries (check_summary.cpp summary_well_formed).                        *)

(* tokens_well_formed: no automatic object's authority, and an outcome gives
   back an authority of unspecified form only where the precondition requires
   one of the region, so that a call can give its form back. The region is
   then the summary's, as the precondition's are. *)
Definition token_wf (sm : summary) (outcome : bool) (t : release) : bool :=
  negb (rform_eqb (rl_form t) ScopeEnd) &&
  (negb outcome || negb (rform_eqb (rl_form t) Unspecified) ||
   mem_b release_eqb {| rl_region := rl_region t; rl_form := Unspecified; rl_dealloc := ""; rl_owned := false |}
     (rs_releases (sm_pre sm))).

Definition tokens_wf (sm : summary) (outcome : bool) (R : rstate) : bool :=
  forallb (token_wf sm outcome) (rs_releases R ++ flat_map gd_releases (rs_guarded R)).

(* A state of the summary; outcome says whether it is one of its outcomes. *)
Definition summary_state_tests (sm : summary) (sc : scope) (outcome : bool) (R : rstate) : tests :=
  state_tests sc R ++
  [("a summary's stored leaves closed"%string, closed_leaves_b R);
   ("a summary's authorities given back in their forms"%string, tokens_wf sm outcome R)].

Definition summary_tests (sm : summary) : tests :=
  let n := sm_params sm in
  let k := sm_regions sm + sm_fresh sm in
  ask "a summary's identity" (negb (String.eqb (sm_symbol sm) "") && negb (String.eqb (sm_implementation sm) "")) ++
  summary_state_tests sm {| sc_logical := n; sc_pointers := sm_pointers sm; sc_regions := sm_regions sm |} false
    (sm_pre sm) ++
  [("a summary's preconditions in scope"%string, forallb (prop_in_scope n) (sm_preconditions sm));
   ("a summary's live places in scope"%string,
      forallb (footprint_in_scope
                 {| sc_logical := n; sc_pointers := 0; sc_regions := sm_regions sm |}) (sm_live sm))] ++
  summary_state_tests sm
    {| sc_logical := n + List.length (sm_logical_results sm);
       sc_pointers := sm_pointers sm + sm_pointer_results sm; sc_regions := k |} true (oc_state (sm_normal sm)) ++
  ask "a summary's facts in scope"
    (forallb (prop_in_scope (n + List.length (sm_logical_results sm))) (oc_facts (sm_normal sm))) ++
  match sm_exceptional sm with
  | Some oc =>
      summary_state_tests sm {| sc_logical := n; sc_pointers := sm_pointers sm; sc_regions := k |} true (oc_state oc) ++
      ask "a summary's exceptional facts in scope" (forallb (prop_in_scope n) (oc_facts oc))
  | None => []
  end.

(* index_summaries: a function's contract is checked by its certificate, an
   import claims no such thing, and one identity names one summary, so that
   the summary a callee resolves to is the only one it could. *)
Definition checked_origin (sm : summary) : bool := match sm_origin sm with SChecked => true | _ => false end.

Definition identity (sm : summary) : string * string := (sm_symbol sm, sm_implementation sm).

Definition same_identity (a b : string * string) : bool := String.eqb (fst a) (fst b) && String.eqb (snd a) (snd b).

Definition index_tests (P : program) : tests :=
  [("contracts checked by their certificates"%string,
      forallb (fun fc => checked_origin (contract_of fc)) (pg_functions P));
   ("imports not claimed checked"%string, forallb (fun sm => negb (checked_origin sm)) (pg_imports P));
   ("one summary of an identity"%string,
      distinct_b same_identity (map (fun fc => identity (contract_of fc)) (pg_functions P) ++
                                map identity (pg_imports P)))].

(* ------------------------------------------------------------------------ *)
(* A function (check_rules.cpp facts_of; check_contents.cpp name_contents).  *)

Definition unnamed_state (f : function) (R : rstate) : bool :=
  forallb (fun c => unversioned (fn_contents f) (ch_version c)) (all_chunks R).

(* The names of contents are the function's variables above its parameters
   (ResourceCheckProgram.check_function), each of one version. *)
Definition contents_tests (f : function) : tests :=
  [("named versions and their variables the function's"%string,
      forallb (fun e => (fst e <? fn_versions f) && (snd e <? List.length (fn_logical f))) (fn_contents f));
   ("one variable for a version and one version for a variable"%string,
      distinct_b Nat.eqb (map fst (fn_contents f)) && distinct_b Nat.eqb (map snd (fn_contents f)));
   ("a contract states no named contents"%string,
      unnamed_state f (sm_pre (fn_contract f)) && unnamed_state f (oc_state (sm_normal (fn_contract f))) &&
      match sm_exceptional (fn_contract f) with Some oc => unnamed_state f (oc_state oc) | None => true end)].

Definition function_tests (f : function) : tests :=
  let sm := fn_contract f in
  summary_tests sm ++
  [("the parameters the function's first variables"%string, starts_with (sm_logical sm ++ sm_ghosts sm) (fn_logical f));
   ("the pointer parameters the function's"%string, sm_pointers sm <=? fn_pointers f);
   ("the contract's regions the function's"%string, sm_regions sm <=? fn_regions f)] ++
  contents_tests f.

(* ------------------------------------------------------------------------ *)
(* A node (check_rules.cpp derive, Rule::apply; check_stored.cpp).           *)

Definition takes_chunk (op : operation) : bool :=
  match op with
  | OBegin _ _ _ _ _ _ | ORead _ _ _ _ _ | OReadPointer _ _ _ | OWrite _ _ _ | OEnd _ _ _ | ORelease _ _ _
  | OLaunder _ _ _ _ | OOffset _ _ _ | OMember _ _ _ _ _ | OStore _ _ _ _ | OReadStored _ _ _ _ _ => true
  | _ => false
  end.

Definition instantiates (op : operation) : bool :=
  match op with OCall _ _ _ _ _ _ | OReturn _ _ | OUnwind => true | _ => false end.

(* acquire_form: automatic storage is released by its scope's end alone,
   dynamic storage by a form that names a deallocation function; no other
   storage is acquired by an operation. *)
Definition acquire_form (st : storage) (fm : rform) (d : string) (maybe_null : bool) : bool :=
  match st with
  | Automatic | Temporary => rform_eqb fm ScopeEnd && negb maybe_null && String.eqb d ""
  | Dynamic => dynamic_form fm && dealloc_wf fm d && (negb (rform_eqb fm Free) || maybe_null)
  | Static | ThreadLocal | Caller => false
  end.

(* The version of the chunk the certificate names is the one read. *)
Definition reads_version (R : rstate) (kc : option nat) (v : version) : bool :=
  match kc with
  | Some k => match nth_error (rs_chunks R) k with Some c => Nat.eqb (ch_version c) v | None => false end
  | None => false
  end.

(* What each operation asks besides its rule. That a variable written is no
   parameter, that a term evaluated mentions no ghost and that a region bound
   is above the contract's are ResourceCheckProgram.check_node_full's and
   check_node's; that a Begin, a Write or a Read is of a leaf at least, that a
   saved variable or a region is mentioned nowhere and that what names contents
   is written once are the rule's (ResourceCheck.check_rule and
   ResourceCheckStored.stored_apart_b). *)
Definition op_tests (sig : nat -> option (list ty * ty)) (f : function) (np : node_proof) (op : operation) : tests :=
  let n := List.length (fn_logical f) in
  let R := ns_resources (np_input np) in
  match op with
  | OAssign t v s =>
      [("a value of its target's type"%string,
          match nth_error (fn_logical f) t with Some T => typed sig (fn_logical f) v T | None => false end);
       ("an old value saved in a variable of its type"%string, same_type (fn_logical f) t s);
       ("a variable naming a stored leaf's contents not assigned"%string,
          forallb (fun s => match contents_of (fn_contents f) (ch_version (sd_holder s)) with
                            | Some y => negb (Nat.eqb y t)
                            | None => true
                            end) (rs_stored R))]
  | OBranch c => ask "a condition in scope" (prop_in_scope n c)
  | ORequire P => ask "a requirement in scope" (prop_in_scope n P)
  | OTestNull p => ask "a pointer tested the function's" (p <? fn_pointers f)
  | OAcquire _ r st fm d leaves s mn =>
      [("a region acquired the function's"%string, r <? fn_regions f);
       ("an acquisition of a stride"%string, 1 <=? s);
       ("an extent in scope"%string, term_in_scope n leaves);
       ("an acquisition with a release of its storage"%string, acquire_form st fm d mn)]
  | OBegin _ _ _ s est v =>
      [("objects begun of a stride"%string, 1 <=? s);
       ("objects begun in a live state"%string, not_absent est);
       ("objects begun at a new version"%string, fresh_version f R v)]
  | ORead t s _ _ v =>
      [("a read at the version held"%string, reads_version R (np_chunk np) v);
       ("an old value saved in a variable of its type"%string, same_type (fn_logical f) t s)]
  | OReadPointer _ _ v => ask "a read at the version held" (reads_version R (np_chunk np) v)
  | OWrite _ _ v => ask "a write at a new version" (fresh_version f R v)
  | OEnd _ _ v => ask "objects ended at a new version" (fresh_version f R v)
  | OLaunder _ _ _ s => ask "a pointer laundered of a stride" (1 <=? s)
  | OOffset _ _ i => ask "an index in scope" (term_in_scope n i)
  | OMember _ _ _ _ s => ask "a member of a stride" (1 <=? s)
  | OCopy _ src => ask "a pointer copied the function's" (src <? fn_pointers f)
  | OStore _ _ src v =>
      [("a pointer stored the function's"%string, src <? fn_pointers f);
       ("a store at a new version"%string, fresh_version f R v)]
  | OReadStored _ _ _ r v =>
      if opens_storage R (np_chunk np) then
        [("a region storage opens in the function's"%string, r <? fn_regions f);
         ("storage opened at a new version"%string, fresh_version f R v && negb (established f v))]
      else []
  | OAssume _ _ | ONull _ | ORelease _ _ _ | OCall _ _ _ _ _ _ | OReturn _ _ | OUnwind | OTerminate => []
  end.

Definition node_tests (sig : nat -> option (list ty * ty)) (f : function) (np : node_proof) (op : operation) : tests :=
  let n := List.length (fn_logical f) in
  state_tests {| sc_logical := n; sc_pointers := fn_pointers f; sc_regions := fn_regions f |}
    (ns_resources (np_input np)) ++
  [("a context in scope"%string, forallb (prop_in_scope n) (ns_context (np_input np)));
   ("a chunk named where the rule takes one"%string, Bool.eqb (is_some (np_chunk np)) (takes_chunk op));
   ("an instantiation where a summary is used"%string, negb (is_some (np_instantiation np)) || instantiates op);
   ("variables written the function's"%string, forallb (fun x => x <? n) (op_writes op));
   ("pointers written the function's"%string, forallb (fun p => p <? fn_pointers f) (op_pwrites op))] ++
  op_tests sig f np op.

(* ------------------------------------------------------------------------ *)
(* Calls (check_call.cpp shape, places, results, live).                      *)

(* The greatest version a summary names, plus one (versions_named). *)
Definition versions_named (sm : summary) : nat :=
  let next cs := fold_right (fun c m => Nat.max (S (ch_version c)) m) 0 cs in
  Nat.max (next (all_chunks (sm_pre sm)))
    (Nat.max (next (all_chunks (oc_state (sm_normal sm))))
             match sm_exceptional sm with Some oc => next (all_chunks (oc_state oc)) | None => 0 end).

(* The versions of what a summary requires, and of what its outcomes leave. *)
Definition required_versions (sm : summary) : list version := map ch_version (all_chunks (sm_pre sm)).

Definition left_versions (sm : summary) : list version :=
  map ch_version (all_chunks (oc_state (sm_normal sm)) ++
                  match sm_exceptional sm with Some oc => all_chunks (oc_state oc) | None => [] end).

(* The lengths of the lists, the distinctness of what the call writes and
   binds, the hand-over and what the frame may not mention are
   ResourceCheckCall.check_call's. The C++ also asks that a variable an old
   value is saved in, and a fresh region, are mentioned nowhere in the
   caller's state. What the call hands over mentions only what its arguments
   do, in the regions it is instantiated with, so check_call's refusals leave
   nothing to ask (ResourceCheckImplied.saved_mentioned_nowhere,
   fresh_mentioned_nowhere). *)
Definition call_tests (sig : nat -> option (list ty * ty)) (f : function) (sm : summary) (R : rstate)
    (ins : instantiation) (args : list term) (ptrs : list pvar) (rs svs : list lvar) : tests :=
  let tys := fn_logical f in
  let vm := in_versions ins in
  let rm := combine (in_regions ins) (in_generations ins) in
  [("arguments of their parameters' types"%string, both (typed sig tys) args (sm_logical sm));
   ("ghost arguments of their parameters' types"%string, both (typed sig tys) (in_logical ins) (sm_ghosts sm));
   ("pointer arguments the function's"%string, forallb (fun p => p <? fn_pointers f) ptrs);
   ("regions the function's"%string, forallb (fun r => r <? fn_regions f) (in_regions ins));
   ("fresh regions the function's"%string, forallb (fun r => r <? fn_regions f) (in_fresh ins));
   ("a version for each the summary names"%string, versions_named sm <=? List.length vm);
   ("what a callee leaves at new versions"%string,
      forallb (fun v => existsb (Nat.eqb v) (required_versions sm) || fresh_version f R (vmap_version vm v))
              (left_versions sm));
   ("no version a call names of named contents"%string,
      forallb (fun v => unversioned (fn_contents f) (vmap_version vm v)) (required_versions sm ++ left_versions sm));
   ("results of the summary's types"%string, both (fun r T => teq (nth_error tys r) T) rs (sm_logical_results sm));
   ("results' old values saved in variables of their types"%string,
      forallb (fun x => same_type tys (fst x) (snd x)) (combine rs svs));
   ("places the callee needs alive held alive"%string,
      forallb (fun fp => existsb (fun c => fp_eqb (ch_fp c) (inst_fp (args ++ in_logical ins) rm fp) &&
                                           not_absent (ch_state c)) (rs_chunks R)) (sm_live sm))].

(* ------------------------------------------------------------------------ *)
(* Returns and unwinds (check_call.cpp derive_exit).                         *)

Definition is_nil {A : Type} (l : list A) : bool := match l with [] => true | _ :: _ => false end.

(* The instantiation of an exit names its fresh regions and nothing else. *)
Definition only_fresh (inst : option instantiation) : bool :=
  match inst with
  | Some ins => is_nil (in_regions ins) && is_nil (in_generations ins) && is_nil (in_versions ins) &&
                is_nil (in_logical ins)
  | None => true
  end.

(* The C++ also asks that the state left holds no automatic storage: it holds
   what the contract's outcome does, in the contract's regions, which no
   Acquire names (ResourceCheckProgram.check_node), and in the fresh ones, so
   nothing is left to ask (ResourceCheckImplied.no_automatic_left). *)
Definition exit_tests (f : function) (np : node_proof) : tests :=
  let fresh := exit_fresh (np_instantiation np) in
  [("an exit that instantiates its fresh regions alone"%string, only_fresh (np_instantiation np));
   ("fresh regions given back once"%string, distinct_b Nat.eqb fresh);
   ("fresh regions given back the function's own"%string,
      forallb (fun r => (r <? fn_regions f) && (sm_regions (fn_contract f) <=? r) &&
                        negb (existsb (Nat.eqb r) (automatic_regions f))) fresh)].

Definition return_tests (sig : nat -> option (list ty * ty)) (f : function) (np : node_proof) (ts : list term)
    (qs : list pvar) : tests :=
  exit_tests f np ++
  [("results of the contract's types"%string, both (typed sig (fn_logical f)) ts (sm_logical_results (fn_contract f)));
   ("pointer results the function's"%string, forallb (fun q => q <? fn_pointers f) qs)].

(* An unwind the contract has no outcome for must be unreachable, and
   instantiates nothing. *)
Definition unwind_tests (f : function) (np : node_proof) : tests :=
  match sm_exceptional (fn_contract f) with
  | Some _ => exit_tests f np
  | None => ask "an unreachable unwind that instantiates nothing" (is_none (np_instantiation np))
  end.

(* ------------------------------------------------------------------------ *)
(* Ghost steps (check_steps.cpp; check_joins.cpp revised_contents).          *)

Definition step_tests (f : function) (R : rstate) (g : ghost) : tests :=
  match g with
  | GSplitRange _ m => ask "a split in scope" (term_in_scope (List.length (fn_logical f)) m)
  | GJoinRange i j v =>
      match nth_error (rs_chunks R) i, nth_error (rs_chunks R) j with
      | Some c1, Some c2 =>
          if Nat.eqb (ch_version c1) (ch_version c2)
          then ask "a join of one version at that version" (Nat.eqb v (ch_version c1))
          else ask "a join of two versions at a new version" (join_version f v && negb (holds_version R v))
      | _, _ => []
      end
  | GJoinPerm i j =>
      match nth_error (rs_chunks R) i, nth_error (rs_chunks R) j with
      | Some c1, Some c2 => ask "shares of one version joined" (Nat.eqb (ch_version c1) (ch_version c2))
      | _, _ => []
      end
  | GRevise k v =>
      match nth_error (rs_chunks R) k, contents_of (fn_contents f) v with
      | Some _, None => ask "a chunk revised to a version no operation establishes" (join_version f v)
      | Some c, Some xj =>
          (* A version that a variable names is the function's (contents_tests). *)
          ask "a chunk revised to named contents"
            (negb (established f v) && negb (holds_version R v) &&
             match contents_of (fn_contents f) (ch_version c) with
             | Some xa => match nth_error (fn_logical f) xa, nth_error (fn_logical f) xj with
                          | Some Ta, Some Tj => ty_eqb Ta Tj
                          | _, _ => false
                          end
             | None => false
             end)
      | None, _ => []
      end
  | _ => []
  end.

(* The steps of an edge, each asked in the state the ones before it leave. *)
Fixpoint steps_tests (f : function) (R : rstate) (gs : list ghost) : tests :=
  match gs with
  | [] => []
  | g :: rest =>
      step_tests f R g ++
      match check_ghost_s (fn_contents f) (fn_logical f) R g with
      | Some (_, R1) => steps_tests f R1 rest
      | None => []
      end
  end.
