(* Certificates for the tests by computation of the checking procedure
   (ResourceCheckStoredTest, ResourceCheckScopeTest).

   Most of what a certificate states is what the checker derives: a node's
   input is what the first edge to it arrives with. produce computes the
   certificate of a function whose edges go forward from its nodes and from
   what the checker is told (hint): the chunk or the stored leaf a node names,
   a call's instantiation, the ghost steps of an edge, a node's input where it
   is another. Every proposition owed is put to the oracle.

   Nothing rests on this producer. What it makes is put to
   ResourceCheckProgram.check_program, as a certificate from anywhere is.

   The end is what the two files state their tests with: pairs of a program
   that is accepted and one that is refused, and by what. *)

From Stdlib Require Import ZArith List Bool String.
Import ListNotations.
From CppL Require Import Syntax Resource ResourceTerms ResourceValid ResourceJudgment ResourceProgram ResourceCheck
  ResourceCheckState ResourceCheckStored ResourceCheckScope ResourceCheckProgram.

Local Open Scope nat_scope.

Record hint : Type := {
  h_input : option node_state;      (* the node's input, where it is not what arrives *)
  h_bare : bool;                    (* it keeps no fact and no context member of what arrives *)
  h_chunk : option nat;
  h_instantiation : option instantiation;
  h_steps : list (list ghost)       (* of its edges, in order; none past the end of the list *)
}.

Definition plain : hint :=
  {| h_input := None; h_bare := false; h_chunk := None; h_instantiation := None; h_steps := [] |}.

(* A node that names the chunk or the stored leaf k. *)
Definition on (k : nat) : hint :=
  {| h_input := None; h_bare := false; h_chunk := Some k; h_instantiation := None; h_steps := [] |}.

Definition with_instantiation (i : instantiation) (h : hint) : hint :=
  {| h_input := h_input h; h_bare := h_bare h; h_chunk := h_chunk h; h_instantiation := Some i; h_steps := h_steps h |}.

(* What the edges do on their way, in order. *)
Definition stepping (steps : list (list ghost)) (h : hint) : hint :=
  {| h_input := h_input h; h_bare := h_bare h; h_chunk := h_chunk h; h_instantiation := h_instantiation h;
     h_steps := steps |}.

Definition from (s : node_state) (h : hint) : hint :=
  {| h_input := Some s; h_bare := h_bare h; h_chunk := h_chunk h; h_instantiation := h_instantiation h;
     h_steps := h_steps h |}.

Definition bare : hint :=
  {| h_input := None; h_bare := true; h_chunk := None; h_instantiation := None; h_steps := [] |}.

(* ------------------------------------------------------------------------ *)
(* The producer.                                                             *)

(* The functions without their proofs: what a call is derived against. *)
Definition stub (f : function) : function_certificate := {| fc_program := f; fc_nodes := []; fc_edges := [] |}.

Definition stubs (fs : list function) (imports : list summary) : program :=
  {| pg_functions := map stub fs; pg_imports := imports |}.

Definition by_oracle (Ps : list prop) : list discharge := map (fun _ => FromEvidence 0) Ps.

Fixpoint numbered {A : Type} (n : nat) (l : list A) : list (nat * A) :=
  match l with [] => [] | x :: rest => (n, x) :: numbered (S n) rest end.

(* What is linear of a state. *)
Definition linear_part (s : node_state) : node_state :=
  let R := ns_resources s in
  nstate [] {| rs_chunks := rs_chunks R; rs_releases := rs_releases R; rs_guarded := rs_guarded R; rs_provs := [];
               rs_extents := []; rs_null := []; rs_stored := rs_stored R |}.

Definition input_of (reached : list (nat * node_state)) (n : nat) (h : hint) : node_state :=
  match h_input h, find (fun x => Nat.eqb (fst x) n) reached with
  | Some s, _ => s
  | None, Some (_, s) => if h_bare h then linear_part s else s
  | None, None => nstate [] empty_state
  end.

(* A node's proof from its input, with its outcomes. *)
Definition prove_node (P : program) (f : function) (nd : node) (s : node_state) (h : hint)
    : node_proof * list (edge_kind * node_state) :=
  let np ds := {| np_input := s; np_discharges := ds; np_chunk := h_chunk h; np_instantiation := h_instantiation h |} in
  match check_node P (stub f) (n_op nd) (np []) with
  | Some (ow, outs) => (np (by_oracle (owed_props ow)), outs)
  | None => (np [], [])
  end.

(* What an edge arrives with, and what its steps owe. *)
Definition arrives (f : function) (outs : list (edge_kind * node_state)) (e : edge) (steps : list ghost)
    : option (node_state * list (option prop)) :=
  match out_for outs (e_kind e) with
  | Some s =>
      match check_ghosts_s (fn_contents f) (fn_logical f) (ns_resources s) steps with
      | Some (ow, R) => Some (nstate (ns_context s) R, ow)
      | None => None
      end
  | None => None
  end.

(* An edge without steps whose context holds false is taken by no run: it is
   proven infeasible, and brings nothing to its target. *)
Definition infeasible (s : node_state) (steps : list ghost) : bool :=
  is_nil steps && existsb (prop_eqb PFalse) (ns_context s).

Fixpoint prove_nodes (P : program) (f : function) (reached : list (nat * node_state)) (n : nat) (nds : list node)
    (hs : list hint) : list (node_proof * list (edge_kind * node_state)) :=
  match nds with
  | [] => []
  | nd :: rest =>
      let h := hd plain hs in
      let d := prove_node P f nd (input_of reached n h) h in
      let out je := let steps := nth (fst je) (h_steps h) [] in
                    match arrives f (snd d) (snd je) steps with
                    | Some (s, _) => if infeasible s steps then [] else [(e_target (snd je), s)]
                    | None => []
                    end in
      d :: prove_nodes P f (reached ++ flat_map out (numbered 0 (n_edges nd))) (S n) rest (tl hs)
  end.

(* An edge's proof: that it is infeasible, or its steps and its arrival at a
   node of input context Gt. *)
Definition prove_edge (f : function) (outs : list (edge_kind * node_state)) (n j : nat) (e : edge)
    (steps : list ghost) (Gt : list prop) : edge_proof :=
  let proof i ss ds := {| ep_node := n; ep_edge := j; ep_infeasible := i; ep_steps := ss; ep_discharges := ds |} in
  match arrives f outs e steps with
  | Some (s, ow) =>
      if infeasible s steps then proof true [] (by_oracle [PFalse])
      else proof false steps (by_oracle (owed_props ow ++ arrive_owed (ns_context s) Gt))
  | None => proof false steps []
  end.

Definition produce (P : program) (f : function) (hs : list hint) : function_certificate :=
  let sm := fn_contract f in
  let ds := prove_nodes P f [(0, nstate (sm_preconditions sm) (sm_pre sm))] 0 (fn_nodes f) hs in
  let context t := match nth_error ds t with Some d => ns_context (np_input (fst d)) | None => [] end in
  {| fc_program := f; fc_nodes := map fst ds;
     fc_edges := flat_map (fun x =>
       map (fun je => prove_edge f (snd (snd (snd x))) (fst x) (fst je) (snd je)
                        (nth (fst je) (h_steps (nth (fst x) hs plain)) []) (context (e_target (snd je))))
           (numbered 0 (n_edges (fst (snd x))))) (numbered 0 (combine (fn_nodes f) ds)) |}.

(* The program of the functions fs, each with its hints. *)
Definition produced (fs : list (function * list hint)) (imports : list summary) : program :=
  let P := stubs (map fst fs) imports in
  {| pg_functions := map (fun x => produce P (fst x) (snd x)) fs; pg_imports := imports |}.

(* ------------------------------------------------------------------------ *)
(* One node.                                                                 *)

Definition to (k : edge_kind) (n : nat) : edge := {| e_kind := k; e_target := n |}.
Definition does (op : operation) (es : list edge) : node := {| n_op := op; n_edges := es |}.

Definition with_nodes (f : function) (nds : list node) : function :=
  {| fn_contract := fn_contract f; fn_logical := fn_logical f; fn_pointers := fn_pointers f;
     fn_regions := fn_regions f; fn_versions := fn_versions f; fn_callees := fn_callees f; fn_nodes := nds;
     fn_contents := fn_contents f |}.

(* A node by itself: its input, its operation, what the checker is told and
   the kinds of its edges. *)
Record trial : Type := {
  tr_input : node_state;
  tr_op : operation;
  tr_hint : hint;
  tr_kinds : list edge_kind
}.

(* The nodes of the trials ts from node n on, each trial's edges leading to
   nodes of their own that terminate the run. *)
Fixpoint trial_nodes (n : nat) (ts : list trial) : list (node * hint) :=
  match ts with
  | [] => []
  | t :: rest =>
      (does (tr_op t) (map (fun jk => to (snd jk) (S n + fst jk)) (numbered 0 (tr_kinds t))),
       from (tr_input t) (tr_hint t)) ::
      map (fun _ => (does OTerminate [], bare)) (tr_kinds t) ++ trial_nodes (S n + List.length (tr_kinds t)) rest
  end.

(* A program whose one function terminates at its first node, and has besides,
   where no edge leads, the nodes of the trials ts. The checker proves a node
   from its input alone, so this program puts each operation to it by itself,
   in any state. *)
Definition trying (f : function) (imports : list summary) (ts : list trial) : program :=
  let ns := (does OTerminate [], plain) :: trial_nodes 1 ts in
  produced [(with_nodes f (map fst ns), map snd ns)] imports.

Definition probe (f : function) (imports : list summary) (s : node_state) (op : operation) (h : hint)
    (ks : list edge_kind) : program :=
  trying f imports [{| tr_input := s; tr_op := op; tr_hint := h; tr_kinds := ks |}].

(* ------------------------------------------------------------------------ *)
(* Pairs of programs.                                                        *)

(* Two programs that differ in what is asked: the procedure accepts the first
   and refuses the second. pr_core says whether the core accepts the second,
   pr_fails which tests of ResourceCheckScope it fails. *)
Record pair : Type := {
  pr_asks : string;
  pr_accepted : program;
  pr_refused : program;
  pr_core : bool;
  pr_fails : list string
}.

(* Refused by the core alone, by one test of ResourceCheckScope alone, and by
   the core and the tests of the names ws. *)
Definition by_core (asks : string) (a r : program) : pair :=
  {| pr_asks := asks; pr_accepted := a; pr_refused := r; pr_core := false; pr_fails := [] |}.

Definition by_test (w : string) (a r : program) : pair :=
  {| pr_asks := w; pr_accepted := a; pr_refused := r; pr_core := true; pr_fails := [w] |}.

Definition by_both (asks : string) (ws : list string) (a r : program) : pair :=
  {| pr_asks := asks; pr_accepted := a; pr_refused := r; pr_core := false; pr_fails := ws |}.

Section Pairs.
Context (sig : nat -> option (list ty * ty)) (oracle : nat -> list prop -> prop -> bool).

Definition decided (x : pair) : bool :=
  check_program sig oracle (pr_accepted x) && Bool.eqb (check_core oracle (pr_refused x)) (pr_core x) &&
  (if list_eq_dec string_dec (failing (scope_tests sig (pr_refused x))) (pr_fails x) then true else false) &&
  (negb (pr_core x) || negb (is_nil (pr_fails x))).

(* What the pairs that are not as they say ask. *)
Definition undecided (xs : list pair) : list string := map pr_asks (filter (fun x => negb (decided x)) xs).

Lemma decided_ok : forall x, decided x = true ->
  check_program sig oracle (pr_accepted x) = true /\ check_program sig oracle (pr_refused x) = false /\
  check_core oracle (pr_refused x) = pr_core x /\ failing (scope_tests sig (pr_refused x)) = pr_fails x.
Proof.
  intros x H. unfold decided in H. rewrite !andb_true_iff in H. destruct H as [[[Ha Hc] Hf] Hn].
  apply Bool.eqb_prop in Hc.
  destruct (list_eq_dec string_dec (failing (scope_tests sig (pr_refused x))) (pr_fails x)) as [E|]; [|discriminate Hf].
  split; [exact Ha|]. split; [|split; [exact Hc|exact E]].
  destruct (pr_core x); [|unfold check_program; rewrite Hc; reflexivity].
  apply (check_program_failing sig oracle (pr_refused x) Hc). rewrite E. intros N. rewrite N in Hn. discriminate Hn.
Qed.

Theorem undecided_none : forall xs, undecided xs = [] -> forall x, In x xs ->
  check_program sig oracle (pr_accepted x) = true /\ check_program sig oracle (pr_refused x) = false /\
  check_core oracle (pr_refused x) = pr_core x /\ failing (scope_tests sig (pr_refused x)) = pr_fails x.
Proof.
  intros xs. unfold undecided. induction xs as [|y ys IH]; intros H x Hx; [contradiction Hx|].
  cbn [filter] in H. destruct (decided y) eqn:D; cbn [negb map] in H; [|discriminate H].
  destruct Hx as [<-|Hx]; [exact (decided_ok y D)|exact (IH H x Hx)].
Qed.

End Pairs.
