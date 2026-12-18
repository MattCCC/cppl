(* Reconstruct replay inputs from actual Program, ObligationResult and
   accepted proof objects. The authority is selected from the generated
   obligations, local proofs and recorded evidence, not from a verdict. *)
From Stdlib Require Import List String Bool Arith NArith ZArith.
From CppL Require Import RefinementWire RefinementWireEquality CompilationKernelDecode CompilationSnapshotSchema
  Syntax Semantics Linear Checker Certificate EvidenceReplay ReplayInventory ReplayExecution ReplayPublication.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b)) (at level 100, a at next level, right associativity).
Module CompilationReplay.
Module WireField := CompilationSnapshotSchema.Field.
Import CompilationKernelDecode.
Definition eqd := WireEquality.equal.
Definition select {A} (p : A -> bool) (xs : list A) : option A :=
  match filter p xs with [x] => Some x | _ => None end.
Lemma select_sound : forall A (p : A -> bool) xs x,
  select p xs = Some x -> In x xs /\ p x = true.
Proof.
  intros A p xs x E. unfold select in E. destruct (filter p xs) as [|y [|z ys]] eqn:F; try discriminate.
  inversion E; subst. assert (I : In x (filter p xs)) by (rewrite F; simpl; auto).
  now apply filter_In in I.
Qed.
Lemma select_unique : forall A (p : A -> bool) xs x y,
  select p xs = Some x -> In y xs -> p y = true -> y = x.
Proof.
  intros A p xs x y E I P. unfold select in E. destruct (filter p xs) as [|z [|w zs]] eqn:F; try discriminate.
  inversion E; subst. assert (M : In y (filter p xs)) by (apply filter_In; auto).
  rewrite F in M. simpl in M. intuition congruence.
Qed.
Definition matches_field fuel tag i expected d :=
  match field tag i d with Some x => eqd fuel expected x | None => false end.
Definition trusted_declaration fuel (premise : datum) (goal : datum) : bool :=
  match premise,goal with
  | DRecord "OPremise" [law;name;identity;location;proposition;_],
    DRecord "OObligation" [id;DNat 0%N;subject;DSome actual;DNone;DBool true;claim;
      DRecord "Range" [begin;_];DNone;DList [];_;DNone;_;_] =>
      eqd fuel law actual && eqd fuel name subject && eqd fuel identity id &&
      eqd fuel location begin && eqd fuel proposition claim
  | _,_ => false end.
Definition premises_admitted fuel goals premises :=
  forallb (fun p => match select (trusted_declaration fuel p) goals with Some _ => true | None => false end) premises.
Theorem premise_admitted_has_declaration : forall fuel goals premises p,
  premises_admitted fuel goals premises = true -> In p premises ->
  exists goal, In goal goals /\ trusted_declaration fuel p goal = true.
Proof.
  intros fuel goals premises p E I. unfold premises_admitted in E. apply forallb_forall with (x:=p) in E; auto.
  destruct (select (trusted_declaration fuel p) goals) as [g|] eqn:G; [|discriminate].
  exists g. now apply select_sound in G.
Qed.
Definition written_matches fuel law proof (d : datum) :=
  match d with DRecord "OWrittenProof" [id;_;owner;_;DBool closes;_;_;_;_] =>
    match proof,law with
    | DSome p,DNone => eqd fuel p id
    | DNone,DSome l => closes && eqd fuel (DSome l) owner
    | _,_ => false end
  | _ => false end.
Record authority := Authority { auth_proof : option datum; auth_premises : list datum }.
Definition local_authority fuel written goal : option authority :=
  match goal with
  | DRecord "OObligation" [_;origin;_;law;proof;DBool trusted;_;_;evidence;DList premises;_;refusal;_;_] =>
    let candidates := filter (written_matches fuel law proof) written in
    match refusal,candidates with
    | DNone,[] =>
        if trusted then match evidence,premises with DNone,[] => Some (Authority None []) | _,_ => None end
        else match evidence with
        | DSome e => Some (Authority (Some e) premises)
        | DNone => match premises,origin with
          | [],DNat 11%N | [],DNat 12%N => None
          | [],_ => Some (Authority None []) | _,_ => None end
        | _ => None end
    | DNone,[DRecord "OWrittenProof" [_;_;_;_;_;DList ps;_;e;_]] =>
        if trusted then None else
        match evidence with DNone => Some (Authority (Some e) ps)
        | DSome e => Some (Authority (Some e) premises) | _ => None end
    | _,_ => None end
  | _ => None end.
Definition proof_matches fuel (a : authority) actual :=
  match auth_proof a with None => true | Some written => eqd fuel written actual end.
Definition nonempty_id (d : datum) := match bytes d with Some s => negb (String.eqb s EmptyString) | None => false end.
(* Only an ordinary law with no local evidence may consume a proof from
   another unit. Match the declaration by identity. Every recorded proof
   must have exactly one destination, and that law exactly one record. *)
Definition recorded_for (id : N) (d : datum) : bool :=
  match d with
  | DRecord "ORecordedLaw" [DNat k;_;_;_] => N.eqb id k
  | _ => false
  end.
Definition recording_target (id : N) (d : datum) : bool :=
  match d with
  | DRecord "OObligation" [_;DNat 0%N;_;DSome (DNat k);DNone;DBool false;_;_;DNone;DList [];_;DNone;_;_] =>
      N.eqb id k
  | _ => false
  end.
Definition locally_proved (id : N) (d : datum) : bool :=
  match d with
  | DRecord "OWrittenProof" [_;_;DSome (DNat k);_;_;_;_;_;_] => N.eqb id k
  | _ => false
  end.
Definition recording_valid goals written refused records (d : datum) :=
  match d with
  | DRecord "ORecordedLaw" [DNat id;source;DList _;_] =>
      match select (recording_target id) goals, select (recorded_for id) records with
      | Some _, Some _ =>
          nonempty_id source && negb (existsb (locally_proved id) written) &&
          negb (existsb (fun v => match v with DNat k => N.eqb id k | _ => true end) refused)
      | _, _ => false
      end
  | _ => false
  end.

Theorem recorded_has_target : forall goals written refused records id src ps proof,
  recording_valid goals written refused records (DRecord "ORecordedLaw" [DNat id;src;DList ps;proof]) = true ->
  exists g, In g goals /\ recording_target id g = true /\
    forall h, In h goals -> recording_target id h = true -> h = g.
Proof.
  intros goals written refused records id src ps proof V. unfold recording_valid in V.
  destruct (select (recording_target id) goals) as [g|] eqn:G; [|discriminate].
  destruct (select_sound _ _ _ _ G) as [I T].
  exists g. split; [exact I|]. split; [exact T|]. intros. eapply select_unique; eauto.
Qed.

Definition choose_authority fuel written records goal strategy : option authority :=
  let matches := match goal with
    | DRecord "OObligation" [_;DNat 0%N;_;DSome (DNat id);_;_;_;_;_;_;_;_;_;_] =>
        filter (recorded_for id) records
    | _ => []
    end in
  match matches with
  | [] => local_authority fuel written goal
  | [DRecord "ORecordedLaw" [DNat id;source;DList ps;proof]] =>
      if recording_target id goal && eqd fuel source strategy && negb (existsb (locally_proved id) written)
      then Some (Authority (Some proof) ps) else None
  | _ => None
  end.
Definition reconstruct_one fuel goals written records goal result accepted : option (replay_obligation * replay_obligation) :=
  match goal,result with
  | DRecord "OObligation" [id;_;subject;_;_;DBool trusted;claim;_;_;_;_;_;_;_],
    DRecord "OResult" [observed;DRecord "OVerdict" [status;_;DList result_ps];strategy;_] =>
    if eqd fuel goal observed && nonempty_id id then
      a <- choose_authority fuel written records goal strategy ;;
      if WireEquality.equal_list (eqd fuel) (auth_premises a) result_ps &&
         premises_admitted fuel goals (auth_premises a) then
        name <- bytes id ;; proposition <- decode_prop fuel claim ;;
        ps <- decode_list (decode_premise fuel) (auth_premises a) ;;
        match trusted,status,accepted with
        | true,DNat 1%N,DNone => match ps,auth_proof a with
          | [],None =>
              label <- bytes subject ;;
              let o := ReplayObligation name [] proposition (ReplayAssumption label) in Some (o,o)
          | _,_ => None end
        | false,DNat 0%N,DSome proof =>
            if proof_matches fuel a proof then
              e <- decode_evidence fuel proof ;;
              Some (ReplayObligation name ps proposition (ReplayProof ERefl),
                    ReplayObligation name ps proposition (ReplayProof e))
            else None
        | _,_,_ => None end
      else None
    else None
  | _,_ => None end.
Fixpoint reconstruct_rows fuel goals written records pending results accepted : option (list (replay_obligation * replay_obligation)) :=
  match pending,results,accepted with
  | [],[],[] => Some []
  | goal::gs,result::rs,proof::ps =>
      o <- reconstruct_one fuel goals written records goal result proof ;;
      rest <- reconstruct_rows fuel goals written records gs rs ps ;; Some (o::rest)
  | _,_,_ => None end.
Definition instance_row fuel goals d : option (option (replay_obligation * replay_obligation)) :=
  match d with
  | DRecord "OWrittenProof" [_;name;DSome _;claim;DBool false;DList ps;_;proof;_] =>
      if premises_admitted fuel goals ps then
        label <- bytes name ;; proposition <- decode_prop fuel claim ;;
        premises <- decode_list (decode_premise fuel) ps ;; e <- decode_evidence fuel proof ;;
        Some (Some (ReplayObligation ("proof:" ++ label) premises proposition (ReplayProof ERefl),
                    ReplayObligation ("proof:" ++ label) premises proposition (ReplayProof e)))
      else None
  | DRecord "OWrittenProof" [_;_;_;_;DBool _;_;_;_;_] => Some None
  | _ => None end.
Fixpoint instances fuel goals xs : option (list (replay_obligation * replay_obligation)) :=
  match xs with [] => Some [] | x::rest =>
    r <- instance_row fuel goals x ;; rs <- instances fuel goals rest ;;
    Some (match r with Some row => row::rs | None => rs end) end.
Definition reconstruct fuel snapshot : option (replay_document * replay_document) :=
  k <- field "Compilation" WireField.Compilation.kernel_version snapshot ;; kernel <- bytes k ;;
  c <- field "Compilation" WireField.Compilation.formal_version snapshot ;; core <- bytes c ;;
  raw <- field "Compilation" WireField.Compilation.program snapshot ;;
  parts <- CompilationSnapshotSchema.program_parts raw ;;
  let '(program, records) := parts in
  defs <- field "OProgram" WireField.OProgram.context_definitions program ;; definitions <- list_of (decode_definition fuel) defs ;;
  os <- field "OProgram" WireField.OProgram.obligations program ;; goals <- sequence os ;;
  ws <- field "OProgram" WireField.OProgram.proofs program ;; written <- sequence ws ;;
  rs <- field "Compilation" WireField.Compilation.results snapshot ;; results <- sequence rs ;;
  ps <- field "Compilation" WireField.Compilation.accepted snapshot ;; proofs <- sequence ps ;;
  denied <- field "OProgram" WireField.OProgram.refused_proofs program ;; refused <- sequence denied ;;
  if forallb (recording_valid goals written refused records) records then
  rows <- reconstruct_rows fuel goals written records goals results proofs ;;
  extra <- instances fuel goals written ;;
  Some (ReplayDocument kernel core definitions (map fst (rows ++ extra)),
        ReplayDocument kernel core definitions (map snd (rows ++ extra)))
  else None.
Definition check fuel snapshot :=
  docs <- reconstruct fuel snapshot ;; replay_bound_inventory (fst docs) (snd docs).
Theorem reconstruct_rows_length : forall fuel goals written records pending results proofs rows,
  reconstruct_rows fuel goals written records pending results proofs = Some rows ->
  List.length pending = List.length results /\ List.length pending = List.length proofs /\ List.length rows = List.length pending.
Proof.
  intros fuel goals written records pending. induction pending as [|g gs IH]; intros [|r rs] [|p ps] rows E;
    cbn [reconstruct_rows RefinementWire.bind] in E; try discriminate.
  - inversion E; auto.
  - destruct (reconstruct_one fuel goals written records g r p); try discriminate.
    destruct (reconstruct_rows fuel goals written records gs rs ps) eqn:R; try discriminate.
    inversion E; subst. specialize (IH rs ps l R). simpl. intuition congruence.
Qed.
Theorem reconstruct_rows_at : forall fuel goals written records pending results proofs rows i g,
  reconstruct_rows fuel goals written records pending results proofs = Some rows -> nth_error pending i = Some g ->
  exists r p row, nth_error results i = Some r /\ nth_error proofs i = Some p /\
  nth_error rows i = Some row /\ reconstruct_one fuel goals written records g r p = Some row.
Proof.
  intros fuel goals written records pending. induction pending as [|h hs IH]; intros [|r rs] [|p ps] rows [|i] g E N;
    simpl in N; cbn [reconstruct_rows RefinementWire.bind] in E; try discriminate.
  all: destruct (reconstruct_one fuel goals written records h r p) as [row|] eqn:H; try discriminate;
    destruct (reconstruct_rows fuel goals written records hs rs ps) as [tail|] eqn:T; try discriminate; inversion E; subst rows.
  - inversion N; subst h. exists r,p,row. simpl. auto.
  - simpl. eapply IH; eauto.
Qed.
Theorem check_reconstructs : forall fuel snapshot results,
  check fuel snapshot = Some results -> exists expected actual,
  reconstruct fuel snapshot = Some (expected,actual) /\ replay_bound_inventory expected actual = Some results.
Proof.
  intros fuel snapshot results E. unfold check, RefinementWire.bind in E.
  destruct (reconstruct fuel snapshot) as [[expected actual]|] eqn:R; [|discriminate]. eauto.
Qed.
Theorem captured_claim_valid : forall fuel snapshot results expected k c ds os C (M : model C) i name ps P,
  reconstruct fuel snapshot = Some (expected,ReplayDocument k c ds os) ->
  check fuel snapshot = Some results -> replay_execution_prepare k c ds = Some C ->
  nth_error (inventory_of_document expected) i = Some (InventoryClaim name ps P None) ->
  Forall (fun premise => holds (m_carrier C M) (m_interp C M) [] (snd premise)) ps ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros. unfold check, RefinementWire.bind in H0. rewrite H in H0. simpl in H0.
  eapply replay_bound_inventory_claim_sound; eauto.
Qed.
End CompilationReplay.
