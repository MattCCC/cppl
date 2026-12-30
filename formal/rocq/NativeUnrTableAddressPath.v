From Stdlib Require Import List ZArith Arith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelLinearState NativeKernelObjects NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrBufferJoin NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableCompared NativeUnrTableStorage
  NativeUnrTableRouting NativeUnrTableChecking NativeUnrTableAllocation NativeUnrTableDonors NativeUnrTableReceivers
  NativeUnrTableCopyReceipt NativeUnrTableHeaderFrame.
From CppL Require NativeKernelProjectionApart NativeUnrTableBuilder.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module D := NativeKernelProjectionApart.
Local Abbreviation path := NativeCxxValue.path.
Local Abbreviation affects := NativeUnrTableBuilder.affects.

Lemma find_held : forall (keep : place * nat -> bool) p entries,
  (forall l slot, same_place l p = true -> keep (l,slot) = true) ->
  find (fun entry => same_place (fst entry) p) (filter keep entries) =
    find (fun entry => same_place (fst entry) p) entries.
Proof.
  intros keep p entries Kept. induction entries as [|[l slot] tail IH];[reflexivity|].
  cbn [filter find fst]. destruct (same_place l p) eqn:Test.
  - rewrite (Kept _ _ Test). cbn [find fst]. now rewrite Test.
  - destruct (keep _);[cbn [find fst];rewrite Test |];exact IH.
Qed.

Lemma same_root : forall l p, same_place l p = true -> root l = root p.
Proof. intros * Match. unfold same_place in Match. apply andb_prop in Match. now apply Nat.eqb_eq,Match. Qed.

Lemma end_spares : forall r a p, root p <> a -> addresses (end_cell r a) p = addresses r p.
Proof.
  intros * Other. unfold addresses. cbn [end_cell headers]. rewrite find_held;[reflexivity|].
  intros l slot Same. cbn [fst]. rewrite (same_root _ _ Same),(proj2 (Nat.eqb_neq _ _) Other). reflexivity.
Qed.

Lemma vacate_spares : forall r q p, same_place p q = false -> addresses (vacate r q) p = addresses r p.
Proof.
  intros * Other. unfold vacate. destruct (addresses r q);[|reflexivity].
  destruct (read_table _ _);[|reflexivity]. unfold addresses. cbn [headers].
  rewrite find_held;[reflexivity|]. intros l slot Same. cbn [fst].
  destruct (same_place l q) eqn:Eq;[|reflexivity]. exfalso.
  pose proof (NativeCxxFrames.same_place_paths p q
    (eq_trans (eq_sym (same_root _ _ Same)) (same_root _ _ Eq))
    (eq_trans (eq_sym (place_paths _ _ Same)) (place_paths _ _ Eq))) as Equal. congruence.
Qed.

Definition misses_terms p q := root p = root q ->
  forall middle, path p <> path q ++ middle ++ [PField F_terms].

Lemma moved_spares : forall v r p q, misses_terms p q ->
  addresses (moved r q v) p = addresses r p.
Proof.
  fix IH 1. intros v r p q Safe. destruct v;try reflexivity.
  - destruct o as [body|];[|reflexivity]. apply (IH body).
    intros Eq middle. change (path p <> (path q ++ [PSome]) ++ middle ++ [PField F_terms]).
    rewrite <- app_assoc. exact (Safe Eq (PSome::middle)).
  - destruct good;[|reflexivity]. apply (IH v).
    intros Eq middle. change (path p <> (path q ++ [PSome]) ++ middle ++ [PField F_terms]).
    rewrite <- app_assoc. exact (Safe Eq (PSome::middle)).
  - cbn [moved]. apply vacate_spares.
    destruct (same_place _ _) eqn:Test;[|reflexivity].
    exfalso. exact (Safe (same_root _ _ Test) [] (place_paths _ _ Test)).
Qed.

Lemma affects_terms : forall p q v, affects p (ChangeCell false q v) = false ->
  misses_terms p q.
Proof.
  intros * Clear Same middle. cbn [affects] in Clear.
  rewrite Same,Nat.eqb_refl in Clear. cbn [andb] in Clear.
  apply negb_false_iff in Clear. exact (proj2 (proj1 (D.divergent_exact _ _) Clear) (middle ++ [PField F_terms])).
Qed.

Definition leaves_entry (p : place) (v : P.point) (e : event) :=
  match snd (A.active (fst v)) with
  | AtClient _ y =>
    match e with
    | BeginCell _ => root p < B.clock y
    | EndCell a => root p <> a
    | ChangeCell false q _ => misses_terms p q
    | _ => True end
  | _ => True end.

Lemma client_spares : forall p R b s y a rs u n e,
  leaves_entry p (A.Point (b,AtClient s y) a rs u,n) e ->
  addresses (client_event R y e) p = addresses R p.
Proof.
  intros p R b s [E [tau raw]] a rs u n e Safe.
  unfold client_event. cbn [snd]. destruct raw;try reflexivity;
    destruct e;try reflexivity;try (apply header_older;exact Safe);
    try (apply end_spares;exact Safe);destruct b0;try reflexivity;apply moved_spares;exact Safe.
Qed.

Lemma commit_spares : forall R v e w p, leaves_entry p v e ->
  addresses (commit R v e w) p = addresses R p.
Proof.
  intros R [[[b [s y|platform ctx j st|s y]] a rs u] n] e w p Safe;try reflexivity.
  all: unfold commit;cbn [fst A.active];destruct (snd (A.active (fst w)));try reflexivity.
  destruct b;[|exact (client_spares p R _ _ _ _ _ _ _ _ Safe)].
  destruct e;try exact (client_spares p R _ _ _ _ _ _ _ _ Safe).
  destruct b;[exact (client_spares p R _ _ _ _ _ _ _ _ Safe)|reflexivity].
Qed.

(* An implicit return removes the same directory entries as an ordinary
   end of lifetime. Only the detached tree and its node storage differ. *)
Lemma finish_addresses : forall R mark v e w p, P.stepP v = Some (e,w) ->
  addresses (finish_event R mark v e w) p = addresses (commit R v e w) p.
Proof.
  intros * Step. unfold finish_event.
  destruct (returning_local mark v e) as [l|] eqn:Found;[|reflexivity].
  destruct (returning_end _ _ _ _ Found) as [-> (site & client & At)].
  pose proof (loan_transition _ _ _ Step) as Loan.
  unfold returning_local in Found. rewrite At in Found.
  destruct mark;try discriminate. destruct client as [E [tau raw]].
  destruct raw;try discriminate. destruct c;try discriminate.
  unfold commit. destruct (A.active (fst v)) as [b src] eqn:In.
  cbn [snd] in At. subst src.
  destruct (A.active (fst w)) as [flag target].
  destruct (A.outside_move _ _ _ _ _ _
    (eq_refl : at_table (E,(tau,NativeUnrBufferHost.PRunning (Leave c) K own h)) = false) Loan) as (s & q & Hit & _).
  rewrite Hit. cbn [snd]. destruct b;
    change (addresses (end_cell (moved R l VMoved) (root l)) p = addresses (end_cell R (root l)) p).
  all: destruct (Nat.eq_dec (root p) (root l)) as [Same|Other].
  all: try now rewrite !ends_at by exact Same.
  all: rewrite !end_spares by exact Other; apply moved_spares;intros Eq;contradiction.
Qed.

Lemma entry_step : forall u v e t w p, stepP (u,v) = Some (e,(t,w)) ->
  leaves_entry p v e -> addresses (fst t) p = addresses (fst u) p.
Proof.
  intros * Step Safe. unfold stepP in Step.
  destruct (select _ _) as [x|] eqn:Pick;[|discriminate].
  destruct (P.stepP _ ) as [[j a]|] eqn:Next;[|discriminate].
  destruct (prepare _ _) as [R|] eqn:Do;[|discriminate].
  injection Step as <- <- <-. cbn [fst].
  assert (Protected : leaves_entry p x j).
  { unfold select in Pick. destruct (calling v) as [y|] eqn:Call;[|now injection Pick as <-].
    destruct (locate _ _) as [site|];[|discriminate]. injection Pick as <-.
    destruct (called _ _ Call) as (b & s & previous & rs & u' & -> & _). exact Safe. }
  rewrite (finish_addresses _ _ _ _ _ _ Next), (commit_spares _ _ _ _ _ Protected).
  unfold addresses. now rewrite (prepared_headers _ _ _ Do).
Qed.

Theorem address_path : forall x es z p,
  walk point event stepP x es z ->
  (forall pre y e w post, es = pre ++ e :: post -> walk point event stepP x pre y ->
     stepP y = Some (e,w) -> leaves_entry p (snd y) e) ->
  addresses (fst (fst z)) p = addresses (fst (fst x)) p.
Proof.
  intros * Run. induction Run as [x|[u v] e [t w] fs z Step Tail IH];intro Safe.
  - reflexivity.
  - rewrite IH.
    + exact (entry_step _ _ _ _ _ _ Step (Safe [] _ _ _ fs eq_refl (Stay _ _ _ _) Step)).
    + intros pre y j y' post Eq Before Next. subst fs.
      refine (Safe (e::pre) y j y' post eq_refl _ Next). econstructor;eassumption.
Qed.

(* Use the source observer's existing projection test for an arbitrary
   table, including an Expression inside optional/expected. *)
Theorem address_outside : forall p x es z,
  walk point event stepP x es z ->
  existsb (affects p) es = false ->
  (forall pre y val w post client, es = pre ++ BeginCell val :: post ->
    walk point event stepP x pre y -> stepP y = Some (BeginCell val,w) ->
    (exists site, snd (A.active (fst (snd y))) = AtClient site client) ->
    root p < B.clock client) ->
  addresses (fst (fst z)) p = addresses (fst (fst x)) p.
Proof.
  intros * Run Outside Later. apply (address_path _ _ _ _ Run).
  intros pre y e w post Eq Before Next.
  rewrite Eq,existsb_app in Outside. cbn [existsb] in Outside.
  apply orb_false_iff in Outside as [_ Tail]. apply orb_false_iff in Tail as [Quiet _].
  unfold leaves_entry. destruct (snd (A.active _)) as [| |site client] eqn:Now;try exact I.
  destruct e;try exact I.
  - eapply Later;[exact Eq|exact Before|exact Next|now exists site].
  - exact (proj1 (Nat.eqb_neq _ _) Quiet).
  - destruct b;[exact I|exact (affects_terms _ _ _ Quiet)].
Qed.

Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Definition during (a : nat) (v : P.point) (e : event) :=
  match snd (A.active (fst v)) with
  | AtClient _ y =>
    match e with
    | BeginCell _ => a < B.clock y
    | EndCell j => a <> j
    | _ => True end
  | _ => True end.

Lemma builder_field_stays : forall x es z a f, f <> F_terms ->
  walk point event stepP x es z ->
  (forall pre y e w post, es = pre ++ e :: post -> walk point event stepP x pre y ->
    stepP y = Some (e,w) -> during a (snd y) e) ->
  addresses (fst (fst z)) (field a f) = addresses (fst (fst x)) (field a f).
Proof.
  intros * Other Run Live. apply (address_path _ _ _ _ Run).
  intros pre y e w post Split Prefix Step.
  specialize (Live pre y e w post Split Prefix Step). unfold during in Live. unfold leaves_entry.
  destruct (snd (A.active _));try exact I.
  destruct e;try exact Live. destruct b;[exact I|].
  intros Same middle Eq. change ([] ++ [PField f] = path p ++ middle ++ [PField F_terms]) in Eq.
  rewrite app_assoc in Eq. apply app_inj_tail in Eq. destruct Eq as [_ Bad]. now injection Bad.
Qed.

Lemma builder_slots : forall R a,
  let q := next (space R) in let after := builder R a in
  addresses after (field a F_divisions_) = Some q /\
  addresses after (field a F_variables_) = Some (S q) /\
  addresses after (field a F_values_) = Some (S (S q)) /\
  addresses after (field a F_ranges_) = Some (S (S (S q))).
Proof.
  intros. unfold after,addresses. cbn [builder headers find fst].
  unfold same_place. cbn [root NativeCxxValue.member at_cell]. rewrite Nat.eqb_refl. repeat split.
Qed.

(* Across nested calls the four source fields keep the actual slot
   numbers allocated at this declaration, even when node stores and
   caller generations change. Private events occur inside AtText. *)
Theorem active_builder : forall R old b s a rs u n E tau pc pl q first count k K own h e t w es z,
  let val := NativeUnrTableBuilder.empty_builder pc pl q first count in
  let addr := next (client h) in let base := next (space R) in
  let y := (A.Point (b,AtClient s (E,(tau,H.PRunning (Begin val k) K own h))) a rs u,n) in
  stepP ((R,old),y) = Some (e,(t,w)) ->
  walk point event stepP (t,w) es z ->
  (forall pre v j v' post, es = pre ++ j :: post -> walk point event stepP (t,w) pre v ->
    stepP v = Some (j,v') -> during addr (snd v) j) ->
  let r := fst (fst z) in
  addresses r (field addr F_divisions_) = Some base /\
  addresses r (field addr F_variables_) = Some (S base) /\
  addresses r (field addr F_values_) = Some (S (S base)) /\
  addresses r (field addr F_ranges_) = Some (S (S (S base))).
Proof.
  intros * Step Run Live r. unfold r.
  pose proof (fun f D => builder_field_stays _ _ _ addr f D Run Live) as Each.
  rewrite (Each F_divisions_ ltac:(discriminate)),(Each F_variables_ ltac:(discriminate)),
    (Each F_values_ ltac:(discriminate)),(Each F_ranges_ ltac:(discriminate)).
  change (fst (t,w)) with t. rewrite (proj2 (begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step)).
  exact (builder_slots R addr).
Qed.
