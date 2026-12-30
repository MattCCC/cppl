(* define for a Context that the caller reaches by any place, called through
   `lent` (NativeKernelLent).

   `lendable` has the premises of NativeObligations.extendable; the Context is
   read at the caller's place, which may have a version, and its definitions
   may have a later name. The call inside is then a call of the registered
   statements: `loan` is that extension, of the object lent (`loan_extendable`).

   - `lent_define_refines`: the call ends as extends_well says of an object.
     On success the extended Context lies at the caller's place under the next
     name, and nothing else in the store has changed; after a refusal and after
     an exception the Context is as it was, under the name it had.
   - `lent_define_terminates`: every such call ends.
   - `lent_define_builds`: what it leaves was built by define, so the next
     call has its premise, and check has its one.
   - `lent_define_own`: a Context given its own definition, as when the
     argument is what its lookup found, refuses it. The function is given the
     definition in the object lent (`own_argument`).
   - `lent_or_plain`: every other call of define is one of those
     NativeKernelDefine.define_refines speaks of; there is no third case.
   - `later_is_lent`: a Context that was put back is lent again, from any place. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax EvidenceReplay ContextAdmission NativeExecution NativeTypeAdmission NativeCxxSyntax
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxLogic KernelEntry
  NativeKernelProgram NativeKernelEncoding NativeObligations NativeKernelCallPoints NativeKernelLent NativeKernelLentPlaces
  NativeKernelLentCalls.
From CppL Require NativeKernelDefinitionRefinement NativeKernelDefine NativeCxxFrames.
Import ListNotations.

(* The Context of x reached by a place with the version g, or without. *)
Definition reached_by (x : extension) (g : option nat) : place := Place (context_cell x) g (context_path x).
Definition lendable (x : extension) (g : option nat) (f : sym) : Prop :=
  below (next (store_before x)) (memory (store_before x)) /\
  fetch (memory (store_before x)) (reached_by x g) = Some (under f (context_before x)) /\
  admitted (rows_of (context_definitions x)) /\
  argument_is (store_before x) (given_definition x) (definition_argument x) /\
  (forall p, definition_argument x = RMove p -> apart p (context_place x)) /\
  hosted x (context_before x) /\ hosted x (given_definition x).
Definition is_loan (x : extension) (g : option nat) (f : sym) : Prop :=
  is_lent (reached_by x g) (under f (context_before x)) = true.
(* The call define itself runs: the extension of the object lent. *)
Definition loan (x : extension) (g : option nat) (f : sym) : extension :=
  let v := under f (context_before x) in
  Extension (host x) (host_low_byte_first x) (host_depth x) (with_loan (store_before x) v)
    (next (store_before x)) [] (context_definitions x) (context_revision x)
    (given_id x) (given_name x) (given_parameters x) (given_result x) (given_body x)
    (for_loan (store_before x) (reached_by x g) f v (definition_argument x)).
(* The kernel at the level k, called through `lent`, on the store of x. *)
Definition lent_define (beyond : sym) (x : extension) (g : option nat) (k : nat) : option (outcome state rv) :=
  lent beyond (kernel_at (host x) k) define_point [RLoc (reached_by x g); definition_argument x] (host_depth x) (store_before x).

(* As extends_well, for the caller's place: on success the Context there, and
   nothing else, is the extended one, under the next name, and the generation
   of the cell is as it was. *)
Definition extends_in_place (beyond : sym) (x : extension) (g : option nat) (f : sym) (o : option (outcome state rv)) : Prop :=
  match o with
  | None => True
  | Some (Returned after r) =>
      (next (store_before x) <= next after)%nat /\
      exists M, handed_over x M /\
        ((exists d revision, let extended := under (renewed beyond f) (enc_context (context_definitions x ++ [d]) (Some revision)) in
            r = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\ denoted x d /\
            admits (rows_of (context_definitions x))
              (ReplayDefinition (def_id d) (def_parameters d) (def_result d) (def_body d)) /\
            assign false M (reached_by x g) extended = Some (memory after) /\
            fetch (memory after) (reached_by x g) = Some extended /\
            (next (store_before x) <= revision)%nat) \/
         (exists e, r = RVal (VExp RUnit (RClass C_CoreError) false e) /\ memory after = M /\
            fetch (memory after) (reached_by x g) = Some (under f (context_before x))))
  | Some (Raised after e) =>
      storage_failure e = true /\ failure_of (host x) e /\
      (next (store_before x) <= next after)%nat /\ handed_over x (memory after) /\
      fetch (memory after) (reached_by x g) = Some (under f (context_before x))
  | Some Undefined => False
  | Some Terminated => False
  end.

(* ------------------------------------------------------------------------ *)
(* The arguments, and what is lent.                                          *)

Lemma context_named : forall x f, f <> F_revision -> kept_under (under f (context_before x)) = Some f.
Proof. intros x f N. exact (kept_renamed (context_before x) F_definitions f eq_refl N). Qed.
Lemma lent_named : forall x g f, is_loan x g f -> f <> F_revision.
Proof.
  intros x g f L ->. unfold is_loan, is_lent, context_before, enc_context, under, kept_under in L. rewrite !Pos.eqb_refl in L. discriminate L.
Qed.
Lemma context_differs : forall x f a b, under f (context_before x) <> VPair a b.
Proof. intros x f a b E. discriminate E. Qed.

Lemma argument_reads : forall s v q, argument_is s v (RLoc q) \/ argument_is s v (RMove q) -> fetch (memory s) q = Some v.
Proof.
  intros s v q H. assert (R : load q 0 s = Some (Returned s v)) by (destruct H as [H|H]; exact (H 0%nat)).
  unfold load in R. destruct (fetch (memory s) q) as [w|]; [|discriminate R]. destruct w; congruence.
Qed.
Lemma argument_loads : forall s v p q, (forall d, load p d s = Some (Returned s v)) -> forall s', fetch (memory s') q = fetch (memory s) p ->
  forall d, load q d s' = Some (Returned s' v).
Proof.
  intros s v p q H s' E d. specialize (H d). unfold load in *. rewrite E. destruct (fetch (memory s) p) as [w|]; [|discriminate H].
  destruct w; try discriminate H; injection H as <-; reflexivity.
Qed.
(* An argument that is no Context and no pointer is given to the function with
   the value the caller gives it, whether it lies in the Context or beside. *)
Lemma for_loan_is : forall s p f v w r, below (next s) (memory s) -> fetch (memory s) p = Some v -> kept_under v = Some f ->
  kept_under w = None -> (forall q, w <> VPtr (Some q)) -> argument_is s w r -> argument_is (with_loan s v) w (for_loan s p f v r).
Proof.
  intros s p f v w r B F K N No A. set (M := memory (with_loan s v)).
  assert (Lent_there : fetch M (at_cell (next s)) = Some (under F_definitions v)).
  { unfold fetch. cbn [at_cell root]. unfold M. rewrite loan_there. reflexivity. }
  assert (Q : forall q, fetch (memory s) q = Some w ->
    fetch M (carried M p f (at_cell (next s)) F_definitions q) = fetch (memory s) q).
  { intros q R. rewrite R.
    destruct (carried_reads M p (at_cell (next s)) f F_definitions v q w (loan_below s v _ _ B F) K Lent_there (kept_first _ _ K)
      (loan_below s v _ _ B R)) as [H|[E _]]; [exact H|]. rewrite E, K in N. discriminate N. }
  destruct r as [u|q|q]; unfold argument_is, for_loan in *; fold M.
  - pose proof (A 0%nat) as E. cbn [read] in E. unfold ret in E. injection E as ->. cbn [first_named]. rewrite N. intros d.
    replace (through (carried M p f (at_cell (next s)) F_definitions) (RVal w)) with (RVal w); [reflexivity|].
    destruct w; try reflexivity. match goal with o : option place |- _ => destruct o as [q|]; [destruct (No q eq_refl) | reflexivity] end.
  - pose proof (argument_reads _ _ _ (or_introl A)) as R. cbn [first_named through read]. exact (argument_loads _ _ _ _ A _ (Q q R)).
  - pose proof (argument_reads _ _ _ (or_intror A)) as R. cbn [first_named through read]. exact (argument_loads _ _ _ _ A _ (Q q R)).
Qed.
Lemma value_moves_nothing : forall t w q, through t (RVal w) = RMove q -> False.
Proof.
  intros t w q E. destruct w; try discriminate E. match goal with o : option place |- _ => destruct o; discriminate E end.
Qed.
(* What is moved from is apart from the Context, so it is given as it is. *)
Lemma moved_as_it_is : forall x g f p, (forall p, definition_argument x = RMove p -> apart p (context_place x)) ->
  definition_argument (loan x g f) = RMove p -> definition_argument x = RMove p.
Proof.
  intros x g f p Ap E. cbn [loan definition_argument] in E. unfold for_loan in E.
  destruct (definition_argument x) as [w|q|q] eqn:D; cbn [first_named] in E; [destruct (value_moves_nothing _ _ _ E) | discriminate E|].
  cbn [through] in E. rewrite carried_apart in E by (intros Q; exact (proj1 (Ap q eq_refl Q))). exact E.
Qed.

Theorem loan_extendable : forall x g f, lendable x g f -> is_loan x g f -> extendable (loan x g f).
Proof.
  intros x g f (B & F & A & Arg & Ap & Hc & Hd) L. unfold extendable. change (context_definitions (loan x g f)) with (context_definitions x).
  split; [|split; [|split; [exact A|split; [|split; [|split; [exact Hc | exact Hd]]]]]].
  - intros a c Lk. cbn [loan store_before with_loan memory next lookup] in *. destruct (Nat.eqb_spec a (next (store_before x))) as [->|N]; [lia|].
    specialize (B a c Lk). cbn beta in B. lia.
  - unfold context_place, fetch. cbn [root path version context_cell context_path loan store_before]. rewrite loan_there. reflexivity.
  - refine (for_loan_is _ _ _ _ (given_definition x) _ B F (context_named x f (lent_named x g f L)) eq_refl _ Arg).
    intros q E. discriminate E.
  - intros q E Same. pose proof (moved_as_it_is x g f q Ap E) as D. rewrite D in Arg.
    pose proof (fetch_root _ _ _ _ (argument_reads _ _ _ (or_intror Arg)) B). cbn [context_place root context_cell loan] in Same. lia.
Qed.

(* The call through `lent` is that call, and what follows it. *)
Lemma lent_define_is : forall beyond x g f call d, lendable x g f -> is_loan x g f ->
  lent beyond call define_point [RLoc (reached_by x g); definition_argument x] d (store_before x) =
  settled beyond (store_before x) (reached_by x g) f (under f (context_before x)) d
    (call define_point [RLoc (context_place (loan x g f)); definition_argument (loan x g f)] d (store_before (loan x g f))).
Proof.
  intros beyond x g f call d (B & F & A & Arg & Ap & Hc & Hd) L. set (p := reached_by x g) in *.
  assert (N : loans (memory (store_before x)) [definition_argument x] = []).
  { destruct (definition_argument x) as [w|q|q]; [reflexivity| |];
      [pose proof (argument_reads _ _ _ (or_introl Arg)) as R | pose proof (argument_reads _ _ _ (or_intror Arg)) as R];
      cbn [loans]; rewrite R; reflexivity. }
  assert (Ls : loans (memory (store_before x)) [RLoc p; definition_argument x] = [(p, under f (context_before x))]).
  { change (loans (memory (store_before x)) [RLoc p; definition_argument x]) with
      (let ls := loans (memory (store_before x)) [definition_argument x] in
       match fetch (memory (store_before x)) p with
       | Some v => if is_lent p v && negb (existsb (fun l => place_same p (fst l)) ls) then (p, v) :: ls else ls
       | None => ls end).
    rewrite N, F. cbn zeta. unfold is_loan in L. fold p in L. rewrite L. reflexivity. }
  rewrite (lent_one beyond call define_point _ d _ _ _ _ Ls (context_named x f (lent_named x g f L))). cbn [map].
  rewrite (proj1 (loan_itself (store_before x) p f _ B F)). reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* How it ends.                                                              *)

(* The call for the object lent, at any level: its ending is one of those of
   the registered statement. *)
Lemma loan_ends : forall x g f k o, lendable x g f -> is_loan x g f ->
  kernel_at (host x) k define_point [RLoc (context_place (loan x g f)); definition_argument (loan x g f)] (host_depth x)
    (store_before (loan x g f)) = Some o ->
  extends_well (loan x g f) (Some o).
Proof.
  intros x g f k o Hx L Run. pose proof (loan_extendable x g f Hx L) as Hl.
  pose proof (kernel_at_level _ _ _ _ _ _ _ (Nat.max k (host_depth x)) Run (Nat.le_max_l _ _) (Nat.le_max_r _ _)) as Run'.
  destruct x as [E low deep t a path ds rev id name Ps Rt body arg].
  pose proof (NativeKernelDefinitionRefinement.source_definition_refinement
    (loan (Extension E low (Nat.max k deep) t a path ds rev id name Ps Rt body arg) g f) Hl) as W.
  rewrite <- Run'. exact W.
Qed.
Lemma assign_beyond : forall a c M p w M', root p <> a -> assign false ((a, c) :: M) p w = Some M' ->
  exists N, M' = (a, c) :: N /\ assign false M p w = Some N.
Proof.
  intros a c M p w M' R As. unfold assign in *. cbn [lookup] in As. destruct (Nat.eqb_spec (root p) a) as [E|_]; [contradiction|].
  destruct (lookup (root p) M) as [k|]; [|discriminate As]. destruct (current p k); [|discriminate As].
  destruct (path_set (path p) w (contents k)); [|discriminate As]. injection As as <-. cbn [update].
  rewrite (proj2 (Nat.eqb_neq _ _) R). eexists. split; reflexivity.
Qed.
(* The caller's memory once the parameter is initialized, below the object. *)
Lemma handed_below : forall x g f M', lendable x g f -> handed_over (loan x g f) M' ->
  exists M, M' = (next (store_before x), Cell 0 (context_before x)) :: M /\ handed_over x M /\
    fetch M (reached_by x g) = Some (under f (context_before x)).
Proof.
  intros x g f M' (B & F & A & Arg & Ap & _) H. unfold handed_over in H.
  destruct (definition_argument (loan x g f)) as [w|q|q] eqn:E.
  1,2: exists (memory (store_before x)); split; [exact H|]; split; [|exact F]; unfold handed_over;
    destruct (definition_argument x) as [w0|q0|q0] eqn:D; try reflexivity;
    exfalso; cbn [loan definition_argument] in E; unfold for_loan in E; rewrite D in E; discriminate E.
  pose proof (moved_as_it_is x g f q Ap E) as D. unfold handed_over. rewrite D in Arg |- *.
  pose proof (fetch_root _ _ _ _ (argument_reads _ _ _ (or_intror Arg)) B) as Lq. cbn [loan store_before with_loan memory] in H.
  apply assign_beyond in H as (M & -> & As); [|lia]. exists M. split; [reflexivity|]. split; [exact As|].
  rewrite (apart_reads_as_before _ _ _ (reached_by x g) _ As); [exact F|]. intros R. destruct (Ap q D (eq_sym R)) as [P Q].
  split; [exact Q | exact P].
Qed.
Lemma more_definitions : forall x d revision, enc_context (context_definitions x ++ [d]) (Some revision) <> context_before x.
Proof.
  intros x d revision E. unfold context_before, enc_context in E. injection E as E _. apply (f_equal (@List.length _)) in E.
  rewrite !length_map, length_app in E. cbn in E. lia.
Qed.

(* Give the actual result back to its caller, including at a place
   carrying a generation. Releasing the loan preserves the return value
   or the exception from the call. *)
Lemma return_to_place : forall beyond x g f o, lendable x g f ->
  extends_well (loan x g f) (Some o) ->
  exists out,
    settled beyond (store_before x) (reached_by x g) f (under f (context_before x)) (host_depth x) (Some o) = Some out /\
    match o, out with
    | Returned _ r, Returned _ r' => r' = r
    | Raised _ e, Raised _ e' => e' = e
    | _, _ => False
    end /\ extends_in_place beyond x g f (Some out).
Proof.
  intros beyond x g f o Hx Ends. pose proof Hx as (B & F & _).
  pose proof (fetch_root _ _ _ _ F B) as Lp. set (p := reached_by x g) in *. set (n := next (store_before x)) in *.
  assert (Np : root p <> n) by lia. destruct o as [t r|t e| |]; cbn [extends_well] in Ends; try contradiction.
  - destruct Ends as (Ln & M' & Ho & Ends). apply (handed_below x g f M' Hx) in Ho as (M & -> & Ho & Fp). fold p in Fp. fold n in Ends.
    cbn [loan store_before with_loan next] in Ln. fold n in Ln.
    destruct Ends as [(d & revision & g0 & v & g' & v' & -> & Dn & Ad & Lk & Ps & Em & _ & Lr)|(e & -> & Em & _)].
    + cbn [loan context_cell context_path lookup path_set] in Lk, Ps, Em. fold n in Lk, Em. rewrite Nat.eqb_refl in Lk.
      injection Ps as <-. cbn [update] in Em. rewrite Nat.eqb_refl in Em.
      cbn [loan store_before with_loan next] in Lr. fold n in Lr. change (context_definitions (loan x g f)) with (context_definitions x) in Em, Ad.
      set (w := enc_context (context_definitions x ++ [d]) (Some revision)) in *.
      destruct (NativeKernelDefine.assign_some false M p _ (under (renewed beyond f) w) Fp (context_differs x f)) as [c As].
      rewrite (proj1 (settled_changed beyond (store_before x) p f (under f (context_before x)) (host_depth x) t g' w M _ Np Em
        (or_intror (more_definitions x d revision)) As) _).
      eexists. split; [reflexivity|]. split; [reflexivity|].
      cbn [through extends_in_place memory next]. fold n. split; [lia|]. exists M. split; [exact Ho|]. left. exists d, revision. cbn zeta.
      split; [reflexivity|]. split; [exact Dn|]. split; [exact Ad|]. split; [exact As|].
      split; [exact (written_place _ _ _ _ _ Fp (context_differs x f) As) | lia].
    + rewrite (proj1 (settled_unchanged beyond (store_before x) p f (under f (context_before x)) (host_depth x) t M Em) _).
      eexists. split; [reflexivity|]. split; [reflexivity|].
      cbn [through extends_in_place memory next]. fold n. split; [lia|]. exists M. split; [exact Ho|]. right. exists e.
      split; [reflexivity|]. split; [reflexivity | exact Fp].
  - destruct Ends as (Sf & Fo & Ln & Ho & _). apply (handed_below x g f (memory t) Hx) in Ho as (M & Em & Ho & Fp). fold p in Fp.
    cbn [loan store_before with_loan next] in Ln. fold n in Ln.
    rewrite (proj2 (settled_unchanged beyond (store_before x) p f (under f (context_before x)) (host_depth x) t M Em) _).
    eexists. split; [reflexivity|]. split; [reflexivity|].
    cbn [extends_in_place memory next]. fold n. split; [exact Sf|]. split; [exact Fo|]. split; [lia|]. split; [exact Ho | exact Fp].
Qed.
Theorem lent_define_refines : forall beyond x g f k,
  lendable x g f -> is_loan x g f -> extends_in_place beyond x g f (lent_define beyond x g k).
Proof.
  intros beyond x g f k Hx L. unfold lent_define. rewrite (lent_define_is beyond x g f _ _ Hx L).
  destruct (kernel_at _ _ _ _ _ _) as [o|] eqn:Run; [|exact I].
  destruct (return_to_place beyond x g f o Hx (loan_ends x g f k o Hx L Run)) as (out & -> & _ & Result).
  exact Result.
Qed.

(* It ends at some depth, and at that depth however much more is given. *)
Lemma gives_back : forall beyond p f v c d s, (exists t g, give_back beyond p f v c d s = Some (Returned t g)) \/
  give_back beyond p f v c d s = Some Undefined.
Proof.
  intros beyond p f v c d s. unfold give_back. destruct (lookup (root c) (memory s)) as [k|]; [|right; reflexivity].
  destruct (_ && _); [left; do 2 eexists; reflexivity|]. unfold chain, store.
  destruct (assign _ _ _ _) as [m|]; [left; do 2 eexists; reflexivity | right; reflexivity].
Qed.
Lemma ended_ends : forall n o, o <> None -> ended n o <> None.
Proof.
  intros n o N. destruct o as [[t r|t e| |]|]; try discriminate; [| |exact N]; cbn [ended]; destruct (release n t); discriminate.
Qed.
Lemma settled_ends : forall beyond s p f v d o, o <> None -> settled beyond s p f v d o <> None.
Proof.
  intros beyond s p f v d o N. destruct o as [[t r|t e| |]|]; try discriminate; [| |exact N];
    unfold settled; apply ended_ends; unfold chain;
    destruct (gives_back beyond p f v (at_cell (next s)) d t) as [(u & g & ->)| ->]; discriminate.
Qed.
Theorem lent_define_terminates : forall beyond x g f, lendable x g f -> is_loan x g f ->
  exists d, forall more,
    lent beyond (kernel (host x)) define_point [RLoc (reached_by x g); definition_argument x] (d + more)%nat (store_before x) <> None.
Proof.
  intros beyond x g f Hx L. destruct (NativeKernelDefinitionRefinement.source_definition_terminates _ (loan_extendable x g f Hx L)) as [d E].
  exists d. intros more. rewrite (lent_define_is beyond x g f _ _ Hx L). apply settled_ends. exact (E more).
Qed.

(* ------------------------------------------------------------------------ *)
(* What it leaves.                                                           *)

Lemma same_context : forall f g ds ds' r r', under f (enc_context ds r) = under g (enc_context ds' r') -> enc_context ds r = enc_context ds' r'.
Proof.
  intros f g ds ds' r r' E. unfold enc_context, under in *. injection E as _ D R. rewrite D, R. reflexivity.
Qed.
Lemma some_same : forall (v w : value), Some v = Some w -> v = w.
Proof. intros v w E. congruence. Qed.
(* What the call leaves at the caller's place is, but for its name, what define
   left in the object lent. *)
Lemma lent_define_left : forall beyond x g f k after r, lendable x g f -> is_loan x g f ->
  lent_define beyond x g k = Some (Returned after r) ->
  exists t r0 ds revision h, let deep := Nat.max k (host_depth x) in
    kernel_at (host x) deep define_point [RLoc (context_place (loan x g f)); definition_argument (loan x g f)] deep
      (store_before (loan x g f)) = Some (Returned t r0) /\
    fetch (memory t) (context_place (loan x g f)) = Some (enc_context ds revision) /\
    fetch (memory after) (reached_by x g) = Some (under h (enc_context ds revision)).
Proof.
  intros beyond x g f k after r Hx L Run. unfold lent_define in Run. rewrite (lent_define_is beyond x g f _ _ Hx L) in Run.
  destruct (kernel_at _ _ _ _ _ _) as [o|] eqn:Inner; [|discriminate Run]. pose proof (loan_ends x g f k o Hx L Inner) as Ends.
  pose proof (kernel_at_level _ _ _ _ _ _ _ (Nat.max k (host_depth x)) Inner (Nat.le_max_l _ _) (Nat.le_max_r _ _)) as Inner'.
  pose proof Hx as (B & F & _). pose proof (fetch_root _ _ _ _ F B) as Lp.
  assert (Np : root (reached_by x g) <> next (store_before x)) by lia.
  destruct o as [t r0|t e| |]; cbn [extends_well] in Ends; try contradiction.
  - destruct Ends as (_ & M' & Ho & Ends). apply (handed_below x g f M' Hx) in Ho as (M & -> & Ho & Fp).
    destruct Ends as [(d & revision & g0 & v & g' & v' & -> & _ & _ & _ & Ps & Em & Fl & _)|(e & -> & Em & Fl)].
    + cbn [loan context_cell context_path path_set] in Ps, Em. injection Ps as <-. cbn [update] in Em. rewrite Nat.eqb_refl in Em.
      change (context_definitions (loan x g f)) with (context_definitions x) in Em, Fl.
      set (w := enc_context (context_definitions x ++ [d]) (Some revision)) in *.
      destruct (NativeKernelDefine.assign_some false M _ _ (under (renewed beyond f) w) Fp (context_differs x f)) as [c As].
      pose proof (proj1 (settled_changed beyond (store_before x) _ f (under f (context_before x)) (host_depth x) t g' w M _ Np Em
        (or_intror (more_definitions x d revision)) As) (RVal (VExp RUnit (RClass C_CoreError) true VUnit))) as Is.
      assert (Same : after = State (update (root (reached_by x g)) c M) (next t)) by congruence. rewrite Same.
      do 5 eexists. split; [exact Inner'|]. split; [exact Fl | exact (written_place _ _ _ _ _ Fp (context_differs x f) As)].
    + pose proof (proj1 (settled_unchanged beyond (store_before x) (reached_by x g) f (under f (context_before x)) (host_depth x) t M Em)
        (RVal (VExp RUnit (RClass C_CoreError) false e))) as Is.
      assert (Same : after = State M (next t)) by congruence. rewrite Same.
      do 5 eexists. split; [exact Inner'|]. split; [exact Fl | exact Fp].
  - exfalso. destruct Ends as (_ & _ & _ & Ho & _). apply (handed_below x g f (memory t) Hx) in Ho as (M & Em & _).
    rewrite (proj2 (settled_unchanged beyond (store_before x) (reached_by x g) f (under f (context_before x)) (host_depth x) t M Em) e) in Run.
    discriminate Run.
Qed.
(* As builds_more says of an object: whatever the Context holds after the call,
   whether it was extended or refused, was built by define. *)
Theorem lent_define_builds : forall beyond x g f k after r h ds revision,
  lendable x g f -> is_loan x g f -> define_builds (context_definitions x) ->
  lent_define beyond x g k = Some (Returned after r) ->
  fetch (memory after) (reached_by x g) = Some (under h (enc_context ds revision)) ->
  define_builds ds.
Proof.
  intros beyond x g f k after r h ds revision Hx L Built Run After.
  destruct (lent_define_left beyond x g f k after r Hx L Run) as (t & r0 & ds0 & revision0 & h0 & Inner & Left & There).
  rewrite After in There. apply some_same, same_context in There. rewrite <- There in Left.
  pose proof (loan_extendable x g f Hx L) as Hl. destruct x as [E low deep s a path cs rev id name Ps Rt body arg].
  exact (builds_more (loan (Extension E low (Nat.max k deep) s a path cs rev id name Ps Rt body arg) g f) t r0 ds revision
    Built (fun _ => Hl) Inner Left).
Qed.

(* ------------------------------------------------------------------------ *)
(* The other calls of define, and the next one.                              *)

Lemma plain_define_is : forall x call beyond d, extendable x ->
  lent beyond call define_point [RLoc (context_place x); definition_argument x] d (store_before x) =
  call define_point [RLoc (context_place x); definition_argument x] d (store_before x).
Proof.
  intros x call beyond d (_ & F & _ & Arg & _).
  apply lent_nothing.
  - assert (A : loans (memory (store_before x)) [definition_argument x] = []).
    { destruct (definition_argument x) as [w|q|q]; [reflexivity| |];
        [pose proof (argument_reads _ _ _ (or_introl Arg)) as R | pose proof (argument_reads _ _ _ (or_intror Arg)) as R];
        cbn [loans]; rewrite R; reflexivity. }
    set (p := context_place x) in *.
    change (loans (memory (store_before x)) [RLoc p; definition_argument x]) with
      (let ls := loans (memory (store_before x)) [definition_argument x] in
       match fetch (memory (store_before x)) p with
       | Some v => if is_lent p v && negb (existsb (fun l => place_same p (fst l)) ls) then (p, v) :: ls else ls
       | None => ls end).
    rewrite A, F. reflexivity.
  - constructor; [exact I|]. constructor; [|constructor]. destruct (definition_argument x) as [w|q|q]; try exact I.
    pose proof (Arg 0%nat) as E. cbn [read] in E. unfold ret in E. injection E as ->. intros h K. discriminate K.
Qed.

Theorem lent_or_plain : forall beyond x g f, f <> F_revision ->
  is_loan x g f \/
  (reached_by x g = context_place x /\ f = F_definitions /\ (lendable x g f -> extendable x /\ forall k,
     lent_define beyond x g k =
       kernel_at (host x) k define_point [RLoc (context_place x); definition_argument x] (host_depth x) (store_before x))).
Proof.
  intros beyond x g f N. destruct (is_lent (reached_by x g) (under f (context_before x))) eqn:L; [left; exact L|]. right.
  unfold is_lent in L. rewrite (context_named x f N) in L. destruct (Pos.eqb_spec f F_definitions) as [->|]; [|discriminate L].
  destruct g as [g|]; [discriminate L|]. split; [reflexivity|]. split; [reflexivity|]. intros Hx.
  split; [exact Hx|]. intro k. exact (plain_define_is x (kernel_at (host x) k) beyond (host_depth x) Hx).
Qed.
Theorem later_is_lent : forall beyond x g f, past_names kernel_names beyond -> is_loan x g (renewed beyond f).
Proof.
  intros beyond x g f P. destruct (renewed_not_first beyond f P) as [N1 N2]. unfold is_loan, is_lent.
  rewrite (context_named x _ N2). apply Pos.eqb_neq in N1. rewrite N1. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* A Context given its own definition.                                       *)

Lemma held_is_found : forall ds i d, nth_error ds i = Some d -> replay_lookup (rows_of ds) (def_id d) <> None.
Proof.
  intros ds. induction ds as [|e ds IH]; intros i d H; [destruct i; discriminate H|]. cbn [rows_of map replay_lookup].
  destruct (Nat.eqb_spec (def_id d) (def_id e)) as [_|N]; [discriminate|].
  destruct i as [|i]; cbn [nth_error] in H; [injection H as ->; destruct (N eq_refl) | exact (IH i d H)].
Qed.
(* The place of the i-th definition of the Context, as a place found by a
   lookup has it. *)
Definition own_definition (x : extension) (g : option nat) (f : sym) (i : nat) : place :=
  Place (context_cell x) g (context_path x ++ [PField f; PIdx i]).
Lemma own_argument : forall x g h f i d, lendable x g f -> definition_argument x = RLoc (own_definition x h f i) ->
  nth_error (context_definitions x) i = Some d ->
  given_definition x = enc_definition d /\
  definition_argument (loan x g f) = RLoc (Place (next (store_before x)) (Some 0%nat) [PField F_definitions; PIdx i]).
Proof.
  intros x g h f i d (B & F & A & Arg & _) D H. rewrite D in Arg. pose proof (argument_reads _ _ _ (or_introl Arg)) as R.
  pose proof (path_read _ _ _ _ _ _ F R eq_refl eq_refl) as G. split.
  - unfold context_before, enc_context, under in G. cbn [path_get step_get field_get] in G. rewrite Pos.eqb_refl in G.
    cbn [path_get step_get] in G. rewrite nth_error_map, H in G. cbn [option_map path_get] in G. symmetry. exact (some_same _ _ G).
  - cbn [loan definition_argument]. rewrite D. unfold for_loan. cbn [first_named through].
    rewrite (carried_inside _ (reached_by x g) f (at_cell (next (store_before x))) F_definitions _ [PField f; PIdx i] _ _
      (loan_below (store_before x) _ _ _ B R) eq_refl eq_refl (loan_there _ _)).
    cbn [renamed]. rewrite Pos.eqb_refl. reflexivity.
Qed.
(* C++ copies the argument before the body runs, so the reference may lead into
   the vector the body pushes to. The definition is held already: the call
   refuses it, or finds no storage, and changes nothing. *)
Theorem lent_define_own : forall beyond x g h f i d k, lendable x g f -> is_loan x g f ->
  definition_argument x = RLoc (own_definition x h f i) -> nth_error (context_definitions x) i = Some d ->
  match lent_define beyond x g k with
  | None => True
  | Some (Returned after r) =>
      (exists e, r = RVal (VExp RUnit (RClass C_CoreError) false e)) /\ memory after = memory (store_before x)
  | Some (Raised after e) => storage_failure e = true /\ memory after = memory (store_before x)
  | Some Undefined => False
  | Some Terminated => False
  end.
Proof.
  intros beyond x g h f i d k Hx L D H. destruct (own_argument x g h f i d Hx D H) as [Same _].
  pose proof (lent_define_refines beyond x g f k Hx L) as W. destruct (lent_define beyond x g k) as [[t r|t e| |]|]; try exact W.
  - destruct W as (_ & M & Ho & W). unfold handed_over in Ho. rewrite D in Ho. subst M.
    destruct W as [(d' & revision & _ & Dn & Ad & _)|(e & -> & Em & _)]; [|split; [exists e; reflexivity | exact Em]].
    exfalso. destruct Dn as (Id & _). cbn [admits] in Ad. destruct Ad as (New & _). rewrite Id in New.
    assert (E : given_id x = def_id d).
    { apply (f_equal (fun v => match v with VObj _ ((_, VObj _ [(_, VInt _ z)]) :: _) => z | _ => 0%Z end)) in Same.
      unfold given_definition, definition_object, enc_definition in Same. exact (Nat2Z.inj _ _ Same). }
    rewrite E in New. exact (held_is_found _ _ _ H New).
  - destruct W as (Sf & _ & _ & Ho & _). unfold handed_over in Ho. rewrite D in Ho. split; [exact Sf | exact Ho].
Qed.
