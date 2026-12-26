(* The provenance of a subobject is relative to the value passed by
   the caller. A reference can already have a path and a version at
   entry. Neither is part of the path inside the evidence. *)
From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeKernelEncoding NativeKernelRepresentation NativeKernelOpenObjects NativeKernelOpenCoverage
  NativeKernelArgumentOwners NativeKernelPublicStack NativeKernelOpenCaller NativeKernelSoundness
  NativeKernelAcceptance NativeKernelProgram NativeKernelSourceDispatch KernelEntry NativeObligations
  NativeUnrTarget NativeUnrHost NativeUnrMachine NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrAdaptive
  NativeUnrEntry NativeUnrBufferJoin NativeUnrBufferInput NativeUnrBufferCalls NativeUnrBufferLogic
  NativeUnrBufferEndpoint NativeUnrBufferStack NativeUnrBufferFactSource NativeUnrBufferClosures
  NativeUnrBufferProtection NativeUnrScope.
From CppL Require NativeUnrLibrary NativeCxxFrames NativeUnrRun NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.

Definition sourced i M p w :=
  fetch M p = Some w /\
  exists v route, evidence_of i = Some v /\ path_get route v = Some w.

Definition proof_at i M p := exists e, sourced i M p (enc_any_evid e).

(* This uses the caller's representation proof only for the closed
   encoding. No assumption that the walk passed is needed on CheckGap. *)
Lemma evidence_parameter : forall i v, owed i -> evidence_of i = Some v ->
  exists e r, v = enc_any_evid e /\ nth_error (arguments i) 2 = Some r /\
    below (next (store_at i)) (memory (store_at i)) /\ argument_is (store_at i) v r.
Proof.
  intros [c im|x|c im|x] v Ow Ev; try discriminate Ev; injection Ev as <-.
  - destruct (caller_supplied c im (proj1 Ow)) as (B & _ & _ & A & _ & _ & _ & R & _).
    apply lies_representable, evidence_fits in R.
    exists (any_of_evid (evidence c)), (evidence_argument c).
    exact (conj (eq_sym (proj2 (evid_is_open _ R))) (conj eq_refl (conj B A))).
  - destruct (open_caller_supplied c im (proj1 Ow)) as (B & _ & _ & A & _).
    exists (open_evidence c), (open_evidence_argument c).
    exact (conj eq_refl (conj eq_refl (conj B A))).
Qed.

Lemma installed_proof : forall i v r s, owed i -> evidence_of i = Some v ->
  nth_error (arguments i) 2 = Some r -> below (next s) (memory s) ->
  extends (memory (store_at i)) (memory s) ->
  let '(t,p) := install s r in proof_at i (memory t) p.
Proof.
  intros i v r s Ow Ev Arg B Ext.
  destruct (evidence_parameter _ _ Ow Ev) as (e & a & Eq & N & _ & A).
  rewrite Arg in N. injection N as <-. subst v.
  assert (Read : argument_is s (enc_any_evid e) r).
  { destruct (store_at i), s. exact (argument_later _ _ _ _ _ _ A Ext). }
  pose proof (installed _ _ _ B Read) as H. destruct (install s r) as [t p].
  destruct H as (_ & _ & _ & F). exists e. split; [exact F|].
  exists (enc_any_evid e), []. exact (conj Ev eq_refl).
Qed.

Lemma source_project : forall i M p q v w suffix,
  sourced i M p v -> fetch M q = Some w -> path_get suffix v = Some w ->
  sourced i M q w.
Proof.
  intros i M p q v w suffix [_ (u & route & E & H)] Read Part.
  split; [exact Read|]. exists u, (route ++ suffix). split; [exact E|].
  rewrite path_get_app, H. exact Part.
Qed.

Lemma source_field : forall i M p v f w, sourced i M p v ->
  step_get (PField f) v = Some w -> sourced i M (NativeCxxValue.member p f) w.
Proof.
  intros i M p v f w S Field.
  apply (source_project i M p _ v w [PField f] S (fetch_member _ _ _ _ _ (proj1 S) Field)).
  cbn [path_get]. now rewrite Field.
Qed.

Lemma source_part : forall i M p v st w c, sourced i M p v ->
  lookup (root p) M = Some c -> step_get st v = Some w ->
  sourced i M (extend (generation c) p st) w.
Proof.
  intros i M p v st w c S Look Field.
  apply (source_project i M p _ v w [st] S (fetch_extend _ _ _ _ _ _ Look (proj1 S) Field)).
  cbn [path_get]. now rewrite Field.
Qed.

Lemma source_stable : forall i M N p v, sourced i M p v ->
  lookup (root p) N = lookup (root p) M -> sourced i N p v.
Proof.
  intros i M N p v [F Origin] Same. split; [unfold fetch in *; now rewrite Same|exact Origin].
Qed.

(* The successful get_if uses Part, including the version installed by
   extend. The number of the alternative is obtained from the proof,
   independently of any ABI or guess about the position of the field. *)
Definition linear := RClass C_LinearArithmetic.
Definition selected M p q :=
  exists c n w, lookup (root p) M = Some c /\
    fetch M (NativeCxxValue.member p F_node) = Some (VAlt n w) /\
    has_type linear w = true /\
    q = extend (generation c) (NativeCxxValue.member p F_node) (PAlt n).

Lemma linear_rows : forall e n w, enc_any_evid_node e = VAlt n w ->
  has_type linear w = true -> exists xs, step_get (PField F_facts) w = Some (rows xs).
Proof.
  intros e n w Eq. destruct e; try discriminate Eq; injection Eq as <- <-;
    intro Tag; try discriminate Tag. eexists. reflexivity.
Qed.

Theorem selected_rows : forall i M p q, proof_at i M p -> selected M p q ->
  exists xs, sourced i M (NativeCxxValue.member q F_facts) (rows xs).
Proof.
  intros i M p q [e S] (c & n & w & Look & Node & T & ->).
  pose proof (source_field i M p _ F_node (enc_any_evid_node e) S eq_refl) as F.
  rewrite (proj1 F) in Node. injection Node as Eq.
  destruct (linear_rows e n w Eq T) as [xs Field]. exists xs.
  rewrite Eq in F.
  exact (source_field i M _ w _ _ (source_part i M _ _ (PAlt n) w c F Look
    (ltac:(cbn [step_get]; rewrite Nat.eqb_refl; reflexivity))) Field).
Qed.

Definition selecting p :=
  L.get_if linear (RVal (VPtr (Some (NativeCxxValue.member p F_node)))).

Theorem selection_steps : forall i pi sigma p q k K s,
  selected (memory s) p q ->
  along i pi (sigma, Running (selecting p k) K s)
    [Action Access; Action Access] (sigma, Running (k (RVal (VPtr (Some q)))) K s).
Proof.
  intros i pi sigma p q k K s (c & n & w & Look & Node & T & ->).
  assert (Live : current (NativeCxxValue.member p F_node) c = true).
  { unfold fetch in Node. cbn [NativeCxxValue.member root] in Node. rewrite Look in Node.
    destruct (current _ c) eqn:E; [reflexivity|discriminate]. }
  refine (along_app i pi _ [Action Access] _ [Action Access] _ _ _).
  - eapply along_one; [cbn [selecting L.get_if L.sequel L.read L.load L.done NativeUnrMachine.step perform];
      rewrite Node, T; reflexivity|reflexivity|intros; split; reflexivity].
  - eapply along_one; [cbn [L.sequel L.part L.done NativeUnrMachine.step perform];
      cbn [NativeCxxValue.member root]; rewrite Look, Live; reflexivity|reflexivity|intros; split; reflexivity].
Qed.

(* The tests between get_if and the declaration may allocate, return
   or throw. Preserve just the selected owner. Begin cannot shadow it
   because of the clock. The same proof applies to the pointer local. *)
Definition spares a e :=
  match e with ChangeCell _ q _ => a <> root q | EndCell b => a <> b | _ => True end.

Lemma assign_spares : forall b M p v N a,
  assign b M p v = Some N -> a <> root p -> lookup a N = lookup a M.
Proof.
  intros b M p v N a W Apart. unfold assign in W.
  destruct (lookup _ M) as [cl|] eqn:Look; [|discriminate].
  destruct (current _ _); [|discriminate]. destruct (path_set _ _ _); [|discriminate].
  injection W as <-. exact (NativeCxxFrames.update_other _ _ _ _ _ Look Apart).
Qed.

Lemma release_spares : forall b s t a, release b s = Some t ->
  a <> b -> lookup a (memory t) = lookup a (memory s).
Proof.
  intros b [M n] t a H Apart. unfold release in H. cbn [memory] in H.
  destruct M as [|[d c] M]; [discriminate|]. destruct (Nat.eqb_spec b d); [subst d|discriminate].
  injection H as <-. cbn [memory lookup]. now rewrite (proj2 (Nat.eqb_neq _ _) Apart).
Qed.

Definition cell_at a M x :=
  match O.store_of x with
  | Some s => lookup a (memory s) = lookup a M
  | None => True
  end.

Lemma cell_step : forall E enter open pick a M x ev y, cell_at a M x ->
  a < clock_of x -> NativeUnrMachine.step E enter open pick x = Some (ev,y) ->
  spares a ev -> cell_at a M y.
Proof.
  intros E enter open pick a M [c K s|ex K s|o] ev y Cell Bound Step;
    cbn [NativeUnrMachine.step] in Step; [| |discriminate];
    cbn [cell_at O.store_of] in Cell; cbn [clock_of] in Bound.
  - destruct c; cbn [perform] in Step;
      repeat match type of Step with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold wrong in Step; injection Step as <- <-; intro Away;
      cbn [cell_at O.store_of NativeUnrMachine.tick born memory]; try exact I; try exact Cell.
    + rewrite <- Cell. eapply assign_spares; eassumption.
    + cbn [lookup]. rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Bound)). exact Cell.
    + rewrite <- Cell. eapply release_spares; eassumption.
  - unfold unwind in Step.
    repeat match type of Step with context [match ?v with _ => _ end] => destruct v eqn:? end;
      unfold wrong in Step; injection Step as <- <-; intro Away;
      cbn [cell_at O.store_of]; try exact I; try exact Cell.
    rewrite <- Cell. eapply release_spares; eassumption.
Qed.

Lemma cell_course : forall i pi d es z,
  course drawing reply event count (stepping i) pi d es z ->
  forall a M, cell_at a M (snd d) -> a < count d -> Forall (spares a) es ->
  cell_at a M (snd z).
Proof.
  intros i pi d es z Steps. induction Steps as [d|[sigma x] ev y es z One Steps IH];
    intros a M Cell Bound Free; [exact Cell|].
  unfold on, stepping, pace in One. cbn [snd fst] in One.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[e u]|] eqn:St; [|discriminate].
  injection One as <- <-. inversion Free as [|? ? Away More]; subst.
  pose proof (cell_step _ _ _ _ _ _ _ _ _ Cell Bound St Away) as Keep.
  destruct (step_clock _ _ _ _ _ _ _ St) as [Lt|[_ [[Eq|Eq]|Eq]]].
  - exact (IH a M Keep (Nat.lt_trans _ _ _ Bound Lt) More).
  - subst u. inversion Steps; subst; [exact Keep|discriminate].
  - subst u. inversion Steps; subst; [exact Keep|discriminate].
  - apply (IH a M Keep); [unfold count; cbn [snd]; rewrite Eq; exact Bound|exact More].
Qed.

Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Definition arithmetic_test :=
  CDecl (TyPtr (TyConst TyAuto)) "arithmetic"
    (ECall (EId "std::get_if" [TyName "LinearArithmetic" []])
      [EUn UAddr (EMember (EId "proof" []) "node")]).

Fixpoint guards (s : stmt) : list condition :=
  match s with
  | SIf _ _ (CDecl t "arithmetic" expr) _ _ => [CDecl t "arithmetic" expr]
  | SSeq a b | SIf _ _ _ a b => guards a ++ guards b
  | SBlock a | STry a _ => guards a
  | _ => []
  end.

Theorem condition_text :
  match kernel_function 321 with
  | Some f => match fn_body f with Some s => guards s | _ => [] end
  | _ => [] end = [arithmetic_test].
Proof. vm_compute. reflexivity. Qed.

Definition testing env :=
  Text.test kernel_names kernel_global kernel_layout kernel_tables marks under_scope env arithmetic_test.

Definition test_tail env k r :=
  Text.declare kernel_names kernel_layout marks under_scope (TyPtr (TyConst TyAuto)) "arithmetic" r env
    (fun ls => match ls with
     | (_, (LObj _ p | LRef _ p)) :: _ =>
         L.sequel (Text.truth (casts kernel_tables) (RLoc p)) (k ls)
     | _ => L.fault (A:=control) Control
     end).

Definition test_names env p :=
  assoc "std::get_if" env = None /\ assoc "LinearArithmetic" env = None /\
  exists u, assoc "proof" env = Some (LRef u p).

Lemma test_selection : forall env p k, test_names env p ->
  testing env k = L.sequel (selecting p) (test_tail env k).
Proof.
  intros env p k (Fun & TypeName & u & ProofName).
  unfold testing, arithmetic_test. cbn [Text.test Text.eval].
  rewrite Fun.
  change (L.sequel
    (Text.type_arguments kernel_names under_scope env [TyName "LinearArithmetic" []]
      (fun us => L.operands false
        (Text.roles_in (Text.drops_self env)
          (Text.rests kernel_names kernel_global kernel_layout kernel_tables under_scope env)
          (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks under_scope env)
          [EUn UAddr (EMember (EId "proof" []) "node")])
        (Text.library_function kernel_layout "std::get_if" us))) (test_tail env k) = L.sequel (selecting p) (test_tail env k)).
  cbn [Text.type_arguments]. rewrite TypeName.
  unfold L.operands. cbn [Text.roles_in Text.drops_self L.in_turn L.act Text.operand_of Text.eval].
  unfold L.sequel, Text.variable_named. rewrite ProofName. reflexivity.
Qed.

Definition bound_pointer env p := ("arithmetic", LObj RPtr p) :: env.
Definition guard_events q := [Action Access; Action Access; BeginCell (VPtr (Some q)); Action Access].
Definition inside_guard sigma env (k : links -> bool -> L.prog control) (finish : control -> command) K s q : drawing :=
  let a := next s in
  (sigma, Running (k (bound_pointer env (at_cell a)) true (fun r => Leave (finish r)))
    (Automatic a :: K) (born (VPtr (Some q)) s)).

Theorem guarded : forall i pi sigma p q env k finish K s, test_names env p ->
  selected (memory s) p q ->
  along i pi (sigma, Running (testing env k finish) K s)
    (guard_events q) (inside_guard sigma env k finish K s q).
Proof.
  intros i pi sigma p q env k finish K s Names Select.
  rewrite (test_selection env p k Names). unfold L.sequel at 1.
  unfold guard_events. refine (along_app i pi _ [Action Access; Action Access] _
    [BeginCell (VPtr (Some q)); Action Access] _ (selection_steps i pi sigma p q _ K s Select) _).
  refine (along_app i pi _ [BeginCell (VPtr (Some q))]
    (sigma, Running (L.sequel (Text.truth (casts kernel_tables) (RLoc (at_cell (next s))))
      (k (bound_pointer env (at_cell (next s)))) (fun r => Leave (finish r)))
      (Automatic (next s) :: K) (born (VPtr (Some q)) s)) [Action Access] _ _ _).
  - eapply along_one; [reflexivity|reflexivity|intros; split; reflexivity].
  - eapply along_one; [cbn [L.sequel Text.truth L.read L.load NativeUnrMachine.step perform born memory]; rewrite fetch_auto_top;
      reflexivity|reflexivity|intros; split; reflexivity].
Qed.

Lemma course_led : forall i pi d es z,
  course drawing reply event count (stepping i) pi d es z ->
  forall G, led i G d -> exists H, led i H z.
Proof.
  intros i pi d es z Steps. induction Steps as [d|d e y es z One Steps IH]; intros G Run.
  - exists G. exact Run.
  - exact (IH _ (LedNext i G d _ e y Run One)).
Qed.

(* From a taken condition to the two consecutive statements. No
   equality of heaps at the two program points is required. *)
Theorem from_selection : forall i pi G sigma p q env k finish K s es tau kind current tail done Ks u d,
  owed i -> led i G (sigma, Running (testing env k finish) K s) ->
  test_names env p -> proof_at i (memory s) p -> selected (memory s) p q ->
  Forall (spares (root p)) es -> Forall (spares (next s)) es ->
  let names := bound_pointer env (at_cell (next s)) in
  let start := (tau, Running (opening kind current names tail done) Ks u) in
  course drawing reply event count (stepping i) pi (inside_guard sigma env k finish K s q) es start ->
  course drawing reply event count (stepping i) pi start (opening_events ++ reads) d ->
  from_facts i d.
Proof.
  intros i pi G sigma p q env k finish K s es tau kind current tail done Ks u d Ow Run
    Names ProofAt Select NoProof NoPtr names start Middle Last.
  destruct (frames_along _ _ _ Ow Run) as (H & (_ & _ & Bound & _) & _).
  pose proof (guarded i pi sigma p q env k finish K s Names Select) as First.
  destruct (proj2 First G Run) as (J & AtBody & _).
  destruct (course_led i pi _ es start Middle J AtBody) as [D AtStart].
  destruct (selected_rows _ _ _ _ ProofAt Select) as [xs Source].
  assert (Low : root p < next s).
  { destruct Select as (c & n & w & Look & _).
    exact (Bound _ (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Look))). }
  assert (Same : lookup (root p) (memory u) = lookup (root p) (memory s)).
  { refine (cell_course i pi _ _ _ Middle (root p) (memory s) _ _ _).
    - cbn [cell_at O.store_of inside_guard snd born memory lookup].
      now rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ Low)).
    - exact (Nat.lt_lt_succ_r _ _ Low).
    - exact NoProof. }
  assert (Ptr : fetch (memory u) (at_cell (next s)) = Some (VPtr (Some q))).
  { pose proof (cell_course i pi _ _ _ Middle (next s) (memory (born (VPtr (Some q)) s))
      eq_refl (Nat.lt_succ_diag_r _) NoPtr) as SamePtr.
    unfold start in SamePtr. cbn [cell_at O.store_of snd] in SamePtr.
    unfold fetch. cbn [root at_cell]. rewrite SamePtr. cbn [born memory lookup].
    now rewrite Nat.eqb_refl. }
  assert (Root : root q = root p) by (destruct Select as (c & n & w & _ & _ & _ & ->); reflexivity).
  rewrite <- Root in Same.
  destruct (source_stable _ _ (memory u) _ _ Source Same) as [Read (v & route & Ev & Path)].
  exists pi, tau, kind, current, names, tail, done, Ks, u, D, xs, v, route.
  split; [exact AtStart|]. split; [|exact (conj Ev (conj Path Last))].
  exists RPtr, (at_cell (next s)), q. exact (conj eq_refl (conj Ptr Read)).
Qed.

(* The remaining backwards coverage question is phrased at the
   condition. It needs no hypothesis on the type, size or contents of
   the vector, or on memory after the two tests inside the branch. *)
Definition selection_prefix i d :=
  exists pi G sigma p q env k finish K s es tau kind current tail done Ks u,
    let names := bound_pointer env (at_cell (next s)) in
    let start := (tau, Running (opening kind current names tail done) Ks u) in
    led i G (sigma, Running (testing env k finish) K s) /\
    test_names env p /\ proof_at i (memory s) p /\ selected (memory s) p q /\
    Forall (spares (root p)) es /\ Forall (spares (next s)) es /\
    course drawing reply event count (stepping i) pi (inside_guard sigma env k finish K s q) es start /\
    course drawing reply event count (stepping i) pi start (opening_events ++ reads) d.

Definition selection_sites := forall i sigma G p n k K s,
  owed i -> NativeUnrKernelMembers.fit (environment i) ->
  led i G (sigma,Running (Invoke 95 [RLoc p;n] k) K s) -> object_place G p ->
  selection_prefix i (sigma,Running (Invoke 95 [RLoc p;n] k) K s).

Theorem selected_sites : selection_sites -> reserve_sites.
Proof.
  intros Sites i sigma G p n k K s Ow Fit Run Obj.
  destruct (Sites _ _ _ _ _ _ _ _ Ow Fit Run Obj) as
    (pi & H & rho & a & q & env & body & finish & stack & first & es & tau &
     kind & current & tail & done & Ks & u & At & Names & ProofAt & Select & P & Q & Middle & Last).
  exact (from_selection i pi H rho a q env body finish stack first es tau kind current tail done Ks u _
    Ow At Names ProofAt Select P Q Middle Last).
Qed.

Theorem after_selection : protected -> selection_sites -> m7 host.
Proof. intros Protect Sites. exact (after_declaration Protect (selected_sites Sites)). Qed.
