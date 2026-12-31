(* A by-value parameter returned by its name. The ordinary machines
   read the value immediately before releasing the parameter. On the
   storage machine the implicit move runs the written constructor,
   then the destructor of the emptied parameter. *)
From Stdlib Require Import List String ZArith Arith.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding KernelEntry NativeObligations
  NativeSourceOctets NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLibrary NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree
  NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals NativeUnrSpecialValues
  NativeUnrSpecialStores NativeUnrSpecialCopy NativeUnrSpecialEffects NativeUnrSpecialMove
  NativeUnrSpecialEnd NativeUnrSpecialContext NativeUnrSpecialAcceptanceStorage
  NativeUnrSpecialAcceptance NativeUnrCapabilityMove NativeUnrOwnedPublication NativeUnrHost NativeUnrValueMoves NativeUnrRun.
From CppL Require NativeUnrProgram NativeUnrSpecialReturn NativeUnrMachine NativeUnrLibrary NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

Definition named name := SReturn (Some (EId name [])).

Definition returned_parameter s q x ty M :=
  (forall E d call sc u name env,
    resolved kernel_names sc u = Some ty -> is_reference u = false ->
    NativeCxxSemantics.declare kernel_names kernel_layout E sc u name (RMove q) env
      (fun e => NativeCxxSemantics.exec_stmt kernel_names kernel_global kernel_layout E
         kernel_tables call sc (ByValue ty) None e (named name) (fun _ => ret CNext)) d s =
    Some (Returned (State M (S (next s))) (CReturn (RVal x)))) /\
  forall E sc u name env k K,
    resolved kernel_names sc u = Some ty -> is_reference u = false ->
    A.comes E kernel_enter kernel_open
      (A.Running (NativeUnrSource.declare kernel_names kernel_layout kernel_marks sc u name
        (RMove q) env (fun e => NativeUnrSource.exec_stmt kernel_names kernel_global kernel_layout
          kernel_tables kernel_marks sc (ByValue ty) None e (named name) (fun _ => L.done CNext)) k) K s)
      (A.Running (k (CReturn (RVal x))) K (State M (S (next s)))).

Lemma named_parameter : forall s q x w ty M, value_shape ty x w ->
  parameter s q x ty M -> returned_parameter s q x ty M.
Proof.
  intros s q x w ty M Shape [Eval Run].
  pose proof (proj1 (shape_cast _ _ _ Shape)) as Cast.
  set (n := next s). set (t := A.born x (State M n)).
  assert (Read : forall d, NativeCxxMachine.load (at_cell n) d t = Some (Returned t x)).
  { intros d. unfold NativeCxxMachine.load. unfold t. cbn [A.born next memory].
    unfold at_cell. rewrite fetch_here. destruct Shape; reflexivity. }
  split.
  - intros E d call sc u name env Ty Val. rewrite Eval by assumption.
    unfold NativeCxxMachine.with_cell. cbn [next named NativeCxxSemantics.exec_stmt NativeCxxParser.assoc].
    rewrite String.eqb_refl. unfold chain. fold n. change (State ((n, Cell 0 x) :: M) (S n)) with t.
    rewrite Read. assert (Init : NativeCxxMachine.initialize E kernel_layout ty x d t = Some (Returned t x)).
    { destruct Shape; cbn [NativeCxxMachine.initialize]; rewrite Cast; reflexivity. }
    rewrite Init. cbn [ret release t A.born memory next]. rewrite Nat.eqb_refl. reflexivity.
  - intros E sc u name env k K Ty Val. eapply A.comes_trans; [exact (Run _ E kernel_enter kernel_open
      kernel_marks sc u name env _ k K Ty Val)|].
    cbn [named NativeUnrSource.exec_stmt NativeCxxParser.assoc]. rewrite String.eqb_refl.
    pose proof (NativeUnrProgram.realizes_leaving E kernel_enter kernel_names kernel_global
      kernel_layout kernel_tables kernel_marks 0 kernel_tabled sc name (at_cell n) t) as Leave.
    rewrite Read in Leave. unfold L.sequel.
    eapply A.comes_trans; [apply Leave|].
    assert (Init : forall j, L.initialize kernel_layout ty x j = j x).
    { intros j. destruct Shape; cbn [L.initialize]; rewrite Cast; reflexivity. }
    cbn beta. rewrite Init. eapply A.comes_one. intros pick.
    unfold t, n. cbn [L.done A.step A.perform release A.born next memory].
    rewrite Nat.eqb_refl. reflexivity.
Qed.

(* The statement interpreter already recognizes the name of a local
   object in a by-value return. Give its initialization operation the
   written members. A const xvalue still selects the copy constructor. *)
Fixpoint constant (u : cty) : bool :=
  match u with TyConst _ => true | TyPack t => constant t | _ => false end.

Definition return_ops batch T u :=
  let ops := B.real_ops kernel_layout B.kernel_shape batch T in
  let init ty r := NativeUnrSpecialSource.into kernel_written B.kernel_shape kernel_layout batch ty
    (match r with HMove l => if constant u then HLoc l else r | _ => r end) in
  B.Ops init (B.o_element ops) (B.o_obtain ops) (B.o_initialize ops)
    (B.o_truth ops) (B.o_combine ops) (B.o_unary ops) (B.o_compound ops)
    (B.o_assign ops) (B.o_cast ops) (B.o_arm ops) (B.o_order ops)
    (B.o_node ops) (B.o_fresh ops) (B.o_blank ops).

Definition named_body batch T sc p ty env :=
  B.exec_stmt kernel_names batch T (return_ops batch T (par_type p)) sc (ByValue ty) env
    (named (par_name p)) (fun _ => done HNext).

Lemma named_result : forall batch T sc p ty l env,
  named_body batch T sc p ty ((par_name p, B.BObj ty l) :: env) =
  (v <- NativeUnrSpecialSource.into kernel_written B.kernel_shape kernel_layout batch ty
    (if constant (par_type p) then HLoc l else HMove l) ; done (HReturn (HVal v))).
Proof.
  intros. cbn [named_body named B.exec_stmt NativeCxxParser.assoc]. rewrite String.eqb_refl. reflexivity.
Qed.

Lemma reference_result : forall batch T sc p ty l env,
  named_body batch T sc p ty ((par_name p, B.BLvalue ty l) :: env) =
  (v <- NativeUnrSpecialSource.into kernel_written B.kernel_shape kernel_layout batch ty
    (HLoc l) ; done (HReturn (HVal v))).
Proof.
  intros. cbn [named_body named B.exec_stmt B.eval B.name NativeCxxParser.assoc].
  rewrite String.eqb_refl. unfold B.name. cbn [NativeCxxParser.assoc]. rewrite String.eqb_refl. reflexivity.
Qed.

(* Keep the explicit expression as a second, independently evaluated
   spelling. Neither the parser nor the named return uses this call. *)
Definition moved_name name :=
  SReturn (Some (ECall (EId "std::move" []) [EId name []])).

Definition written_return x h l w empty points cells ty :=
  forall E batch T sc p env,
    htyped kernel_names [("T", i_key T)] sc (par_type p) = Some ty ->
    is_reference (par_type p) = false ->
    let run body := twp E kernel_special
      (NativeUnrSpecialSource.bind kernel_names kernel_written B.kernel_shape kernel_layout batch T
        sc p (HMove l) env body)
      h (fun ns u y => ns = [] /\ y = Normal (HReturn (HVal w)) /\
        received x h l w empty points cells u) in
    (constant (par_type p) = false -> run (named_body batch T sc p ty)) /\
    run (fun e => NativeUnrSpecialSource.exec_stmt kernel_names kernel_written
      B.kernel_shape kernel_table_assignment kernel_layout batch T sc (ByValue ty) e
      (moved_name (par_name p)) (fun _ => done HNext)).

Lemma local_result : forall N W F G layout batch T sc ty name l env,
  NativeUnrSpecialSource.exec_stmt N W F G layout batch T sc (ByValue ty)
    ((name, B.BObj ty l) :: env) (moved_name name) (fun _ => done HNext) =
  (v <- NativeUnrSpecialSource.into W F layout batch ty (HMove l) ; done (HReturn (HVal v))).
Proof.
  intros. cbn [moved_name NativeUnrSpecialSource.exec_stmt NativeUnrSpecialSource.eval].
  unfold NativeUnrSpecialSource.name. cbn [NativeCxxParser.assoc]. rewrite !String.eqb_refl. reflexivity.
Qed.

Lemma into_local : forall E batch ty x w h l, value_shape ty x w ->
  takeable w -> settled_at h l w ->
  twp E kernel_special
    (NativeUnrSpecialSource.into kernel_written B.kernel_shape kernel_layout batch ty (HMove l)) h
    (fun ns u y => ns = [] /\ y = Normal w /\ leaves l (left_by w) h u).
Proof.
  intros E batch ty x w h l Shape Tk Here.
  unfold NativeUnrSpecialSource.into. eapply twp_sequel.
  { cbn [NativeUnrSpecialLibrary.obtain].
    eapply twp_have; [exact Here|destruct Shape; reflexivity|]. exact (take_does E w Tk _ _ Here). }
  intros ns t y (-> & -> & Left).
  rewrite (proj2 (shape_cast _ _ _ Shape)). apply twp_done.
  exact (conj eq_refl (conj eq_refl Left)).
Qed.

Lemma return_storage : forall s q x h l w empty points cells ty,
  value_shape ty x w -> takeable w -> NoDup cells -> by_value s q x h l w empty points cells ty ->
  written_return x h l w empty points cells ty.
Proof.
  intros s q x h l w empty points cells ty Shape Tk Distinct [_ [Run _]] E batch T sc p env Ty Val run.
  assert (Both : forall body, (forall m, body ((par_name p, B.BObj ty m) :: env) =
      (v <- NativeUnrSpecialSource.into kernel_written B.kernel_shape kernel_layout batch ty (HMove m) ;
       done (HReturn (HVal v)))) -> run body).
  2: { split; [intro Mutable|]; apply Both; intro m.
       - now rewrite named_result, Mutable.
       - apply local_result. }
  intros body Rule. unfold run.
  assert (Decl : NativeCxxHeap.declared ty w = ty) by (destruct Shape; reflexivity).
  rewrite (bind_move _ batch T sc p l env _ ty Ty Val).
  eapply twp_sequel; [exact (Run E batch)|].
  intros ns t y (-> & -> & Left & Here & Empty & Rep & _). rewrite Decl.
  eapply twp_scoped; [reflexivity|].
  rewrite Rule.
  set (n := next (autos t)).
  eapply twp_sequel; [exact (into_local E batch ty x w _ _ Shape Tk (settled_top n 0 w 0 t eq_refl))|].
  intros ms z y (-> & -> & i & j & u & Put & ->).
  rewrite (putting_top n i 0 (left_by w) w 0 t eq_refl) in Put. injection Put as <-.
  apply twp_done.
  exists (j + 0), (left_by w), (i + 0), t. rewrite later_topped.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - exact (hollow_harmless E kernel_special _ (hollow_left w Tk)).
  - split; [reflexivity|]. split; [reflexivity|].
    apply received_from; [exact Distinct|apply leaves_later, Left|apply settled_later, Here|exact Empty|exact Rep].
Qed.

Definition returned_by_name s q x h l w empty points cells ty :=
  (exists M, moved_at s q x M /\ returned_parameter s q x ty M) /\
  written_return x h l w empty points cells ty.

Theorem stored_return : forall s q x h l w points cells ty,
  value_shape ty x w -> fetch (memory s) q = Some x -> settled_at h l w ->
  stands points (memory (blocks h)) x w cells -> movable x = true -> NoDup cells ->
  returned_by_name s q x h l w (left_by w) points cells ty.
Proof.
  intros s q x h l w points cells ty Shape F S Rep Mov Distinct.
  pose proof (stored_by_value s q x h l w points cells ty Shape F S Rep Mov Distinct) as Bound.
  split.
  - destruct Bound as [(M & Move & Param & _) _].
    exists M. exact (conj Move (named_parameter _ _ _ _ _ _ Shape Param)).
  - exact (return_storage _ _ _ _ _ _ _ _ _ _ Shape
      (lies_takeable _ _ _ _ _ (stands_lies _ _ _ _ _ Rep) Mov) Distinct Bound).
Qed.

Corollary context_return : forall s q h l points ds r,
  let x := enc_context ds r in
  fetch (memory s) q = Some x -> settled_at h l x ->
  returned_by_name s q x h l x (enc_context [] None) points [] (RClass C_Context).
Proof.
  intros s q h l points ds r x F Here.
  exact (stored_return s q x h l x points [] (RClass C_Context)
    (ObjectShape C_Context _ _ ltac:(discriminate)) F Here
    (inline_stands _ (inline_context ds r) points _) eq_refl (NoDup_nil _)).
Qed.

Definition publication_returns c result v :=
  forall h, exists P n z p, let r := revision c in
    result = RVal (wrapped true (payload P r true)) /\
    C.claim (payload P r true) = Some (v,r) /\
    enlarged n h z /\ (numbered h -> numbered z /\
      NativeUnrSpecialReturn.conversion (machine c) h n z P p r true) /\
    forall wrapper s q u l points,
      let x := wrapped wrapper (payload P r true) in
      let w := wrapped wrapper (C.acceptance_object p r true) in
      let cells := seq (next (blocks h)) n in
      fetch (memory s) q = Some x -> settled_at u l w ->
      (forall i, In i cells -> lookup i (memory (blocks u)) = lookup i (memory (blocks z))) ->
      returned_by_name s q x u l w (wrapped wrapper C.emptied) points cells (result_type wrapper).

Theorem publication_return : forall c result v, publication c result v -> publication_returns c result v.
Proof.
  intros c result v Pub h.
  destruct (publication_move _ _ _ h Pub) as (P & n & z & p & Eq & Claim & G & N & Run).
  exists P, n, z, p. split; [exact Eq|]. split; [exact Claim|]. split; [exact G|]. split.
  - intros Nu. split; [exact (N Nu)|].
    exact (NativeUnrSpecialReturn.result_conversion (machine c) _ _ _ _ _ _ _ Nu G Run).
  - intros wrapper s q u l points x w cells F Here Same.
    replace (wrapped wrapper C.emptied) with (left_by w) by (destruct wrapper; reflexivity).
    apply stored_return; [destruct wrapper; constructor; discriminate|exact F|exact Here| |apply movable_payload|apply seq_NoDup].
    apply lies_stands. eapply lies_frame; [exact Same|].
    exact (stands_lies _ _ _ _ _ (proj1 (proj1 (Run wrapper (machine c)) false points))).
Qed.

(* The actual class names, including the result wrapper, select the
   by-value branches on both machines. *)
Definition argument_type u ty :=
  let sc := Scope [""] "" "" [] in
  resolved kernel_names sc u = Some ty /\ is_reference u = false /\ constant u = false /\
  forall T, htyped kernel_names [("T", i_key T)] sc u = Some ty.

Definition result_syntax (wrapper : bool) :=
  if wrapper then TyName "std::expected" [TyName "Acceptance" [];TyName "Rejection" []]
  else TyName "Acceptance" [].

Theorem capability_arguments :
  argument_type (TyName "Context" []) (RClass C_Context) /\
  forall wrapper, argument_type (result_syntax wrapper) (result_type wrapper).
Proof.
  split; [|intros []]; unfold argument_type; repeat split; reflexivity.
Qed.

Corollary source_returns : forall c im s es u t result v,
  start source_host source_octets entry_point s ->
  observe_arguments source_host s = Some (Check c im) ->
  NativeUnrTarget.path source_host s es u ->
  observe_exit source_host u = Some (Returned t result) -> verdict_of result = Publishes v ->
  publication c result v /\ owned c result v t /\ publication_returns c result v.
Proof.
  intros c im s es u t result v St Args Path Exit Verdict.
  destruct (source_result_owned _ _ _ _ _ _ _ _ St Args Path Exit Verdict) as [Pub Own].
  exact (conj Pub (conj Own (publication_return _ _ _ Pub))).
Qed.
