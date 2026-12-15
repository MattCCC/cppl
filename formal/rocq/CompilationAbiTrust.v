(* The ABI observations are compared structurally and associated with the
   exact exported symbol. The compiler backend and the extraction of ABI
   facts remain separate semantic boundaries. *)
From Stdlib Require Import List String Bool Arith NArith Lia.
From CppL Require Import RefinementWire RefinementWireEquality CompilationReplay
  CompilationCoverage CompilationErasure CompilationSnapshotSchema EvidenceReplay ReplayInventory.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b)) (at level 100, a at next level, right associativity).
Module CompilationAbiTrust.
Module WireField := CompilationSnapshotSchema.Field.
Import CompilationReplay CompilationCoverage.
Definition eqd := WireEquality.equal.
Definition empty_field tag i d := match field tag i d with Some (DList []) => true | _ => false end.
Definition no_field tag i d := match field tag i d with Some DNone => true | _ => false end.
Definition true_field tag i d := match field tag i d with Some (DBool true) => true | _ => false end.
Definition false_field tag i d := match field tag i d with Some (DBool false) => true | _ => false end.
Definition same_field fuel tag i tag' j a b := match field tag i a,field tag' j b with
  | Some x,Some y => eqd fuel x y | _,_ => false end.
Lemma same_field_sound : forall fuel t i u j a b,
  same_field fuel t i u j a b = true -> exists x, field t i a = Some x /\ field u j b = Some x.
Proof.
  intros fuel t i u j a b E. unfold same_field in E.
  destruct (field t i a) as [x|] eqn:A; [|discriminate].
  destruct (field u j b) as [y|] eqn:B; [|discriminate].
  apply WireEquality.equal_sound in E. subst. eauto.
Qed.
Definition nonempty_text d := match bytes d with Some s => negb (String.eqb s EmptyString) | None => false end.
Definition abi_pair_ok fuel p := match fields "AbiPair" p with
  | Some [symbol;link1;link2;DList first;DList second] =>
      nonempty_text symbol && nonempty_text link1 && eqd fuel link1 link2 &&
      negb (Nat.eqb (List.length first) 0) && WireEquality.equal_list (eqd fuel) first second
  | _ => false end.
Theorem abi_pair_exact : forall fuel p, abi_pair_ok fuel p = true ->
  exists symbol linkage facts, p = DRecord "AbiPair" [symbol;linkage;linkage;DList facts;DList facts] /\
  nonempty_text symbol = true /\ nonempty_text linkage = true /\ facts <> [].
Proof.
  intros fuel p E. unfold abi_pair_ok in E.
  destruct (fields "AbiPair" p) as [fs|] eqn:T; [|discriminate].
  apply fields_exact in T. subst p.
  destruct fs as [|symbol [|a [|b [|x [|y [|extra rest]]]]]]; try discriminate;
    try solve [repeat match type of E with context[match ?v with _ => _ end] => destruct v; try discriminate E end].
  destruct x as [|xs| | | | | |]; try discriminate;
  destruct y as [|ys| | | | | |]; try discriminate.
  repeat rewrite andb_true_iff in E. destruct E as [[[[S L] B] N] F].
  apply WireEquality.equal_sound in B. subst b.
  apply WireEquality.equal_list_sound in F; [subst ys|apply WireEquality.equal_sound].
  exists symbol,a,xs. repeat split; auto. intros ->. discriminate.
Qed.
Definition export_matches fuel entry pair :=
  same_field fuel "AEntry" WireField.AEntry.symbol "AbiPair" WireField.AbiPair.symbol entry pair &&
  same_field fuel "AEntry" WireField.AEntry.linkage "AbiPair" WireField.AbiPair.analysis_linkage entry pair.
Definition abi_inventory fuel exports pairs :=
  ids_unique fuel "AEntry" WireField.AEntry.symbol exports && ids_unique fuel "AbiPair" WireField.AbiPair.symbol pairs &&
  forallb (abi_pair_ok fuel) pairs && bijective_match (export_matches fuel) exports pairs.
Theorem abi_inventory_covers : forall fuel exports pairs entry,
  abi_inventory fuel exports pairs = true -> In entry exports ->
  exists pair symbol linkage facts,
    In pair pairs /\ pair = DRecord "AbiPair" [symbol;linkage;linkage;DList facts;DList facts] /\
    field "AEntry" WireField.AEntry.symbol entry = Some symbol /\ field "AEntry" WireField.AEntry.linkage entry = Some linkage /\ facts <> [].
Proof.
  intros fuel exports pairs entry E I. unfold abi_inventory in E.
  repeat rewrite andb_true_iff in E. destruct E as [[[_ _] OK] B].
  destruct (bijection_forward _ _ _ _ B I) as [pair [P [M _]]].
  pose proof (proj1 (forallb_forall _ _) OK pair P) as V.
  apply abi_pair_exact in V as [symbol [linkage [facts [D [_ [_ N]]]]]].
  unfold export_matches in M. apply andb_true_iff in M as [S L].
  apply same_field_sound in S as [s [A B']]. apply same_field_sound in L as [l [C D']].
  subst pair. cbn [field fields] in B',D'. inversion B'; inversion D'; subst.
  eauto 10.
Qed.
Definition check_abi fuel snapshot := match get_list "Compilation" WireField.Compilation.exports snapshot,get_list "Compilation" WireField.Compilation.abi snapshot with
  | Some exports,Some pairs => abi_inventory fuel exports pairs | _,_ => false end.
(* The left ABI record must itself refer to the resolved analysis function,
   rather than to an arbitrary pair of equal strings. *)
Definition pair_analysis_match fuel pair function_ :=
  same_field fuel "AbiPair" WireField.AbiPair.symbol "CFunction" WireField.CFunction.usr pair function_ &&
  same_field fuel "AbiPair" WireField.AbiPair.analysis_linkage "CFunction" WireField.CFunction.linkage_name pair function_ &&
  match field "AbiPair" WireField.AbiPair.analysis pair,field "CFunction" WireField.CFunction.abi_snapshot function_ with
  | Some facts,Some (DSome actual) => eqd fuel facts actual | _,_ => false end.
(* A function declared again is listed once per declaration. Every entry of
   the symbol must agree, so no choice among them can matter. *)
Definition pair_names fuel pair function_ :=
  same_field fuel "AbiPair" WireField.AbiPair.symbol "CFunction" WireField.CFunction.usr pair function_.
Definition analysis_abi_bound fuel unit pairs := match get_list "CTranslationUnit" WireField.CTranslationUnit.functions unit with
  | Some fs => forallb (fun pair => existsb (pair_analysis_match fuel pair) fs &&
      forallb (fun f => negb (pair_names fuel pair f) || pair_analysis_match fuel pair f) fs) pairs
  | None => false end.
Theorem analysis_declarations_agree : forall fuel unit pairs fs pair f,
  get_list "CTranslationUnit" WireField.CTranslationUnit.functions unit = Some fs ->
  analysis_abi_bound fuel unit pairs = true -> In pair pairs -> In f fs -> pair_names fuel pair f = true ->
  pair_analysis_match fuel pair f = true.
Proof.
  intros fuel unit pairs fs pair f F E P I N. unfold analysis_abi_bound in E. rewrite F in E.
  pose proof (proj1 (forallb_forall _ _) E pair P) as A. cbv beta in A. apply andb_true_iff in A as [_ A].
  pose proof (proj1 (forallb_forall _ _) A f I) as B. cbv beta in B. now rewrite N in B.
Qed.
Theorem analysis_abi_bound_exact : forall fuel unit pairs fs pair,
  get_list "CTranslationUnit" WireField.CTranslationUnit.functions unit = Some fs -> analysis_abi_bound fuel unit pairs = true -> In pair pairs ->
  exists f symbol linkage facts, In f fs /\
    field "AbiPair" WireField.AbiPair.symbol pair = Some symbol /\ field "CFunction" WireField.CFunction.usr f = Some symbol /\
    field "AbiPair" WireField.AbiPair.analysis_linkage pair = Some linkage /\ field "CFunction" WireField.CFunction.linkage_name f = Some linkage /\
    field "AbiPair" WireField.AbiPair.analysis pair = Some facts /\ field "CFunction" WireField.CFunction.abi_snapshot f = Some (DSome facts).
Proof.
  intros fuel unit pairs fs pair F E P. unfold analysis_abi_bound in E. rewrite F in E.
  apply forallb_forall with (x:=pair) in E; auto. apply andb_true_iff in E as [E _].
  apply existsb_exists in E as [f [I M]]. unfold pair_analysis_match in M.
  repeat rewrite andb_true_iff in M. destruct M as [[A B] C].
  apply same_field_sound in A as [symbol [A A']]. apply same_field_sound in B as [linkage [B B']].
  destruct (field "AbiPair" WireField.AbiPair.analysis pair) as [facts|] eqn:D; [|discriminate].
  destruct (field "CFunction" WireField.CFunction.abi_snapshot f) as [obs|] eqn:O; [|discriminate].
  destruct obs as [| | |actual| | | |]; try discriminate.
  apply WireEquality.equal_sound in C. subst actual. eauto 12.
Qed.
Definition check_target fuel snapshot unit :=
  same_field fuel "Compilation" WireField.Compilation.target "CTranslationUnit" WireField.CTranslationUnit.target snapshot unit &&
  false_field "CTranslationUnit" WireField.CTranslationUnit.has_errors unit.
Definition check_analysis fuel snapshot := match field "Compilation" WireField.Compilation.resolved_ast snapshot,get_list "Compilation" WireField.Compilation.abi snapshot with
  | Some unit,Some pairs => check_target fuel snapshot unit && analysis_abi_bound fuel unit pairs
  | _,_ => false end.
Theorem target_matches_analysis : forall fuel snapshot unit,
  check_target fuel snapshot unit = true -> exists target,
  field "Compilation" WireField.Compilation.target snapshot = Some target /\ field "CTranslationUnit" WireField.CTranslationUnit.target unit = Some target /\
  field "CTranslationUnit" WireField.CTranslationUnit.has_errors unit = Some (DBool false).
Proof.
  intros fuel snapshot unit E. unfold check_target in E. apply andb_true_iff in E as [T F].
  apply same_field_sound in T as [target [A B]]. unfold false_field in F.
  destruct (field "CTranslationUnit" WireField.CTranslationUnit.has_errors unit) as [d|] eqn:D; [|discriminate].
  destruct d; try discriminate. destruct b; try discriminate. eauto 10.
Qed.
Definition strict_claim claim :=
  empty_field "OClaimClosure" WireField.OClaimClosure.premises claim && empty_field "OClaimClosure" WireField.OClaimClosure.unsafe claim &&
  empty_field "OClaimClosure" WireField.OClaimClosure.imported claim && empty_field "OClaimClosure" WireField.OClaimClosure.library claim &&
  empty_field "OClaimClosure" WireField.OClaimClosure.runtime claim && false_field "OClaimClosure" WireField.OClaimClosure.vacuous claim.
Definition strict_export entry :=
  empty_field "AEntry" WireField.AEntry.premises entry && empty_field "AEntry" WireField.AEntry.models entry &&
  empty_field "AEntry" WireField.AEntry.unsafe entry && empty_field "AEntry" WireField.AEntry.runtime entry && empty_field "AEntry" WireField.AEntry.depends entry.
Definition claim_matches fuel entry claim :=
  same_field fuel "AEntry" WireField.AEntry.symbol "OClaimClosure" WireField.OClaimClosure.symbol entry claim.
Definition strict_export_claim fuel claims entry :=
  strict_export entry && match select (claim_matches fuel entry) claims with
  | Some c => strict_claim c | None => false end.
Definition check_trust fuel snapshot := match field "Compilation" WireField.Compilation.closure snapshot,get_list "Compilation" WireField.Compilation.exports snapshot with
  | Some closure,Some exports =>
    match get_list "OTrustClosure" WireField.OTrustClosure.claims closure with
    | Some claims => empty_field "OTrustClosure" WireField.OTrustClosure.assumptions closure && empty_field "OTrustClosure" WireField.OTrustClosure.memory_assumptions closure &&
      empty_field "OTrustClosure" WireField.OTrustClosure.imports closure && empty_field "OTrustClosure" WireField.OTrustClosure.runtime_sites closure &&
      empty_field "OTrustClosure" WireField.OTrustClosure.faults closure && forallb strict_claim claims &&
      forallb (strict_export_claim fuel claims) exports
    | None => false end
  | _,_ => false end.
Lemma empty_field_exact : forall tag i d, empty_field tag i d = true -> field tag i d = Some (DList []).
Proof.
  intros tag i d E. unfold empty_field in E. destruct (field tag i d) as [x|]; try discriminate.
  destruct x; try discriminate. destruct l; try discriminate. reflexivity.
Qed.
Theorem strict_claim_has_no_dependencies : forall claim,
  strict_claim claim = true -> forall i, In i [4;5;7;9;10] -> field "OClaimClosure" i claim = Some (DList []).
Proof.
  intros claim E i I. unfold strict_claim in E. repeat rewrite andb_true_iff in E.
  destruct E as [[[[[A B] C] D] F] _]. simpl in I.
  repeat destruct I as [<-|I]; try contradiction; now apply empty_field_exact.
Qed.
Theorem strict_export_has_no_dependencies : forall entry,
  strict_export entry = true -> forall i, In i [8;9;10;11;12] -> field "AEntry" i entry = Some (DList []).
Proof.
  intros entry E i I. unfold strict_export in E. repeat rewrite andb_true_iff in E.
  destruct E as [[[[A B] C] D] F]. simpl in I.
  repeat destruct I as [<-|I]; try contradiction; now apply empty_field_exact.
Qed.
Theorem strict_export_claim_bound : forall fuel claims entry,
  strict_export_claim fuel claims entry = true -> exists c,
  In c claims /\ claim_matches fuel entry c = true /\ strict_claim c = true.
Proof.
  intros fuel claims entry E. unfold strict_export_claim in E. apply andb_true_iff in E as [_ E].
  destruct (select (claim_matches fuel entry) claims) as [c|] eqn:C; [|discriminate].
  apply select_sound in C as [I M]. eauto.
Qed.
Theorem check_trust_excludes_faults : forall fuel snapshot closure,
  field "Compilation" WireField.Compilation.closure snapshot = Some closure -> check_trust fuel snapshot = true ->
  field "OTrustClosure" WireField.OTrustClosure.faults closure = Some (DList []).
Proof.
  intros fuel snapshot closure C E. unfold check_trust in E. rewrite C in E.
  destruct (get_list "Compilation" WireField.Compilation.exports snapshot); try discriminate.
  destruct (get_list "OTrustClosure" WireField.OTrustClosure.claims closure); try discriminate.
  repeat rewrite andb_true_iff in E. destruct E as [[[[[[_ _] _] _] F] _] _]. now apply empty_field_exact.
Qed.
Definition unconditional_inventory expected := forallb (fun claim => match claim with
  | InventoryClaim _ [] _ false => true | _ => false end) (inventory_of_document expected).
Theorem unconditional_inventory_at : forall expected i name ps P trusted,
  unconditional_inventory expected = true ->
  nth_error (inventory_of_document expected) i = Some (InventoryClaim name ps P trusted) ->
  ps = [] /\ trusted = false.
Proof.
  intros expected i name ps P trusted E N. unfold unconditional_inventory in E.
  apply forallb_forall with (x:=InventoryClaim name ps P trusted) in E; [|eapply nth_error_In; eauto].
  destruct ps; destruct trusted; simpl in E; try discriminate; auto.
Qed.
Definition strict_snapshot fuel snapshot :=
  if CompilationSnapshotSchema.valid_snapshot fuel snapshot && CompilationCoverage.complete fuel snapshot &&
     CompilationErasure.check_snapshot snapshot && check_abi fuel snapshot && check_analysis fuel snapshot && check_trust fuel snapshot then
    docs <- CompilationReplay.reconstruct fuel snapshot ;;
    if unconditional_inventory (fst docs) then replay_bound_inventory (fst docs) (snd docs) else None
  else None.
Theorem strict_snapshot_checks : forall fuel snapshot results,
  strict_snapshot fuel snapshot = Some results ->
  CompilationSnapshotSchema.valid_snapshot fuel snapshot = true /\
  CompilationCoverage.complete fuel snapshot = true /\ CompilationErasure.check_snapshot snapshot = true /\
  check_abi fuel snapshot = true /\ check_analysis fuel snapshot = true /\ check_trust fuel snapshot = true /\
  exists expected actual, CompilationReplay.reconstruct fuel snapshot = Some (expected,actual) /\
    unconditional_inventory expected = true /\ replay_bound_inventory expected actual = Some results.
Proof.
  intros fuel snapshot results E. unfold strict_snapshot,RefinementWire.bind in E.
  destruct (_ && _ && _ && _ && _ && _) eqn:G; [|discriminate].
  repeat rewrite andb_true_iff in G. destruct G as [[[[[S C] R] A] B] T].
  destruct (CompilationReplay.reconstruct fuel snapshot) as [[expected actual]|] eqn:D; [|discriminate].
  simpl in E. destruct (unconditional_inventory expected) eqn:U; [|discriminate].
  repeat split; auto. eauto 8.
Qed.
End CompilationAbiTrust.
