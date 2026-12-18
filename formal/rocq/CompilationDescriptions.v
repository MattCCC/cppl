(* The descriptive fields of an observation: what a certificate says besides
   the goals it discharges. Each one that a structured record determines is
   recomputed from that record and compared, so a certified unit does not
   report an erasure that did not happen, a claim under another function's
   name, or a correctness label its body does not have. The compiler command
   and version, the rendered text of a contract and the digest of a statement
   have no second source in an observation: an entry must repeat the ones its
   contract records, and that record is an observation. *)
From Stdlib Require Import List String Bool Arith NArith Lia DecimalString.
From CppL Require Import RefinementWire RefinementWireEquality CompilationSnapshotSchema CompilationReplay
  CompilationCoverage CompilationErasure.
Import ListNotations RefinementWire CompilationErasure CompilationCoverage.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module CompilationDescriptions.
Module WireField := CompilationSnapshotSchema.Field.
(* The bytes erasure changed, newlines and bytes already blank aside. *)
Fixpoint altered erased directives pos (xs : list byte) : nat := match xs with
  | [] => 0
  | x::rest => (if N.eqb (erase_byte erased directives pos x) x then 0 else 1) + altered erased directives (S pos) rest end.
Definition counted n := DNat (N.of_nat n).
Definition written_bytes p := fold_right (fun l n => List.length (replacement l) + n) 0 (lowerings p).
Definition report_of p source := DRecord "ErasureReport"
  [counted (List.length (proof_spans p));counted (altered (proof_spans p) (directive_spans p) 0 source);
   counted (List.length (lowerings p));counted (written_bytes p);
   DBool true;DBool true;DBool true;DBool true;DBool true;DBool true].
Definition check_report fuel snapshot :=
  match field "Compilation" WireField.Compilation.source snapshot,field "Compilation" WireField.Compilation.erasure_plan snapshot,
        field "Compilation" WireField.Compilation.erasure snapshot with
  | Some original,Some metadata,Some recorded =>
    match raw_bytes original,decode_plan metadata with
    | Some source,Some p => WireEquality.equal fuel recorded (report_of p source)
    | _,_ => false end
  | _,_,_ => false end.
Theorem recorded_report_exact : forall fuel snapshot, check_report fuel snapshot = true ->
  exists original metadata source p,
  field "Compilation" WireField.Compilation.source snapshot = Some original /\ raw_bytes original = Some source /\
  field "Compilation" WireField.Compilation.erasure_plan snapshot = Some metadata /\ decode_plan metadata = Some p /\
  field "Compilation" WireField.Compilation.erasure snapshot = Some (report_of p source).
Proof.
  intros fuel snapshot E. unfold check_report in E.
  destruct (field "Compilation" WireField.Compilation.source snapshot) as [original|]; [|discriminate].
  destruct (field "Compilation" WireField.Compilation.erasure_plan snapshot) as [metadata|]; [|discriminate].
  destruct (field "Compilation" WireField.Compilation.erasure snapshot) as [recorded|]; [|discriminate].
  destruct (raw_bytes original) as [source|] eqn:S; [|discriminate].
  destruct (decode_plan metadata) as [p|] eqn:P; [|discriminate].
  apply WireEquality.equal_sound in E. subst recorded. exists original,metadata,source,p. auto.
Qed.
(* With no span erased, erasure changed nothing: a report cannot count a byte
   the plan does not account for. *)
Theorem unaltered_without_spans : forall directives xs pos, altered [] directives pos xs = 0.
Proof.
  intros directives xs. induction xs as [|x xs IH]; intro pos; [reflexivity|].
  cbn [altered]. unfold erase_byte,in_spans. cbn [existsb andb]. rewrite N.eqb_refl. simpl. apply IH.
Qed.
Theorem altered_at_most : forall erased directives xs pos, altered erased directives pos xs <= List.length xs.
Proof.
  intros erased directives xs. induction xs as [|x xs IH]; intro pos; cbn [altered List.length]; [lia|].
  specialize (IH (S pos)). destruct (N.eqb _ _); lia.
Qed.
Definition agree fuel x y := match x,y with
  | Some a,Some b => WireEquality.equal fuel a b | _,_ => false end.
Lemma agree_exact : forall fuel x y, agree fuel x y = true -> x = y /\ x <> None.
Proof.
  intros fuel [a|] [b|] E; simpl in E; try discriminate.
  apply WireEquality.equal_sound in E. subst b. split; [reflexivity|discriminate].
Qed.
(* A local contract is named as the function it belongs to. *)
Definition names_function fuel functions c :=
  match CompilationReplay.select (fun f => local_contract_match fuel f c) functions with
  | Some f => agree fuel (field "VFunction" WireField.VFunction.qualified_name f) (field "OContract" WireField.OContract.name c)
  | None => false end.
(* An obligation of a contract is named for its function, for one of its
   return paths or for the contract it calls, whichever its origin is. *)
Definition contract_text tag index d := match field tag index d with Some x => bytes x | None => None end.
Definition path_subject owner k := (owner ++ " path " ++ NilEmpty.string_of_uint (Nat.to_uint k))%string.
Definition call_subject owner callee := (owner ++ " -> " ++ callee)%string.
Definition contract_names contracts := flat_map (fun c =>
  match contract_text "OContract" WireField.OContract.name c with Some s => [s] | None => [] end) contracts.
Definition subject_of_origin names owner paths n s :=
  if Nat.eqb n 3 then existsb (fun callee => String.eqb s (call_subject owner callee)) names
  else if Nat.eqb n 4 then
    String.eqb s owner || existsb (fun k => String.eqb s (path_subject owner k)) (seq 1 paths)
  else String.eqb s owner.
Definition names_owner names owner paths (goals : list datum) index :=
  match natural index with
  | Some i => match nth_error goals i with
    | Some g => match origin g,contract_text "OObligation" WireField.OObligation.subject g with
      | Some n,Some s => subject_of_origin names owner paths n s | _,_ => false end
    | None => false end
  | None => false end.
Definition names_obligations names goals c :=
  match contract_text "OContract" WireField.OContract.name c with
  | Some owner => forallb (names_owner names owner (List.length (contract_indices c)) goals) (contract_indices c)
  | None => false end.
Theorem obligation_subject_exact : forall names goals c index owner,
  names_obligations names goals c = true -> contract_text "OContract" WireField.OContract.name c = Some owner ->
  In index (contract_indices c) -> exists i g n s,
  natural index = Some i /\ nth_error goals i = Some g /\ origin g = Some n /\
  contract_text "OObligation" WireField.OObligation.subject g = Some s /\
  subject_of_origin names owner (List.length (contract_indices c)) n s = true.
Proof.
  intros names goals c index owner E O I. unfold names_obligations in E. rewrite O in E.
  apply forallb_forall with (x:=index) in E; [|exact I]. unfold names_owner in E.
  destruct (natural index) as [i|] eqn:N; [|discriminate].
  destruct (nth_error goals i) as [g|] eqn:G; [|discriminate].
  destruct (origin g) as [n|] eqn:K; [|discriminate].
  destruct (contract_text "OObligation" WireField.OObligation.subject g) as [s|] eqn:S; [|discriminate].
  exists i,g,n,s. repeat split; assumption.
Qed.
(* A certified body evaluates for every argument its precondition admits, so
   its contract is one of total correctness. *)
Definition settled_total c :=
  match field "OContract" WireField.OContract.total c,field "OContract" WireField.OContract.unmeasured_loops c,
        field "OContract" WireField.OContract.recursion c,field "OContract" WireField.OContract.unsafe_regions c with
  | Some (DBool true),Some (DList []),Some (DList []),Some (DList []) => true
  | _,_,_,_ => false end.
Definition contract_described fuel functions names goals c :=
  if local_contract c then names_function fuel functions c && names_obligations names goals c && settled_total c else true.
(* A claim of the trust closure about a contract, and the interface entry
   another unit reads, describe the contract of the same symbol. *)
Definition local_symbol fuel symbol c := local_contract c && CompilationReplay.matches_field fuel "OContract" WireField.OContract.symbol symbol c.
Definition contract_claim d := match field "OClaimClosure" WireField.OClaimClosure.kind d with
  | Some (DNat 3%N) => true | _ => false end.
Definition claim_described fuel contracts claim :=
  if contract_claim claim then
    match field "OClaimClosure" WireField.OClaimClosure.symbol claim with
    | Some symbol => match CompilationReplay.select (local_symbol fuel symbol) contracts with
      | Some c => agree fuel (field "OClaimClosure" WireField.OClaimClosure.subject claim) (field "OContract" WireField.OContract.name c) &&
          agree fuel (field "OClaimClosure" WireField.OClaimClosure.total claim) (field "OContract" WireField.OContract.total c)
      | None => false end
    | None => false end
  else true.
Definition correctness_label total := match total with
  | Some (DBool true) => Some (DNat 0%N) | Some (DBool false) => Some (DNat 1%N) | _ => None end.
Definition stated d := match d with Some (DSome x) => Some x | _ => None end.
Definition entry_described fuel contracts entry :=
  match field "AEntry" WireField.AEntry.symbol entry with
  | Some symbol => match CompilationReplay.select (local_symbol fuel symbol) contracts with
    | Some c => agree fuel (field "AEntry" WireField.AEntry.name entry) (field "OContract" WireField.OContract.name c) &&
        agree fuel (field "AEntry" WireField.AEntry.correctness entry) (correctness_label (field "OContract" WireField.OContract.total c)) &&
        agree fuel (field "AEntry" WireField.AEntry.contract entry) (field "OContract" WireField.OContract.description c) &&
        agree fuel (field "AEntry" WireField.AEntry.statement entry) (stated (field "OContract" WireField.OContract.interface_statement c))
    | None => false end
  | None => false end.
Theorem entry_described_exact : forall fuel contracts entry, entry_described fuel contracts entry = true ->
  exists symbol c, field "AEntry" WireField.AEntry.symbol entry = Some symbol /\ In c contracts /\ local_contract c = true /\
  field "OContract" WireField.OContract.symbol c = Some symbol /\
  field "AEntry" WireField.AEntry.name entry = field "OContract" WireField.OContract.name c /\
  field "AEntry" WireField.AEntry.correctness entry = correctness_label (field "OContract" WireField.OContract.total c) /\
  field "AEntry" WireField.AEntry.contract entry = field "OContract" WireField.OContract.description c /\
  field "AEntry" WireField.AEntry.statement entry = stated (field "OContract" WireField.OContract.interface_statement c).
Proof.
  intros fuel contracts entry E. unfold entry_described in E.
  destruct (field "AEntry" WireField.AEntry.symbol entry) as [symbol|]; [|discriminate].
  destruct (CompilationReplay.select (local_symbol fuel symbol) contracts) as [c|] eqn:C; [|discriminate].
  apply CompilationReplay.select_sound in C as [I M]. unfold local_symbol,CompilationReplay.matches_field in M.
  apply andb_true_iff in M as [L M]. destruct (field "OContract" WireField.OContract.symbol c) as [actual|] eqn:S; [|discriminate].
  apply WireEquality.equal_sound in M. subst actual.
  apply andb_true_iff in E as [E Statement]. apply andb_true_iff in E as [E Contract]. apply andb_true_iff in E as [Name Label].
  apply agree_exact in Statement as [Statement _]. apply agree_exact in Contract as [Contract _].
  apply agree_exact in Name as [Name _]. apply agree_exact in Label as [Label _].
  exists symbol,c. repeat split; assumption.
Qed.
Definition check_records fuel snapshot :=
  match field "Compilation" WireField.Compilation.f_module snapshot,field "Compilation" WireField.Compilation.program snapshot,
        field "Compilation" WireField.Compilation.closure snapshot,get_list "Compilation" WireField.Compilation.exports snapshot with
  | Some module_,Some program,Some closure,Some exports =>
    match get_list "VModule" WireField.VModule.functions module_,CompilationSnapshotSchema.program_list WireField.OProgram.obligations program,
          CompilationSnapshotSchema.program_list WireField.OProgram.contracts program,get_list "OTrustClosure" WireField.OTrustClosure.claims closure with
    | Some functions,Some goals,Some contracts,Some claims =>
        forallb (contract_described fuel functions (contract_names contracts) goals) contracts &&
        forallb (claim_described fuel contracts) claims && forallb (entry_described fuel contracts) exports
    | _,_,_,_ => false end
  | _,_,_,_ => false end.
Definition check_descriptions fuel snapshot := check_report fuel snapshot && check_records fuel snapshot.
Theorem check_descriptions_exact : forall fuel snapshot, check_descriptions fuel snapshot = true ->
  check_report fuel snapshot = true /\ exists module_ program closure functions goals contracts claims exports,
  field "Compilation" WireField.Compilation.f_module snapshot = Some module_ /\
  field "Compilation" WireField.Compilation.program snapshot = Some program /\
  field "Compilation" WireField.Compilation.closure snapshot = Some closure /\
  get_list "Compilation" WireField.Compilation.exports snapshot = Some exports /\
  get_list "VModule" WireField.VModule.functions module_ = Some functions /\
  CompilationSnapshotSchema.program_list WireField.OProgram.obligations program = Some goals /\
  CompilationSnapshotSchema.program_list WireField.OProgram.contracts program = Some contracts /\
  get_list "OTrustClosure" WireField.OTrustClosure.claims closure = Some claims /\
  forallb (contract_described fuel functions (contract_names contracts) goals) contracts = true /\
  forallb (claim_described fuel contracts) claims = true /\ forallb (entry_described fuel contracts) exports = true.
Proof.
  intros fuel snapshot E. apply andb_true_iff in E as [R E]. split; [exact R|]. unfold check_records in E.
  destruct (field "Compilation" WireField.Compilation.f_module snapshot) as [m|]; [|discriminate].
  destruct (field "Compilation" WireField.Compilation.program snapshot) as [p|]; [|discriminate].
  destruct (field "Compilation" WireField.Compilation.closure snapshot) as [c|]; [|discriminate].
  destruct (get_list "Compilation" WireField.Compilation.exports snapshot) as [es|]; [|discriminate].
  destruct (get_list "VModule" WireField.VModule.functions m) as [fs|] eqn:F; [|discriminate].
  destruct (CompilationSnapshotSchema.program_list WireField.OProgram.obligations p) as [gs|] eqn:G; [|discriminate].
  destruct (CompilationSnapshotSchema.program_list WireField.OProgram.contracts p) as [cs|] eqn:C; [|discriminate].
  destruct (get_list "OTrustClosure" WireField.OTrustClosure.claims c) as [ts|] eqn:T; [|discriminate].
  apply andb_true_iff in E as [E Entries]. apply andb_true_iff in E as [Contracts Claims].
  exists m,p,c,fs,gs,cs,ts,es. repeat split; assumption.
Qed.
(* A certified local contract is total, and its entry says so. *)
Theorem described_contract_total : forall fuel functions names goals c,
  contract_described fuel functions names goals c = true -> local_contract c = true ->
  field "OContract" WireField.OContract.total c = Some (DBool true).
Proof.
  intros fuel functions names goals c E L. unfold contract_described in E. rewrite L in E.
  apply andb_true_iff in E as [_ E]. unfold settled_total in E.
  destruct (field "OContract" WireField.OContract.total c) as [d|]; [|discriminate].
  destruct d as [| | | | | |b|]; try discriminate. destruct b; [reflexivity|discriminate].
Qed.
End CompilationDescriptions.
