(* Coverage of the production Program's declaration identities, contract
   ownership and obligation references. This is separate from semantic site
   coverage: the latter also proves that the referenced goals mean what the
   source requires. *)
From Stdlib Require Import List String Bool Arith NArith Lia.
From CppL Require Import RefinementWire RefinementWireEquality CompilationSnapshotSchema CompilationReplay CompilationVirInventory.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b)) (at level 100, a at next level, right associativity).
Module CompilationCoverage.
Module WireField := CompilationSnapshotSchema.Field.
Import CompilationReplay.
Definition get_list tag index d := x <- field tag index d ;; sequence x.
Definition record_id tag n d := field tag n d.
Definition all_ids tag index xs := decode_list (record_id tag index) xs.
Definition ids_unique fuel tag index xs := match all_ids tag index xs with
  | Some ids => forallb (WireEquality.self_bounded fuel) ids && WireEquality.unique fuel ids
  | None => false end.
Theorem ids_unique_exact : forall fuel tag index xs,
  ids_unique fuel tag index xs = true -> exists ids,
  all_ids tag index xs = Some ids /\ NoDup ids /\ List.length xs = List.length ids.
Proof.
  intros fuel tag index xs E. unfold ids_unique in E. destruct (all_ids tag index xs) as [ids|] eqn:I; [|discriminate].
  apply andb_true_iff in E as [B U]. exists ids. split; [reflexivity|]. split.
  - apply WireEquality.unique_sound_bounded with (fuel:=fuel); [apply Forall_forall; now apply forallb_forall|exact U].
  - symmetry. eapply decode_list_length; eauto.
Qed.
(* An obligation's identity is the digest of its subject and goal, so a claim
   owed at two sites is listed twice under one identity. Two claims under one
   identity are refused. *)
Definition same_value fuel tag index a b := match field tag index a,field tag index b with
  | Some x,Some y => WireEquality.equal fuel x y | _,_ => false end.
Definition same_claim fuel a b :=
  same_value fuel "OObligation" WireField.OObligation.subject a b &&
  same_value fuel "OObligation" WireField.OObligation.goal a b.
Definition identities_name_claims fuel goals :=
  match all_ids "OObligation" WireField.OObligation.id_digest goals with
  | Some ids => forallb (WireEquality.self_bounded fuel) ids &&
      forallb (fun a => forallb (fun b =>
        negb (same_value fuel "OObligation" WireField.OObligation.id_digest a b) || same_claim fuel a b) goals) goals
  | None => false end.
Lemma same_value_sound : forall fuel tag index a b,
  same_value fuel tag index a b = true -> field tag index a = field tag index b.
Proof.
  intros fuel tag index a b E. unfold same_value in E.
  destruct (field tag index a) as [x|]; [|discriminate]. destruct (field tag index b) as [y|]; [|discriminate].
  apply WireEquality.equal_sound in E. now subst.
Qed.
Theorem identity_names_one_claim : forall fuel goals a b id,
  identities_name_claims fuel goals = true -> In a goals -> In b goals ->
  field "OObligation" WireField.OObligation.id_digest a = Some id ->
  field "OObligation" WireField.OObligation.id_digest b = Some id ->
  field "OObligation" WireField.OObligation.subject a = field "OObligation" WireField.OObligation.subject b /\
  field "OObligation" WireField.OObligation.goal a = field "OObligation" WireField.OObligation.goal b.
Proof.
  intros fuel goals a b id E A B IA IB. unfold identities_name_claims in E.
  destruct (all_ids _ _ goals) as [ids|] eqn:I; [|discriminate].
  apply andb_true_iff in E as [S E].
  assert (M : In id ids).
  { apply In_nth_error in A as [k A].
    destruct (decode_list_lookup _ _ _ _ _ _ I A) as [x [N X]]. unfold record_id in X.
    rewrite IA in X. inversion X; subst. eapply nth_error_In; eauto. }
  pose proof (proj1 (forallb_forall _ _) S id M) as R. apply WireEquality.equal_reflexive_bounded in R.
  pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) E a A) b B) as C. cbv beta in C.
  unfold same_value at 1 in C. rewrite IA,IB,R in C. cbn [negb orb] in C.
  apply andb_true_iff in C as [U V]. split; eapply same_value_sound; eassumption.
Qed.
Definition law_match fuel law goal :=
  match law,goal with
  | DRecord "VLaw" [id;name;_;_;_;range;_;_;trusted;_],
    DRecord "OObligation" [_;DNat 0%N;subject;DSome actual;DNone;trust;_;where_;_;_;_;_;_;_] =>
      WireEquality.equal fuel id actual && WireEquality.equal fuel name subject &&
      WireEquality.equal fuel trusted trust && WireEquality.equal fuel range where_
  | _,_ => false end.
Definition direct_proof_match fuel proof goal :=
  match proof,goal with
  | DRecord "VProof" [id;name;DNone;_;_;_;range;_],
    DRecord "OObligation" [_;DNat 1%N;subject;DNone;DSome actual;DBool false;_;where_;_;_;_;_;_;_] =>
    WireEquality.equal fuel id actual && WireEquality.equal fuel name subject && WireEquality.equal fuel range where_
  | _,_ => false end.
Definition proof_written_match fuel proof written :=
  match proof,written with
  | DRecord "VProof" [id;name;law;_;_;_;range;_],
    DRecord "OWrittenProof" [actual;label;owner;_;_;_;_;_;where_] =>
      WireEquality.equal fuel id actual && WireEquality.equal fuel name label &&
      WireEquality.equal fuel law owner && WireEquality.equal fuel range where_
  | _,_ => false end.
Definition direct_proof d := match d with DRecord "VProof" [_;_;DNone;_;_;_;_;_] => true | _ => false end.
Definition origin d := x <- field "OObligation" WireField.OObligation.origin d ;; natural x.
Definition has_origin n d := match origin d with Some k => Nat.eqb n k | None => false end.
Definition exactly_one (p : datum -> bool) xs := match select p xs with Some _ => true | None => false end.
Definition bijective_match (f : datum -> datum -> bool) xs ys :=
  forallb (fun x => exactly_one (f x) ys) xs && forallb (fun y => exactly_one (fun x => f x y) xs) ys.
Theorem bijection_forward : forall f xs ys x,
  bijective_match f xs ys = true -> In x xs -> exists y, In y ys /\ f x y = true /\
    (forall z, In z ys -> f x z = true -> z = y).
Proof.
  intros f xs ys x E I. unfold bijective_match in E. apply andb_true_iff in E as [E _].
  apply forallb_forall with (x:=x) in E; auto. unfold exactly_one in E.
  destruct (select (f x) ys) as [y|] eqn:S; [|discriminate]. exists y.
  destruct (select_sound _ _ _ _ S) as [Y F]. split; [exact Y|]. split; [exact F|]. intros. eapply select_unique; eauto.
Qed.
Theorem bijection_backward : forall f xs ys y,
  bijective_match f xs ys = true -> In y ys -> exists x, In x xs /\ f x y = true.
Proof.
  intros f xs ys y E I. unfold bijective_match in E. apply andb_true_iff in E as [_ E].
  apply forallb_forall with (x:=y) in E; auto. unfold exactly_one in E.
  destruct (select (fun x => f x y) xs) as [x|] eqn:S; [|discriminate]. exists x. now apply select_sound in S.
Qed.
Definition declaration_coverage fuel module_ program : bool :=
  match get_list "VModule" WireField.VModule.laws module_,get_list "VModule" WireField.VModule.proofs module_,CompilationSnapshotSchema.program_list WireField.OProgram.obligations program,CompilationSnapshotSchema.program_list WireField.OProgram.proofs program with
  | Some laws,Some proofs,Some goals,Some written =>
      ids_unique fuel "VLaw" WireField.VLaw.id_value laws && ids_unique fuel "VProof" WireField.VProof.id_value proofs && ids_unique fuel "OWrittenProof" WireField.OWrittenProof.id_value written &&
      identities_name_claims fuel goals &&
      bijective_match (law_match fuel) laws (filter (has_origin 0) goals) &&
      bijective_match (direct_proof_match fuel) (filter direct_proof proofs) (filter (has_origin 1) goals) &&
      bijective_match (proof_written_match fuel) proofs written
  | _,_,_,_ => false end.
Definition referenced_origin goals expected index :=
  match natural index with
  | Some i => match nth_error goals i with Some g => has_origin expected g | None => false end
  | None => false end.
Definition reference_valid (goals : list datum) index := match natural index with Some i => i <? List.length goals | None => false end.
Definition reference_in goals indices := forallb (reference_valid goals) indices.
Definition contract_condition goals contracts d := match d with
  | DRecord "OCondition" [index;DList callees] => reference_valid goals index && reference_in contracts callees
  | _ => false end.
Definition call_precondition goals d := match d with
  | DRecord "OCallPrecondition" [index;_] => referenced_origin goals 3 index
  | _ => false end.
Definition call_path goals d := match field "OCall" WireField.OCall.preconditions d with
  | Some (DList ps) => forallb (call_precondition goals) ps
  | _ => false end.
Definition return_path goals expected d := match d with
  | DRecord "OReturnPath" [_;DList calls;_;index;_] =>
      referenced_origin goals expected index && forallb (call_path goals) calls
  | _ => false end.
Definition contract_references goals contracts d :=
  match get_list "OContract" WireField.OContract.paths d,field "OContract" WireField.OContract.obligation d,get_list "OContract" WireField.OContract.conditions d,
        get_list "OContract" WireField.OContract.partial_callees d,get_list "OContract" WireField.OContract.recursion d,field "OContract" WireField.OContract.imported d,
        field "OContract" WireField.OContract.partial d,field "OContract" WireField.OContract.f_abstract d with
  | Some paths,Some index,Some conditions,Some partial_callees,Some recursive,Some imported,Some (DBool partial),Some (DBool abstract) =>
      forallb (return_path goals (if Nat.eqb (List.length paths) 1 then 2 else 4)) paths &&
      forallb (contract_condition goals contracts) conditions && reference_in contracts partial_callees && reference_in contracts recursive &&
      match imported with
      | DSome _ => Nat.eqb (List.length paths) 0 && Nat.eqb (List.length conditions) 0
      | DNone => if partial || abstract then true else referenced_origin goals 2 index && negb (Nat.eqb (List.length paths) 0)
      | _ => false end
  | _,_,_,_,_,_,_,_ => false end.
Definition condition_indices d := match field "OCondition" WireField.OCondition.obligation d with Some index => [index] | None => [] end.
Definition precondition_indices d := match field "OCallPrecondition" WireField.OCallPrecondition.obligation d with Some index => [index] | None => [] end.
Definition call_indices d := match get_list "OCall" WireField.OCall.preconditions d with Some ps => flat_map precondition_indices ps | None => [] end.
Definition path_indices d := match field "OReturnPath" WireField.OReturnPath.obligation d,get_list "OReturnPath" WireField.OReturnPath.calls d with
  | Some index,Some calls => index :: flat_map call_indices calls | _,_ => [] end.
Definition contract_indices d :=
  match get_list "OContract" WireField.OContract.paths d,get_list "OContract" WireField.OContract.conditions d,field "OContract" WireField.OContract.obligation d,
        field "OContract" WireField.OContract.imported d,field "OContract" WireField.OContract.partial d,field "OContract" WireField.OContract.f_abstract d with
  | Some paths,Some conditions,Some index,Some DNone,Some (DBool false),Some (DBool false) =>
      index :: flat_map path_indices paths ++ flat_map condition_indices conditions
  | Some paths,Some conditions,_,_,_,_ => flat_map path_indices paths ++ flat_map condition_indices conditions
  | _,_,_,_,_,_ => [] end.
Definition owns_index fuel d i := WireEquality.in_list fuel (DNat (N.of_nat i)) (contract_indices d).
Definition owned_origin n := existsb (Nat.eqb n) [2;3;4;5;6;7;8;14;15].
Definition check_owners fuel contracts goals :=
  forallb (fun ix => match origin (snd ix) with
    | Some n => if owned_origin n then exactly_one (fun c => owns_index fuel c (fst ix)) contracts else true
    | None => false end) (CompilationVirInventory.indexed 0 goals).
Definition local_contract_match fuel f c :=
  match field "VFunction" WireField.VFunction.id_value f,field "VFunction" WireField.VFunction.symbol_usr f,field "VFunction" WireField.VFunction.contract f,field "VFunction" WireField.VFunction.returned_value f,
        field "OContract" WireField.OContract.function_value c,field "OContract" WireField.OContract.symbol c,field "OContract" WireField.OContract.imported c,field "OContract" WireField.OContract.f_abstract c with
  | Some id,Some symbol,Some (DSome _),Some (DSome _),Some cid,Some cs,Some DNone,Some (DBool false) =>
      WireEquality.equal fuel id cid && WireEquality.equal fuel symbol cs
  | _,_,_,_,_,_,_,_ => false end.
Definition local_body f := match field "VFunction" WireField.VFunction.contract f,field "VFunction" WireField.VFunction.returned_value f with
  | Some (DSome _),Some (DSome _) => true | _,_ => false end.
Definition local_contract c := match field "OContract" WireField.OContract.imported c,field "OContract" WireField.OContract.f_abstract c with
  | Some DNone,Some (DBool false) => true | _,_ => false end.
Definition contract_coverage fuel module_ program :=
  match get_list "VModule" WireField.VModule.functions module_,CompilationSnapshotSchema.program_list WireField.OProgram.obligations program,CompilationSnapshotSchema.program_list WireField.OProgram.contracts program with
  | Some functions,Some goals,Some contracts =>
      ids_unique fuel "VFunction" WireField.VFunction.id_value functions && ids_unique fuel "OContract" WireField.OContract.symbol contracts &&
      bijective_match (local_contract_match fuel) (filter local_body functions) (filter local_contract contracts) &&
      forallb (contract_references goals contracts) contracts && check_owners fuel contracts goals
  | _,_,_ => false end.
Definition complete fuel snapshot :=
  match field "Compilation" WireField.Compilation.f_module snapshot,field "Compilation" WireField.Compilation.program snapshot with
  | Some module_,Some program => declaration_coverage fuel module_ program && contract_coverage fuel module_ program
  | _,_ => false end.
Theorem coverage_reference_defined : forall goals index n,
  referenced_origin goals n index = true -> exists i g, natural index = Some i /\ nth_error goals i = Some g /\ has_origin n g = true.
Proof.
  intros goals index n E. unfold referenced_origin in E. destruct (natural index) as [i|] eqn:I; [|discriminate].
  destruct (nth_error goals i) as [g|] eqn:G; [|discriminate]. exists i,g. auto.
Qed.
Theorem coverage_contract_has_body : forall fuel module_ program functions goals contracts c,
  get_list "VModule" WireField.VModule.functions module_ = Some functions -> CompilationSnapshotSchema.program_list WireField.OProgram.obligations program = Some goals ->
  CompilationSnapshotSchema.program_list WireField.OProgram.contracts program = Some contracts -> contract_coverage fuel module_ program = true ->
  In c contracts -> local_contract c = true -> exists f, In f functions /\ local_body f = true /\ local_contract_match fuel f c = true.
Proof.
  intros fuel m p fs gs cs c F G C E I L. unfold contract_coverage in E. rewrite F,G,C in E.
  repeat rewrite andb_true_iff in E. destruct E as [[[[ _ _] B] _] _].
  assert (J : In c (filter local_contract cs)) by (apply filter_In; auto).
  destruct (bijection_backward _ _ _ _ B J) as [f [M R]]. apply filter_In in M. exists f. tauto.
Qed.
End CompilationCoverage.
