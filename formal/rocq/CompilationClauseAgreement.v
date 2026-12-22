(* The predicates of the unit. A contract clause, a Law and a proof state a
   proposition twice in an observation: as the body of the declaration Clang
   resolved for it, and as the VIR expression obligations are read from. Both
   are decoded here and compared whole, with the parameters in scope, so a
   goal is owed of the predicate Clang resolved. Which declaration belongs to
   which clause is the projector's record: an observation, not a theorem about
   the source text. *)
From Stdlib Require Import List String Bool Arith NArith ZArith Lia.
From CppL Require Import RefinementWire RefinementWireEquality CompilationReplay CompilationCoverage
  CompilationVirScalar CompilationAstVir CompilationResolvedTranslation NativeArithmeticExecution.
From CppL Require Import CompilationSnapshotSchema.
Import ListNotations RefinementWire ArithmeticExecution CompilationVirScalar CompilationCoverage CompilationResolvedTranslation.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Notation "x <- a ;; b" := (RefinementWire.bind a (fun x => b)) (at level 100, a at next level, right associativity).
Module CompilationClauseAgreement.
Module WireField := CompilationSnapshotSchema.Field.
Definition probe_matches fuel key f := match field "CFunction" WireField.CFunction.usr f with
  | Some actual => WireEquality.equal fuel key actual | None => false end.
Definition parameter_slots from ty ps := decode_list (parameter_of from ty) ps.
(* The last parameter of a postcondition's declaration is the result. *)
Definition result_slot fuel result := t <- vir_type fuel result ;;
  Some (DRecord "ArgumentSlot" [DBytes (encode_bytes "result");t;DNat 0%N]).
Definition probe_ready f := CompilationAstVir.boolean_field "CFunction" WireField.CFunction.has_body true f && ast_has_no_refusal f &&
  CompilationAstVir.empty "CFunction" WireField.CFunction.capabilities f.
(* Both statements of a clause, normalized. The VIR places a clause's
   outermost expression where the clause is written and Clang places it where
   the expression begins; nothing else may differ, and no goal reads a
   location. *)
Definition same_statement fuel a v : bool := match a,v with
  | DRecord "Expression" [ta;_;na],DRecord "Expression" [tv;_;nv] =>
    WireEquality.equal fuel ta tv && WireEquality.equal fuel na nv
  | _,_ => false end.
Definition validate_clause fuel body clause : option datum :=
  a <- ast_expression fuel body ;; v <- vir_expression fuel clause ;;
  if same_statement fuel a v then Some v else None.
Theorem validate_clause_exact : forall fuel body clause stated,
  validate_clause fuel body clause = Some stated -> exists ty node written begins,
  stated = DRecord "Expression" [ty;written;node] /\ vir_expression fuel clause = Some stated /\
  ast_expression fuel body = Some (DRecord "Expression" [ty;begins;node]).
Proof.
  intros fuel body clause stated E. unfold validate_clause,RefinementWire.bind in E.
  destruct (ast_expression fuel body) as [a|] eqn:A; [|discriminate].
  destruct (vir_expression fuel clause) as [v|] eqn:V; [|discriminate].
  destruct (same_statement fuel a v) eqn:S; [|discriminate]. inversion E; subst v.
  unfold same_statement in S.
  repeat match type of S with
  | (match ?x with _ => _ end) = true => destruct x; try discriminate S
  end.
  apply andb_true_iff in S as [T N]. apply WireEquality.equal_sound in T, N. subst.
  eauto 10.
Qed.
(* SCOPE is what the VIR states the clause reads: its parameters in order. *)
Definition stated_clause fuel fs key scope clause : option datum :=
  f <- CompilationReplay.select (probe_matches fuel key) fs ;;
  if probe_ready f then
    ps <- get_list "CFunction" WireField.CFunction.parameters f ;;
    slots <- parameter_slots "CParameter" (ast_type fuel) ps ;;
    if WireEquality.equal fuel (DList slots) (DList scope) then
      match field "CFunction" WireField.CFunction.returned_value f with
      | Some (DSome body) => validate_clause fuel body clause | _ => None end
    else None
  else None.
Definition clause_agrees fuel fs key scope clause :=
  match stated_clause fuel fs key scope clause with Some _ => true | None => false end.
Theorem clause_agrees_exact : forall fuel fs key scope clause,
  clause_agrees fuel fs key scope clause = true -> exists f body stated,
  In f fs /\ probe_matches fuel key f = true /\ probe_ready f = true /\
  field "CFunction" WireField.CFunction.returned_value f = Some (DSome body) /\
  (exists ps, get_list "CFunction" WireField.CFunction.parameters f = Some ps /\
    parameter_slots "CParameter" (ast_type fuel) ps = Some scope) /\
  validate_clause fuel body clause = Some stated.
Proof.
  intros fuel fs key scope clause E. unfold clause_agrees,stated_clause,RefinementWire.bind in E.
  destruct (CompilationReplay.select (probe_matches fuel key) fs) as [f|] eqn:F; [|discriminate].
  destruct (probe_ready f) eqn:R; [|discriminate].
  destruct (get_list "CFunction" WireField.CFunction.parameters f) as [ps|] eqn:P; [|discriminate].
  destruct (parameter_slots "CParameter" (ast_type fuel) ps) as [slots|] eqn:S; [|discriminate].
  destruct (WireEquality.equal fuel (DList slots) (DList scope)) eqn:Q; [|discriminate].
  apply WireEquality.equal_sound in Q. inversion Q; subst slots.
  destruct (field "CFunction" WireField.CFunction.returned_value f) as [d|] eqn:B; [|discriminate].
  destruct d as [| | |body| | | |]; try discriminate.
  destruct (validate_clause fuel body clause) as [stated|] eqn:V; [|discriminate].
  apply CompilationReplay.select_sound in F as [I M].
  exists f,body,stated. eauto 12.
Qed.
Fixpoint clauses_agree fuel fs scope keys clauses := match keys,clauses with
  | [],[] => true
  | key::keys,clause::clauses => clause_agrees fuel fs key scope clause && clauses_agree fuel fs scope keys clauses
  | _,_ => false end.
Theorem clauses_agree_exact : forall fuel fs scope keys clauses,
  clauses_agree fuel fs scope keys clauses = true ->
  Forall2 (fun key clause => clause_agrees fuel fs key scope clause = true) keys clauses.
Proof.
  intros fuel fs scope keys. induction keys as [|key ks IH]; intros [|c cs] E; simpl in E; try discriminate.
  - constructor.
  - apply andb_true_iff in E as [P R]. constructor; [exact P|now apply IH].
Qed.
(* CONTRACT-024. The VIR states the N clauses of one kind as their
   left-nested conjunction in source order, ((c1 && c2) && ...) && cN, and
   a single clause as itself. These are c1, ..., cN. *)
Definition conjunction e := match field "VExpr" WireField.VExpr.node e with
  | Some (DRecord "VConnective" [DNat N0;DList [l;r]]) => Some (l,r)
  | _ => None end.
Fixpoint conjuncts n e : option (list datum) := match n with
  | 0 => None
  | S k => match k with
    | 0 => Some [e]
    | S _ => match conjunction e with
      | Some (l,r) => ls <- conjuncts k l ;; Some (ls ++ [r])
      | None => None end end end.
Lemma conjuncts_step : forall j e, conjuncts (S (S j)) e =
  match conjunction e with Some (l,r) => ls <- conjuncts (S j) l ;; Some (ls ++ [r]) | None => None end.
Proof. reflexivity. Qed.
Theorem conjuncts_length : forall n e cs, conjuncts n e = Some cs -> List.length cs = n.
Proof.
  induction n as [|k IH]; intros e cs E; [discriminate|].
  destruct k as [|j].
  - inversion E. reflexivity.
  - rewrite conjuncts_step in E. unfold RefinementWire.bind in E.
    destruct (conjunction e) as [[l r]|]; [|discriminate].
    destruct (conjuncts (S j) l) as [ls|] eqn:L; [|discriminate]. inversion E; subst cs.
    rewrite length_app. simpl. rewrite (IH _ _ L). lia.
Qed.
Theorem conjuncts_single : forall e, conjuncts 1 e = Some [e].
Proof. reflexivity. Qed.
Definition row_names fuel owner row := match row with
  | DList (key::_) => WireEquality.equal fuel owner key | _ => false end.
Definition distinct_key a b := match bytes a,bytes b with
  | Some x,Some y => negb (String.eqb x y) | _,_ => false end.
Fixpoint distinct_keys keys := match keys with
  | [] => true | key::rest => forallb (distinct_key key) rest && distinct_keys rest end.
(* A contract: one declaration per postcondition over the parameters and the
   result, then one per precondition over the parameters, each in source
   order. The row names the postconditions first; the preconditions the VIR
   states fix how many keys follow them. *)
Definition contract_agrees fuel fs rows v :=
  match field "VFunction" WireField.VFunction.contract v with
  | Some DNone => true
  | Some (DSome (DRecord "VContract" [DList pre;DList [];post;_;DList [];_])) =>
    match field "VFunction" WireField.VFunction.symbol_usr v,get_list "VFunction" WireField.VFunction.parameters v,
          field "VFunction" WireField.VFunction.result v with
    | Some owner,Some ps,Some result =>
      match CompilationReplay.select (row_names fuel owner) rows,parameter_slots "VParameter" (vir_type fuel) ps,result_slot fuel result with
      | Some (DList (key::keys)),Some scope,Some returned =>
        let n := List.length keys - List.length pre in
        match conjuncts n post with
        | Some posts => distinct_keys (key::keys) &&
          clauses_agree fuel fs (scope++[returned]) (firstn n keys) posts &&
          clauses_agree fuel fs scope (skipn n keys) pre
        | None => false end
      | _,_,_ => false end
    | _,_,_ => false end
  | _ => false end.
(* A Law: its proposition, then one declaration per premise, each over the
   Law's parameters, in source order. *)
Definition law_agrees fuel fs rows law := match law with
  | DRecord "VLaw" [_;name;DList ps;proposition;premise;_;_;_;_;DList []] =>
    match CompilationReplay.select (row_names fuel name) rows,parameter_slots "VParameter" (vir_type fuel) ps with
    | Some (DList (_::_::key::rest)),Some scope =>
      clause_agrees fuel fs key scope proposition &&
      match premise with
      | DNone => match rest with [] => true | _ => false end
      | DSome p => match conjuncts (List.length rest) p with
        | Some premises => distinct_keys (key::rest) && clauses_agree fuel fs scope rest premises
        | None => false end
      | _ => false end
    | _,_ => false end
  | _ => false end.
Definition law_usr fuel rows law := match field "VLaw" WireField.VLaw.name law with
  | Some name => match CompilationReplay.select (row_names fuel name) rows with
    | Some (DList (_::symbol::_)) => Some symbol | _ => None end
  | None => None end.
(* The expression that reads a parameter back, as an instance at the
   proof's own parameters writes it. *)
Definition own_parameter fuel i p d := match p,d with
  | DRecord "VParameter" [name;ty;_],DRecord "VExpr" [_;actual;_;DRecord "VParameterRef" [DNat n;spelled]] =>
    N.eqb n (N.of_nat i) && WireEquality.equal fuel name spelled && WireEquality.equal fuel ty actual
  | _,_ => false end.
Fixpoint own_parameters fuel i ps ds := match ps,ds with
  | [],[] => true
  | p::ps,d::ds => own_parameter fuel i p d && own_parameters fuel (S i) ps ds
  | _,_ => false end.
(* A proof of a Law states that Law at the proof's own parameters, and the Law
   is found by the symbol Clang gave its name. *)
Definition proves_law fuel law_rows laws proof := match proof with
  | DRecord "VProof" [_;_;DSome owner;DList ps;DRecord "VExpr" [_;_;_;DRecord "VCall"
      [symbol;_;DList arguments;DList [];_;_;_;_;_]];_;_;DList []] =>
    law <- CompilationReplay.select (CompilationReplay.matches_field fuel "VLaw" WireField.VLaw.id_value owner) laws ;;
    own <- law_usr fuel law_rows law ;;
    qs <- get_list "VLaw" WireField.VLaw.parameters law ;;
    if WireEquality.equal fuel own symbol && own_parameters fuel 0 ps arguments && WireEquality.equal fuel (DList ps) (DList qs)
    then Some law else None
  | _ => None end.
Definition proof_agrees fuel fs law_rows rows laws proof := match proof with
  | DRecord "VProof" [_;name;DNone;DList ps;proposition;_;_;DList []] =>
    match CompilationReplay.select (row_names fuel name) rows,parameter_slots "VParameter" (vir_type fuel) ps with
    | Some (DList [_;key]),Some scope => clause_agrees fuel fs key scope proposition
    | _,_ => false end
  | _ => match proves_law fuel law_rows laws proof with Some _ => true | None => false end end.
(* No row may name a clause the VIR does not state. *)
Definition row_owned fuel tag index owners row := match row with
  | DList (key::_::_) => match CompilationReplay.select (CompilationReplay.matches_field fuel tag index key) owners with
    | Some _ => true | None => false end
  | _ => false end.
Definition contracted fuel owners row := match row with
  | DList (key::_::_) => match CompilationReplay.select (CompilationReplay.matches_field fuel "VFunction" WireField.VFunction.symbol_usr key) owners with
    | Some v => match field "VFunction" WireField.VFunction.contract v with Some (DSome _) => true | _ => false end
    | None => false end
  | _ => false end.
Definition check_unit fuel fs vs laws proofs contract_rows law_rows proof_rows :=
  forallb (contracted fuel vs) contract_rows && forallb (contract_agrees fuel fs contract_rows) vs &&
  (forallb (row_owned fuel "VLaw" WireField.VLaw.name laws) law_rows && forallb (law_agrees fuel fs law_rows) laws) &&
  (forallb (row_owned fuel "VProof" WireField.VProof.name proofs) proof_rows &&
   forallb (proof_agrees fuel fs law_rows proof_rows laws) proofs).
Definition check_clauses fuel snapshot :=
  match field "Compilation" WireField.Compilation.resolved_ast snapshot,field "Compilation" WireField.Compilation.f_module snapshot with
  | Some ast,Some m =>
    match get_list "CTranslationUnit" WireField.CTranslationUnit.functions ast,get_list "VModule" WireField.VModule.functions m,
          get_list "VModule" WireField.VModule.laws m,get_list "VModule" WireField.VModule.proofs m with
    | Some fs,Some vs,Some laws,Some proofs =>
      match get_list "Compilation" WireField.Compilation.contract_probes snapshot,
            get_list "Compilation" WireField.Compilation.law_probes snapshot,
            get_list "Compilation" WireField.Compilation.proof_probes snapshot with
      | Some contracts,Some law_rows,Some proof_rows => check_unit fuel fs vs laws proofs contracts law_rows proof_rows
      | _,_,_ => false end
    | _,_,_,_ => false end
  | _,_ => false end.
Theorem check_clauses_exact : forall fuel snapshot, check_clauses fuel snapshot = true ->
  exists ast m fs vs laws proofs contracts law_rows proof_rows,
  field "Compilation" WireField.Compilation.resolved_ast snapshot = Some ast /\
  field "Compilation" WireField.Compilation.f_module snapshot = Some m /\
  get_list "CTranslationUnit" WireField.CTranslationUnit.functions ast = Some fs /\
  get_list "VModule" WireField.VModule.functions m = Some vs /\ get_list "VModule" WireField.VModule.laws m = Some laws /\
  get_list "VModule" WireField.VModule.proofs m = Some proofs /\
  forallb (contract_agrees fuel fs contracts) vs = true /\ forallb (law_agrees fuel fs law_rows) laws = true /\
  forallb (proof_agrees fuel fs law_rows proof_rows laws) proofs = true.
Proof.
  intros fuel snapshot E. unfold check_clauses in E.
  destruct (field "Compilation" WireField.Compilation.resolved_ast snapshot) as [ast|] eqn:A; [|discriminate].
  destruct (field "Compilation" WireField.Compilation.f_module snapshot) as [m|] eqn:M; [|discriminate].
  destruct (get_list "CTranslationUnit" WireField.CTranslationUnit.functions ast) as [fs|] eqn:F; [|discriminate].
  destruct (get_list "VModule" WireField.VModule.functions m) as [vs|] eqn:V; [|discriminate].
  destruct (get_list "VModule" WireField.VModule.laws m) as [laws|] eqn:L; [|discriminate].
  destruct (get_list "VModule" WireField.VModule.proofs m) as [proofs|] eqn:P; [|discriminate].
  destruct (get_list "Compilation" WireField.Compilation.contract_probes snapshot) as [cr|]; [|discriminate].
  destruct (get_list "Compilation" WireField.Compilation.law_probes snapshot) as [lr|]; [|discriminate].
  destruct (get_list "Compilation" WireField.Compilation.proof_probes snapshot) as [pr|]; [|discriminate].
  unfold check_unit in E. apply andb_true_iff in E as [E PR]. apply andb_true_iff in E as [E LR].
  apply andb_true_iff in E as [_ CR]. apply andb_true_iff in PR as [_ PR]. apply andb_true_iff in LR as [_ LR].
  exists ast,m,fs,vs,laws,proofs,cr,lr,pr. repeat split; assumption.
Qed.
(* Every Law's proposition is the one its declaration resolved to. *)
Theorem agreed_law_proposition : forall fuel fs rows id name ps proposition premise r1 r2 r3 trusted,
  law_agrees fuel fs rows (DRecord "VLaw" [id;name;DList ps;proposition;premise;r1;r2;r3;trusted;DList []]) = true ->
  exists key scope, parameter_slots "VParameter" (vir_type fuel) ps = Some scope /\
    clause_agrees fuel fs key scope proposition = true.
Proof.
  intros fuel fs rows id name ps proposition premise r1 r2 r3 trusted E. cbn [law_agrees] in E.
  destruct (CompilationReplay.select (row_names fuel name) rows) as [row|]; [|discriminate].
  destruct row as [|keys| | | | | |]; try discriminate.
  destruct keys as [|a [|b [|key rest]]]; try discriminate.
  destruct (parameter_slots "VParameter" (vir_type fuel) ps) as [scope|]; [|discriminate].
  apply andb_true_iff in E as [E _]. exists key,scope. auto.
Qed.
(* Every premise of a Law, in source order: the conjuncts of the premise the
   VIR states, each the one its own declaration resolved to. *)
Theorem agreed_law_premises : forall fuel fs rows id name ps proposition p r1 r2 r3 trusted,
  law_agrees fuel fs rows (DRecord "VLaw" [id;name;DList ps;proposition;DSome p;r1;r2;r3;trusted;DList []]) = true ->
  exists keys premises scope, parameter_slots "VParameter" (vir_type fuel) ps = Some scope /\
    conjuncts (List.length keys) p = Some premises /\
    Forall2 (fun key clause => clause_agrees fuel fs key scope clause = true) keys premises.
Proof.
  intros fuel fs rows id name ps proposition p r1 r2 r3 trusted E. cbn [law_agrees] in E.
  destruct (CompilationReplay.select (row_names fuel name) rows) as [row|]; [|discriminate].
  destruct row as [|keys| | | | | |]; try discriminate.
  destruct keys as [|a [|b [|key rest]]]; try discriminate.
  destruct (parameter_slots "VParameter" (vir_type fuel) ps) as [scope|]; [|discriminate].
  apply andb_true_iff in E as [_ E].
  destruct (conjuncts (List.length rest) p) as [premises|] eqn:C; [|discriminate].
  apply andb_true_iff in E as [_ E]. apply clauses_agree_exact in E.
  exists rest,premises,scope. auto.
Qed.
(* Every postcondition's and every precondition's, likewise: the
   postcondition the VIR states is the conjunction of the written ones. *)
Theorem agreed_contract : forall fuel fs rows v pre post r1 r2,
  contract_agrees fuel fs rows v = true ->
  field "VFunction" WireField.VFunction.contract v = Some (DSome (DRecord "VContract" [DList pre;DList [];post;r1;DList [];r2])) ->
  exists post_keys posts pre_keys scope returned,
    conjuncts (List.length post_keys) post = Some posts /\
    Forall2 (fun key clause => clause_agrees fuel fs key (scope++[returned]) clause = true) post_keys posts /\
    Forall2 (fun key clause => clause_agrees fuel fs key scope clause = true) pre_keys pre.
Proof.
  intros fuel fs rows v pre post r1 r2 E C. unfold contract_agrees in E. rewrite C in E.
  destruct (field "VFunction" WireField.VFunction.symbol_usr v) as [owner|]; [|discriminate].
  destruct (get_list "VFunction" WireField.VFunction.parameters v) as [ps|]; [|discriminate].
  destruct (field "VFunction" WireField.VFunction.result v) as [result|]; [|discriminate].
  destruct (CompilationReplay.select (row_names fuel owner) rows) as [row|]; [|discriminate].
  destruct row as [|keys| | | | | |]; try discriminate. destruct keys as [|key keys]; try discriminate.
  destruct (parameter_slots "VParameter" (vir_type fuel) ps) as [scope|]; [|discriminate].
  destruct (result_slot fuel result) as [returned|]; [|discriminate]. cbv zeta in E.
  destruct (conjuncts (List.length keys - List.length pre) post) as [posts|] eqn:P; [|discriminate].
  apply andb_true_iff in E as [E Pre]. apply andb_true_iff in E as [_ Post].
  apply clauses_agree_exact in Pre. apply clauses_agree_exact in Post.
  exists (firstn (List.length keys - List.length pre) keys),posts,
    (skipn (List.length keys - List.length pre) keys),scope,returned.
  rewrite length_firstn, Nat.min_l by apply Nat.le_sub_l. auto.
Qed.
(* A contract of one `ensures` clause: its row names one postcondition, and
   that declaration states the whole postcondition, as before CONTRACT-024. *)
Corollary agreed_single_postcondition : forall fuel fs rows v pre post r1 r2 owner key post_key pre_keys,
  contract_agrees fuel fs rows v = true ->
  field "VFunction" WireField.VFunction.contract v = Some (DSome (DRecord "VContract" [DList pre;DList [];post;r1;DList [];r2])) ->
  field "VFunction" WireField.VFunction.symbol_usr v = Some owner ->
  CompilationReplay.select (row_names fuel owner) rows = Some (DList (key::post_key::pre_keys)) ->
  List.length pre_keys = List.length pre ->
  exists scope returned,
    clause_agrees fuel fs post_key (scope++[returned]) post = true /\
    Forall2 (fun key clause => clause_agrees fuel fs key scope clause = true) pre_keys pre.
Proof.
  intros fuel fs rows v pre post r1 r2 owner key post_key pre_keys E C O R L.
  unfold contract_agrees in E. rewrite C,O,R in E.
  destruct (get_list "VFunction" WireField.VFunction.parameters v) as [ps|]; [|discriminate].
  destruct (field "VFunction" WireField.VFunction.result v) as [result|]; [|discriminate].
  destruct (parameter_slots "VParameter" (vir_type fuel) ps) as [scope|]; [|discriminate].
  destruct (result_slot fuel result) as [returned|]; [|discriminate]. cbn beta iota zeta in E.
  replace (List.length (post_key::pre_keys) - List.length pre) with 1 in E
    by (cbn [List.length]; rewrite L; lia).
  rewrite conjuncts_single in E. cbn [firstn skipn clauses_agree] in E.
  apply andb_true_iff in E as [E Pre]. apply andb_true_iff in E as [_ Post].
  rewrite andb_true_r in Post. apply clauses_agree_exact in Pre.
  exists scope,returned. split; assumption.
Qed.
End CompilationClauseAgreement.
