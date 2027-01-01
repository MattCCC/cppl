(* The interpreter uses the elaborated tree. Keep the successful parse of
   every pinned file, with an empty remainder, in the source identity proof. *)
From Stdlib Require Import List String BinPos Permutation PeanoNat.
From CppL Require Import NativeCxxSyntax NativeCxxSemantics NativeCxxParser NativeCxxElaboration NativeKernelText NativeKernelProgram.
Import ListNotations.

Lemma parsed_completely : forall files p rest,
  parse_files files = POk p rest -> rest = [].
Proof.
  intros files p rest H. unfold parse_files in H.
  destruct (translation_units files) as [[|[file lines] tail]|]; try discriminate.
  all: cbn [parse_units] in H.
  - now injection H.
  - destruct (parse_file file lines), (parse_units tail); try discriminate. now injection H.
Qed.

(* The position used for lookup stays with the function when codes are
   assigned. This applies to every declaration, including overload sets. *)
Lemma code_order_complete : forall fs, Permutation fs (code_order fs).
Proof.
  intro fs. unfold code_order.
  rewrite <- (firstn_skipn (kernel_extent fs) fs) at 1. apply Permutation_app_tail.
  generalize (firstn (kernel_extent fs) fs). clear fs. intro fs. unfold kernel_codes. induction fs as [|[pos f] fs IH]; [constructor|].
  cbn [filter snd]. destruct (appended_name f); cbn [negb List.app].
  - eapply Permutation_trans; [apply perm_skip;exact IH|apply Permutation_middle].
  - now apply perm_skip.
Qed.

Lemma code_order_group : forall name fs,
  let named := fun d : positive * func => String.eqb (fn_name (snd d)) name in
  filter named (code_order fs) = filter named fs.
Proof.
  intros name fs named.
  assert (Keep : forall (p : bool -> bool) xs,
    filter named (filter (fun d => p (appended_name (snd d))) xs) =
      if p (String.eqb name "operands_of") then filter named xs else []).
  { intros p xs. induction xs as [|[pos f] xs IH].
    - cbn [filter]. now destruct (p _).
    - cbn [filter snd].
      destruct (p (appended_name f)) eqn:P;cbn [filter snd]; rewrite IH;
        change (named (pos,f)) with (String.eqb (fn_name f) name);destruct (String.eqb (fn_name f) name) eqn:S.
      all: try (apply String.eqb_eq in S; unfold appended_name in P;rewrite S in P; rewrite P).
      all: reflexivity. }
  unfold code_order. rewrite filter_app. unfold kernel_codes.
  rewrite filter_app, (Keep negb), (Keep (fun b => b)).
  destruct (String.eqb name "operands_of"); cbn [negb List.app];
    rewrite ?List.app_nil_r, <- filter_app, firstn_skipn; reflexivity.
Qed.

Lemma code_order_extension : forall fs caller rest,
  Forall (fun d => kernel_declaration d = true) fs ->
  kernel_declaration caller = false ->
  code_order (fs ++ caller :: rest) = code_order fs ++ caller :: rest.
Proof.
  intros fs caller rest All Outside.
  assert (Len : forall more, kernel_extent more = 0%nat ->
    kernel_extent (fs ++ more) = List.length fs).
  { intros more Empty. induction All as [|d ds Here All IH];[exact Empty|].
    cbn [List.app kernel_extent List.length]. now rewrite Here,IH. }
  pose proof (Len (caller :: rest) ltac:(cbn [kernel_extent];now rewrite Outside)) as Bound.
  specialize (Len [] eq_refl). rewrite List.app_nil_r in Len.
  unfold code_order. rewrite Bound,Len,firstn_app,firstn_all,skipn_app,skipn_all,
    PeanoNat.Nat.sub_diag. cbn [firstn skipn List.app]. now rewrite !List.app_nil_r.
Qed.

Lemma declaration_positions : forall P N fs code,
  map en_declared (call_entities P N fs code) =
    map (fun d => [(fn_file (snd d),fst d)]) fs /\
  map en_number (call_entities P N fs code) =
    map fst (NativeCxxSemantics.numbered (map snd fs) code).
Proof.
  intros P N fs. induction fs as [|[pos f] fs IH];intro code; [now split|].
  destruct (IH (Pos.succ code)) as [Sites Codes].
  cbn [map call_entities en_declared en_number NativeCxxSemantics.numbered fst snd].
  rewrite Sites,Codes. split; reflexivity.
Qed.

Lemma elaborated_source : forall files p,
  source_program files = Fine p ->
  exists tree, parse_files files = POk tree [] /\ elaborate (directives_of files) tree = Fine p.
Proof.
  intros files p H. unfold source_program in H.
  destruct (parse_files files) as [tree rest|msg pos] eqn:P; [|discriminate].
  apply parsed_completely in P. subst rest. exists tree. split; [reflexivity|exact H].
Qed.

Theorem kernel_source_elaborates :
  exists tree, parse_files kernel_sources = POk tree [] /\
    elaborate (directives_of kernel_sources) tree = Fine kernel_program.
Proof. exact (elaborated_source _ _ kernel_program_is_source). Qed.

Local Open Scope string_scope.
Lemma primitive_header_resolves :
  kernel_lookup "kernel/include/cppl/kernel/term.hpp" "Term::primitive" 0 <> None /\
  kernel_lookup "kernel/src/term.cpp" "Term::primitive" 0 = None.
Proof. vm_compute. split; [discriminate | reflexivity]. Qed.

(* Reader::accumulate must keep borrowing a const key in sum,
   and bind the local merged key as an rvalue reference in product. *)
Lemma accumulator_bindings :
  let key := TyName "std::vector" [TyName "Term" []] in
  let parameters := fun f => option_map par_type (nth_error (fn_params f) 1) in
  map (fun d => (fst d,fn_template (snd d),parameters (snd d)))
    (filter (fun d => String.eqb (fn_name (snd d)) "Reader::accumulate") kernel_functions)
  = [(299%positive,[],Some (TyRef (TyConst key))); (513%positive,[],Some (TyRRef key))].
Proof. vm_compute. reflexivity. Qed.

Lemma forwarding_calls : forall N codes e x key first t rest zero id,
  forwarded_key N (en_function e) = Some (x,key) ->
  member_code N codes e (first :: Typed t Lvalue zero :: rest) = Fine id ->
  same t (constant key) = true /\ id = en_number e.
Proof.
  intros * Shape. unfold member_code. rewrite Shape.
  destruct (same _ _);intro Selected;[split;[reflexivity|now injection Selected]|discriminate].
Qed.

Lemma moving_calls : forall N codes e x key first t rest zero id,
  forwarded_key N (en_function e) = Some (x,key) ->
  member_code N codes e (first :: Typed t Xvalue zero :: rest) = Fine id ->
  same t key = true /\ In (en_number e,id) codes.
Proof.
  intros * Shape. unfold member_code. rewrite Shape.
  destruct (find _ _) as [[source target]|] eqn:Found;[|discriminate].
  destruct (same t key) eqn:Key;[|discriminate].
  intro Selected. injection Selected as ->.
  apply find_some in Found as [Member Match]. cbn in Match.
  apply Pos.eqb_eq in Match. subst source. now split.
Qed.

Lemma unbound_move_refused : forall N e x key first t rest zero id,
  forwarded_key N (en_function e) = Some (x,key) ->
  member_code N [] e (first :: Typed t Xvalue zero :: rest) <> Fine id.
Proof. intros * Shape. unfold member_code. rewrite Shape. discriminate. Qed.

Lemma temporary_key_refused : forall N codes e x key first t rest zero id,
  forwarded_key N (en_function e) = Some (x,key) ->
  member_code N codes e (first :: Typed t Prvalue zero :: rest) <> Fine id.
Proof. intros * Shape. unfold member_code. rewrite Shape. discriminate. Qed.
