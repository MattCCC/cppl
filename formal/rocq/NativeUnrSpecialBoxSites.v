(* Every occurrence in the elaborated client, using the checked
   enumeration of NativeUnrTableUses. In particular there is no
   assignment to a Box and no direct call of a Box copy constructor.
   Copying an enclosing object uses the implicit copy operation. *)
From Stdlib Require Import List String Bool ZArith Arith.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxMachine
  NativeCxxSemantics NativeKernelProgram.
From CppL Require NativeCxxElaboration NativeCxxTyping NativeUnrTableUses
  NativeUnrMarks NativeUnrLibrary NativeUnrMachine NativeUnrRun NativeUnrSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module U := NativeUnrTableUses.
Module Ty := NativeCxxTyping.
Module El := NativeCxxElaboration.
Module A := NativeUnrMachine.
Module L := NativeUnrLibrary.
Module M := NativeUnrMarks.
Module R := NativeUnrRun.
Module Text := NativeUnrSource.

Definition make_box x := ECall (EFunction 10) [ECall (EId "std::move" []) [EId x []]].
Definition built e :=
  match e with
  | ECall (EFunction 10) [ECall (EId f []) [EId x []]] => String.eqb f "std::move" && negb (String.eqb x "std::is_same_v")
  | _ => false end.
Definition factory_type args :=
  match args with
  | [El.Typed (TyName "Proposition" [] | TyName "ProofTerm" []) Xvalue false] => true
  | _ => false end.
Definition read_by (i : positive) r :=
  match r with
  | Ty.Operand (EUn UDeref _) 0 => true
  | Ty.Operand (EArrow _ "node") 0 => Pos.eqb i 321
  | Ty.Operand (ECall (EMethod _ false 7 17) []) 0 => Pos.eqb i 323
  | Ty.Operand (ECall (EId f []) [_]) 0 =>
      Pos.eqb i 323 && member_of f ["defer_proposition"; "defer_proof"; "defer_certificate"]
  | Ty.Operand (ECall (EMethod _ false 7 18) []) 0 => (Pos.eqb i 11 || Pos.eqb i 12 || Pos.eqb i 19)
  | Ty.Operand (EUn UAddr _) 0 | Ty.Returned _ => Pos.eqb i 12
  | _ => false end.
Definition permitted (i : positive) r e args t c :=
  if El.named "Box" t then
    match c with Lvalue => read_by i r | Prvalue => built e && factory_type args | _ => false end
  else if member_of (El.class_name t) ["Proposition";"ProofTerm";"ArithmeticCertificate";"Acceptance";"Context"] then
    match r with
    | Ty.Operand (EAssign _ rhs) 0 =>
        (Pos.eqb i 32 || Pos.eqb i 34 || Pos.eqb i 40) ||
        match e,rhs with
        | EId "body" [], ECall (EFunction j) [_; ECall (EId "std::move" []) [EId "body" []]] =>
            El.named "Proposition" t &&
            ((Pos.eqb i 352 && Pos.eqb j 341) || (Pos.eqb i 422 && Pos.eqb j 417))
        | _,_ => false end
    | _ => true end
  else true.
Definition checked_site (i : positive) x :=
  match x with
  | Ty.Value r e args result =>
      (match e with
       | ECall (EFunction 10) _ => built e && factory_type args
       | ECall (EFunction (11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19)) _ => false
       | ECall (EMethod _ _ 7 j) _ => (Pos.eqb j 17 || Pos.eqb j 18)
       | _ => true end) &&
      match result with El.Typed t c _ => permitted i r e args t c | _ => true end
  | _ => true end.
Lemma sites_checked :
  forallb (fun y => checked_site (fst y) (snd y)) U.function_items = true /\
  forallb (checked_site 1%positive) U.declared_items = true.
Proof. vm_compute. split; reflexivity. Qed.

Theorem typed_sites : forall i r e args t c b, In (i,Ty.Value r e args (El.Typed t c b)) U.function_items ->
  permitted i r e args t c = true.
Proof.
  intros * Site. pose proof (U.tested _ _ _ (proj1 sites_checked) _ Site) as H.
  apply andb_true_iff in H. exact (proj2 H).
Qed.
Definition parsed :=
  flat_map (fun d => map (pair (fst d)) (Ty.function_expressions (snd d))) (Ty.client_functions kernel_functions).
Definition expressions (xs : list (positive * Ty.item)) :=
  flat_map (fun x => map (pair (fst x)) (U.expression_of (snd x))) xs.
Lemma listed_site : forall xs i e, forallb (fun y => checked_site (fst y) (snd y)) xs = true ->
  In (i,e) (expressions xs) -> exists r args result, checked_site i (Ty.Value r e args result) = true.
Proof.
  unfold expressions. intros xs i e Test H.
  apply in_flat_map in H as ([j x] & Site & Found).
  destruct x as [r a args result| |]; cbn [U.expression_of map In fst snd] in Found; try contradiction.
  destruct Found as [Eq|[]]. injection Eq as <- <-.
  exists r,args,result. exact (U.tested _ _ _ Test _ Site).
Qed.
Lemma parsed_site : forall i e, In (i,e) parsed ->
  exists r args result, checked_site i (Ty.Value r e args result) = true.
Proof.
  intros i e H. apply (listed_site _ i e (proj1 sites_checked)).
  assert (Eq : expressions U.function_items = parsed) by exact (proj1 U.text_complete).
  rewrite Eq. exact H.
Qed.
Definition evaluated sc env := Text.eval kernel_names kernel_global kernel_layout kernel_tables R.kernel_marks sc env.
Lemma factory_call : forall sc env x t p,
  String.eqb x "std::is_same_v" = false ->
  assoc "std::move" env = None -> assoc x env = Some (A.LObj t p) ->
  evaluated sc env (make_box x) = Text.call 10%positive [RMove p].
Proof.
  intros sc env x t p X Move At.
  assert (Sp : M.spans_of R.kernel_marks 10 = []) by (vm_compute; reflexivity).
  unfold evaluated, make_box. cbn [Text.eval Text.roles_in Text.drops_self]. rewrite Move, X.
  unfold Text.variable_named, Text.handed. rewrite At, Sp.
  reflexivity.
Qed.

Theorem constructors : forall i es, In (i,ECall (EFunction 10) es) parsed ->
  exists x, es = [ECall (EId "std::move" []) [EId x []]] /\
    forall sc env t p, assoc "std::move" env = None -> assoc x env = Some (A.LObj t p) ->
      evaluated sc env (ECall (EFunction 10) es) = Text.call 10%positive [RMove p].
Proof.
  intros i es Site. destruct (parsed_site _ _ Site) as (r & args & result & Good).
  apply andb_true_iff in Good as [G _]. apply andb_true_iff in G as [B _].
  clear Site. unfold built in B. destruct es as [|a [|b es]]; try discriminate B.
  all: cbv beta iota in B; repeat match type of B with context [match ?a with _ => _ end] =>
    destruct a; cbv beta iota in B; try discriminate B end.
  all: apply andb_true_iff in B as [->%String.eqb_eq X%negb_true_iff].
  eexists. split; [reflexivity|]. intros sc env t p Move At. exact (factory_call sc env _ t p X Move At).
Qed.
