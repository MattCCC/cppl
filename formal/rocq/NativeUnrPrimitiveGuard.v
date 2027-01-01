(* The guard of the overflow expressions in representability. In a
   truth conversion the only overloaded candidate is Scope. That
   object cannot dispatch to Box::operator* in the following read. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxOrder
  NativeCxxOrderBridge NativeCxxTyping NativeKernelProgram NativeKernelSourceDispatch
  NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrRun NativeUnrAnswering NativeUnrAdaptive NativeUnrBufferMachine NativeUnrBufferHost
  NativeUnrBufferSource NativeUnrBufferJoin NativeUnrBufferClient NativeUnrBufferEndpoint
  NativeUnrIntegrated NativeUnrCallCoverage NativeUnrPublishedHeap.
From CppL Require NativeUnrSource NativeUnrLibrary NativeUnrPrimitiveReads
  NativeUnrPrimitiveOperands NativeUnrBufferFuel NativeUnrMarks NativeUnrEveryPlatform.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Module R := NativeUnrPrimitiveReads.
Local Abbreviation launch i sigma pi := (Calling point i sigma pi).
Local Abbreviation live E rho c K own h := ((E,(rho,PRunning c K own h)) : point).
Local Abbreviation access := (NativeUnrTarget.Action Access).
Local Abbreviation control := (NativeUnrTarget.Action Control).
Local Abbreviation heap own h := (memory (view kernel_anatomy own h)).

Definition allowed v :=
  match v with VObj c _ => c = 9%positive | VIter _ _ => False | _ => True end.
Definition tested own h p :=
  root p < next (client h) /\ exists v, fetch (heap own h) p = Some v /\ allowed v.
Definition stable own h y :=
  heap own y = heap own h /\ next (client h) <= next (client y).

Lemma still : forall own h y p, stable own h y -> tested own h p -> tested own y p.
Proof.
  intros * [Same Le] [Low Seen]. split; [lia|now rewrite Same].
Qed.

Lemma ticking : forall own h, stable own h (ticked h).
Proof. intros. split; [reflexivity|cbn [ticked client next]; lia]. Qed.

Section Reached.
Variable prior : list value.
Variable i : invocation.
Variable sigma : nat -> nat.
Variable pi : nat -> NativeUnrPlatforms.reply.
Variable E : platform.
Variable rho : nat -> nat.
Variable own : nat -> bool.
Local Abbreviation H := (integrated prior).
Local Abbreviation s := (launch i sigma pi).
Local Abbreviation here es c K h :=
  (NativeUnrTarget.path H s es (Within point (live E rho c K own h))).
Local Abbreviation here_p es p :=
  (NativeUnrTarget.path H s es (Within point (E,(rho,p)))).
Local Abbreviation begin := (start H source_octets (symbol i) s).

Lemma value_at : forall es h p k K, begin -> here es (Load p k) K h ->
  root p < next (client h) /\
  exists v, fetch (heap own h) p = Some v /\ R.saved E rho K own h (RLoc p) v /\
    here (es ++ [access]) (k v) K h.
Proof.
  intros es h p k K Start Path.
  destruct (proj2 (memory_prefix prior _ _ _ _ Start Path))
    as ((cl & _ & _ & Low) & Outside & (l & w & Resolve & _ & Fetch & Read) & _).
  destruct (R.loaded E rho K own h prior _ _ _ es (RLoc p) k Start Path) as (v & Safe & Next).
  split; [exact Low|]. exists v. split; [|exact (conj Safe Next)].
  specialize (Safe (fun x => Return (RVal x))). unfold stepP, advance, ppace in Safe.
  cbn [fst snd pstep pperform parranges] in Safe. rewrite Outside,Resolve,Fetch in Safe.
  destruct w; try discriminate Safe; now injection Safe as <-.
Qed.

Local Lemma cannot_escape : forall es h ex K, begin ->
  here_p es (PUnwound ex (Noexcept :: K) own h) -> False.
Proof.
  intros * Start Here.
  pose proof (proj2 (client_step prior _ _ _ _ _ (NativeUnrTarget.Action Unwind)
    (E,(rho,PStopped Terminated)) Start Here eq_refl)) as Ended.
  destruct (caller_exit prior _ _ _ _ Terminated Start Ended eq_refl)
    as (actual & _ & _ & t & [] & Eq & _); discriminate.
Qed.

Local Lemma granted : forall es h K ds c, begin -> here es (Acquire ds c) (Noexcept::K) h ->
  here (es ++ [RequestAt (next (client h)) 0 ds]) c (Noexcept::K) (ticked h).
Proof.
  intros * Start Path.
  pose proof (fun e z => client_step prior _ _ _ _ _ e z Start Path) as Next.
  unfold stepP, advance, ppace in Next. cbn [fst snd pstep pperform parranges] in Next.
  destruct (serve E (next (client h)) 0 ds) as [ex|];
    [exact (False_rect _ (cannot_escape _ _ _ _ Start (proj2 (Next _ _ eq_refl))))|].
  exact (proj2 (Next _ _ eq_refl)).
Qed.

Local Lemma copied : forall es h v k K, begin -> here es (L.copy v k) (Noexcept::K) h ->
  exists fs y, stable own h y /\ here (es ++ fs) (k v) (Noexcept::K) y.
Proof.
  intros * Start Path. unfold L.copy in Path. destruct (copying v).
  - destruct (owns_storage v).
    + exists [RequestAt (next (client h)) 0 (copy_needs v)],(ticked h).
      exact (conj (ticking _ _) (granted _ _ _ _ _ Start Path)).
    + exists [],h. rewrite app_nil_r. split; [now split|exact Path].
  - pose proof (granted _ _ _ _ _ Start Path) as Paid.
    exact (False_rect _ (cannot_escape _ _ _ _ Start (proj2 (client_step prior _ _ _ _ _
      (NativeUnrTarget.Action Throw) (E,(rho,PUnwound InvalidBoxFailure (Noexcept::K) own (ticked h)))
      Start Paid eq_refl)))).
  - exact (False_rect _ (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start Path _ eq_refl)).
Qed.

Local Lemma flag : forall es h p k K, begin -> here es (Invoke 28 [RLoc p] k) K h ->
  exists fs y w, stable own h y /\ here (es ++ fs) (k (RVal w)) K y.
Proof.
  intros * Start Here.
  assert (Mark : NativeUnrMarks.mark_at kernel_marks 28 = None) by (vm_compute; reflexivity).
  assert (Next : here (es ++ [control]) (NativeUnrHost.entered captured 28 [RLoc p])
      (Caller k::K) h).
  { refine (proj2 (client_step prior _ _ _ _ _ _ _ Start Here _)).
    unfold stepP, advance, ppace. cbn [fst snd pstep pperform parranges].
    unfold join. now rewrite Mark. }
  rewrite NativeUnrBufferFuel.flag_body in Next.
  pose proof (proj2 (client_step prior _ _ _ _ _ control _ Start Next eq_refl)) as Inside.
  cbn [fst snd pstep pperform parranges] in Inside.
  cbn [L.into L.obtain L.sequel L.load] in Inside.
  destruct (value_at _ _ _ _ _ Start Inside) as (_ & v & _ & _ & Found).
  destruct (copied _ _ _ _ _ Start Found) as (fs & y & Same & Got).
  cbn [L.initialize] in Got. unfold L.given in Got.
  destruct (coerce _ _ _ _) as [w|];
    [|exact (False_rect _ (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start Got _ eq_refl))].
  pose proof (proj2 (client_step prior _ _ _ _ _ control
    (live E rho (Return (RVal w)) (Caller k::K) own y) Start Got eq_refl)) as Leave.
  pose proof (proj2 (client_step prior _ _ _ _ _ control
    (live E rho (k (RVal w)) K own y) Start Leave eq_refl)) as Resume.
  rewrite <- !app_assoc in Resume. eexists. exists y,w. exact (conj Same Resume).
Qed.

Local Lemma truthy : forall es h v k K, begin -> here es (L.truthy v k) K h ->
  exists b, here es (k b) K h.
Proof.
  intros * Start Here.
  pose proof (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start Here) as Safe.
  destruct v; try solve [exfalso; exact (Safe _ eq_refl)].
  all: try match goal with t : ikind |- _ => destruct t end.
  all: first [eexists; exact Here|exfalso; exact (Safe _ eq_refl)].
Qed.

Lemma condition : forall es h p k K, begin ->
  here es (T.truth (casts kernel_tables) (RLoc p) k) K h ->
  exists fs y b, stable own h y /\ tested own y p /\ here (es ++ fs) (k b) K y.
Proof.
  intros * Start Here. cbn [T.truth L.read L.sequel L.load] in Here.
  destruct (value_at _ _ _ _ _ Start Here) as (Low & v & Read & _ & Next).
  destruct v; try solve [
    destruct (truthy _ _ _ _ _ Start Next) as [b Resume];
    exists [access],h,b; split; [now split|]; split; [split; [exact Low|eexists; split; [exact Read|exact I]]|exact Resume]].
  all: try solve [exfalso; exact (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start Next _ eq_refl)].
  change (casts kernel_tables) with [(9%positive,28%positive)] in Next.
  cbn [for_class] in Next.
  destruct (Pos.eqb_spec c 9) as [Eq|Bad];
    [|exact (False_rect _ (R.admissible _ _ _ _ _ prior _ _ _ _ _ Start Next _ eq_refl))].
  destruct (flag _ _ _ _ _ Start Next) as (fs & y & w & Same & Resume).
  destruct (truthy _ _ w _ _ Start Resume) as [b Taken].
  rewrite <- app_assoc in Taken. exists ([access] ++ fs),y,b.
  split; [exact Same|]. split; [apply (still _ _ _ _ Same)|exact Taken].
  split; [exact Low|]. eexists. split; [exact Read|]. cbn [allowed]. congruence.
Qed.
End Reached.

(* The three nontrivial dereferences of overflow arguments are the
   three arms of one guarded switch. The values in scope are left
   arbitrary, including the types inferred for lhs and rhs. *)
Definition site := Scope [""] "" "kernel/src/arithmetic.cpp" [].
Definition pair := CExpr (EBin BLogAnd (EId "lhs" []) (EId "rhs" [])).
Definition actuals := [EUn UDeref (EId "lhs" []);EUn UDeref (EId "rhs" []);EUn UAddr (EId "exact" [])].
Definition arm name := SSeq (SExpr (EAssign (EId "overflowed" [])
    (ECall (EId name []) actuals))) SBreak.
Definition cases :=
  [([LCase (EId "PrimOp::AddFits" [])],arm "__builtin_add_overflow");
   ([LCase (EId "PrimOp::SubFits" [])],arm "__builtin_sub_overflow");
   ([LDefault],arm "__builtin_mul_overflow")].
Definition branch tail := SBlock (SSeq (SDecl (TyName "Wide" []) "exact" (IEq (EInt 0 SufNone)))
  (SSeq (SDecl (TyName "bool" []) "overflowed" (IEq (EBool true)))
    (SSeq (SSwitch (EId "op" []) cases) tail))).
Definition guarded tail := SIf false SSkip pair (branch tail) SSkip.

Local Definition starred e :=
  match e with
  | ECall (EId name _) (EUn UDeref _ :: _ :: _) =>
      if is_library name then [e] else []
  | _ => [] end.
Definition sites := flat_map (fun row => map (fun e => (fst row,e))
  (flat_map starred (NativeUnrCallCoverage.text (snd row)))) kernel_functions =
  map (fun name => (305%positive,ECall (EId name []) actuals))
    ["__builtin_add_overflow";"__builtin_sub_overflow";"__builtin_mul_overflow"].
Lemma selected : sites.
Proof. vm_compute. reflexivity. Qed.

Local Definition source x j := SDecl (TyConst TyAuto) x
  (IEq (ECall (EFunction 304) [EIndex (EId "operands" []) (EInt j SufNone); EId "type" []])).
Definition implementation := exists f before tail rest, kernel_function 305 = Some f /\ scope_of f = site /\
  map par_name (fn_params f) = ["op";"type";"operands"] /\
  fn_body f = Some (SBlock (SSeq (source "lhs" 0) (SSeq (source "rhs" 1)
    (SSeq before (SSeq (guarded tail) rest))))).
Lemma body : implementation.
Proof.
  unfold implementation. let found := eval vm_compute in (kernel_function 305) in
  lazymatch found with Some ?f => exists f end.
  vm_compute. do 3 eexists. repeat split.
Qed.

Definition locals a p b q args ty op : links :=
  [("rhs", LObj b q);("lhs", LObj a p);("operands",args);("type",ty);("op",op)].
Local Abbreviation run :=
  (T.exec_stmt kernel_names kernel_global kernel_layout kernel_tables kernel_marks site).
Local Abbreviation test :=
  (T.test kernel_names kernel_global kernel_layout kernel_tables kernel_marks site).
Definition star p := L.Operand NativeCxxOperands.Action false false
  (T.dereference (stars kernel_tables) (RLoc p)).
Definition address p := L.Operand NativeCxxOperands.Action false false
  (L.done (RVal (VPtr (Some p)))).
Definition operands p q out := [star p;star q;address out].
Definition dispatch name p q out :=
  L.operands false (operands p q out) (T.library_function kernel_layout name []).

Local Lemma guards : forall prior i sigma pi E rho own es h K a p b q args ty op k ret,
  let H := integrated prior in let s := launch i sigma pi in
  let ls := locals a p b q args ty op in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (Within point (live E rho (test ls pair k ret) K own h)) ->
  exists fs y ok, (ok = true -> tested own y p /\ tested own y q) /\
    NativeUnrTarget.path H s (es ++ fs) (Within point (live E rho (k ls ok ret) K own y)).
Proof.
  intros prior i sigma pi E rho own es h K a p b q args ty op k ret G z ls Start Path.
  let cmd := constr:(T.truth (casts kernel_tables) (RLoc p) (fun first =>
    (if first then L.sequel (T.truth (casts kernel_tables) (RLoc q))
      (fun second => L.done (RVal (VBool second))) else L.done (RVal (VBool false)))
       (fun r => T.truth (casts kernel_tables) r (fun w => k ls w ret)))) in
    change (NativeUnrTarget.path G z es (Within point (live E rho cmd K own h))) in Path.
  destruct (condition prior _ _ _ _ _ _ _ _ _ _ _ Start Path) as (fs & y & [|] & _ & One & Next).
  - destruct (condition prior _ _ _ _ _ _ _ _ _ _ _ Start Next)
      as (gs & w & [|] & Same & Two & More).
    all: exists (fs ++ gs),w; rewrite app_assoc.
    + exists true. split; [intro; exact (conj (still _ _ _ _ Same One) Two)|exact More].
    + exists false. split; [discriminate|exact More].
  - exists fs,y,false. split; [discriminate|exact Next].
Qed.

Definition checked_env a p b q args ty op out flag :=
  ("overflowed",LObj (RInt KBool) flag) :: ("exact",LObj (RInt (KI 128)) out)
    :: locals a p b q args ty op.

Local Lemma picked : forall v a b x y z,
  let which := L.switch v [([Some a],x);([Some b],y);([None],z)] in
  exists m later, (m = x \/ m = y \/ m = z) /\ which = L.run_groups (m::later).
Proof.
  intros v a b x y z which. unfold which,L.switch.
  cbn [L.select L.select_default existsb].
  destruct (same_value v a) as [[]|]; [|destruct (same_value v b) as [[]|]|destruct (same_value v b) as [[]|]];
    (do 2 eexists; split; [|reflexivity]; auto).
Qed.

Local Abbreviation eval :=
  (T.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks site).
Local Abbreviation next_control := (fun _ : links => L.done CNext).
Local Lemma first_call : forall ls kind cur name later ret,
  exists k, L.run_groups (run kind cur ls (arm name) next_control::later) ret =
    eval ls (ECall (EId name []) actuals) k.
Proof. intros. eexists. reflexivity. Qed.

Definition select_arm kind cur ls v :=
  L.switch v (T.switch_groups kernel_names site (fun s => run kind cur ls s next_control) v cases).

Lemma chooses : forall a p b q args ty op out flag kind cur v ret,
  let ls := checked_env a p b q args ty op out flag in
  exists name k, NativeUnrPrimitiveOperands.builtin name = true /\
    select_arm kind cur ls v ret = dispatch name p q out k.
Proof.
  intros a p b q args ty op out flag kind cur v ret ls.
  unfold select_arm,cases. cbn [T.switch_groups map T.case_label].
  let a := eval vm_compute in (enumerator kernel_names site "PrimOp::AddFits") in
  let b := eval vm_compute in (enumerator kernel_names site "PrimOp::SubFits") in
  change (enumerator kernel_names site "PrimOp::AddFits") with a;
  change (enumerator kernel_names site "PrimOp::SubFits") with b; cbn iota.
  match goal with
  | |- context [L.switch v [([Some ?left],?x);([Some ?right],?y);([None],?z)]] =>
      destruct (picked v left right x y z) as (m & later & Names & Chosen)
  end.
  rewrite Chosen. destruct Names as [->|[->| ->]].
  all: match goal with
  | |- context [run _ _ _ (arm ?name) _] =>
      destruct (first_call ls kind cur name later ret) as [k Ready];
      exists name,k; split; [reflexivity|rewrite Ready; reflexivity]
  end.
Qed.

Local Lemma open_branch : forall a p b q args ty u op kind cur tail ret,
  let ls := locals a p b q args ty (LObj u op) in
  exists k, run kind cur ls (branch tail) next_control ret = Begin (VInt (KI 128) 0) k /\
  forall out, exists l, k out = Begin (VBool true) l /\
  forall flag, exists m, l flag = Load op m /\
  forall v, exists c, m v = select_arm kind cur (checked_env a p b q args ty (LObj u op) out flag) v c.
Proof.
  intros a p b q args ty u op kind cur tail ret ls.
  eexists. split; [reflexivity|]. intro out.
  match goal with |- exists _, ?x = _ /\ _ =>
    let w := eval hnf in x in match w with Begin ?v ?f => exists f end end.
  split; [reflexivity|]. intro flag.
  match goal with |- exists _, ?x = _ /\ _ =>
    let w := eval hnf in x in match w with Load ?v ?f => exists f end end.
  split; [reflexivity|]. intro v.
  eexists. reflexivity.
Qed.

Local Lemma under_fresh : forall own h v p,
  new_automatic own h v -> tested own h p -> tested own (NativeUnrBufferClient.declared v h) p.
Proof.
  intros * (_ & _ & View & _) [Low Seen]. split; [apply Nat.lt_lt_succ_r; exact Low|].
  rewrite View. cbn [memory]. rewrite NativeCxxLogic.fetch_there by lia. exact Seen.
Qed.

Local Lemma install : forall prior i sigma pi E rho own es h K p q v k,
  let H := integrated prior in let s := launch i sigma pi in let n := next (client h) in
  let y := NativeUnrBufferClient.declared v h in
  start H source_octets (symbol i) s ->
  NativeUnrTarget.path H s es (Within point (live E rho (Begin v k) K own h)) ->
  tested own h p -> tested own h q ->
  tested own y p /\ tested own y q /\
  NativeUnrTarget.path H s (es ++ [BeginCell v])
    (Within point (live E rho (k (at_cell n)) (Automatic n::K) own y)).
Proof.
  intros prior i sigma pi E rho own es h K p q v k H s n y Start Path A B.
  pose proof (under_fresh own h v) as Fresh.
  pose proof (proj2 (memory_prefix prior _ _ _ _ Start Path)) as New.
  exact (conj (Fresh p New A) (conj (Fresh q New B)
    (proj2 (client_step prior _ _ _ _ _ _ _ Start Path eq_refl)))).
Qed.

Definition guarded_step prior i sigma pi es u :=
  sites /\ implementation /\
  let H := integrated prior in let s := launch i sigma pi in
  forall E rho own h K a p b q args ty uop op kind cur tail k ret,
  let ls := locals a p b q args ty (LObj uop op) in
  u = Within point (live E rho (run kind cur ls (guarded tail) k ret) K own h) ->
  (exists fs y, NativeUnrTarget.path H s (es ++ fs)
    (Within point (live E rho (k ls ret) K own y))) \/
  (exists fs y name out flag cont,
    let stack := Automatic (root flag)::Automatic (root out)::K in
    NativeUnrPrimitiveOperands.builtin name = true /\ tested own y p /\ tested own y q /\
    NativeUnrTarget.path H s (es ++ fs)
      (Within point (live E rho (dispatch name p q out cont) stack own y))).

Theorem guarded_prefix : forall prior f i sigma pi es u,
  let H := integrated prior in let s := launch i sigma pi in
  start H source_octets f s -> NativeUnrTarget.path H s es u ->
  guarded_step prior i sigma pi es u.
Proof.
  intros prior f i sigma pi es u H s Start Path.
  split; [exact selected|]. split; [exact body|].
  destruct (NativeUnrIntegrated.original prior _ _ Start) as (j & Read & Sym & _).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in Read.
  injection Read as <-. rewrite NativeUnrAnswering.symbol_answered in Sym. subst f.
  intros H' s' E rho own h K a p b q args ty uop op kind cur tail k ret ls ->.
  set (arg := LObj uop op).
  set (resume := fun c => (match c with CNext => k ls | _ => L.done c end) ret).
  destruct (guards prior i sigma pi E rho own es h K a p b q args ty arg
    (fun env ok => if ok then run kind cur env (branch tail) next_control else L.done CNext)
    resume Start Path) as (fs & y & [|] & Both & Next); [right|left; now exists fs,y].
  destruct (Both eq_refl) as [A B].
  destruct (open_branch a p b q args ty uop op kind cur tail resume) as (first & Open & After).
  change (NativeUnrTarget.path H s (es ++ fs)
    (Within point (live E rho (run kind cur ls (branch tail) next_control resume) K own y))) in Next.
  unfold ls in Next. rewrite Open in Next.
  destruct (install prior _ _ _ _ _ _ _ _ _ p q _ _ Start Next A B) as (AA & BB & More).
  set (out := at_cell (next (client y))).
  destruct (After out) as (second & Init & Then). fold out in More. rewrite Init in More.
  destruct (install prior _ _ _ _ _ _ _ _ _ p q _ _ Start More AA BB) as (LHS & RHS & Now).
  set (flag := at_cell (S (next (client y)))).
  destruct (Then flag) as (third & LoadOp & Last).
  cbn [NativeUnrBufferClient.declared client next] in Now. fold flag in Now. rewrite LoadOp in Now.
  destruct (value_at prior _ _ _ _ _ _ _ _ _ _ _ Start Now) as (_ & v & _ & _ & Choose).
  destruct (Last v) as (finish & Switch). rewrite Switch in Choose.
  destruct (chooses a p b q args ty arg out flag kind cur v finish)
    as (name & cont & Op & Call). unfold arg in Call. rewrite Call in Choose.
  rewrite <- !app_assoc in Choose.
  do 2 eexists. exists name,out,flag,cont. exact (conj Op (conj LHS (conj RHS Choose))).
Qed.
