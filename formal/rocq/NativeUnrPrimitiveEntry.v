(* Connect the guarded overflow reads to the actual numbered call.
   Factor the continuations without changing when either initializer
   runs, the early return for unbounded integers or the unwind stack. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrRun NativeUnrAnswering NativeUnrBufferMachine
  NativeUnrBufferHost NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrIntegrated NativeUnrCallCoverage.
From CppL Require NativeUnrSource NativeUnrLibrary NativeUnrPrimitiveGuard NativeUnrPrimitiveStars
  NativeUnrPrimitiveMaximum NativeUnrRunWithin NativeUnrMarks NativeUnrCalls NativeUnrEveryPlatform.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Module L := NativeUnrLibrary.
Module T := NativeUnrSource.
Module G := NativeUnrPrimitiveGuard.
Module M := NativeUnrMarks.
Local Abbreviation enter code := (M.variant (M.mk_limit kernel_marks) 305 code).
Local Definition kind := ByValue (RClass C_Term).
Local Abbreviation run :=
  (T.exec_stmt kernel_names kernel_global kernel_layout kernel_tables kernel_marks G.site kind None).
Local Abbreviation done := (fun _ : links => L.done CNext).

Definition op_type := REnum ltac:(kernel_symbol "PrimOp").
Definition operands_type := RVec (RClass C_Term).
Definition params :=
  [Param (TyName "PrimOp" []) "op";
   Param (TyRef (TyConst (TyName "IntType" []))) "type";
   Param (TyName "std::vector" [TyName "Term" []]) "operands"].
Definition earlier := SIf false SSkip
  (CExpr (EBin BLogAnd (EBin BLogAnd (EId "lhs" []) (EId "rhs" []))
    (ECall (EFunction 501) [EId "type" []])))
  (SBlock (SReturn (Some (ECall (EFunction 233) [EId "kBoolean" [];EInt 1 SufNone])))) SSkip.
Definition statements tail rest := SBlock (SSeq (G.source "lhs" 0) (SSeq (G.source "rhs" 1)
  (SSeq earlier (SSeq (G.guarded tail) rest)))).

Local Lemma code_at : exists f tail rest, kernel_function 305 = Some f /\ scope_of f = G.site /\
  fn_params f = params /\ fn_defaults f = [None;None;None] /\
  fn_class f = "" /\ fn_noexcept f = false /\ kind_of kernel_names G.site (fn_return f) = Some kind /\
  fn_body f = Some (statements tail rest).
Proof.
  let found := eval vm_compute in (kernel_function 305) in
  lazymatch found with Some ?f => exists f end.
  vm_compute. do 2 eexists. repeat split.
Qed.

Definition by_value t r (k : place -> L.prog rv) :=
  L.sequel (L.into kernel_layout t r) (fun v => L.with_cell v k).

Definition arguments x y z k :=
  by_value op_type x (fun p =>
    L.bind_reference kernel_layout (RClass C_IntType) y (fun q =>
      by_value operands_type z (fun r => k p q r))).

Definition links_at p q r :=
  [("operands",LObj operands_type r);("type",LRef (RClass C_IntType) q);("op",LObj op_type p)].

Local Lemma bound : forall code x y z (k : links -> L.prog rv),
  T.bind_entry kernel_names kernel_layout kernel_marks G.site code 0 params [x;y;z] [] k =
  arguments x y z (fun p q r => k (links_at p q r)).
Proof.
  intros. unfold params. cbn [T.bind_entry].
  assert (Op : resolved kernel_names G.site (TyName "PrimOp" []) = Some op_type)
    by (vm_compute; reflexivity).
  assert (Ty : resolved kernel_names G.site (TyRef (TyConst (TyName "IntType" []))) =
    Some (RClass C_IntType)) by (vm_compute; reflexivity).
  assert (Vec : resolved kernel_names G.site (TyName "std::vector" [TyName "Term" []]) =
    Some operands_type) by (vm_compute; reflexivity).
  rewrite (NativeUnrPrimitiveMaximum.direct _ _ _ _ _ _ Op ltac:(discriminate)),
    (NativeUnrPrimitiveMaximum.direct _ _ _ _ _ _ Ty ltac:(discriminate)),
    (NativeUnrPrimitiveMaximum.direct _ _ _ _ _ _ Vec ltac:(discriminate)).
  reflexivity.
Qed.

Definition literal j env (k : rty -> place -> L.prog control) :=
  let init := match G.source "" j with SDecl _ _ i => i | _ => INone end in
  L.sequel (T.init_value kernel_names kernel_global kernel_layout kernel_tables kernel_marks
    G.site env RAny init) (fun v =>
      T.with_object kernel_tables kernel_marks None RAny v
        (fun p => k (declared_type kernel_names kernel_global kernel_tables G.site (T.declared env) RAny init) p)).

Definition compute p q r tail rest :=
  let env := links_at p q r in
  L.sequel (L.then_ (literal 0 env (fun a left =>
    literal 1 (("lhs",LObj a left)::env) (fun b right =>
      let ls := G.locals a left b right (LObj operands_type r) (LRef (RClass C_IntType) q) (LObj op_type p) in
      run ls earlier (fun _ => run ls (G.guarded tail) (fun ls => run ls rest done)))))
    (L.done CNext)) (T.returned kind).

Definition entered args tail rest :=
  match args with
  | [x;y;z] => arguments x y z (fun p q r => compute p q r tail rest) Return
  | _ => Stuck Control
  end.

Local Lemma source_entry : exists tail rest, forall code args,
  kernel_enter (enter code) args = entered args tail rest.
Proof.
  destruct code_at as (f & tail & rest & Fn & Scope & Params & Defaults & Class & Quiet & Kind & Body).
  exists tail,rest. intros code args.
  rewrite (NativeUnrRunWithin.entered_function _ _ _ _ Fn).
  unfold T.run_function. rewrite Scope,Body,Kind,Quiet,Class.
  cbn [String.eqb orb]. unfold T.complete. rewrite Defaults,Params.
  destruct args as [|x [|y [|z [|w rest']]]]; try reflexivity.
  cbn zeta. rewrite bound. reflexivity.
Qed.

Definition guarded prior i sigma pi trace u :=
  NativeUnrPrimitiveStars.guarded_step prior i sigma pi trace u /\
  exists tail rest, forall code args,
    let cmd := entered args tail rest in
    kernel_enter (enter code) args = cmd /\
    forall E rho ret K own h,
    u = Within point (E,(rho,PRunning (Invoke (enter code) args ret) K own h)) ->
    NativeUnrTarget.path (integrated prior) (Calling point i sigma pi)
      (trace ++ [NativeUnrTarget.Action Control])
      (Within point (E,(rho,PRunning cmd (Caller ret::K) own h))).

Theorem invocation : forall prior f i sigma pi trace u, let H := integrated prior in
  let s := Calling point i sigma pi in
  start H source_octets f s -> NativeUnrTarget.path H s trace u ->
  guarded prior i sigma pi trace u.
Proof.
  intros prior f i sigma pi trace u H s Start Path.
  split; [exact (NativeUnrPrimitiveStars.early prior _ _ _ _ _ _ Start Path)|].
  destruct source_entry as (tail & rest & Entry). exists tail,rest.
  intros code args cmd. split; [exact (Entry _ _)|]. intros E rho ret K own h ->.
  unfold cmd. rewrite <- (Entry code args), <- NativeUnrCalls.same_entered.
  destruct (NativeUnrIntegrated.original prior _ _ Start) as (j & Read & Sym & _).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in Read.
  injection Read as <-. rewrite NativeUnrAnswering.symbol_answered in Sym. subst f.
  refine (proj2 (client_step prior _ _ _ _ _ _ _ Start Path _)).
  destruct code_at as (g & _ & _ & Decl & _).
  unfold stepP, advance, ppace. cbn [fst snd pstep pperform parranges].
  unfold join. rewrite (proj1 (kernel_function_entry _ _ code Decl)).
  reflexivity.
Qed.
