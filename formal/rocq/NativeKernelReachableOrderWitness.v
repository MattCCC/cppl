(* The environment of check_under at the two recursive calls of its
   induction branch. The bindings follow the parameter list and the
   declarations in scope, with the types the interpreter resolves. Heap
   facts about the named cells then give a recorded premise site. *)
From Stdlib Require Import String List Bool Arith ZArith Lia.
From CppL Require Import Syntax Semantics Typing NativeExecution NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLogic NativeKernelValues NativeKernelTrees
  NativeKernelTypes NativeKernelInterface NativeKernelEntryOrder NativeKernelCallSites
  NativeKernelIntegerFactoryParts NativeKernelRecursivePremiseSites NativeKernelPremiseOperands
  NativeKernelPremiseEvidence NativeKernelPremiseArguments NativeKernelDirectDepths
  NativeKernelReachableOrderSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition no_function := Func "" "" false "" false false false [] [] [] TyAuto [] None.
Definition under_function : func :=
  match kernel_function recursive_id with Some f => f | None => no_function end.

Lemma under_listed : kernel_function recursive_id = Some under_function.
Proof. vm_compute. reflexivity. Qed.

Lemma under_owner : In (recursive_id,under_function) kernel_functions.
Proof. apply lookup_member. vm_compute. reflexivity. Qed.

Lemma under_sites : forall kd,
  In (recursive_id,premise_args kd) (premise_sites recursive_id under_function).
Proof. intros [];vm_compute;repeat first [left;reflexivity|right]. Qed.

Fixpoint flat (s : stmt) : list stmt :=
  match s with SSeq a b => flat a ++ flat b | SBlock a => flat a | _ => [s] end.

Definition branch_of (x : string) (s : stmt) : option (cty * list stmt) :=
  match find (fun s => match s with
      | SIf _ _ (CDecl _ y _) _ _ => String.eqb x y | _ => false end) (flat s) with
  | Some (SIf _ _ (CDecl t _ _) a _) => Some (t,flat a)
  | _ => None
  end.

Definition declaration (x : string) (ss : list stmt) : option (cty * init) :=
  match find (fun s => match s with SDecl _ y _ => String.eqb x y | _ => false end) ss with
  | Some (SDecl t _ i) => Some (t,i)
  | _ => None
  end.

(* A parameter or a condition declaration, then a local declaration,
   as NativeCxxSemantics binds them. *)
Definition bound (sc : scope) (env : environment) (t : cty) (x : string) (p : place) :=
  match resolved kernel_names sc t with
  | Some u => (x,if is_reference t then BRef u p else BObj u p) :: env
  | None => env
  end.

Definition local (sc : scope) (env : environment) (x : string) (d : option (cty * init))
    (p : place) :=
  match d with
  | Some (t,i) =>
      if is_reference t then bound sc env t x p else
      match local_type kernel_names sc env t with
      | Some u => (x,BObj (declared_type kernel_names kernel_global kernel_tables sc env u i) p) :: env
      | None => env
      end
  | None => env
  end.

Definition declared_environment (arguments : list place) (induction quantified motive type : place) :=
  let sc := scope_of under_function in
  let body := match fn_body under_function with Some s => s | None => SSkip end in
  let env := fold_left (fun env a => bound sc env (par_type (fst a)) (par_name (fst a)) (snd a))
    (combine (fn_params under_function) arguments) [] in
  match branch_of "induction" body with
  | Some (t,ss) =>
      let env := bound sc env t "induction" induction in
      let env := local sc env "quantified" (declaration "quantified" ss) quantified in
      let env := local sc env "motive" (declaration "motive" ss) motive in
      local sc env "type" (declaration "type" ss) type
  | None => env
  end.

Definition induction_environment (context locals assumptions proposition proof limits depth
    induction quantified motive type : place) : environment :=
  Eval vm_compute in declared_environment
    [context;locals;assumptions;proposition;proof;limits;depth] induction quantified motive type.

Theorem induction_environment_declared : forall c l a p f m d i q o t,
  induction_environment c l a p f m d i q o t =
    declared_environment [c;l;a;p;f;m;d] i q o t /\
  map fst (induction_environment c l a p f m d i q o t) =
    ["type";"motive";"quantified";"induction";"depth";"limits";"proof";"proposition";
     "assumptions";"locals";"context"].
Proof. intros. split;vm_compute;reflexivity. Qed.

Definition induction_roles E kd c l a p f m d i q o t :=
  entry_roles E (kernel E) under_function (induction_environment c l a p f m d i q o t)
    (premise_args kd).

Lemma induction_environment_valid : forall E c l a p f m d i q o t,
  valid_environment E (induction_environment c l a p f m d i q o t).
Proof.
  intros. unfold induction_environment.
  repeat first [apply valid_object|apply valid_reference]. apply empty_environment_valid.
Qed.

Theorem induction_site_reached : forall E kd M n c l a p f m d i q o t ty w s P obj v z,
  (kd = BaseCase \/ kd = StepCase /\ (int_ok w = true /\ s = false \/ w = 0 /\ s = true)) ->
  fetch M t = Some (V_int w s) -> fetch M o = Some (VOpt ty (Some (enc_of_prop P))) ->
  fits_width w -> prop_fits P ->
  fetch M i = Some (VPtr (Some obj)) -> fetch M (member obj (evidence_key kd)) = Some (box v) ->
  fetch M d = Some (V_index z) -> below n M ->
  premise_reached E (induction_roles E kd c l a p f m d i q o t)
    (spread (induction_roles E kd c l a p f m d i q o t) (kernel E recursive_id)) (State M n).
Proof.
  intros * Kind Typed Motive Width Fits Pointer Boxed Depth Fresh.
  exists under_function,(induction_environment c l a p f m d i q o t),kd,M,n.
  split;[reflexivity|]. split;[exact under_owner|]. split;[exact (under_sites kd)|].
  split;[reflexivity|]. split;[reflexivity|].
  split;[destruct Kind as [->|[-> _]];reflexivity|].
  split;[|split;[exact Fresh|apply induction_environment_valid]].
  assert (Named : forall x b, assoc x (induction_environment c l a p f m d i q o t) = Some b ->
    forall u r, b = BObj u r \/ b = BRef u r -> cell_named (induction_environment c l a p f m d i q o t) x r).
  { intros x b Get u r [->| ->];exists u;[left|right];exact Get. }
  split;[|split;[|split]].
  - refine (InductionFrame _ _ kd t o ty w s P _ _ Typed _ Motive Width Fits).
    + destruct Kind as [->|[-> Ok]];[now left|right;now split].
    + exact (Named "type" _ eq_refl _ _ (or_intror eq_refl)).
    + exact (Named "motive" _ eq_refl _ _ (or_introl eq_refl)).
  - exists i,obj,v. split;[|now split].
    destruct Kind as [->|[-> _]];exact (Named "induction" _ eq_refl _ _ (or_introl eq_refl)).
  - exists d,z. split;[exact (Named "depth" _ eq_refl _ _ (or_introl eq_refl))|exact Depth].
  - intros x [<-|[<-|[<-|[<-|[]]]]].
    + exists c. exact (Named "context" _ eq_refl _ _ (or_intror eq_refl)).
    + exists l. exact (Named "locals" _ eq_refl _ _ (or_intror eq_refl)).
    + exists a. exact (Named "assumptions" _ eq_refl _ _ (or_intror eq_refl)).
    + exists m. exact (Named "limits" _ eq_refl _ _ (or_intror eq_refl)).
Qed.
