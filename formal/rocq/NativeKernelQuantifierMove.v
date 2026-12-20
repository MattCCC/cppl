From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactTerms NativeKernelIntFactTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.


(* When the proposition parameter is consumed the object remains moved
   from, including if allocation of the box subsequently fails. *)
Lemma forall_moved : forall refuse w s A i g M n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  below n M -> i < n -> fits_width w -> copying (VObj C_Proposition A) = CopyOk ->
  (forall m, n <= m -> Q (State ((i, Cell g VMoved) :: M) m)
    (RVal (quantify (enc_ty (TInt w s)) (VObj C_Proposition A)))) ->
  (forall m e, n <= m -> only_allocation e -> E (State ((i, Cell g VMoved) :: M) m) e) ->
  wp (kernel refuse (prop_header "Proposition::for_all" 0)
    [RVal (enc_ty (TInt w s)); RMove (at_cell i)]) Q E
    (State ((i, Cell g (VObj C_Proposition A)) :: M) n).
Proof.
  intros refuse w s A i g M n Q E H L W C K X.
  numerals. enter. inline_props. fact_run.
  all: first [apply K; lia | apply X; [lia | assumption]].
Qed.

Lemma all2_moved : forall refuse a w s A i g M n (Q : state -> rv -> Prop) (E : state -> exception_kind -> Prop),
  below n M -> i < n -> fits_width w ->
  gives ((i, Cell g (VObj C_Proposition A)) :: M) (RLoc a) (V_int w s) ->
  fetch ((i, Cell g VMoved) :: M) a = Some (V_int w s) ->
  copying (VObj C_Proposition A) = CopyOk ->
  (forall m, n <= m -> Q (State ((i, Cell g VMoved) :: M) m)
    (RVal (quantify (enc_ty (TInt w s)) (quantify (enc_ty (TInt w s)) (VObj C_Proposition A))))) ->
  (forall m e, n <= m -> only_allocation e -> E (State ((i, Cell g VMoved) :: M) m) e) ->
  wp (kernel refuse (ints "all2" 0) [RLoc a; RMove (at_cell i)]) Q E
    (State ((i, Cell g (VObj C_Proposition A)) :: M) n).
Proof.
  intros refuse a w s A i g M n Q E H L W G New C K X.
  pose proof (below_cons n i (Cell g VMoved) M H L) as After.
  pose proof (below_cons n i (Cell g (VObj C_Proposition A)) M H L) as Before.
  references. numerals. enter. inline_props. fact_run.
  all: try (cbn [s_pair Pos.eqb] in *;fact_run).
  all: first [apply K; lia | apply X; [lia | assumption]].
Qed.
