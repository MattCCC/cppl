(* The polynomial path through normalize_primitive in kernel/src/arithmetic.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelFactSteps NativeKernelReader NativeKernelWork NativeKernelReading NativeKernelRendering
  NativeKernelTreeCopies NativeKernelPrimitiveResults NativeKernelContext NativeKernelPrimitiveStart NativeKernelPolynomial.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* Binding a temporary for the duration of a call by const reference is
   equivalent to calling with a reference into a fresh cell. *)
Lemma bind_temporary : forall refuse c v (k : place -> exec rv) d n M,
  has_type (RClass c) v = true ->
  bind_reference refuse kernel_layout (RClass c) (RLoc (at_cell n)) k d
    (State ((n, Cell 0 v) :: M) (S n)) =
  k (at_cell n) d (State ((n, Cell 0 v) :: M) (S n)).
Proof.
  intros. cbv beta iota delta [bind_reference chain peek memory].
  unfold at_cell. rewrite fetch_here. cbn [path_get]. rewrite H. reflexivity.
Qed.

Ltac temporary_execution refuse o k H X :=
  exists o; split; [|exact X]; exists (S k); intros [|d] L; [lia|];
  rewrite <- (H (S d) ltac:(lia));
  unfold with_cell, kernel; cbn [kernel_at next memory];
  generalize (kernel_at refuse d); intros invoke;
  lazymatch goal with |- kernel_body ?r ?call ?i ?xs _ ?a = ?g =>
    lazymatch g with context [kernel_body _ _ _ ?ys _ ?b] =>
      let u := residual_body r call i xs in let v := residual_body r call i ys in
      change (kernel_body r call i xs) with u; change (kernel_body r call i ys) with v
    end
  end;
  cbn [located]; rewrite bind_temporary by reflexivity; reflexivity.

Lemma wp_read_temporary : forall refuse pr t M n Q E,
  wp (with_cell (enc_of_term t) (fun p =>
    kernel refuse (arithmetic_function "Reader::read" 0) [RLoc pr; RLoc p; RVal (VInt (KI 32) 0)])) Q E (State M n) ->
  wp (kernel refuse (arithmetic_function "Reader::read" 0) [RLoc pr; RVal (enc_of_term t); RVal (VInt (KI 32) 0)]) Q E (State M n).
Proof.
  intros refuse pr t M n Q E [o [[k H] X]].
  temporary_execution refuse o k H X.
Qed.

Lemma wp_render_temporary : forall refuse w s v M n Q E,
  wp (with_cell (enc_polynomial w s v) (fun p =>
    kernel refuse (arithmetic_function "render" 0) [RLoc p])) Q E (State M n) ->
  wp (kernel refuse (arithmetic_function "render" 0) [RVal (enc_polynomial w s v)]) Q E (State M n).
Proof.
  intros refuse w s v M n Q E [o [[k H] X]].
  temporary_execution refuse o k H X.
Qed.

Ltac arithmetic_after :=
  split; [do 2 eexists; split; [|split; [cbn [next]; lia|cbn [memory]; reflexivity]]; assumption|].
Ltac arithmetic_failure :=
  first [solve [arithmetic_after; assumption]
        | solve [arithmetic_after; right; eexists; split; [reflexivity|]; do 2 eexists; split; [eassumption|reflexivity]]].

Lemma primitive_arithmetic : forall o w s x y, int_ty_ok w s = true ->
  In o [AddWrap; SubWrap; MulWrap] -> primitive_case o w s [x; y].
Proof.
  intros o w s x y Ok H. pose proof (byte_op o) as Fo.
  assert (Ar : arity o = 2) by (destruct H as [<-|[<-|[<-|[]]]]; reflexivity).
  assert (Op : arithmetic_number (op_number o) = true) by (destruct H as [<-|[<-|[<-|[]]]]; reflexivity).
  primitive_start.
  all: destruct F as [X [Y _]];
    repeat first [progress rewrite Ar | progress rewrite Op | primitive_step | split_if; try excluded]; try solve [primitive_raise].
  all: enter; primitive_run; try solve [primitive_raise].

  all: eapply wp_read_temporary with (t:=Prim o w s [x; y]); apply wp_cell; cbv beta.
  all: apply (wp_alike _ _ _ _ _ _ _ (read_from_zero refuse _ _)).
  all: eapply wp_mono;
    [eapply (read_spec refuse w s L Ok W Lf (Prim o w s [x; y]) 0 _ q _ _ z);
      [ below_tac | cbn [memory]; own_fetch | cbn [memory]; own_fetch | cbn [memory]; own_fetch
      | apply binary_fits; assumption | lookup_tac | exact Z
      | cbn [root at_cell]; lia | cbn [root at_cell]; lia | cbn [root at_cell]; lia | lia ]
    | intros [M k] result ((z1 & Z1 & E & Dk) & [(row & -> & Pf & ->) | (err & -> & ke & se & Ke & ->)])
    | intros [M k] e ((z1 & Z1 & E & Dk) & Xe) ];
    cbn [memory next] in E, Dk; subst M; repeat rewrite update_cons by lia.
  (* Share the same rows across finish and render, even on allocation failure. *)
  all: remember (Normalize.read w s (Prim o w s [x; y])) as v in *; primitive_run.

  all: try solve [arithmetic_failure].
  all: eapply wp_mono;
    [eapply (finish_spec refuse _ w s v); [below_tac | cbn [memory]; own_fetch | exact Pf | exact Ok]
    | intros [M j] result (E & Lj & ->)
    | intros [M j] e (E & Lj & Xe) ];
    cbn [memory next] in E, Lj; subst M; primitive_run; try solve [arithmetic_failure].

  all: apply wp_render_temporary, wp_cell; cbv beta; eapply wp_mono;
    [eapply (render_spec refuse _ w s v); [below_tac | cbn [memory]; own_fetch | exact Pf | exact Ok]
    | intros [M l] result (E & Ll & ->)
    | intros [M l] e (E & Ll & Xe) ];
    cbn [memory next] in E, Ll; subst M; primitive_run; try solve [arithmetic_failure].
  all: arithmetic_after; left; exists (render w s v); split; [reflexivity|];
    split; [apply render_fits; assumption|]; subst v; unfold nprim; rewrite Ok; destruct H as [<-|[<-|[<-|[]]]]; reflexivity.
Qed.
