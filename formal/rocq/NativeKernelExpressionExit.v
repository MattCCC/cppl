(* Every finite interpreter depth that produces an answer gives the
   same answer. The exception branch records a real request in the
   platform model and preserves the same caller storage as a return. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelLinear NativeKernelDepth
  NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelCallerLifetime
  NativeKernelCallerHistory NativeKernelExpressionRead.
Import ListNotations.
Local Open Scope nat_scope.

Definition difference_answer R D x y r :=
  (r = expression_success (enc_expression (subtract_rows D R) (x-y)) /\
   difference_fits R D x y /\ increasing (subtract_rows D R)) \/
  (exists err, r = RVal (VExp (RClass C_Expression) (RClass C_CoreError) false err) /\ core_error err).

Definition stable_arguments lhs rhs R D x y s t :=
  memory t = memory s /\ advances_store s t /\
  inspect_expression (memory t) lhs = Some (R,x) /\
  inspect_expression (memory t) rhs = Some (D,y) /\
  forall p, expired s p -> expired t p.

Definition subtraction_exit E lhs rhs R D x y s (o : outcome state rv) :=
  match o with
  | Returned t r => stable_arguments lhs rhs R D x y s t /\ difference_answer R D x y r
  | Raised t e => stable_arguments lhs rhs R D x y s t /\ only_allocation e /\ served E e
  | Undefined | Terminated => False
  end.

Lemma keep_arguments : forall lhs rhs R D x y s t,
  live s -> gives (memory s) lhs (enc_expression R x) -> gives (memory s) rhs (enc_expression D y) ->
  memory t = memory s -> next s <= next t -> stable_arguments lhs rhs R D x y s t.
Proof.
  intros lhs rhs R D x y s t Live L H Same Clock.
  pose proof (same_store _ _ Live Same Clock) as Step.
  split; [exact Same|]. split; [exact Step|]. rewrite Same, !inspect_expression_exact.
  split; [exact L|]. split; [exact H|]. intros p. exact (expired_later _ _ _ Step).
Qed.

Lemma completed_subtraction : forall F lhs rhs s depth o,
  builder_subtract F lhs rhs depth s = Some o -> ends (builder_subtract F lhs rhs) s o.
Proof.
  intros F lhs rhs s depth o Done. exists depth. intros j Le.
  exact (kernel_deeper _ _ _ _ _ _ _ Le Done).
Qed.

Theorem live_subtraction : forall V m E lhs rhs R D x y,
  live (State V m) ->
  inspect_expression V lhs = Some (R,x) -> inspect_expression V rhs = Some (D,y) ->
  rows_fit R -> increasing R -> fits_wide x -> rows_fit D -> increasing D -> fits_wide y ->
  exists o, ends (builder_subtract E lhs rhs) (State V m) o /\
    (forall depth z, builder_subtract E lhs rhs depth (State V m) = Some z -> z = o) /\
    subtraction_exit E lhs rhs R D x y (State V m) o.
Proof.
  intros V m E lhs rhs R D x y Live L H FR I X FD J Y.
  apply inspect_expression_exact in L, H. pose proof (stacked_below V m Live) as B.
  destruct (subtract_spec E lhs rhs R x D y V m B L H FR I X FD J Y)
    as [o [[k Finish] Post]].
  exists o. split; [exists k; exact Finish|]. split.
  - intros depth z Done. destruct (completed_subtraction _ _ _ _ _ _ Done) as [d More].
    specialize (More (d+k) ltac:(lia)). unfold builder_subtract in More.
    rewrite Finish in More by lia. now injection More.
  - destruct o as [t r|t e| |]; try contradiction.
    + destruct Post as [Keep [Clock Answer]]. split.
      * exact (keep_arguments _ _ _ _ _ _ _ _ Live L H Keep Clock).
      * destruct Answer as [[p [Ret [Terms [Constant [Sorted [Fit Wide]]]]]]|Bad]; [|now right].
        rewrite Terms, Constant in *. left. exact (conj Ret (conj (conj Fit Wide) Sorted)).
    + destruct Post as [Keep [Clock Bad]]. split.
      * exact (keep_arguments _ _ _ _ _ _ _ _ Live L H Keep Clock).
      * split; [exact Bad|]. exact (kernel_refused _ _ _ _ _ _ _ (Finish k (le_n k)) Bad).
Qed.

Theorem subtraction_execution : forall start V m E lhs rhs R D x y,
  history (State [] start) (State V m) ->
  inspect_expression V lhs = Some (R,x) -> inspect_expression V rhs = Some (D,y) ->
  rows_fit R -> increasing R -> fits_wide x -> rows_fit D -> increasing D -> fits_wide y ->
  exists o, ends (builder_subtract E lhs rhs) (State V m) o /\
    (forall depth z, builder_subtract E lhs rhs depth (State V m) = Some z -> z = o) /\
    subtraction_exit E lhs rhs R D x y (State V m) o.
Proof.
  intros start V m E lhs rhs R D x y H.
  exact (live_subtraction V m E lhs rhs R D x y (proj1 (caller_clock _ _ H))).
Qed.

Theorem overflow_forbids_success : forall E lhs rhs R D x y s t v,
  subtraction_exit E lhs rhs R D x y s (Returned t (expression_success v)) ->
  ~ difference_fits R D x y -> False.
Proof.
  intros E lhs rhs R D x y s t v [_ [[_ [Good _]]|[err [Bad _]]]] Outside.
  - exact (Outside Good).
  - discriminate Bad.
Qed.
