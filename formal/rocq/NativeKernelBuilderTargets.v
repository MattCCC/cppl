(* Extract the recursive calls from the parsed Builder methods. Each
   caller supplies the dispatch for its next level. The receiver, scopes,
   argument evaluation, failure handling and the fuel test stay in place. *)
From Stdlib Require Import String List ZArith.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution
  NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelLogic NativeKernelTypes NativeKernelInterface
  NativeKernelLinearState NativeKernelLinear NativeKernelLinearConstraints NativeKernelLinearMembers.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition method := list rv -> exec rv.

(* Share all preconditions and both continuations with the level proofs. *)
Ltac at_method E spec index :=
  let T := eval unfold member_call_at in index in
  let f := constr:(kernel E spec) in
  let P := eval pattern f in T in
  lazymatch P with ?family _ => exact family end.

Section Calls.
Variables (ds : list definition) (L : core_limits) (G : list ty) (E : platform).

Definition value_via : method -> nat -> Prop :=
  ltac:(let T := eval unfold value_at_level in (value_at_level ds L G E) in
        at_method E (linear_function "Builder::value" 0) T).
Definition variable_via : method -> nat -> Prop :=
  ltac:(let T := eval unfold variable_at_level in (variable_at_level ds L G E) in
        at_method E (linear_function "Builder::variable" 0) T).
Definition conversion_via : method -> nat -> Prop :=
  ltac:(let T := eval unfold conversion_at_level in (conversion_at_level ds L G E) in
        at_method E (linear_function "Builder::define_conversion" 0) T).
Definition division_via : method -> nat -> Prop :=
  ltac:(let T := eval unfold division_at_level in (division_at_level ds L G E) in
        at_method E (linear_function "Builder::define_division" 0) T).

Definition bound_via (call : method) := forall N n c0 r St a e b w s,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> expression_at N c0 a e ->
  gives N b (enc_int w (sign_number s)) -> apart c0 b -> int_ty_ok w s = true ->
  wp (call [RLoc (at_cell c0);a;b]) (ends_well ds L G N n c0 r RUnit
    (fun v S2 => v = VUnit /\ S2 = Linear.bound St e w s)) (ends_badly N n c0 r) (State N n).

Lemma original_bound : bound_via (kernel E (linear_function "Builder::bound" 0)).
Proof.
  intros N n c0 r St a e b w s. exact (bound_at ds L G N n c0 r St a e b w s E).
Qed.

Lemma wp_method : forall (call : method) args M m c0 r t good (Q : state -> rv -> Prop)
    (X : state -> exception_kind -> Prop),
  wp (call (RLoc (at_cell c0) :: args)) (ends_well ds L G M m c0 r t good)
    (ends_badly M m c0 r) (State M m) ->
  (forall cell u v St', memory u = update c0 cell M -> m <= next u ->
    builder_at (memory u) c0 ds L G r St' -> good v St' -> Q u (RVal (VExp t (RClass C_CoreError) true v))) ->
  (forall cell u v, memory u = update c0 cell M -> m <= next u -> core_error v ->
    level_at (memory u) c0 r -> Q u (RVal (VExp t (RClass C_CoreError) false v))) ->
  (forall cell u e, memory u = update c0 cell M -> m <= next u -> only_allocation e ->
    level_at (memory u) c0 r -> X u e) ->
  wp (call (RLoc (at_cell c0) :: args)) Q X (State M m).
Proof.
  intros call args M m c0 r t good Q X W HQ HR HE. eapply wp_mono; [exact W | |].
  - intros u res (cell & Em & Hn & [(v & St' & -> & B & Gd) | (v & -> & Ce & Lv)]); eauto.
  - intros u e (cell & Em & Hn & Ex & Lv). eauto.
Qed.
End Calls.

Definition variable_code (E : platform) : method -> method -> method -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun p a b => kernel_body E (kernel E)
          (linear_function "Builder::variable" 0) [p;a;b]) in
        let body := eval residual in src in
        let c := constr:(call_member (kernel E) C_Builder (linear_function "Builder::define_conversion" 0)) in
        let d := constr:(call_member (kernel E) C_Builder (linear_function "Builder::define_division" 0)) in
        let b := constr:(call_member (kernel E) C_Builder (linear_function "Builder::bound" 0)) in
        let lifted := eval pattern c, d, b in body in
        lazymatch lifted with ?f _ _ _ =>
          exact (fun mc md mb => f
            (call_member (fun _ => mc) C_Builder (linear_function "Builder::define_conversion" 0))
            (call_member (fun _ => md) C_Builder (linear_function "Builder::define_division" 0))
            (call_member (fun _ => mb) C_Builder (linear_function "Builder::bound" 0))) end).

Definition value_code (E : platform) : method -> method -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun p a b => kernel_body E (kernel E)
          (linear_function "Builder::value" 0) [p;a;b]) in
        let body := eval residual in src in
        let v := constr:(call_member (kernel E) C_Builder (linear_function "Builder::variable" 0)) in
        let b := constr:(call_member (kernel E) C_Builder (linear_function "Builder::bound" 0)) in
        let lifted := eval pattern v, b in body in
        lazymatch lifted with ?f _ _ =>
          exact (fun mv mb => f
            (call_member (fun _ => mv) C_Builder (linear_function "Builder::variable" 0))
            (call_member (fun _ => mb) C_Builder (linear_function "Builder::bound" 0))) end).

Definition division_code (E : platform) : method -> method -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun p a => kernel_body E (kernel E)
          (linear_function "Builder::define_division" 0) [p;a]) in
        let body := eval residual in src in
        let x := constr:(call_member (kernel E) C_Builder (linear_function "Builder::variable" 0)) in
        let v := constr:(call_member (kernel E) C_Builder (linear_function "Builder::value" 0)) in
        let lifted := eval pattern x, v in body in
        lazymatch lifted with ?f _ _ =>
          exact (fun mx mv => f
            (call_member (fun _ => mx) C_Builder (linear_function "Builder::variable" 0))
            (call_member (fun _ => mv) C_Builder (linear_function "Builder::value" 0))) end).

Definition variable_dispatch E convert divide bounds : method := fun args =>
  match args with [p;a;b] => variable_code E convert divide bounds p a b | _ => undefined end.
Definition value_dispatch E variable bounds : method := fun args =>
  match args with [p;a;b] => value_code E variable bounds p a b | _ => undefined end.
Definition division_dispatch E variable value : method := fun args =>
  match args with [p;a] => division_code E variable value p a | _ => undefined end.

Lemma original_variable_code : forall E p a b,
  variable_dispatch E (kernel E (linear_function "Builder::define_conversion" 0))
    (kernel E (linear_function "Builder::define_division" 0))
    (kernel E (linear_function "Builder::bound" 0)) [p;a;b] =
  kernel_body E (kernel E) (linear_function "Builder::variable" 0) [p;a;b].
Proof. reflexivity. Qed.

Lemma original_value_code : forall E p a b,
  value_dispatch E (kernel E (linear_function "Builder::variable" 0))
    (kernel E (linear_function "Builder::bound" 0)) [p;a;b] =
  kernel_body E (kernel E) (linear_function "Builder::value" 0) [p;a;b].
Proof. reflexivity. Qed.

Lemma original_division_code : forall E p a,
  division_dispatch E (kernel E (linear_function "Builder::variable" 0))
    (kernel E (linear_function "Builder::value" 0)) [p;a] =
  kernel_body E (kernel E) (linear_function "Builder::define_division" 0) [p;a].
Proof. reflexivity. Qed.
