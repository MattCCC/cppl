(* @Z is a proof-language domain, not a machine C++ integer. Match the
   independent scalar lowerer's width-zero, signed fragment without adding
   machine overflow obligations or silently treating @N as unrestricted. *)
From Stdlib Require Import List Bool ZArith Lia.
From CppL Require Import Syntax Semantics ScalarOperationSemantics.
Import ListNotations.
Local Open Scope Z_scope.

Definition math_scalar_obligations k b : list prop :=
  match k with ScalarQuot | ScalarRem => [scalar_nonzero 0 true b] | _ => [] end.
Definition math_scalar_run k a b : option Z :=
  match k with
  | ScalarQuot | ScalarRem => if b =? 0 then None else Some (scalar_exact k a b)
  | _ => Some (scalar_exact k a b) end.
Definition math_scalar_defined k b : Prop :=
  match k with ScalarQuot | ScalarRem => b <> 0 | _ => True end.
Theorem math_scalar_run_exact : forall k a b r,
  math_scalar_run k a b = Some r <-> math_scalar_defined k b /\ r = scalar_exact k a b.
Proof.
  intros k a b r. destruct k; cbn [math_scalar_run math_scalar_defined];
    try (split; [intros E; inversion E; auto|intros [_ ->]; reflexivity]);
    destruct (b =? 0) eqn:B.
  all: try (apply Z.eqb_eq in B; subst b; split; [discriminate|intros [N _]; contradiction]).
  all: apply Z.eqb_neq in B; split; [intros E; inversion E; auto|intros [_ ->]; reflexivity].
Qed.
Theorem math_scalar_refuses_zero : forall k a b,
  math_scalar_run k a b = None <-> ~ math_scalar_defined k b.
Proof.
  intros k a b. destruct k; cbn [math_scalar_run math_scalar_defined];
    try solve [split; [discriminate|intros N; exfalso; exact (N I)]].
  all: destruct (b =? 0) eqn:B;
    [apply Z.eqb_eq in B; subst b; split; [intros _ N; apply N; reflexivity|reflexivity]|
     apply Z.eqb_neq in B; split; [discriminate|intros N; exfalso; exact (N B)]].
Qed.
Section Meaning.
Variable Abs : Type.
Variable I : interp Abs.
Local Abbreviation ev := (eval Abs I).
Local Abbreviation hs := (holds Abs I).
Theorem math_scalar_obligations_meaning : forall k rho b y,
  ev rho b = VZ y ->
  Forall (hs rho) (math_scalar_obligations k b) <-> math_scalar_defined k y.
Proof.
  intros k rho b y E. destruct k; cbn [math_scalar_obligations math_scalar_defined];
    try apply scalar_forall_nil;
    rewrite scalar_forall_cons, scalar_forall_nil,
      (@scalar_nonzero_meaning Abs I rho 0 true b y E); tauto.
Qed.
Theorem math_scalar_value_exact : forall k rho a b x y r,
  ev rho a = VZ x -> ev rho b = VZ y -> math_scalar_run k x y = Some r ->
  ev rho (Prim (scalar_core_op k) 0 true [a;b]) = VZ r.
Proof.
  intros k rho a b x y r A B Run. apply math_scalar_run_exact in Run as [Safe ->].
  destruct k; cbn [scalar_core_op eval map]; rewrite A,B;
    cbn [scalar_exact prim_eval zv twrap] in *; try reflexivity;
    cbn [math_scalar_defined] in Safe;
    assert (NZ : (y =? 0) = false) by (apply Z.eqb_neq; exact Safe);
    now rewrite NZ.
Qed.
Theorem math_scalar_lowered_defined_execution : forall k rho a b x y,
  ev rho a = VZ x -> ev rho b = VZ y ->
  Forall (hs rho) (math_scalar_obligations k b) ->
  exists r, math_scalar_run k x y = Some r /\
    ev rho (Prim (scalar_core_op k) 0 true [a;b]) = VZ r.
Proof.
  intros k rho a b x y A B O.
  apply (math_scalar_obligations_meaning k rho b y B) in O.
  exists (scalar_exact k x y). assert (Run : math_scalar_run k x y = Some (scalar_exact k x y)).
  { apply math_scalar_run_exact. auto. }
  split; [exact Run|eapply math_scalar_value_exact; eauto].
Qed.
End Meaning.
Example math_scalar_large_add : math_scalar_run ScalarAdd (2^127) 1 = Some (2^127+1).
Proof. reflexivity. Qed.
Example math_scalar_min_division : math_scalar_run ScalarQuot (-128) (-1) = Some 128.
Proof. vm_compute. reflexivity. Qed.
Example math_scalar_zero_division : math_scalar_run ScalarQuot 1 0 = None.
Proof. reflexivity. Qed.
