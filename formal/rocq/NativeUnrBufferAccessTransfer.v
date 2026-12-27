(* A marked append first reads its receiver and then asks for storage.
   Check its pending copy or converted value before the request. This
   also covers a decision to raise instead of allocating. *)
From Stdlib Require Import List Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferReview NativeUnrBufferProjections.
From CppL Require NativeUnrLibrary.
Module L := NativeUnrLibrary.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition payload_node v :=
  match v with VInit _ | VMap _ _ _ _ => false | _ => true end.
Definition payload v :=
  forall route w, path_get route v = Some w -> payload_node w = true.

Lemma payload_class : forall layout n c v w, payload v ->
  coerce layout n (RClass c) v = Some w -> payload w.
Proof.
  intros layout [|n] c v w Tree Convert; [discriminate Convert|].
  pose proof (Tree [] _ eq_refl) as Head.
  destruct v; try discriminate Head; try discriminate Convert.
  cbn [coerce has_type] in Convert. destruct (Pos.eqb _ _);
    [now injection Convert as <-|discriminate Convert].
Qed.

Definition after_request (P : value -> Prop) M n c :=
  match c with
  | Load q _ => forall v, fetch M q = Some v -> P v
  | Write _ _ (VVec _ ys) _ => forall w, nth_error ys n = Some w -> P w
  | _ => True end.

Definition receiver_ready P M v body :=
  match v with
  | VVec (RClass _) xs =>
      match body v with
      | Acquire _ c => after_request P M (List.length xs) c
      | _ => True end
  | _ => True end.

Definition bad_receiver P i a (u : O.ghost * drawing) :=
  exists H sigma p h K s v, u = (H,(sigma,Running (Load p h) K s)) /\
    led i H (sigma,Running (Load p h) K s) /\
    O.grant H = Some a /\ object_place H p /\ root p = a /\
    next (store_at i) <= a /\ fetch (memory s) p = Some v /\
    ~ receiver_ready P (memory s) v h.

Definition ready_command P M c :=
  match c with
  | Load p h => forall v, fetch M p = Some v -> receiver_ready P M v h
  | _ => True end.

Definition append_body p r :=
  match L.append p (fun t => L.into kernel_layout t r) Return with
  | Load _ h => h
  | _ => fun _ => Stuck Library end.

Lemma value_appended : forall cl v p xs,
  L.into kernel_layout (RClass cl) (RVal v)
    (fun w => Write true p (VVec (RClass cl) (xs ++ [w])) (Return (RVal VUnit))) =
  match coerce kernel_layout conversion_depth (RClass cl) v with
  | Some w => Write true p (VVec (RClass cl) (xs ++ [w])) (Return (RVal VUnit))
  | None => Stuck Construct end.
Proof.
  intros. cbn [L.into L.sequel L.obtain L.done L.initialize].
  destruct (coerce _ _ _ _); reflexivity.
Qed.

(* This is precisely the check required of a successfully selected
   marked append at its receiver load. *)
Lemma append_ready : forall (P : value -> Prop) M p r cl xs,
  (forall v w, P v -> coerce kernel_layout conversion_depth (RClass cl) v = Some w -> P w) ->
  safe_operand r ->
  (forall v, read_operand M r v -> P v) ->
  receiver_ready P M (VVec (RClass cl) xs) (append_body p r).
Proof.
  intros * Closed Safe Input.
  change (after_request P M (List.length xs)
    (L.into kernel_layout (RClass cl) r
      (fun w => Write true p (VVec (RClass cl) (xs ++ [w])) (Return (RVal VUnit))))).
  destruct r as [v|q|q]; [|exact Input|contradiction].
  specialize (Input v eq_refl).
  rewrite value_appended. destruct (coerce _ _ _ _) as [w|] eqn:Convert; [|exact I].
  intros y At. rewrite nth_error_app2, Nat.sub_diag in At; [|apply le_n].
  injection At as <-. exact (Closed _ _ Input Convert).
Qed.
