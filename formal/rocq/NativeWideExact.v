(* The exact result is common to the instruction trace and the interpreted
   call. The normal case permits no exception, including on platforms
   that would refuse every allocation request. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxLogic
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideFrame NativeWideInvocation NativeWideSuccess.
Import ListNotations.
Local Open Scope Z_scope.

Definition interpreted_result refuse x y :=
  let d := x - y in
  if in_kind (KI 128) d then
    pure (local_call refuse x y) [] 0 (fun v => v = success_value d) nothing
  else
    pure (local_call refuse x y) [] 0 (empty_result [] (convert (KI 128) d) false) only_allocation.

Theorem constant_method : forall tls m r refuse,
  data_words m -> data_words r -> word (tls 40) -> m 512 = 0 -> m 768 = 0 ->
  let x := read_wide m 512 in let y := read_wide m 768 in
  invocation tls m r (convert (KI 128) (x - y)) (in_kind (KI 128) (x - y)) /\
  interpreted_result refuse x y.
Proof.
  intros tls m r refuse M R G L H x y.
  destruct (empty_invocation tls m r refuse M R G L H) as [T K].
  split; [exact T|]. unfold interpreted_result. fold x y in K.
  destruct (in_kind (KI 128) (x - y)) eqn:F; [|exact K].
  apply exact_local_return; [apply wide_range; apply M | apply wide_range; apply M | exact F].
Qed.

Theorem constant_method_complete_inputs : forall x y pc tls r refuse,
  in_kind (KI 128) x = true -> in_kind (KI 128) y = true ->
  word pc -> data_words r -> word (tls 40) ->
  exists m, data_words m /\ m 392 = pc /\ m 512 = 0 /\ m 768 = 0 /\
    read_wide m 512 = x /\ read_wide m 768 = y /\
    invocation tls m r (convert (KI 128) (x - y)) (in_kind (KI 128) (x - y)) /\
    interpreted_result refuse x y.
Proof.
  intros x y pc tls r refuse X Y P R G.
  destruct (every_constant_invocation x y pc tls r refuse X Y P R G)
    as (m & M & A & L & H & V & T & _).
  exists m. split; [exact M|]. split; [exact A|]. split; [exact L|].
  split; [exact H|]. split; [exact V|]. split; [exact T|].
  pose proof (constant_method tls m r refuse M R G L H) as J. rewrite V, T in J. exact J.
Qed.
