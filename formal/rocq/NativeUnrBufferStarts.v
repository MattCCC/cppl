(* Why the host of FrameBuffer asks for distinct names of the cells it holds
   and of no others.

   A caller of Context::define owes a store whose names lie below the counter
   (NativeCxxLogic.below). That speaks of the cells a lookup finds, and a
   second cell of the same name is found by none. So there is a start of define
   whose store has a name twice, and an invariant that asks for distinct names
   of all cells fails there before the first step. *)
From Stdlib Require Import List ZArith Arith Lia.
From CppL Require Import NativeUnrTarget NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelEncoding NativeKernelRepresentation NativeKernelImageStorage
  NativeKernelArgumentOwners NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrCompose NativeUnrHost NativeUnrClosed.
Import ListNotations.
Local Open Scope nat_scope.

(* The definition of the constant five, offered from a store that lists its
   one cell a second time. *)
Definition listed_twice (s : state) : state := State (memory s ++ memory s) (next s).
Definition offer_twice : extension :=
  Extension (host offer) (host_low_byte_first offer) (host_depth offer) (listed_twice (store_before offer))
    (context_cell offer) (context_path offer) (context_definitions offer) (context_revision offer)
    (given_id offer) (given_name offer) (given_parameters offer) (given_result offer)
    (given_body offer) (definition_argument offer).

Lemma offer_twice_owed : owed (Define offer_twice).
Proof.
  split; [|split].
  - intros a c H. destruct a as [|a]; [cbn; lia | discriminate H].
  - intros p E. discriminate E.
  - destruct offer_image as (owners & im & R & (C & D)). exists owners, im. split; [exact R|]. split; [|exact D].
    destruct C as (c & before & after & v & C). exists c, before, after, v. exact C.
Qed.

Theorem names_may_repeat : exists x sigma,
  start source_host source_octets define_point (before_call (Define x) sigma) /\
  ~ NoDup (map fst (memory (store_before x))).
Proof.
  exists offer_twice, (fun _ => 0). split.
  - exact (may_begin (Define offer_twice) (fun _ => 0) offer_twice_owed (Empty captured)).
  - intros N. inversion N as [|a l Out _]; subst. apply Out. left. reflexivity.
Qed.
Print Assumptions names_may_repeat.
