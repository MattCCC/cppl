(* The instruction pointer is an offset in Builder::subtract. Only bytes
   present in the object capture can be fetched. This lets a jump target
   inside an earlier block supply the code of the next step. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeX86Wide NativeX86Linear NativeWideMemory
  NativeX86Copy NativeX86Empty NativeX86Result.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint fetch_code (pc : Z) (ranges : list (Z * list Z)) : option (list Z) :=
  match ranges with
  | [] => None
  | (start, bytes) :: tail =>
      if (start <=? pc) && (pc - start <? Z.of_nat (length bytes))
      then Some (skipn (Z.to_nat (pc - start)) bytes)
      else fetch_code pc tail
  end.

Definition branch_at pc s :=
  match fetch_code pc code_ranges with
  | Some bytes => execute bytes pc s
  | None => None
  end.

Definition store_at pc s :=
  match fetch_code pc code_ranges with
  | Some bytes => run_stores bytes pc s
  | None => None
  end.

Inductive stop :=
  | OverflowEdge (pc : Z) (state : cpu)
  | ResultStored (pc : Z) (bytes : bank).

(* The two branches and the optional stores. No entry for the loop body
   or the error handler is supplied. The epilogue runs after these stores. *)
Definition after_copy s :=
  match branch_at 44 s with
  | Some (u, next) =>
      match branch_at next u with
      | Some (t, target) =>
          if ofl t then Some (OverflowEdge target t) else
          match store_at target t with
          | Some (out, pc) => Some (ResultStored pc out)
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Lemma code_targets :
  fetch_code 44 code_ranges = Some copy_code /\
  fetch_code 117 code_ranges = Some coefficient_code /\
  fetch_code 212 code_ranges = Some constant_code /\
  fetch_code 222 code_ranges = Some direct_code /\
  fetch_code 388 code_ranges = Some result_code.
Proof. vm_compute. repeat split. Qed.

Theorem follow_empty : forall s u t, empty_trace 44 s u t ->
  after_copy s =
    if ofl t then Some (OverflowEdge 246 t) else
    match run_stores result_code 388 t with
    | Some (out, pc) => Some (ResultStored pc out)
    | None => None
    end.
Proof.
  intros s u t [X Y]. destruct code_targets as (C & _ & _ & D & R).
  change (offset 44 0xb2) with 222 in X, Y.
  unfold after_copy, branch_at, store_at. rewrite C, X, D, Y.
  destruct (ofl t); [reflexivity|].
  change (offset 44 (if negb false then 0x158 else 0xca)) with 388. rewrite R. reflexivity.
Qed.

Example nonempty_is_outside_image : fetch_code 89 code_ranges = None.
Proof. vm_compute. reflexivity. Qed.

Example epilogue_entry : fetch_code 407 code_ranges = Some epilogue_code.
Proof. vm_compute. reflexivity. Qed.

Example past_return_is_outside_image : fetch_code 442 code_ranges = None.
Proof. vm_compute. reflexivity. Qed.
