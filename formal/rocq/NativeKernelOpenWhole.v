(* `check` on whole arguments, the last statement of NativeKernelOpenCoverage,
   and on every object a caller can build.

   Arguments that pass both walks make a registered call, the one of the filled
   trees (NativeKernelOpenCoverage.whole_call_callable), and that call runs the
   same function on the same objects. So it ends as the registered statements
   have it end (`kernel_keeps_whole`), and with the refusal of gaps every call
   ends, whatever object the caller built (`every_check_terminates`). *)
From Stdlib Require Import List Bool.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeKernelProgram KernelEntry NativeObligations NativeKernelCheckRefinement NativeKernelVerdict
  NativeKernelOpenObjects NativeKernelOpenCoverage NativeKernelOpenRefusal.
Import ListNotations.

Theorem kernel_keeps_whole : native_kernel_keeps_whole.
Proof. intros c Hc WP We. exact (kernel_ends_exactly (whole_call c) (whole_call_callable c Hc WP We)). Qed.

Theorem every_check_terminates : forall c, open_callable c -> exists d, forall more,
  kernel (open_machine c) entry_point [open_context_argument c; open_goal_argument c; open_evidence_argument c; open_limits_argument c]
    (d + more) (open_before c) <> None.
Proof.
  intros c Hc. destruct (walk_prop (open_goal c)) eqn:WP; [|exact (kernel_terminates_on_gaps c Hc (or_introl WP))].
  destruct (walk_evid (open_evidence c)) eqn:We; [|exact (kernel_terminates_on_gaps c Hc (or_intror We))].
  exact (source_termination (whole_call c) (whole_call_callable c Hc WP We)).
Qed.
