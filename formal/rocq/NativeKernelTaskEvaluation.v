From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection NativeCxxReadOrder.
From CppL Require Import NativeKernelParameterTasks.
From CppL Require Import NativeKernelSerialTasks.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition decide_task := list rv -> state -> task -> list task -> nat.

Section Evaluation.
Variable A : Type.
Variable decide : decide_task.

Fixpoint discharge (fuel : nat) (history : list rv) (xs : list task) : evaluation A :=
  fun k d s =>
    match xs with
    | [] => k [] d s
    | x::tail =>
      match fuel with
      | 0 => None
      | S more =>
        let '(ls,a,rs) := focus_task (decide history s x tail) x tail in
        chain (act (current a))
          (fun r =>
            match later a with
            | [] => discharge more (r::history) (finish_at ls rs)
                      (fun vs => k (put_result (length ls) r vs))
            | f::fs => discharge more (r::history) (replace_at ls (resume f fs r) rs) k
            end) d s
      end
    end.

Definition staged xs := discharge (total xs) [] xs.

Theorem discharge_finished : forall fuel history k d s, discharge fuel history [] k d s = k [] d s.
Proof. intros [|fuel];reflexivity. Qed.

Theorem discharge_last : forall fuel history x tail d s ls u rs,
  focus_task (decide history s x tail) x tail = (ls,Task u [],rs) ->
  forall k, discharge (S fuel) history (x::tail) k d s =
    chain (act u) (fun r => discharge fuel (r::history) (finish_at ls rs)
      (fun vs => k (put_result (length ls) r vs))) d s.
Proof. intros * Pick k. cbn [discharge]. now rewrite Pick. Qed.

Theorem discharge_next : forall fuel history x tail d s ls u f fs rs,
  focus_task (decide history s x tail) x tail = (ls,Task u (f::fs),rs) ->
  forall k, discharge (S fuel) history (x::tail) k d s =
    chain (act u) (fun r => discharge fuel (r::history) (replace_at ls (resume f fs r) rs) k) d s.
Proof. intros * Pick k. cbn [discharge]. now rewrite Pick. Qed.

Theorem discharge_exact : forall fuel history xs d s,
  total xs <= fuel -> Forall (reads_only d s) xs ->
  forall k, discharge fuel history xs k d s = serial xs k d s.
Proof.
  induction fuel as [|fuel IH];intros history [|x tail] d s Bound Good k;try reflexivity.
  - pose proof (task_count (x::tail)). cbn [length] in H. lia.
  - destruct (focus_task (decide history s x tail) x tail) as [[ls [u fs]] rs] eqn:Pick.
    pose proof (proj1 (task_split _ _ _ _ _ _ Pick)) as Split.
    rewrite Split in Good,Bound.
    destruct (stage_split _ _ _ _ _ Good) as [L [Here R]].
    destruct fs as [|f fs].
    + rewrite (discharge_last _ _ _ _ _ _ _ _ _ Pick k),Split.
      rewrite (serial_finish _ _ _ _ _ _ Good k). unfold chain.
      destruct (stage_read _ _ _ Here) as [[r Hit]|Bad];cbn [current] in *.
      * rewrite Hit. apply IH.
        -- rewrite task_finish in Bound. lia.
        -- unfold finish_at. now apply Forall_app.
      * now rewrite Bad.
    + rewrite (discharge_next _ _ _ _ _ _ _ _ _ _ _ Pick k),Split.
      rewrite (serial_resume _ _ _ _ _ _ _ _ Good k). unfold chain.
      destruct (stage_read _ _ _ Here) as [[r Hit]|Bad];cbn [current] in *.
      * rewrite Hit. apply IH.
        -- rewrite (task_advance _ _ _ _ _ r) in Bound. lia.
        -- unfold replace_at. apply Forall_app. split;[assumption|].
           constructor;[exact (stage_continuation _ _ _ _ _ _ Here Hit)|assumption].
      * now rewrite Bad.
Qed.

Theorem staged_exact : forall xs d s, Forall (reads_only d s) xs ->
  forall k, staged xs k d s = serial xs k d s.
Proof. intros * Good. exact (discharge_exact _ [] xs d s (le_n _) Good). Qed.

Theorem task_all_orders : forall xs d s, Forall (reads_only d s) xs ->
  forall order run, arranged A (map packed xs) order run ->
  forall k, staged xs k d s = run k d s.
Proof.
  intros * Good order run Arr k. rewrite (staged_exact _ _ _ Good).
  symmetry. exact (inspect_order _ _ _ _ Arr d s (pack_all _ _ _ Good) k).
Qed.

End Evaluation.

Theorem task_agreement : forall A p q xs d s, Forall (reads_only d s) xs ->
  forall k, staged A p xs k d s = staged A q xs k d s.
Proof.
  intros * Good k. rewrite (staged_exact _ _ _ _ _ Good),(staged_exact A q _ _ _ Good).
  reflexivity.
Qed.

Theorem task_wp : forall A p xs s (k : list rv -> exec A) Q E,
  (forall d, Forall (reads_only d s) xs) ->
  wp (serial xs k) Q E s -> wp (staged A p xs k) Q E s.
Proof.
  intros * Good (o & [n End] & Post). exists o. split;[|assumption].
  exists n. intros d High. now rewrite (staged_exact _ _ _ _ _ (Good d)),End.
Qed.
