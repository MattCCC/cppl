(* Structural translation of the existing native statement and continuation
   languages. A leaf renaming may change the representation of an operation,
   condition or expression, but cannot delete an implicit cleanup or change a
   control transfer. No C++ AST correspondence is presumed here. *)
From Stdlib Require Import List Bool.
From CppL Require Import NativeExecution NativeStatementExecution NativeStatementSimulation.
Import ListNotations.
Module StatementLoweringRefinement.
Section Lower.
Context {O T X O' T' X' : Type}.
Variables (op : O -> O') (test : T -> T') (expr : X -> X').
Fixpoint lower (p : statement O T X) : statement O' T' X' :=
  match p with
  | StSkip => StSkip
  | StAction a => StAction (op a)
  | StReturn x => StReturn (expr x)
  | StBreak => StBreak
  | StContinue => StContinue
  | StSequence p q => StSequence (lower p) (lower q)
  | StIf t p q => StIf (test t) (lower p) (lower q)
  | StWhile t p => StWhile (test t) (lower p)
  | StThrow e => StThrow e
  | StCatch p e q => StCatch (lower p) e (lower q)
  | StScope p a => StScope (lower p) (op a)
  | StNoexcept p => StNoexcept (lower p)
  end.
Definition lower_frame (f : continuation O T X) : continuation O' T' X' :=
  match f with
  | KSequence p => KSequence (lower p)
  | KLoop t p => KLoop (test t) (lower p)
  | KHandler e p => KHandler e (lower p)
  | KCleanup a => KCleanup (op a)
  | KNoexcept => KNoexcept
  end.
Definition lower_config {S A} (c : configuration S A O T X) : configuration S A O' T' X' :=
  match c with
  | Running p s k => Running (lower p) s (map lower_frame k)
  | Yielding r k => Yielding r (map lower_frame k)
  | Halted r => Halted r
  end.
Context {S A : Type}.
Variables (a : O' -> computation S unit) (t : T' -> computation S bool)
  (x : X' -> computation S A).
Local Abbreviation src_step := (machine_step (fun o => a (op o)) (fun b => t (test b)) (fun e => x (expr e))).
Local Abbreviation dst_step := (machine_step a t x).
Theorem lowering_step_exact : forall c,
  option_map lower_config (src_step c) = dst_step (lower_config c).
Proof.
  intros [p s k|r k|r].
  - destruct p as [|o|e| | |p q|b p q|b p|ex|p ex q|p o|p];
      cbn [machine_step lower lower_config lower_frame map option_map]; try reflexivity.
    + destruct (t (test b) s) as [s' []|s' ex| |]; reflexivity.
    + destruct (t (test b) s) as [s' []|s' ex| |]; reflexivity.
  - destruct k as [|f k]; [reflexivity|].
    destruct f as [p|b p|ex p|o|];
      cbn [machine_step lower lower_frame lower_config map option_map]; try reflexivity.
    + destruct r as [s []|s e| |]; reflexivity.
    + destruct r as [s []|s e| |]; reflexivity.
    + destruct r as [s v|s e| |]; try reflexivity.
      destruct (exception_kind_eq_dec e ex); reflexivity.
  - reflexivity.
Qed.
Theorem lowering_reaches : forall c d,
  reaches src_step c d -> reaches dst_step (lower_config c) (lower_config d).
Proof.
  intros c d R. induction R as [c|c d e Step Run IH].
  - constructor.
  - econstructor; [|exact IH]. rewrite <- lowering_step_exact, Step. reflexivity.
Qed.
Theorem lowering_terminal : forall p s r,
  reaches src_step (Running p s []) (Halted r) ->
  reaches dst_step (Running (lower p) s []) (Halted r).
Proof. intros p s r Run. exact (lowering_reaches _ _ Run). Qed.
(* Reverse lifting: the translated run cannot invent a step, even if the
   translation is not injective. Its source successor is uniquely determined
   by the source machine, and has exactly the translated successor. *)
Theorem lowering_step_lift : forall c d,
  dst_step (lower_config c) = Some d ->
  exists c', src_step c = Some c' /\ lower_config c' = d.
Proof.
  intros c d D. rewrite <- lowering_step_exact in D.
  destruct (src_step c) as [c'|] eqn:C; cbn in D; [|discriminate].
  inversion D; subst. exists c'. auto.
Qed.
Theorem lowering_reaches_lift : forall d e,
  reaches dst_step d e -> forall c, lower_config c = d ->
  exists c', reaches src_step c c' /\ lower_config c' = e.
Proof.
  intros d e R. induction R as [d|d f e Step Run IH]; intros c E.
  - exists c. split; [constructor|exact E].
  - rewrite <- E in Step.
    destruct (lowering_step_lift c f Step) as [c' [C D]].
    destruct (IH c' D) as [last [L K]]. exists last. split; [econstructor; eauto|exact K].
Qed.
Theorem lowering_terminal_lift : forall p s r,
  reaches dst_step (Running (lower p) s []) (Halted r) ->
  reaches src_step (Running p s []) (Halted r).
Proof.
  intros p s r Run.
  destruct (lowering_reaches_lift _ _ Run (Running p s []) eq_refl) as [c [R E]].
  destruct c; cbn [lower_config] in E; try discriminate. inversion E; subst. exact R.
Qed.
End Lower.
End StatementLoweringRefinement.
