(* Lower the existing structured statement fragment to executable scalar
   control flow. Every ordinary successor is explicit; loop exit and continue
   targets are lexical, not guessed from a cursor ordering. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeStatementExecution NativeClangFragment
  NativeClangExpressions NativeArithmeticExecution NativeScalarCallExecution.
Import ListNotations ArithmeticExecution ClangFragmentRefinement
  ClangExpressionLowering ScalarCallExecution.
Local Open Scope nat_scope.

Module ScalarControlLowering.
Fixpoint instruction_count (p : fragment) : nat :=
  match p with
  | StSequence a b => instruction_count a + instruction_count b
  | StIf _ a b => S (instruction_count a + instruction_count b)
  | StWhile _ body => S (instruction_count body)
  | _ => 1
  end.
Definition loop_targets := option (nat * nat).
Fixpoint lower_with (expr : nat -> option expression)
    (action : nat -> nat -> option instruction) (returned : nat -> option instruction) (p : fragment)
    (base next : nat) (loop : loop_targets) : option (list instruction) :=
  match p with
  | StSkip => Some [Jump next]
  | StAction id => option_map (fun ins => [ins]) (action id next)
  | StReturn id => option_map (fun ins => [ins]) (returned id)
  | StBreak => match loop with Some (exit,_) => Some [Jump exit] | None => None end
  | StContinue => match loop with Some (_,head) => Some [Jump head] | None => None end
  | StSequence a b =>
      let middle := base + instruction_count a in
      match lower_with expr action returned a base middle loop, lower_with expr action returned b middle next loop with
      | Some x, Some y => Some (x ++ y) | _,_ => None end
  | StIf c a b =>
      let yes := S base in let no := yes + instruction_count a in
      match expr c, lower_with expr action returned a yes next loop, lower_with expr action returned b no next loop with
      | Some e, Some x, Some y => Some (Branch e yes no :: x ++ y) | _,_,_ => None end
  | StWhile c body =>
      match expr c, lower_with expr action returned body (S base) base (Some (next,base)) with
      | Some e, Some body_code => Some (Branch e (S base) next :: body_code)
      | _,_ => None end
  | StThrow ex => Some [Throw ex]
  | StCatch _ _ _ | StScope _ _ | StNoexcept _ => None
  end.
Definition lower (expr : nat -> option expression) :=
  lower_with expr (fun id next => option_map (fun e => Evaluate e next) (expr id))
    (fun id => option_map Return (expr id)).
Theorem instruction_count_positive : forall p, 0 < instruction_count p.
Proof. induction p; cbn [instruction_count]; lia. Qed.
Theorem lowering_with_exact_length : forall expr action returned p base next loop ins,
  lower_with expr action returned p base next loop = Some ins -> length ins = instruction_count p.
Proof.
  intros expr action returned p. induction p as [|id|id| | |a IHa b IHb|c a IHa b IHb|c b IHb|ex|p IHp ex h IHh|p IHp op|p IHp];
    intros base next loop ins E; cbn [lower_with instruction_count] in E |- *; try discriminate.
  - inversion E; reflexivity.
  - destruct (action id next); [inversion E; reflexivity|discriminate].
  - destruct (returned id); [inversion E; reflexivity|discriminate].
  - destruct loop as [[exit head]|]; [inversion E; reflexivity|discriminate].
  - destruct loop as [[exit head]|]; [inversion E; reflexivity|discriminate].
  - destruct (lower_with expr action returned a base (base + instruction_count a) loop) as [x|] eqn:X; [|discriminate].
    destruct (lower_with expr action returned b (base + instruction_count a) next loop) as [y|] eqn:Y; [|discriminate].
    inversion E; subst ins. rewrite length_app, (IHa _ _ _ _ X), (IHb _ _ _ _ Y). reflexivity.
  - destruct (expr c) as [e|]; [|discriminate].
    destruct (lower_with expr action returned a (S base) next loop) as [x|] eqn:X; [|discriminate].
    destruct (lower_with expr action returned b (S base + instruction_count a) next loop) as [y|] eqn:Y; [|discriminate].
    inversion E; subst ins. cbn. rewrite length_app, (IHa _ _ _ _ X), (IHb _ _ _ _ Y). reflexivity.
  - destruct (expr c) as [e|]; [|discriminate].
    destruct (lower_with expr action returned b (S base) base (Some (next,base))) as [x|] eqn:X; [|discriminate].
    inversion E; subst ins. cbn. now rewrite (IHb _ _ _ _ X).
  - inversion E; reflexivity.
Qed.
Theorem lowering_exact_length : forall expr p base next loop ins,
  lower expr p base next loop = Some ins -> length ins = instruction_count p.
Proof. intros. unfold lower in H. eapply lowering_with_exact_length; exact H. Qed.
Theorem loop_header_exact : forall expr c body base next loop ins,
  lower expr (StWhile c body) base next loop = Some ins ->
  exists e rest, expr c = Some e /\ ins = Branch e (S base) next :: rest /\
    lower expr body (S base) base (Some (next,base)) = Some rest.
Proof.
  intros expr c body base next loop ins E. unfold lower in E |- *. cbn [lower_with] in E.
  destruct (expr c) as [e|] eqn:C; [|discriminate].
  destruct (lower_with expr (fun id next => option_map (fun e => Evaluate e next) (expr id))
    (fun id => option_map Return (expr id)) body (S base) base (Some (next,base))) as [rest|] eqn:R; [|discriminate].
  inversion E; subst ins. exists e,rest. auto.
Qed.
Theorem top_level_break_refused : forall expr base next,
  lower expr StBreak base next None = None.
Proof. reflexivity. Qed.
Theorem top_level_continue_refused : forall expr base next,
  lower expr StContinue base next None = None.
Proof. reflexivity. Qed.

(* Non-void fallthrough is represented explicitly as Undefined. This is not
   a successful implicit return; an eventual safety proof must exclude it. *)
Definition lower_body expr p parameters result noexcept : option function_body :=
  match lower expr p 0 (instruction_count p) None with
  | Some ins => Some (FunctionBody parameters [] result (ins ++ [FallOff]) 0 noexcept)
  | None => None end.
Definition compile_candidate nodes ann root parameters result noexcept : option function_body :=
  match translate_pure_body nodes ann root with
  | Some p => match lower_body (candidate nodes ann) p parameters result noexcept with
      | Some f => if program_valid [f] then Some f else None
      | None => None end
  | None => None end.
Theorem candidate_program_valid : forall nodes ann root parameters result noexcept f,
  compile_candidate nodes ann root parameters result noexcept = Some f -> program_valid [f] = true.
Proof.
  intros nodes ann root parameters result noexcept f E. unfold compile_candidate in E.
  destruct (translate_pure_body nodes ann root) as [p|]; [|discriminate].
  destruct (lower_body (candidate nodes ann) p parameters result noexcept) as [g|]; [|discriminate].
  destruct (program_valid [g]) eqn:V; [|discriminate]. inversion E; subst g. exact V.
Qed.
Theorem candidate_exact_body : forall nodes ann root parameters result noexcept f,
  compile_candidate nodes ann root parameters result noexcept = Some f ->
  exists p ins, translate_pure_body nodes ann root = Some p /\
    lower (candidate nodes ann) p 0 (instruction_count p) None = Some ins /\
    code f = ins ++ [FallOff] /\ length ins = instruction_count p /\
    parameter_types f = parameters /\ result_type f = result /\ entry f = 0.
Proof.
  intros nodes ann root parameters result noexcept f E. unfold compile_candidate in E.
  destruct (translate_pure_body nodes ann root) as [p|] eqn:P; [|discriminate].
  unfold lower_body in E.
  destruct (lower (candidate nodes ann) p 0 (instruction_count p) None) as [ins|] eqn:L; [|discriminate].
  destruct (program_valid [FunctionBody parameters [] result (ins ++ [FallOff]) 0 noexcept]); [|discriminate].
  inversion E; subst f. exists p,ins.
  split; [reflexivity|]. split; [exact L|]. split; [reflexivity|].
  split; [exact (lowering_exact_length _ _ _ _ _ _ L)|]. repeat split; reflexivity.
Qed.
End ScalarControlLowering.
