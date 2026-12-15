(* Normal-return model of context.cpp::substitute and normalize_impl, with
   the inclusive depth limit and the same normalization counter shared by
   every child. This is a represented-value execution, not an ISO C++
   semantics. The integer/float primitive calls are explicit leaf interfaces:
   their implementation-to-model correspondence is not assumed globally. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Syntax Typing Normalize CheckedSubstitution NativeBudget.
Import ListNotations.
Local Open Scope nat_scope.

(* C++ guards the index before computing size - 1 - index. *)
Definition definition_index (args : list term) (i : nat) : option term :=
  if i <? length args then nth_error args (length args - S i) else None.

Lemma definition_index_reversed : forall args i,
  definition_index args i = nth_error (rev args) i.
Proof.
  intros args i. unfold definition_index. destruct (i <? length args) eqn:E.
  - apply Nat.ltb_lt in E.
    assert (L : length args - S i < length args) by lia.
    assert (R : i < length (rev args)) by (rewrite length_rev; exact E).
    rewrite (nth_error_nth' args (Var 0) L), (nth_error_nth' (rev args) (Var 0) R).
    f_equal. symmetry. now apply rev_nth.
  - apply Nat.ltb_ge in E. symmetry. apply nth_error_None. now rewrite length_rev.
Qed.
Lemma definition_index_refines : forall args i t,
  definition_index args i = Some t -> t = argsub args i.
Proof.
  intros args i t E. rewrite definition_index_reversed in E. unfold argsub.
  symmetry. eapply nth_error_nth; exact E.
Qed.

(* substitute visits the body, not the argument inserted in place of Var.
   Fuel 0 denotes an entry beyond the inclusive native depth bound. *)
Fixpoint substitution_depth (fuel : nat) (t : term) : bool :=
  match fuel with
  | O => false
  | S k =>
      match t with
      | Var _ | Lit _ _ _ | FLit _ _ => true
      | Call _ ts | Prim _ _ _ ts | FPrim _ _ ts => forallb (substitution_depth k) ts
      | Proj _ _ u => substitution_depth k u
      | Elem _ u x => substitution_depth k u && substitution_depth k x
      end
  end.
(* Unlike the old pre-pass followed by checked_tsubst, execute the depth
   guard and rebuild in one traversal. A refused head does not visit the tail. *)
Fixpoint substitute_children (step : term -> option term) (xs : list term)
    : option (list term) :=
  match xs with
  | [] => Some []
  | x :: rest => match step x with
    | None => None
    | Some u => match substitute_children step rest with
      | Some us => Some (u :: us) | None => None end end
  end.
Lemma substitute_children_exact : forall step xs,
  substitute_children step xs = collect (map step xs).
Proof.
  intros step xs. induction xs as [|x xs IH]; cbn [substitute_children map collect];
    [reflexivity|]. destruct (step x); cbn [lift2]; rewrite ?IH; destruct (collect (map step xs)); reflexivity.
Qed.
Fixpoint definition_substitute (fuel : nat) (args : list term) (t : term) : option term :=
  match fuel with
  | O => None
  | S k => match t with
    | Var i => definition_index args i
    | Lit _ _ _ | FLit _ _ => Some t
    | Call d ts => lift1 (Call d) (substitute_children (definition_substitute k args) ts)
    | Prim o w s ts => lift1 (Prim o w s) (substitute_children (definition_substitute k args) ts)
    | Proj D i u => lift1 (Proj D i) (definition_substitute k args u)
    | Elem D u x => match definition_substitute k args u with
      | Some v => lift1 (Elem D v) (definition_substitute k args x) | None => None end
    | FPrim o T ts => lift1 (FPrim o T) (substitute_children (definition_substitute k args) ts)
    end
  end.
Lemma guarded_substitution_collect : forall (guard : term -> bool) (step : term -> option term) xs,
  collect (map (fun x : term => if guard x then step x else None) xs) =
  if forallb guard xs then collect (map step xs) else None.
Proof.
  intros guard step xs.
  induction xs as [|x xs IH]; cbn [map collect forallb]; [reflexivity|].
  rewrite IH. destruct (guard x), (forallb guard xs), (step x), (collect (map step xs)); reflexivity.
Qed.
(* Preserve the former decision for every represented input, including a
   refused depth or out-of-scope variable, not just successful examples. *)
Theorem definition_substitute_exact : forall fuel args t,
  definition_substitute fuel args t =
  if substitution_depth fuel t then checked_tsubst (definition_index args) t else None.
Proof.
  induction fuel as [|k IH]; intros args t; [reflexivity|].
  assert (Rows : forall xs,
    map (definition_substitute k args) xs =
      map (fun x => if substitution_depth k x then checked_tsubst (definition_index args) x else None) xs).
  { induction xs as [|x xs Tail]; cbn [map]; [reflexivity|]. now rewrite IH, Tail. }
  destruct t as [i|w s v|d ts|o w s ts|D i u|D u x|F b|o T ts];
    cbn [definition_substitute substitution_depth checked_tsubst].
  - reflexivity.
  - reflexivity.
  - rewrite substitute_children_exact, Rows, guarded_substitution_collect.
    destruct (forallb (substitution_depth k) ts); reflexivity.
  - rewrite substitute_children_exact, Rows, guarded_substitution_collect.
    destruct (forallb (substitution_depth k) ts); reflexivity.
  - rewrite IH. destruct (substitution_depth k u); reflexivity.
  - rewrite !IH. destruct (substitution_depth k u), (substitution_depth k x),
      (checked_tsubst (definition_index args) u), (checked_tsubst (definition_index args) x); reflexivity.
  - reflexivity.
  - rewrite substitute_children_exact, Rows, guarded_substitution_collect.
    destruct (forallb (substitution_depth k) ts); reflexivity.
Qed.
Theorem definition_substitute_refines : forall fuel args t u,
  definition_substitute fuel args t = Some u -> u = tsubst (argsub args) t.
Proof.
  intros fuel args t u E. rewrite definition_substitute_exact in E.
  destruct (substitution_depth fuel t); [|discriminate].
  eapply checked_tsubst_refines; [|exact E]. intros i x H. now apply definition_index_refines in H.
Qed.

(* A vector of arguments is normalized in source order, carrying the updated
   count to the next child. A failed child does not yield a partial vector. *)
Definition normal_result := (term * Z)%type.
Definition normal_step := Z -> term -> option normal_result.
Fixpoint normalize_arguments (step : normal_step) (used : Z) (ts : list term)
    : option (list term * Z) :=
  match ts with
  | [] => Some ([],used)
  | t::rest =>
      match step used t with
      | Some (u,after) =>
          match normalize_arguments step after rest with
          | Some (us,final) => Some (u::us,final)
          | None => None end
      | None => None end
  end.
Definition step_refines (step : normal_step) (spec : term -> term) (limit : Z) : Prop :=
  forall used t u after, (0 <= used <= limit)%Z -> step used t = Some (u,after) ->
  u = spec t /\ (used <= after <= limit)%Z.
Lemma normalize_arguments_refines : forall step spec limit,
  step_refines step spec limit -> forall ts used us final,
  (0 <= used <= limit)%Z -> normalize_arguments step used ts = Some (us,final) ->
  us = map spec ts /\ (used <= final <= limit)%Z.
Proof.
  intros step spec limit H ts. induction ts as [|t ts IH]; intros used us final B E;
    cbn [normalize_arguments] in E.
  - inversion E; subst. split; [reflexivity|lia].
  - destruct (step used t) as [[u after]|] eqn:U; [|discriminate].
    destruct (normalize_arguments step after ts) as [[tail last]|] eqn:T; [|discriminate].
    inversion E; subst us final.
    destruct (H _ _ _ _ B U) as [V K].
    destruct (IH after tail last ltac:(lia) T) as [R J]. subst u tail. split; [reflexivity|lia].
Qed.

(* The primitive call can spend further steps (the polynomial Reader does).
   This is exactly the remaining leaf interface; it is not the final
   native primitive correctness theorem. A float primitive has no counter
   argument in context.cpp. *)
Definition integer_normalizer := op -> nat -> bool -> list term -> Z -> option normal_result.
Definition float_normalizer := fop -> ty -> list term -> option term.
Definition primitive_contract (ip : integer_normalizer) (fp : float_normalizer) (limit : Z) : Prop :=
  (forall o w s ts used r after, (0 <= used <= limit)%Z ->
      ip o w s ts used = Some (r,after) -> r = nprim o w s ts /\ (used <= after <= limit)%Z) /\
  (forall o T ts r, fp o T ts = Some r -> r = nfprim o T ts).

Definition projection_admitted D i :=
  match D with
  | TValue _ obs => ty_ok D && (i <? length obs)
  | _ => false end.
Definition element_admitted D :=
  match observation_output D with Some _ => ty_ok D | None => false end.

Section NormalizerExecution.
Variable sig : nat -> option (list ty * ty).
Variable body : nat -> option term.
Variable ip : integer_normalizer.
Variable fp : float_normalizer.
Variable limit : Z.

(* A successful charge has the same arithmetic as ++steps after the native
   steps == max guard. The entry guard enforces the incoming invariant. *)
Definition normal_charge (used : Z) := spend limit used 1%Z.
Definition counter_admitted (used : Z) := ((0 <=? used) && (used <=? limit))%Z.
Fixpoint normalize_run (fuel : nat) (used : Z) (t : term) {struct fuel} : option normal_result :=
  match fuel with
  | O => None
  | S k => if counter_admitted used then
      let child := normalize_run k in
      match t with
      | Var _ | Lit _ _ _ | FLit _ _ => Some (t,used)
      | Call d ts =>
          match sig d, body d with
          | Some (ps,_), Some b => if length ps =? length ts then
              match normalize_arguments child used ts with
              | Some (us,after) => match normal_charge after with
                | Some next => match definition_substitute k us b with
                  | Some unfolded => child next unfolded | None => None end
                | None => None end
              | None => None end
            else None
          | _,_ => None end
      | Prim o w s ts =>
          match normalize_arguments child used ts with
          | Some (us,after) => match normal_charge after with
            | Some next => ip o w s us next | None => None end
          | None => None end
      | Proj D i u =>
          match child used u with
          | Some (v,after) => match normal_charge after with
            | Some next => if projection_admitted D i then Some (Proj D i v,next) else None
            | None => None end
          | None => None end
      | Elem D u x =>
          match child used u with
          | Some (v,after) => match child after x with
            | Some (y,last) => match normal_charge last with
              | Some next => if element_admitted D then Some (Elem D v y,next) else None
              | None => None end
            | None => None end
          | None => None end
      | FPrim o T ts =>
          match normalize_arguments child used ts with
          | Some (us,after) => match normal_charge after with
            | Some next => option_map (fun r => (r,next)) (fp o T us)
            | None => None end
          | None => None end
      end else None
  end.

Lemma normal_charge_refines : forall used next,
  (0 <= used <= limit)%Z -> (0 <= limit <= uint64_max)%Z ->
  normal_charge used = Some next -> (next = used+1 /\ used <= next <= limit)%Z.
Proof.
  intros used next B L E. unfold normal_charge in E.
  destruct (spend_exact limit used 1 next ltac:(lia) ltac:(lia) L E) as [-> [R _]]. lia.
Qed.

(* Universal success refinement for the recursive normalizer and substitution
   on represented values. Unlike norm, the execution refuses exhausted fuel,
   unknown definitions, bad arity and failed leaf operations. The conclusion
   includes the shared counter invariant. *)
Theorem normalize_run_refines :
  (0 <= limit <= uint64_max)%Z -> primitive_contract ip fp limit ->
  forall fuel, step_refines (normalize_run fuel) (norm sig body fuel) limit.
Proof.
  intros Limit [IP FP] fuel. induction fuel as [|k IH];
    intros used t r final B E; [discriminate|].
  cbn [normalize_run] in E. destruct (counter_admitted used) eqn:Entry; [|discriminate].
  destruct t as [i|w s z|d ts|o w s ts|D i u|D u x|F bits|o T ts]; cbn [norm] in *.
  - inversion E; subst. split; [reflexivity|lia].
  - inversion E; subst. split; [reflexivity|lia].
  - destruct (sig d) as [[ps R]|] eqn:S; [|discriminate].
    destruct (body d) as [b|] eqn:Body; [|discriminate].
    destruct (length ps =? length ts) eqn:A; [|discriminate].
    destruct (normalize_arguments (normalize_run k) used ts) as [[us after]|] eqn:U; [|discriminate].
    destruct (normal_charge after) as [next|] eqn:N; [|discriminate].
    destruct (definition_substitute k us b) as [unfolded|] eqn:D; [|discriminate].
    destruct (normalize_arguments_refines _ _ _ IH _ _ _ _ B U) as [V K].
    destruct (normal_charge_refines after next ltac:(lia) Limit N) as [_ NK].
    destruct (IH next unfolded r final ltac:(lia) E) as [Result Bounds].
    apply definition_substitute_refines in D. subst unfolded us.
    split; [exact Result|lia].
  - destruct (normalize_arguments (normalize_run k) used ts) as [[us after]|] eqn:U; [|discriminate].
    destruct (normal_charge after) as [next|] eqn:N; [|discriminate].
    destruct (normalize_arguments_refines _ _ _ IH _ _ _ _ B U) as [V K].
    destruct (normal_charge_refines after next ltac:(lia) Limit N) as [_ NK].
    destruct (IP o w s us next r final ltac:(lia) E) as [Result Bounds]. subst us.
    split; [exact Result|lia].
  - destruct (normalize_run k used u) as [[v after]|] eqn:U; [|discriminate].
    destruct (normal_charge after) as [next|] eqn:N; [|discriminate].
    destruct (projection_admitted D i); [|discriminate].
    destruct (IH _ _ _ _ B U) as [V K].
    destruct (normal_charge_refines after next ltac:(lia) Limit N) as [_ NK].
    inversion E; subst. split; [reflexivity|lia].
  - destruct (normalize_run k used u) as [[v after]|] eqn:U; [|discriminate].
    destruct (normalize_run k after x) as [[y last]|] eqn:X; [|discriminate].
    destruct (normal_charge last) as [next|] eqn:N; [|discriminate].
    destruct (element_admitted D); [|discriminate].
    destruct (IH _ _ _ _ B U) as [V K].
    destruct (IH after x y last ltac:(lia) X) as [Y J].
    destruct (normal_charge_refines last next ltac:(lia) Limit N) as [_ NK].
    inversion E; subst. split; [reflexivity|lia].
  - inversion E; subst. split; [reflexivity|lia].
  - destruct (normalize_arguments (normalize_run k) used ts) as [[us after]|] eqn:U; [|discriminate].
    destruct (normal_charge after) as [next|] eqn:N; [|discriminate].
    destruct (fp o T us) as [v|] eqn:F; cbn [option_map] in E; [|discriminate].
    destruct (normalize_arguments_refines _ _ _ IH _ _ _ _ B U) as [V K].
    destruct (normal_charge_refines after next ltac:(lia) Limit N) as [_ NK].
    pose proof (FP _ _ _ _ F) as Result. inversion E; subst. split; [reflexivity|lia].
Qed.

(* max_term_depth is inclusive in C++; a root at depth zero with limit zero
   may be a literal. The corresponding recursion fuel is S depth. *)
Definition normalize_public (depth : nat) (t : term) : option term :=
  if (Z.of_nat depth <? uint32_max)%Z then
    option_map fst (normalize_run (S depth) 0%Z t)
  else None.
Theorem normalize_public_refines : forall depth t r,
  (0 <= limit <= uint64_max)%Z -> primitive_contract ip fp limit ->
  normalize_public depth t = Some r -> r = norm sig body (S depth) t.
Proof.
  intros depth t r L P E. unfold normalize_public in E.
  destruct (Z.of_nat depth <? uint32_max)%Z; [|discriminate].
  destruct (normalize_run (S depth) 0%Z t) as [[u used]|] eqn:R; cbn [option_map fst] in E; [|discriminate].
  inversion E; subst u. exact (proj1 (normalize_run_refines L P (S depth) 0%Z t r used ltac:(lia) R)).
Qed.
End NormalizerExecution.

(* A closed instance for the structural fragment: primitive execution is
   refused rather than silently delegated to the reference normalizer. *)
Definition refuse_int : integer_normalizer := fun _ _ _ _ _ => None.
Definition refuse_float : float_normalizer := fun _ _ _ => None.
Lemma refuse_primitive_contract : forall limit, primitive_contract refuse_int refuse_float limit.
Proof. intros limit. split; intros; discriminate. Qed.

Definition example_ty := TInt 8 true.
Definition example_sig (d : nat) : option (list ty * ty) :=
  match d with 0 => Some ([example_ty;example_ty],example_ty)
  | 1 => Some ([],example_ty) | _ => None end.
Definition example_body (d : nat) : option term :=
  match d with 0 => Some (Var 1) | 1 => Some (Lit 8 true 7%Z) | _ => None end.
Definition example_call := Call 0 [Call 1 [];Lit 8 true 9%Z].
Example zero_depth_literal : normalize_public example_sig example_body refuse_int refuse_float 0%Z 0 (Lit 8 true 7%Z) = Some (Lit 8 true 7%Z).
Proof. vm_compute. reflexivity. Qed.
Example shared_child_budget_refused : normalize_public example_sig example_body refuse_int refuse_float 1%Z 3 example_call = None.
Proof. vm_compute. reflexivity. Qed.
Example exact_child_budget : normalize_public example_sig example_body refuse_int refuse_float 2%Z 3 example_call = Some (Lit 8 true 7%Z).
Proof. vm_compute. reflexivity. Qed.
Example unfolded_depth_refused : normalize_public example_sig example_body refuse_int refuse_float 2%Z 1 example_call = None.
Proof. vm_compute. reflexivity. Qed.
Example missing_parameter_refused : definition_substitute 2 [Lit 8 true 7%Z] (Var 1) = None.
Proof. reflexivity. Qed.

(* The existing checker accepts a partial normalizer only if BOTH
   normalizations succeeded. Transport those results through all 19 rule
   branches and nested arithmetic-fact evidence, without assuming totality
   or equating the fallback value of total_normal on a failed operation. *)
From CppL Require Import Checker Certificate Linear KernelFuel NativeControlExecution NativeSystemTransport Semantics.
Theorem normalized_control_refines_at : forall (C : context) ip fp limit depth arithmetic_fuel l m facts fuel build P e,
  (0 <= limit <= uint64_max)%Z -> primitive_contract ip fp limit ->
  builder_correspondence_at C arithmetic_fuel l build ->
  execute_public (c_sig C) (normalize_public (c_sig C) (c_body C) ip fp limit depth)
    (transported_arithmetic build) m facts fuel P e = true ->
  kernel_check_with_fuels C (S depth) arithmetic_fuel l check_certificate P e = true.
Proof.
  intros C ip fp limit depth arithmetic_fuel l m facts fuel build P e L K B E.
  unfold kernel_check_with_fuels. eapply execute_public_refines_with_normal; [| |exact E].
  - intros t r R. symmetry. eapply normalize_public_refines; eauto.
  - intros G Fs Q cert A. eapply transported_arithmetic_refines_at; eauto.
Qed.
Theorem normalized_control_refines : forall (C : context) ip fp limit depth l m facts fuel build P e,
  (0 <= limit <= uint64_max)%Z -> primitive_contract ip fp limit ->
  builder_correspondence C l build ->
  execute_public (c_sig C) (normalize_public (c_sig C) (c_body C) ip fp limit depth)
    (transported_arithmetic build) m facts fuel P e = true ->
  kernel_check_at C (S depth) l check_certificate P e = true.
Proof.
  intros C ip fp limit depth l m facts fuel build P e L K B E.
  exact (@normalized_control_refines_at C ip fp limit depth max_depth l m facts fuel build P e L K B E).
Qed.
Theorem normalized_control_sound : forall (C : context) (M : model C) ip fp limit depth l m facts fuel build P e,
  (0 <= limit <= uint64_max)%Z -> primitive_contract ip fp limit ->
  builder_correspondence C l build ->
  execute_public (c_sig C) (normalize_public (c_sig C) (c_body C) ip fp limit depth)
    (transported_arithmetic build) m facts fuel P e = true ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M ip fp limit depth l m facts fuel build P e L K B E.
  eapply kernel_check_at_sound; [exact check_certificate_sound|].
  eapply normalized_control_refines; eauto.
Qed.
