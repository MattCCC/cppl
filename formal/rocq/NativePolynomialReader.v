(* Sequential Reader::read/product execution on represented terms and
   ordered polynomial maps. Charge the same counter on entry and on every
   monomial pair, including pairs whose coefficient subsequently vanishes.
   The existing checked coefficient and map operations are reused. The
   renderer and term ordering are the existing represented-value model;
   their connection to actual C++ objects and instructions remains open. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeBudget
  NativePolynomialExecution NativeNormalizerExecution NativeFactorMap.
Import ListNotations.
Local Open Scope Z_scope.

Lemma admitted_coefficient_modulus : forall w s,
  int_ty_ok w s = true -> coefficient_modulus (tmod w).
Proof.
  intros [|w] s E; [left; reflexivity|right].
  unfold int_ty_ok in E. apply orb_true_iff in E as [E|E].
  2: { apply andb_true_iff in E as [E _]. discriminate E. }
  unfold int_ok in E. apply andb_true_iff in E as [L U]. apply Nat.leb_le in L,U.
  change (machine_modulus (2 ^ Z.of_nat (S w))). apply machine_width_modulus. lia.
Qed.

(* Projection of a state-threaded, checked left fold to its mathematical
   left fold. The invariant is preserved through EVERY intermediate state. *)
Lemma counted_fold_refines : forall (A B : Type) limit
    (step : B*Z -> A -> option (B*Z)) (spec : B -> A -> B),
  (forall p z x q u, 0 <= z <= limit -> step (p,z) x = Some (q,u) ->
    q = spec p x /\ z <= u <= limit) ->
  forall xs p z q u, 0 <= z <= limit -> checked_fold step xs (p,z) = Some (q,u) ->
  q = fold_left spec xs p /\ z <= u <= limit.
Proof.
  intros A B limit step spec H xs. induction xs as [|x xs IH]; intros p z q u Bnd E; cbn [checked_fold] in E.
  - inversion E; subst. split; [reflexivity|lia].
  - destruct (step (p,z) x) as [[p' z']|] eqn:S; [|discriminate].
    destruct (H _ _ _ _ _ Bnd S) as [V K].
    destruct (IH p' z' q u ltac:(lia) E) as [R J]. subst p'. split; [exact R|lia].
Qed.

Section Reader.
Variable w : nat.
Variable s : bool.
Variable limit : Z.
Variable degree : nat.
Variable max_terms : nat.
Let m := tmod w.
Hypothesis M : coefficient_modulus m.
Hypothesis Limit : 0 <= limit <= uint64_max.

Definition pair_run (lm : mono) (st : poly*Z) (rm : mono) : option (poly*Z) :=
  let (p,used) := st in
  match spend limit used 1 with
  | None => None
  | Some next =>
      if Nat.leb (length (fst lm) + length (fst rm))%nat degree then
        option_map (fun r => (r,next)) (execute_pair_at m max_terms p lm rm)
      else None
  end.
Definition pair_spec (lm : mono) (p : poly) (rm : mono) : poly :=
  accumulate m p (fmerge (fst lm) (fst rm)) (snd lm * snd rm).
Lemma reader_pair_refines : forall lm p z rm q u,
  0 <= z <= limit -> pair_run lm (p,z) rm = Some (q,u) ->
  q = pair_spec lm p rm /\ z <= u <= limit.
Proof.
  intros lm p z rm q u B E. unfold pair_run in E.
  destruct (spend limit z 1) as [next|] eqn:N; [|discriminate].
  destruct (Nat.leb (length (fst lm) + length (fst rm))%nat degree); [|discriminate].
  destruct (execute_pair_at m max_terms p lm rm) as [v|] eqn:V; cbn [option_map] in E; [|discriminate].
  inversion E; subst v next. split.
  - unfold pair_spec. eapply execute_pair_refines_at; [exact M|exact V].
  - destruct (spend_exact limit z 1 u ltac:(lia) ltac:(lia) Limit N) as [R [K _]]. lia.
Qed.
Definition product_run (l r : poly) (used : Z) : option (poly*Z) :=
  checked_fold (fun st lm => checked_fold (pair_run lm) (each r) st) (each l) (([],0),used).
Theorem reader_product_refines : forall l r z q u,
  0 <= z <= limit -> product_run l r z = Some (q,u) ->
  q = pprod m l r /\ z <= u <= limit.
Proof.
  intros l r z q u B E. unfold product_run in E. unfold pprod.
  eapply counted_fold_refines with (spec := fun acc lm => fold_left (pair_spec lm) (each r) acc);
    [|exact B|exact E].
  intros p used lm v final Bounds R.
  eapply counted_fold_refines; [|exact Bounds|exact R].
  intros p0 z0 rm q0 u0 B0 E0. eapply reader_pair_refines; eauto.
Qed.

(* Read the normalized term as in Reader::read. Other primitives and
   mismatched annotations remain opaque factors; no recursion into those
   factors is charged by this reader. *)
Fixpoint read_run_at (fuel : nat) (used : Z) (t : term) {struct fuel} : option (poly*Z) :=
  match fuel with
  | O => None
  | S k => match spend limit used 1 with
    | None => None
    | Some next =>
        match t with
        | Lit w' s' v => if same_int w s w' s' then
            option_map (fun c => (([],c),next)) (coefficient m v)
          else Some (atom t,next)
        | Prim o w' s' [a;b] =>
            if is_arith o && same_int w s w' s' then
              match read_run_at k next a with
              | Some (l,after) => match read_run_at k after b with
                | Some (r,last) => match o with
                  | AddWrap => option_map (fun p => (p,last)) (execute_psum_at m max_terms l r 1)
                  | SubWrap => option_map (fun p => (p,last)) (execute_psum_at m max_terms l r (m-1))
                  | _ => product_run l r last end
                | None => None end
              | None => None end
            else Some (atom t,next)
        | _ => Some (atom t,next)
        end
    end
  end.
Theorem reader_read_refines_at : forall fuel z t q u,
  0 <= z <= limit -> read_run_at fuel z t = Some (q,u) ->
  q = read w s t /\ z <= u <= limit.
Proof.
  induction fuel as [|k IH]; intros z t q u B E; cbn [read_run_at] in E; [discriminate|].
  destruct (spend limit z 1) as [next|] eqn:N; [|discriminate].
  destruct (spend_exact limit z 1 next ltac:(lia) ltac:(lia) Limit N) as [Count [K _]].
  destruct t as [i|w' s' v|d ts|o w' s' ts|D i t|D t x|F bits|o T ts];
    cbn [read] in *; try solve [inversion E; subst; split; [reflexivity|lia]].
  - destruct (same_int w s w' s') eqn:S.
    + destruct (coefficient m v) as [c|] eqn:C; cbn [option_map] in E; [|discriminate].
      apply coefficient_exact in C; [|exact M]. inversion E; subst. split; [reflexivity|lia].
    + inversion E; subst. split; [reflexivity|lia].
  - destruct ts as [|a [|b [|c ts]]]; try solve [inversion E; subst; split; [reflexivity|lia]].
    destruct (is_arith o && same_int w s w' s') eqn:S;
      [|inversion E; subst; split; [reflexivity|lia]].
    destruct (read_run_at k next a) as [[l after]|] eqn:A; [|discriminate].
    destruct (read_run_at k after b) as [[r last]|] eqn:R; [|discriminate].
    destruct (IH next a l after ltac:(lia) A) as [LA KA].
    destruct (IH after b r last ltac:(lia) R) as [RB KB].
    apply andb_true_iff in S as [Op _]. destruct o; cbn [is_arith] in Op; try discriminate.
    + destruct (execute_psum_at m max_terms l r 1) as [v|] eqn:V; cbn [option_map] in E; [|discriminate].
      pose proof (execute_psum_refines_at m max_terms M l r 1 v V) as P. inversion E; subst. split; [reflexivity|lia].
    + destruct (execute_psum_at m max_terms l r (m-1)) as [v|] eqn:V; cbn [option_map] in E; [|discriminate].
      pose proof (execute_psum_refines_at m max_terms M l r (m-1) v V) as P. inversion E; subst. split; [reflexivity|lia].
    + destruct (reader_product_refines l r last q u ltac:(lia) E) as [V J]. subst l r. split; [exact V|lia].
Qed.

Lemma reader_pair_sorted : forall lm p z rm q u,
  factor_sorted (fst p) -> pair_run lm (p,z) rm = Some (q,u) -> factor_sorted (fst q).
Proof.
  intros lm p z rm q u W E. unfold pair_run in E.
  destruct (spend limit z 1) as [next|]; [|discriminate].
  destruct (Nat.leb (length (fst lm) + length (fst rm))%nat degree); [|discriminate].
  destruct (execute_pair_at m max_terms p lm rm) as [r|] eqn:R; cbn [option_map] in E; [|discriminate].
  inversion E; subst q. eapply execute_pair_sorted_at; eauto.
Qed.
Theorem reader_product_sorted : forall l r z q u,
  product_run l r z = Some (q,u) -> factor_sorted (fst q).
Proof.
  intros l r z q u E. unfold product_run in E.
  change (factor_sorted (fst (fst (q,u)))) .
  eapply (checked_fold_preserves mono (poly*Z)%type (fun st lm => checked_fold (pair_run lm) (each r) st) (fun st => factor_sorted (fst (fst st))));
    [| |exact E]. 2: exact factor_sorted_empty.
  intros st lm final W F.
  eapply (checked_fold_preserves mono (poly*Z)%type (pair_run lm) (fun st => factor_sorted (fst (fst st))));
    [|exact W|exact F].
  intros [p used] rm [next last] H R. eapply reader_pair_sorted; eauto.
Qed.
Theorem reader_read_sorted_at : forall fuel z t q u,
  read_run_at fuel z t = Some (q,u) -> factor_sorted (fst q).
Proof.
  induction fuel as [|k IH]; intros z t q u E; cbn [read_run_at] in E; [discriminate|].
  destruct (spend limit z 1) as [next|] eqn:N; [|discriminate].
  destruct t as [i|w' s' v|d ts|o w' s' ts|D i t|D t x|F bits|o T ts];
    try solve [inversion E; subst; apply factor_sorted_single].
  - destruct (same_int w s w' s') eqn:S; [|inversion E; subst; apply factor_sorted_single].
    destruct (coefficient m v); cbn [option_map] in E; [inversion E; subst; apply factor_sorted_empty|discriminate].
  - destruct ts as [|a [|b [|c ts]]]; try solve [inversion E; subst; apply factor_sorted_single].
    destruct (is_arith o && same_int w s w' s') eqn:S; [|inversion E; subst; apply factor_sorted_single].
    destruct (read_run_at k next a) as [[l after]|] eqn:A; [|discriminate].
    destruct (read_run_at k after b) as [[r last]|] eqn:R; [|discriminate].
    pose proof (IH next a l after A) as W.
    apply andb_true_iff in S as [Op _]. destruct o; cbn [is_arith] in Op; try discriminate.
    + destruct (execute_psum_at m max_terms l r 1) as [v|] eqn:V; cbn [option_map] in E; [|discriminate].
      inversion E; subst q. eapply execute_psum_sorted_at; eauto.
    + destruct (execute_psum_at m max_terms l r (m-1)) as [v|] eqn:V; cbn [option_map] in E; [|discriminate].
      inversion E; subst q. eapply execute_psum_sorted_at; eauto.
    + eapply reader_product_sorted; exact E.
Qed.
End Reader.

(* Connect the arithmetic and equality leaves to the recursive normalizer.
   A primitive outside this fragment is refused, not implemented by invoking
   nprim. This instance therefore makes no success claim about division,
   conversion, other comparisons, representability or floating-point. *)
Definition reader_render_at depth degree limit max_terms w s used t : option normal_result :=
  option_map (fun p => (render w s (fst p),snd p)) (read_run_at w s limit degree max_terms (S depth) used t).
Definition equality_result w s (p : poly) : term :=
  match fst p with
  | [] => Lit 1 false (b2z (snd p =? 0))
  | _ => let positive := render w s p in
         let opposite := render w s (pneg (tmod w) p) in
         Prim OEq w s [if tlt opposite positive then opposite else positive; litw w s 0]
  end.
Definition reader_equality_at depth degree limit max_terms w s used a b : option normal_result :=
  match read_run_at w s limit degree max_terms (S depth) used a with
  | Some (l,after) => match read_run_at w s limit degree max_terms (S depth) after b with
    | Some (r,last) => option_map (fun p => (equality_result w s p,last)) (execute_psum_at (tmod w) max_terms l r (tmod w-1))
    | None => None end
  | None => None end.
Lemma reader_render_refines_at : forall depth degree limit max_terms w s used t r after,
  0 <= limit <= uint64_max -> coefficient_modulus (tmod w) -> 0 <= used <= limit ->
  reader_render_at depth degree limit max_terms w s used t = Some (r,after) ->
  r = render w s (read w s t) /\ used <= after <= limit.
Proof.
  intros depth degree limit max_terms w s used t r after L M B E. unfold reader_render_at in E.
  destruct (read_run_at w s limit degree max_terms (S depth) used t) as [[p last]|] eqn:R;
    cbn [option_map fst snd] in E; [|discriminate].
  destruct (reader_read_refines_at w s limit degree max_terms M L _ _ _ _ _ B R) as [P K].
  inversion E; subst. split; [reflexivity|exact K].
Qed.
Lemma reader_equality_refines_at : forall depth degree limit max_terms w s used a b r after,
  0 <= limit <= uint64_max -> coefficient_modulus (tmod w) -> 0 <= used <= limit ->
  reader_equality_at depth degree limit max_terms w s used a b = Some (r,after) ->
  r = Normalize.equal w s a b /\ used <= after <= limit.
Proof.
  intros depth degree limit max_terms w s used a b r after L M B E. unfold reader_equality_at in E.
  destruct (read_run_at w s limit degree max_terms (S depth) used a) as [[p z]|] eqn:A; [|discriminate].
  destruct (read_run_at w s limit degree max_terms (S depth) z b) as [[q u]|] eqn:C; [|discriminate].
  destruct (execute_psum_at (tmod w) max_terms p q (tmod w-1)) as [v|] eqn:V; cbn [option_map] in E; [|discriminate].
  destruct (reader_read_refines_at w s limit degree max_terms M L _ _ _ _ _ B A) as [P K].
  destruct (reader_read_refines_at w s limit degree max_terms M L (S depth) z b q u ltac:(lia) C) as [Q J].
  pose proof (execute_psum_refines_at (tmod w) max_terms M p q (tmod w-1) v V) as R.
  inversion E; subst. split; [reflexivity|lia].
Qed.
Definition arithmetic_integer_leaf_at depth degree limit max_terms : integer_normalizer :=
  fun o w s ts used =>
    if negb (int_ty_ok w s) || negb (Nat.eqb (length ts) (arity o)) then Some (Prim o w s ts,used)
    else match o,ts with
    | AddWrap,_ | SubWrap,_ | MulWrap,_ => reader_render_at depth degree limit max_terms w s used (Prim o w s ts)
    | OEq,[a;b] => reader_equality_at depth degree limit max_terms w s used a b
    | ONe,[a;b] => option_map (fun p => (Normalize.negate (fst p),snd p)) (reader_equality_at depth degree limit max_terms w s used a b)
    | _,_ => None end.
Theorem arithmetic_integer_leaf_contract_at : forall depth degree limit max_terms,
  0 <= limit <= uint64_max -> primitive_contract (arithmetic_integer_leaf_at depth degree limit max_terms) refuse_float limit.
Proof.
  intros depth degree limit max_terms L. split; [|intros; discriminate].
  intros o w s ts z r u B E. unfold arithmetic_integer_leaf_at in E. unfold nprim.
  destruct (negb (int_ty_ok w s) || negb (Nat.eqb (length ts) (arity o))) eqn:G.
  - inversion E; subst. split; [reflexivity|lia].
  - apply orb_false_iff in G as [Ty _]. apply negb_false_iff in Ty.
    pose proof (admitted_coefficient_modulus w s Ty) as M.
    destruct o; try discriminate E.
    1,2,3: eapply reader_render_refines_at; eauto.
    + destruct ts as [|a [|b [|c rest]]]; try discriminate E.
      eapply reader_equality_refines_at; eauto.
    + destruct ts as [|a [|b [|c rest]]]; try discriminate E.
      destruct (reader_equality_at depth degree limit max_terms w s z a b) as [[p final]|] eqn:R;
        cbn [option_map fst snd] in E; [|discriminate].
      destruct (reader_equality_refines_at _ _ _ _ _ _ _ _ _ _ _ L M B R) as [V K].
      inversion E; subst. split; [reflexivity|exact K].
Qed.

(* Default entry points preserve the existing Builder/checker API. *)
Definition read_run w s limit degree := read_run_at w s limit degree native_default_polynomial_terms.
Definition reader_read_refines w s limit degree :=
  reader_read_refines_at w s limit degree native_default_polynomial_terms.
Definition reader_render depth degree limit :=
  reader_render_at depth degree limit native_default_polynomial_terms.
Definition reader_render_refines depth degree limit :=
  reader_render_refines_at depth degree limit native_default_polynomial_terms.
Definition reader_equality depth degree limit :=
  reader_equality_at depth degree limit native_default_polynomial_terms.
Definition reader_equality_refines depth degree limit :=
  reader_equality_refines_at depth degree limit native_default_polynomial_terms.
Definition arithmetic_integer_leaf depth degree limit :=
  arithmetic_integer_leaf_at depth degree limit native_default_polynomial_terms.
Definition arithmetic_integer_leaf_contract depth degree limit :=
  arithmetic_integer_leaf_contract_at depth degree limit native_default_polynomial_terms.

Example reader_zero_depth_rejects_children :
  arithmetic_integer_leaf 0 8 20 AddWrap 8%nat true [Lit 8 true 1;Lit 8 true 2] 0 = None.
Proof. vm_compute. reflexivity. Qed.
Example reader_add_charges_three :
  arithmetic_integer_leaf 2 8 3 AddWrap 8%nat true [Lit 8 true 1;Lit 8 true 2] 0 = Some (Lit 8 true 3,3).
Proof. vm_compute. reflexivity. Qed.
Example reader_mul_charges_pair :
  arithmetic_integer_leaf 2 8 3 MulWrap 8%nat true [Var 0;Var 1] 0 = None.
Proof. vm_compute. reflexivity. Qed.
Example reader_mul_degree_refusal :
  arithmetic_integer_leaf 2 1 4 MulWrap 8%nat true [Var 0;Var 1] 0 = None.
Proof. vm_compute. reflexivity. Qed.
Example reader_mul_exact :
  arithmetic_integer_leaf 2 2 4 MulWrap 8%nat true [Var 0;Var 1] 0 = Some (Prim MulWrap 8 true [Var 0;Var 1],4).
Proof. vm_compute. reflexivity. Qed.
