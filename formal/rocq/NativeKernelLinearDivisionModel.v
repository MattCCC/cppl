(* define_division, as the model runs it: the two variables, the operands and
   the constraints it ends with. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear LinearFuel LinearConsistency NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelCells NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear.
Import ListNotations.
Local Open Scope nat_scope.

Lemma division_unfolded : forall sig body G nf l St w s a b, Linear.define_division sig body G nf (S l) St w s a b =
  let qt := Prim OQuot w s [a; b] in
  if mem_div (sdivs St) w s qt then Some St
  else
    match Linear.variable sig body G nf l (with_div St w s qt) w s [qt] with
    | None => None
    | Some (S1, q) =>
        match Linear.variable sig body G nf l S1 w s [Prim ORem w s [a; b]] with
        | None => None
        | Some (S2, r) =>
            match Linear.value sig body G nf l S2 a w s with
            | None => None
            | Some (S3, dividend) =>
                match b with
                | Lit w' s' v =>
                    if Nat.eqb w' w && Bool.eqb s' s then known_divisor S3 s (twrap w s v) q r dividend
                    else unknown_divisor (Linear.value sig body G nf l S3 b w s) s dividend (evar r)
                | _ => unknown_divisor (Linear.value sig body G nf l S3 b w s) s dividend (evar r)
                end
            end
        end
    end.
Proof. reflexivity. Qed.

Section Model.
Variables (sig : nat -> option (list ty * ty)) (body : nat -> option term) (G : list ty) (nf : nat).
Variables (St : Linear.state) (w : nat) (s : bool) (x y : term).
Let qt := Prim OQuot w s [x; y].
Let mt := Prim ORem w s [x; y].

(* The quotient's variable is not the remainder's. *)
Lemma division_variables : forall S1 q1 S2 q2, consistent St ->
  eventually (fun l => Linear.variable sig body G nf l (with_div St w s qt) w s [qt]) (S1, q1) ->
  eventually (fun l => Linear.variable sig body G nf l S1 w s [mt]) (S2, q2) ->
  consistent S2 /\ q1 <> q2 /\ q1 < List.length (svars S2) /\ q2 < List.length (svars S2).
Proof.
  intros S1 q1 S2 q2 C (l1 & H1) (l2 & H2).
  assert (C0 : consistent (with_div St w s qt)) by (eapply consistent_same; [| | | exact C]; reflexivity).
  destruct (proj1 (proj2 (translation_keeps sig body G nf l1)) _ _ _ _ _ _ (H1 l1 (le_n l1)) C0) as (C1 & _ & F1).
  destruct (proj1 (proj2 (translation_keeps sig body G nf l2)) _ _ _ _ _ _ (H2 l2 (le_n l2)) C1) as (C2 & Gr & F2).
  apply Gr in F1. split; [exact C2 | split; [|split; eapply variable_bound; eassumption]].
  intros E. subst q2. pose proof (variable_key _ _ _ _ _ _ _ _ C2 F1 F2) as K. discriminate K.
Qed.

Lemma division_known : forall S1 q1 S2 q2 S3 ex v S4, mem_div (sdivs St) w s qt = false -> y = Lit w s v ->
  eventually (fun l => Linear.variable sig body G nf l (with_div St w s qt) w s [qt]) (S1, q1) ->
  eventually (fun l => Linear.variable sig body G nf l S1 w s [mt]) (S2, q2) ->
  eventually (fun l => Linear.value sig body G nf l S2 x w s) (S3, ex) ->
  known_divisor S3 s (twrap w s v) q1 q2 ex = Some S4 ->
  eventually (fun l => Linear.define_division sig body G nf l St w s x y) S4.
Proof.
  intros S1 q1 S2 q2 S3 ex v S4 M Ey (l1 & H1) (l2 & H2) (l3 & H3) K. exists (S (l1 + l2 + l3)). intros [|l] Hl; [lia|].
  rewrite division_unfolded. cbv zeta. fold qt mt. rewrite M, H1, H2, H3 by lia. rewrite Ey, Nat.eqb_refl, eqb_reflx. exact K.
Qed.

Lemma division_unknown : forall S1 q1 S2 q2 S3 ex S4 ey S5, mem_div (sdivs St) w s qt = false ->
  (forall v, y <> Lit w s v) ->
  eventually (fun l => Linear.variable sig body G nf l (with_div St w s qt) w s [qt]) (S1, q1) ->
  eventually (fun l => Linear.variable sig body G nf l S1 w s [mt]) (S2, q2) ->
  eventually (fun l => Linear.value sig body G nf l S2 x w s) (S3, ex) ->
  eventually (fun l => Linear.value sig body G nf l S3 y w s) (S4, ey) ->
  unknown_divisor (Some (S4, ey)) s ex (evar q2) = Some S5 ->
  eventually (fun l => Linear.define_division sig body G nf l St w s x y) S5.
Proof.
  intros S1 q1 S2 q2 S3 ex S4 ey S5 M Ny (l1 & H1) (l2 & H2) (l3 & H3) (l4 & H4) K. exists (S (l1 + l2 + l3 + l4)). intros [|l] Hl; [lia|].
  rewrite division_unfolded. cbv zeta. fold qt mt. rewrite M, H1, H2, H3 by lia.
  assert (U : unknown_divisor (Linear.value sig body G nf l S3 y w s) s ex (evar q2) = Some S5) by (rewrite H4 by lia; exact K).
  destruct y as [|w' s' v| | | | | |]; try exact U. destruct (Nat.eqb_spec w' w) as [->|]; [|exact U]. destruct (Bool.eqb_spec s' s) as [->|]; [|exact U].
  exfalso. exact (Ny _ eq_refl).
Qed.
End Model.

(* The identity a known divisor is made into. *)
Lemma identity_same : forall q1 q2 d, q1 <> q2 -> fits_index q1 -> fits_index q2 -> fits_wide d ->
  has_key q2 [(q1, d)] = false /\ expr_same (insert_at (below_count q2 [(q1, d)]) (q2, 1%Z) [(q1, d)]) 0 (mkE [(q1, d); (q2, 1%Z)] 0) /\
  rows_fit (insert_at (below_count q2 [(q1, d)]) (q2, 1%Z) [(q1, d)]).
Proof.
  intros q1 q2 d N F1 F2 Fd. assert (I : increasing [(q1, d)]) by (repeat constructor).
  assert (K : has_key q2 [(q1, d)] = false) by (unfold has_key; cbn [existsb fst]; rewrite (proj2 (Nat.eqb_neq q1 q2) N); reflexivity).
  destruct (insert_missing _ _ 1%Z I K) as (I' & _). split; [exact K|]. split; [split; [exact I' | split; [|reflexivity]]|].
  - cbn [eterms]. unfold below_count. cbn [filter fst]. destruct (Nat.ltb q1 q2); unfold insert_at; cbn [List.length firstn skipn app];
      [apply Permutation_refl | apply perm_swap].
  - unfold below_count. cbn [filter fst]. assert (F1' : fits_wide 1) by (unfold fits_wide; cbn; lia).
    destruct (Nat.ltb q1 q2); unfold insert_at; cbn [List.length firstn skipn app]; cbn [rows_fit every fst snd]; tauto.
Qed.

(* A term is a literal, or its node is another alternative. *)
Lemma term_node : forall t, (exists w s v, t = Lit w s v) \/
  (forall w s v, t <> Lit w s v) /\ exists k p, enc_of_term t = VObj C_Term [(F_node, VAlt k p)] /\ k <> 1.
Proof.
  intros [i|w s v|d ts|o w s ts|D i t|D t u|F b|o T ts]; [right| left; eauto | right ..].
  all: split; [discriminate | do 2 eexists; split; [reflexivity | discriminate]].
Qed.
