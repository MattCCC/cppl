(* The model's checker reads its context only through the results of its
   lookups: two contexts with the same signatures and bodies accept the same
   evidence. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Normalize Certificate Linear.
Import ListNotations.

Section Agreement.
Variables sig sig' : nat -> option (list ty * ty).
Variables body body' : nat -> option term.
Hypothesis same_sig : forall d, sig d = sig' d.
Hypothesis same_body : forall d, body d = body' d.

Lemma type_of_agrees : forall G t, type_of sig G t = type_of sig' G t.
Proof.
  intros G. fix IH 1. intros [i | w s v | d ts | o w s ts | D i u | D u x | F b | o T ts].
  - reflexivity.
  - reflexivity.
  - cbn [type_of]. rewrite <- same_sig. destruct (sig d) as [[ps R]|]; [|reflexivity].
    assert (E : forall ts ps,
      (fix go (ps : list ty) (ts : list term) {struct ts} : bool :=
         match ps, ts with [], [] => true | p :: ps', u :: ts' => teq (type_of sig G u) p && go ps' ts' | _, _ => false end) ps ts =
      (fix go (ps : list ty) (ts : list term) {struct ts} : bool :=
         match ps, ts with [], [] => true | p :: ps', u :: ts' => teq (type_of sig' G u) p && go ps' ts' | _, _ => false end) ps ts).
    { clear ts ps. fix IHl 1. intros [|u ts] [|p ps]; try reflexivity. rewrite (IH u), (IHl ts ps). reflexivity. }
    rewrite (E ts ps). reflexivity.
  - cbn [type_of]. destruct (negb (ty_ok (TInt w s))); [reflexivity|].
    destruct ts as [|a [|b [|c [|d ts]]]]; destruct o; try reflexivity; rewrite ?(IH a), ?(IH b), ?(IH c); reflexivity.
  - cbn [type_of]. rewrite (IH u). reflexivity.
  - cbn [type_of]. rewrite (IH u), (IH x). reflexivity.
  - reflexivity.
  - cbn [type_of]. destruct ts as [|a [|b [|c ts]]]; destruct o, T; try reflexivity; rewrite ?(IH a), ?(IH b); reflexivity.
Qed.
Lemma norm_agrees : forall n t, norm sig body n t = norm sig' body' n t.
Proof.
  induction n as [|n IH]; intros t; [reflexivity|].
  assert (E : forall ts, map (norm sig body n) ts = map (norm sig' body' n) ts) by (intros ts; apply map_ext, IH).
  destruct t as [i | w s v | d ts | o w s ts | D i u | D u x | F b | o T ts]; cbn [norm]; rewrite ?E, ?IH; try reflexivity.
  rewrite <- same_sig, <- same_body.
  destruct (sig d) as [[ps R]|]; [|reflexivity]. destruct (body d) as [b|]; [|reflexivity]. rewrite IH. reflexivity.
Qed.
Lemma valid_agrees : forall P G, valid sig G P = valid sig' G P.
Proof.
  induction P; intros G; cbn [valid]; rewrite ?type_of_agrees, ?IHP, ?IHP1, ?IHP2; reflexivity.
Qed.

Section Translation.
Variable G : list ty.
Variable fuel : nat.
Abbreviation value1 := (value sig body G fuel). Abbreviation value2 := (value sig' body' G fuel).
Abbreviation variable1 := (variable sig body G fuel). Abbreviation variable2 := (variable sig' body' G fuel).
Abbreviation conversion1 := (define_conversion sig body G fuel). Abbreviation conversion2 := (define_conversion sig' body' G fuel).
Abbreviation division1 := (define_division sig body G fuel). Abbreviation division2 := (define_division sig' body' G fuel).
Abbreviation truth1 := (truth sig body G fuel). Abbreviation truth2 := (truth sig' body' G fuel).
(* One level of each of the mutual functions. *)
Definition conversion_step (value : nat -> state -> term -> nat -> bool -> option (state * expr)) (sig : nat -> option (list ty * ty))
    (n' : nat) (S : state) (i : nat) (w : nat) (s : bool) (a : term) : option state :=
  match type_of sig G a with
  | Some (TInt fw fs) =>
      match value n' S a fw fs with
      | Some (S1, op) =>
          let j := length (svars S1) in
          let wrapped := Some (equal (with_var S1 (mkV RWrap w s (Prim OConvert w s [a]) op)) (evar i)
                                     (eplus op j (- modulus w))) in
          match fw, w with
          | O, O => Some (equal S1 (evar i) op)
          | O, Datatypes.S _ => wrapped
          | Datatypes.S _, O => Some (equal (with_range S1 i (min_int fw fs, max_int fw fs)) (evar i) op)
          | Datatypes.S _, Datatypes.S _ =>
              if (min_int w s <=? min_int fw fs) && (max_int fw fs <=? max_int w s) then
                Some (equal (with_range S1 i (min_int fw fs, max_int fw fs)) (evar i) op)
              else wrapped
          end
      | None => None
      end
  | _ => None
  end%Z.
Definition division_step (value : nat -> state -> term -> nat -> bool -> option (state * expr))
    (variable : nat -> state -> nat -> bool -> list term -> option (state * nat))
    (n' : nat) (S : state) (w : nat) (s : bool) (a b : term) : option state :=
  let qt := Prim OQuot w s [a; b] in
  if mem_div (sdivs S) w s qt then Some S
  else
    match variable n' (with_div S w s qt) w s [qt] with
    | None => None
    | Some (S1, q) =>
        match variable n' S1 w s [Prim ORem w s [a; b]] with
        | None => None
        | Some (S2, r) =>
            match value n' S2 a w s with
            | None => None
            | Some (S3, dividend) =>
                match b with
                | Lit w' s' v =>
                    if Nat.eqb w' w && Bool.eqb s' s then known_divisor S3 s (twrap w s v) q r dividend
                    else unknown_divisor (value n' S3 b w s) s dividend (evar r)
                | _ => unknown_divisor (value n' S3 b w s) s dividend (evar r)
                end
            end
        end
    end.
Definition truth_step (value : nat -> state -> term -> nat -> bool -> option (state * expr))
    (truth : nat -> state -> term -> bool -> option state)
    (n' : nat) (S : state) (cond : term) (holds : bool) : option state :=
  let fallback := fun S =>
    match value n' S cond 1%nat false with
    | Some (S1, e) => Some (equal S1 e (enone (if holds then 1 else 0)))
    | None => None
    end in
  match cond with
  | Lit _ _ v => if Bool.eqb (negb (v =? 0)) holds then Some S else Some (constrain S (enone 0) 1)
  | Prim ONot _ _ [a] => truth n' S a (negb holds)
  | Prim o w s [a; b] =>
      if is_comparison o then
        match value n' S a w s with
        | None => None
        | Some (S1, l) =>
            match value n' S1 b w s with
            | None => None
            | Some (S2, r) =>
                Some (match o with
                      | OLt => if holds then before S2 l r 1 else before S2 r l 0
                      | OLe => if holds then before S2 l r 0 else before S2 r l 1
                      | OGt => if holds then before S2 r l 1 else before S2 l r 0
                      | OGe => if holds then before S2 r l 0 else before S2 l r 1
                      | OEq => if holds then equal S2 l r else differ S2 l r
                      | _ => if holds then differ S2 l r else equal S2 l r
                      end)
            end
        end
      else if is_fits o then
        match value n' S a w s with
        | None => None
        | Some (S1, l) =>
            match value n' S1 b w s with
            | None => None
            | Some (S2, r) =>
                match exact o l r with
                | Some x => Some (if holds then bound S2 x w s else outside S2 x w s)
                | None =>
                    if product_fits S2 l r w s then Some (if holds then S2 else constrain S2 (enone 0) 1)
                    else fallback S2
                end
            end
        end
      else fallback S
  | _ => fallback S
  end%Z.
Lemma each_var_agrees : forall f g w ms S, (forall S fs, f S fs = g S fs) -> each_var f w S ms = each_var g w S ms.
Proof.
  intros f g w ms S E. revert S. induction ms as [|[fs c] ms IH]; intros S; [reflexivity|]. cbn [each_var]. rewrite E.
  destruct (g S fs) as [[S1 i]|]; [|reflexivity]. rewrite IH. reflexivity.
Qed.
Ltac agree IHv IHx IHc IHd IHt :=
  repeat first
    [ reflexivity
    | progress rewrite ?norm_agrees, ?type_of_agrees, ?IHv, ?IHx, ?IHc, ?IHd, ?IHt
    | match goal with |- (match each_var ?f ?w ?S ?ms with _ => _ end) = (match each_var ?g _ _ _ with _ => _ end) =>
        tryif constr_eq f g then fail else idtac; rewrite (each_var_agrees f g w ms S) by (intros; apply IHx) end
    | match goal with |- (match ?x with _ => _ end) = (match ?x with _ => _ end) => destruct x end ].
Lemma translation_agrees : forall n,
  (forall S t w s, value1 n S t w s = value2 n S t w s) /\
  (forall S w s fs, variable1 n S w s fs = variable2 n S w s fs) /\
  (forall S i w s a, conversion1 n S i w s a = conversion2 n S i w s a) /\
  (forall S w s a b, division1 n S w s a b = division2 n S w s a b) /\
  (forall S c h, truth1 n S c h = truth2 n S c h).
Proof.
  induction n as [|n (IHv & IHx & IHc & IHd & IHt)]; [repeat split|].
  split; [|split; [|split; [|split]]]; intros.
  - cbn [value variable define_conversion define_division truth]. rewrite norm_agrees. cbv zeta.
    agree IHv IHx IHc IHd IHt.
  - cbn [value variable define_conversion define_division truth]. destruct (find_var (svarmap S) w s (rfactors w s fs)); [reflexivity|].
    destruct fs as [|f [|f' fs]]; [reflexivity | | reflexivity].
    destruct (rfactors w s [f]) as [i | w' s' v | d ts | o w' s' ts | D i u | D u x | F b | o T ts]; try reflexivity.
    destruct ts as [|a [|b [|c ts]]]; destruct o; try reflexivity; rewrite ?IHc, ?IHd; reflexivity.
  - change (conversion1 (Datatypes.S n) S i w s a) with (conversion_step value1 sig n S i w s a).
    change (conversion2 (Datatypes.S n) S i w s a) with (conversion_step value2 sig' n S i w s a).
    unfold conversion_step. rewrite type_of_agrees. destruct (type_of sig' G a) as [[fw fs| | |]|]; try reflexivity. rewrite IHv. reflexivity.
  - change (division1 (Datatypes.S n) S w s a b) with (division_step value1 variable1 n S w s a b).
    change (division2 (Datatypes.S n) S w s a b) with (division_step value2 variable2 n S w s a b).
    unfold division_step. cbv zeta. rewrite IHx. destruct (mem_div _ _ _ _); [reflexivity|].
    destruct (variable2 n _ w s _) as [[S1 q]|]; [|reflexivity]. rewrite IHx. destruct (variable2 n S1 w s _) as [[S2 r]|]; [|reflexivity].
    rewrite IHv. destruct (value2 n S2 a w s) as [[S3 d]|]; [|reflexivity]. rewrite IHv. reflexivity.
  - change (truth1 (Datatypes.S n) S c h) with (truth_step value1 truth1 n S c h).
    change (truth2 (Datatypes.S n) S c h) with (truth_step value2 truth2 n S c h).
    unfold truth_step. cbv zeta. rewrite ?IHv.
    destruct c as [i | w s v | d ts | o w s ts | D i u | D u x | F b | o T ts]; try reflexivity.
    destruct ts as [|a [|b [|c' ts]]]; destruct o; cbn [is_comparison is_fits]; try reflexivity; rewrite ?IHt; try reflexivity.
    all: rewrite IHv; destruct (value2 n S a w s) as [[S1 l]|]; try reflexivity; rewrite IHv; destruct (value2 n S1 b w s) as [[S2 r]|]; try reflexivity;
      repeat match goal with |- (match ?x with _ => _ end) = (match ?x with _ => _ end) => destruct x end; try reflexivity; rewrite ?IHv; reflexivity.
Qed.
End Translation.
Lemma system_agrees : forall G fuel n Fs P,
  arithmetic_system_at sig body G fuel n Fs P = arithmetic_system_at sig' body' G fuel n Fs P.
Proof.
  intros G fuel n Fs P. destruct (translation_agrees G fuel n) as (Ev & _ & _ & _ & Et).
  assert (F : forall S F, fact sig body G fuel n S F = fact sig' body' G fuel n S F).
  { intros S F. unfold fact. destruct F as [T a b | | | | | |]; try reflexivity. destruct T; try reflexivity. rewrite !norm_agrees, !Ev.
    repeat first [reflexivity | progress rewrite ?Ev, ?Et | match goal with |- (match ?x with _ => _ end) = (match ?x with _ => _ end) => destruct x end]. }
  assert (Fs' : forall S, facts sig body G fuel n S Fs = facts sig' body' G fuel n S Fs).
  { induction Fs as [|A Fs IH]; intros S; [reflexivity|]. cbn [facts]. rewrite F. destruct (fact sig' body' G fuel n S A); [apply IH | reflexivity]. }
  unfold arithmetic_system_at. rewrite Fs'. destruct (facts sig' body' G fuel n empty Fs) as [S1|]; [|reflexivity].
  assert (R : refuted sig body G fuel n S1 P = refuted sig' body' G fuel n S1 P).
  { unfold refuted. destruct P as [T a b | | | | | |]; try reflexivity. destruct T; try reflexivity. rewrite !norm_agrees, !Ev.
    repeat first [reflexivity | progress rewrite ?Ev, ?Et | match goal with |- (match ?x with _ => _ end) = (match ?x with _ => _ end) => destruct x end]. }
  rewrite R. reflexivity.
Qed.
Lemma chk_agrees : forall (cert : Type) nf nf' lin lin', (forall t, nf t = nf' t) -> (forall G Fs P k, lin G Fs P k = lin' G Fs P k) ->
  forall e G H P, chk sig nf cert lin G H P e = chk sig' nf' cert lin' G H P e.
Proof.
  intros cert nf nf' lin lin' En El. fix IH 1. intros e G H P.
  destruct e; cbn [chk]; try reflexivity.
  all: repeat first
    [ reflexivity
    | progress rewrite ?type_of_agrees, ?valid_agrees, ?En, ?El, ?IH
    | match goal with |- (match ?x with _ => _ end) = (match ?x with _ => _ end) => destruct x end ].
  all: lazymatch goal with
    | |- context [map fst ?l] =>
        f_equal; f_equal; revert l; fix IHl 1; intros [|[F ef] l]; [reflexivity|]; rewrite (IH ef), (IHl l), valid_agrees; reflexivity
    | |- _ => f_equal; repeat first
        [ reflexivity | progress rewrite ?IH | match goal with |- (match ?x with _ => _ end) = (match ?x with _ => _ end) => destruct x end ]
    end.
Qed.
End Agreement.
