(* Resource refusals for replay. The model still decides logical validity.
   The native certificate checker accumulates in input order, so testing only
   the final value would miss overflow followed by cancellation. *)
From Coq Require Import ZArith List Bool.
From CppL Require Import Certificate.
Import ListNotations.
Open Scope Z_scope.

Definition wide (z : Z) := (- (2 ^ 127) <=? z) && (z <? 2 ^ 127).
Definition bounded_form (c : constraint) :=
  wide (constant c) && forallb (fun p => wide (snd p)) (terms c).

Fixpoint bounded_sum (active : list constraint) (ms : list (nat * Z))
    (acc : constraint) : bool :=
  match ms with
  | [] => true
  | (i, k) :: rest =>
      match nth_error active i with
      | None => false
      | Some c =>
          let next := {| terms := add_scaled k (terms c) (terms acc);
                         constant := constant acc + k * constant c |} in
          wide k && wide (k * constant c) &&
          forallb (fun p => wide (k * snd p)) (terms c) &&
          bounded_form next && bounded_sum active rest next
      end
  end.

Fixpoint certificate_fits (s : system) (active : list constraint) (k : certificate) : bool :=
  match k with
  | FarkasSum ms => bounded_sum active ms {| terms := []; constant := 0 |}
  | IntegerSplit ts z low high =>
      let c := {| terms := ts; constant := z |} in
      let opposite := negate_plus_one c in
      bounded_form c && bounded_form opposite &&
      certificate_fits s (active ++ [c]) low &&
      certificate_fits s (active ++ [opposite]) high
  | DisjunctionCases i left_case right_case =>
      match nth_error (disjunctions s) i with
      | None => false
      | Some (a, b) => certificate_fits s (active ++ [a]) left_case &&
                       certificate_fits s (active ++ [b]) right_case
      end
  end.

(* The native default resource policy, not an additional logical rule. *)
Fixpoint certificate_nodes (k : certificate) : nat :=
  match k with
  | FarkasSum _ => 1%nat
  | IntegerSplit _ _ lo hi | DisjunctionCases _ lo hi =>
      S (Nat.add (certificate_nodes lo) (certificate_nodes hi))
  end.
Fixpoint certificate_depth (k : certificate) : nat :=
  match k with
  | FarkasSum _ => O
  | IntegerSplit _ _ lo hi | DisjunctionCases _ lo hi =>
      S (Nat.max (certificate_depth lo) (certificate_depth hi))
  end.
Definition certificate_budget (k : certificate) : bool :=
  Nat.leb (certificate_nodes k) 16384 && Nat.leb (certificate_depth k) 512.

Definition bounded_certificate (s : system) (k : certificate) :=
  (certificate_budget k && certificate_fits s (constraints s) k) && check_certificate s k.

Lemma bounded_certificate_checked : forall s k,
  bounded_certificate s k = true -> check_certificate s k = true.
Proof. intros s k H. apply andb_true_iff in H. exact (proj2 H). Qed.
