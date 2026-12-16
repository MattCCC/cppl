(* The rows of the two fact tables (KERNEL.md 8.18 and 8.19) at every type
   list of at most two supported types, as goals and evidence: each fact with
   its own proposition, which is accepted, and with falsity, which is not; and
   each row at one type it is not stated for. CheckEdges.v has rows of the
   other rules only. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import Syntax Checker Certificate FloatFacts IntFacts EvidenceArguments.
Import ListNotations.

Definition fact_types : list ty :=
  [TFloat Binary32; TFloat Binary64; TInt 8 true; TInt 32 true; TInt 32 false; TInt 64 true; TInt 64 false; TInt 0 true].
Definition fact_lists : list (list ty) :=
  map (fun a => [a]) fact_types ++ flat_map (fun a => map (fun b => [a; b]) fact_types) fact_types.
Definition a_goal : prop := PEq (TInt 8 false) (Lit 8 false 0) (Lit 8 false 0).
Definition fact_rows_of (count : nat) (row : nat -> list ty -> option prop) (e : nat -> list ty -> evid certificate)
    : list (prop * evid certificate * bool) :=
  flat_map (fun k => flat_map (fun ts =>
    match row k ts with
    | Some P => [(P, e k ts, true); (PFalse, e k ts, false)]
    | None => match ts with [_] => [(a_goal, e k ts, false)] | _ => [] end
    end) fact_lists) (seq 0 (S count)).
Definition fact_rows : list (prop * evid certificate * bool) :=
  fact_rows_of float_rows float_row EFloat ++ fact_rows_of int_rows int_row EInt.

(* Every row of both tables is stated for some list here. *)
Definition every_fact_has_a_row : bool :=
  forallb (fun k => existsb (fun ts => match float_row k ts with Some _ => true | None => false end) fact_lists) (seq 0 float_rows) &&
  forallb (fun k => existsb (fun ts => match int_row k ts with Some _ => true | None => false end) fact_lists) (seq 0 int_rows).
Theorem every_fact_is_covered : every_fact_has_a_row = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
