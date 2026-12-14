(* Sequential loops of the native certificate checker. The map update and
   checked multiplication/addition reuse the existing storage and integer
   models. Unlike a global test of increasing indices, the loop checks each
   predecessor before touching the corresponding standing constraint. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import Certificate NativeArithmeticCertificate NativeMapCertificate
  NativeCertificateExecution.
Import ListNotations.
Local Open Scope nat_scope.

Definition after_previous (previous : option nat) (p : nat) : bool :=
  match previous with None => true | Some q => q <? p end.
Fixpoint ordered_from (previous : option nat) (ms : list (nat * Z)) : bool :=
  match ms with
  | [] => true
  | (p,_)::rest => after_previous previous p && ordered_from (Some p) rest
  end.
Lemma ordered_from_increasing : forall ms previous,
  ordered_from previous ms = true -> increasing (map fst ms) = true.
Proof.
  induction ms as [|[p k] ms IH]; intros previous E; [reflexivity|].
  cbn [ordered_from] in E. apply andb_true_iff in E as [_ Rest].
  pose proof (IH (Some p) Rest) as R.
  destruct ms as [|[q a] ms]; [reflexivity|].
  cbn [ordered_from after_previous] in Rest. apply andb_true_iff in Rest as [First _].
  change ((p <? q) && increasing (map fst ((q,a)::ms)) = true).
  now rewrite First,R.
Qed.

Fixpoint run_multipliers (active : list constraint) (previous : option nat)
    (ms : list (nat * Z)) (m : coefficient_map) (c : Z)
    : option (coefficient_map * Z) :=
  match ms with
  | [] => Some (m,c)
  | (p,k)::rest =>
      (* A failed subscript check prevents access to the vector. The checks
         have no effects, so reading its option before the remaining guards
         does not change successful execution. *)
      match nth_error active p with
      | None => None
      | Some row =>
          if (0 <? k)%Z && after_previous previous p then
            match map_checked_terms k (terms row) m with
            | None => None
            | Some m' =>
                match checked_madd c (constant row) k with
                | None => None
                | Some c' => run_multipliers active (Some p) rest m' c'
                end
            end
          else None
      end
  end.
Theorem run_multipliers_refines : forall active ms previous m c out k,
  run_multipliers active previous ms m c = Some (out,k) ->
  ordered_from previous ms = true /\
  map_checked_combination active ms m c = Some (out,k).
Proof.
  intros active ms. induction ms as [|[p scale] rest IH]; intros previous m c out k E;
    cbn [run_multipliers] in E.
  - split; [reflexivity|exact E].
  - destruct (nth_error active p) as [row|] eqn:N; [|discriminate E].
    destruct ((0 <? scale)%Z && after_previous previous p) eqn:B; [|discriminate E].
    apply andb_true_iff in B as [P Q].
    destruct (map_checked_terms scale (terms row) m) as [m'|] eqn:M; [|discriminate E].
    destruct (checked_madd c (constant row) scale) as [c'|] eqn:C; [|discriminate E].
    destruct (IH _ _ _ _ _ E) as [O F]. split.
    + cbn [ordered_from]. now rewrite Q,O.
    + cbn [map_checked_combination]. now rewrite P,N,M,C.
Qed.
Definition run_contradiction (active : list constraint) (ms : list (nat * Z)) : bool :=
  match ms with
  | [] => false
  | _ => match run_multipliers active None ms empty_coefficients 0%Z with
         | Some (m,k) => map_all_zero m && (0 <? k)%Z
         | None => false
         end
  end.
Theorem run_contradiction_refines : forall active ms,
  run_contradiction active ms = true -> map_farkas active ms = true.
Proof.
  intros active [|pair rest] E; [discriminate E|].
  cbn [run_contradiction] in E.
  destruct (run_multipliers active None (pair::rest) empty_coefficients 0%Z)
    as [[m k]|] eqn:R; [|discriminate E].
  destruct (run_multipliers_refines _ _ _ _ _ _ _ R) as [O M].
  pose proof (ordered_from_increasing _ _ O) as I.
  cbn [map_farkas]. now rewrite I,M.
Qed.

(* Split-row fields are representable int64_t values, widened to Wide. The
   checks of the loop are expressed in visitation order. *)
Fixpoint run_split_rows (n : nat) (previous : option nat) (ts : list (nat * Z))
    : option (list (nat * Z)) :=
  match ts with
  | [] => Some []
  | (v,c)::rest =>
      if (v <? n) && negb (Z.eqb c 0) && after_previous previous v && fits_i64 c then
        match run_split_rows n (Some v) rest with
        | Some rows => Some ((v,c)::rows)
        | None => None
        end
      else None
  end.
Theorem run_split_rows_refines : forall ts n previous rows,
  run_split_rows n previous ts = Some rows ->
  rows = ts /\ ordered_from previous ts = true /\
  forallb (fun vc => (fst vc <? n) && negb (Z.eqb (snd vc) 0)) ts = true /\
  forallb (fun vc => fits_i64 (snd vc)) ts = true.
Proof.
  induction ts as [|[v c] ts IH]; intros n previous rows E; cbn [run_split_rows] in E.
  - inversion E; subst rows. repeat split; reflexivity.
  - destruct ((v <? n) && negb (Z.eqb c 0) && after_previous previous v && fits_i64 c) eqn:B;
      [|discriminate E].
    repeat rewrite andb_true_iff in B. destruct B as [[[N C] P] W].
    destruct (run_split_rows n (Some v) ts) as [rest|] eqn:R; [|discriminate E].
    destruct (IH _ _ _ R) as [-> [O [F T]]]. inversion E; subst rows.
    cbn [ordered_from forallb fst snd]. rewrite P,O,N,C,F,W,T. repeat split; reflexivity.
Qed.

Definition run_split_form (sys : system) (ts : list (nat * Z)) (k : Z) : option constraint :=
  if fits_i64 k then
    match run_split_rows (nvars sys) None ts with
    | Some rows => Some {| terms := rows; constant := k |}
    | None => None
    end
  else None.
Theorem run_split_form_refines : forall sys ts k form,
  run_split_form sys ts k = Some form ->
  form = {| terms := ts; constant := k |} /\
  increasing_vars ts (nvars sys) = true /\ fits_i64 k = true /\
  forallb (fun vc => fits_i64 (snd vc)) ts = true.
Proof.
  intros sys ts k form E. unfold run_split_form in E.
  destruct (fits_i64 k) eqn:K; [|discriminate E].
  destruct (run_split_rows (nvars sys) None ts) as [rows|] eqn:R; [|discriminate E].
  destruct (run_split_rows_refines _ _ _ _ R) as [-> [O [F W]]].
  inversion E; subst form. repeat split; try assumption.
  unfold increasing_vars. now rewrite (ordered_from_increasing _ _ O),F.
Qed.

(* Native budget check, increment, then depth guard. A model size bound also
   prevents an unrepresentable size_t counter. Success is the same as the
   existing entry relation even though failure post-states are not retained. *)
Definition run_certificate_entry (limits : certificate_limits) depth s : option certificate_state :=
  if certificate_nodes s <? certificate_max_nodes limits then
    if certificate_nodes s <? certificate_size_max limits then
      let entered := {| certificate_active := certificate_active s;
                        certificate_nodes := S (certificate_nodes s) |} in
      if depth <=? certificate_max_depth limits then Some entered else None
    else None
  else None.
Theorem run_entry_exact : forall limits depth s,
  run_certificate_entry limits depth s = certificate_enter limits depth s.
Proof.
  intros. unfold run_certificate_entry, certificate_enter.
  destruct (certificate_nodes s <? certificate_max_nodes limits),
    (certificate_nodes s <? certificate_size_max limits),
    (depth <=? certificate_max_depth limits); reflexivity.
Qed.
