(* The checking procedure of ghost steps (docs/SPEC.md MEM-018, MEM-062;
   resource/src/check_steps.cpp Steps::apply, check_joins.cpp
   revised_contents), and its soundness: what it accepts is a derivation of
   ResourceJudgment.ghost_rule, so ResourceGhostSound and ResourceContents
   apply to it.

   The procedure takes the function's contents table and the types of its
   logical variables (fn_logical): a Revise to a named version owes the two
   naming variables equal, at the type of the variable naming the version
   revised to (revised_contents). Checks of the C++ that only keep versions
   apart (a join's version not established and not held, a JoinPermission of
   one version) are not needed for soundness and are not made here:
   ResourceCheckScope.step_tests makes them, which
   ResourceCheckProgram.check_program asks of every step. *)

From Stdlib Require Import ZArith List Bool Lia Permutation String.
Import ListNotations.
From CppL Require Import Syntax Semantics Resource ResourceTerms ResourceValid ResourceStep ResourceRename
  ResourceJudgment ResourceCheck ResourceCheckState.

Local Open Scope nat_scope.

Definition check_ghost (tbl : list (version * lvar)) (tys : list ty) (R : rstate) (s : ghost)
    : option (list (option prop) * rstate) :=
  match s with
  (* apply(const SplitRange&) *)
  | GSplitRange k m =>
      match nth_error (rs_chunks R) k with
      | Some c =>
          Some ([owe_at_most (fp_lo (ch_fp c)) m; owe_at_most m (fp_hi (ch_fp c))],
                with_chunks R (remove_at k (rs_chunks R) ++
                               [with_bounds c (fp_lo (ch_fp c)) m (ch_version c);
                                with_bounds c m (fp_hi (ch_fp c)) (ch_version c)]))
      | None => None
      end
  (* apply(const JoinRange&): the version the two share, or the step's,
     which no variable names (join_version). *)
  | GJoinRange i j v =>
      match nth_error (rs_chunks R) i, nth_error (rs_chunks R) j with
      | Some c1, Some c2 =>
          if negb (Nat.eqb i j) && Nat.eqb (fp_region (ch_fp c1)) (fp_region (ch_fp c2)) &&
             Nat.eqb (fp_gen (ch_fp c1)) (fp_gen (ch_fp c2)) && term_eqb (fp_hi (ch_fp c1)) (fp_lo (ch_fp c2)) &&
             frac_eqb (ch_perm c1) (ch_perm c2) && ostate_eqb (ch_state c1) (ch_state c2)
          then
            if Nat.eqb (ch_version c1) (ch_version c2)
            then Some ([], with_chunks R (erase_two i j (rs_chunks R) ++
                                          [with_bounds c1 (fp_lo (ch_fp c1)) (fp_hi (ch_fp c2)) (ch_version c1)]))
            else if is_none (contents_of tbl v)
            then Some ([], with_chunks R (erase_two i j (rs_chunks R) ++
                                          [with_bounds c1 (fp_lo (ch_fp c1)) (fp_hi (ch_fp c2)) v]))
            else None
          else None
      | _, _ => None
      end
  (* apply(const SplitPermission&) *)
  | GSplitPerm k =>
      match nth_error (rs_chunks R) k with
      | Some c =>
          match frac_half (ch_perm c) with
          | Some h => Some ([], with_chunks R (remove_at k (rs_chunks R) ++ [with_perm c h; with_perm c h]))
          | None => None
          end
      | None => None
      end
  (* apply(const JoinPermission&) *)
  | GJoinPerm i j =>
      match nth_error (rs_chunks R) i, nth_error (rs_chunks R) j with
      | Some c1, Some c2 =>
          match frac_sum (ch_perm c1) (ch_perm c2) with
          | Some t =>
              if negb (Nat.eqb i j) && fp_eqb (ch_fp c1) (ch_fp c2) && ostate_eqb (ch_state c1) (ch_state c2)
              then Some ([], with_chunks R (erase_two i j (rs_chunks R) ++ [with_perm c1 t]))
              else None
          | None => None
          end
      | _, _ => None
      end
  (* apply(const Forget&): an initialized chunk forgotten, or an indeterminate
     chunk owed empty and so as well initialized (MEM-061). *)
  | GForget k =>
      match nth_error (rs_chunks R) k with
      | Some c =>
          match ch_state c with
          | Initialized => Some ([], with_chunks R (remove_at k (rs_chunks R) ++ [with_state c Indeterminate]))
          | Indeterminate =>
              Some ([owe_at_most (fp_hi (ch_fp c)) (fp_lo (ch_fp c))],
                    with_chunks R (remove_at k (rs_chunks R) ++ [with_state c Initialized]))
          | Absent => None
          end
      | None => None
      end
  (* apply(const DropChunk&), apply(const DropRelease&), apply(const DropGuarded&).
     What a stored pointer owned is never dropped (MEM-071): an authority
     marked rl_owned, or a guarded resource that holds one (holds_owned). *)
  | GDropChunk k =>
      match nth_error (rs_chunks R) k with
      | Some _ => Some ([], with_chunks R (remove_at k (rs_chunks R)))
      | None => None
      end
  | GDropRelease j =>
      match nth_error (rs_releases R) j with
      | Some t => if rl_owned t then None else Some ([], with_releases R (remove_at j (rs_releases R)))
      | None => None
      end
  | GDropGuarded j =>
      match nth_error (rs_guarded R) j with
      | Some g =>
          if existsb rl_owned (gd_releases g) then None
          else Some ([], with_guarded R (remove_at j (rs_guarded R)))
      | None => None
      end
  (* apply(const Revise&) with revised_contents. *)
  | GRevise k v =>
      match nth_error (rs_chunks R) k with
      | Some c =>
          match contents_of tbl v with
          | None => Some ([], with_chunks R (remove_at k (rs_chunks R) ++ [with_version c v]))
          | Some xj =>
              match contents_of tbl (ch_version c), nth_error tys xj with
              | Some xa, Some T =>
                  Some ([Some (PEq T (Var xj) (Var xa))],
                        with_chunks R (remove_at k (rs_chunks R) ++ [with_version c v]))
              | _, _ => None
              end
          end
      | None => None
      end
  (* The steps of a stored leaf are not steps of this judgment: they are
     checked by ResourceCheckStored.check_stored_ghost against
     ResourceStored.stored_ghost_rule and owned_ghost_rule. *)
  | GClose _ _ _ _ | GWeaken _ | GUnhold _ => None
  end.

Theorem check_ghost_sound : forall tbl tys R s ow R', check_ghost tbl tys R s = Some (ow, R') ->
  ghost_rule tbl R s ow R'.
Proof.
  intros tbl tys R s ow R' H.
  destruct s as [k m|i j v|k|i j|k|k|j|j|k v|k oc ot o|k|k]; cbn [check_ghost] in H; try discriminate H.
  - destruct (nth_error (rs_chunks R) k) as [c|] eqn:E; [|discriminate H]. injection H as <- <-.
    exact (GRSplitRange tbl R k m c E).
  - destruct (nth_error (rs_chunks R) i) as [c1|] eqn:E1; [|discriminate H].
    destruct (nth_error (rs_chunks R) j) as [c2|] eqn:E2; [|discriminate H]. cbv beta iota in H.
    destruct (negb (Nat.eqb i j) && Nat.eqb (fp_region (ch_fp c1)) (fp_region (ch_fp c2)) &&
              Nat.eqb (fp_gen (ch_fp c1)) (fp_gen (ch_fp c2)) && term_eqb (fp_hi (ch_fp c1)) (fp_lo (ch_fp c2)) &&
              frac_eqb (ch_perm c1) (ch_perm c2) && ostate_eqb (ch_state c1) (ch_state c2)) eqn:B;
      [|discriminate H].
    rewrite !andb_true_iff in B. destruct B as [[[[[B1 B2] B3] B4] B5] B6].
    apply neqb_ok in B1. apply Nat.eqb_eq in B2, B3. apply term_eqb_eq in B4. apply frac_eqb_eq in B5.
    apply ostate_eqb_eq in B6.
    destruct (Nat.eqb (ch_version c1) (ch_version c2)) eqn:V.
    + injection H as <- <-. apply Nat.eqb_eq in V.
      exact (GRJoinRange tbl R i j v c1 c2 (ch_version c1) B1 E1 E2 B2 B3 B4 B5 B6 (or_intror (conj eq_refl (eq_sym V)))).
    + destruct (is_none (contents_of tbl v)) eqn:N; [|discriminate H]. injection H as <- <-.
      exact (GRJoinRange tbl R i j v c1 c2 v B1 E1 E2 B2 B3 B4 B5 B6 (or_introl (is_none_ok _ _ N))).
  - destruct (nth_error (rs_chunks R) k) as [c|] eqn:E; [|discriminate H].
    cbv beta iota in H. destruct (frac_half (ch_perm c)) as [h|] eqn:F; [|discriminate H]. injection H as <- <-.
    exact (GRSplitPerm tbl R k c h E F).
  - destruct (nth_error (rs_chunks R) i) as [c1|] eqn:E1; [|discriminate H].
    destruct (nth_error (rs_chunks R) j) as [c2|] eqn:E2; [|discriminate H]. cbv beta iota in H.
    destruct (frac_sum (ch_perm c1) (ch_perm c2)) as [t|] eqn:F; [|discriminate H]. cbv beta iota in H.
    destruct (negb (Nat.eqb i j) && fp_eqb (ch_fp c1) (ch_fp c2) && ostate_eqb (ch_state c1) (ch_state c2)) eqn:B;
      [|discriminate H].
    injection H as <- <-. rewrite !andb_true_iff in B. destruct B as [[B1 B2] B3].
    exact (GRJoinPerm tbl R i j c1 c2 t (neqb_ok _ _ B1) E1 E2 (fp_eqb_eq _ _ B2) (ostate_eqb_eq _ _ B3) F).
  - destruct (nth_error (rs_chunks R) k) as [c|] eqn:E; [|discriminate H].
    cbv beta iota in H. destruct (ch_state c) eqn:B; cbv beta iota in H; [discriminate H| |]; injection H as <- <-.
    + exact (GRForgetEmpty tbl R k c E B).
    + exact (GRForget tbl R k c E B).
  - destruct (nth_error (rs_chunks R) k) as [c|] eqn:E; [|discriminate H]. injection H as <- <-.
    exact (GRDropChunk tbl R k c E).
  - destruct (nth_error (rs_releases R) j) as [t|] eqn:E; [|discriminate H].
    cbv beta iota in H. destruct (rl_owned t); [discriminate H|]. injection H as <- <-.
    exact (GRDropRelease tbl R j t E).
  - destruct (nth_error (rs_guarded R) j) as [g|] eqn:E; [|discriminate H].
    cbv beta iota in H. destruct (existsb rl_owned (gd_releases g)); [discriminate H|]. injection H as <- <-.
    exact (GRDropGuarded tbl R j g E).
  - destruct (nth_error (rs_chunks R) k) as [c|] eqn:E; [|discriminate H].
    cbv beta iota in H. destruct (contents_of tbl v) as [xj|] eqn:Cv.
    + destruct (contents_of tbl (ch_version c)) as [xa|] eqn:Ca; [|discriminate H].
      cbv beta iota in H. destruct (nth_error tys xj) as [T|]; [|discriminate H]. injection H as <- <-.
      apply (GRRevise tbl R k c v _ E). right. exists xj, xa, T. split; [exact Cv|]. split; [exact Ca|reflexivity].
    + injection H as <- <-. apply (GRRevise tbl R k c v _ E). left. split; [exact Cv|reflexivity].
Qed.

(* A sequence of steps, what they owe together (Steps::run). *)
Fixpoint check_ghosts (tbl : list (version * lvar)) (tys : list ty) (R : rstate) (ss : list ghost)
    : option (list (option prop) * rstate) :=
  match ss with
  | [] => Some ([], R)
  | s :: rest =>
      match check_ghost tbl tys R s with
      | Some (o, R1) =>
          match check_ghosts tbl tys R1 rest with
          | Some (os, R2) => Some (o ++ os, R2)
          | None => None
          end
      | None => None
      end
  end.

Theorem check_ghosts_sound : forall tbl tys ss R ow R', check_ghosts tbl tys R ss = Some (ow, R') ->
  ghost_rules tbl R ss ow R'.
Proof.
  intros tbl tys ss. induction ss as [|s rest IH]; intros R ow R' H; cbn [check_ghosts] in H.
  - injection H as <- <-. apply GRNil.
  - destruct (check_ghost tbl tys R s) as [[o R1]|] eqn:E; [|discriminate H].
    destruct (check_ghosts tbl tys R1 rest) as [[os R2]|] eqn:E2; [|discriminate H]. injection H as <- <-.
    exact (GRCons tbl R s rest o os R1 R2 (check_ghost_sound _ _ _ _ _ _ E) (IH R1 os R2 E2)).
Qed.
