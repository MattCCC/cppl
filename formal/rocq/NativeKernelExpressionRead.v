(* Decode exactly the two fields consumed by Builder::subtract.
   Reject a negative key before converting it to a natural number.
   Width bounds on the data come from the separate byte observation. *)
From Stdlib Require Import List Bool ZArith Lia.
From CppL Require Import NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeKernelObjects NativeKernelEncoding NativeKernelLinearState
  NativeKernelCallerLifetime.
Import ListNotations.

Fixpoint read_terms (rs : list (value * value)) : option (list (nat * Z)) :=
  match rs with
  | [] => Some []
  | (VInt (KU 32) k, VInt (KI 128) z) :: tail =>
      if (k <? 0)%Z then None else option_map (cons (Z.to_nat k,z)) (read_terms tail)
  | _ => None
  end.

Lemma read_terms_complete : forall D, read_terms (enc_terms D) = Some D.
Proof.
  induction D as [|[i z] D IH]; [reflexivity|].
  change ((if (Z.of_nat i <? 0)%Z then None else
    option_map (cons (Z.to_nat (Z.of_nat i),z)) (read_terms (enc_terms D))) = Some ((i,z)::D)).
  now rewrite (proj2 (Z.ltb_ge _ _) (Nat2Z.is_nonneg i)), Nat2Z.id, IH.
Qed.

Lemma read_terms_sound : forall rs D, read_terms rs = Some D -> rs = enc_terms D.
Proof.
  induction rs as [|[a b] rs IH]; intros D Result; [now injection Result as <-|].
  cbn [read_terms] in Result.
  repeat match type of Result with
  | context [match ?v with _ => _ end] => destruct v eqn:?; try discriminate Result
  end.
  unfold option_map in Result. destruct (read_terms rs) as [tail|] eqn:Read; [|discriminate].
  injection Result as <-. cbn [enc_terms map fst snd].
  rewrite Z2Nat.id by (apply Z.ltb_ge; assumption).
  f_equal. apply IH. reflexivity.
Qed.

Definition read_expression v :=
  match v with
  | VObj c [(f, VMap None (RInt (KU 32)) (RInt (KI 128)) rs);
            (g, VInt (KI 128) z)] =>
      if Pos.eqb c C_Expression && Pos.eqb f F_terms && Pos.eqb g F_constant
      then option_map (fun r => (r,z)) (read_terms rs) else None
  | _ => None
  end.

Lemma read_expression_complete : forall D y, read_expression (enc_expression D y) = Some (D,y).
Proof.
  intros. change (option_map (fun r => (r,y)) (read_terms (enc_terms D)) = Some (D,y)).
  now rewrite read_terms_complete.
Qed.

Theorem read_expression_exact : forall v D y,
  read_expression v = Some (D,y) <-> v = enc_expression D y.
Proof.
  intros v D y. split; [|intros ->; apply read_expression_complete].
  unfold read_expression. intros Result.
  repeat match type of Result with
  | context [match ?v with _ => _ end] => destruct v eqn:?; try discriminate Result
  end.
  match goal with H : (_ && _)%bool = true |- _ =>
    rewrite !andb_true_iff, !Pos.eqb_eq in H; destruct H as [[-> ->] ->] end.
  unfold option_map in Result. destruct (read_terms _) eqn:Rows; [|discriminate].
  injection Result as -> ->. apply read_terms_sound in Rows. now rewrite Rows.
Qed.

Definition inspect_expression M r :=
  match r with
  | RVal v => read_expression v
  | RLoc p => match fetch M p with Some v => read_expression v | None => None end
  | RMove _ => None
  end.

Theorem inspect_expression_exact : forall M r D y,
  inspect_expression M r = Some (D,y) <-> gives M r (enc_expression D y).
Proof.
  intros M [v|p|p] D y; cbn [inspect_expression gives].
  - apply read_expression_exact.
  - destruct (fetch M p) as [v|]; [rewrite read_expression_exact; split; congruence|split; discriminate].
  - split; [discriminate|contradiction].
Qed.

Lemma expired_expression : forall s p, expired s p ->
  inspect_expression (memory s) (RLoc p) = None.
Proof. intros s p Old. cbn [inspect_expression]. now rewrite (proj1 (expired_unreadable _ _ Old)). Qed.

Example negative_index : forall z tail,
  read_terms ((VInt (KU 32) (-1), V_wide z) :: tail) = None.
Proof. reflexivity. Qed.

Example reversed_fields : forall D y,
  read_expression (VObj C_Expression
    [(F_constant,V_wide y); (F_terms,VMap None (RInt (KU 32)) (RInt (KI 128)) (enc_terms D))]) = None.
Proof. reflexivity. Qed.
