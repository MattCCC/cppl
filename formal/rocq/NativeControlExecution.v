(* Successful-execution projection of check_under's control flow. This is a
   verification-only evaluator. It does not replace the production checker or
   the existing extracted replay. Its leaves must separately be related to
   native C++ execution. In particular false is not a proof of native refusal
   or absence of undefined behavior: it only means no modeled success.
   Binder/assumption lists retain the C++ outermost-first order. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize
  FloatFacts IntFacts NativeRuleControl CheckedSubstitution KernelFuel NativeArithmeticCertificate.
From CppL Require Import EvidenceArguments.
Import ListNotations.
Local Open Scope nat_scope.

Definition success_then {A} (x : option A) (f : A -> bool) : bool :=
  match x with Some a => f a | None => false end.
Lemma success_then_true : forall A (x : option A) f,
  success_then x f = true -> exists a, x = Some a /\ f a = true.
Proof. intros A [a|] f E; [exists a; auto|discriminate]. Qed.

Section ControlExecution.
Variable sig : nat -> option (list ty * ty).
Variable normal : term -> option term.
Variable arith_accept : list ty -> list prop -> prop -> certificate -> bool.
Variable max_index max_facts : nat.

Fixpoint execute_facts (rec : prop -> evid certificate -> bool) G
  (fs : list (prop * evid certificate)) : bool :=
  match fs with
  | [] => true
  | (P,e)::rest => valid sig G P && is_eq P && rec P e && execute_facts rec G rest
  end.
Lemma execute_facts_refines : forall rec G H fs,
  (forall P e, rec P e = true -> native_rule_accept sig normal arith_accept max_index G H P e) ->
  execute_facts rec G fs = true -> native_fact_accept sig normal arith_accept max_index G H fs.
Proof.
  intros rec G H fs R. induction fs as [|[P e] fs IH]; intros E; simpl in E.
  - constructor.
  - repeat rewrite andb_true_iff in E. destruct E as [[[V Q] C] F].
    constructor; [exact V|exact Q|now apply R|now apply IH].
Qed.

Fixpoint execute_under (fuel : nat) (locals : list ty) (assumptions : list (prop*nat))
  (P : prop) (e : evid certificate) {struct fuel} : bool :=
  match fuel with
  | O => false
  | S k =>
    let G := rev locals in
    let H := rev assumptions in
    let rec := execute_under k locals assumptions in
    match e with
    | ERefl => match P with PEq _ a b =>
        success_then (normal a) (fun x => success_then (normal b) (term_eqb x))
        | _ => false end
    | EAllI T e1 => match P with PAll T' Q => ty_eqb T T' && execute_under k (locals++[T']) assumptions Q e1
        | _ => false end
    | EAllE Q e1 t => match Q with PAll T B =>
        valid sig G Q && rec Q e1 && teq (type_of sig G t) T &&
        success_then (checked_pinst max_index t 0 B) (fun R => prop_eqb R P)
        | _ => false end
    | EHyp i => success_then (nth_error H i) (fun an =>
        (snd an <=? length locals) && (length locals-snd an <? max_index) &&
        success_then (checked_pshift max_index (length locals-snd an) 0 (fst an)) (fun R => prop_eqb R P))
    | EImpI A e1 => match P with PImp A' B => prop_eqb A A' &&
        execute_under k locals (assumptions++[(A',length locals)]) B e1 | _ => false end
    | EImpE Q e1 e2 => match Q with PImp A B =>
        valid sig G Q && rec Q e1 && rec A e2 && prop_eqb B P | _ => false end
    | EEqE T a b M e1 e2 => valid sig G (PEq T a b) && rec (PEq T a b) e1 && valid sig (T::G) M &&
        success_then (checked_pinst max_index b 0 M) (fun R => rec R e2) &&
        success_then (checked_pinst max_index a 0 M) (fun R => prop_eqb R P)
    | ECond T c t f M e1 e2 => match T with TInt w s =>
        let selected := Prim OSelect w s [c;t;f] in
        teq (type_of sig G selected) T && valid sig (T::G) M &&
        success_then (checked_pinst max_index selected 0 M) (fun R => prop_eqb R P) &&
        success_then (checked_pinst max_index t 0 M) (fun R => rec (PImp (pred c true) R) e1) &&
        success_then (checked_pinst max_index f 0 M) (fun R => rec (PImp (pred c false) R) e2)
        | _ => false end
    | ELin fs cert => is_eq_or_false P && (length fs <=? max_facts) && execute_facts rec G fs &&
        arith_accept G (map fst fs) P cert
    | EAndI e1 e2 => match P with PAnd A B => rec A e1 && rec B e2 | _ => false end
    | EAndE Q e1 side => match Q with PAnd A B => valid sig G Q && rec Q e1 &&
        prop_eqb (if side then B else A) P | _ => false end
    | EOrI e1 side => match P with POr A B => rec (if side then B else A) e1 | _ => false end
    | EOrE Q e0 e1 e2 => match Q with POr A B =>
        valid sig G Q && rec Q e0 && rec (PImp A P) e1 && rec (PImp B P) e2 | _ => false end
    | EFalseE e1 => rec PFalse e1
    | EInd T e1 e2 => match P with PAll T' Q =>
        match checked_motive max_index T' Q with
        | Some B => ty_eqb T T' &&
            success_then (checked_motive_base max_index T' B) (fun R => rec R e1) &&
            success_then (checked_motive_step max_index T' B) (fun R => rec R e2)
        | None => false end
        | _ => false end
    | EExI T t B e1 => valid sig G (PEx T B) && prop_eqb (PEx T B) P && teq (type_of sig G t) T &&
        success_then (checked_pinst max_index t 0 B) (fun R => rec R e1)
    | EExE Q e1 e2 => match Q with PEx T B => valid sig G Q && rec Q e1 &&
        success_then (checked_pshift max_index 1 0 P) (fun R => rec (PAll T (PImp B R)) e2)
        | _ => false end
    | EFloat row ts => success_then (float_row row ts) (fun R => prop_eqb R P)
    | EInt row ts => success_then (int_row row ts) (fun R => prop_eqb R P)
    end
  end.

(* Extract all true guards and successful option-valued results, without
   admitting a recursive success by assumption. *)
Local Ltac expose_success :=
  repeat match goal with
  | E : (_ && _)%bool = true |- _ => apply andb_true_iff in E as [? ?]
  | E : success_then _ _ = true |- _ =>
      apply success_then_true in E as [? [? ?]]; cbn beta in *
  end.

Theorem execute_under_refines : forall fuel locals assumptions P e,
  execute_under fuel locals assumptions P e = true ->
  native_rule_accept sig normal arith_accept max_index (rev locals) (rev assumptions) P e.
Proof.
  induction fuel as [|fuel IH]; intros L H P e E; [discriminate|].
  destruct e as [|T e1|Q e1 t|i|A e1|Q e1 e2|T a b M e1 e2|T c t f M e1 e2|fs cert|
                 e1 e2|Q e1 side|e1 side|Q e0 e1 e2|e1|T e1 e2|T t B e1|Q e1 e2|row ts|row ts];
    cbn [execute_under] in E.
  - destruct P; try discriminate E. expose_success. eapply NRRefl; eauto.
  - destruct P; try discriminate E. expose_success. eapply NRAllI; [eassumption|].
    match goal with X : execute_under fuel (L++[?T']) H ?Q e1 = true |- _ =>
      pose proof (IH _ _ _ _ X) as R; rewrite rev_app_distr in R; exact R end.
  - destruct Q; try discriminate E. expose_success. eapply NRAllE; eauto.
  - destruct (nth_error (rev H) i) as [[A n]|] eqn:N; cbn [success_then fst snd] in E; [|discriminate].
    expose_success. eapply NRHyp; [exact N| | |eassumption].
    + rewrite length_rev. apply Nat.leb_le. assumption.
    + rewrite length_rev. eassumption.
  - destruct P; try discriminate E. expose_success. eapply NRImpI; [eassumption|].
    match goal with X : execute_under fuel L (H++[(?A',length L)]) ?B e1 = true |- _ =>
      pose proof (IH _ _ _ _ X) as R; rewrite rev_app_distr in R; cbn [rev app] in R; rewrite length_rev; exact R end.
  - destruct Q; try discriminate E. expose_success. eapply NRImpE; eauto.
  - expose_success. eapply NREqE; eauto.
  - destruct T; try discriminate E. expose_success. eapply NRCond; eauto.
  - expose_success. eapply NRLin; [eassumption| |eassumption].
    eapply execute_facts_refines; [exact (IH L H)|eassumption].
  - destruct P; try discriminate E. expose_success. eapply NRAndI; eauto.
  - destruct Q; try discriminate E. expose_success. eapply NRAndE; eauto.
  - destruct P; try discriminate E. eapply NROrI; eauto.
  - destruct Q; try discriminate E. expose_success. eapply NROrE; eauto.
  - eapply NRFalseE; eauto.
  - destruct P as [U a b|U Q|U Q|A B|A B|A B|]; try discriminate E.
    destruct (checked_motive max_index U Q) as [B|] eqn:Motive; [|discriminate E].
    apply checked_motive_cases in Motive as [[w [-> [_ ->]]]|[-> Motive]];
      cbn [checked_motive_base checked_motive_step] in E; expose_success.
    + eapply NRInd; eauto.
    + eapply NRNat; eauto.
  - expose_success. eapply NRExI; eauto.
  - destruct Q; try discriminate E. expose_success. eapply NRExE; eauto.
  - expose_success. eapply NRFloat; eauto.
  - expose_success. eapply NRInt; eauto.
Qed.

Definition execute_public fuel P e := valid sig [] P && execute_under fuel [] [] P e.
Theorem execute_public_refines_with_normal : forall (spec : term -> term) decide fuel P e,
  (forall t r, normal t = Some r -> spec t = r) ->
  (forall G Fs Q k, arith_accept G Fs Q k = true -> decide G Fs Q k = true) ->
  execute_public fuel P e = true -> check sig spec certificate decide P e = true.
Proof.
  intros spec decide fuel P e N D E. unfold execute_public in E.
  apply andb_true_iff in E as [V R]. unfold check. rewrite V. cbn [andb].
  eapply native_rule_refines_with_normal; [exact N|exact D|].
  exact (execute_under_refines fuel [] [] P e R).
Qed.

Theorem execute_public_refines_to : forall decide fuel P e,
  (forall G Fs Q k, arith_accept G Fs Q k = true -> decide G Fs Q k = true) ->
  execute_public fuel P e = true -> check sig (total_normal normal) certificate decide P e = true.
Proof.
  intros decide fuel P e D E. unfold execute_public in E. apply andb_true_iff in E as [V R].
  unfold check. rewrite V. cbn [andb]. eapply native_rule_refines_to; [exact D|].
  exact (execute_under_refines fuel [] [] P e R).
Qed.
End ControlExecution.

(* Universal theorem about the successful-execution evaluator instantiated
   with the existing formal core. This endpoint does not assert that the
   native C++ execution has the evaluator's verdict. That requires the
   missing source refinement for all leaf and control operations. *)
Definition execute_kernel_model (C : context) n l m facts fuel P e :=
  execute_public (c_sig C) (fun t => Some (norm (c_sig C) (c_body C) n t))
    (lin_ok_at l native_check_certificate (c_sig C) (c_body C)) m facts fuel P e.
Theorem execute_kernel_model_refines : forall C n l m facts fuel P e,
  execute_kernel_model C n l m facts fuel P e = true ->
  kernel_check_at C n l check_certificate P e = true.
Proof.
  intros C n l m facts fuel P e E. unfold execute_kernel_model in E. unfold kernel_check_at.
  eapply execute_public_refines_with_normal; [| |exact E].
  - intros t r H. now inversion H.
  - intros G Fs Q k R. eapply native_linear_refines_at; exact R.
Qed.
Theorem execute_kernel_model_sound : forall (C : context) (M : model C) n l m facts fuel P e,
  execute_kernel_model C n l m facts fuel P e = true -> holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M n l m facts fuel P e E. apply execute_kernel_model_refines in E.
  eapply kernel_check_at_sound; [exact check_certificate_sound|exact E].
Qed.
Corollary execute_kernel_model_never_false : forall (C : context) (M : model C) n l m facts fuel e,
  execute_kernel_model C n l m facts fuel PFalse e = false.
Proof.
  intros C M n l m facts fuel e. destruct (execute_kernel_model C n l m facts fuel PFalse e) eqn:E; [|reflexivity].
  exfalso. exact (execute_kernel_model_sound C M n l m facts fuel PFalse e E).
Qed.
