(* Evidence objects of the kernel and the evidence of the model they stand for.

   An object of the class ProofTerm is any tree of native_evid: its types,
   terms and propositions may be malformed. evid_of_native says which evidence
   of Checker.v it stands for, if any; native_of_evid is the object of a piece
   of evidence of the model, and decoding it gives that evidence back. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Certificate Checker EvidenceArguments CheckedSubstitution NativeTypeAdmission
  NativeCxxValue NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic.
Import ListNotations.
Local Open Scope nat_scope.

(* Induction that reaches into the facts of linear arithmetic. *)
Section NativeEvidInd.
  Variable Q : native_evid -> Prop.
  Hypothesis HRefl : Q NERefl.
  Hypothesis HAllI : forall T e, Q e -> Q (NEAllI T e).
  Hypothesis HAllE : forall P e t, Q e -> Q (NEAllE P e t).
  Hypothesis HHyp : forall k, Q (NEHyp k).
  Hypothesis HImpI : forall P e, Q e -> Q (NEImpI P e).
  Hypothesis HImpE : forall P e1 e2, Q e1 -> Q e2 -> Q (NEImpE P e1 e2).
  Hypothesis HEqE : forall T a b C e1 e2, Q e1 -> Q e2 -> Q (NEEqE T a b C e1 e2).
  Hypothesis HCond : forall T c t f M e1 e2, Q e1 -> Q e2 -> Q (NECond T c t f M e1 e2).
  Hypothesis HLin : forall fs k, Forall (fun f => Q (snd f)) fs -> Q (NELin fs k).
  Hypothesis HAndI : forall e1 e2, Q e1 -> Q e2 -> Q (NEAndI e1 e2).
  Hypothesis HAndE : forall P e r, Q e -> Q (NEAndE P e r).
  Hypothesis HOrI : forall e r, Q e -> Q (NEOrI e r).
  Hypothesis HOrE : forall P e e1 e2, Q e -> Q e1 -> Q e2 -> Q (NEOrE P e e1 e2).
  Hypothesis HFalseE : forall e, Q e -> Q (NEFalseE e).
  Hypothesis HInd : forall T e1 e2, Q e1 -> Q e2 -> Q (NEInd T e1 e2).
  Hypothesis HExI : forall T t P e, Q e -> Q (NEExI T t P e).
  Hypothesis HExE : forall P e1 e2, Q e1 -> Q e2 -> Q (NEExE P e1 e2).
  Hypothesis HFloat : forall k ts, Q (NEFloat k ts).
  Hypothesis HInt : forall k ts, Q (NEInt k ts).
  Fixpoint native_evid_ind' (e : native_evid) : Q e :=
    match e with
    | NERefl => HRefl
    | NEAllI T e => HAllI T e (native_evid_ind' e)
    | NEAllE P e t => HAllE P e t (native_evid_ind' e)
    | NEHyp k => HHyp k
    | NEImpI P e => HImpI P e (native_evid_ind' e)
    | NEImpE P e1 e2 => HImpE P e1 e2 (native_evid_ind' e1) (native_evid_ind' e2)
    | NEEqE T a b C e1 e2 => HEqE T a b C e1 e2 (native_evid_ind' e1) (native_evid_ind' e2)
    | NECond T c t f M e1 e2 => HCond T c t f M e1 e2 (native_evid_ind' e1) (native_evid_ind' e2)
    | NELin fs k =>
        HLin fs k
          ((fix go (l : list (native_prop * native_evid)) : Forall (fun f => Q (snd f)) l :=
              match l with
              | [] => @Forall_nil _ (fun f => Q (snd f))
              | x :: xs => @Forall_cons _ (fun f => Q (snd f)) x xs (native_evid_ind' (snd x)) (go xs)
              end) fs)
    | NEAndI e1 e2 => HAndI e1 e2 (native_evid_ind' e1) (native_evid_ind' e2)
    | NEAndE P e r => HAndE P e r (native_evid_ind' e)
    | NEOrI e r => HOrI e r (native_evid_ind' e)
    | NEOrE P e e1 e2 => HOrE P e e1 e2 (native_evid_ind' e) (native_evid_ind' e1) (native_evid_ind' e2)
    | NEFalseE e => HFalseE e (native_evid_ind' e)
    | NEInd T e1 e2 => HInd T e1 e2 (native_evid_ind' e1) (native_evid_ind' e2)
    | NEExI T t P e => HExI T t P e (native_evid_ind' e)
    | NEExE P e1 e2 => HExE P e1 e2 (native_evid_ind' e1) (native_evid_ind' e2)
    | NEFloat k ts => HFloat k ts
    | NEInt k ts => HInt k ts
    end.
End NativeEvidInd.

(* The evidence an object stands for. *)
Fixpoint evid_of_native (e : native_evid) : option (evid certificate) :=
  match e with
  | NERefl => Some ERefl
  | NEAllI T a => match type_of_native T, evid_of_native a with Some T, Some a => Some (EAllI T a) | _, _ => None end
  | NEAllE P a t =>
      match prop_of_native P, evid_of_native a, term_of_native t with
      | Some P, Some a, Some t => Some (EAllE P a t) | _, _, _ => None end
  | NEHyp k => Some (EHyp k)
  | NEImpI P a => match prop_of_native P, evid_of_native a with Some P, Some a => Some (EImpI P a) | _, _ => None end
  | NEImpE P a b =>
      match prop_of_native P, evid_of_native a, evid_of_native b with
      | Some P, Some a, Some b => Some (EImpE P a b) | _, _, _ => None end
  | NEEqE T x y C a b =>
      match type_of_native T, term_of_native x, term_of_native y, prop_of_native C, evid_of_native a, evid_of_native b with
      | Some T, Some x, Some y, Some C, Some a, Some b => Some (EEqE T x y C a b) | _, _, _, _, _, _ => None end
  | NECond T c t f M a b =>
      match type_of_native T, term_of_native c, term_of_native t, term_of_native f, prop_of_native M,
            evid_of_native a, evid_of_native b with
      | Some T, Some c, Some t, Some f, Some M, Some a, Some b => Some (ECond T c t f M a b)
      | _, _, _, _, _, _, _ => None end
  | NELin fs k =>
      let fix facts (fs : list (native_prop * native_evid)) : option (list (prop * evid certificate)) :=
        match fs with
        | [] => Some []
        | (P, a) :: fs =>
            match prop_of_native P, evid_of_native a, facts fs with
            | Some P, Some a, Some fs => Some ((P, a) :: fs) | _, _, _ => None end
        end in
      option_map (fun fs => ELin fs k) (facts fs)
  | NEAndI a b => match evid_of_native a, evid_of_native b with Some a, Some b => Some (EAndI a b) | _, _ => None end
  | NEAndE P a r => match prop_of_native P, evid_of_native a with Some P, Some a => Some (EAndE P a r) | _, _ => None end
  | NEOrI a r => option_map (fun a => EOrI a r) (evid_of_native a)
  | NEOrE P a b c =>
      match prop_of_native P, evid_of_native a, evid_of_native b, evid_of_native c with
      | Some P, Some a, Some b, Some c => Some (EOrE P a b c) | _, _, _, _ => None end
  | NEFalseE a => option_map EFalseE (evid_of_native a)
  | NEInd T a b =>
      match type_of_native T, evid_of_native a, evid_of_native b with
      | Some T, Some a, Some b => Some (EInd T a b) | _, _, _ => None end
  | NEExI T t P a =>
      match type_of_native T, term_of_native t, prop_of_native P, evid_of_native a with
      | Some T, Some t, Some P, Some a => Some (EExI T t P a) | _, _, _, _ => None end
  | NEExE P a b =>
      match prop_of_native P, evid_of_native a, evid_of_native b with
      | Some P, Some a, Some b => Some (EExE P a b) | _, _, _ => None end
  | NEFloat k ts => option_map (EFloat k) (collect (map type_of_native ts))
  | NEInt k ts => option_map (EInt k) (collect (map type_of_native ts))
  end.

(* The object of a piece of evidence of the model. *)
Fixpoint native_of_evid (e : evid certificate) : native_evid :=
  match e with
  | ERefl => NERefl
  | EAllI T a => NEAllI (encode_native_type T) (native_of_evid a)
  | EAllE P a t => NEAllE (native_of_prop P) (native_of_evid a) (native_of_term t)
  | EHyp k => NEHyp k
  | EImpI P a => NEImpI (native_of_prop P) (native_of_evid a)
  | EImpE P a b => NEImpE (native_of_prop P) (native_of_evid a) (native_of_evid b)
  | EEqE T x y C a b =>
      NEEqE (encode_native_type T) (native_of_term x) (native_of_term y) (native_of_prop C) (native_of_evid a) (native_of_evid b)
  | ECond T c t f M a b =>
      NECond (encode_native_type T) (native_of_term c) (native_of_term t) (native_of_term f) (native_of_prop M)
        (native_of_evid a) (native_of_evid b)
  | ELin fs k => NELin (map (fun f => (native_of_prop (fst f), native_of_evid (snd f))) fs) k
  | EAndI a b => NEAndI (native_of_evid a) (native_of_evid b)
  | EAndE P a r => NEAndE (native_of_prop P) (native_of_evid a) r
  | EOrI a r => NEOrI (native_of_evid a) r
  | EOrE P a b c => NEOrE (native_of_prop P) (native_of_evid a) (native_of_evid b) (native_of_evid c)
  | EFalseE a => NEFalseE (native_of_evid a)
  | EInd T a b => NEInd (encode_native_type T) (native_of_evid a) (native_of_evid b)
  | EExI T t P a => NEExI (encode_native_type T) (native_of_term t) (native_of_prop P) (native_of_evid a)
  | EExE P a b => NEExE (native_of_prop P) (native_of_evid a) (native_of_evid b)
  | EFloat k ts => NEFloat k (map encode_native_type ts)
  | EInt k ts => NEInt k (map encode_native_type ts)
  end.
Definition enc_of_evid (e : evid certificate) : value := enc_evid (native_of_evid e).

Theorem evid_of_encoded : forall e, evid_of_native (native_of_evid e) = Some e.
Proof.
  apply evid_ind'; intros; cbn [native_of_evid evid_of_native];
    rewrite ?type_of_encoded, ?term_of_encoded, ?prop_of_encoded;
    repeat match goal with H : evid_of_native _ = Some _ |- _ => rewrite H; clear H end; try reflexivity.
  - match goal with H : Forall _ _ |- _ => induction H as [|[P a] fs Ha _ IH] end; [reflexivity|].
    cbn [map fst snd] in *. rewrite prop_of_encoded, Ha. cbn [option_map] in IH |- *.
    match type of IH with option_map _ ?X = _ => destruct X as [fs'|] end; [|discriminate]. injection IH as ->. reflexivity.
  - rewrite (collect_identity _ _ type_of_native encode_native_type) by (rewrite Forall_forall; intros; apply type_of_encoded).
    reflexivity.
  - rewrite (collect_identity _ _ type_of_native encode_native_type) by (rewrite Forall_forall; intros; apply type_of_encoded).
    reflexivity.
Qed.

(* Decoding loses nothing: an object that stands for evidence is that
   evidence's object. *)
Theorem encoded_evid : forall x e, evid_of_native x = Some e -> native_of_evid e = x.
Proof.
  induction x as [ | T a IH | P a t IH | k | P a IH | P a b IHa IHb | T x y C a b IHa IHb | T c t f M a b IHa IHb
                 | fs k IH | a b IHa IHb | P a r IH | a r IH | P a b c IHa IHb IHc | a IH | T a b IHa IHb
                 | T t P a IH | P a b IHa IHb | k ts | k ts] using native_evid_ind';
    intros e E; cbn [evid_of_native] in E.
  - injection E as <-. reflexivity.
  - destruct (type_of_native T) eqn:D1; [|discriminate]. destruct (evid_of_native a) eqn:D2; [|discriminate].
    injection E as <-. cbn [native_of_evid]. rewrite (encoded_type _ _ D1), (IH _ eq_refl). reflexivity.
  - destruct (prop_of_native P) eqn:D1; [|discriminate]. destruct (evid_of_native a) eqn:D2; [|discriminate].
    destruct (term_of_native t) eqn:D3; [|discriminate]. injection E as <-. cbn [native_of_evid].
    rewrite (encoded_prop _ _ D1), (IH _ eq_refl), (encoded_term _ _ D3). reflexivity.
  - injection E as <-. reflexivity.
  - destruct (prop_of_native P) eqn:D1; [|discriminate]. destruct (evid_of_native a) eqn:D2; [|discriminate].
    injection E as <-. cbn [native_of_evid]. rewrite (encoded_prop _ _ D1), (IH _ eq_refl). reflexivity.
  - destruct (prop_of_native P) eqn:D1; [|discriminate]. destruct (evid_of_native a) eqn:D2; [|discriminate].
    destruct (evid_of_native b) eqn:D3; [|discriminate]. injection E as <-. cbn [native_of_evid].
    rewrite (encoded_prop _ _ D1), (IHa _ eq_refl), (IHb _ eq_refl). reflexivity.
  - destruct (type_of_native T) eqn:D1; [|discriminate]. destruct (term_of_native x) eqn:D2; [|discriminate].
    destruct (term_of_native y) eqn:D3; [|discriminate]. destruct (prop_of_native C) eqn:D4; [|discriminate].
    destruct (evid_of_native a) eqn:D5; [|discriminate]. destruct (evid_of_native b) eqn:D6; [|discriminate].
    injection E as <-. cbn [native_of_evid].
    rewrite (encoded_type _ _ D1), (encoded_term _ _ D2), (encoded_term _ _ D3), (encoded_prop _ _ D4), (IHa _ eq_refl),
      (IHb _ eq_refl). reflexivity.
  - destruct (type_of_native T) eqn:D1; [|discriminate]. destruct (term_of_native c) eqn:D2; [|discriminate].
    destruct (term_of_native t) eqn:D3; [|discriminate]. destruct (term_of_native f) eqn:D4; [|discriminate].
    destruct (prop_of_native M) eqn:D5; [|discriminate].
    destruct (evid_of_native a) eqn:D6; [|discriminate]. destruct (evid_of_native b) eqn:D7; [|discriminate].
    injection E as <-. cbn [native_of_evid].
    rewrite (encoded_type _ _ D1), (encoded_term _ _ D2), (encoded_term _ _ D3), (encoded_term _ _ D4), (encoded_prop _ _ D5),
      (IHa _ eq_refl), (IHb _ eq_refl). reflexivity.
  - match type of E with option_map _ ?X = _ => destruct X as [gs|] eqn:F end; [|discriminate]. cbn [option_map] in E. injection E as <-. cbn [native_of_evid]. f_equal.
    revert gs F. induction IH as [|[P a] fs Ha _ IHfs]; intros gs F; [injection F as <-; reflexivity|].
    cbn [fst snd] in Ha. destruct (prop_of_native P) eqn:D1; [|discriminate]. destruct (evid_of_native a) eqn:D2; [|discriminate].
    match type of F with context [match ?X with Some _ => _ | None => _ end] => destruct X as [hs|] eqn:F' end; [|discriminate]. injection F as <-. cbn [map fst snd].
    rewrite (encoded_prop _ _ D1), (Ha _ eq_refl), (IHfs _ eq_refl). reflexivity.
  - destruct (evid_of_native a) eqn:D1; [|discriminate]. destruct (evid_of_native b) eqn:D2; [|discriminate].
    injection E as <-. cbn [native_of_evid]. rewrite (IHa _ eq_refl), (IHb _ eq_refl). reflexivity.
  - destruct (prop_of_native P) eqn:D1; [|discriminate]. destruct (evid_of_native a) eqn:D2; [|discriminate].
    injection E as <-. cbn [native_of_evid]. rewrite (encoded_prop _ _ D1), (IH _ eq_refl). reflexivity.
  - destruct (evid_of_native a) eqn:D1; [|discriminate]. injection E as <-. cbn [native_of_evid]. rewrite (IH _ eq_refl). reflexivity.
  - destruct (prop_of_native P) eqn:D1; [|discriminate]. destruct (evid_of_native a) eqn:D2; [|discriminate].
    destruct (evid_of_native b) eqn:D3; [|discriminate]. destruct (evid_of_native c) eqn:D4; [|discriminate].
    injection E as <-. cbn [native_of_evid].
    rewrite (encoded_prop _ _ D1), (IHa _ eq_refl), (IHb _ eq_refl), (IHc _ eq_refl). reflexivity.
  - destruct (evid_of_native a) eqn:D1; [|discriminate]. injection E as <-. cbn [native_of_evid]. rewrite (IH _ eq_refl). reflexivity.
  - destruct (type_of_native T) eqn:D1; [|discriminate]. destruct (evid_of_native a) eqn:D2; [|discriminate].
    destruct (evid_of_native b) eqn:D3; [|discriminate]. injection E as <-. cbn [native_of_evid].
    rewrite (encoded_type _ _ D1), (IHa _ eq_refl), (IHb _ eq_refl). reflexivity.
  - destruct (type_of_native T) eqn:D1; [|discriminate]. destruct (term_of_native t) eqn:D2; [|discriminate].
    destruct (prop_of_native P) eqn:D3; [|discriminate]. destruct (evid_of_native a) eqn:D4; [|discriminate].
    injection E as <-. cbn [native_of_evid].
    rewrite (encoded_type _ _ D1), (encoded_term _ _ D2), (encoded_prop _ _ D3), (IH _ eq_refl). reflexivity.
  - destruct (prop_of_native P) eqn:D1; [|discriminate]. destruct (evid_of_native a) eqn:D2; [|discriminate].
    destruct (evid_of_native b) eqn:D3; [|discriminate]. injection E as <-. cbn [native_of_evid].
    rewrite (encoded_prop _ _ D1), (IHa _ eq_refl), (IHb _ eq_refl). reflexivity.
  - destruct (collect (map type_of_native ts)) as [us|] eqn:C; [|discriminate]. injection E as <-. cbn [native_of_evid].
    f_equal. refine (collect_maps _ _ _ _ _ _ _ C). rewrite Forall_forall. intros T _. apply encoded_type.
  - destruct (collect (map type_of_native ts)) as [us|] eqn:C; [|discriminate]. injection E as <-. cbn [native_of_evid].
    f_equal. refine (collect_maps _ _ _ _ _ _ _ C). rewrite Forall_forall. intros T _. apply encoded_type.
Qed.

(* What the members of evidence of the model can hold. *)
Definition evid_fits (e : evid certificate) : Prop := fits_evid (native_of_evid e).

(* Copies. An object of the class whose types are all well formed copies
   without an exception. *)
Lemma native_evid_copies : forall e, fits_evid e -> copying (enc_evid e) = CopyOk.
Proof.
  induction e as [ | T a IH | P a t IH | k | P a IH | P a b IHa IHb | T x y C a b IHa IHb | T c t f M a b IHa IHb
                 | fs k IH | a b IHa IHb | P a r IH | a r IH | P a b c IHa IHb IHc | a IH | T a b IHa IHb
                 | T t P a IH | P a b IHa IHb | k ts | k ts] using native_evid_ind';
    intros FE; unfold enc_evid; cbn [enc_evid_node fits_evid] in *; fold enc_evid enc_prop enc_term enc_type;
    copy_with ltac:(first [ apply type_copies; tauto | apply term_copies; tauto | apply prop_copies; tauto
                          | apply IH; tauto | apply IHa; tauto | apply IHb; tauto | apply IHc; tauto
                          | apply certificate_copies | destruct r; reflexivity ]).
  - eapply copies_vector; [|exact (proj1 (proj2 FE))]. revert IH. apply Forall_impl. intros [P a] Ha [FP Fa]. cbn [fst snd] in *.
    unfold box. copy_with ltac:(first [apply prop_copies; exact FP | apply Ha; exact Fa]).
  - eapply copies_vector; [|exact (proj2 (proj2 FE))]. rewrite Forall_forall. intros T _ HT. apply type_copies, HT.
  - eapply copies_vector; [|exact (proj2 (proj2 FE))]. rewrite Forall_forall. intros T _ HT. apply type_copies, HT.
Qed.
#[export] Hint Resolve native_evid_copies : copies.

(* The measure check_under descends on: the number of nodes of the evidence. *)
Fixpoint native_evid_size (e : native_evid) : nat :=
  match e with
  | NERefl | NEHyp _ | NEFloat _ _ | NEInt _ _ => 1
  | NEAllI _ e | NEAllE _ e _ | NEImpI _ e | NEAndE _ e _ | NEOrI e _ | NEFalseE e | NEExI _ _ _ e => S (native_evid_size e)
  | NEImpE _ e1 e2 | NEEqE _ _ _ _ e1 e2 | NECond _ _ _ _ _ e1 e2 | NEAndI e1 e2 | NEInd _ e1 e2 | NEExE _ e1 e2 =>
      S (native_evid_size e1 + native_evid_size e2)
  | NEOrE _ e e1 e2 => S (native_evid_size e + native_evid_size e1 + native_evid_size e2)
  | NELin fs _ => S ((fix facts (fs : list (native_prop * native_evid)) : nat :=
                        match fs with [] => 0 | (_, f) :: fs => native_evid_size f + facts fs end) fs)
  end.
