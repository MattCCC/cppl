(* An interpretation exists, so the soundness theorem of Checker.v is not
   vacuous, and with the two procedures it takes as parameters set to ones
   that are sound by construction, every hypothesis it names is discharged.

   syntactic_consistency is therefore unconditional: the checker whose
   reflexivity compares terms as written, and which has no arithmetic step,
   accepts no evidence for False, whatever the definitions admitted. That
   checker is every rule of KERNEL.md 11 but 1 and 9 exactly; the kernel
   differs from it only in deciding reflexivity by normalization (rule 1) and
   in having rule 9, whose soundness is the M2 and M3 hypotheses of Checker.v.
   Normalize.v and Linear.v discharge those for models of the kernel's
   normalization and arithmetic (check_sound_closed).

   Audit.v prints the assumptions every theorem rests on. *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing Checker.
From CppL Require FloatOps.

(* A value of each type: 0 of an integer, +0 of a float. *)
Definition inhabitant (T : ty) : val unit :=
  match T with TFloat F => VF F (FloatOps.FZero false) | _ => VZ 0%Z end.

Definition trivial_interp (sig : nat -> option (list ty * ty)) : interp unit := {|
  i_call := fun d _ => match sig d with Some (_, R) => inhabitant R | None => VZ 0%Z end;
  i_proj := fun D i _ =>
    match D with
    | TValue _ obs => match nth_error obs i with Some T => inhabitant T | None => VZ 0%Z end
    | _ => VZ 0%Z
    end;
  i_elem := fun D _ _ => match observation_output D with Some U => inhabitant U | None => VZ 0%Z end;
  i_dom := fun _ _ => True
|}.

Lemma inhabits : forall sig T, ty_ok T = true -> dom unit (trivial_interp sig) T (inhabitant T).
Proof.
  intros sig [w s| | |F] O; simpl; auto.
  - exists 0%Z. split; [reflexivity|]. apply trange_has_zero.
  - exists (FloatOps.FZero false). split; [reflexivity|]. exact I.
Qed.

Lemma ty_ok_observation : forall id obs i T,
  ty_ok (TValue id obs) = true -> nth_error obs i = Some T -> ty_ok T = true.
Proof.
  intros id obs. simpl. induction obs as [|x xs IH]; intros i T O N; destruct i;
    simpl in N; try discriminate.
  - inversion N; subst. apply andb_true_iff in O. tauto.
  - apply andb_true_iff in O as [_ O]. eapply IH; eauto.
Qed.

Theorem syntactic_consistency :
  forall (sig : nat -> option (list ty * ty)),
  (forall d ps R, sig d = Some (ps, R) -> ty_ok R = true) ->
  forall (cert : Type) (e : evid cert),
  check sig (fun t => t) cert (fun _ _ _ _ => false) PFalse e = false.
Proof.
  intros sig sig_ok cert e.
  apply (check_consistent sig sig_ok (fun t => t) cert (fun _ _ _ _ => false) unit (trivial_interp sig)).
  - intros id obs i v T O _ N. simpl. rewrite N. apply inhabits. eapply ty_ok_observation; eauto.
  - intros D X U v x O E _ _. cbn [trivial_interp i_elem].
    rewrite (element_result_output D X U E). apply inhabits. eapply element_result_ok; eauto.
  - intros d ps R args S _. simpl. rewrite S. apply inhabits. eapply sig_ok; eauto.
  - intros. reflexivity.
  - intros G Fs P k rho E. discriminate.
Qed.

(* The same checker is sound, not only consistent: whatever it accepts holds
   in every interpretation meeting the conditions on observations and
   definitions, with no hypothesis about normalization or arithmetic. *)
Theorem syntactic_soundness :
  forall (sig : nat -> option (list ty * ty)),
  (forall d ps R, sig d = Some (ps, R) -> ty_ok R = true) ->
  forall (cert : Type) (Abs : Type) (I : interp Abs),
  (forall id obs i v T,
      ty_ok (TValue id obs) = true -> dom Abs I (TValue id obs) v ->
      nth_error obs i = Some T -> dom Abs I T (i_proj Abs I (TValue id obs) i v)) ->
  (forall D X U v x,
      ty_ok D = true -> element_result D X = Some U -> dom Abs I D v ->
      dom Abs I X x -> dom Abs I U (i_elem Abs I D v x)) ->
  (forall d ps R args,
      sig d = Some (ps, R) -> Forall2 (dom Abs I) ps args -> dom Abs I R (i_call Abs I d args)) ->
  forall P (e : evid cert),
  check sig (fun t => t) cert (fun _ _ _ _ => false) P e = true -> holds Abs I [] P.
Proof.
  intros sig sig_ok cert Abs I Hp He Hc P e E.
  eapply (check_sound sig sig_ok (fun t => t) cert (fun _ _ _ _ => false) Abs I); eauto.
  intros G Fs Q k rho L. discriminate.
Qed.
