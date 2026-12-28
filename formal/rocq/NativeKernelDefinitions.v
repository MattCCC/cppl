(* Context::define, the special members of Context and the descriptions of
   kernel/src/context.cpp, run from their source. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize Linear NativeContextAdmission NativeTypeAdmission NativeExecution
  NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic
  NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees
  NativeKernelLogic NativeKernelTypes NativeKernelInterface NativeKernelTerms NativeKernelDescriptions
  NativeKernelSubstitution NativeKernelContext NativeKernelPrimitiveTypes NativeKernelNormalization NativeKernelSizes
  NativeKernelGuardEntry NativeKernelGuardDefineEntry.
From CppL Require NativeObligations.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Lemma definition_copies : forall d, definition_fits d -> copying (enc_definition d) = CopyOk.
Proof.
  intros [di dn dps dR dbody] (Fi & Fn & Fl & Fp & FR & Fb). unfold enc_definition. cbn [def_id def_name def_parameters def_result def_body].
  copy_with ltac:(first [apply ty_copies; assumption | apply tree_copies; assumption | apply tys_copy; assumption]).
Qed.
#[export] Hint Resolve definition_copies : copies.

(* The invariant of a context: distinct ids, and each definition well formed
   and typed by the signature of the whole context, as Linear.context asks. *)
Definition context_ok (ds : list definition) : Prop :=
  NoDup (map def_id ds) /\
  (forall d ps R, signature_of ds d = Some (ps, R) -> forallb ty_ok ps = true /\ ty_ok R = true) /\
  (forall d ps R b, signature_of ds d = Some (ps, R) -> body_of ds d = Some b ->
     type_of (signature_of ds) (rev ps) b = Some R).
Definition linear_context (ds : list definition) (H : context_ok ds) : Linear.context.
Proof.
  refine {| c_sig := signature_of ds; c_body := body_of ds |}.
  - intros d ps R E. exact (proj2 (proj1 (proj2 H) d ps R E)).
  - exact (proj2 (proj2 H)).
Defined.

Lemma admitted_ok : forall T U, admit_native_type (encode_native_type T) = Some U -> ty_ok T = true.
Proof.
  intros T U A. pose proof (admitted_native_type_inverse _ _ A) as E. apply native_ty_injective in E. subst U.
  exact (admitted_native_type_valid _ _ A).
Qed.
Lemma definition_of_app : forall ds d0 d, definition_of (ds ++ [d0]) d =
  match definition_of ds d with Some x => Some x | None => if Nat.eqb (def_id d0) d then Some d0 else None end.
Proof.
  intros ds d0 d. unfold definition_of. induction ds as [|x ds IH]; cbn; [reflexivity|].
  destruct (Nat.eqb (def_id x) d); [reflexivity | exact IH].
Qed.
Lemma definition_of_absent : forall ds d, definition_of ds d = None -> ~ In d (map def_id ds).
Proof.
  intros ds d E I. unfold definition_of in E. apply in_map_iff in I as (x & <- & Ix).
  pose proof (find_none _ _ E x Ix) as H. cbn in H. rewrite Nat.eqb_refl in H. discriminate.
Qed.
Lemma signature_snoc : forall ds d0, signature_extension (signature_of ds) (signature_of (ds ++ [d0])).
Proof.
  intros ds d0 d ps R E. unfold signature_of in *. rewrite definition_of_app.
  destruct (definition_of ds d); [exact E | discriminate].
Qed.
(* A definition the old context types keeps the invariant when appended. *)
Lemma context_ok_snoc : forall ds d0, context_ok ds -> definition_of ds (def_id d0) = None ->
  forallb ty_ok (def_parameters d0) = true -> ty_ok (def_result d0) = true ->
  type_of (signature_of ds) (rev (def_parameters d0)) (def_body d0) = Some (def_result d0) ->
  context_ok (ds ++ [d0]).
Proof.
  intros ds d0 (U & Sg & Ty) N P R B. split; [|split].
  - rewrite map_app. apply nodup_snoc; [exact U | apply definition_of_absent, N].
  - intros d ps R' E. unfold signature_of in E. rewrite definition_of_app in E.
    destruct (definition_of ds d) as [x|] eqn:X.
    + apply (Sg d). unfold signature_of. rewrite X. exact E.
    + destruct (Nat.eqb (def_id d0) d); [|discriminate]. cbn in E. injection E as <- <-. split; assumption.
  - intros d ps R' b E Eb. apply (accepted_type_extension b (rev ps) R' (signature_of ds)); [apply signature_snoc|].
    unfold signature_of, body_of in E, Eb. rewrite definition_of_app in E, Eb.
    destruct (definition_of ds d) as [x|] eqn:X.
    + apply (Ty d); unfold signature_of, body_of; rewrite X; assumption.
    + destruct (Nat.eqb (def_id d0) d); [|discriminate]. cbn in E, Eb. injection E as <- <-. injection Eb as <-. exact B.
Qed.

(* What define leaves: the definition appended under a new revision, or an
   error and the context as it was. *)
Definition defines (M : heap) (a : nat) (ds : list definition) (d0 : definition) (n : nat) (s : state) (r : rv) : Prop :=
  n <= next s /\
  ((r = RVal (VExp RUnit (RClass C_CoreError) true VUnit) /\ context_ok (ds ++ [d0]) /\ context_fits (ds ++ [d0]) /\
    exists g k, n <= k /\ memory s = update a (Cell g (enc_context (ds ++ [d0]) (Some k))) M) \/
   ((exists e, r = RVal (VExp RUnit (RClass C_CoreError) false e) /\ core_error e) /\ memory s = M)).

Lemma every_rev : forall A (P : A -> Prop) l, every P l -> every P (rev l).
Proof. intros A P l H. apply every_forall, Forall_rev, every_forall, H. Qed.

(* The tag a make_shared has just allocated. *)
Lemma wp_shared_tag : forall (Q : state -> value -> Prop) E s,
  Q (State (memory s) (S (next s))) (VShared (Some (next s))) ->
  wp (fun _ s => Some (Returned (State (memory s) (S (next s))) (VShared (Some (next s))))) Q E s.
Proof. intros Q E s H. eapply wp_now; [intros d; reflexivity | exact H]. Qed.

(* The facts define has established when it appends. *)
Ltac body_typed :=
  match goal with
  | HT : typed _ _ (native_of_term _) ?T, D : ?b = true <-> encode_native_type ?T = encode_native_type _, D0 : ?b = true |- _ =>
      let u := fresh "u" in let Eu := fresh "Eu" in let Tu := fresh "Tu" in let E := fresh "E" in
      destruct HT as (_ & u & Eu & Tu); rewrite term_of_encoded in Eu; injection Eu as <-;
      pose proof (proj1 D D0) as E; apply native_ty_injective in E; subst T; exact Tu
  end.
Ltac parameters_ok :=
  match goal with Hb : forall j T, j < _ -> nth_error ?l j = Some T -> exists U, _ |- forallb ty_ok ?l = true =>
    apply forallb_forall; let T := fresh "T" in let IT := fresh "IT" in let j := fresh "j" in let Ej := fresh "Ej" in
    let U := fresh "U" in let AU := fresh "AU" in
    intros T IT; apply In_nth_error in IT as (j & Ej);
    destruct (Hb j T) as (U & AU); [rewrite length_map; apply nth_error_Some; congruence | exact Ej | eapply admitted_ok; exact AU]
  end.

(* The object of a definition of the model, as any Definition object. *)
Lemma enc_definition_object : forall id name Ps R t, enc_definition (Def id name Ps R t) =
  NativeObligations.definition_object id name (map encode_native_type Ps) (encode_native_type R) (native_of_term t).
Proof.
  intros id name Ps R t. unfold enc_definition, NativeObligations.definition_object. cbn [def_id def_name def_parameters def_result def_body].
  rewrite map_map. reflexivity.
Qed.
Lemma tys_fit : forall Ts, every ty_fits Ts -> every fits_type (map encode_native_type Ts).
Proof.
  intros Ts H. apply every_forall, Forall_map. eapply Forall_impl; [|apply every_forall, H]. intros T HT. apply ty_fits_iff, HT.
Qed.

Section Definitions.
Hypothesis float_literal_type_ok : float_literal_type_refines.
Hypothesis float_primitive_type_ok : float_primitive_type_refines.

Lemma define_spec : forall refuse a g b ds r d0 M n,
  below n M -> lookup a M = Some (Cell g (enc_context ds r)) -> context_fits ds -> context_ok ds ->
  gives M b (enc_definition d0) -> definition_fits d0 ->
  wp (kernel refuse (context_function "Context::define" 0) [RLoc (at_cell a); b])
    (defines M a ds d0 n) (returns M n only_allocation) (State M n).
Proof.
  intros refuse a g b ds r d0 M n B La Hds Hok G Hd. destruct d0 as [di dn dps dR dbody].
  pose proof Hd as (Fi & Fn & Fl & Fp & FR & Fb). cbn [def_id def_name def_parameters def_result def_body] in *. numerals.
  assert (F : fetch M (at_cell a) = Some (enc_context ds r)) by (eapply fetch_cell; exact La).
  assert (FTR : fits_type (encode_native_type dR)) by (apply ty_fits_iff; exact FR).
  pose proof (B _ _ La) as Ha.
  apply wp_enter. change (context_function "Context::define" 0) with NativeObligations.define_point. rewrite define_body_binds.
  repeat lazymatch goal with |- wp (with_cell _ _) _ _ _ => fail | |- _ => step end.
  (* The identifier is held, or the guard lets the definition through. *)
  all: apply wp_cell; cbv beta; eapply (define_enters_whole refuse (at_cell a) _ ds r di dn (map encode_native_type dps) (encode_native_type dR) (native_of_term dbody));
    [ below_tac | fetch_tac | rewrite <- enc_definition_object; fetch_tac | exact Fi | apply tys_fit; exact Fp | exact FTR | apply term_fits_iff; exact Fb
    | intros m x Lm Ox; split; [reflexivity | leave; exact Ox]
    | intros m text Lm _; split; [reflexivity|]; unfold defines; cbn [next memory]; split; [lia|]; right;
      split; [eexists; split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia] | reflexivity]
    | intros m Lm Old; unfold define_rest, define_result; run_statements; crun ].
  all: try match goal with |- wp (ps <- elements (RLoc ?q); _) _ _ (State ?N ?k) =>
    eapply (wp_each_element (fun i s => memory s = N /\ k <= next s /\ forall j T, j < i -> nth_error dps j = Some T ->
       exists U, admit_native_type (encode_native_type T) = Some U) N);
    [ fetch_tac | cbn [memory]; extends_tac | split; [reflexivity | split; [cbn; lia | intros; lia]]
    | let i := fresh "i" in let v := fresh "v" in let q := fresh "q" in let s := fresh "s" in let Hi := fresh "Hi" in
      let Fq := fresh "Fq" in let Rq := fresh "Rq" in let Hm := fresh "Hm" in let Hk := fresh "Hk" in let Hb := fresh "Hb" in
      let m := fresh "m" in let k' := fresh "k" in let x := fresh "x" in let Ex := fresh "Ex" in
      intros i v q s Hi Fq Rq (Hm & Hk & Hb); destruct s as [m k']; cbn [memory next] in Hm, Hk; subst m;
      rewrite nth_error_map in Hi; destruct (nth_error dps i) as [x|] eqn:Ex; [|discriminate]; injection Hi as <-;
      pose proof (every_nth _ _ _ _ _ Fp Ex) as Fx;
      assert (FTx : fits_type (encode_native_type x)) by (apply ty_fits_iff; exact Fx);
      destruct (admit_native_type (encode_native_type x)) as [Ux|] eqn:Ax; crun
    | let s := fresh "s" in let Hm := fresh "Hm" in let Hk := fresh "Hk" in let Hb := fresh "Hb" in let m := fresh "m" in
      let k' := fresh "k" in
      intros s (Hm & Hk & Hb); destruct s as [m k']; cbn [memory next] in Hm, Hk; subst m; crun ] end.
  all: try match goal with |- memory _ = _ /\ _ <= next _ /\ _ =>
    split; [reflexivity|]; split; [cbn [next]; lia|];
    let j := fresh "j" in let T := fresh "T" in let Lj := fresh "Lj" in let Ej := fresh "Ej" in intros j T Lj Ej;
    match goal with
    | Ex : nth_error ?l ?i = Some ?x, Ax : admit_native_type (encode_native_type ?x) = Some _,
      Hb : forall j T, j < ?i -> _ |- _ =>
        destruct (Nat.eq_dec j i) as [->|Nj];
        [rewrite Ex in Ej; injection Ej as <-; eexists; exact Ax | apply (Hb j T); [lia | exact Ej]]
    end end.
  all: try (destruct (admit_native_type (encode_native_type dR)) as [UR|] eqn:AR; crun).
  all: try lazymatch goal with |- wp (part (member _ _) (PIdx 0)) _ _ _ =>
    eapply wp_part_at; [cbn [root at_cell member memory]; lookup_tac | reflexivity
      | cbn [extend is_dynamic root version path at_cell member generation List.app]; cbv beta iota; crun] end.
  all: lazymatch goal with |- wp (kernel _ _ [RLoc ?pa; RVal (VSpan _ 0 _); RLoc ?pb; RLoc ?pl; RVal (VInt ?l ?z)]) _ _ (State ?N ?k) =>
    eapply wp_pure;
    [ eapply (type_of_impl_rule float_literal_type_ok float_primitive_type_ok _ (native_of_term dbody) _ _ _ _ l z ds r (rev dps)
               (Limits 1048576%Z 512 256 64 256 (2 ^ 14)) N k);
      [ below_tac | gives_tac | assumption
      | rewrite rev_involutive; cbn [extend is_dynamic member root at_cell generation version path List.app];
        eapply (span_shows_value _ _ _ _ [] []); [rewrite app_nil_r; cbn [List.app]; fetch_tac | reflexivity]
      | unfold fits_size; rewrite length_rev; lia | apply every_rev; assumption | gives_tac | apply term_fits_iff; assumption
      | gives_tac | unfold limits_fit, fits_word, fits_index; repeat split; cbn; lia | eauto with kernel_specs ]
    | result_tac; shapes | cbv beta; intros ] | _ => idtac end.
  all: crun.
  all: try match goal with |- wp (kernel _ 51%positive _) _ _ _ => enter end. all: crun.
  all: try (apply wp_shared_tag; cbn [memory next]; crun).
  all: try (clear F; crun).
  all: try (unfold defines; cbn [next memory]; split; [lia|]; right; split; [eexists; split; [reflexivity | do 2 eexists; split; [|reflexivity]; lia] | reflexivity]).
  all: try (unfold defines; cbn [next memory]; split; [lia|]; left; split; [reflexivity|];
    split; [apply context_ok_snoc; cbn [def_id def_parameters def_result def_body];
            [exact Hok | exact Old | parameters_ok | eapply admitted_ok; exact AR | body_typed] |];
    split; [split; [unfold fits_size in *; rewrite length_app; cbn [List.length]; lia | apply every_app; [exact (proj2 Hds) | exact Hd]] |];
    do 2 eexists; split; [|unfold enc_context; rewrite map_app; reflexivity]; lia).
Qed.
End Definitions.

(* The copy constructor is defaulted: a copy of a context copies its members. *)
Lemma context_copies : forall ds r, context_fits ds -> copying (enc_context ds r) = CopyOk.
Proof.
  intros ds r (_ & H). unfold enc_context.
  copy_with ltac:(eapply copies_vector_all; [apply definition_copies | exact H]).
Qed.
#[export] Hint Resolve context_copies : copies.

(* Assigning a context to itself leaves it as it is. *)
Lemma copy_assign_self : forall refuse a g ds r M n,
  lookup a M = Some (Cell g (enc_context ds r)) -> below n M ->
  wp (kernel refuse (header "Context::operator=" 0) [RLoc (at_cell a); RLoc (at_cell a)])
    (fun s res => res = RLoc (at_cell a) /\ memory s = M /\ n <= next s) (fun _ _ => False) (State M n).
Proof.
  intros refuse a g ds r M n La B. pose proof (B _ _ La) as Ha. enter. crun.
  all: try (exfalso; match goal with D : same_place _ _ = false |- _ => unfold same_place in D; cbn [root path at_cell] in D; rewrite Nat.eqb_refl in D; cbn in D; discriminate end).
  all: split; [reflexivity | cbn [next]; lia].
Qed.
Lemma move_assign_self : forall refuse a g ds r M n,
  lookup a M = Some (Cell g (enc_context ds r)) -> below n M ->
  wp (kernel refuse (header "Context::operator=" 1) [RLoc (at_cell a); RMove (at_cell a)])
    (fun s res => res = RLoc (at_cell a) /\ memory s = M /\ n <= next s) (fun _ _ => False) (State M n).
Proof.
  intros refuse a g ds r M n La B. pose proof (B _ _ La) as Ha. enter. crun.
  all: try (exfalso; match goal with D : same_place _ _ = false |- _ => unfold same_place in D; cbn [root path at_cell] in D; rewrite Nat.eqb_refl in D; cbn in D; discriminate end).
  all: split; [reflexivity | cbn [next]; lia].
Qed.

(* The text of a term with the names of its definitions: the loop over the
   arguments keeps the index and the text so far. *)
Ltac names_loop ts :=
  lazymatch goal with |- wp (repeat _ _ _) _ _ (State ((?x, Cell ?g (VInt (KU 64) _)) :: (?t, Cell _ (VStr _)) :: ?R) ?k) =>
    eapply (wp_repeat (fun v s => exists i text g' k', v = List.length ts - i /\ i <= List.length ts /\ k <= k' /\
      s = State ((x, Cell g (VInt (KU 64) (Z.of_nat i))) :: (t, Cell g' (VStr text)) :: R) k') _ _ _ _ _ (List.length ts));
    [ exists 0; do 3 eexists; split; [lia|]; split; [lia|]; split; [|reflexivity]; lia
    | let v := fresh "v" in let s := fresh "s" in let i := fresh "i" in let text := fresh "text" in let g' := fresh "g" in let k' := fresh "k" in
      let Hi := fresh "Hi" in let Hk := fresh "Hk" in
      intros v s (i & text & g' & k' & -> & Hi & Hk & ->); crun;
      try (leave; first [eexists; reflexivity | reflexivity | assumption]);
      try (exfalso; rewrite ?length_map in *; lia);
      try (let ti := fresh "ti" in let Ei := fresh "Ei" in
           destruct (nth_error ts i) as [ti|] eqn:Ei; [|apply nth_error_None in Ei; rewrite ?length_map in *; lia];
           rewrite ?Nat2Z.id;
           match goal with F : fetch ?M0 _ = Some _ |- wp (part _ (PIdx _)) _ _ _ =>
             eapply (wp_part_element M0); [fetch_tac | cbn [memory]; extends_tac | rewrite nth_error_map, Ei; reflexivity |] end;
           let q := fresh "q" in let Fq := fresh "Fq" in let Rq := fresh "Rq" in intros q Fq Rq; cbv beta;
           match goal with H : every fits_term ts |- _ => pose proof (every_nth _ _ _ _ _ H Ei) end;
           crun;
           try (leave; first [eexists; reflexivity | reflexivity | assumption]);
           match goal with |- exists _, _ /\ exists _ _ _ _, _ /\ _ /\ _ /\ State _ ?k2 = _ =>
             exists (List.length ts - S i); split; [lia|]; eexists (S i), _, _, k2 end;
           split; [lia|]; split; [lia|]; split; [lia|]; repeat f_equal; lia) ]
  end.
Lemma describe_names_spec : forall refuse a b ds r t M n,
  below n M -> gives M a (enc_context ds r) -> context_fits ds -> gives M b (enc_term t) -> fits_term t ->
  pure (kernel refuse (context_function "describe_with_names" 0) [a; b]) M n some_text only_allocation.
Proof.
  intros refuse a b ds r t M n B A Hds G W. bounded (native_term_size t) by jn. revert a b ds r t M n B A Hds G W.
  induction jn as [|jn IH]; intros a b ds r t M n B A Hds G W Z; [lia|].
  enter. repeat bind. destruct t as [i | w s v | d ts | o w s ts | Dm i ts | Dm ts | Fm bb | o T ts]; known_members; shapes.
  all: crun.
  all: try (destruct (definition_of ds d) as [[xi xn xps xR xb]|] eqn:Df;
            match goal with Y : points _ (option_map _ _) _ |- _ => cbn [option_map] in Y end; crun).
  all: try match goal with
    |- wp (kernel ?r ?i [RVal (VObj _ [(_, VAlt 6 (VObj _ [(_, VEnum _ (Z.of_nat ?F)); (_, VInt (KU 64) ?b)]))])]) ?Q ?E ?s =>
      change (wp (kernel r i [RVal (enc_term (NFLit F b))]) Q E s); crun end.
  all: try (leave; first [eexists; reflexivity | reflexivity | assumption]).
  all: try names_loop ts.
Qed.
#[export] Hint Resolve describe_names_spec : kernel_specs.

(* describe(Context, Term). *)
Lemma describe_context_spec : forall refuse a b ds r t M n,
  below n M -> gives M a (enc_context ds r) -> context_fits ds -> gives M b (enc_term t) -> fits_term t ->
  pure (kernel refuse (context_function "describe" 1) [a; b]) M n some_text only_allocation.
Proof. intros refuse a b ds r t M n B A Hds G W. enter. repeat bind. crun. all: leave; eexists; reflexivity. Qed.
#[export] Hint Resolve describe_context_spec : kernel_specs.
