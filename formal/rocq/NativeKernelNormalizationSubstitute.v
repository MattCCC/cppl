(* substitute of kernel/src/context.cpp refines Typing.tsubst. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* substitute.                                                               *)

Lemma firstn_snoc : forall A (l : list A) j x, nth_error l j = Some x -> firstn (S j) l = firstn j l ++ [x].
Proof.
  intros A l. induction l as [|y l IH]; intros [|j] x H; try discriminate; cbn [nth_error] in H.
  - injection H as ->. reflexivity.
  - change (y :: firstn (S j) l = y :: (firstn j l ++ [x])). rewrite (IH j x H). reflexivity.
Qed.

(* A loop that maps each element into the vector of the newest object, and may
   return early; P is what is kept of the objects below. *)
Lemma wp_each_mapped : forall A B (f : A -> B) (encA : A -> value) (encB : B -> value) (Ra : A -> Prop) (R : B -> Prop)
    (P : heap -> Prop) (out : value -> value) M0 m p t ts body v a g rest n Q E,
  fetch M0 p = Some (VVec t (map encA ts)) -> every Ra ts -> extends M0 rest -> below m M0 -> m <= a -> P rest ->
  (forall j x q g' rest' n',
     nth_error ts j = Some x -> fetch M0 q = Some (encA x) -> Ra x -> root q = root p -> n <= n' ->
     every R (map f (firstn j ts)) -> P rest' ->
     wp (body q) (fun u c => match c with
       | CBreak => Q u CNext | CReturn r => Q u (CReturn r)
       | CNext | CContinue => R (f x) /\ exists g'' rest'' n'', P rest'' /\ n' <= n'' /\
           u = State ((a, Cell g'' (out (VVec v (map encB (map f (firstn j ts)) ++ [encB (f x)])))) :: rest'') n'' end) E
       (State ((a, Cell g' (out (VVec v (map encB (map f (firstn j ts)))))) :: rest') n')) ->
  (forall g' rest' n', every R (map f ts) -> P rest' -> n <= n' ->
     Q (State ((a, Cell g' (out (VVec v (map encB (map f ts))))) :: rest') n') CNext) ->
  wp (ps <- elements (RLoc p) ; for_each ps body) Q E (State ((a, Cell g (out (VVec v []))) :: rest) n).
Proof.
  intros A B f encA encB Ra R P out M0 m p t ts body v a g rest n Q E F RA X B0 L0 P0 Hbody Hend.
  eapply (wp_each_element (fun i s => every R (map f (firstn i ts)) /\ exists g' rest' n', P rest' /\ n <= n' /\
      s = State ((a, Cell g' (out (VVec v (map encB (map f (firstn i ts)))))) :: rest') n') M0);
    [exact F | eapply extends_cons; eauto | split; [exact I | exists g, rest, n; split; [exact P0|]; split; [lia | reflexivity]] | | ].
  - intros i w q s Hi Fq Rq (RD & g' & rest' & n' & Pr & Ln & ->). rewrite nth_error_map in Hi.
    destruct (nth_error ts i) as [x|] eqn:Ex; [|discriminate]. injection Hi as <-.
    pose proof (every_nth _ _ _ _ _ RA Ex) as Rx.
    eapply wp_mono; [eapply (Hbody i x q g' rest' n'); eauto | | auto].
    intros u c Hc. destruct c; try exact Hc; destruct Hc as (Rfx & g'' & rest'' & n'' & Pr' & Ln' & ->); split.
    all: try (rewrite (firstn_snoc _ _ _ _ Ex), map_app; apply every_app; assumption).
    all: exists g'', rest'', n''; split; [exact Pr'|]; split; [lia|]; rewrite (firstn_snoc _ _ _ _ Ex), !map_app; reflexivity.
  - intros s (RD & g' & rest' & n' & Pr & Ln & ->). rewrite length_map, firstn_all in *. apply Hend; auto.
Qed.

(* substitute for one form of term, given its recursive calls. *)
Definition subst_case (refuse : NativeCxxPlatform.platform) (t : term) : Prop :=
  forall a b c z L us M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  gives M b (VVec (RClass C_Term) (map enc_of_term us)) -> fits_size (List.length us) -> every term_fits us ->
  gives M c (enc_limits L) -> limits_fit L -> (0 <= z < 2 ^ 32)%Z ->
  pure (kernel refuse (context_function "substitute" 0) [a; b; c; RVal (VInt (KU 32) z)]) M n
    (expects (RClass C_Term) enc_of_term (fun u => term_fits u /\ u = tsubst (argsub us) t)) only_allocation.
(* The recursive calls on the terms below a bound. *)
Definition subst_promise (refuse : NativeCxxPlatform.platform) (j : nat) : Prop :=
  forall t a b c z L us M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  gives M b (VVec (RClass C_Term) (map enc_of_term us)) -> fits_size (List.length us) -> every term_fits us ->
  gives M c (enc_limits L) -> limits_fit L -> (0 <= z < 2 ^ 32)%Z -> term_size t < j ->
  pure (kernel refuse (context_function "substitute" 0) [a; b; c; RVal (VInt (KU 32) z)]) M n
    (expects (RClass C_Term) enc_of_term (fun u => term_fits u /\ u = tsubst (argsub us) t)) only_allocation.

Ltac start_subst :=
  intros a b c z L us M n B Ga Ht Gb Lus Fus Gc HL Hz;
  pose proof HL as HL'; destruct HL' as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6);
  enter; repeat bind; shapes; known_members; numerals.
(* The loop over the arguments of a node, as the model maps them. *)
Ltac subst_loop :=
  repeat match goal with
  | F : context [[enc_of_term ?u; enc_of_term ?x]] |- _ => change [enc_of_term u; enc_of_term x] with (map enc_of_term [u; x]) in F
  | F : context [[enc_of_term ?u]] |- _ => change [enc_of_term u] with (map enc_of_term [u]) in F
  end;
  lazymatch goal with |- wp (ps <- elements (RLoc ?p) ; _) _ _ (State ((?a, Cell ?g ?o) :: ?rest) ?k) =>
    let out := lazymatch o with
      | VObj ?c [?x; (?h, VVec _ [])] => constr:(fun w : value => VObj c [x; (h, w)])
      | VObj ?c [?x; ?y; (?h, VVec _ [])] => constr:(fun w : value => VObj c [x; y; (h, w)]) end in
    match goal with
    | Gb : gives _ _ (VVec _ (map enc_of_term ?us)), B : below ?m ?M0, F : fetch ?M0 _ = Some _ |- _ =>
      eapply (wp_each_mapped _ _ (tsubst (argsub us)) enc_of_term enc_of_term term_fits term_fits (eq rest) out M0 m p);
        [ fetch_tac | first [assumption | cbn [every]; repeat split; assumption] | extends_tac | exact B | lia | reflexivity | | ]
    end
  end.
(* The result of a substitution. *)
Ltac subst_result :=
  leave; left; cbv beta;
  lazymatch goal with |- exists u, _ /\ term_fits u /\ u = ?v => exists v end;
  split;
  [ cbn [tsubst map]; rewrite ?enc_term_lit, ?enc_term_flit, ?enc_term_call, ?enc_term_prim, ?enc_term_proj, ?enc_term_elem,
      ?enc_term_fprim; reflexivity
  | split; [cbn [tsubst term_fits every map] in *; rewrite ?length_map;
             repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; assumption | reflexivity] ].
(* One element of a mapping loop: its image is appended. *)
Ltac mapped_next :=
  repeat match goal with H : _ /\ ?x = _ |- _ => is_var x; let E := fresh in destruct H as [? E]; subst x end;
  split; [assumption|]; do 3 eexists; split; [|split; [|reflexivity]]; [reflexivity | lia].

Lemma nth_error_argsub : forall us i, i < List.length us ->
  nth_error us (List.length us - 1 - i) = Some (argsub us i).
Proof.
  intros us i H. unfold argsub. rewrite rev_nth by exact H.
  replace (List.length us - 1 - i) with (List.length us - S i) by lia. apply nth_error_nth'. lia.
Qed.

Lemma subst_var : forall refuse i, subst_case refuse (Var i).
Proof.
  intros refuse i. start_subst. crun. all: try too_deep. all: try (leave; errors).
  all: try (exfalso; rewrite ?length_map in *; lia).
  all: lazymatch goal with |- wp (part ?p (PIdx ?e)) _ _ _ =>
    replace e with (List.length us - 1 - i) by lia;
    match goal with F : fetch ?M1 p = Some (VVec _ _) |- _ =>
      eapply (wp_part_element M1); [exact F | cbn [memory]; extends_tac | rewrite nth_error_map, nth_error_argsub by lia; reflexivity |] end end.
  intros ? ? ?. pose proof (every_nth _ _ _ _ _ Fus (nth_error_argsub us i ltac:(lia))).
  crun. all: try subst_result.
Qed.
Lemma subst_lit : forall refuse w s v, subst_case refuse (Lit w s v).
Proof.
  intros refuse w s v. start_subst. crun. all: try too_deep. all: try (leave; errors). all: try subst_result.
Qed.
Lemma subst_flit : forall refuse F bb, subst_case refuse (FLit F bb).
Proof.
  intros refuse F bb. start_subst. crun. all: try too_deep. all: try (leave; errors). all: try subst_result.
Qed.
(* A node: its arguments substituted one by one. *)
Ltac subst_tree IH :=
  let IHs := fresh "IHs" in pose proof IH as IHs; unfold subst_promise in IHs; start_subst;
  crun; try too_deep; try (leave; errors);
  try (subst_loop; [ intros ? ? ? ? ? ? ? ? ? ? ? ? <-; crun; try (leave; errors); try mapped_next | intros ? ? ? ? <- ?; crun; try (leave; errors); try subst_result ]).

Lemma subst_call : forall refuse j d ts, subst_promise refuse j -> term_size (Call d ts) <= j -> subst_case refuse (Call d ts).
Proof. intros refuse j d ts IH Hsize. subst_tree IH. Qed.
Lemma subst_prim : forall refuse j o w s ts, subst_promise refuse j -> term_size (Prim o w s ts) <= j -> subst_case refuse (Prim o w s ts).
Proof. intros refuse j o w s ts IH Hsize. subst_tree IH. Qed.
Lemma subst_proj : forall refuse j D i u, subst_promise refuse j -> term_size (Proj D i u) <= j -> subst_case refuse (Proj D i u).
Proof. intros refuse j D i u IH Hsize. subst_tree IH. Qed.
Lemma subst_elem : forall refuse j D u x, subst_promise refuse j -> term_size (Elem D u x) <= j -> subst_case refuse (Elem D u x).
Proof. intros refuse j D u x IH Hsize. subst_tree IH. Qed.
Lemma subst_fprim : forall refuse j o T ts, subst_promise refuse j -> term_size (FPrim o T ts) <= j -> subst_case refuse (FPrim o T ts).
Proof. intros refuse j o T ts IH Hsize. subst_tree IH. Qed.

Lemma substitute_below : forall refuse j, subst_promise refuse j.
Proof.
  intros refuse j. induction j as [|j IH]; intros t a b c z L us M n B Ga Ht Gb Lus Fus Gc HL Hz Z; [lia|].
  revert a b c z L us M n B Ga Ht Gb Lus Fus Gc HL Hz.
  destruct t as [i | w s v | d ts | o w s ts | D i u | D u x | F bb | o T ts].
    + apply subst_var.
    + apply subst_lit.
    + apply (subst_call _ j); [exact IH | lia].
    + apply (subst_prim _ j); [exact IH | lia].
    + apply (subst_proj _ j); [exact IH | lia].
    + apply (subst_elem _ j); [exact IH | lia].
    + apply subst_flit.
    + apply (subst_fprim _ j); [exact IH | lia].
Qed.
Lemma substitute_spec : forall refuse t, subst_case refuse t.
Proof. intros refuse t a b c z L us M n. intros. eapply (substitute_below refuse (S (term_size t))); eauto. Qed.
Lemma substitute_rule : forall refuse t a b c z L us M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  gives M b (VVec (RClass C_Term) (map enc_of_term us)) -> fits_size (List.length us) -> every term_fits us ->
  gives M c (enc_limits L) -> limits_fit L -> (0 <= z < 2 ^ 32)%Z ->
  pure (kernel refuse (context_function "substitute" 0) [a; b; c; RVal (VInt (KU 32) z)]) M n
    (expects (RClass C_Term) enc_of_term (fun u => term_fits u /\ u = tsubst (argsub us) t)) only_allocation.
Proof. intros refuse t. exact (substitute_spec refuse t). Qed.
#[export] Hint Resolve substitute_rule : kernel_specs.
