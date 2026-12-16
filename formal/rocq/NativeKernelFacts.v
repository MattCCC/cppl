(* The lemma tables of kernel/src/int_facts.cpp and kernel/src/float_facts.cpp,
   run from their source: every row the kernel builds is the model's row
   (IntFacts.int_row, FloatFacts.float_row), and every other request has none. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation ints name nth := ltac:(function_number "kernel/src/int_facts.cpp" name nth) (only parsing).
Abbreviation floats name nth := ltac:(function_number "kernel/src/float_facts.cpp" name nth) (only parsing).
Abbreviation term_header name nth := ltac:(function_number "kernel/include/cppl/kernel/term.hpp" name nth) (only parsing).
Abbreviation prop_header name nth := ltac:(function_number "kernel/include/cppl/kernel/proposition.hpp" name nth) (only parsing).
Abbreviation type_header name nth := ltac:(function_number "kernel/include/cppl/kernel/types.hpp" name nth) (only parsing).
Abbreviation V_fmt F := (VEnum E_FloatFormat (Z.of_nat (fmt_number F))) (only parsing).

(* ------------------------------------------------------------------------ *)
(* Steps the general machinery leaves: spans, lists in braces, wrapped trees,
   switches on integers and loops over a local vector.                      *)

(* The objects a span shows, inside the vector it views. *)
Definition window (before vs after : list value) : list value := before ++ vs ++ after.
Arguments window : simpl never.
Definition span_value (M : heap) (v : value) (vs : list value) : Prop :=
  exists p t before after, v = VSpan p (List.length before) (List.length vs) /\ fetch M p = Some (VVec t (window before vs after)).
(* A span argument: a vector of the caller, or a span over part of one. *)
Definition shown (M : heap) (a : rv) (vs : list value) : Prop :=
  (exists p t, a = RLoc p /\ fetch M p = Some (VVec t vs)) \/
  (exists p first t before after, gives M a (VSpan p first (List.length vs)) /\ List.length before = first /\
     fetch M p = Some (VVec t (before ++ vs ++ after))).
Lemma shown_shows : forall M a vs, shown M a vs -> shows M a vs.
Proof.
  intros M a vs [(p & t & -> & F) | (p & first & t & before & after & G & L & F)].
  - left. exists t. exact F.
  - right. exists p, first, t, before, after. auto.
Qed.

Lemma wp_initialize_known : forall refuse layout t v w (Q : state -> value -> Prop) E s,
  initialize refuse layout t v = ret w -> Q s w -> wp (initialize refuse layout t v) Q E s.
Proof. intros refuse layout t v w Q E s H K. rewrite H. exact K. Qed.
Lemma wp_initialize_vector : forall refuse layout u vs (Q : state -> value -> Prop) E s,
  initialize refuse layout (RVec u) (VInit vs) = (allocate refuse ;; ret (VVec u vs)) ->
  wp (allocate refuse ;; ret (VVec u vs)) Q E s -> wp (initialize refuse layout (RVec u) (VInit vs)) Q E s.
Proof. intros refuse layout u vs Q E s H K. rewrite H. exact K. Qed.

Lemma wp_into_span : forall refuse layout M a vs (Q : state -> value -> Prop) E s,
  shown M a vs -> extends M (memory s) -> (forall v, span_value M v vs -> Q s v) ->
  wp (into refuse layout RSpan a) Q E s.
Proof.
  intros refuse layout M a vs Q E s Sh X K.
  destruct Sh as [(p & t & -> & F) | (p & first & t & before & after & G & L & F)].
  - unfold into. cbv beta iota. apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | reflexivity | ].
    cbv beta iota. apply wp_chain.
    pose proof F as F'. unfold fetch in F'. destruct (lookup (root p) M) as [c|] eqn:Lc; [|discriminate].
    destruct (current p c) eqn:C; [|discriminate].
    eapply wp_part_at; [apply X; exact Lc | exact C | ]. cbv beta. apply wp_ret. apply K.
    exists (Place (root p) (version (extend (generation c) p (PIdx 0))) (path p)), t, [], [].
    split; [reflexivity|]. unfold window. rewrite app_nil_r. cbn [app].
    unfold fetch. cbn [root version path extend is_dynamic]. rewrite Lc.
    match goal with |- context [current ?q c] => replace (current q c) with true; [exact F'|] end.
    revert C. unfold current. cbn [version]. destruct (version p); intros C; [exact (eq_sym C) | symmetry; apply Nat.eqb_refl].
  - subst first. destruct a as [v|q|q]; cbn [gives] in G; [subst v | | contradiction].
    + unfold into. cbv beta iota. apply wp_chain. unfold obtain. cbv beta iota. apply wp_ret. cbv beta.
      eapply wp_initialize_known; [reflexivity|]. apply K. exists p, t, before, after. split; [reflexivity | exact F].
    + unfold into. cbv beta iota. apply wp_chain. eapply wp_load; [eapply fetch_extends; eauto | reflexivity | ].
      cbv beta iota. apply wp_ret. apply K. exists p, t, before, after. split; [reflexivity | exact F].
Qed.
Lemma wp_span_element : forall M p t before vs after i k v (Q : state -> place -> Prop) E s,
  fetch M p = Some (VVec t (window before vs after)) -> extends M (memory s) ->
  k = List.length before + i -> nth_error vs i = Some v ->
  (forall q, fetch M q = Some v -> root q = root p -> Q s q) -> wp (part p (PIdx k)) Q E s.
Proof.
  intros M p t before vs after i k v Q E s F X -> N K. eapply wp_part; [exact F | exact X | | exact K].
  cbn [step_get]. unfold window. rewrite nth_error_app2 by lia.
  replace (List.length before + i - List.length before) with i by lia.
  rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact N.
Qed.
(* The first element of a span, as the loop over it takes it: the elements
   are then the places next to it. *)
Lemma wp_part_known : forall M p v st (Q : state -> place -> Prop) E s,
  fetch M p = Some v -> extends M (memory s) ->
  (forall c, lookup (root p) M = Some c -> current p c = true -> path_get (path p) (contents c) = Some v ->
     Q s (extend (generation c) p st)) ->
  wp (part p st) Q E s.
Proof.
  intros M p v st Q E s F X K. unfold fetch in F. destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c) eqn:C; [|discriminate].
  apply (wp_part_at p st c); [exact (X _ _ L) | exact C | exact (K c eq_refl C F)].
Qed.
Lemma path_get_app : forall p q v, path_get (p ++ q) v = match path_get p v with Some w => path_get q w | None => None end.
Proof. induction p as [|st p IH]; intros q v; cbn [List.app path_get]; [reflexivity|]. destruct (step_get st v); [apply IH | reflexivity]. Qed.
Lemma fetch_window : forall M p c t before vs after i x k,
  lookup (root p) M = Some c -> current p c = true -> path_get (path p) (contents c) = Some (VVec t (window before vs after)) ->
  nth_error vs i = Some x -> k = List.length before + i ->
  fetch M (Place (root p) (version (extend (generation c) p (PIdx 0))) (path p ++ [PIdx k])) = Some x.
Proof.
  intros M p c t before vs after i x k L C P N ->. unfold fetch. cbn [root version path extend is_dynamic]. rewrite L.
  match goal with |- context [current ?q c] => replace (current q c) with true end.
  - rewrite path_get_app, P. cbn [path_get step_get]. unfold window. rewrite nth_error_app2 by lia.
    replace (List.length before + i - List.length before) with i by lia.
    rewrite nth_error_app1 by (apply nth_error_Some; congruence). rewrite N. reflexivity.
  - revert C. unfold current. cbn [version]. destruct (version p); intros C; [exact (eq_sym C) | symmetry; apply Nat.eqb_refl].
Qed.

(* A switch on an integer: a case for each label. *)
Ltac switch_int m v Q E s :=
  let r := eval unfold switch in m in
  let r := eval lazy beta iota zeta delta [select select_default existsb same_value Pos.eqb map fst snd orb] in r in
  change (wp r Q E s);
  repeat match goal with |- context [ikind_eqb ?k ?k] => change (ikind_eqb k k) with true end; cbv beta iota;
  lazymatch v with VInt _ ?z =>
    repeat match goal with |- context [Z.eqb z ?k] => destruct (Z.eqb_spec z k); cbv iota end
  end.
(* A switch, a group at a time: the first group whose label matches is
   entered; a group that does not match and is not the default is passed.
   No case body is computed on the way. *)
Definition label_hit (v : value) (l : option value) : bool :=
  match l with Some w => match same_value v w with Some true => true | _ => false end | None => false end.
Definition label_default (l : option value) : bool := match l with None => true | Some _ => false end.
Lemma wp_switch_hit : forall v ls g gs Q E s,
  existsb (label_hit v) ls = true -> wp (run_groups (g :: map snd gs)) Q E s -> wp (switch v ((ls, g) :: gs)) Q E s.
Proof.
  intros v ls g gs Q E s H W. unfold switch.
  change (select v ((ls, g) :: gs)) with (if existsb (label_hit v) ls then Some (g :: map snd gs) else select v gs).
  rewrite H. exact W.
Qed.
Lemma wp_switch_miss : forall v ls g gs Q E s,
  existsb (label_hit v) ls = false -> existsb label_default ls = false ->
  wp (switch v gs) Q E s -> wp (switch v ((ls, g) :: gs)) Q E s.
Proof.
  intros v ls g gs Q E s H D W. unfold switch in *.
  change (select v ((ls, g) :: gs)) with (if existsb (label_hit v) ls then Some (g :: map snd gs) else select v gs).
  change (select_default ((ls, g) :: gs)) with (if existsb label_default ls then g :: map snd gs else select_default gs).
  rewrite H, D. exact W.
Qed.
Lemma wp_switch_default : forall v g Q E s, wp (run_groups [g]) Q E s -> wp (switch v [([None], g)]) Q E s.
Proof. intros v g Q E s W. exact W. Qed.
Lemma wp_switch_none : forall v Q E s, wp (ret CNext) Q E s -> wp (switch v []) Q E s.
Proof. intros v Q E s W. exact W. Qed.
Lemma label_int_hit : forall k z c, ikind_eqb k k = true -> z = c -> existsb (label_hit (VInt k z)) [Some (VInt k c)] = true.
Proof. intros k z c K <-. cbn [existsb label_hit same_value]. rewrite K, Z.eqb_refl. reflexivity. Qed.
Lemma label_int_miss : forall k z c, z <> c -> existsb (label_hit (VInt k z)) [Some (VInt k c)] = false.
Proof.
  intros k z c N. cbn [existsb label_hit same_value]. destruct (ikind_eqb k k); [|reflexivity].
  rewrite (proj2 (Z.eqb_neq z c) N). reflexivity.
Qed.
Ltac switch_groups :=
  lazymatch goal with
  | |- wp (switch _ []) _ _ _ => apply wp_switch_none
  | |- wp (switch _ [([None], _)]) _ _ _ => apply wp_switch_default
  | |- wp (switch (VInt ?k ?z) (([Some (VInt ?k ?c)], _) :: _)) _ _ _ =>
      destruct (Z.eqb_spec z c);
      [ apply wp_switch_hit; [apply label_int_hit; [reflexivity | assumption] |]
      | apply wp_switch_miss; [apply label_int_miss; assumption | reflexivity |] ];
      try (exfalso; congruence)
  | |- wp (switch (VEnum ?e ?z) ((?ls, _) :: _)) _ _ _ =>
      let b := eval vm_compute in (existsb (label_hit (VEnum e z)) ls) in
      lazymatch b with
      | true => apply wp_switch_hit; [vm_compute; reflexivity |]
      | false => apply wp_switch_miss; [vm_compute; reflexivity | vm_compute; reflexivity |]
      end
  end.
(* A loop over the elements of a vector whose length is known. *)
Ltac listed ps body Q E s :=
  let ps' := eval lazy [rev map seq app List.length Nat.add at_cell root path version] in ps in
  lazymatch ps' with nil => idtac | cons _ _ => idtac end;
  change (wp (for_each ps' body) Q E s); cbn [for_each].

(* The model tree of an object built in place, read from its shape; change
   checks the reading. *)
Ltac int_of v :=
  lazymatch v with
  | enc_int ?w (sign_number ?s) => constr:((w, s))
  | VObj _ [(_, VInt _ (Z.of_nat ?w)); (_, VEnum _ (Z.of_nat (sign_number ?s)))] => constr:((w, s))
  | VObj _ [(_, VInt _ ?z); (_, VEnum _ ?e)] =>
      let w := eval vm_compute in (Z.to_nat z) in
      let s := eval vm_compute in (Z.eqb e 0) in constr:((w, s))
  end.
Ltac ty_of v :=
  lazymatch v with
  | enc_ty ?T => T
  | VObj _ [(_, VAlt 0 ?it)] => let p := int_of it in lazymatch p with (?w, ?s) => constr:(TInt w s) end
  | VObj _ [(_, VAlt 3 (VObj _ [(_, VEnum _ (Z.of_nat (fmt_number ?F)))]))] => constr:(TFloat F)
  end.
Ltac term_of v :=
  lazymatch v with
  | enc_of_term ?t => t
  | VObj _ [(_, VAlt 0 (VObj _ [(_, VObj _ [(_, VInt _ ?z)])]))] =>
      let i := lazymatch z with Z.of_nat ?i => i | _ => let i := eval vm_compute in (Z.to_nat z) in i end in
      constr:(Var i)
  | VObj _ [(_, VAlt 1 (VObj _ [(_, ?it); (_, VInt _ ?x)]))] =>
      let p := int_of it in lazymatch p with (?w, ?s) => constr:(Lit w s x) end
  | VObj _ [(_, VAlt 3 (VObj _ [(_, VEnum _ ?z); (_, ?it); (_, VVec _ ?xs)]))] =>
      let o := lazymatch z with
               | Z.of_nat (op_number ?o) => o
               | _ => let r := eval vm_compute in (op_of (Z.to_nat z)) in lazymatch r with Some ?o => o end
               end in
      let p := int_of it in let ts := terms_of xs in lazymatch p with (?w, ?s) => constr:(Prim o w s ts) end
  | VObj _ [(_, VAlt 6 (VObj _ [(_, VEnum _ (Z.of_nat (fmt_number ?F))); (_, VInt _ ?b)]))] => constr:(FLit F b)
  | VObj _ [(_, VAlt 7 (VObj _ [(_, VEnum _ ?z); (_, ?T); (_, VVec _ ?xs)]))] =>
      let o := lazymatch z with
               | Z.of_nat (fop_number ?o) => o
               | _ => let r := eval vm_compute in (fop_of (Z.to_nat z)) in lazymatch r with Some ?o => o end
               end in
      let U := ty_of T in let ts := terms_of xs in constr:(FPrim o U ts)
  end
with terms_of xs :=
  lazymatch xs with
  | nil => constr:(@nil term)
  | cons ?x ?r => let t := term_of x in let ts := terms_of r in constr:(t :: ts)
  | map enc_of_term ?ts => ts
  end.
Ltac prop_of v :=
  lazymatch v with
  | enc_of_prop ?P => P
  | VObj _ [(_, VAlt 0 (VObj _ [(_, ?T); (_, ?a); (_, ?b)]))] =>
      let U := ty_of T in let x := term_of a in let y := term_of b in constr:(PEq U x y)
  | VObj _ [(_, VAlt 1 (VObj _ [(_, ?T); (_, VObj _ [(_, VUniq (Some ?p))])]))] =>
      let U := ty_of T in let P := prop_of p in constr:(PAll U P)
  | VObj _ [(_, VAlt 2 (VObj _ [(_, VObj _ [(_, VUniq (Some ?p))]); (_, VObj _ [(_, VUniq (Some ?q))])]))] =>
      let P := prop_of p in let Q := prop_of q in constr:(PImp P Q)
  | VObj _ [(_, VAlt 4 (VObj _ [(_, VObj _ [(_, VUniq (Some ?p))]); (_, VObj _ [(_, VUniq (Some ?q))])]))] =>
      let P := prop_of p in let Q := prop_of q in constr:(POr P Q)
  end.
Ltac model_value v :=
  match v with
  | VObj _ _ => let P := prop_of v in constr:(enc_of_prop P)
  | VObj _ _ => let t := term_of v in constr:(enc_of_term t)
  | VObj _ _ => let T := ty_of v in constr:(enc_ty T)
  | _ => v
  end.
Ltac model_args args :=
  lazymatch args with
  | nil => args
  | cons (RVal ?v) ?r => let v' := model_value v in let r' := model_args r in constr:(cons (RVal v') r')
  | cons ?a ?r => let r' := model_args r in constr:(cons a r')
  end.

(* Arguments a specification can name: no object moved from, and none that
   was built in place. *)
Ltac modelled_value v :=
  lazymatch v with
  | VObj _ _ => fail
  | VInit ?vs => modelled_values vs
  | _ => idtac
  end
with modelled_values vs :=
  lazymatch vs with nil => idtac | cons ?v ?r => modelled_value v; modelled_values r | _ => idtac end.
Ltac modelled args :=
  lazymatch args with
  | nil => idtac
  | cons (RMove _) _ => fail
  | cons (RLoc _) ?r => modelled r
  | cons (RVal ?v) ?r => modelled_value v; modelled r
  end.

(* A part of a local object, behind cells allocated since. *)
Ltac local_part :=
  lazymatch goal with |- wp (part ?p ?st) _ _ _ =>
    eapply wp_part_at; [cbn [root memory at_cell]; lookup_tac | reflexivity |
      lazymatch goal with |- context [extend ?g p st] =>
        let q := eval cbv [extend is_dynamic at_cell root version path generation List.app] in (extend g p st) in
        change (extend g p st) with q end; cbv beta iota ] end.
Ltac fact_extra :=
  lazymatch goal with
  | |- wp (into _ _ RSpan ?b) _ _ _ =>
      match goal with Sh : shown ?M b _ |- _ =>
        eapply (wp_into_span _ _ M); [exact Sh | cbn [memory]; extends_tac |
          let v := fresh "v" in let SV := fresh "SV" in intros v SV;
          let sp := fresh "sp" in let st := fresh "st" in let bf := fresh "before" in let af := fresh "after" in
          let Ev := fresh "Ev" in let Fs := fresh "Fs" in
          destruct SV as (sp & st & bf & af & Ev & Fs); subst v; rewrite ?length_map; cbn [List.length] ] end
  | |- wp (part ?p (PIdx ?k)) _ _ _ =>
      first
        [ match goal with Fs : fetch ?M p = Some (VVec _ (window ?bf ?vs ?af)) |- _ =>
            first
              [ let i := lazymatch k with (List.length _ + ?i)%nat => i | _ => k end in
                eapply (wp_span_element M p _ bf vs af i k); [exact Fs | cbn [memory]; extends_tac | reflexivity | reflexivity |
                  let q := fresh "q" in let Fq := fresh "Fq" in let Rq := fresh "Rq" in intros q Fq Rq ]
              | eapply (wp_part_known M p); [exact Fs | cbn [memory]; extends_tac |
                  let c := fresh "c" in let Lc := fresh "Lc" in let Cc := fresh "Cc" in let Pc := fresh "Pc" in
                  intros c Lc Cc Pc ] ] end
        | lazymatch p with at_cell _ => local_part end ]
  | |- wp (part (at_cell _) _) _ _ _ => local_part
  | |- wp (initialize _ _ (RVec _) (VInit (_ :: _))) _ _ _ => eapply wp_initialize_vector; [reflexivity | ]
  | |- wp (initialize _ _ (ROpt ?u) ?v) _ _ _ =>
      whole v; eapply (wp_initialize_known _ _ _ _ (VOpt u (Some v))); [reflexivity | cbv beta]
  | |- wp (initialize _ _ (RExp ?u ?e) ?v) _ _ _ =>
      whole v; eapply (wp_initialize_known _ _ _ _ (VExp u e true v)); [reflexivity | cbv beta]
  | |- wp (switch (VInt _ _) _) _ _ _ => switch_groups
  | |- wp (switch (VEnum _ _) _) _ _ _ => switch_groups
  | |- wp (chain (elements (RLoc _)) _) _ _ _ => apply wp_chain; unfold elements; cbv beta iota
  | |- wp (for_each ?ps ?body) ?Q ?E ?s => listed ps body Q E s
  (* A call by its specification where its arguments are known by their model
     objects; otherwise step runs it if it is inlined for the proof. *)
  | |- wp (kernel ?r ?f ?i ?args) ?Q ?E ?s =>
      let args' := model_args args in modelled args'; change (wp (kernel r f i args') Q E s);
      eapply wp_pure; [solve [eauto with kernel_specs] | result_tac; shapes
                      | cbv beta; intros; try match goal with H : nothing _ |- _ => destruct H end]
  end.
(* A row: the model's, and in the kernel's bounds. *)
Definition fitting_row (o : option prop) (r : rv) : Prop :=
  r = RVal (enc_optional_prop o) /\ match o with Some P => prop_fits P | None => True end.
(* A row that a callee built, as the value it returns. *)
Ltac fitting_result :=
  match goal with Y : fitting_row _ ?r |- _ => is_var r; let Fr := fresh "Fr" in destruct Y as [Y Fr]; subst r end.
Ltac fact_step := first [fact_extra | fitting_result | copy_once | step].
(* A branch the facts already exclude. *)
Ltac excluded :=
  exfalso; first [ congruence | lia
                 | rewrite ?length_map in *; cbn [List.length sign_number fmt_number fop_number op_number] in *; lia ].
Ltac fact_run := repeat (repeat fact_step; try (split_if; try excluded)).

(* Functions whose calls are run, for one proof. *)
Ltac inline i := let H := fresh "Inline" in assert (H : inlined i) by constructor.
Ltac inline_terms :=
  inline (term_header "Term::variable" 0); inline (term_header "Term::literal" 0);
  inline (term_header "Term::primitive" 0); inline (term_header "Term::float_literal" 0);
  inline (term_header "Term::float_primitive" 0); inline (type_header "Type::floating" 0).
Ltac inline_props :=
  inline (prop_header "Proposition::equality" 0); inline (prop_header "Proposition::for_all" 0);
  inline (prop_header "Proposition::implication" 0); inline (prop_header "Proposition::disjunction" 0).

(* Constants of the source as the model's names, so that specifications
   apply to them. *)
Ltac named_consts :=
  let ef := constr:(E_FloatOp) in let ep := constr:(E_PrimOp) in
  repeat match goal with
  | |- context [VEnum ef ?z] => literal z;
      let o := eval vm_compute in (fop_of (Z.to_nat z)) in
      lazymatch o with Some ?o => change (VEnum ef z) with (VEnum ef (Z.of_nat (fop_number o))) end
  | |- context [VEnum ep ?z] => literal z;
      let o := eval vm_compute in (op_of (Z.to_nat z)) in
      lazymatch o with Some ?o => change (VEnum ep z) with (VEnum ep (Z.of_nat (op_number o))) end
  | |- context [VInt (KI 32) ?z] => lazymatch z with 0%Z => idtac | 1%Z => idtac | 2%Z => idtac end;
      let n := eval vm_compute in (Z.to_nat z) in change (VInt (KI 32) z) with (VInt (KI 32) (Z.of_nat n))
  end.

Ltac close := leave; unfold yields; reflexivity.
(* A reference parameter, as the object of the caller it reads. *)
Ltac references := repeat match goal with H : gives _ (RLoc _) _ |- _ => cbn [gives] in H end.

(* Bounds of the trees the tables build. *)
Lemma nzero_fits : forall F, fits_word (nzero_bits F).
Proof. intros []; unfold fits_word, nzero_bits; lia. Qed.
Lemma one_fits : forall F, fits_word (one_bits F).
Proof. intros []; unfold fits_word, one_bits; lia. Qed.
Lemma min_fits : forall w, int_ok w = true -> fits_wide (min_int w true).
Proof.
  intros w H. unfold int_ok in H. apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1, H2.
  unfold fits_wide, min_int. pose proof (Z.pow_le_mono_r 2 (Z.of_nat w - 1) 126 ltac:(lia) ltac:(lia)).
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat w - 1) ltac:(lia) ltac:(lia)). numerals. lia.
Qed.
Ltac row_fits :=
  unfold FloatFacts.f1, FloatFacts.f2, FloatFacts.is1, FloatFacts.is0, FloatFacts.all1, FloatFacts.all2, FloatFacts.all3,
    FloatFacts.fin, FloatFacts.fle, FloatFacts.flt, FloatFacts.mono, IntFacts.is1, IntFacts.is0, IntFacts.sall2,
    IntFacts.sall3, IntFacts.slit, IntFacts.sp, u1 in *;
  cbn [fold_right ty_fits term_fits prop_fits every fst snd] in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split;
  first [ exact Logic.I | assumption | apply nzero_fits | apply one_fits | apply min_fits; assumption
        | unfold fits_byte, fits_width, fits_index, fits_size, fits_wide, fits_long, fits_word in *; numerals; lia ].
#[local] Hint Extern 3 (term_fits _) => row_fits : kernel_specs.
#[local] Hint Extern 3 (prop_fits _) => row_fits : kernel_specs.
#[local] Hint Extern 3 (term_fits _) => row_fits : copies.
#[local] Hint Extern 3 (prop_fits _) => row_fits : copies.
#[local] Hint Extern 1 (fits_type (encode_native_type _)) => apply ty_fits_iff; fits_tac : kernel_specs.


(* The kernel's integer types of the model's. *)
Lemma machine_signed : forall w s, machine w (sign_number s) = int_ok w.
Proof. intros w []; unfold machine; cbn [sign_number Nat.ltb Nat.leb]; apply andb_true_r. Qed.
Lemma supported_signed : forall w s, supported_int w (sign_number s) = int_ty_ok w s.
Proof.
  intros w s. unfold supported_int, unbounded, int_ty_ok. rewrite machine_signed.
  destruct s; cbn [sign_number Nat.eqb]; rewrite ?andb_true_r, ?andb_false_r; reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* Factories of term.hpp that the tables call on trees of the model.         *)

Lemma term_literal_spec : forall refuse fuel a b w s k v M n,
  below n M -> gives M a (V_int w s) -> gives M b (VInt k v) -> fits_width w -> fits_wide v ->
  pure (kernel refuse fuel (term_header "Term::literal" 0) [a; b]) M n (yields (enc_of_term (Lit w s v))) only_allocation.
Proof. intros refuse fuel a b w s k v M n B A1 A2 W V. numerals. enter. unfold pure. fact_run. all: close. Qed.
#[export] Hint Resolve term_literal_spec : kernel_specs.

(* ------------------------------------------------------------------------ *)
(* int_facts.cpp.                                                            *)

Lemma int_var_spec : forall refuse fuel a k i M n,
  below n M -> gives M a (VInt k (Z.of_nat i)) -> fits_index i ->
  pure (kernel refuse fuel (ints "var" 0) [a]) M n (yields (enc_of_term (Var i))) only_allocation.
Proof. intros refuse fuel a k i M n B A I. numerals. enter. inline_terms. unfold pure. fact_run. all: close. Qed.
Lemma int_p2_spec : forall refuse fuel a b c d o w s x y M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat (op_number o))) -> gives M (RLoc b) (V_int w s) ->
  gives M c (enc_of_term x) -> gives M d (enc_of_term y) -> fits_width w -> term_fits x -> term_fits y ->
  pure (kernel refuse fuel (ints "p2" 0) [a; RLoc b; c; d]) M n (yields (enc_of_term (Prim o w s [x; y]))) only_allocation.
Proof. intros refuse fuel a b c d o w s x y M n B A1 A2 A3 A4 W X Y. references. numerals. enter. inline_terms. unfold pure. fact_run. all: close. Qed.
Lemma int_is1_spec : forall refuse fuel a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse fuel (ints "is1" 0) [a]) M n (yields (enc_of_prop (IntFacts.is1 t))) only_allocation.
Proof. intros refuse fuel a t M n B A T. enter. inline_terms. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma int_is0_spec : forall refuse fuel a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse fuel (ints "is0" 0) [a]) M n (yields (enc_of_prop (IntFacts.is0 t))) only_allocation.
Proof. intros refuse fuel a t M n B A T. enter. inline_terms. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma int_implies_spec : forall refuse fuel a b P Q M n,
  below n M -> gives M a (enc_of_prop P) -> gives M b (enc_of_prop Q) -> prop_fits P -> prop_fits Q ->
  pure (kernel refuse fuel (ints "implies" 0) [a; b]) M n (yields (enc_of_prop (PImp P Q))) only_allocation.
Proof. intros refuse fuel a b P Q M n B A1 A2 H1 H2. enter. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma int_all2_spec : forall refuse fuel a b w s P M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop P) -> fits_width w -> prop_fits P ->
  pure (kernel refuse fuel (ints "all2" 0) [RLoc a; b]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) P)))) only_allocation.
Proof. intros refuse fuel a b w s P M n B A1 A2 W H. references. numerals. enter. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma int_all3_spec : forall refuse fuel a b w s P M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop P) -> fits_width w -> prop_fits P ->
  pure (kernel refuse fuel (ints "all3" 0) [RLoc a; b]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) (PAll (TInt w s) P))))) only_allocation.
Proof.
  intros refuse fuel a b w s P M n B A1 A2 W H. references. numerals. enter. inline_props. inline (ints "all2" 0).
  unfold pure. fact_run. all: close.
Qed.
#[export] Hint Resolve int_var_spec int_p2_spec int_is1_spec int_is0_spec int_implies_spec int_all2_spec int_all3_spec
  : kernel_specs.

Lemma quotient_product_fits_spec : forall refuse fuel a b w s P M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop P) -> fits_width w -> prop_fits P ->
  pure (kernel refuse fuel (ints "quotient_product_fits" 0) [RLoc a; b]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s)
       (PImp P (IntFacts.is1 (Prim MulFits w s [Prim OQuot w s [Var 1; Var 0]; Var 0]))))))) only_allocation.
Proof.
  intros refuse fuel a b w s P M n B A1 A2 W H. references. numerals. enter. inline_props. inline (ints "implies" 0). inline (ints "all2" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
Lemma toward_zero_spec : forall refuse fuel a b c w s S T M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop S) -> gives M c (enc_of_prop T) ->
  fits_width w -> prop_fits S -> prop_fits T ->
  pure (kernel refuse fuel (ints "toward_zero" 0) [RLoc a; b; c]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) (PAll (TInt w s)
       (PImp S (PImp T (PImp (IntFacts.is1 (Prim MulFits w s [Var 1; Var 0])) (IntFacts.is1 (Prim MulFits w s [Var 2; Var 0])))))))))) only_allocation.
Proof.
  intros refuse fuel a b c w s S T M n B A1 A2 A3 W H1 H2. references. numerals. enter. inline_props.
  inline (ints "implies" 0). inline (ints "all2" 0). inline (ints "all3" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
Lemma antitone_spec : forall refuse fuel a b c d w s S x y M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop S) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> fits_width w -> prop_fits S -> term_fits x -> term_fits y ->
  pure (kernel refuse fuel (ints "antitone" 0) [RLoc a; b; c; d]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) (PAll (TInt w s)
       (PImp S (PImp (IntFacts.is1 (Prim OLt w s [Lit w s 0; Var 1])) (PImp (IntFacts.is1 (Prim OLe w s [Var 1; Var 0]))
          (IntFacts.is1 (Prim OLe w s [x; y])))))))))) only_allocation.
Proof.
  intros refuse fuel a b c d w s S x y M n B A1 A2 A3 A4 W H X Y. references. numerals. enter. inline_terms. inline_props.
  inline (ints "p2" 0). inline (ints "is1" 0). inline (ints "implies" 0). inline (ints "all2" 0). inline (ints "all3" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
#[export] Hint Resolve quotient_product_fits_spec toward_zero_spec antitone_spec : kernel_specs.

(* The model's table at the shapes of types it has no row for. *)
Lemma lowest_signed : forall w, int_ok w = true -> lowest_value w (sign_number true) = min_int w true.
Proof. intros w H. unfold lowest_value, min_int. rewrite machine_signed, H. reflexivity. Qed.
Lemma int_row_unsupported : forall k w, int_ok w = false -> int_row k [TInt w true] = None.
Proof. intros k w H. destruct k as [|[|[|[|[|[|k]]]]]]; cbn [int_row]; rewrite ?H; reflexivity. Qed.

Lemma prec_range : forall F, 24 <= prec_nat F <= 53.
Proof. intros []; cbn; lia. Qed.

(* k is one of the first bound numbers, each closed by tac, or none (base). *)
Ltac enumerate k bound tac base :=
  lazymatch bound with
  | O => base
  | S ?b => destruct k as [|k]; [tac | enumerate k b tac base]
  end.
Ltac contradicted := exfalso; match goal with H : (Z.of_nat _ <> _)%Z |- _ => apply H; reflexivity end.
(* The row a case of the switch builds. *)
Ltac known_row :=
  match goal with e : Z.of_nat ?k = ?c |- _ =>
    literal c; let c' := eval vm_compute in (Z.to_nat c) in let H := fresh in assert (H : k = c') by lia; subst k end.
Ltac row_conditions :=
  repeat match goal with
  | D : machine _ (sign_number _) = _ |- _ => rewrite machine_signed in D
  | D : supported_int _ (sign_number _) = _ |- _ => rewrite supported_signed in D
  end;
  repeat match goal with D : ?c = ?b |- context [?c] => lazymatch b with true => idtac | false => idtac end; rewrite D end;
  repeat match goal with
  | |- context [Nat.leb ?a ?b] =>
      first [ replace (Nat.leb a b) with true by (symmetry; apply Nat.leb_le; lia)
            | replace (Nat.leb a b) with false by (symmetry; apply Nat.leb_gt; lia) ]
  end;
  cbn [andb orb].
Ltac row_close :=
  leave; split;
  [ unfold enc_optional_prop; cbn [float_row int_row]; row_conditions; rewrite ?lowest_signed by assumption; reflexivity
  | cbn [float_row int_row]; row_conditions; row_fits ].
Ltac no_row := leave; split; [reflexivity | exact Logic.I].

Lemma int_row_spec : forall refuse fuel a b k ts M n,
  below n M -> gives M a (V_index k) -> shown M b (map enc_ty ts) -> fits_index k -> fits_size (List.length ts) ->
  every ty_fits ts ->
  pure (kernel refuse fuel (ints "int_row" 0) [a; b]) M n (fitting_row (int_row k ts)) only_allocation.
Proof.
  intros refuse fuel a b k ts M n B A Sh K S W. numerals.
  destruct ts as [|T ts]; [|cbn [every] in W; destruct W as [WT W]].
  2: destruct T as [w [|]|i us|U x|F]; destruct ts as [|T' ts].
  all: try match goal with WT : ty_fits (TInt ?w _) |- _ =>
         pose proof WT as Ww; cbn [ty_fits] in Ww; pose proof (value_bounds w (sign_number true)) end.
  all: enter; named_consts; unfold pure; fact_run.
  all: try solve [unfold fits_size in *; cbn [List.length] in *; lia].
  all: try solve [leave; split; [destruct k as [|[|[|[|[|[|k]]]]]]; reflexivity | destruct k as [|[|[|[|[|[|k]]]]]]; exact Logic.I]].
  all: try solve [leave; rewrite int_row_unsupported by (rewrite <- (machine_signed w true); assumption); split; [reflexivity | exact Logic.I]].
  all: try (known_row; row_close).
  all: leave; rewrite int_row_beyond by (unfold int_rows; enumerate k 6 contradicted lia); split; [reflexivity | exact Logic.I].
Qed.
#[export] Hint Resolve int_row_spec : kernel_specs.

(* ------------------------------------------------------------------------ *)
(* float_facts.cpp.                                                          *)

Lemma float_var_spec : forall refuse fuel a k i M n,
  below n M -> gives M a (VInt k (Z.of_nat i)) -> fits_index i ->
  pure (kernel refuse fuel (floats "var" 0) [a]) M n (yields (enc_of_term (Var i))) only_allocation.
Proof. intros refuse fuel a k i M n B A I. numerals. enter. inline_terms. unfold pure. fact_run. all: close. Qed.
Lemma float_f1_spec : forall refuse fuel a b c o F x M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  gives M c (enc_of_term x) -> term_fits x ->
  pure (kernel refuse fuel (floats "f1" 0) [a; b; c]) M n (yields (enc_of_term (FloatFacts.f1 o F x))) only_allocation.
Proof. intros refuse fuel a b c o F x M n B A1 A2 A3 X. enter. inline_terms. unfold pure. fact_run. all: close. Qed.
Lemma float_f2_spec : forall refuse fuel a b c d o F x y M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  gives M c (enc_of_term x) -> gives M d (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (kernel refuse fuel (floats "f2" 0) [a; b; c; d]) M n (yields (enc_of_term (FloatFacts.f2 o F x y))) only_allocation.
Proof. intros refuse fuel a b c d o F x y M n B A1 A2 A3 A4 X Y. enter. inline_terms. unfold pure. fact_run. all: close. Qed.
Lemma float_is1_spec : forall refuse fuel a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse fuel (floats "is1" 0) [a]) M n (yields (enc_of_prop (FloatFacts.is1 t))) only_allocation.
Proof. intros refuse fuel a t M n B A T. enter. inline_terms. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma float_is0_spec : forall refuse fuel a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse fuel (floats "is0" 0) [a]) M n (yields (enc_of_prop (FloatFacts.is0 t))) only_allocation.
Proof. intros refuse fuel a t M n B A T. enter. inline_terms. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma float_implies_spec : forall refuse fuel a b P Q M n,
  below n M -> gives M a (enc_of_prop P) -> gives M b (enc_of_prop Q) -> prop_fits P -> prop_fits Q ->
  pure (kernel refuse fuel (floats "implies" 0) [a; b]) M n (yields (enc_of_prop (PImp P Q))) only_allocation.
Proof. intros refuse fuel a b P Q M n B A1 A2 H1 H2. enter. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma float_all1_spec : forall refuse fuel a b F P M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_prop P) -> prop_fits P ->
  pure (kernel refuse fuel (floats "all1" 0) [a; b]) M n (yields (enc_of_prop (FloatFacts.all1 F P))) only_allocation.
Proof. intros refuse fuel a b F P M n B A1 A2 H. enter. inline_terms. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma float_all2_spec : forall refuse fuel a b F P M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_prop P) -> prop_fits P ->
  pure (kernel refuse fuel (floats "all2" 0) [a; b]) M n (yields (enc_of_prop (FloatFacts.all2 F P))) only_allocation.
Proof.
  intros refuse fuel a b F P M n B A1 A2 H. enter. inline_terms. inline_props. inline (floats "all1" 0).
  unfold pure. fact_run. all: close.
Qed.
Lemma float_all3_spec : forall refuse fuel a b F P M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_prop P) -> prop_fits P ->
  pure (kernel refuse fuel (floats "all3" 0) [a; b]) M n (yields (enc_of_prop (FloatFacts.all3 F P))) only_allocation.
Proof.
  intros refuse fuel a b F P M n B A1 A2 H. enter. inline_terms. inline_props. inline (floats "all1" 0). inline (floats "all2" 0).
  unfold pure. fact_run. all: close.
Qed.
#[export] Hint Resolve float_var_spec float_f1_spec float_f2_spec float_is1_spec float_is0_spec float_implies_spec
  float_all1_spec float_all2_spec float_all3_spec : kernel_specs.

Lemma float_fin_spec : forall refuse fuel a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_term x) -> term_fits x ->
  pure (kernel refuse fuel (floats "fin" 0) [a; b]) M n (yields (enc_of_prop (FloatFacts.fin F x))) only_allocation.
Proof.
  intros refuse fuel a b F x M n B A1 A2 X. enter. inline_terms. inline_props. inline (floats "f1" 0). inline (floats "is1" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
Lemma float_fle_spec : forall refuse fuel a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_term x) -> gives M c (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (kernel refuse fuel (floats "fle" 0) [a; b; c]) M n (yields (enc_of_prop (FloatFacts.fle F x y))) only_allocation.
Proof.
  intros refuse fuel a b c F x y M n B A1 A2 A3 X Y. enter. inline_terms. inline_props. inline (floats "f2" 0). inline (floats "is1" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
Lemma float_flt_spec : forall refuse fuel a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_term x) -> gives M c (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (kernel refuse fuel (floats "flt" 0) [a; b; c]) M n (yields (enc_of_prop (FloatFacts.flt F x y))) only_allocation.
Proof.
  intros refuse fuel a b c F x y M n B A1 A2 A3 X Y. enter. inline_terms. inline_props. inline (floats "f2" 0). inline (floats "is1" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
#[export] Hint Resolve float_fin_spec float_fle_spec float_flt_spec : kernel_specs.

(* The encodings of +0, -0 and 1, and the precision. *)
Ltac format_close F := leave; unfold yields; destruct F; cbn [fmt_number] in *; first [reflexivity | exfalso; lia].
Lemma float_zero_spec : forall refuse fuel a F M n,
  below n M -> gives M a (V_fmt F) ->
  pure (kernel refuse fuel (floats "zero" 0) [a]) M n (yields (enc_of_term (FLit F 0))) only_allocation.
Proof. intros refuse fuel a F M n B A. enter. inline_terms. unfold pure. fact_run. all: close. Qed.
Lemma float_negative_zero_spec : forall refuse fuel a F M n,
  below n M -> gives M a (V_fmt F) ->
  pure (kernel refuse fuel (floats "negative_zero" 0) [a]) M n (yields (enc_of_term (FLit F (nzero_bits F)))) only_allocation.
Proof. intros refuse fuel a F M n B A. enter. inline_terms. unfold pure. fact_run. all: format_close F. Qed.
Lemma float_one_spec : forall refuse fuel a F M n,
  below n M -> gives M a (V_fmt F) ->
  pure (kernel refuse fuel (floats "one" 0) [a]) M n (yields (enc_of_term (FLit F (one_bits F)))) only_allocation.
Proof. intros refuse fuel a F M n B A. enter. inline_terms. unfold pure. fact_run. all: format_close F. Qed.
Lemma float_precision_spec : forall refuse fuel a F M n,
  below n M -> gives M a (V_fmt F) ->
  pure (kernel refuse fuel (floats "precision" 0) [a]) M n (yields (VInt (KU 16) (Z.of_nat (prec_nat F)))) only_allocation.
Proof. intros refuse fuel a F M n B A. enter. unfold pure. fact_run. all: format_close F. Qed.
#[export] Hint Resolve float_zero_spec float_negative_zero_spec float_one_spec float_precision_spec : kernel_specs.

(* mono, for its zero, one and two premises: the list is braced at each call. *)
Ltac mono_proof :=
  enter; inline_terms; inline_props; inline (floats "implies" 0); inline (floats "fle" 0); inline (floats "f2" 0);
  inline (floats "is1" 0); inline (floats "all1" 0); inline (floats "all2" 0); inline (floats "all3" 0);
  named_consts; unfold pure; fact_run; close.
Lemma float_mono0_spec : forall refuse fuel a c d F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) -> gives M d (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (kernel refuse fuel (floats "mono" 0) [a; RVal (VInit []); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [] x y))) only_allocation.
Proof. intros refuse fuel a c d F x y M n B A1 A3 A4 X Y. mono_proof. Qed.
Lemma float_mono1_spec : forall refuse fuel a c d F P x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> prop_fits P -> term_fits x -> term_fits y ->
  pure (kernel refuse fuel (floats "mono" 0) [a; RVal (VInit [enc_of_prop P]); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [P] x y))) only_allocation.
Proof. intros refuse fuel a c d F P x y M n B A1 A3 A4 H X Y. mono_proof. Qed.
Lemma float_mono2_spec : forall refuse fuel a c d F P Q x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> prop_fits P -> prop_fits Q -> term_fits x -> term_fits y ->
  pure (kernel refuse fuel (floats "mono" 0) [a; RVal (VInit [enc_of_prop P; enc_of_prop Q]); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [P; Q] x y))) only_allocation.
Proof. intros refuse fuel a c d F P Q x y M n B A1 A3 A4 H1 H2 X Y. mono_proof. Qed.
#[export] Hint Resolve float_mono0_spec float_mono1_spec float_mono2_spec : kernel_specs.


Lemma negation_keeps_spec : forall refuse fuel a b o F M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  pure (kernel refuse fuel (floats "negation_keeps" 0) [a; b]) M n
    (yields (enc_of_prop (FloatFacts.all1 F (PEq u1 (FloatFacts.f1 o F (FloatFacts.f1 FNeg F (Var 0))) (FloatFacts.f1 o F (Var 0))))))
    only_allocation.
Proof.
  intros refuse fuel a b o F M n B A1 A2. enter. inline_terms. inline_props. inline (floats "all1" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
Lemma nan_operand_spec : forall refuse fuel a b c o F k i M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) -> gives M c (VInt k (Z.of_nat i)) ->
  fits_index i ->
  pure (kernel refuse fuel (floats "nan_operand" 0) [a; b; c]) M n
    (yields (enc_of_prop (FloatFacts.all2 F (PImp (FloatFacts.is1 (FloatFacts.f1 IsNan F (Var i)))
       (FloatFacts.is1 (FloatFacts.f1 IsNan F (FloatFacts.f2 o F (Var 1) (Var 0)))))))) only_allocation.
Proof. intros refuse fuel a b c o F k i M n B A1 A2 A3 I. numerals. enter. named_consts. unfold pure. fact_run. all: close. Qed.
Lemma finite_not_nan_spec : forall refuse fuel a b o F M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  pure (kernel refuse fuel (floats "finite_not_nan" 0) [a; b]) M n
    (yields (enc_of_prop (FloatFacts.all2 F (PImp (FloatFacts.is1 (FloatFacts.f1 IsFinite F (Var 1)))
       (PImp (FloatFacts.is1 (FloatFacts.f1 IsFinite F (Var 0)))
          (FloatFacts.is0 (FloatFacts.f1 IsNan F (FloatFacts.f2 o F (Var 1) (Var 0))))))))) only_allocation.
Proof. intros refuse fuel a b o F M n B A1 A2. enter. named_consts. unfold pure. fact_run. all: close. Qed.
#[export] Hint Resolve negation_keeps_spec nan_operand_spec finite_not_nan_spec : kernel_specs.


Lemma float_row_at_spec : forall refuse fuel a b k F M n,
  below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> fits_index k ->
  pure (kernel refuse fuel (floats "float_row_at" 0) [a; b]) M n (fitting_row (float_row k [TFloat F])) only_allocation.
Proof.
  intros refuse fuel a b k F M n B A1 A2 K. numerals. enter.
  inline (type_header "Type::floating" 0). inline_props.
  inline (floats "all1" 0). inline (floats "all2" 0). inline (floats "all3" 0). inline (floats "implies" 0).
  named_consts. unfold pure. fact_run.
  all: try (known_row; row_close).
  all: leave; let L := fresh in destruct (Nat.lt_ge_cases k 51) as [L|L];
    [ enumerate k 51 ltac:(first [contradicted | split; [reflexivity | exact Logic.I]]) ltac:(exfalso; lia)
    | rewrite float_row_beyond by (unfold float_rows; lia); split; [reflexivity | exact Logic.I] ].
Qed.

(* The rows that name an integer type are 15, 16 and 50. *)
Lemma float_row_pair_other : forall k F w s, k <> 15 -> k <> 16 -> k <> 50 -> float_row k [TFloat F; TInt w s] = None.
Proof.
  intros k F w s H15 H16 H50. destruct (Nat.lt_ge_cases k 51) as [L|L]; [|apply float_row_beyond; exact L].
  enumerate k 51 ltac:(first [reflexivity | exfalso; lia]) ltac:(exfalso; lia).
Qed.
(* No row for a first type that is not a float type, for a float type and a
   second one that is not an integer type, or for more than two types. *)
Lemma float_row_not_float : forall k ts, match ts with TFloat _ :: _ => False | _ => True end -> float_row k ts = None.
Proof.
  intros k ts H. destruct (Nat.lt_ge_cases k 51) as [L|L]; [|apply float_row_beyond; exact L].
  destruct ts as [|[] rest]; try contradiction; enumerate k 51 reflexivity ltac:(exfalso; lia).
Qed.
Lemma float_row_pair : forall k F T, match T with TInt _ _ => False | _ => True end -> float_row k [TFloat F; T] = None.
Proof.
  intros k F T H. destruct (Nat.lt_ge_cases k 51) as [L|L]; [|apply float_row_beyond; exact L].
  destruct T; try contradiction; enumerate k 51 reflexivity ltac:(exfalso; lia).
Qed.
Lemma float_row_long : forall k F T U rest, float_row k (TFloat F :: T :: U :: rest) = None.
Proof.
  intros k F T U rest. destruct (Nat.lt_ge_cases k 51) as [L|L]; [|apply float_row_beyond; exact L].
  enumerate k 51 ltac:(destruct T; reflexivity) ltac:(exfalso; lia).
Qed.

Lemma float_row_from_spec : forall refuse fuel a b c k F w s M n,
  below n M -> gives M a (V_index k) -> gives M b (V_fmt F) -> gives M (RLoc c) (V_int w s) -> fits_index k -> fits_width w ->
  pure (kernel refuse fuel (floats "float_row_from" 0) [a; b; RLoc c]) M n
    (fitting_row (float_row k [TFloat F; TInt w s])) only_allocation.
Proof.
  intros refuse fuel a b c k F w s M n B A1 A2 A3 K W. references. pose proof (prec_range F). numerals. enter. inline_terms. inline_props.
  inline (floats "is1" 0). inline (floats "implies" 0).
  named_consts. unfold pure. fact_run.
  all: try (known_row; row_close).
  all: leave; rewrite float_row_pair_other by (intros ->; contradicted); split; [reflexivity | exact Logic.I].
Qed.
#[export] Hint Resolve float_row_at_spec float_row_from_spec : kernel_specs.

(* A width of an integer type, as the bounds lemmas read it. *)
Ltac widths :=
  repeat match goal with H : ty_fits (TInt ?w _) |- _ =>
    lazymatch goal with _ : fits_width w |- _ => fail | _ => let Ww := fresh "Ww" in pose proof H as Ww; cbn [ty_fits] in Ww end
  end.
Lemma float_row_spec : forall refuse fuel a b k ts M n,
  below n M -> gives M a (V_index k) -> shown M b (map enc_ty ts) -> fits_index k -> fits_size (List.length ts) ->
  every ty_fits ts ->
  pure (kernel refuse fuel (floats "float_row" 0) [a; b]) M n (fitting_row (float_row k ts)) only_allocation.
Proof.
  intros refuse fuel a b k ts M n B A Sh K S W. numerals.
  destruct ts as [|[w s|i us|U x|F] [|[w' s'|i' us'|U' x'|F'] [|T'' ts]]]; cbn [every] in W;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; widths;
    enter; named_consts; unfold pure; fact_run.
  all: try solve [unfold fits_size in *; cbn [List.length] in *; lia].
  all: leave; first
    [ split; [reflexivity | assumption]
    | rewrite float_row_not_float by exact Logic.I; split; [reflexivity | exact Logic.I]
    | rewrite float_row_long; split; [reflexivity | exact Logic.I]
    | rewrite float_row_pair by exact Logic.I; split; [reflexivity | exact Logic.I]
    | rewrite float_row_pair_other by (intros ->; contradicted); split; [reflexivity | exact Logic.I]
    | known_row; split; [reflexivity | exact Logic.I]
    | exfalso; destruct F; cbn [fmt_number] in *; lia ].
Qed.
#[export] Hint Resolve float_row_spec : kernel_specs.

(* ------------------------------------------------------------------------ *)
(* The promises of NativeKernelInterface, for a vector of the caller or a span
   over one.                                                                 *)

Definition shown_row_refines (i : positive) (row : nat -> list ty -> option prop) : Prop :=
  forall refuse fuel a b k ts M n,
  below n M -> gives M a (V_index k) -> shown M b (map enc_ty ts) ->
  fits_index k -> fits_size (List.length ts) -> every ty_fits ts ->
  pure (kernel refuse fuel i [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some P => prop_fits P /\ row k ts = Some P | None => True end) only_allocation.

Lemma fitting_row_refines : forall i row,
  (forall refuse fuel a b k ts M n, below n M -> gives M a (V_index k) -> shown M b (map enc_ty ts) -> fits_index k ->
     fits_size (List.length ts) -> every ty_fits ts -> pure (kernel refuse fuel i [a; b]) M n (fitting_row (row k ts)) only_allocation) ->
  shown_row_refines i row.
Proof.
  intros i row H refuse fuel a b k ts M n B A Sh K S W. eapply wp_mono; [apply H; eauto | | ]; [|auto].
  intros t r (E & N & R & F). split; [exact E | split; [exact N|]]. exists (row k ts). split; [exact R|].
  destruct (row k ts); [split; [exact F | reflexivity] | exact Logic.I].
Qed.
Theorem float_row_shown_refines : shown_row_refines (float_fact_function "float_row" 0) float_row.
Proof. apply fitting_row_refines. exact float_row_spec. Qed.
Theorem int_row_shown_refines : shown_row_refines (int_fact_function "int_row" 0) int_row.
Proof. apply fitting_row_refines. exact int_row_spec. Qed.
