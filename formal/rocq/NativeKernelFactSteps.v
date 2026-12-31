(* The steps that the proofs of the kernel's tables and of its float terms take
   besides NativeKernelLogic's: spans, lists in braces, switches on integers,
   loops over a local vector, and calls whose arguments were built in place. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxOperands NativeCxxOrder NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes.
From CppL Require NativeCxxUnitRules.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Abbreviation term_header name nth := ltac:(function_number "kernel/include/cppl/kernel/term.hpp" name nth) (only parsing).
Abbreviation prop_header name nth := ltac:(function_number "kernel/include/cppl/kernel/proposition.hpp" name nth) (only parsing).
Abbreviation type_header name nth := ltac:(function_number "kernel/include/cppl/kernel/types.hpp" name nth) (only parsing).
Abbreviation V_fmt F := (VEnum E_FloatFormat (Z.of_nat (fmt_number F))) (only parsing).

(* ------------------------------------------------------------------------ *)
(* Spans.                                                                    *)

(* The objects a span shows, inside the vector it views. *)
Definition window (before vs after : list value) : list value := before ++ vs ++ after.
Arguments window : simpl never.
Lemma window_nth : forall before vs after i v, nth_error vs i = Some v ->
  nth_error (window before vs after) (List.length before + i) = Some v.
Proof.
  intros before vs after i v N. unfold window. rewrite nth_error_app2 by lia.
  replace (List.length before + i - List.length before) with i by lia.
  rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact N.
Qed.
(* A span parameter: whatever the argument is, a span over a vector that is
   there for the whole call. A temporary vector is a cell of the call. *)
Lemma pure_spanned : forall refuse layout a vs (k : value -> exec rv) M n P X,
  below n M -> shows M a vs ->
  (forall M' n' p t before after, below n' M' -> n <= n' -> extends M M' ->
     fetch M' p = Some (VVec t (window before vs after)) ->
     pure (k (VSpan p (List.length before) (List.length vs))) M' n' P X) ->
  pure (spanned a (fun r => v <- into refuse layout RSpan r ; k v)) M n P X.
Proof.
  intros refuse layout a vs k M n P X B Sh K.
  assert (Vector : forall M' n' p t, below n' M' -> n <= n' -> extends M M' -> fetch M' p = Some (VVec t vs) ->
    pure (v <- into refuse layout RSpan (RLoc p) ; k v) M' n' P X).
  { intros M' n' p t B' L X' F. unfold pure, into. cbv beta iota. apply wp_chain, wp_chain.
    eapply wp_load; [exact F | reflexivity|]. cbv beta iota. apply wp_chain.
    (* The interpreter takes the generation of the element place, retaining
       the path of the vector. No element is read, even for an empty span. *)
    unfold fetch in F. destruct (lookup (root p) M') as [c|] eqn:Lc; [|discriminate].
    destruct (current p c) eqn:C; [|discriminate].
    eapply wp_part_at; [exact Lc | exact C | ]. cbv beta. apply wp_ret.
    apply (K M' n' (Place (root p) (version (extend (generation c) p (PIdx 0))) (path p)) t [] []);
      [exact B' | exact L | exact X'|]. unfold window. rewrite app_nil_r. cbn [app].
    unfold fetch. cbn [root version path extend is_dynamic]. rewrite Lc.
    match goal with |- context [current ?q c] => replace (current q c) with true; [exact F|] end.
    revert C. unfold current. cbn [version]. destruct (version p); intros C; [exact (eq_sym C) | symmetry; apply Nat.eqb_refl]. }
  destruct Sh as [(t & G) | (p & first & t & before & after & G & <- & F)]; destruct a as [v|q|q]; cbn [gives] in G;
    try contradiction; try subst v.
  - unfold spanned. cbv beta iota. apply pure_cell; [exact B|]. intros M' p n' B' L X' F. eapply Vector; eauto.
  - eapply Vector; eauto using extends_refl.
  - unfold pure, spanned, into. cbv beta iota. apply wp_chain, wp_chain. unfold obtain. cbv beta iota. apply wp_ret. cbv beta.
    apply wp_ret. eapply K; eauto using extends_refl.
  - unfold pure, spanned, into. cbv beta iota. apply wp_chain, wp_chain. eapply wp_load; [exact G | reflexivity|].
    cbv beta iota. apply wp_ret. eapply K; eauto using extends_refl.
Qed.
Lemma shows_extends : forall M M' a vs, shows M a vs -> extends M M' -> shows M' a vs.
Proof.
  intros M M' a vs [(t & G) | (p & first & t & before & after & G & L & F)] X.
  - left. exists t. eapply gives_extends; eauto.
  - right. exists p, first, t, before, after. split; [eapply gives_extends; eauto | split; [exact L | eapply fetch_extends; eauto]].
Qed.
Lemma wp_span_element : forall M p t before vs after i k v (Q : state -> place -> Prop) E s,
  fetch M p = Some (VVec t (window before vs after)) -> extends M (memory s) ->
  k = List.length before + i -> nth_error vs i = Some v ->
  (forall q, fetch M q = Some v -> root q = root p -> Q s q) -> wp (part p (PIdx k)) Q E s.
Proof.
  intros M p t before vs after i k v Q E s F X -> N K.
  eapply wp_part; [exact F | exact X | cbn [step_get]; exact (window_nth _ _ _ _ _ N) | exact K].
Qed.
(* An element of a span, at the place that the loop over the span gives it. *)
Lemma fetch_window : forall M p t before vs after i k d,
  fetch M p = Some (VVec t (window before vs after)) -> i < List.length vs -> k = List.length before + i ->
  fetch M (Place (root p) (version p) (path p ++ [PIdx k])) = Some (nth i vs d).
Proof.
  intros M p t before vs after i k d F I ->. pose proof (nth_error_nth' vs d I) as N. unfold fetch in *. cbn [root version path].
  destruct (lookup (root p) M) as [c|]; [|discriminate]. unfold current in *. cbn [version].
  destruct (match version p with Some g => Nat.eqb g (generation c) | None => true end); [|discriminate].
  rewrite path_get_app, F. cbn [path_get step_get]. rewrite (window_nth _ _ _ _ _ N). reflexivity.
Qed.

(* An argument passed by value, followed as one path: `step` follows a copy that
   takes storage and one that does not. *)
Lemma wp_obtain_once : forall M refuse r v (Q : state -> value -> Prop) (E : state -> exception_kind -> Prop) N n,
  gives M r v -> extends M N -> proper v = true -> copying v = CopyOk ->
  (forall m, n <= m -> Q (State N m) v) -> (forall m e, n <= m -> only_allocation e -> E (State N m) e) ->
  wp (obtain refuse r) Q E (State N n).
Proof. intros M refuse r v Q E N n G X P C HQ HE. eapply wp_obtain; eauto. Qed.
Ltac obtain_once :=
  lazymatch goal with |- wp (obtain _ ?r) _ _ _ =>
    is_var r;
    first [ eapply wp_obtain_scalar; [gives_here | cbn [memory]; extends_tac | reflexivity | reflexivity | cbv beta iota]
          | let m := fresh "m" in let L := fresh "L" in let e := fresh "e" in let Ae := fresh "Ae" in
            eapply wp_obtain_once; [gives_here | extends_tac | reflexivity | copying_tac | intros m L | intros m e L Ae]; cbv beta iota ] end.

Lemma wp_initialize_known : forall refuse layout t v w (Q : state -> value -> Prop) E s,
  initialize refuse layout t v = ret w -> Q s w -> wp (initialize refuse layout t v) Q E s.
Proof. intros refuse layout t v w Q E s H K. rewrite H. apply wp_ret, K. Qed.
Lemma wp_initialize_vector : forall refuse layout u vs ds (Q : state -> value -> Prop) E s,
  initialize refuse layout (RVec u) (VInit vs) = (acquire refuse ds ;; ret (VVec u vs)) ->
  wp (acquire refuse ds ;; ret (VVec u vs)) Q E s -> wp (initialize refuse layout (RVec u) (VInit vs)) Q E s.
Proof. intros refuse layout u vs ds Q E s H K. rewrite H. exact K. Qed.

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
      [ first
          [ exfalso; lia
          | apply wp_switch_hit; [apply label_int_hit; [reflexivity | assumption] |];
            (* The labels passed before say nothing more. *)
            repeat match goal with N : z <> _ |- _ => clear N end ]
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
(* The member of an encoded object in the goal, as NativeKernelLogic's shapes. *)
Ltac shape :=
  cbn [enc_type_node enc_term_node enc_prop_node enc_certificate_node enc_evid_node];
  fold enc_type enc_term enc_prop enc_certificate enc_evid.
Ltac fact_extra :=
  lazymatch goal with
  | |- wp (part ?p (PIdx ?k)) _ _ _ =>
      first
        [ match goal with Fs : fetch ?M p = Some (VVec _ (window ?bf ?vs ?af)) |- _ =>
            first
              [ let i := lazymatch k with (List.length _ + ?i)%nat => i | _ => k end in
                eapply (wp_span_element M p _ bf vs af i k); [exact Fs | cbn [memory]; extends_tac | reflexivity | reflexivity |
                  let q := fresh "q" in let Fq := fresh "Fq" in let Rq := fresh "Rq" in intros q Fq Rq ] ] end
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
  | |- wp (kernel ?r ?i ?args) ?Q ?E ?s =>
      let args' := model_args args in modelled args'; change (wp (kernel r i args') Q E s);
      eapply wp_pure; [solve [eauto with kernel_specs] | result_tac; shape
                      | cbv beta; intros; try match goal with H : nothing _ |- _ => destruct H end]
  end.
(* A row: the model's, and in the kernel's bounds. *)
Definition fitting_row (o : option prop) (r : rv) : Prop :=
  r = RVal (enc_optional_prop o) /\ match o with Some P => prop_fits P | None => True end.
(* A row that a callee built, as the value it returns. *)
Ltac fitting_result :=
  match goal with Y : fitting_row _ ?r |- _ => is_var r; let Fr := fresh "Fr" in destruct Y as [Y Fr]; subst r end.
(* Reduce a class store's generation bump before another assignment uses
   the same cell. A suspended conditional duplicates the old generation
   in both branches, doubling the proof term on every assignment. *)
Ltac advance_generation :=
  lazymatch goal with
  | |- wp (store (negb (is_scalar (VObj _ _))) _ _) _ _ _ =>
      cbn [is_scalar negb]
  end.
(* A braced list tried alone after another operand's object is gone: what it
   gave is a list of objects, none of them moved from. step decides this for
   an object and for a place, not for a list. *)
Lemma copies_listed : forall v vs,
  copying v = CopyOk -> copying (VInit vs) = CopyOk -> copying (VInit (v :: vs)) = CopyOk.
Proof.
  intros v vs H K.
  change (copying (VInit (v :: vs))) with (match copying v with CopyOk => copying (VInit vs) | r => r end).
  rewrite H. exact K.
Qed.
Ltac copying_listed :=
  lazymatch goal with
  | |- copying (VInit []) = _ => reflexivity
  | |- copying (VInit (_ :: _)) = _ => apply copies_listed; [copying_tac | copying_listed]
  end.
Ltac whole_listed :=
  lazymatch goal with |- wp (NativeCxxOperands.read_whole (RVal (VInit ?vs))) _ _ _ =>
    apply NativeCxxOrder.wp_read_whole;
    [ cbn [NativeCxxOperands.readable]; unfold NativeCxxOperands.whole_value;
      let C := fresh "C" in assert (C : copying (VInit vs) = CopyOk) by copying_listed; rewrite C; reflexivity
    | cbv beta iota; try exact Logic.I ] end.
(* whole_listed comes last: it runs only where step has no answer. *)
(* All orders may deliver the same arguments and moved-from store at
   different counters. In that case the continuation needs proving once. *)
Lemma argument_result : forall A c us (k : list rv -> exec A) d s,
  in_any_order c us k d s = chain (in_any_order c us ret) k d s.
Proof.
  intros A c us k d s. unfold in_any_order.
  generalize (@nil (nat * rv)). generalize (ordered (List.length us) c (indexed 0 us)).
  intros xs. revert s. induction xs as [|[i u] xs IH]; intros s got.
  - cbn [each]. destruct (gathered (List.length us) 0 got); reflexivity.
  - cbn [each]. unfold chain. destruct (act u d s) as [[t r|t x| |]|]; try reflexivity.
    apply IH.
Qed.
Lemma wp_argument_result : forall E A us (k : list rv -> exec A) Q X M n M' args,
  wp (fun d s => in_any_order (NativeCxxPlatform.turn E (next s)) us ret d
    (State (memory s) (S (next s))))
    (fun t rs => memory t = M' /\ rs = args /\ S n <= next t) X (State M n) ->
  (forall j, S n <= j -> wp (k args) Q X (State M' j)) ->
  wp (fun d s => in_any_order (NativeCxxPlatform.turn E (next s)) us k d
    (State (memory s) (S (next s)))) Q X (State M n).
Proof.
  intros E A us k Q X M n M' args Run K.
  apply (NativeCxxUnitRules.wp_same _ (chain (fun d s =>
    in_any_order (NativeCxxPlatform.turn E (next s)) us ret d (State (memory s) (S (next s)))) k)).
  - intros d. symmetry. exact (argument_result _ (NativeCxxPlatform.turn E n) us k d (State M (S n))).
  - apply wp_chain. eapply wp_mono; [exact Run | |auto].
    intros [N j] rs [H [-> L]]. cbn [memory next] in *. subst N. apply K, L.
Qed.
Ltac fact_step :=
  first [advance_generation | fact_extra | fitting_result | copy_once | obtain_once | step | whole_listed
  | lazymatch goal with |- wp (fun d s => in_any_order _ _ _ d _) _ _ _ =>
      first [ eapply wp_argument_result;
        [ solve [evaluate_units; repeat (repeat fact_step; try (split_if; try (exfalso; congruence)));
            first [cbn [memory next]; split; [reflexivity | split; [reflexivity | lia]]
                  | leave; first [assumption | reflexivity] ] ]
        | let j := fresh "j" in let L := fresh "L" in intros j L; cbv beta iota ]
      | evaluate_units ]
    end ].
(* A branch the facts already exclude. *)
Ltac excluded :=
  exfalso;
  (* What the store holds and what remains to run do not matter here, and the
     decision procedures would read all of it. *)
  repeat match goal with
  | H : forall t a, _ -> ?K t a |- _ => clear H
  | K : state -> _ -> Prop |- _ => clear K
  | H : below _ _ |- _ => clear H
  | H : extends _ _ |- _ => clear H
  | H : inlined _ |- _ => clear H
  | H : fetch _ _ = _ |- _ => clear H
  | H : gives _ _ _ |- _ => clear H
  end;
  first [ congruence | lia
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
    IntFacts.sall3, IntFacts.slit, IntFacts.sp, IntFacts.iall2, IntFacts.iall3, IntFacts.ip, u1 in *;
  cbn [fold_right ty_fits term_fits prop_fits every fst snd] in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split;
  first [ exact Logic.I | assumption | apply nzero_fits | apply one_fits | apply min_fits; assumption
        | unfold fits_byte, fits_width, fits_index, fits_size, fits_wide, fits_long, fits_word in *; numerals; lia ].
#[export] Hint Extern 3 (term_fits _) => row_fits : kernel_specs.
#[export] Hint Extern 3 (prop_fits _) => row_fits : kernel_specs.
#[export] Hint Extern 3 (term_fits _) => row_fits : copies.
#[export] Hint Extern 3 (prop_fits _) => row_fits : copies.
#[export] Hint Extern 1 (fits_type (encode_native_type _)) => apply ty_fits_iff; fits_tac : kernel_specs.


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

Lemma term_literal_spec : forall refuse a b w s k v M n,
  below n M -> gives M a (V_int w s) -> gives M b (VInt k v) -> fits_width w -> fits_wide v ->
  pure (kernel refuse (term_header "Term::literal" 0) [a; b]) M n (yields (enc_of_term (Lit w s v))) only_allocation.
Proof. intros refuse a b w s k v M n B A1 A2 W V. numerals. enter. unfold pure. fact_run. all: close. Qed.
#[export] Hint Resolve term_literal_spec : kernel_specs.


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
Lemma lowest_signed : forall w, int_ok w = true -> lowest_value w (sign_number true) = min_int w true.
Proof. intros w H. unfold lowest_value, min_int. rewrite machine_signed, H. reflexivity. Qed.
Ltac row_close :=
  leave; split;
  [ unfold enc_optional_prop; cbn [float_row int_row]; row_conditions; rewrite ?lowest_signed by assumption; reflexivity
  | cbn [float_row int_row]; row_conditions; row_fits ].
Ltac no_row := leave; split; [reflexivity | exact Logic.I].

(* Parameters of which the last is a span. *)
Ltac span_parameters :=
  enter; repeat bind; eapply pure_spanned; [below_tac | eapply shows_extends; [eassumption | extends_tac] | ];
  let M' := fresh "M" in let n' := fresh "n" in let p := fresh "sp" in let t := fresh "st" in
  let bf := fresh "before" in let af := fresh "after" in
  let B := fresh "B" in let L := fresh "L" in let X := fresh "X" in let F := fresh "Fs" in
  intros M' n' p t bf af B L X F.

Lemma make_implication : forall E a b P Q M n,
  below n M -> gives M a (enc_of_prop P) -> gives M b (enc_of_prop Q) ->
  prop_fits P -> prop_fits Q ->
  pure (kernel E (prop_header "Proposition::implication" 0) [a; b]) M n
    (yields (enc_of_prop (PImp P Q))) only_allocation.
Proof.
  intros E a b P Q M n B A1 A2 H1 H2. enter. unfold pure. fact_run.
  all: close.
Qed.
