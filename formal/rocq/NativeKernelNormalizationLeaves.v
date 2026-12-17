(* normalize_impl of kernel/src/context.cpp: its leaves and the primitives. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes NativeKernelNormalizationSubstitute.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* normalize_impl: the step counter is an object of the caller.             *)

Lemma lookup_update_off : forall a c b M, b <> a -> lookup b (update a c M) = lookup b M.
Proof.
  intros a c b M Ne. induction M as [|[x d] M IH]; [reflexivity|]. cbn [update lookup].
  destruct (Nat.eqb_spec a x) as [->|Ax]; cbn [lookup].
  - destruct (Nat.eqb_spec b x); [congruence | reflexivity].
  - destruct (Nat.eqb b x); [reflexivity | exact IH].
Qed.
Lemma fetch_update_off : forall M p v a c, fetch M p = Some v -> root p <> a -> fetch (update a c M) p = Some v.
Proof. intros M p v a c F N. rewrite <- F. unfold fetch. rewrite lookup_update_off by exact N. reflexivity. Qed.
(* An object of the caller, seen past a frame and a new count. *)
Lemma fetch_through : forall M rest p v a cell q c m,
  fetch M p = Some v -> extends M rest -> below m M -> m <= a -> root p <> q ->
  fetch ((a, cell) :: update q c rest) p = Some v.
Proof.
  intros M rest p v a cell q c m F X B L N. rewrite <- F. unfold fetch in *.
  destruct (lookup (root p) M) as [d|] eqn:Lp; [|discriminate].
  pose proof (B _ _ Lp) as Hp. cbn [lookup]. destruct (Nat.eqb_spec (root p) a) as [E|]; [lia|].
  rewrite lookup_update_off by exact N. rewrite (X _ _ Lp). reflexivity.
Qed.
Lemma lookup_update_at : forall a c M d, lookup a M = Some d -> lookup a (update a c M) = Some c.
Proof. exact update_same. Qed.

(* The objects of the caller without the count. *)
Fixpoint drop (q : nat) (M : heap) : heap :=
  match M with [] => [] | (a, c) :: M => if Nat.eqb a q then drop q M else (a, c) :: drop q M end.
Lemma lookup_drop : forall q M a, lookup a (drop q M) = if Nat.eqb a q then None else lookup a M.
Proof.
  intros q M a. induction M as [|[b c] M IH]; cbn [drop lookup]; [destruct (Nat.eqb a q); reflexivity|].
  destruct (Nat.eqb_spec b q) as [->|Nb]; cbn [lookup]; rewrite IH.
  - destruct (Nat.eqb_spec a q); reflexivity.
  - destruct (Nat.eqb_spec a b) as [E|E]; destruct (Nat.eqb_spec a q) as [E'|E']; subst; try reflexivity; congruence.
Qed.
Lemma extends_drop : forall q M, extends (drop q M) M.
Proof. intros q M a c H. rewrite lookup_drop in H. destruct (Nat.eqb a q); [discriminate | exact H]. Qed.
Lemma below_drop : forall n q M, below n M -> below n (drop q M).
Proof. intros n q M B a c H. exact (B a c (extends_drop q M a c H)). Qed.
Lemma fetch_drop : forall q M p v, fetch M p = Some v -> root p <> q -> fetch (drop q M) p = Some v.
Proof. intros q M p v F N. unfold fetch in *. rewrite lookup_drop. destruct (Nat.eqb_spec (root p) q); [congruence | exact F]. Qed.
Lemma extends_drop_update : forall q M R c, extends (drop q M) R -> extends (drop q M) (update q c R).
Proof.
  intros q M R c X a d H. pose proof H as H'. rewrite lookup_drop in H'.
  destruct (Nat.eqb_spec a q); [discriminate|]. rewrite lookup_update_off by assumption. exact (X _ _ H).
Qed.
Lemma fetch_root_below : forall n M p v, below n M -> fetch M p = Some v -> root p < n.
Proof. intros n M p v B F. unfold fetch in F. destruct (lookup (root p) M) as [c|] eqn:L; [exact (B _ _ L) | discriminate]. Qed.

(* What normalize_impl leaves: the objects of the caller, but for the count. *)
Definition stepped (M : heap) (n q : nat) (s : state) : Prop :=
  exists st, fits_word st /\ n <= next s /\ memory s = update q (Cell 0 (VInt (KU 64) st)) M.
Lemma stepped_self : forall M n q st k, lookup q M = Some (Cell 0 (VInt (KU 64) st)) -> fits_word st -> n <= k ->
  stepped M n q (State M k).
Proof. intros. exists st. split; [assumption|]. split; [cbn; assumption|]. symmetry. apply update_self. assumption. Qed.
Lemma stepped_update : forall M n q st k, fits_word st -> n <= k ->
  stepped M n q (State (update q (Cell 0 (VInt (KU 64) st)) M) k).
Proof. intros. exists st. split; [assumption|]. split; [cbn; assumption | reflexivity]. Qed.

Definition norm_case (refuse : NativeCxxPlatform.platform) (t : term) : Prop :=
  forall pa pb pc q l z ds r L st M n,
  below n M -> fetch M pa = Some (enc_context ds r) -> context_fits ds ->
  fetch M pb = Some (enc_of_term t) -> term_fits t -> fetch M pc = Some (enc_limits L) -> limits_fit L ->
  (Z.of_nat (max_term_depth L) < 2 ^ 32 - 1)%Z -> depth_kind l z ->
  lookup q M = Some (Cell 0 (VInt (KU 64) st)) -> fits_word st -> root pa <> q -> root pb <> q -> root pc <> q ->
  wp (kernel refuse (context_function "normalize_impl" 0)
        [RLoc pa; RLoc pb; RLoc pc; RLoc (at_cell q); RVal (VInt l z)])
    (fun s r => stepped M n q s /\ expects (RClass C_Term) enc_of_term
       (fun u => term_fits u /\ u = norm (signature_of ds) (body_of ds) (S (max_term_depth L) - Z.to_nat z) t) r)
    (fun s e => stepped M n q s /\ only_allocation e) (State M n).
(* The same below a bound on the depth left; an induction on the bound follows. *)
Definition norm_below (refuse : NativeCxxPlatform.platform) (j : nat) (t : term) : Prop :=
  forall pa pb pc q l z ds r L st M n,
  below n M -> fetch M pa = Some (enc_context ds r) -> context_fits ds ->
  fetch M pb = Some (enc_of_term t) -> term_fits t -> fetch M pc = Some (enc_limits L) -> limits_fit L ->
  (Z.of_nat (max_term_depth L) < 2 ^ 32 - 1)%Z -> depth_kind l z ->
  lookup q M = Some (Cell 0 (VInt (KU 64) st)) -> fits_word st -> root pa <> q -> root pb <> q -> root pc <> q ->
  S (max_term_depth L) - Z.to_nat z < j ->
  wp (kernel refuse (context_function "normalize_impl" 0)
        [RLoc pa; RLoc pb; RLoc pc; RLoc (at_cell q); RVal (VInt l z)])
    (fun s r => stepped M n q s /\ expects (RClass C_Term) enc_of_term
       (fun u => term_fits u /\ u = norm (signature_of ds) (body_of ds) (S (max_term_depth L) - Z.to_nat z) t) r)
    (fun s e => stepped M n q s /\ only_allocation e) (State M n).
(* The recursive calls of normalize_impl, at a smaller depth left. *)
Definition norm_promise (refuse : NativeCxxPlatform.platform) (j : nat) : Prop := forall t, norm_below refuse j t.

(* The objects of the caller are known in the heap without the count. *)
Ltac start_norm :=
  intros pa pb pc q l z ds r L st M n B Fa Hds Fb Ht Fc HL HD Hdk Lq Hst Ra Rb Rc Hj;
  pose proof (proj2 Hdk) as Hz; pose proof HL as HL'; destruct HL' as (HL1 & HL2 & HL3 & HL4 & HL5 & HL6);
  pose proof (B _ _ Lq) as Hqn;
  pose proof (fetch_root_below _ _ _ _ B Fa) as Hpa; pose proof (fetch_root_below _ _ _ _ B Fb) as Hpb;
  pose proof (fetch_root_below _ _ _ _ B Fc) as Hpc;
  pose proof (fetch_drop _ _ _ _ Fa Ra) as Fa'; pose proof (fetch_drop _ _ _ _ Fb Rb) as Fb';
  pose proof (fetch_drop _ _ _ _ Fc Rc) as Fc'; pose proof (extends_drop q M) as Xq; pose proof (below_drop _ q _ B) as Bq;
  clear Fa Fb Fc; enter; known_members; numerals.
(* A change of the count, moved below the frames; the heap without the count
   is still part of the heap. *)
Ltac settle_count := rewrite ?update_cons by lia; rewrite ?update_update.
Ltac rebase :=
  repeat match goal with
  | |- context [update ?q ?c ?R] =>
      lazymatch R with (_, _) :: _ => fail | _ => idtac end;
      lazymatch goal with
      | _ : extends _ (update q c R) |- _ => fail
      | X : extends (drop q ?M) R |- _ => assert (extends (drop q M) (update q c R)) by (apply extends_drop_update; exact X)
      end
  end.
Ltac nrun := repeat progress (crun; settle_count; rebase).
(* The count after the caller's objects are left. *)
Ltac stepped_tac :=
  rewrite ?update_update;
  first [ eapply stepped_self; [eassumption | assumption | lia]
        | eapply stepped_update; [first [assumption | unfold fits_word; apply Z.mod_pos_bound; lia] | lia] ].
Ltac nleave :=
  repeat (settle_count; cbn [popping memory next]; split; [reflexivity|]);
  split; [stepped_tac|].
(* The depth of a recursive call. *)
Ltac next_depth z :=
  repeat match goal with H : context [S ?D - Z.to_nat ?e] |- _ =>
    lazymatch e with z => fail | _ => idtac end;
    replace (S D - Z.to_nat e) with (D - Z.to_nat z) in H by (rewrite ?Z.mod_small by lia; lia)
  end.
(* A term that normalization leaves as it is. *)
Ltac nsame :=
  left; cbv beta;
  lazymatch goal with |- exists u, _ /\ term_fits u /\ u = norm _ _ ?f ?t =>
    exists t; split; [rewrite ?enc_term_var, ?enc_term_lit, ?enc_term_flit; reflexivity
                     | split; [cbn [term_fits]; repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; assumption
                             | destruct f; reflexivity]] end.
Ltac nfinish := nleave; first [assumption | reflexivity | errors | nsame].

(* A recursive call of normalize_impl. *)
Ltac reduce_place p :=
  lazymatch p with
  | extend _ _ _ =>
      let x := eval unfold extend, is_dynamic, at_cell in p in let x := eval cbn [root version path List.app] in x in
      change p with x
  | _ => idtac
  end.
Ltac ncall IH :=
  lazymatch goal with |- wp (kernel _ _ [_; RLoc ?pb; _; _; _]) _ _ _ => reduce_place pb end;
  lazymatch goal with |- wp (kernel _ _ [RLoc ?pa; RLoc ?pb; RLoc ?pc; RLoc (at_cell ?q); RVal (VInt ?l ?z)]) _ _ (State ?M ?k) =>
    eapply wp_mono;
    [ eapply (IH _ pa pb pc q l z _ _ _ _ M k);
      [ below_tac | fetch_tac | assumption | fetch_tac | first [assumption | eapply proj1; eassumption] | fetch_tac
      | assumption | assumption
      | eauto with kernel_specs | lookup_tac | first [assumption | unfold fits_word; apply Z.mod_pos_bound; lia] | assumption | cbn [root member at_cell] in *; first [congruence | lia]
      | assumption | rewrite ?Z.mod_small by lia; lia ]
    | let t := fresh "t" in let r := fresh "r" in let st := fresh "st" in let Hs := fresh "Hs" in let Lt := fresh "Lt" in
      let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros t r [(st & Hs & Lt & Et) Y]; destruct t as [mt nt]; cbn [memory next] in Et, Lt; subst mt;
      settle_count; rebase
    | let t := fresh "t" in let r := fresh "e" in let st := fresh "st" in let Hs := fresh "Hs" in let Lt := fresh "Lt" in
      let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros t r [(st & Hs & Lt & Et) Y]; destruct t as [mt nt]; cbn [memory next] in Et, Lt; subst mt;
      settle_count ]
  end.

Lemma norm_var : forall refuse j i, norm_below refuse j (Var i).
Proof. intros refuse j i. start_norm. nrun. all: try nfinish. Qed.
Lemma norm_lit : forall refuse j w s v, norm_below refuse j (Lit w s v).
Proof. intros refuse j w s v. start_norm. nrun. all: try nfinish. Qed.
Lemma norm_flit : forall refuse j F bb, norm_below refuse j (FLit F bb).
Proof. intros refuse j F bb. start_norm. nrun. all: try nfinish. Qed.

Lemma update_head : forall a c d M, update a c ((a, d) :: M) = (a, c) :: M.
Proof. intros. cbn [update]. rewrite Nat.eqb_refl. reflexivity. Qed.

(* The loop over the arguments of a node, each normalized with fuel f; the
   count may change in each step. *)
Ltac norm_loop f q :=
  repeat match goal with
  | F : context [[enc_of_term ?u; enc_of_term ?x]] |- _ => change [enc_of_term u; enc_of_term x] with (map enc_of_term [u; x]) in F
  | F : context [[enc_of_term ?u]] |- _ => change [enc_of_term u] with (map enc_of_term [u]) in F
  end;
  lazymatch goal with |- wp (ps <- elements (RLoc ?p) ; _) _ _ (State ((?a, Cell ?g ?o) :: ?rest) ?k) =>
    match goal with
    | B : below ?m ?M0, F : fetch ?M0 _ = Some _ |- _ =>
      eapply (wp_each_mapped _ _ f enc_of_term enc_of_term term_fits term_fits
        (fun R => exists st', fits_word st' /\ R = update q (Cell 0 (VInt (KU 64) st')) rest) (fun w : value => w) M0 m p);
        [ fetch_tac | first [assumption | cbn [every]; repeat split; assumption] | extends_tac | exact B | lia
        | eexists; split; [|symmetry; apply update_self; lookup_tac]; eassumption | | ]
    end
  end.
(* One argument normalized: its normal form is appended. *)
Ltac norm_next :=
  repeat match goal with H : _ /\ ?x = _ |- _ => is_var x; let E := fresh in destruct H as [? E]; subst x end;
  split; [assumption|]; do 3 eexists; split; [|split; [|reflexivity]];
  [ eexists; split; [|rewrite ?update_cons by lia; reflexivity]; assumption | lia ].
Ltac norm_body IH z :=
  let j := fresh "j" in let x := fresh "x" in let qe := fresh "qe" in let g := fresh "g" in let rest := fresh "rest" in
  let k := fresh "k" in let Ex := fresh "Ex" in let Fx := fresh "Fx" in let Rx := fresh "Rx" in let Re := fresh "Re" in
  let Lk := fresh "Lk" in let RD := fresh "RD" in let st := fresh "st" in let Hs := fresh "Hs" in
  intros j x qe g rest k Ex Fx Rx Re Lk RD (st & Hs & ->); settle_count; rebase; nrun;
  ncall IH; next_depth z; nrun; try nfinish; try norm_next.
Ltac norm_end :=
  let g := fresh "g" in let rest := fresh "rest" in let k := fresh "k" in let RD := fresh "RD" in
  let st := fresh "st" in let Hs := fresh "Hs" in let Lk := fresh "Lk" in
  intros g rest k RD (st & Hs & ->) Lk; settle_count; rebase; nrun; try nfinish.
(* The model unfolds one step of a node. *)
Ltac norm_unfold :=
  match goal with |- context [S ?D - Z.to_nat ?z] => replace (S D - Z.to_nat z) with (S (D - Z.to_nat z)) by lia end.
Ltac nnode :=
  nleave; left; cbv beta;
  match goal with HT : term_fits ?T /\ ?T = _ |- exists u, RVal _ = RVal _ /\ _ =>
    exists T; split; [reflexivity | split; [apply HT | destruct HT as [_ ->]; norm_unfold; reflexivity]] end.
(* The primitives, whose operands are moved in. *)
Ltac after_prim H :=
  lazymatch goal with |- wp (kernel _ _ [?a; ?b; RMove (at_cell ?p); ?d; RLoc (at_cell ?q)]) _ _ (State ?N ?k) =>
    repeat match goal with R : context [root (member _ _)] |- _ => progress cbn [root member] in R end;
    lazymatch N with context [(p, Cell _ (VVec _ (map enc_of_term ?ts)))] =>
    eapply wp_mono;
    [ eapply (H _ a b d _ _ _ ts _ _ _ p q N k);
      [ below_tac | gives_tac | gives_tac | split; [eassumption | gives_tac] | assumption | rewrite ?length_map; assumption
      | assumption | lia | lookup_tac | lookup_tac | first [assumption | unfold fits_word; apply Z.mod_pos_bound; lia] ]
    | let t := fresh "t" in let r := fresh "r" in let st := fresh "st" in let g := fresh "g" in let Hs := fresh "Hs" in
      let Lt := fresh "Lt" in let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros t r [(st & g & Hs & Lt & Et) Y]; destruct t as [mt nt]; cbn [memory next] in Et, Lt; subst mt;
      rewrite ?update_head; settle_count; rebase
    | let t := fresh "t" in let r := fresh "e" in let st := fresh "st" in let g := fresh "g" in let Hs := fresh "Hs" in
      let Lt := fresh "Lt" in let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros t r [(st & g & Hs & Lt & Et) Y]; destruct t as [mt nt]; cbn [memory next] in Et, Lt; subst mt;
      rewrite ?update_head; settle_count ] end
  end.
Ltac after_float_prim H :=
  lazymatch goal with |- wp (kernel _ _ [?a; ?b; RMove (at_cell ?p)]) _ _ (State ?N ?k) =>
    repeat match goal with R : context [root (member _ _)] |- _ => progress cbn [root member] in R end;
    lazymatch N with context [(p, Cell _ (VVec _ (map enc_of_term ?ts)))] =>
    eapply wp_mono;
    [ eapply (H _ a b _ _ ts _ p N k);
      [ below_tac | gives_tac | gives_tac | assumption | rewrite ?length_map; assumption | assumption | lookup_tac ]
    | let t := fresh "t" in let r := fresh "r" in let g := fresh "g" in
      let Lt := fresh "Lt" in let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      intros t r [(g & Lt & Et) Y]; destruct t as [mt nt]; cbn [memory next] in Et, Lt; subst mt; rewrite ?update_head
    | let t := fresh "t" in let r := fresh "e" in let g := fresh "g" in
      let Lt := fresh "Lt" in let Et := fresh "Et" in let Y := fresh "Y" in let mt := fresh "mt" in let nt := fresh "nt" in
      let exit := fresh "exit" in
      intros t r [exit Y]; destruct (annotation_refused _ _ _ _) in exit;
      [ subst t | destruct exit as (g & Lt & Et); destruct t as [mt nt]; cbn [memory next] in Et, Lt; subst mt; rewrite ?update_head ] ] end
  end.

Section Normalization.
Hypothesis normalize_primitive_ok : normalize_primitive_refines.
Hypothesis normalize_float_primitive_ok : normalize_float_primitive_refines.

Lemma norm_prim : forall refuse j o w s ts, norm_promise refuse j -> norm_below refuse (S j) (Prim o w s ts).
Proof.
  intros refuse j o w s ts IH. start_norm. nrun. all: try nfinish.
  all: try (norm_loop (norm (signature_of ds) (body_of ds) (max_term_depth L - Z.to_nat z)) q; [norm_body IH z | norm_end]).
  all: try (after_prim normalize_primitive_ok; nrun).
  all: try (unfold fits_word in *; lia).
  all: try nfinish. all: try nnode.
Qed.
Lemma norm_fprim : forall refuse j o T ts, norm_promise refuse j -> norm_below refuse (S j) (FPrim o T ts).
Proof.
  intros refuse j o T ts IH. start_norm. nrun. all: try nfinish.
  all: try (norm_loop (norm (signature_of ds) (body_of ds) (max_term_depth L - Z.to_nat z)) q; [norm_body IH z | norm_end]).
  all: try (after_float_prim normalize_float_primitive_ok; nrun).
  all: try (unfold fits_word in *; lia).
  all: try nfinish. all: try nnode.
Qed.
End Normalization.
