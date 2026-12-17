(* Running the members of the Builder that call each other: their reference
   parameters and the Scope they open are taken off their bodies, so that a body
   is run on one store, with the Builder at the level it has inside. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState NativeKernelLinear NativeKernelLinearRanges
  NativeKernelLinearConstraints.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/linear.cpp" name nth) (only parsing).

(* Objects outside the Builder's cell are still there. *)
Definition away (c0 : nat) (N M : heap) : Prop := forall p v, root p <> c0 -> fetch N p = Some v -> fetch M p = Some v.
Lemma away_refl : forall c0 N, away c0 N N. Proof. intros c0 N p v _ H. exact H. Qed.
Lemma away_trans : forall c0 A B C, away c0 A B -> away c0 B C -> away c0 A C.
Proof. intros c0 A B C H1 H2 p v R F. apply H2, H1; assumption. Qed.
Lemma away_extends : forall c0 N M, extends N M -> away c0 N M.
Proof. intros c0 N M X p v _ F. eapply fetch_extends; eassumption. Qed.
Lemma away_update : forall c0 c d N, lookup c0 N = Some d -> away c0 N (update c0 c N).
Proof. intros c0 c d N Lk p v R F. rewrite (fetch_update_away c0 c d p N Lk R). exact F. Qed.
Lemma away_cons : forall c0 n a c N, below n N -> n <= a -> away c0 N ((a, c) :: N).
Proof. intros c0 n a c N B L. apply away_extends, (extends_cons N N a c n); [apply extends_refl | exact B | exact L]. Qed.

Lemma gives_away : forall c0 N M a v, away c0 N M -> apart c0 a -> gives N a v -> gives M a v.
Proof. intros c0 N M [x|p|p] v W Ap H; cbn [gives apart] in *; [exact H | apply W; assumption | exact H]. Qed.

(* Reading back an assigned member. *)
Lemma field_get_set : forall f w fs fs', field_set f w fs = Some fs' -> field_get f fs' = Some w.
Proof.
  intros f w fs. induction fs as [|[g y] fs IH]; intros fs' H; [discriminate H|]. cbn [field_set] in H.
  destruct (Pos.eqb f g) eqn:E; [injection H as <-; cbn [field_get]; rewrite E; reflexivity|].
  destruct (field_set f w fs) as [gs|]; [|discriminate H]. injection H as <-. cbn [field_get]. rewrite E. apply IH. reflexivity.
Qed.
Lemma step_get_set : forall f w v v', step_set (PField f) w v = Some v' -> step_get (PField f) v' = Some w.
Proof.
  intros f w v v' H. destruct v; try discriminate H. cbn [step_set] in H. destruct (field_set f w _) as [fs'|] eqn:E; [|discriminate H].
  injection H as <-. cbn [step_get]. exact (field_get_set _ _ _ _ E).
Qed.
Lemma path_get_set : forall q w v v', Forall (fun st => exists f, st = PField f) q -> path_set q w v = Some v' -> path_get q v' = Some w.
Proof.
  induction q as [|st q IH]; intros w v v' D H; [injection H as ->; reflexivity|].
  apply Forall_cons_iff in D as [(f & ->) D]. cbn [path_set] in H. destruct (step_get (PField f) v) as [x|]; [|discriminate H].
  destruct (path_set q w x) as [x'|] eqn:E; [|discriminate H]. cbn [path_get]. rewrite (step_get_set _ _ _ _ H). exact (IH _ _ _ D E).
Qed.
(* The level counter, set. *)
Lemma level_assigned : forall N c0 r N', assign false N (fuel_place c0) (VInt (KU 32) (Z.of_nat r)) = Some N' ->
  (exists c, N' = update c0 c N) /\ level_at N' c0 r.
Proof.
  intros N c0 r N' A. unfold assign, fuel_place, member, at_cell in A. cbn [root version path app] in A.
  destruct (lookup c0 N) as [c4|] eqn:L4; [|discriminate A]. cbn [current version] in A.
  destruct (path_set _ _ (contents c4)) as [w|] eqn:Pw; [|discriminate A]. injection A as <-. split; [eexists; reflexivity|].
  eapply level_of_cell; [eapply update_same; exact L4 | refine (path_get_set _ _ _ _ _ Pw); repeat constructor; eexists; reflexivity].
Qed.

(* The store N is M with the Builder's cell changed. *)
Definition moved (c0 : nat) (M N : heap) : Prop := exists c, N = update c0 c M.
Lemma moved_refl : forall ds L G M c0 r St, builder_at M c0 ds L G r St -> moved c0 M M.
Proof. intros ds L G M c0 r St B. destruct B as (g & b & pc & pl & lv & rv & q & first & t & before & after & Lk & _). exists (Cell g b). symmetry. apply update_self. exact Lk. Qed.
Lemma moved_step : forall c0 c M N, moved c0 M N -> moved c0 M (update c0 c N).
Proof. intros c0 c M N [d ->]. exists c. apply update_update. Qed.

Section Members.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : platform).

Lemma builder_cell : forall N c0 r St, builder_at N c0 ds L G r St -> exists d, lookup c0 N = Some d.
Proof. intros N c0 r St (g & b & pc & pl & lv & rv & q & first & t & before & after & Lk & _). eexists. exact Lk. Qed.

(* How a member ends, as in member_call_at. *)
Definition ends_well (N : heap) (n c0 r : nat) (t : rty) (good : value -> Linear.state -> Prop) : state -> rv -> Prop := fun u res =>
  exists cell, memory u = update c0 cell N /\ n <= next u /\
    ((exists v St', res = RVal (VExp t (RClass C_CoreError) true v) /\ builder_at (memory u) c0 ds L G r St' /\ good v St') \/
     (exists v, res = RVal (VExp t (RClass C_CoreError) false v) /\ core_error v /\ level_at (memory u) c0 r)).
Definition ends_badly (N : heap) (n c0 r : nat) : state -> exception_kind -> Prop := fun u e =>
  exists cell, memory u = update c0 cell N /\ n <= next u /\ only_allocation e /\ level_at (memory u) c0 r.
(* The same of a statement that returns. *)
Definition returns_well (N : heap) (n c0 r : nat) (t : rty) (good : value -> Linear.state -> Prop) : state -> control -> Prop := fun u c =>
  exists x, c = CReturn x /\ ends_well N n c0 r t good u x.

Lemma member_call_ends : forall i args N n c0 r t good,
  member_call_at ds L G refuse i args N n c0 r t good =
  wp (kernel refuse i (RLoc (at_cell c0) :: args)) (ends_well N n c0 r t good) (ends_badly N n c0 r) (State N n).
Proof. reflexivity. Qed.

Lemma popped_well : forall N n c0 r t good a c m u res, c0 < a -> n <= m ->
  ends_well ((a, c) :: N) m c0 r t good u res -> popping a (ends_well N n c0 r t good) u res.
Proof.
  intros N n c0 r t good a c m [M nu] res Ca Lm (cell & Em & Hn & H). cbn [memory next] in *. rewrite update_cons in Em by lia. subst M.
  cbn [popping memory next]. split; [reflexivity|]. exists cell. cbn [memory next]. split; [reflexivity | split; [lia|]].
  destruct H as [(v & St' & -> & B & Gd) | (v & -> & Ce & Lv)]; [left | right].
  - exists v, St'. split; [reflexivity | split; [eapply builder_at_pop; eassumption | exact Gd]].
  - exists v. split; [reflexivity | split; [exact Ce | apply level_there in Lv; [exact Lv | lia]]].
Qed.
Lemma popped_badly : forall N n c0 r a c m u e, c0 < a -> n <= m ->
  ends_badly ((a, c) :: N) m c0 r u e -> popping a (ends_badly N n c0 r) u e.
Proof.
  intros N n c0 r a c m [M nu] e Ca Lm (cell & Em & Hn & X & Lv). cbn [memory next] in *. rewrite update_cons in Em by lia. subst M.
  cbn [popping memory next]. split; [reflexivity|]. exists cell. cbn [memory next]. split; [reflexivity | split; [lia | split; [exact X|]]].
  apply level_there in Lv; [exact Lv | lia].
Qed.
Lemma later_well : forall N n m c0 r t good u res, n <= m -> ends_well N m c0 r t good u res -> ends_well N n c0 r t good u res.
Proof. intros N n m c0 r t good u res H (cell & E & Hn & K). exists cell. split; [exact E | split; [lia | exact K]]. Qed.
Lemma later_badly : forall N n m c0 r u e, n <= m -> ends_badly N m c0 r u e -> ends_badly N n c0 r u e.
Proof. intros N n m c0 r u e H (cell & E & Hn & K). exists cell. split; [exact E | split; [lia | exact K]]. Qed.

(* A reference parameter: an object of the caller, or a new one for a value. *)
Lemma member_reference : forall N n c0 r St t good ty a v (f : place -> exec rv),
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a v -> apart c0 a -> has_type ty v = true ->
  initialize refuse kernel_layout ty v = ret v ->
  (forall M m p, below m M -> c0 < m -> n <= m -> away c0 N M -> builder_at M c0 ds L G r St -> root p <> c0 -> fetch M p = Some v ->
     wp (f p) (ends_well M m c0 r t good) (ends_badly M m c0 r) (State M m)) ->
  wp (bind_reference refuse kernel_layout ty a f) (ends_well N n c0 r t good) (ends_badly N n c0 r) (State N n).
Proof.
  intros N n c0 r St t good ty a v f B C0 BA A Ap Ht Hi H.
  destruct a as [va|p|p]; cbn [gives apart] in A, Ap; [subst va | | destruct A]; unfold bind_reference.
  - rewrite Hi. apply wp_chain_ret. apply wp_cell. eapply wp_mono.
    + apply (H ((n, Cell 0 v) :: N) (S n) (at_cell n)); [apply below_cons; [eapply below_later; [exact B | lia] | lia] | lia | lia
        | eapply away_cons; [exact B | lia] | | cbn [root at_cell]; lia | unfold at_cell; rewrite fetch_here; reflexivity].
      eapply builder_at_extends; [exact BA | apply (extends_cons N N n _ n); [apply extends_refl | exact B | lia]].
    + intros u x W. exact (popped_well N n c0 r t good n _ (S n) u x C0 ltac:(lia) W).
    + intros u x W. exact (popped_badly N n c0 r n _ (S n) u x C0 ltac:(lia) W).
  - pose proof (H N n p B C0 ltac:(lia) (away_refl _ _) BA Ap A) as W.
    destruct ty; try exact W; (apply wp_chain; eapply wp_peek; [exact A|]; cbv beta iota; rewrite Ht; exact W).
Qed.

(* A vector of terms, an object of the caller or the list a vector is made from. *)
Definition gives_terms (N : heap) (a : rv) (fs : list term) : Prop :=
  gives N a (VVec (RClass C_Term) (map enc_of_term fs)) \/ a = RVal (VInit (map enc_of_term fs)).
Lemma gives_terms_away : forall c0 N M a fs, away c0 N M -> apart c0 a -> gives_terms N a fs -> gives_terms M a fs.
Proof. intros c0 N M a fs W Ap [H|H]; [left; exact (gives_away _ _ _ _ _ W Ap H) | right; exact H]. Qed.
Lemma coerce_vector : forall layout d u vs, (forall v, In v vs -> coerce layout d u v = Some v) ->
  coerce layout (S d) (RVec u) (VInit vs) = Some (VVec u vs).
Proof.
  intros layout d u vs H. cbn [coerce].
  match goal with |- option_map _ (?f u vs) = _ => assert (E : f u vs = Some vs); [|rewrite E; reflexivity] end.
  induction vs as [|v vs IH]; [reflexivity|]. rewrite (H v (or_introl eq_refl)), IH; [reflexivity | intros x Hx; apply H; right; exact Hx].
Qed.
Lemma coerce_term : forall n t, coerce kernel_layout (S n) (RClass C_Term) (enc_of_term t) = Some (enc_of_term t).
Proof. intros n t. reflexivity. Qed.
Lemma initialize_terms : forall f fs (Q : state -> value -> Prop) (E : state -> exception_kind -> Prop) M n,
  every term_fits (f :: fs) ->
  (forall k, n <= k -> Q (State M k) (VVec (RClass C_Term) (map enc_of_term (f :: fs)))) ->
  (forall k x, n <= k -> only_allocation x -> E (State M k) x) ->
  wp (initialize refuse kernel_layout (RVec (RClass C_Term)) (VInit (map enc_of_term (f :: fs)))) Q E (State M n).
Proof.
  intros f fs Q E M n Wf HQ HE. unfold initialize. cbn [map]. cbv beta iota. apply wp_chain.
  eapply wp_of_option.
  - unfold conversion_depth. apply coerce_vector. intros v Hv.
    apply (in_map_iff enc_of_term (f :: fs)) in Hv as (t & <- & _). apply coerce_term.
  - apply wp_copy; [exact (trees_copy (f :: fs) Wf) | apply HQ; lia | apply HQ; lia | intros x X; apply HE; [lia | exact X]].
Qed.
Lemma popping_mono : forall A a (P Q : state -> A -> Prop) u x, (forall u, P u x -> Q u x) -> popping a P u x -> popping a Q u x.
Proof. intros A a P Q [M nu] x H W. destruct M as [|[b c] M]; cbn [popping memory next] in *; [exact W|]. destruct W as [E W]. split; [exact E | apply H, W]. Qed.
Lemma member_terms : forall N n c0 r St t good a fs (f : place -> exec rv),
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives_terms N a fs -> fs <> [] -> every term_fits fs -> apart c0 a ->
  (forall M m p, below m M -> c0 < m -> n <= m -> away c0 N M -> builder_at M c0 ds L G r St -> root p <> c0 ->
     fetch M p = Some (VVec (RClass C_Term) (map enc_of_term fs)) ->
     wp (f p) (ends_well M m c0 r t good) (ends_badly M m c0 r) (State M m)) ->
  wp (bind_reference refuse kernel_layout (RVec (RClass C_Term)) a f) (ends_well N n c0 r t good) (ends_badly N n c0 r) (State N n).
Proof.
  intros N n c0 r St t good a fs f B C0 BA [A | ->] Ne Wf Ap H.
  { eapply member_reference; [exact B | exact C0 | exact BA | exact A | exact Ap | reflexivity | reflexivity | exact H]. }
  destruct fs as [|f1 fs]; [contradiction Ne; reflexivity|]. unfold bind_reference. apply wp_chain. apply initialize_terms; [exact Wf | |].
  - intros k Hk. apply wp_cell. eapply wp_mono.
    + apply (H ((k, Cell 0 (VVec (RClass C_Term) (map enc_of_term (f1 :: fs)))) :: N) (S k) (at_cell k));
        [apply below_cons; [eapply below_later; [exact B | lia] | lia] | lia | lia
        | eapply away_cons; [exact B | lia] | | cbn [root at_cell]; lia | unfold at_cell; rewrite fetch_here; reflexivity].
      eapply builder_at_extends; [exact BA | apply (extends_cons N N k _ n); [apply extends_refl | exact B | lia]].
    + intros u x W. eapply popping_mono; [| exact (popped_well N k c0 r t good k _ (S k) u x ltac:(lia) ltac:(lia) W)].
      intros u' W'. exact (later_well N n k c0 r t good u' x Hk W').
    + intros u x W. eapply popping_mono; [| exact (popped_badly N k c0 r k _ (S k) u x ltac:(lia) ltac:(lia) W)].
      intros u' W'. exact (later_badly N n k c0 r u' x Hk W').
  - intros k x Hk Ax. destruct (builder_cell _ _ _ _ BA) as [d Lk]. exists d. cbn [memory next].
    split; [symmetry; apply update_self; exact Lk | split; [lia | split; [exact Ax | exact (builder_level _ _ _ _ _ _ _ BA)]]].
Qed.

(* fail() of the limit, and the rest of the body one level lower. *)
Definition refuses (t : rty) (FAIL : exec control) : Prop := forall M m, wp FAIL
  (fun u c => exists v, c = CReturn (RVal (VExp t (RClass C_CoreError) false v)) /\ core_error v /\ memory u = M /\ m <= next u)
  (fun u e => only_allocation e /\ memory u = M /\ m <= next u) (State M m).

Lemma member_scope : forall N n c0 r St t good FAIL (REST : place -> exec control) (TAIL : exec control) (AFTER : control -> exec rv),
  (forall x, AFTER (CReturn x) = ret x) ->
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> refuses t FAIL ->
  (forall r' M0 M m p, r = S r' -> moved c0 M0 M -> below m M -> c0 < m -> n <= m -> away c0 N M -> builder_at M c0 ds L G r' St ->
     wp (REST p) (returns_well M0 m c0 r' t good) (ends_badly M0 m c0 r') (State M m)) ->
  wp (c <- then_ (v <- (r <- (r <- field_access true F_fuel_ (RLoc (at_cell c0)) ; kernel refuse (in_fuel "detail::BuilderFuel::Scope::constructor" 0) [r]) ;
            into refuse kernel_layout (RClass C_Scope) r) ;
      with_cell v (fun p2 => destroying (kernel refuse (in_fuel "detail::BuilderFuel::Scope::~" 0) [RLoc p2] ;; ret tt)
        (then_ (r <- (r <- ret (RLoc p2) ;
                      b <- truth (kernel refuse) [(C_Scope, in_fuel "detail::BuilderFuel::Scope::operator bool" 0)] r ;
                      ret (RVal (VBool (if b then false else true)))) ;
                x <- truth (kernel refuse) [(C_Scope, in_fuel "detail::BuilderFuel::Scope::operator bool" 0)] r ;
                if x then FAIL else ret CNext)
               (REST p2)))) TAIL ; AFTER c)
    (ends_well N n c0 r t good) (ends_badly N n c0 r) (State N n).
Proof.
  intros N n c0 r St t good FAIL REST TAIL AFTER HA B C0 BA HF HR.
  destruct (builder_cell _ _ _ _ BA) as [d Lk].
  pose proof (builder_fuel _ _ _ _ _ _ _ BA) as (Ff & Ffp & Fb).
  apply wp_chain. apply wp_then. eapply (wp_builder_frame refuse N n c0 ds L G r St); [exact B | exact BA | |].
  - intros R0 m n' L1 L2. unfold wp_before. eapply wp_mono; [apply HF | |].
    + intros u c (v & -> & Ce & Mu & Hn). exists 0, N. split; [exact Mu|]. rewrite HA. apply wp_ret.
      exists d. cbn [memory next]. split; [symmetry; apply update_self; exact Lk | split; [lia|]]. right. exists v.
      split; [reflexivity | split; [exact Ce | exact (builder_level _ _ _ _ _ _ _ BA)]].
    + intros u e (X & Mu & Hn). exists 0, N. split; [exact Mu|]. exists d. cbn [memory next].
      split; [symmetry; apply update_self; exact Lk | split; [lia | split; [exact X | exact (builder_level _ _ _ _ _ _ _ BA)]]].
  - intros r' N' m n' -> L1 L2 BA' (c1 & ->).
    assert (B' : below n (update c0 c1 N)) by (apply below_update; exact B).
    assert (Up : forall g c2 u, memory u = (m, Cell g (scope_object (member (at_cell c0) F_fuel_) true)) :: update c0 c2 (update c0 c1 N) ->
              level_at (memory u) c0 r' ->
              exists N2, memory u = (m, Cell g (scope_object (member (at_cell c0) F_fuel_) true)) :: N2 /\ N2 = update c0 c2 N /\
                fetch N2 (fuel_place c0) = Some (VInt (KU 32) (Z.of_nat r'))).
    { intros g c2 u Mu Lv. exists (update c0 c2 (update c0 c1 N)). split; [exact Mu|]. split; [apply update_update|].
      rewrite Mu in Lv. apply level_there in Lv; [exact Lv | lia]. }
    eapply wp_mono.
    + assert (B2 : builder_at ((m, Cell 0 (scope_object (member (at_cell c0) F_fuel_) true)) :: update c0 c1 N) c0 ds L G r' St)
        by (eapply builder_at_extends; [exact BA' | apply (extends_cons _ _ m _ n); [apply extends_refl | exact B' | lia]]).
      apply (HR r' _ _ n' (at_cell m) eq_refl (moved_refl _ _ _ _ _ _ _ B2)); [apply below_cons; [eapply below_later; [exact B' | lia] | lia] | lia | lia | | exact B2].
      eapply away_trans; [eapply away_update; exact Lk | eapply away_cons; [exact B' | lia]].
    + intros u c (x & -> & (c2 & Mu & Hn & H)). rewrite update_cons in Mu by lia.
      destruct H as [(v & St' & -> & Bu & Gd) | (v & -> & Ce & Lv)].
      * rewrite Mu in Bu. apply builder_at_pop in Bu; [|lia]. eapply (leaving_builder _ _ c0); [exact Mu | exact Bu | exact Fb |].
        intros N3 B3 (c3 & ->). rewrite HA. apply wp_ret. exists c3. cbn [memory next]. rewrite !update_update in *.
        split; [reflexivity | split; [lia | left; exists v, St'; split; [reflexivity | split; [exact B3 | exact Gd]]]].
      * destruct (Up 0 c2 u Mu Lv) as (N2 & Mu2 & -> & F2). eapply (leaving_fuel _ _ c0); [exact Mu2 | exact F2 | exact Fb |].
        intros N3 A3. rewrite HA. apply wp_ret.
        apply level_assigned in A3 as [(c3 & ->) L3]. exists c3. cbn [memory next]. rewrite update_update in *.
        split; [reflexivity | split; [lia | right; exists v; split; [reflexivity | split; [exact Ce | exact L3]]]].
    + intros u e (c2 & Mu & Hn & X & Lv). rewrite update_cons in Mu by lia.
      destruct (Up 0 c2 u Mu Lv) as (N2 & Mu2 & -> & F2). eapply (leaving_fuel _ _ c0); [exact Mu2 | exact F2 | exact Fb |].
      intros N3 A3. apply level_assigned in A3 as [(c3 & ->) L3]. exists c3. cbn [memory next]. rewrite update_update in *.
      split; [reflexivity | split; [lia | split; [exact X | exact L3]]].
Qed.

(* The text of fail() is an error of the kernel. *)
Lemma refuses_text : forall t k str,
  refuses t (r0 <- (r0 <- (acquire refuse [Text k] ;; ret (RVal (VStr str))) ; kernel refuse (here "fail" 0) [r0]) ; finish kernel_layout refuse (ByValue (RExp t (RClass C_CoreError))) r0).
Proof.
  intros t k str M m. go.
  all: first [ split; [assumption | split; [reflexivity | cbn [next]; lia]]
             | eexists; split; [reflexivity | split; [eexists _, _; refine (conj _ eq_refl); lia | split; [reflexivity | cbn [next]; lia]]] ].
Qed.
End Members.

(* ------------------------------------------------------------------------ *)
(* The members at one level. value() refuses a type the kernel rejects,
   so no premise asks for one and a good result tells it was. *)
Section Levels.
Variables (ds : list definition) (L : core_limits) (G : list ty) (refuse : platform).
Abbreviation sig := (signature_of ds).
Abbreviation bodies := (body_of ds).
Abbreviation normal_fuel := (S (max_term_depth L)).

Definition value_good (St : Linear.state) (t : term) (w : nat) (s : bool) (v : value) (St' : Linear.state) : Prop :=
  int_ty_ok w s = true /\ exists rows k e, v = enc_expression rows k /\ expr_same rows k e /\ rows_fit rows /\ fits_wide k /\
    eventually (fun l => Linear.value sig bodies G normal_fuel l St t w s) (St', e).
Definition value_at_level (r : nat) : Prop := forall N n c0 St a t b w s,
  below n N -> c0 < n -> builder_at N c0 ds L G r St ->
  gives N a (enc_of_term t) -> apart c0 a -> term_fits t -> gives N b (enc_int w (sign_number s)) -> apart c0 b -> fits_width w ->
  member_call_at ds L G refuse (here "Builder::value" 0) [a; b] N n c0 r (RClass C_Expression) (value_good St t w s).
Definition variable_good (St : Linear.state) (w : nat) (s : bool) (fs : list term) (v : value) (St' : Linear.state) : Prop :=
  exists i, v = V_index i /\ eventually (fun l => Linear.variable sig bodies G normal_fuel l St w s fs) (St', i).
Definition variable_at_level (r : nat) : Prop := forall N n c0 St a b w s fs,
  below n N -> c0 < n -> builder_at N c0 ds L G r St ->
  gives N a (enc_int w (sign_number s)) -> apart c0 a -> int_ty_ok w s = true ->
  gives_terms N b fs -> apart c0 b -> fs <> [] -> fits_size (List.length fs) -> every term_fits fs ->
  member_call_at ds L G refuse (here "Builder::variable" 0) [a; b] N n c0 r (RInt (KU 32)) (variable_good St w s fs).
Definition conversion_at_level (r : nat) : Prop := forall N n c0 St a i b w s x,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> gives N a (V_index i) -> apart c0 a -> fits_index i ->
  i < List.length (svars St) -> gives N b (enc_prim OConvert w s [x]) -> apart c0 b -> int_ty_ok w s = true -> term_fits x ->
  member_call_at ds L G refuse (here "Builder::define_conversion" 0) [a; b] N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.define_conversion sig bodies G normal_fuel l St i w s x) St').
Definition division_at_level (r : nat) : Prop := forall N n c0 St b o w s x y,
  below n N -> c0 < n -> builder_at N c0 ds L G r St -> is_division o = true ->
  gives N b (enc_prim o w s [x; y]) -> apart c0 b -> int_ty_ok w s = true -> term_fits x -> term_fits y ->
  member_call_at ds L G refuse (here "Builder::define_division" 0) [b] N n c0 r RUnit (fun v St' =>
    v = VUnit /\ eventually (fun l => Linear.define_division sig bodies G normal_fuel l St w s x y) St').
(* What holds at the level below, where there is one. *)
Definition beneath (P : nat -> Prop) (r : nat) : Prop := forall r', r = S r' -> P r'.
End Levels.

(* ------------------------------------------------------------------------ *)
(* Running a body: the store N it stands at is M, the one it began with, with
   only the Builder's cell changed. *)

Lemma ends_good : forall ds L G M m c0 r t good N k v St', moved c0 M N -> m <= k -> builder_at N c0 ds L G r St' -> good v St' ->
  returns_well ds L G M m c0 r t good (State N k) (CReturn (RVal (VExp t (RClass C_CoreError) true v))).
Proof.
  intros ds L G M m c0 r t good N k v St' [c ->] H B Gd. eexists. split; [reflexivity|]. exists c. cbn [memory next].
  split; [reflexivity | split; [exact H | left]]. exists v, St'. split; [reflexivity | split; [exact B | exact Gd]].
Qed.
Lemma ends_error : forall ds L G M m c0 r t good N k v, moved c0 M N -> m <= k -> core_error v -> level_at N c0 r ->
  returns_well ds L G M m c0 r t good (State N k) (CReturn (RVal (VExp t (RClass C_CoreError) false v))).
Proof.
  intros ds L G M m c0 r t good N k v [c ->] H Ce Lv. eexists. split; [reflexivity|]. exists c. cbn [memory next].
  split; [reflexivity | split; [exact H | right]]. exists v. split; [reflexivity | split; [exact Ce | exact Lv]].
Qed.
Lemma ends_raised : forall M m c0 r N k e, moved c0 M N -> m <= k -> only_allocation e -> level_at N c0 r ->
  ends_badly M m c0 r (State N k) e.
Proof. intros M m c0 r N k e [c ->] H X Lv. exists c. cbn [memory next]. split; [reflexivity | split; [exact H | split; [exact X | exact Lv]]]. Qed.

Lemma changed_level : forall c0 g v r N d, lookup c0 N = Some d ->
  path_get [PField F_fuel_; PField F_remaining_] v = Some (VInt (KU 32) (Z.of_nat r)) -> level_at (update c0 (Cell g v) N) c0 r.
Proof. intros c0 g v r N d Lk H. eapply level_of_cell; [eapply update_same; exact Lk | exact H]. Qed.

(* A change of the Builder's cell makes a new store, of which the facts about
   the old one that still hold are kept. *)
Ltac cell_known c0 N := match goal with
  | Lk : lookup c0 N = Some _ |- _ => eexists; exact Lk
  | Bu : builder_at N c0 _ _ _ _ _ |- _ => exact (builder_cell _ _ _ _ _ _ _ Bu) end.
Ltac popped_facts c0 := repeat match goal with
  | H : builder_at ((_, _) :: _) c0 _ _ _ _ _ |- _ => apply builder_at_pop in H; [|lia]
  | H : level_at ((_, _) :: _) c0 _ |- _ => apply level_there in H; [|lia] end.
Ltac renew_with finish := cbn [memory next] in *; rewrite ?update_update in *;
  match goal with Mv : moved ?c0 ?M0 ?N |- _ =>
    popped_facts c0;
    lazymatch goal with |- context [update c0 ?c N] =>
      let d := fresh "d" in let Lk := fresh "Lk" in let Aw := fresh "Aw" in let N' := fresh "N" in
      assert (Aw : away c0 N (update c0 c N)) by
        (let H := fresh in assert (H : exists d, lookup c0 N = Some d) by cell_known c0 N; destruct H as [d Lk]; exact (away_update c0 c d N Lk));
      apply (moved_step c0 c) in Mv;
      match goal with B : below ?n N |- _ => apply (below_update n c0 c) in B end;
      repeat match goal with F : fetch N ?p = Some _, R : root ?p <> c0 |- _ => apply Aw in F; [|exact R] end;
      clear Aw;
      repeat match goal with H : builder_at N c0 _ _ _ _ _ |- _ => clear H | H : level_at N c0 _ |- _ => clear H | H : lookup c0 N = _ |- _ => clear H end;
      set (N' := update c0 c N) in *; finish N' N end end.
Ltac renew := renew_with ltac:(fun N' N => clearbody N'; try clear N).
(* While checking an operand in isolation the proof must still be able
   to compare its final store with the saved one, before folding it away. *)
Ltac keep_state := renew_with ltac:(fun N' N => rename N' into currentN).
(* After a member call. *)
Ltac called := let Mu := fresh "Mu" in let nu := fresh "nu" in
  intros ? [Mu nu]; cbn [memory next]; intros; subst Mu; rewrite ?update_cons in * by lia; renew;
  first [lazymatch goal with H : _ = VUnit /\ eventually _ _ |- _ => destruct H as [-> H] end | opened].
Ltac level_known := first [assumption | eapply builder_level; eassumption | eapply changed_level; [eassumption | reflexivity]].
Ltac moved_known := first [eassumption | apply moved_step; eassumption].
Ltac raised := cbn [popping memory next]; repeat (split; [reflexivity|]); match goal with
  | HE : ?EE = ends_badly _ _ _ _ |- ?EE _ _ => subst EE; apply ends_raised; [moved_known | lia | first [reflexivity | assumption] | level_known]
  | |- ends_badly _ _ _ _ _ _ => apply ends_raised; [moved_known | lia | first [reflexivity | assumption] | level_known] end.
Ltac an_error := eexists _, _; refine (conj _ eq_refl); first [eassumption | lia].
Ltac errs := cbn [popping memory next]; repeat (split; [reflexivity|]); match goal with
  | HQ : ?QQ = returns_well _ _ _ _ _ _ _ _ _ |- ?QQ _ _ => subst QQ; apply ends_error; [moved_known | lia | an_error | level_known] end.
(* The goal for a good result, with what it has to satisfy. *)
Ltac returned := cbn [popping memory next]; repeat (split; [reflexivity|]); match goal with
  | HQ : ?QQ = returns_well _ _ _ _ _ _ _ _ _ |- ?QQ _ _ => subst QQ; eapply ends_good; [moved_known | lia | eassumption | cbv beta] end.
(* An element or a member of an object outside the Builder's cell is outside it. *)
Ltac part_apart := first [apart_here | cbn [apart root at_cell extend member is_dynamic version path List.app]; first [assumption | lia
  | match goal with R : root ?q = root _ |- root ?q <> _ => rewrite R; cbn [root member extend is_dynamic version path at_cell]; first [assumption | lia] end]].

(* Numbers of the state, as the kernel holds them. *)
Lemma convert_index : forall i, fits_index i -> convert (KU 32) (Z.of_nat i) = Z.of_nat i.
Proof. intros i H. apply convert_in_kind, in_range. unfold fits_index in H. cbn [lowest highest]. numerals. lia. Qed.
Lemma state_index_fits : forall St i, state_fits St -> i < List.length (svars St) -> fits_index i.
Proof. intros St i (H & _) Hi. unfold fits_index. numerals. lia. Qed.
Lemma enc_first_row : forall i c, insert_at 0 (V_index i, V_wide c) [] = enc_terms [(i, c)].
Proof. reflexivity. Qed.
