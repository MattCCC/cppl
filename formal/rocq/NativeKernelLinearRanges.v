(* BuilderFuel's levels and the ranges of linear.cpp's Builder against Linear.v. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinear NativeKernelLinearState.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation in_fuel name nth := ltac:(function_number "kernel/include/cppl/kernel/builder_fuel.hpp" name nth) (only parsing).
Abbreviation C_Scope := ltac:(kernel_symbol "detail::BuilderFuel::Scope") (only parsing).
Abbreviation F_entered_ := ltac:(kernel_symbol "entered_") (only parsing).

Definition scope_object (q : place) (entered : bool) : value := VObj C_Scope [(F_fuel_, VRef q); (F_entered_, VBool entered)].

(* The numbers of the symbols the proofs below compute with. *)
Lemma fuel_symbols : C_BuilderFuel = 8%positive /\ C_Scope = 9%positive /\ F_fuel_ = 105%positive /\ F_entered_ = 106%positive /\ F_remaining_ = 104%positive
  /\ in_fuel "detail::BuilderFuel::Scope::constructor" 0 = 24%positive /\ in_fuel "detail::BuilderFuel::Scope::~" 0 = 25%positive
  /\ in_fuel "detail::BuilderFuel::Scope::operator bool" 0 = 28%positive.
Proof. repeat split. Qed.

(* A member of an object can be written to. *)
Lemma field_set_found : forall f v w fs, field_get f fs = Some v -> exists fs', field_set f w fs = Some fs'.
Proof.
  intros f v w fs. induction fs as [|[g y] fs IH]; intros G; [discriminate|]. cbn [field_get field_set] in *.
  destruct (Pos.eqb f g); [eexists; reflexivity|]. destruct (IH G) as [fs' E]. rewrite E. eexists. reflexivity.
Qed.
Lemma path_set_found : forall f v w q u x, Forall (fun st => is_dynamic st = false) q ->
  path_get q u = Some x -> step_get (PField f) x = Some v -> exists u', path_set (q ++ [PField f]) w u = Some u'.
Proof.
  intros f v w. induction q as [|st q IH]; intros u x D H S.
  - injection H as ->. cbn [app path_set]. rewrite S. destruct x; try discriminate S. cbn [step_get] in S.
    destruct (field_set_found f v w _ S) as [fs' E]. cbn [step_set]. rewrite E. eexists. reflexivity.
  - apply Forall_cons_iff in D as [Ds D]. cbn [path_get] in H. destruct (step_get st u) as [u1|] eqn:E1; [|discriminate].
    destruct (IH u1 x D H S) as [u' E]. cbn [app path_set]. rewrite E1, E.
    destruct st; try discriminate Ds. destruct u; try discriminate E1. cbn [step_get] in E1.
    destruct (field_set_found _ _ u' _ E1) as [fs' E2]. cbn [step_set]. rewrite E2. eexists. reflexivity.
Qed.
Lemma assign_member : forall b M p c fs f v w, Forall (fun st => is_dynamic st = false) (path p) ->
  fetch M p = Some (VObj c fs) -> field_get f fs = Some v -> exists M', assign b M (member p f) w = Some M'.
Proof.
  intros b M p c fs f v w D F G. unfold fetch in F. unfold assign, member. cbn [root version path].
  destruct (lookup (root p) M) as [d|]; [|discriminate]. unfold current in *. cbn [version] in *.
  destruct (match version p with Some g => Nat.eqb g (generation d) | None => true end); [|discriminate].
  destruct (path_set_found f v w _ _ _ D F G) as [u' E]. rewrite E. eexists. reflexivity.
Qed.
Lemma assign_fetched : forall b M p f v w, Forall (fun st => is_dynamic st = false) (path p) ->
  fetch M (member p f) = Some v -> exists M', assign b M (member p f) w = Some M'.
Proof.
  intros b M p f v w D F. unfold fetch, member in F. cbn [root version path] in F.
  destruct (lookup (root p) M) as [d|] eqn:L; [|discriminate]. destruct (current _ d) eqn:C; [|discriminate].
  rewrite path_get_app in F. destruct (path_get (path p) (contents d)) as [x|] eqn:P; [|discriminate].
  cbn [path_get] in F. destruct (step_get (PField f) x) eqn:Sx; [|discriminate]. injection F as ->.
  destruct (path_set_found f v w _ _ _ D P Sx) as [u' E]. exists (update (root p) (Cell (if b then S (generation d) else generation d) u') M).
  unfold assign, member. cbn [root version path]. rewrite L. unfold current in *. cbn [version] in *. rewrite C, E. reflexivity.
Qed.

Lemma scope_enter_spec : forall refuse fuel q N n r (Q : state -> rv -> Prop) E,
  below n N -> Forall (fun st => is_dynamic st = false) (path q) -> fetch N q = Some (enc_fuel r) -> (Z.of_nat r < 4294967296)%Z ->
  (r = 0 -> forall n', n <= n' -> Q (State N n') (RVal (scope_object q false))) ->
  (forall r' N' n', r = S r' -> n <= n' -> assign false N (member q F_remaining_) (VInt (KU 32) (Z.of_nat r')) = Some N' ->
     Q (State N' n') (RVal (scope_object q true))) ->
  wp (kernel refuse fuel (in_fuel "detail::BuilderFuel::Scope::constructor" 0) [RLoc q]) Q E (State N n).
Proof.
  intros refuse fuel q N n r Q E B D F R H0 HS.
  enter. apply wp_quiet. apply wp_cell.
  run.
  - apply H0; lia.
  - destruct r as [|r']; [lia|]. destruct (assign_member false N q _ _ F_remaining_ _ (VInt (KU 32) (Z.of_nat r')) D F eq_refl) as [N' A].
    eapply wp_store; [apply assign_there; [pose proof (fetch_root _ _ _ _ F B); cbn [root member]; lia | rewrite Nat2Z.inj_succ, Z.sub_1_r, Z.pred_succ; exact A] |].
    go. exact (HS r' N' (S n) eq_refl ltac:(lia) A).
Qed.

Lemma scope_bool_spec : forall refuse fuel p q b M n,
  fetch M p = Some (scope_object q b) ->
  pure (kernel refuse fuel (in_fuel "detail::BuilderFuel::Scope::operator bool" 0) [RLoc p]) M n (yields (VBool b)) nothing.
Proof.
  intros refuse fuel p q b M n F. enter. apply wp_quiet. unfold located. cbv beta iota.
  run. leave. reflexivity.
Qed.

Lemma scope_leave_spec : forall refuse fuel p q b M n (Q : state -> rv -> Prop) E,
  Forall (fun st => is_dynamic st = false) (path q) -> fetch M p = Some (scope_object q b) ->
  (b = false -> Q (State M n) (RVal VUnit)) ->
  (b = true -> exists z, fetch M (member q F_remaining_) = Some (VInt (KU 32) z) /\ (0 <= z < 4294967295)%Z /\
     forall M', assign false M (member q F_remaining_) (VInt (KU 32) (z + 1)) = Some M' -> Q (State M' n) (RVal VUnit)) ->
  wp (kernel refuse fuel (in_fuel "detail::BuilderFuel::Scope::~" 0) [RLoc p]) Q E (State M n).
Proof.
  intros refuse fuel p q b M n Q E D F H0 H1. enter. apply wp_quiet. unfold located. cbv beta iota.
  run; [|apply H0; assumption].
  destruct (H1 D0) as (z & Fz & Z & H). clear H1.
  eapply wp_load; [exact Fz | reflexivity |]. cbv beta iota. run.
  destruct (assign_fetched false M q F_remaining_ _ (VInt (KU 32) (z + 1)) D Fz) as [M' A].
  eapply wp_store_int; [exact Fz | right; eexists; reflexivity | apply convert_in_kind, in_range; cbn [lowest highest]; lia |].
  eapply wp_store; [exact A |]. run. exact (H M' A).
Qed.

Definition scope_bool_rule := rule scope_bool_spec.
#[export] Hint Resolve scope_bool_rule : kernel_specs.

(* A computation run as the first step of another can be looked at alone. *)
Lemma wp_chain_inv : forall A B (m : exec A) (f : A -> exec B) Q E s,
  wp (chain m f) Q E s -> wp m (fun t a => wp (f a) Q E t) E s.
Proof. unfold wp, chain. intros A B m f Q E s H. destruct (m s) as [[ | | | ]|]; auto. Qed.
Lemma assign_below : forall b a c M p w M', root p <> a -> assign b ((a, c) :: M) p w = Some M' ->
  exists M'', assign b M p w = Some M'' /\ M' = (a, c) :: M''.
Proof.
  intros b a c M p w M' N H. unfold assign in *. cbn [lookup] in H. destruct (Nat.eqb_spec (root p) a) as [|_]; [contradiction|].
  destruct (lookup (root p) M) as [d|]; [|discriminate]. destruct (current p d); [|discriminate].
  destruct (path_set (path p) w (contents d)) as [v|]; [|discriminate]. injection H as <-.
  eexists. split; [reflexivity|]. cbn [update]. destruct (Nat.eqb_spec (root p) a); [congruence | reflexivity].
Qed.

(* Leaving the scope of a frame in cell m: the destructor gives the level back
   when the frame took one. *)
Definition leaving {A} (m : nat) (q : place) (b : bool) (Q : state -> A -> Prop) : state -> A -> Prop := fun u x =>
  exists g N2, memory u = (m, Cell g (scope_object q b)) :: N2 /\
    if b then exists z, fetch N2 (member q F_remaining_) = Some (VInt (KU 32) z) /\ (0 <= z < 4294967295)%Z /\
                 forall N3, assign false N2 (member q F_remaining_) (VInt (KU 32) (z + 1)) = Some N3 -> Q (State N3 (next u)) x
    else Q (State N2 (next u)) x.

Lemma wp_leave_frame : forall refuse f m q b A (Q : state -> A -> Prop) x u,
  Forall (fun st => is_dynamic st = false) (path q) -> root q <> m -> leaving m q b Q u x ->
  wp (kernel refuse f (in_fuel "detail::BuilderFuel::Scope::~" 0) [RLoc (at_cell m)];; ret tt) (fun u' _ => popping m Q u' x)
    (fun _ _ => False) u.
Proof.
  intros refuse f m q b A Q x [M n] D R (g & N2 & Mu & H). cbn [memory next] in *. subst M.
  apply wp_chain. apply (scope_leave_spec refuse f (at_cell m) q b); [exact D | apply fetch_here | |].
  - intros ->. apply wp_ret. cbn [popping memory next]. split; [reflexivity | exact H].
  - intros ->. destruct H as (z & Fz & Z & H). exists z. split; [rewrite fetch_there by (cbn; lia); exact Fz|]. split; [exact Z|].
    intros M' A'. apply wp_ret. assert (Rq : root (member q F_remaining_) <> m) by (cbn [root member]; lia).
    destruct (assign_below _ _ _ _ _ _ _ Rq A') as [N3 [A3 ->]].
    cbn [popping memory next]. split; [reflexivity|]. exact (H N3 A3).
Qed.

Lemma wp_leave_body : forall refuse f m q b A (k : exec A) Q E s,
  Forall (fun st => is_dynamic st = false) (path q) -> root q <> m ->
  wp k (leaving m q b Q) (leaving m q b E) s ->
  wp k (fun t x => wp (kernel refuse f (in_fuel "detail::BuilderFuel::Scope::~" 0) [RLoc (at_cell m)];; ret tt)
                     (fun u _ => popping m Q u x) (fun _ _ => False) t)
       (fun t e => wp (kernel refuse f (in_fuel "detail::BuilderFuel::Scope::~" 0) [RLoc (at_cell m)];; ret tt)
                     (fun u _ => popping m E u e) (fun _ _ => False) t) s.
Proof.
  intros refuse f m q b A k Q E s D R W. eapply wp_mono; [exact W | |]; intros t x L; exact (wp_leave_frame _ _ _ _ _ _ _ _ _ D R L).
Qed.

Lemma wp_leave_then : forall refuse f m q b FAIL K Q E s,
  Forall (fun st => is_dynamic st = false) (path q) -> root q <> m ->
  wp (then_ FAIL K) (leaving m q b Q) (leaving m q b E) s ->
  wp FAIL (fun t c => match c with
                      | CNext => wp K (fun t x => wp (kernel refuse f (in_fuel "detail::BuilderFuel::Scope::~" 0) [RLoc (at_cell m)];; ret tt)
                                                    (fun u _ => popping m Q u x) (fun _ _ => False) t)
                                      (fun t e => wp (kernel refuse f (in_fuel "detail::BuilderFuel::Scope::~" 0) [RLoc (at_cell m)];; ret tt)
                                                    (fun u _ => popping m E u e) (fun _ _ => False) t) t
                      | _ => wp (kernel refuse f (in_fuel "detail::BuilderFuel::Scope::~" 0) [RLoc (at_cell m)];; ret tt)
                               (fun u _ => popping m Q u c) (fun _ _ => False) t end)
    (fun t e => wp (kernel refuse f (in_fuel "detail::BuilderFuel::Scope::~" 0) [RLoc (at_cell m)];; ret tt)
                  (fun u _ => popping m E u e) (fun _ _ => False) t) s.
Proof.
  intros refuse f m q b FAIL K Q E s D R W. unfold then_ in W. apply wp_chain_inv in W.
  eapply wp_mono; [exact W | |].
  - intros t [ | | | x] L; first [exact (wp_leave_body _ _ _ _ _ _ _ _ _ _ D R L) | exact (wp_leave_frame _ _ _ _ _ _ _ _ _ D R L)].
  - intros t e L. exact (wp_leave_frame _ _ _ _ _ _ _ _ _ D R L).
Qed.

(* The frame of a recursive member of the Builder: the Scope on fuel_, and the
   test that leaves with an error when no level was left. With no level the
   member runs FAIL; with one, it runs the rest of its body one level lower. On
   every way out the destructor gives the level back. *)
Lemma wp_fuel_frame : forall refuse f p N n r FAIL (REST : place -> exec control) (Q : state -> control -> Prop) E,
  below n N -> Forall (fun st => is_dynamic st = false) (path p) -> fetch N (member p F_fuel_) = Some (enc_fuel r) ->
  (Z.of_nat r < 4294967296)%Z ->
  (r = 0 -> forall m n', n <= m -> S m <= n' ->
     wp (then_ FAIL (REST (at_cell m))) (leaving m (member p F_fuel_) false Q) (leaving m (member p F_fuel_) false E)
       (State ((m, Cell 0 (scope_object (member p F_fuel_) false)) :: N) n')) ->
  (forall r' N' m n', r = S r' -> n <= m -> S m <= n' ->
     assign false N (member (member p F_fuel_) F_remaining_) (VInt (KU 32) (Z.of_nat r')) = Some N' ->
     wp (REST (at_cell m)) (leaving m (member p F_fuel_) true Q) (leaving m (member p F_fuel_) true E)
       (State ((m, Cell 0 (scope_object (member p F_fuel_) true)) :: N') n')) ->
  wp (v <- (r <- field_access true F_fuel_ (RLoc p) ;
            construct kernel_layout refuse (kernel refuse f) [(in_fuel "detail::BuilderFuel::Scope::constructor" 0, [RClass C_BuilderFuel])]
              (RClass C_Scope) false [r]) ;
      with_cell v (fun p2 => destroying (kernel refuse f (in_fuel "detail::BuilderFuel::Scope::~" 0) [RLoc p2] ;; ret tt)
        (then_ (r <- (r <- ret (RLoc p2) ;
                      b <- truth kernel_layout (kernel refuse f) [(C_Scope, [(in_fuel "detail::BuilderFuel::Scope::operator bool" 0, [])])] r ;
                      ret (RVal (VBool (if b then false else true)))) ;
                x <- truth kernel_layout (kernel refuse f) [(C_Scope, [(in_fuel "detail::BuilderFuel::Scope::operator bool" 0, [])])] r ;
                if x then FAIL else ret CNext)
               (REST p2)))) Q E (State N n).
Proof.
  intros refuse f p N n r FAIL REST Q E B D F R H0 HS.
  assert (Dq : Forall (fun st => is_dynamic st = false) (path (member p F_fuel_)))
    by (cbn [path member]; apply Forall_app; split; [exact D | repeat constructor]).
  assert (Rq : root (member p F_fuel_) < n) by exact (fetch_root _ _ _ _ F B).
  apply wp_chain. apply wp_chain. unfold field_access. cbv beta iota. apply wp_chain. eapply wp_peek; [exact F|]. cbv beta iota.
  apply wp_ret. unfold construct, invoke. cbv beta iota. apply wp_chain.
  apply (scope_enter_spec refuse f (member p F_fuel_) N n r); [exact B | exact Dq | exact F | exact R | |].
  - intros R0 n' L. cbn [read]. apply wp_ret. apply wp_cell. apply wp_destroying.
    assert (Fc : fetch ((n', Cell 0 (scope_object (member p F_fuel_) false)) :: N) (at_cell n') = Some (scope_object (member p F_fuel_) false)) by fetch_tac.
    apply wp_then. run.
    eapply wp_pure; [eapply scope_bool_spec; exact Fc | | intros ? ? ? []].
    intros n2 a L2 ->. run.
    apply (wp_leave_then _ _ _ (member p F_fuel_) false); [exact Dq | lia |]. exact (H0 R0 n' n2 L L2).
  - intros r' N' n' -> L A. cbn [read]. apply wp_ret. apply wp_cell. apply wp_destroying.
    assert (Fc : fetch ((n', Cell 0 (scope_object (member p F_fuel_) true)) :: N') (at_cell n') = Some (scope_object (member p F_fuel_) true)) by fetch_tac.
    apply wp_then. run.
    eapply wp_pure; [eapply scope_bool_spec; exact Fc | | intros ? ? ? []].
    intros n2 a L2 ->. run.
    apply (wp_leave_body _ _ _ (member p F_fuel_) true); [exact Dq | lia |]. exact (HS r' N' n' n2 eq_refl L L2 A).
Qed.

(* The level counter of the Builder in cell c0. *)
Definition fuel_place (c0 : nat) : place := member (member (at_cell c0) F_fuel_) F_remaining_.

Lemma fetch_update_other : forall a c M d p, lookup a M = Some d -> root p <> a -> fetch (update a c M) p = fetch M p.
Proof. intros a c M d p L R. unfold fetch. rewrite (update_other a c (root p) M d L R). reflexivity. Qed.

Lemma builder_fuel : forall N c0 ds L G r St, builder_at N c0 ds L G r St ->
  fetch N (member (at_cell c0) F_fuel_) = Some (enc_fuel r) /\
  fetch N (fuel_place c0) = Some (VInt (KU 32) (Z.of_nat r)) /\ r <= fuel_bound.
Proof.
  intros N c0 ds L G r St (g & b & pc & pl & lv & rv & q & first & t & before & after & Lk & Bo & _).
  destruct Bo as (hints & vt & xt & dt & rt & Lh & -> & Vt & Xt & Dt & Rt & Sf & Tf & Hf & Fb).
  unfold fuel_place, member, at_cell. cbn [root version path app].
  rewrite !(fetch_cell_path _ _ _ _ _ Lk). split; [reflexivity | split; [reflexivity | exact Fb]].
Qed.

(* Setting the counter to another level keeps the Builder standing for the same state. *)
Lemma builder_fuel_set : forall N c0 ds L G r St r2 N',
  builder_at N c0 ds L G r St -> r2 <= fuel_bound ->
  assign false N (fuel_place c0) (VInt (KU 32) (Z.of_nat r2)) = Some N' ->
  builder_at N' c0 ds L G r2 St /\ exists cell, N' = update c0 cell N.
Proof.
  intros N c0 ds L G r St r2 N'
    (g & b & pc & pl & lv & rv & q & first & t & before & after & Lk & Bo & Rc & Fc & Cf & Rl & Fl & Lf & Lv & Rq & Lb & Fq & Sz & Ty) Hr A.
  destruct Bo as (hints & vt & xt & dt & rt & Lh & -> & Vt & Xt & Dt & Rt & Sf & Tf & Hf & Fb).
  unfold assign, fuel_place, member, at_cell in A. cbn [root version path app] in A. rewrite Lk in A.
  cbn [current version path_set step_get step_set field_get field_set enc_builder Pos.eqb option_map contents generation] in A.
  injection A as <-. split; [|eexists; reflexivity].
  exists g. eexists. exists pc, pl, lv, rv, q, first, t, before, after.
  split; [rewrite (update_same _ _ _ _ Lk); reflexivity|].
  split; [exists hints, vt, xt, dt, rt; refine (conj Lh (conj _ (conj Vt (conj Xt (conj Dt (conj Rt (conj Sf (conj Tf (conj Hf Hr))))))))); reflexivity|].
  refine (conj Rc (conj _ (conj Cf (conj Rl (conj _ (conj Lf (conj Lv (conj Rq (conj Lb (conj _ (conj Sz Ty)))))))))));
    rewrite (fetch_update_other _ _ _ _ _ Lk) by lia; assumption.
Qed.

(* Leaving a frame that took a level, with the Builder at the lower level. *)
Lemma leaving_builder : forall A m c0 g N2 ds L G r' St (Q : state -> A -> Prop) u x,
  memory u = (m, Cell g (scope_object (member (at_cell c0) F_fuel_) true)) :: N2 ->
  builder_at N2 c0 ds L G r' St -> S r' <= fuel_bound ->
  (forall N3, builder_at N3 c0 ds L G (S r') St -> (exists cell, N3 = update c0 cell N2) -> Q (State N3 (next u)) x) ->
  leaving m (member (at_cell c0) F_fuel_) true Q u x.
Proof.
  intros A m c0 g N2 ds L G r' St Q u x Mu B Hr H. exists g, N2. split; [exact Mu|].
  destruct (builder_fuel _ _ _ _ _ _ _ B) as (_ & Ff & _). exists (Z.of_nat r'). split; [exact Ff|].
  split; [unfold fuel_bound in *; lia|]. intros N3 A3.
  replace (Z.of_nat r' + 1)%Z with (Z.of_nat (S r')) in A3 by lia.
  destruct (builder_fuel_set _ _ _ _ _ _ _ _ _ B Hr A3) as [Bn Un]. exact (H N3 Bn Un).
Qed.

(* The same where only the counter is known, as on the way out of an exception. *)
Lemma leaving_fuel : forall A m c0 g N2 r' (Q : state -> A -> Prop) u x,
  memory u = (m, Cell g (scope_object (member (at_cell c0) F_fuel_) true)) :: N2 ->
  fetch N2 (fuel_place c0) = Some (VInt (KU 32) (Z.of_nat r')) -> S r' <= fuel_bound ->
  (forall N3, assign false N2 (fuel_place c0) (VInt (KU 32) (Z.of_nat (S r'))) = Some N3 -> Q (State N3 (next u)) x) ->
  leaving m (member (at_cell c0) F_fuel_) true Q u x.
Proof.
  intros A m c0 g N2 r' Q u x Mu Ff Hr H. exists g, N2. split; [exact Mu|].
  exists (Z.of_nat r'). split; [exact Ff|]. split; [unfold fuel_bound in *; lia|]. intros N3 A3.
  replace (Z.of_nat r' + 1)%Z with (Z.of_nat (S r')) in A3 by lia. exact (H N3 A3).
Qed.

(* The frame of a recursive member on the Builder in cell c0: with no level
   left the member runs FAIL; with one, the rest of its body runs on the
   Builder one level lower, standing for the same state. *)
Lemma wp_builder_frame : forall refuse f N n c0 ds L G r St FAIL (REST : place -> exec control) (Q : state -> control -> Prop) E,
  below n N -> builder_at N c0 ds L G r St ->
  (r = 0 -> forall m n', n <= m -> S m <= n' ->
     wp (then_ FAIL (REST (at_cell m))) (leaving m (member (at_cell c0) F_fuel_) false Q) (leaving m (member (at_cell c0) F_fuel_) false E)
       (State ((m, Cell 0 (scope_object (member (at_cell c0) F_fuel_) false)) :: N) n')) ->
  (forall r' N' m n', r = S r' -> n <= m -> S m <= n' -> builder_at N' c0 ds L G r' St -> (exists cell, N' = update c0 cell N) ->
     wp (REST (at_cell m)) (leaving m (member (at_cell c0) F_fuel_) true Q) (leaving m (member (at_cell c0) F_fuel_) true E)
       (State ((m, Cell 0 (scope_object (member (at_cell c0) F_fuel_) true)) :: N') n')) ->
  wp (v <- (r <- field_access true F_fuel_ (RLoc (at_cell c0)) ;
            construct kernel_layout refuse (kernel refuse f) [(in_fuel "detail::BuilderFuel::Scope::constructor" 0, [RClass C_BuilderFuel])]
              (RClass C_Scope) false [r]) ;
      with_cell v (fun p2 => destroying (kernel refuse f (in_fuel "detail::BuilderFuel::Scope::~" 0) [RLoc p2] ;; ret tt)
        (then_ (r <- (r <- ret (RLoc p2) ;
                      b <- truth kernel_layout (kernel refuse f) [(C_Scope, [(in_fuel "detail::BuilderFuel::Scope::operator bool" 0, [])])] r ;
                      ret (RVal (VBool (if b then false else true)))) ;
                x <- truth kernel_layout (kernel refuse f) [(C_Scope, [(in_fuel "detail::BuilderFuel::Scope::operator bool" 0, [])])] r ;
                if x then FAIL else ret CNext)
               (REST p2)))) Q E (State N n).
Proof.
  intros refuse f N n c0 ds L G r St FAIL REST Q E B Bu H0 HS.
  destruct (builder_fuel _ _ _ _ _ _ _ Bu) as (F & _ & Fb).
  apply (wp_fuel_frame refuse f (at_cell c0) N n r); [exact B | constructor | exact F | unfold fuel_bound in Fb; lia | exact H0 |].
  intros r' N' m n' -> L1 L2 A. assert (Hr : r' <= fuel_bound) by lia.
  destruct (builder_fuel_set _ _ _ _ _ _ _ _ _ Bu Hr A) as [Bn Un].
  exact (HS r' N' m n' eq_refl L1 L2 Bn Un).
Qed.
