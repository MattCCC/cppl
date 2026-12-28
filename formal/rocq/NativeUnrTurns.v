(* How often a lambda that is given to itself is unrolled. The evaluator
   unrolls it as often as its depth (NativeCxxSemantics.recursive), so the
   calls of it are bounded by a number that has nothing to do with the program.
   The kernel has one such lambda, `valid` of is_supported(const Type&): it is
   given a depth, returns at once where that is more than the literal of its
   guard, and gives itself the depth plus one. So the calls of it are bounded
   by the literal, in every store and for every platform.

   The proof runs the text twice, with many and with few unrollings, and shows
   that the two do the same (alike). What it has to know of the store is that
   the cell of the parameter holds the depth still when the lambda is called
   again: the text writes to one object only, the counter it captured, whose
   cell is another one. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxEquations NativeCxxFrames.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* ------------------------------------------------------------------------ *)
(* Two computations that do the same, and what they keep of the store.       *)

Section Alike.
Variable refuse : platform.
Variable near : nat.
(* The cell that may be written to. *)
Variable counter : nat.

(* The counter is there, and each cell of P holds its number still. *)
Definition held (s : state) (x : nat * Z) : Prop :=
  fst x <> counter /\ fst x < next s /\ lookup (fst x) (memory s) = Some (Cell 0 (VInt (KU 32) (snd x))).
Definition holding (P : list (nat * Z)) (s : state) : Prop := counter < next s /\ Forall (held s) P.

Lemma holding_grows : forall P s n, holding P s -> next s <= n -> holding P (State (memory s) n).
Proof.
  intros P s n [C H] L. split; [cbn [next]; lia|]. eapply Forall_impl; [|exact H]. intros x (A & B & E). repeat split; [exact A | cbn [next]; lia | exact E].
Qed.
Lemma holding_push : forall P s c, holding P s -> holding P (State ((next s, c) :: memory s) (S (next s))).
Proof.
  intros P s c [C H]. split; [cbn [next]; lia|]. eapply Forall_impl; [|exact H]. intros x (A & B & E).
  repeat split; [exact A | cbn [next]; lia |]. cbn [memory lookup]. rewrite (proj2 (Nat.eqb_neq _ _)) by lia. exact E.
Qed.
Lemma holding_kept : forall P s z, holding P s ->
  holding ((next s, z) :: P) (State ((next s, Cell 0 (VInt (KU 32) z)) :: memory s) (S (next s))).
Proof.
  intros P s z H. pose proof (holding_push P s (Cell 0 (VInt (KU 32) z)) H) as [C K]. split; [exact C|]. constructor; [|exact K].
  destruct H as [H _]. repeat split; cbn [fst snd next memory lookup]; [lia | lia |]. rewrite Nat.eqb_refl. reflexivity.
Qed.
Lemma holding_released : forall P s t t', holding P s -> holding P t -> release (next s) t = Some t' -> holding P t'.
Proof.
  intros P s t t' [_ Hs] [Ct Ht] R. unfold release in R. destruct (memory t) as [|[b c] M] eqn:Em; [discriminate R|].
  destruct (Nat.eqb_spec (next s) b) as [<-|]; [|discriminate R]. injection R as <-. split; [exact Ct|].
  rewrite Forall_forall in *. intros x I. destruct (Hs x I) as (_ & Lt & _). destruct (Ht x I) as (A & B & E).
  repeat split; [exact A | exact B |]. rewrite Em in E. cbn [lookup memory] in *. rewrite (proj2 (Nat.eqb_neq _ _)) in E by lia. exact E.
Qed.
Lemma holding_written : forall P s q c d, holding P s -> lookup q (memory s) = Some c ->
  q = counter \/ (forall z, contents c <> VInt (KU 32) z) -> holding P (State (update q d (memory s)) (next s)).
Proof.
  intros P s q c d [C H] L O. split; [exact C|]. eapply Forall_impl; [|exact H]. intros x (A & B & E). repeat split; [exact A | exact B |].
  cbn [memory]. rewrite (update_other q d (fst x) _ _ L); [exact E|]. intros <-. destruct O as [O|O]; [exact (A O)|].
  rewrite L in E. injection E as ->. exact (O _ eq_refl).
Qed.

(* m and m' have the same outcome, what is held is held at the end of it, and
   what they return is Q. *)
Definition alike (P : list (nat * Z)) {A} (Q : A -> Prop) (m m' : exec A) : Prop := forall s, holding P s ->
  m near s = m' near s /\
  match m near s with Some (Returned t a) => holding P t /\ Q a | Some (Raised t _) => holding P t | _ => True end.

Section Rules.
Variable P : list (nat * Z).
Local Abbreviation alike := (alike P).
Local Abbreviation any := (fun _ => True).

Lemma alike_weaken : forall A (Q R : A -> Prop) m m', alike Q m m' -> (forall a, Q a -> R a) -> alike R m m'.
Proof.
  intros A Q R m m' M W s H. destruct (M s H) as [E K]. split; [exact E|]. destruct (m near s) as [[t a|t e| |]|]; try exact K.
  exact (conj (proj1 K) (W a (proj2 K))).
Qed.
Lemma alike_ret : forall A (Q : A -> Prop) a, Q a -> alike Q (ret a) (ret a).
Proof. intros A Q a q s H. split; [reflexivity | exact (conj H q)]. Qed.
Lemma alike_undefined : forall A (Q : A -> Prop), alike Q undefined undefined.
Proof. intros A Q s H. split; [reflexivity | exact I]. Qed.
Lemma alike_diverge : forall A (Q : A -> Prop), alike Q diverge diverge.
Proof. intros A Q s H. split; [reflexivity | exact I]. Qed.
Lemma alike_raise : forall A (Q : A -> Prop) e, alike Q (raise e) (raise e).
Proof. intros A Q e s H. split; [reflexivity | exact H]. Qed.
Lemma alike_chain : forall A B (Q : A -> Prop) (R : B -> Prop) m m' f f', alike Q m m' -> (forall a, Q a -> alike R (f a) (f' a)) ->
  alike R (chain m f) (chain m' f').
Proof.
  intros A B Q R m m' f f' M F s H. unfold chain. destruct (M s H) as [<- K].
  destruct (m near s) as [[t a|t e| |]|]; try (split; [reflexivity | exact K]). exact (F a (proj2 K) t (proj1 K)).
Qed.
Lemma alike_of_option : forall A (Q : A -> Prop) o, (forall a, o = Some a -> Q a) -> alike Q (of_option o) (of_option o).
Proof. intros A Q [a|] H; [apply alike_ret, H; reflexivity | apply alike_undefined]. Qed.
Lemma alike_quiet : forall A (Q : A -> Prop) m m', alike Q m m' -> alike Q (quiet m) (quiet m').
Proof.
  intros A Q m m' M s H. unfold quiet. destruct (M s H) as [<- K]. destruct (m near s) as [[t a|t e| |]|]; (split; [reflexivity | first [exact K | exact I]]).
Qed.
Lemma alike_then : forall (Q : control -> Prop) m m' k k', alike Q m m' -> alike Q k k' -> alike Q (then_ m k) (then_ m' k').
Proof.
  intros Q m m' k k' M K. unfold then_. eapply alike_chain; [exact M|]. intros [| | |r] c; first [exact K | apply alike_ret, c].
Qed.
End Rules.

(* An object for the time of k. *)
Lemma alike_cell_at : forall P P' A (Q : A -> Prop) v k k',
  (forall s, holding P s -> holding (P' (next s)) (State ((next s, Cell 0 v) :: memory s) (S (next s)))) ->
  (forall a t, holding (P' a) t -> holding P t) ->
  (forall a, alike (P' a) Q (k (at_cell a)) (k' (at_cell a))) -> alike P Q (with_cell v k) (with_cell v k').
Proof.
  intros P P' A Q v k k' In Out K s H. unfold with_cell. destruct (K (next s) _ (In s H)) as [<- C].
  destruct (k _ near _) as [[t a|t e| |]|]; try (split; [reflexivity | exact I]);
    (split; [reflexivity|]); destruct (release (next s) t) as [t'|] eqn:R; try exact I.
  - exact (conj (holding_released P s t t' H (Out _ _ (proj1 C)) R) (proj2 C)).
  - exact (holding_released P s t t' H (Out _ _ C) R).
Qed.
Lemma alike_cell : forall P A (Q : A -> Prop) v k k', (forall a, alike P Q (k (at_cell a)) (k' (at_cell a))) ->
  alike P Q (with_cell v k) (with_cell v k').
Proof.
  intros P A Q v k k' K. apply (alike_cell_at P (fun _ => P)); [intros s H; exact (holding_push P s _ H) | auto | exact K].
Qed.
(* The object of an unsigned number, which the text does not write to. *)
Lemma alike_cell_kept : forall P A (Q : A -> Prop) z k k',
  (forall a, alike ((a, z) :: P) Q (k (at_cell a)) (k' (at_cell a))) ->
  alike P Q (with_cell (VInt (KU 32) z) k) (with_cell (VInt (KU 32) z) k').
Proof.
  intros P A Q z k k' K. apply (alike_cell_at P (fun a => (a, z) :: P)); [intros s H; exact (holding_kept P s z H) | | exact K].
  intros a t [C H]. split; [exact C | exact (Forall_inv_tail H)].
Qed.

(* ------------------------------------------------------------------------ *)
(* The operations.                                                           *)

Section Operations.
Variable P : list (nat * Z).
Local Abbreviation alike := (alike P).
Local Abbreviation any := (fun _ => True).

(* What an expression gives is not to be moved from; what a condition gives is
   a number. *)
Definition firm (r : rv) : Prop := match r with RMove _ => False | _ => True end.
Definition number (v : value) : Prop := match v with VInt _ _ => True | _ => False end.
Definition numeric (r : rv) : Prop := match r with RVal v => number v | _ => False end.

Ltac still := let s := fresh in let H := fresh in intros s H; split; [reflexivity|]; cbn; first [exact H | exact (conj H I) | exact I].
Lemma alike_load : forall p, alike any (load p) (load p).
Proof. intros p s H. split; [reflexivity|]. unfold load. destruct (fetch _ p) as [[]|]; first [exact (conj H I) | exact I]. Qed.
Lemma alike_peek : forall p, alike any (peek p) (peek p).
Proof. intros p s H. split; [reflexivity|]. unfold peek. destruct (fetch _ p); first [exact (conj H I) | exact I]. Qed.
Lemma alike_part : forall p i, alike any (part p i) (part p i).
Proof.
  intros p i s H. split; [reflexivity|]. unfold part. destruct (lookup _ _) as [c|]; [|exact I].
  destruct (current p c); first [exact (conj H I) | exact I].
Qed.
Lemma alike_read : forall r, alike any (read r) (read r).
Proof. intros [v|p|p]; [apply alike_ret; exact I | apply alike_load | apply alike_load]. Qed.
Lemma alike_acquire : forall ds, alike any (acquire refuse ds) (acquire refuse ds).
Proof.
  intros ds s H. split; [reflexivity|]. unfold acquire. pose proof (holding_grows P s (S (next s)) H ltac:(lia)) as G.
  destruct (serve _ _ _ ds); [exact G | exact (conj G I)].
Qed.
Lemma alike_copy : forall v, alike any (copy refuse v) (copy refuse v).
Proof.
  intros v. unfold copy. destruct (copying v).
  - destruct (owns_storage v); [|apply alike_ret; exact I]. eapply alike_chain; [apply alike_acquire|]. intros _ _. apply alike_ret. exact I.
  - eapply alike_chain; [apply alike_acquire|]. intros _ _. apply alike_raise.
  - apply alike_undefined.
Qed.
Lemma alike_obtain : forall r, firm r -> alike any (obtain refuse r) (obtain refuse r).
Proof.
  intros [v|p|p] F; [apply alike_ret; exact I | | contradiction F]. unfold obtain.
  eapply alike_chain; [apply alike_load | intros v _; apply alike_copy].
Qed.
Lemma alike_observe : forall m v, alike number (observe m v) (observe m v).
Proof.
  intros m v. unfold observe. destruct m; try apply alike_undefined; destruct v; try apply alike_undefined;
    first [apply alike_ret; exact I | eapply alike_chain; [apply alike_of_option; intros; exact I | intros; apply alike_ret; exact I]].
Qed.
Lemma alike_elements : forall r, alike any (elements r) (elements r).
Proof.
  assert (Sp : forall p f n, alike any (span_places p f n) (span_places p f n)).
  { intros [a [g|] p] f n; unfold span_places; cbn [path]; destruct p as [|[] [|? ?]]; destruct a, f, n;
      first [apply alike_undefined | apply alike_ret; exact I
            | eapply alike_chain; [apply alike_part | intros; apply alike_ret; exact I]]. }
  assert (El : forall p, alike any (elements (RLoc p)) (elements (RLoc p))).
  { intros p. unfold elements. eapply alike_chain; [apply alike_load|]. intros v _. eapply alike_chain; [apply alike_part|].
    intros q _. destruct v; first [apply alike_undefined | apply alike_ret; exact I | apply Sp]. }
  intros [v|p|p]; [destruct v; first [apply Sp | apply alike_undefined] | apply El | exact (El p)].
Qed.

Section Program.
Variable layout : sym -> option (list (sym * rty * option value)).

Lemma alike_initialize : forall t v, alike any (initialize refuse layout t v) (initialize refuse layout t v).
Proof.
  intros t v. unfold initialize.
  assert (Co : alike any (of_option (coerce layout conversion_depth t v)) (of_option (coerce layout conversion_depth t v)))
    by (apply alike_of_option; intros; exact I).
  destruct t; try exact Co; destruct v as [| | | | | | | | | | | | | | | | |xs| | |]; try exact Co.
  - destruct xs as [|[] [|[] [|]]]; try exact Co; destruct i; try exact Co.
    eapply alike_chain; [apply alike_load|]. intros [] _; try apply alike_undefined.
    eapply alike_chain; [apply alike_acquire|]. intros _ _. apply alike_ret. exact I.
  - assert (Cp : alike any (w <- of_option (coerce layout conversion_depth (RVec t) (VInit xs)) ; copy refuse w)
                           (w <- of_option (coerce layout conversion_depth (RVec t) (VInit xs)) ; copy refuse w)).
    { eapply alike_chain; [apply alike_of_option; intros; exact I | intros w _; apply alike_copy]. }
    destruct xs as [|x xs]; [exact Co|]. destruct x; try exact Cp. destruct i; try exact Cp.
    destruct xs as [|y [|? ?]]; try exact Cp; destruct y; try exact Cp.
    eapply alike_chain; [apply alike_load|]. intros [] _; first [apply alike_undefined | apply alike_copy].
Qed.
Lemma alike_into : forall t r, firm r -> alike any (into refuse layout t r) (into refuse layout t r).
Proof.
  intros t r F. assert (Go : alike any (v <- obtain refuse r ; initialize refuse layout t v) (v <- obtain refuse r ; initialize refuse layout t v)).
  { eapply alike_chain; [apply alike_obtain, F | intros v _; apply alike_initialize]. }
  unfold into. destruct t; try exact Go; destruct r as [v|p|p]; try exact Go; [|contradiction F].
  eapply alike_chain; [apply alike_load|]. intros [] _; try apply alike_undefined; [|apply alike_ret; exact I].
  eapply alike_chain; [apply alike_part|]. intros q _. apply alike_ret. exact I.
Qed.
(* A number is converted to an integer type. *)
Lemma into_number : forall k l z s, into refuse layout (RInt k) (RVal (VInt l z)) near s = Some (Returned s (VInt k (convert k z))).
Proof. reflexivity. Qed.
Lemma alike_into_number : forall k r, numeric r -> alike number (into refuse layout (RInt k) r) (into refuse layout (RInt k) r).
Proof.
  intros k [[]| |] F; try contradiction F. intros s H. rewrite into_number. split; [reflexivity | exact (conj H I)].
Qed.
Lemma alike_reference : forall A (Q : A -> Prop) t r k k', (forall p, alike Q (k p) (k' p)) ->
  alike Q (bind_reference refuse layout t r k) (bind_reference refuse layout t r k').
Proof.
  intros A Q t [v|p|p] k k' K; unfold bind_reference.
  - eapply alike_chain; [apply alike_initialize|]. intros w _. apply alike_cell. intros a. apply K.
  - destruct t; try apply K; (eapply alike_chain; [apply alike_peek|]; intros v _; destruct (_ || _); [apply K | apply alike_undefined]).
  - destruct t; try apply K; (eapply alike_chain; [apply alike_peek|]; intros v _; destruct (_ || _); [apply K | apply alike_undefined]).
Qed.

(* The built-in operators. *)
Lemma alike_equality : forall x y, alike any (equality x y) (equality x y).
Proof.
  assert (Op : forall o, alike any (of_option (A := bool) o) (of_option o)) by (intros o; apply alike_of_option; intros; exact I).
  intros x y. unfold equality.
  destruct x as [k a|e a|s|c fs|t vs|t o|t e g v|v|i v|o|o|o k v rs|o|p|p f n|p i|c|xs| | |k]; try apply Op;
    try (destruct o as [q|]); destruct y as [l b|e' b|s'|c' fs'|t' vs'|t' o'|t' e' g' v'|v'|i' v'|o'|o'|o' k' v' rs'|o'|p'|p' f' n'|p' i'|c'|xs'| | |k'];
    try apply Op; try (apply alike_ret; exact I); try (destruct o' as [q'|]); try apply Op; try (apply alike_ret; exact I).
  - destruct (arith BEq k a l b) as [[? z]|]; [apply alike_ret; exact I | apply alike_undefined].
  - cbn [same_pointer]. eapply alike_chain; [apply alike_peek|]. intros _ _. eapply alike_chain; [apply alike_peek|]. intros _ _.
    apply alike_ret. exact I.
  - eapply alike_chain; [apply alike_peek|]. intros _ _. eapply alike_chain; [apply alike_peek|]. intros _ _.
    destruct (same_place p p'); [apply alike_ret; exact I | apply alike_undefined].
Qed.
Definition comparison_of (o : binop) : bool := match o with BEq | BNe | BLt | BLe | BGt | BGe => true | _ => false end.
Lemma alike_comparison : forall o x y, comparison_of o = true -> alike number (binary refuse o x y) (binary refuse o x y).
Proof.
  intros o x y C.
  assert (Eq : forall f : bool -> value, (forall b, number (f b)) ->
    alike number (b <- equality x y ; ret (f b)) (b <- equality x y ; ret (f b))).
  { intros f F. eapply alike_chain; [apply alike_equality | intros b _; apply alike_ret, F]. }
  assert (Num : forall r, alike number (integer r) (integer r)) by (intros [[]|]; [apply alike_ret; exact I | apply alike_undefined]).
  unfold binary. destruct o; try discriminate C; try (apply Eq; intros; exact I);
    destruct x; try apply alike_undefined; destruct y; try apply alike_undefined; try apply Num;
      (destruct (Pos.eqb _ _); [apply alike_ret; exact I | apply alike_undefined]).
Qed.
Lemma alike_truthy : forall v, number v -> alike any (truthy v) (truthy v).
Proof. intros [k z| | | | | | | | | | | | | | | | | | | |] N; try contradiction N. destruct k; first [apply alike_undefined | apply alike_ret; exact I]. Qed.

(* Members and elements. *)
Lemma alike_field : forall b f r, firm r -> alike firm (field_access b f r) (field_access b f r).
Proof.
  intros b f [v|p|p] F; [| |contradiction F]; unfold field_access.
  - destruct v; try apply alike_undefined. destruct (field_get f fields) as [w|]; [|apply alike_undefined].
    destruct w; apply alike_ret; exact I.
  - cbv zeta. destruct b; [|apply alike_ret; exact I]. eapply alike_chain; [apply alike_peek|]. intros w _. apply alike_ret. destruct w; exact I.
Qed.
Lemma alike_subscript : forall r i, alike firm (subscript r i) (subscript r i).
Proof.
  intros r i. unfold subscript. eapply alike_chain; [apply alike_of_option; intros; exact I|]. intros n _.
  assert (At : forall p j, alike firm (q <- part p j ; ret (RLoc q)) (q <- part p j ; ret (RLoc q)))
    by (intros; eapply alike_chain; [apply alike_part | intros; apply alike_ret; exact I]).
  assert (Obj : forall p, let m := v <- load p ; match v with
      | VVec _ xs => if Nat.ltb n (List.length xs) then q <- part p (PIdx n) ; ret (RLoc q) else undefined
      | VSpan q f c => if Nat.ltb n c then q <- part q (PIdx (f + n)) ; ret (RLoc q) else undefined
      | VStr s => match String.get n s with
                  | Some c => ret (RVal (VInt KChar (Z.of_N (Ascii.N_of_ascii c)))) | None => undefined end
      | _ => undefined end in alike firm m m).
  { intros p m. subst m. eapply alike_chain; [apply alike_load|]. intros [] _; try apply alike_undefined.
    - destruct (String.get n s); [apply alike_ret; exact I | apply alike_undefined].
    - destruct (Nat.ltb _ _); [apply At | apply alike_undefined].
    - destruct (Nat.ltb _ _); [apply At | apply alike_undefined]. }
  destruct r as [v|p|p]; [|apply Obj | apply Obj]. destruct v; try apply alike_undefined.
  - destruct (String.get n s); [apply alike_ret; exact I | apply alike_undefined].
  - destruct (Nat.ltb _ _); [apply At | apply alike_undefined].
Qed.
Lemma alike_holds : forall t r, alike any (holds t r) (holds t r).
Proof.
  intros t r. unfold holds. eapply alike_chain; [apply alike_read|]. intros [] _; first [apply alike_undefined | apply alike_ret; exact I].
Qed.
Lemma alike_get_alternative : forall t r, firm r -> alike firm (get_alternative t r) (get_alternative t r).
Proof.
  intros t r F. unfold get_alternative. eapply alike_chain; [apply alike_read|]. intros [] _; try apply alike_undefined.
  destruct (has_type t v); [|apply alike_raise]. destruct r as [w|p|p]; [| |contradiction F].
  - apply alike_ret. exact I.
  - eapply alike_chain; [apply alike_part | intros; apply alike_ret; exact I].
Qed.

(* A subscript with a number. Of a map it may insert a row, and what is
   written to then is a map, so it is none of the cells that hold a number. *)
Lemma position_still : forall key rows i s, match position natural_order key rows i near s with
  | Some (Returned t _) => t = s | Some Undefined => True | _ => False end.
Proof.
  intros key rows. induction rows as [|[k v] rows IH]; intros i s; cbn [position]; [reflexivity|].
  unfold chain. unfold natural_order at 1. destruct k; try exact I. destruct key as [l y| | | | | | | | | | | | | | | | | | | |]; try exact I.
  destruct (ikind_eqb k l); [|exact I]. unfold ret at 1. cbv beta iota. destruct (Z.ltb z y); [apply IH|].
  unfold natural_order. destruct (ikind_eqb l k); [reflexivity | exact I].
Qed.
Lemma written_map : forall s p o k w rows v s', holding P s -> fetch (memory s) p = Some (VMap o k w rows) -> memory s' = memory s ->
  next s <= next s' -> match store true p v near s' with Some (Returned t _) => holding P t | Some Undefined => True | _ => False end.
Proof.
  intros s p o k w rows v [M' n'] H F E L. cbn [memory next] in *. subst M'. unfold store, assign. unfold fetch in F. cbn [memory next].
  destruct (lookup (root p) (memory s)) as [c|] eqn:Lk; [|discriminate F]. destruct (current p c); [|discriminate F].
  destruct (path_set (path p) v (contents c)) as [u|]; [|exact I].
  pose proof (holding_written P s (root p) c (Cell (S (generation c)) u) H Lk) as W.
  refine (holding_grows P _ n' (W _) L). right. intros z Ec. rewrite Ec in F. destruct (path p) as [|[] ?]; discriminate F.
Qed.
Lemma alike_index : forall (call call' : positive -> list rv -> exec rv) us us' r i, number i ->
  alike firm (index_any layout refuse call us r (RVal i)) (index_any layout refuse call' us' r (RVal i)).
Proof.
  intros call call' us us' r i N.
  assert (Sub : alike firm (n <- read (RVal i) ; subscript r n) (n <- read (RVal i) ; subscript r n))
    by (eapply alike_chain; [apply alike_read | intros; apply alike_subscript]).
  assert (Mapped : forall p s k w rows, holding P s -> fetch (memory s) p = Some (VMap None k w rows) ->
    let m c u := (key <- obtain refuse (RVal i) ; with_order c u p (fun less => map_subscript refuse layout less p key)) in
    m call us near s = m call' us' near s /\
    match m call us near s with Some (Returned t a) => holding P t /\ firm a | Some (Raised t _) => holding P t | _ => True end).
  { intros p s k w rows H F m.
    assert (E : forall c u, m c u near s = map_subscript refuse layout natural_order p i near s).
    { intros c u. subst m. unfold with_order, as_map, chain, load. cbn [obtain ret]. unfold ret. cbv beta iota. rewrite F. reflexivity. }
    rewrite !E. split; [reflexivity|]. clear m E.
    pose (reads := fun t => holding P t /\ fetch (memory t) p = Some (VMap None k w rows)).
    pose (goes := fun (In : state -> Prop) A (m : exec A) (Out : state -> A -> Prop) => forall t, In t ->
      match m near t with Some (Returned u a) => Out u a | Some (Raised u _) => holding P u | _ => True end).
    assert (Then : forall In A (m : exec A) Mid B (f : A -> exec B) Out, goes In A m Mid -> (forall a, goes (fun t => Mid t a) B (f a) Out) ->
      goes In B (chain m f) Out).
    { intros In A m Mid B f Out M G t It. specialize (M t It). unfold chain. destruct (m near t) as [[u a|u e| |]|]; try exact M. exact (G a u M). }
    assert (Row : forall j, goes (holding P) rv (q <- part p j ; ret (RLoc (member q s_second))) (fun t a => holding P t /\ firm a)).
    { intros j t Ht. unfold chain, part. destruct (lookup _ (memory t)) as [c|]; [|exact I]. destruct (current p c); [exact (conj Ht I) | exact I]. }
    enough (G : goes reads rv (map_subscript refuse layout natural_order p i) (fun t a => holding P t /\ firm a)) by exact (G s (conj H F)).
    unfold map_subscript. eapply Then with (Mid := fun t m => reads t /\ m = (None, k, w, rows)).
    { intros t [Ht Ft]. unfold as_map, chain, load. rewrite Ft. exact (conj (conj Ht Ft) eq_refl). }
    intros m t [It ->]. revert t It. eapply Then with (Mid := fun t _ => reads t).
    { intros t It. destruct (coerce _ _ _ _); [exact It | exact I]. }
    intros key. eapply Then with (Mid := fun t _ => reads t).
    { intros t It. pose proof (position_still key rows 0 t) as Ps.
      destruct (position natural_order key rows 0 near t) as [[u at_|? ?| |]|]; try contradiction Ps; [subst u; exact It | exact I]. }
    intros at_. eapply Then with (Mid := fun t _ => holding P t); [|intros _; apply Row].
    destruct (snd at_); [intros t [Ht _]; exact Ht|]. eapply Then with (Mid := fun t _ => reads t).
    { intros t It. destruct (blank _ _ _); [exact It | exact I]. }
    intros v. eapply Then with (Mid := fun t _ => reads t).
    { intros t [Ht Ft]. unfold acquire. pose proof (holding_grows P t (S (next t)) Ht ltac:(lia)) as G.
      destruct (serve _ _ _ _); [exact G | exact (conj G Ft)]. }
    intros _ t [Ht Ft].
    pose proof (written_map t p None k w rows (VMap None k w (insert_at (fst at_) (key, v) rows)) t Ht Ft eq_refl (le_n _)) as W.
    destruct (store true p _ near t) as [[u a|u e| |]|]; try contradiction W; [exact W | exact I]. }
  assert (Seen : forall B (f : value -> exec B) p s, chain (load p) f near s = match fetch (memory s) p with
    | Some VMoved | Some (VUninit _) | None => Some Undefined | Some v => f v near s end).
  { intros B f p s. unfold chain, load. destruct (fetch (memory s) p) as [[]|]; reflexivity. }
  intros s H. unfold index_any. destruct r as [v|p|p]; cbn [read].
  - destruct v; try exact (Sub s H). destruct order; [split; [reflexivity | exact I] | exact (Sub s H)].
  - rewrite !Seen. destruct (fetch (memory s) p) as [v|] eqn:F; [|split; [reflexivity | exact I]].
    destruct v; try exact (Sub s H); try (split; [reflexivity | exact I]).
    destruct order; [split; [reflexivity | exact I]|]. exact (Mapped p s _ _ _ H F).
  - rewrite !Seen. destruct (fetch (memory s) p) as [v|] eqn:F; [|split; [reflexivity | exact I]].
    destruct v; try exact (Sub s H); try (split; [reflexivity | exact I]).
    destruct order; [split; [reflexivity | exact I]|]. exact (Mapped p s _ _ _ H F).
Qed.

(* The counter is counted, whatever it holds. *)
Lemma alike_counted : forall o i, number i ->
  alike (eq (RLoc (at_cell counter))) (compound refuse layout o (at_cell counter) (RVal i)) (compound refuse layout o (at_cell counter) (RVal i)).
Proof.
  intros o i N. unfold compound. eapply alike_chain; [apply alike_read|]. intros y _. eapply alike_chain; [apply alike_load|]. intros x _.
  assert (Bin : alike any (binary refuse o x y) (binary refuse o x y)).
  { assert (Num : forall r, alike any (integer r) (integer r)) by (intros [[]|]; [apply alike_ret; exact I | apply alike_undefined]).
    assert (Str : forall ds v, alike any (acquire refuse ds ;; ret (VStr v)) (acquire refuse ds ;; ret (VStr v)))
      by (intros; eapply alike_chain; [apply alike_acquire | intros; apply alike_ret; exact I]).
    unfold binary. destruct o; try (eapply alike_chain; [apply alike_equality | intros; apply alike_ret; exact I]);
      destruct x; try apply alike_undefined; destruct y; try apply alike_undefined; try apply Num; try apply Str;
      try (apply alike_ret; exact I); try (destruct (Pos.eqb _ _); first [apply alike_ret; exact I | apply alike_undefined]).
    unfold order_int. destruct (both _ _); [apply alike_ret; exact I | apply alike_undefined]. }
  eapply alike_chain; [exact Bin|]. intros z _. eapply alike_chain with (Q := any); [|intros _ _; apply alike_ret; reflexivity].
  unfold store_converted. eapply alike_chain; [apply alike_peek|]. intros old _. eapply alike_chain; [apply alike_of_option; intros; exact I|].
  intros w _ s H. split; [reflexivity|]. unfold store, assign. cbn [root at_cell].
  destruct (lookup counter (memory s)) as [c|] eqn:L; [|exact I]. cbn [current version path path_set].
  exact (conj (holding_written P s counter c _ H L (or_introl eq_refl)) I).
Qed.
(* The depth is read as it was given, and one is added to it. *)
Lemma alike_depth : forall a z, In (a, z) P -> alike (eq (VInt (KU 32) z)) (read (RLoc (at_cell a))) (read (RLoc (at_cell a))).
Proof.
  intros a z M s H. split; [reflexivity|]. destruct (proj1 (Forall_forall _ _) (proj2 H) _ M) as (_ & _ & E). cbn [fst snd] in E.
  cbn [read]. unfold load, fetch. cbn [root at_cell]. rewrite E. cbn [current version path path_get contents]. exact (conj H eq_refl).
Qed.
Lemma unsigned_in : forall z, (0 <= z < 2 ^ 32)%Z -> in_kind (KU 32) z = true.
Proof. intros z R. unfold in_kind. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. Qed.
Lemma unsigned_kept : forall z, (0 <= z < 2 ^ 32)%Z -> convert (KU 32) z = z.
Proof. intros z R. unfold convert. rewrite (unsigned_in z R). reflexivity. Qed.
Lemma one_deeper : forall z,(0 <= z < 2 ^ 32 - 1)%Z -> arith BAdd (KU 32) z (KI 32) 1 = Some (KU 32, (z + 1)%Z).
Proof.
  intros z R. unfold arith. replace (both (KU 32) (KI 32)) with (Some (KU 32)) by reflexivity. cbv zeta.
  rewrite !(unsigned_kept z), !(unsigned_kept 1) by lia. unfold represent. rewrite unsigned_in by lia. reflexivity.
Qed.
Lemma alike_deeper : forall z, (0 <= z < 2 ^ 32 - 1)%Z -> alike (eq (VInt (KU 32) (z + 1)))
  (binary refuse BAdd (VInt (KU 32) z) (VInt (KI 32) 1)) (binary refuse BAdd (VInt (KU 32) z) (VInt (KI 32) 1)).
Proof. intros z R. unfold binary. rewrite (one_deeper z R). apply alike_ret. reflexivity. Qed.
End Program.

(* Groups of one operand and of two from which nothing is moved. *)
Lemma alike_one : forall A (Q : rv -> Prop) (R : A -> Prop) u u' k k', alike Q (act u) (act u') ->
  (forall r, Q r -> alike R (k [r]) (k' [r])) -> alike R (operands refuse false [u] k) (operands refuse false [u'] k').
Proof.
  intros A Q R u u' k k' U K. assert (E : forall w, interfere [w] = false) by (intros [[] m sp]; reflexivity).
  unfold operands. rewrite !E. cbn [in_turn]. eapply alike_chain; [exact U | exact K].
Qed.
Lemma alike_two : forall A (Q Q' : rv -> Prop) (R : A -> Prop) u v u' v' k k', kind u = kind u' -> kind v = kind v' ->
  spent u = [] -> spent v = [] -> spent u' = [] -> spent v' = [] -> alike Q (act u) (act u') -> alike Q' (act v) (act v') ->
  (forall r q, Q r -> Q' q -> alike R (k [r; q]) (k' [r; q])) ->
  alike R (operands refuse false [u; v] k) (operands refuse false [u'; v'] k').
Proof.
  intros A Q Q' R [ku mu su] [kv mv sv] [ku' mu' su'] [kv' mv' sv'] k k'. cbn [kind act spent]. intros <- <- -> -> -> -> U V K.
  unfold operands. replace (interfere [Operand ku mu' []; Operand kv mv' []]) with (interfere [Operand ku mu []; Operand kv mv []])
    by (destruct ku, kv; reflexivity).
  destruct (interfere _); [|cbn [in_turn]; eapply alike_chain; [exact U|]; intros r q; eapply alike_chain; [exact V|]; intros; apply K; assumption].
  intros s H. unfold among. cbn [free all_spent joined spent]. unfold in_any_order. cbn [List.length indexed].
  assert (Uv : alike R (r <- mu ; q <- mv ; k [r; q]) (r <- mu' ; q <- mv' ; k' [r; q])).
  { eapply alike_chain; [exact U|]. intros r qr. eapply alike_chain; [exact V|]. intros q qq. exact (K r q qr qq). }
  assert (Vu : alike R (q <- mv ; r <- mu ; k [r; q]) (q <- mv' ; r <- mu' ; k' [r; q])).
  { eapply alike_chain; [exact V|]. intros q qq. eapply alike_chain; [exact U|]. intros r qr. exact (K r q qr qq). }
  pose proof (holding_grows P s (S (next s)) H ltac:(lia)) as G. generalize (turn refuse (next s)). intros code.
  assert (D : code mod 2 = 0 \/ code mod 2 = 1) by (pose proof (Nat.mod_upper_bound code 2 ltac:(lia)); lia).
  cbn [ordered]. destruct D as [-> | ->]; cbn [taken_out]; rewrite Nat.mod_1_r; cbn [taken_out].
  - exact (Uv _ G).
  - exact (Vu _ G).
Qed.

(* A call of a member function, on an object of the class. *)
Lemma alike_member_call : forall (R : rv -> Prop) (call call' : positive -> list rv -> exec rv) c i r args,
  alike R (call i (r :: args)) (call' i (r :: args)) -> alike R (call_member call c i r args) (call_member call' c i r args).
Proof.
  intros R call call' c i r args K. unfold call_member. eapply alike_chain with (Q := any).
  - destruct r; [apply alike_ret; exact I | apply alike_peek | apply alike_peek].
  - intros v _. destruct v; try apply alike_undefined. destruct (Pos.eqb _ _); [exact K | apply alike_undefined].
Qed.
Lemma alike_truth : forall (call call' : positive -> list rv -> exec rv) us us' r, numeric r -> alike any (truth call us r) (truth call' us' r).
Proof.
  intros call call' us us' [[]| |] F; try contradiction F. unfold truth. eapply alike_chain with (Q := eq (VInt k z)); [apply alike_ret; reflexivity|].
  intros v <-. exact (alike_truthy (VInt k z) I).
Qed.
Lemma alike_for_each : forall (Q : control -> Prop) b b', Q CNext -> (forall p, alike Q (b p) (b' p)) ->
  forall ps, alike Q (for_each ps b) (for_each ps b').
Proof.
  intros Q b b' N B ps. induction ps as [|p ps IH]; cbn [for_each]; [apply alike_ret, N|].
  eapply alike_chain; [apply B|]. intros [| | |r] c; first [exact IH | apply alike_ret; first [exact N | exact c]].
Qed.

(* ------------------------------------------------------------------------ *)
(* Expressions and statements, run in two environments.                      *)

Section Texts.
Variables (N : names) (global : string -> option value) (layout : sym -> option (list (sym * rty * option value))) (T : tables).
Variables call call' : positive -> list rv -> exec rv.
Variable sc : scope.
Variables env env' : environment.
Local Abbreviation ev e := (eval N global layout refuse T call sc env e).
Local Abbreviation ev' e := (eval N global layout refuse T call' sc env' e).
Local Open Scope string_scope.

Definition place_of (b : binding) : option place := match b with BObj _ p | BRef _ p => Some p | _ => None end.

Lemma alike_literal : forall z s v, literal_value z s = Some v -> alike (eq (RVal v)) (ev (EInt z s)) (ev' (EInt z s)).
Proof. intros z s v E. cbn [eval]. rewrite E. cbn [of_option]. eapply alike_chain with (Q := eq v); [apply alike_ret; reflexivity | intros ? <-; apply alike_ret; reflexivity]. Qed.
Lemma alike_object : forall x ts b b' p, String.eqb x "std::is_same_v" = false -> assoc x env = Some b -> assoc x env' = Some b' ->
  place_of b = Some p -> place_of b' = Some p -> alike (eq (RLoc p)) (ev (EId x ts)) (ev' (EId x ts)).
Proof.
  intros x ts b b' p X E E' B B'. rewrite !eval_name, X. unfold variable_named. rewrite E, E'.
  destruct b; try discriminate B; injection B as ->; destruct b'; try discriminate B'; injection B' as ->; apply alike_ret; reflexivity.
Qed.
Lemma alike_free : forall x ts, String.eqb x "std::is_same_v" = false -> assoc x env = None -> assoc x env' = None ->
  this_place env = this_place env' -> alike firm (ev (EId x ts)) (ev' (EId x ts)).
Proof.
  intros x ts X E E' Th. rewrite !eval_name, X. unfold variable_named. rewrite E, E', <- Th. destruct (existsb _ _).
  - destruct (this_place env) as [p|]; [|apply alike_undefined]. destruct (intern N x); [|apply alike_undefined]. apply alike_field. exact I.
  - destruct (enumerator N sc x); [apply alike_ret; exact I|]. destruct (scoped_lookup global sc x); [apply alike_ret; exact I | apply alike_undefined].
Qed.
Lemma alike_member : forall a f, alike firm (ev a) (ev' a) -> alike firm (ev (EMember a f)) (ev' (EMember a f)).
Proof.
  intros a f A. rewrite !eval_member. eapply alike_chain; [exact A|]. intros r F. destruct (intern N f); [apply alike_field, F | apply alike_undefined].
Qed.
Lemma alike_element : forall a z s v, literal_value z s = Some v -> alike firm (ev a) (ev' a) -> alike firm (ev (EIndex a (EInt z s))) (ev' (EIndex a (EInt z s))).
Proof.
  intros a z s v E A. rewrite !eval_index. eapply alike_chain; [exact A|]. intros r F. eapply alike_chain; [exact (alike_literal z s v E)|].
  intros ? <-. apply alike_index. unfold literal_value in E.
  destruct s; repeat match type of E with (if ?b then _ else _) = _ => destruct b end; try discriminate E; injection E as <-; exact I.
Qed.
Lemma alike_count : forall x ts b b', String.eqb x "std::is_same_v" = false -> assoc x env = Some b -> assoc x env' = Some b' ->
  place_of b = Some (at_cell counter) -> place_of b' = Some (at_cell counter) ->
  alike firm (ev (EUn UPreInc (EId x ts))) (ev' (EUn UPreInc (EId x ts))).
Proof.
  intros x ts b b' X E E' B B'. rewrite !eval_unary. eapply alike_chain; [exact (alike_object x ts b b' _ X E E' B B')|]. intros ? <-.
  eapply alike_weaken; [apply alike_counted; exact I | intros ? <-; exact I].
Qed.
Lemma alike_not : forall a, alike numeric (ev a) (ev' a) -> alike numeric (ev (EUn UNot a)) (ev' (EUn UNot a)).
Proof.
  intros a A. rewrite !eval_unary. eapply alike_chain; [exact A|]. intros r F. eapply alike_chain; [apply alike_truth, F|].
  intros b _. apply alike_ret. exact I.
Qed.
Lemma alike_or : forall a b, alike numeric (ev a) (ev' a) -> alike numeric (ev b) (ev' b) -> alike numeric (ev (EBin BLogOr a b)) (ev' (EBin BLogOr a b)).
Proof.
  intros a b A B. rewrite !eval_binary. eapply alike_chain; [exact A|]. intros r F. eapply alike_chain; [apply alike_truth, F|].
  intros [] _; [apply alike_ret; exact I|]. eapply alike_chain; [exact B|]. intros q G. eapply alike_chain; [apply alike_truth, G|].
  intros y _. apply alike_ret. exact I.
Qed.
Lemma alike_and : forall a b, alike numeric (ev a) (ev' a) -> alike numeric (ev b) (ev' b) -> alike numeric (ev (EBin BLogAnd a b)) (ev' (EBin BLogAnd a b)).
Proof.
  intros a b A B. rewrite !eval_binary. eapply alike_chain; [exact A|]. intros r F. eapply alike_chain; [apply alike_truth, F|].
  intros [] _; [|apply alike_ret; exact I]. eapply alike_chain; [exact B|]. intros q G. eapply alike_chain; [apply alike_truth, G|].
  intros y _. apply alike_ret. exact I.
Qed.
(* The operands of a comparison that do not interfere: at most one acts, and
   nothing is moved from. *)
Definition apart (a b : expr) : bool :=
  negb (interfere [Operand (role_of a) (ret (RVal VUnit)) (map (fun _ => ret (RVal VUnit)) (moved_names a));
                   Operand (role_of b) (ret (RVal VUnit)) (map (fun _ => ret (RVal VUnit)) (moved_names b))]).
Lemma apart_operands : forall a b (m m' : exec rv) (e : environment), apart a b = true ->
  interfere [operand_of N global T sc e a m; operand_of N global T sc e b m'] = false.
Proof.
  intros a b m m' e. unfold apart, operand_of, interfere. cbn [concerned changing kind spent].
  destruct (role_of a), (role_of b), (moved_names a), (moved_names b); cbn; intros H; first [reflexivity | discriminate H].
Qed.
Definition strict (o : binop) : bool := match o with BLogAnd | BLogOr => false | _ => true end.
Lemma eval_apart : forall c e o a b, strict o = true -> apart a b = true -> eval N global layout refuse T c sc e (EBin o a b) =
  (r <- eval N global layout refuse T c sc e a ; x <- read r ; r <- eval N global layout refuse T c sc e b ; y <- read r ;
   v <- binary refuse o x y ; ret (RVal v)).
Proof.
  intros c e o a b C Ap. rewrite eval_binary. destruct o; try discriminate C; cbv zeta; rewrite ?apart_operands by exact Ap; reflexivity.
Qed.
Lemma alike_compare : forall o a b, comparison_of o = true -> apart a b = true -> alike any (ev a) (ev' a) -> alike any (ev b) (ev' b) ->
  alike numeric (ev (EBin o a b)) (ev' (EBin o a b)).
Proof.
  intros o a b C Ap A B. rewrite !eval_apart by (first [exact Ap | destruct o; first [reflexivity | discriminate C]]).
  eapply alike_chain; [exact A|]. intros r _. eapply alike_chain; [apply alike_read|]. intros x _.
  eapply alike_chain; [exact B|]. intros q _. eapply alike_chain; [apply alike_read|]. intros y _.
  eapply alike_chain; [apply alike_comparison, C|]. intros v F. apply alike_ret. exact F.
Qed.
(* The depth, which its cell still holds, plus one; and the depth when it is
   more than a literal, which makes a condition true whatever stands before. *)
Lemma alike_plus_one : forall x b b' a z, String.eqb x "std::is_same_v" = false -> assoc x env = Some b -> assoc x env' = Some b' ->
  place_of b = Some (at_cell a) -> place_of b' = Some (at_cell a) -> In (a, z) P -> (0 <= z < 2 ^ 32 - 1)%Z ->
  alike (eq (RVal (VInt (KU 32) (z + 1)))) (ev (EBin BAdd (EId x []) (EInt 1 SufNone))) (ev' (EBin BAdd (EId x []) (EInt 1 SufNone))).
Proof.
  intros x b b' a z X E E' B B' M R. rewrite !eval_apart by reflexivity.
  eapply alike_chain; [exact (alike_object x [] b b' _ X E E' B B')|]. intros ? <-. eapply alike_chain; [apply alike_depth, M|]. intros ? <-.
  eapply alike_chain; [apply (alike_literal 1 SufNone (VInt (KI 32) 1)); reflexivity|]. intros ? <-.
  eapply alike_chain with (Q := eq (VInt (KI 32) 1)); [apply alike_ret; reflexivity|]. intros ? <-.
  eapply alike_chain; [apply alike_deeper, R|]. intros ? <-. apply alike_ret. reflexivity.
Qed.
Lemma alike_exceeds : forall x b b' a z l, String.eqb x "std::is_same_v" = false -> assoc x env = Some b -> assoc x env' = Some b' ->
  place_of b = Some (at_cell a) -> place_of b' = Some (at_cell a) -> In (a, z) P -> (0 <= l < 2 ^ 31)%Z -> (l < z < 2 ^ 32)%Z ->
  alike (eq (RVal (VBool true))) (ev (EBin BGt (EId x []) (EInt l SufNone))) (ev' (EBin BGt (EId x []) (EInt l SufNone))).
Proof.
  intros x b b' a z l X E E' B B' M L R. rewrite !eval_apart by reflexivity.
  eapply alike_chain; [exact (alike_object x [] b b' _ X E E' B B')|]. intros ? <-. eapply alike_chain; [apply alike_depth, M|]. intros ? <-.
  assert (Lit : literal_value l SufNone = Some (VInt (KI 32) l)) by (unfold literal_value; rewrite (proj2 (Z.ltb_lt l _)) by lia; reflexivity).
  eapply alike_chain; [apply (alike_literal l SufNone _ Lit)|]. intros ? <-.
  eapply alike_chain with (Q := eq (VInt (KI 32) l)); [apply alike_ret; reflexivity|]. intros ? <-.
  assert (Gt : binary refuse BGt (VInt (KU 32) z) (VInt (KI 32) l) = ret (VBool true)).
  { unfold binary, arith. replace (both (KU 32) (KI 32)) with (Some (KU 32)) by reflexivity. cbv zeta.
    rewrite (unsigned_kept z), (unsigned_kept l) by lia. rewrite (proj2 (Z.ltb_lt l z)) by lia. reflexivity. }
  rewrite Gt. eapply alike_chain with (Q := eq (VBool true)); [apply alike_ret; reflexivity|]. intros ? <-. apply alike_ret. reflexivity.
Qed.
Lemma alike_true : forall us, alike (eq true) (truth call us (RVal (VBool true))) (truth call' us (RVal (VBool true))).
Proof. intros us s H. split; [reflexivity | exact (conj H eq_refl)]. Qed.
Lemma alike_or_last : forall a b, alike numeric (ev a) (ev' a) -> alike (eq (RVal (VBool true))) (ev b) (ev' b) ->
  alike (eq (RVal (VBool true))) (ev (EBin BLogOr a b)) (ev' (EBin BLogOr a b)).
Proof.
  intros a b A B. rewrite !eval_binary. eapply alike_chain; [exact A|]. intros r F. eapply alike_chain; [apply alike_truth, F|].
  intros [] _; [apply alike_ret; reflexivity|]. eapply alike_chain; [exact B|]. intros ? <-. eapply alike_chain; [apply alike_true|].
  intros ? <-. apply alike_ret. reflexivity.
Qed.

(* Calls. *)
Local Abbreviation stay e := (drops_self env e = false) (only parsing).
Lemma alike_function : forall (Q R : rv -> Prop) i e, drops_self env e = false -> drops_self env' e = false -> alike Q (ev e) (ev' e) ->
  (forall r, Q r -> alike R (call i [r]) (call' i [r])) -> alike R (ev (ECall (EFunction i) [e])) (ev' (ECall (EFunction i) [e])).
Proof.
  intros Q R i e D D' A K. rewrite !eval_function. cbn [filter roles_in]. rewrite D, D'. cbn [negb modes_for argument_units]. eapply alike_one; [exact A | exact K].
Qed.
Lemma alike_member_function : forall (Q R : rv -> Prop) c i a, alike Q (ev a) (ev' a) ->
  (forall r, Q r -> alike R (call i [r]) (call' i [r])) -> alike R (ev (ECall (EMethod a false c i) [])) (ev' (ECall (EMethod a false c i) [])).
Proof.
  intros Q R c i a A K. rewrite !eval_member_function. eapply alike_chain; [exact A|]. intros r F. cbn [filter roles_in modes_for argument_units]. unfold operands.
  cbn [interfere concerned in_turn]. apply alike_member_call, K, F.
Qed.
(* A lambda that is called with itself, an object and a number. *)
Lemma alike_itself : forall (R : rv -> Prop) f ts ts' g g' a b v, assoc f env = Some (BFun g) -> assoc f env' = Some (BFun g') ->
  drops_self env a = false -> drops_self env' a = false -> drops_self env b = false -> drops_self env' b = false ->
  moved_names a = [] -> moved_names b = [] -> alike firm (ev a) (ev' a) -> alike (eq (RVal v)) (ev b) (ev' b) ->
  (forall r, firm r -> alike R (g [r; RVal v]) (g' [r; RVal v])) ->
  alike R (ev (ECall (EId f ts) [EId f ts'; a; b])) (ev' (ECall (EId f ts) [EId f ts'; a; b])).
Proof.
  intros R f ts ts' g g' a b v E E' Da Da' Db Db' Ma Mb A B K. rewrite !eval_call, E, E'. unfold roles_in. rewrite Da, Da', Db, Db'.
  replace (drops_self env (EId f ts')) with true by (cbn [drops_self]; rewrite E; reflexivity).
  replace (drops_self env' (EId f ts')) with true by (cbn [drops_self]; rewrite E'; reflexivity).
  apply alike_two with (Q := firm) (Q' := eq (RVal v)); try reflexivity; try (cbn [spent operand_of]; rewrite ?Ma, ?Mb; reflexivity).
  - exact A.
  - exact B.
  - intros r q F <-. apply K, F.
Qed.
Lemma alike_measure : forall (Q : rv -> Prop) m k a, assoc m library_methods = Some k -> k = MSize \/ k = MEmpty ->
  member_of m ["find"; "erase"; "emplace"; "try_emplace"] = false -> alike Q (ev a) (ev' a) ->
  alike numeric (ev (ECall (EMember a m) [])) (ev' (ECall (EMember a m) [])).
Proof.
  intros Q m k a M K F A. rewrite !eval_method. eapply alike_chain; [exact A|]. intros r _. cbn [roles_in]. unfold operands.
  cbn [interfere concerned in_turn]. unfold library_method. rewrite F, M. unfold call_method.
  assert (G : alike numeric (v <- read r ; w <- observe k v ; ret (RVal w)) (v <- read r ; w <- observe k v ; ret (RVal w))).
  { eapply alike_chain; [apply alike_read|]. intros v _. eapply alike_chain; [apply alike_observe|]. intros w W. apply alike_ret. exact W. }
  destruct K as [-> | ->]; exact G.
Qed.
Lemma alike_alternative : forall t a, assoc t env = None -> assoc t env' = None ->
  assoc "std::get" env = None -> assoc "std::get" env' = None -> drops_self env a = false -> drops_self env' a = false ->
  alike firm (ev a) (ev' a) -> alike firm (ev (ECall (EId "std::get" [TyName t []]) [a])) (ev' (ECall (EId "std::get" [TyName t []]) [a])).
Proof.
  intros t a E E' G G' D D' A. rewrite !eval_call, G, G'. cbn -[type_arguments operands roles_in library_function].
  cbn [type_arguments]. rewrite E, E'. unfold roles_in. rewrite D, D'. eapply alike_one; [exact A|]. intros r F.
  cbn -[resolved]. destruct (resolved N sc (TyName t [])); [apply alike_get_alternative, F | apply alike_undefined].
Qed.
Lemma alike_asked : forall t a, assoc t env = None -> assoc t env' = None ->
  assoc "std::holds_alternative" env = None -> assoc "std::holds_alternative" env' = None -> drops_self env a = false -> drops_self env' a = false ->
  alike firm (ev a) (ev' a) ->
  alike numeric (ev (ECall (EId "std::holds_alternative" [TyName t []]) [a])) (ev' (ECall (EId "std::holds_alternative" [TyName t []]) [a])).
Proof.
  intros t a E E' G G' D D' A. rewrite !eval_call, G, G'. cbn -[type_arguments operands roles_in library_function].
  cbn [type_arguments]. rewrite E, E'. unfold roles_in. rewrite D, D'. eapply alike_one; [exact A|]. intros r F.
  cbn -[resolved]. destruct (resolved N sc (TyName t [])); [|apply alike_undefined].
  eapply alike_chain; [apply alike_holds|]. intros b _. apply alike_ret. exact I.
Qed.

(* Statements. The rest of the block is a continuation, as in the evaluator. *)
Variables (kind : result_kind) (current : option exception_kind).
Local Abbreviation run e s k := (exec_stmt N global layout refuse T call sc kind current e s k).
Local Abbreviation run' e s k := (exec_stmt N global layout refuse T call' sc kind current e s k).
Local Abbreviation inner e s := (run e s (fun _ => ret CNext)).
Local Abbreviation inner' e s := (run' e s (fun _ => ret CNext)).
Definition leaves (Q : rv -> Prop) (c : control) : Prop := match c with CReturn r => Q r | _ => True end.

Lemma alike_seq : forall (Q : control -> Prop) a b k k', alike Q (run env a (fun e => run e b k)) (run' env' a (fun e => run' e b k')) ->
  alike Q (run env (SSeq a b) k) (run' env' (SSeq a b) k').
Proof. intros Q a b k k' H. exact H. Qed.
Lemma alike_block : forall (Q : rv -> Prop) a k k', alike (leaves Q) (inner env a) (inner' env' a) -> alike (leaves Q) (k env) (k' env') ->
  alike (leaves Q) (run env (SBlock a) k) (run' env' (SBlock a) k').
Proof. intros Q a k k' A K. exact (alike_then P (leaves Q) _ _ _ _ A K). Qed.
Lemma alike_if : forall (Q : rv -> Prop) c s k k', alike numeric (ev c) (ev' c) -> alike (leaves Q) (inner env s) (inner' env' s) ->
  alike (leaves Q) (k env) (k' env') -> alike (leaves Q) (run env (SIf false SSkip (CExpr c) s SSkip) k) (run' env' (SIf false SSkip (CExpr c) s SSkip) k').
Proof.
  intros Q c s k k' C S K. rewrite !exec_if. apply alike_then; [|exact K]. cbn [exec_stmt test].
  eapply alike_chain; [exact C|]. intros r F. eapply alike_chain; [apply alike_truth, F|]. intros [] _; [exact S | apply alike_ret; exact I].
Qed.
(* A condition that is true and a block that returns: what follows is not run. *)
Definition gives (Q : rv -> Prop) (c : control) : Prop := match c with CReturn r => Q r | _ => False end.
Lemma alike_if_taken : forall (Q : rv -> Prop) c s k k', alike (eq (RVal (VBool true))) (ev c) (ev' c) ->
  alike (gives Q) (inner env s) (inner' env' s) ->
  alike (leaves Q) (run env (SIf false SSkip (CExpr c) s SSkip) k) (run' env' (SIf false SSkip (CExpr c) s SSkip) k').
Proof.
  intros Q c s k k' C S. rewrite !exec_if. cbn [exec_stmt test]. unfold then_. eapply alike_chain with (Q := gives Q).
  - eapply alike_chain; [exact C|]. intros ? <-. eapply alike_chain; [apply alike_true|]. intros ? <-. exact S.
  - intros [| | |r] G; try contradiction G. apply alike_ret. exact G.
Qed.
Lemma alike_return_given : forall l e k k', kind = ByValue (RInt l) -> (forall x ts, e <> EId x ts) -> alike numeric (ev e) (ev' e) ->
  alike (gives numeric) (run env (SReturn (Some e)) k) (run' env' (SReturn (Some e)) k').
Proof.
  intros l e k k' -> Ne A. rewrite !exec_return.
  replace (match e with EId _ _ => _ | _ => _ end) with (r <- ev e ; finish layout refuse (ByValue (RInt l)) r)
    by (destruct e; first [reflexivity | exfalso; exact (Ne _ _ eq_refl)]).
  replace (match e with EId _ _ => _ | _ => _ end) with (r <- ev' e ; finish layout refuse (ByValue (RInt l)) r)
    by (destruct e; first [reflexivity | exfalso; exact (Ne _ _ eq_refl)]).
  eapply alike_chain; [exact A|]. intros r F. unfold finish. eapply alike_chain; [apply alike_into_number, F|].
  intros v V. apply alike_ret. exact V.
Qed.
Lemma alike_return : forall l e k k', kind = ByValue (RInt l) -> (forall x ts, e <> EId x ts) -> alike numeric (ev e) (ev' e) ->
  alike (leaves numeric) (run env (SReturn (Some e)) k) (run' env' (SReturn (Some e)) k').
Proof.
  intros l e k k' K Ne A. eapply alike_weaken; [exact (alike_return_given l e k k' K Ne A)|]. intros [| | |r] G; first [contradiction G | exact G].
Qed.
Definition placed (r : rv) : Prop := match r with RLoc _ => True | _ => False end.
Lemma alike_return_place : forall e k k', kind = ByReference -> alike firm (ev e) (ev' e) ->
  alike (leaves placed) (run env (SReturn (Some e)) k) (run' env' (SReturn (Some e)) k').
Proof.
  intros e k k' -> A. rewrite !exec_return.
  replace (match e with EId _ _ => _ | _ => _ end) with (r <- ev e ; finish layout refuse ByReference r) by (destruct e; reflexivity).
  replace (match e with EId _ _ => _ | _ => _ end) with (r <- ev' e ; finish layout refuse ByReference r) by (destruct e; reflexivity).
  eapply alike_chain; [exact A|]. intros [v|p|p] F; [apply alike_undefined | apply alike_ret; exact I | contradiction F].
Qed.
Definition no_lambda (e : expr) : bool := match e with ELambda _ _ _ _ => false | _ => true end.
Lemma alike_declare_place : forall (Q : control -> Prop) t x e k k', no_lambda e = true -> is_reference t = true -> alike firm (ev e) (ev' e) ->
  (forall u p, alike Q (k ((x, BRef u p) :: env)) (k' ((x, BRef u p) :: env'))) ->
  alike Q (run env (SDecl t x (IEq e)) k) (run' env' (SDecl t x (IEq e)) k').
Proof.
  intros Q t x e k k' Nl R A K. rewrite !exec_declaration.
  replace (match e with ELambda _ _ _ _ => _ | _ => _ end) with (plain_declaration N global layout refuse T call sc env k t x (IEq e))
    by (destruct e; first [reflexivity | discriminate Nl]).
  replace (match e with ELambda _ _ _ _ => _ | _ => _ end) with (plain_declaration N global layout refuse T call' sc env' k' t x (IEq e))
    by (destruct e; first [reflexivity | discriminate Nl]).
  unfold plain_declaration. rewrite R. eapply alike_chain; [exact A|]. intros r F. unfold declare. rewrite R.
  destruct (resolved N sc t) as [u|]; [|apply alike_undefined]. apply alike_reference. intros p. apply K.
Qed.
Lemma alike_declare_value : forall (Q : control -> Prop) t u x e k k', no_lambda e = true -> is_reference t = false ->
  local_type N sc env t = Some u -> local_type N sc env' t = Some u -> destructor T u = None -> alike firm (ev e) (ev' e) ->
  (forall b b' a, place_of b = Some (at_cell a) -> place_of b' = Some (at_cell a) -> alike Q (k ((x, b) :: env)) (k' ((x, b') :: env'))) ->
  alike Q (run env (SDecl t x (IEq e)) k) (run' env' (SDecl t x (IEq e)) k').
Proof.
  intros Q t u x e k k' Nl R L L' D A K. rewrite !exec_declaration.
  replace (match e with ELambda _ _ _ _ => _ | _ => _ end) with (plain_declaration N global layout refuse T call sc env k t x (IEq e))
    by (destruct e; first [reflexivity | discriminate Nl]).
  replace (match e with ELambda _ _ _ _ => _ | _ => _ end) with (plain_declaration N global layout refuse T call' sc env' k' t x (IEq e))
    by (destruct e; first [reflexivity | discriminate Nl]).
  unfold plain_declaration. rewrite R, L, L'. cbn [init_value]. unfold with_object. rewrite D.
  eapply alike_chain with (Q := any); [eapply alike_chain; [exact A | intros r F; apply alike_into, F]|].
  intros v _. apply alike_cell. intros a. apply (K _ _ a); reflexivity.
Qed.
Lemma alike_range : forall (Q : rv -> Prop) t x e s k k', (forall A b (f : A), on_reversed e b f = f) -> is_reference t = true ->
  alike firm (ev e) (ev' e) -> (forall u p, alike (leaves Q) (inner ((x, BRef u p) :: env) s) (inner' ((x, BRef u p) :: env') s)) ->
  alike (leaves Q) (k env) (k' env') -> alike (leaves Q) (run env (SForRange t [x] e s) k) (run' env' (SForRange t [x] e s) k').
Proof.
  intros Q t x e s k k' Fw R A B K. rewrite !exec_range, !Fw. apply alike_then; [|exact K]. unfold forwards.
  assert (El : forall r, alike (leaves Q) (ps <- elements r ; for_each ps (element_body N global layout refuse T call sc env kind current t [x] s))
                                          (ps <- elements r ; for_each ps (element_body N global layout refuse T call' sc env' kind current t [x] s))).
  { intros r. eapply alike_chain; [apply alike_elements|]. intros ps _. apply alike_for_each; [exact I|]. intros p. unfold element_body, declare. rewrite R.
    destruct (resolved N sc t) as [u|]; [|apply alike_undefined]. apply alike_reference. intros q. apply B. }
  eapply alike_chain; [exact A|]. intros [v|p|p] F; [| apply El | contradiction F].
  destruct v; first [apply El | apply alike_cell; intros a; apply El].
Qed.
End Texts.

(* Functions: one of a file with one parameter, a reference, and a member
   function without parameters. *)
Section Functions.
Variables (N : names) (global : string -> option value) (layout : sym -> option (list (sym * rty * option value))) (T : tables).
Variables call call' : positive -> list rv -> exec rv.
Local Abbreviation body f kind e s := (fun c => exec_stmt N global layout refuse T c (scope_of f) kind None e s (fun _ => ret CNext)).
Local Open Scope string_scope.

Definition kind_valued (kind : result_kind) : bool := match kind with ByValue RUnit => false | _ => true end.
Lemma alike_returned : forall (Q : rv -> Prop) kind m m', kind_valued kind = true -> alike (leaves Q) m m' ->
  alike Q (c <- m ; returned kind c) (c <- m' ; returned kind c).
Proof.
  intros Q kind m m' V M. eapply alike_chain; [exact M|].
  intros [| | |r] c; [| | |apply alike_ret; exact c]; destruct kind as [[]|]; first [discriminate V | apply alike_undefined].
Qed.
Lemma alike_called : forall (Q : rv -> Prop) f kind t x s, fn_class f = "" -> fn_noexcept f = false -> fn_defaults f = [None] ->
  fn_params f = [Param t x] -> is_reference t = true -> fn_body f = Some s -> kind_of N (scope_of f) (fn_return f) = Some kind ->
  kind_valued kind = true -> (forall u p, alike (leaves Q) (body f kind [(x, BRef u p)] s call) (body f kind [(x, BRef u p)] s call')) ->
  forall r, alike Q (run_function N global layout refuse T call f [r]) (run_function N global layout refuse T call' f [r]).
Proof.
  intros Q f kind t x s C Ne D Pa R B K V H r. unfold run_function. rewrite B, K, C, Ne. cbn [String.eqb orb]. unfold complete. rewrite D, Pa.
  cbn [bind_params par_type par_name]. unfold declare. rewrite R. destruct (resolved N (scope_of f) t) as [u|]; [|apply alike_undefined].
  apply alike_reference. intros q. apply alike_returned; [exact V | apply H].
Qed.
Lemma alike_member_called : forall (Q : rv -> Prop) f kind s, String.eqb (fn_class f) "" = false -> fn_static f = false ->
  String.eqb (fn_name f) (fn_class f ++ "::constructor") = false -> fn_defaults f = [] -> fn_params f = [] -> fn_body f = Some s ->
  kind_of N (scope_of f) (fn_return f) = Some kind -> kind_valued kind = true ->
  (forall p, alike (leaves Q) (body f kind [("this", BRef RAny p)] s call) (body f kind [("this", BRef RAny p)] s call')) ->
  forall r, alike Q (run_function N global layout refuse T call f [r]) (run_function N global layout refuse T call' f [r]).
Proof.
  intros Q f kind s C St Ct D Pa B K V H r. unfold run_function. rewrite B, K, C, St, Ct. cbn [orb]. unfold complete. rewrite D, Pa.
  cbn [bind_params]. assert (G := fun p => alike_returned Q kind _ _ V (H p)).
  assert (Go : forall m m', (forall p, alike Q (m p) (m' p)) -> alike Q (located r m) (located r m')).
  { intros m m' M. destruct r; cbn [located]; [apply alike_cell; intros a|..]; apply M. }
  destruct (fn_noexcept f); [apply alike_quiet|]; apply Go; exact G.
Qed.
End Functions.
End Operations.

(* ------------------------------------------------------------------------ *)
(* The lambda that is given to itself: its parameters are an object, by
   reference, and the depth.                                                 *)

Section Turns.
Variables (N : names) (global : string -> option value) (layout : sym -> option (list (sym * rty * option value))) (T : tables).
Variables call call' : positive -> list rv -> exec rv.
Variable sc : scope.

(* The number that an argument gives an unsigned parameter. *)
Definition counts_as (d : value) (z : Z) : Prop := match d with VInt _ y => convert (KU 32) y = z | _ => False end.
Lemma alike_closure : forall P (Q : rv -> Prop) l t x u y body env env' r d z, is_reference t = true -> is_reference u = false ->
  resolved N sc u = Some (RInt (KU 32)) -> kind_valued (ByValue (RInt l)) = true -> counts_as d z ->
  (forall a v p, alike ((a, z) :: P) (leaves Q)
    (exec_stmt N global layout refuse T call sc (ByValue (RInt l)) None ((y, BObj (RInt (KU 32)) (at_cell a)) :: (x, BRef v p) :: env) body (fun _ => ret CNext))
    (exec_stmt N global layout refuse T call' sc (ByValue (RInt l)) None ((y, BObj (RInt (KU 32)) (at_cell a)) :: (x, BRef v p) :: env') body (fun _ => ret CNext))) ->
  alike P Q (closure N global layout refuse T call sc (ByValue (RInt l)) [Param t x; Param u y] body env [r; RVal d])
            (closure N global layout refuse T call' sc (ByValue (RInt l)) [Param t x; Param u y] body env' [r; RVal d]).
Proof.
  intros P Q l t x u y body env env' r d z Rt Ru U V D B. unfold closure. cbn [bind_params par_type par_name]. unfold declare. rewrite Rt, Ru, U.
  destruct (resolved N sc t) as [w|]; [|apply alike_undefined]. apply alike_reference. intros p. cbv zeta beta iota.
  destruct d as [k n| | | | | | | | | | | | | | | | | | | |]; try contradiction D. cbn [counts_as] in D.
  eapply alike_chain with (Q := eq (VInt (KU 32) z)).
  { intros s H. rewrite into_number, D. split; [reflexivity | exact (conj H eq_refl)]. }
  intros ? <-. apply alike_cell_kept. intros a. apply alike_returned; [exact V | apply B].
Qed.

(* Where each turn needs the next one only as long as its depth is below a
   last one, two numbers of unrollings do the same if they are equal or both
   more than the turns that are left. *)
Lemma alike_unrolled : forall (F F' : (list rv -> exec rv) -> list rv -> exec rv) (Q : rv -> Prop) last, (0 <= last < 2 ^ 32)%Z ->
  (forall g g' P r d z, firm r -> counts_as d z -> (0 <= z <= last)%Z ->
    ((z < last)%Z -> forall P' r', firm r' ->
      alike P' Q (g [r'; RVal (VInt (KU 32) (z + 1))]) (g' [r'; RVal (VInt (KU 32) (z + 1))])) ->
    alike P Q (F g [r; RVal d]) (F' g' [r; RVal d])) ->
  forall n m z P r d, firm r -> counts_as d z -> (0 <= z <= last)%Z -> n = m \/ (last < Z.of_nat n + z /\ last < Z.of_nat m + z)%Z ->
  alike P Q (unrolled n F [r; RVal d]) (unrolled m F' [r; RVal d]).
Proof.
  intros F F' Q last L Turn. induction n as [|n IH]; intros m z P r d Fr D Z E.
  - destruct E as [<-|[E _]]; [apply alike_diverge | cbn in E; lia].
  - destruct m as [|m]; [destruct E as [E|[_ E]]; [discriminate E | cbn in E; lia]|].
    cbn [unrolled]. apply (Turn _ _ P r d z Fr D Z). intros Lt P' r' Fr'.
    apply (IH m (z + 1)%Z); [exact Fr' | apply unsigned_kept; lia | lia | destruct E as [E|E]; [left; congruence | right; lia]].
Qed.
(* The evaluator unrolls it as often as its depth. *)
Lemma alike_recursive : forall P (Q : rv -> Prop) F args m, alike P Q (unrolled near F args) m -> alike P Q (recursive F args) m.
Proof. intros P Q F args m H. exact H. Qed.
End Turns.
End Alike.

(* A function whose body declares an object, then a lambda that is given to
   itself, and then returns: its run where `times` says what the lambda is. For
   the evaluator that is recursive. *)
Definition run_given (N : names) (global : string -> option value) (layout : sym -> option (list (sym * rty * option value)))
    (T : tables) (refuse : platform) (times : ((list rv -> exec rv) -> list rv -> exec rv) -> list rv -> exec rv)
    (call : positive -> list rv -> exec rv) (f : func) (args : list rv) : exec rv :=
  let sc := scope_of f in
  match fn_body f, kind_of N sc (fn_return f) with
  | Some (SBlock (SSeq first (SSeq (SDecl _ x (IEq (ELambda _ (_ :: ps) r body))) last))), Some kind =>
      match result_of N sc r with
      | Some rk => complete N global layout refuse T call sc f args (fun args =>
          bind_params N layout refuse sc (fn_params f) args [] (fun env =>
            c <- then_ (exec_stmt N global layout refuse T call sc kind None env first (fun env =>
                exec_stmt N global layout refuse T call sc kind None
                  ((x, BFun (times (fun self => closure N global layout refuse T call sc rk ps body (("self"%string, BFun self) :: env)))) :: env)
                  last (fun _ => ret CNext))) (ret CNext) ;
            returned kind c))
      | None => undefined
      end
  | _, _ => undefined
  end.
