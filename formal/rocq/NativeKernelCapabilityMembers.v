(* The special members and the accessors of Context and Acceptance, run from
   their source in kernel/include/cppl/kernel/context.hpp and check.hpp: what
   each leaves in the two objects on every ending, and that none of them makes
   a claim that no object made before. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeCxxOrder NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelInterface NativeKernelContext NativeKernelDefinitions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation acceptance_member name nth :=
  ltac:(function_number "kernel/include/cppl/kernel/check.hpp" name nth) (only parsing).

(* ------------------------------------------------------------------------ *)
(* Endings and stores.                                                        *)

(* Every ending of m started in s: there is one, and each one is a return
   that Q describes or an exception that E describes. *)
Definition every_ending {A} (m : exec A) (s : state) (Q : state -> A -> Prop) (E : state -> exception_kind -> Prop) : Prop :=
  (exists o, ends m s o) /\
  forall o, ends m s o -> match o with Returned t a => Q t a | Raised t e => E t e | Undefined | Terminated => False end.
Lemma wp_every_ending : forall A (m : exec A) Q E s, wp m Q E s -> every_ending m s Q E.
Proof.
  intros A m Q E s [o [R H]]. split; [exists o; exact R|]. intros o' R'. rewrite (ends_unique _ _ _ _ _ R' R). exact H.
Qed.

Lemma lookup_update_cases : forall a c b M k,
  lookup b (update a c M) = Some k -> (b = a /\ k = c) \/ lookup b M = Some k.
Proof.
  intros a c b M k. induction M as [|[x e] M IH]; intros H; [discriminate H|]. cbn [update] in H.
  destruct (Nat.eqb_spec a x) as [->|N].
  - cbn [lookup] in *. destruct (Nat.eqb_spec b x) as [->|]; [left; split; [reflexivity | congruence] | right; exact H].
  - cbn [lookup] in *. destruct (Nat.eqb_spec b x); [right; exact H | exact (IH H)].
Qed.

Ltac distinct_places :=
  exfalso; match goal with D : same_place _ _ = true, N : ?a <> ?b |- _ =>
    unfold same_place in D; cbn [root path at_cell] in D; apply andb_prop in D as [D _]; apply Nat.eqb_eq in D; contradiction end.
Ltac same_places :=
  exfalso; match goal with D : same_place _ _ = false |- _ =>
    unfold same_place in D; cbn [root path at_cell] in D; rewrite Nat.eqb_refl in D; cbn in D; discriminate end.
(* The equalities and bounds of a frame that is left as it was. *)
Ltac frame_done := repeat match goal with |- _ /\ _ => split end; try reflexivity; try assumption; try (cbn [next]; lia).
(* Two writes to the same cell are one; writes to two cells commute. *)
Ltac merge_writes a b := repeat first [rewrite update_update | rewrite (update_commutes a b) by assumption].

(* ------------------------------------------------------------------------ *)
(* Context.                                                                   *)

(* A cell below the counter is not the cell that a declaration made after it. *)
Ltac fresh_place :=
  exfalso; match goal with D : same_place _ _ = true |- _ =>
    unfold same_place in D; cbn [root path at_cell] in D; apply andb_prop in D as [D _]; apply Nat.eqb_eq in D; lia end.

(* Copy assignment from another context: the copy goes to a temporary first,
   so a failure to get storage leaves the whole store as it was. The
   temporary is then moved from by the move assignment the class writes,
   which is run from its source: `*this = std::move(replacement)` is a call
   of it, and it leaves the temporary empty until the block ends. *)
Lemma copy_assign_other : forall refuse a b ga gb ds r ds' r' M n,
  lookup a M = Some (Cell ga (enc_context ds r)) -> lookup b M = Some (Cell gb (enc_context ds' r')) -> a <> b ->
  below n M -> context_fits ds' ->
  wp (kernel refuse (header "Context::operator=" 0) [RLoc (at_cell a); RLoc (at_cell b)])
    (fun s res => res = RLoc (at_cell a) /\ n <= next s /\ exists g, memory s = update a (Cell g (enc_context ds' r')) M)
    (fun s e => only_allocation e /\ memory s = M /\ n <= next s) (State M n).
Proof.
  intros refuse a b ga gb ds r ds' r' M n La Lb Nab B Hds. pose proof (B _ _ La) as Ha. pose proof (B _ _ Lb) as Hb.
  enter. crun.
  all: try distinct_places.
  all: try (enter; crun).
  all: try (enter; crun).
  all: try fresh_place.
  all: try (split; [cbn [next]; lia | cbn [memory]; rewrite ?update_update; eexists; reflexivity]).
  all: split; [assumption | split; [reflexivity | cbn [next]; lia]].
Qed.

(* Move assignment from another context: the target gets both members and
   the source is left empty. It is noexcept: it neither throws nor ends the
   program. *)
Lemma move_assign_other : forall refuse a b ga gb ds r ds' r' M n,
  lookup a M = Some (Cell ga (enc_context ds r)) -> lookup b M = Some (Cell gb (enc_context ds' r')) -> a <> b ->
  below n M ->
  wp (kernel refuse (header "Context::operator=" 1) [RLoc (at_cell a); RMove (at_cell b)])
    (fun s res => res = RLoc (at_cell a) /\ n <= next s /\
       exists g g', memory s = update b (Cell g' (enc_context [] None)) (update a (Cell g (enc_context ds' r')) M))
    (fun _ _ => False) (State M n).
Proof.
  intros refuse a b ga gb ds r ds' r' M n La Lb Nab B. pose proof (B _ _ La) as Ha. pose proof (B _ _ Lb) as Hb.
  enter. crun.
  all: try distinct_places.
  all: split; [cbn [next]; lia | cbn [memory]; merge_writes a b; do 2 eexists; reflexivity].
Qed.

(* The move constructor: the new context has both members of the source,
   which is left empty. *)
Lemma move_construct : forall refuse b gb ds' r' M n,
  lookup b M = Some (Cell gb (enc_context ds' r')) -> below n M ->
  wp (kernel refuse (header "Context::constructor" 0) [RMove (at_cell b)])
    (fun s res => res = RVal (enc_context ds' r') /\ n <= next s /\
       exists g', memory s = update b (Cell g' (enc_context [] None)) M)
    (fun _ _ => False) (State M n).
Proof.
  intros refuse b gb ds' r' M n Lb B. pose proof (B _ _ Lb) as Hb.
  enter. crun.
  split; [reflexivity | split; [lia | eexists; reflexivity]].
Qed.

(* The defaulted copy constructor. *)
Lemma copy_construct : forall refuse b gb ds' r' M n,
  lookup b M = Some (Cell gb (enc_context ds' r')) -> below n M -> context_fits ds' ->
  wp (kernel refuse (header "Context::defaulted constructor" 0) [RLoc (at_cell b)])
    (fun s res => res = RVal (enc_context ds' r') /\ memory s = M /\ n <= next s)
    (fun s e => only_allocation e /\ memory s = M /\ n <= next s) (State M n).
Proof.
  intros refuse b gb ds' r' M n Lb B Hds. pose proof (B _ _ Lb) as Hb.
  enter. crun.
  all: try (split; [reflexivity | cbn [next]; lia]).
  all: split; [assumption | split; [reflexivity | cbn [next]; lia]].
Qed.

(* ------------------------------------------------------------------------ *)
(* Acceptance.                                                                *)

Definition acceptance_object (p : value) (r : option nat) (v : bool) : value :=
  VObj C_Acceptance [(F_proposition_, p); (F_revision, VShared r); (F_valid, VBool v)].
(* What a moved-from Acceptance holds: Falsity, no revision, not valid. *)
Definition emptied : value := acceptance_object (enc_of_prop PFalse) None false.
(* The member proposition_ holds an object of its declared type. *)
Definition proposition_object (x : value) : Prop := exists fs, x = VObj C_Proposition fs.

Lemma encoded_proposition_object : forall X, proposition_object (enc_prop X).
Proof. intros X. eexists. reflexivity. Qed.
(* The proposition of a valid Acceptance, the encoding of a fitting P, copies. *)
Lemma accepted_proposition_copies : forall P, prop_fits P -> copying (enc_of_prop P) = CopyOk.
Proof. intros P H. apply prop_copies, prop_fits_iff, H. Qed.
(* What a moved-from Acceptance holds is again a Proposition object, and it
   copies: copying from a moved-from Acceptance is defined. *)
Lemma emptied_proposition : proposition_object (enc_of_prop PFalse) /\ copying (enc_of_prop PFalse) = CopyOk.
Proof. split; [eexists; reflexivity | reflexivity]. Qed.

(* Copy assignment from another Acceptance: the proposition is copied into a
   temporary first, and nothing after the copy throws, so a failure to get
   storage leaves the whole store as it was, and a return leaves the target
   with exactly the three members of the source. *)
Lemma acceptance_copy_assign_other : forall refuse a b ga gb p r v p' r' v' M n,
  lookup a M = Some (Cell ga (acceptance_object p r v)) -> lookup b M = Some (Cell gb (acceptance_object p' r' v')) ->
  a <> b -> below n M -> proposition_object p -> proposition_object p' -> copying p' = CopyOk ->
  wp (kernel refuse (acceptance_member "Acceptance::operator=" 0) [RLoc (at_cell a); RLoc (at_cell b)])
    (fun s res => res = RLoc (at_cell a) /\ n <= next s /\ exists g, memory s = update a (Cell g (acceptance_object p' r' v')) M)
    (fun s e => only_allocation e /\ memory s = M /\ n <= next s) (State M n).
Proof.
  intros refuse a b ga gb p r v p' r' v' M n La Lb Nab B [fp ->] [fp' ->] C.
  pose proof (B _ _ La) as Ha. pose proof (B _ _ Lb) as Hb. unfold acceptance_object in *.
  enter. crun.
  all: try distinct_places.
  all: try (split; [cbn [next]; lia | eexists; reflexivity]).
  all: split; [assumption | split; [reflexivity | cbn [next]; lia]].
Qed.

(* Move assignment from another Acceptance: the target gets the three members
   of the source and the source is emptied. *)
Lemma acceptance_move_assign_other : forall refuse a b ga gb p r v p' r' v' M n,
  lookup a M = Some (Cell ga (acceptance_object p r v)) -> lookup b M = Some (Cell gb (acceptance_object p' r' v')) ->
  a <> b -> below n M -> proposition_object p -> proposition_object p' ->
  wp (kernel refuse (acceptance_member "Acceptance::operator=" 1) [RLoc (at_cell a); RMove (at_cell b)])
    (fun s res => res = RLoc (at_cell a) /\ n <= next s /\
      exists g g', memory s = update b (Cell g' emptied) (update a (Cell g (acceptance_object p' r' v')) M))
    (fun _ _ => False) (State M n).
Proof.
  intros refuse a b ga gb p r v p' r' v' M n La Lb Nab B [fp ->] [fp' ->].
  pose proof (B _ _ La) as Ha. pose proof (B _ _ Lb) as Hb. unfold emptied, acceptance_object in *.
  enter. crun.
  all: try distinct_places.
  all: try (match goal with |- wp (kernel _ _ [RLoc _]) _ _ _ => enter; crun end).
  all: split; [cbn [next]; lia | cbn [memory]; merge_writes a b; do 2 eexists; reflexivity].
Qed.

(* The move constructor: the new Acceptance has the three members of the
   source, which is emptied. *)
Lemma acceptance_move_construct : forall refuse b gb p' r' v' M n,
  lookup b M = Some (Cell gb (acceptance_object p' r' v')) -> below n M -> proposition_object p' ->
  wp (kernel refuse (acceptance_member "Acceptance::constructor" 0) [RMove (at_cell b)])
    (fun s res => res = RVal (acceptance_object p' r' v') /\ n <= next s /\
      exists g', memory s = update b (Cell g' emptied) M)
    (fun _ _ => False) (State M n).
Proof.
  intros refuse b gb p' r' v' M n Lb B [fp' ->]. pose proof (B _ _ Lb) as Hb. unfold emptied, acceptance_object in *.
  enter. crun.
  all: try (match goal with |- wp (kernel _ _ [RLoc _]) _ _ _ => enter; crun end).
  split; [reflexivity | split; [lia | eexists; reflexivity]].
Qed.

(* The defaulted copy constructor copies all three members. *)
Lemma acceptance_copy_construct : forall refuse b gb p' r' v' M n,
  lookup b M = Some (Cell gb (acceptance_object p' r' v')) -> below n M -> proposition_object p' -> copying p' = CopyOk ->
  wp (kernel refuse (acceptance_member "Acceptance::defaulted constructor" 0) [RLoc (at_cell b)])
    (fun s res => res = RVal (acceptance_object p' r' v') /\ memory s = M /\ n <= next s)
    (fun s e => only_allocation e /\ memory s = M /\ n <= next s) (State M n).
Proof.
  intros refuse b gb p' r' v' M n Lb B [fp' ->] C. pose proof (B _ _ Lb) as Hb. unfold acceptance_object in *.
  enter. crun.
  all: try (split; [reflexivity | cbn [next]; lia]).
  all: split; [assumption | split; [reflexivity | cbn [next]; lia]].
Qed.

(* Assigning an Acceptance to itself leaves it as it is. *)
Lemma acceptance_copy_assign_self : forall refuse a ga p r v M n,
  lookup a M = Some (Cell ga (acceptance_object p r v)) -> below n M ->
  wp (kernel refuse (acceptance_member "Acceptance::operator=" 0) [RLoc (at_cell a); RLoc (at_cell a)])
    (fun s res => res = RLoc (at_cell a) /\ memory s = M /\ n <= next s) (fun _ _ => False) (State M n).
Proof.
  intros refuse a ga p r v M n La B. pose proof (B _ _ La) as Ha. unfold acceptance_object in *.
  enter. crun.
  all: try same_places.
  all: try same_places.
  all: split; [reflexivity | cbn [next]; lia].
Qed.
Lemma acceptance_move_assign_self : forall refuse a ga p r v M n,
  lookup a M = Some (Cell ga (acceptance_object p r v)) -> below n M ->
  wp (kernel refuse (acceptance_member "Acceptance::operator=" 1) [RLoc (at_cell a); RMove (at_cell a)])
    (fun s res => res = RLoc (at_cell a) /\ memory s = M /\ n <= next s) (fun _ _ => False) (State M n).
Proof.
  intros refuse a ga p r v M n La B. pose proof (B _ _ La) as Ha. unfold acceptance_object in *.
  enter. crun.
  all: try same_places.
  all: try same_places.
  all: split; [reflexivity | cbn [next]; lia].
Qed.

(* has_proposition() is valid_. *)
Lemma has_proposition_spec : forall refuse a ga p r v M n,
  lookup a M = Some (Cell ga (acceptance_object p r v)) -> below n M ->
  wp (kernel refuse (acceptance_member "Acceptance::has_proposition" 0) [RLoc (at_cell a)])
    (fun s res => res = RVal (VBool v) /\ memory s = M /\ n <= next s) (fun _ _ => False) (State M n).
Proof.
  intros refuse a ga p r v M n La B. pose proof (B _ _ La) as Ha. unfold acceptance_object in *.
  enter. crun.
  frame_done.
Qed.

(* The same revision token, or both null. *)
Definition same_revision (x y : option nat) : bool :=
  match x, y with Some i, Some j => Nat.eqb i j | None, None => true | _, _ => false end.
Lemma same_revision_iff : forall x y, same_revision x y = true <-> x = y.
Proof.
  intros [i|] [j|]; cbn; split; intros H; try discriminate; try reflexivity.
  - apply Nat.eqb_eq in H. subst. reflexivity.
  - injection H as ->. apply Nat.eqb_refl.
Qed.

(* matches_context(context) is valid_ and the revision of the context. *)
Lemma matches_at : forall refuse a p r v c ctx rc M n,
  fetch M a = Some (acceptance_object p r v) ->
  fetch M c = Some (VObj C_Context ctx) ->
  step_get (PField F_revision) (VObj C_Context ctx) = Some (VShared rc) -> below n M ->
  wp (kernel refuse (acceptance_member "Acceptance::matches_context" 0) [RLoc a; RLoc c])
    (fun s res => res = RVal (VBool (v && same_revision r rc)) /\ memory s = M /\ n <= next s) (fun _ _ => False) (State M n).
Proof.
  intros refuse a p r v c ctx rc M n La Lc Revision B.
  pose proof (fetch_root _ _ _ _ La B) as Ha. pose proof (fetch_root _ _ _ _ Lc B) as Hc.
  unfold acceptance_object in *.
  enter. crun.
  all: try (eapply wp_load; [exact (fetch_member _ _ _ _ _ Lc Revision)|reflexivity|cbv beta iota; crun]).
  all: try (eapply (wp_equal_values _ _ _ (same_revision r rc)); [reflexivity | reflexivity | ]; repeat (match goal with H : forall t x, _ -> ?K t x |- ?K _ _ => apply H end; crun)).
  all: try subst v; frame_done.
Qed.

Lemma matches_context_spec : forall refuse a ga p r v c gc ds rc M n,
  lookup a M = Some (Cell ga (acceptance_object p r v)) -> lookup c M = Some (Cell gc (enc_context ds rc)) -> below n M ->
  wp (kernel refuse (acceptance_member "Acceptance::matches_context" 0) [RLoc (at_cell a); RLoc (at_cell c)])
    (fun s res => res = RVal (VBool (v && same_revision r rc)) /\ memory s = M /\ n <= next s) (fun _ _ => False) (State M n).
Proof.
  intros refuse a ga p r v c gc ds rc M n La Lc B.
  exact (matches_at refuse _ _ _ _ _ _ rc _ _ (fetch_cell _ _ _ _ La) (fetch_cell _ _ _ _ Lc) eq_refl B).
Qed.

(* proposition() is the member proposition_ when valid_ is set, and throws
   InvalidAcceptanceAccess otherwise; it never reads a moved-from member. *)
Lemma proposition_at : forall refuse a p r v M n,
  fetch M a = Some (acceptance_object p r v) -> below n M -> proposition_object p ->
  wp (kernel refuse (acceptance_member "Acceptance::proposition" 0) [RLoc a])
    (fun s res => v = true /\ res = RLoc (member a F_proposition_) /\ fetch M (member a F_proposition_) = Some p /\
       memory s = M /\ n <= next s)
    (fun s e => v = false /\ e = exception_named "InvalidAcceptanceAccess" /\ memory s = M /\ n <= next s) (State M n).
Proof.
  intros refuse a p r v M n La B [fp ->]. pose proof (fetch_root _ _ _ _ La B) as Ha. unfold acceptance_object in *.
  enter. crun.
  all: frame_done; fetch_tac.
Qed.

Lemma proposition_spec : forall refuse a ga p r v M n,
  lookup a M = Some (Cell ga (acceptance_object p r v)) -> below n M -> proposition_object p ->
  wp (kernel refuse (acceptance_member "Acceptance::proposition" 0) [RLoc (at_cell a)])
    (fun s res => v = true /\ res = RLoc (member (at_cell a) F_proposition_) /\ fetch M (member (at_cell a) F_proposition_) = Some p /\
       memory s = M /\ n <= next s)
    (fun s e => v = false /\ e = exception_named "InvalidAcceptanceAccess" /\ memory s = M /\ n <= next s) (State M n).
Proof.
  intros refuse a ga p r v M n La B Pr.
  exact (proposition_at refuse _ _ _ _ _ _ (fetch_cell _ _ _ _ La) B Pr).
Qed.

(* ------------------------------------------------------------------------ *)
(* No member makes a new claim.                                              *)

(* Each cell of N is as in M or holds an object P allows. *)
Definition kept_by (P : value -> Prop) (M N : heap) : Prop :=
  forall c k, lookup c N = Some k -> lookup c M = Some k \/ P (contents k).
(* On every ending of m, started in M, each cell is as it was or holds an
   object P allows, and so does a returned object. *)
Definition ends_kept (P : value -> Prop) (M : heap) (m : exec rv) (s : state) : Prop :=
  every_ending m s (fun t res => kept_by P M (memory t) /\ forall x, res = RVal x -> P x) (fun t _ => kept_by P M (memory t)).

Lemma kept_same : forall P M, kept_by P M M.
Proof. intros P M c k H. left. exact H. Qed.
Lemma kept_update : forall (P : value -> Prop) M N a g x, kept_by P M N -> P x -> kept_by P M (update a (Cell g x) N).
Proof.
  intros P M N a g x K X c k H. apply lookup_update_cases in H as [[-> ->] | H]; [right; exact X | exact (K _ _ H)].
Qed.

Ltac kept_tac allowed :=
  let t := fresh "t" in let x := fresh "x" in let H := fresh "H" in
  intros t x H; cbv beta in H;
  repeat match goal with H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H end;
  try contradiction;
  match goal with E : memory t = _ |- _ => rewrite E end;
  try subst x;
  repeat match goal with |- _ /\ _ => split end;
  repeat first [apply kept_same | apply kept_update | solve [allowed]];
  try (let y := fresh "y" in let Y := fresh "Y" in intros y Y; first [discriminate Y | injection Y as <-; allowed]).

Ltac ending L allowed :=
  apply wp_every_ending; eapply wp_mono; [apply L; assumption | kept_tac allowed | kept_tac allowed].

(* What an Acceptance claims: its proposition and revision when it is valid. *)
Definition claim (x : value) : option (value * option nat) :=
  match x with
  | VObj c [(f, p); (g, VShared r); (h, VInt KBool z)] =>
      if Pos.eqb c C_Acceptance && Pos.eqb f F_proposition_ && Pos.eqb g F_revision && Pos.eqb h F_valid && Z.eqb z 1
      then Some (p, r) else None
  | _ => None
  end.
Lemma claim_acceptance : forall p r v, claim (acceptance_object p r v) = if v then Some (p, r) else None.
Proof. intros p r [|]; reflexivity. Qed.

(* x claims nothing, or what one of the objects olds claimed. *)
Definition no_new_claim (olds : list value) (x : value) : Prop :=
  claim x = None \/ exists y, In y olds /\ claim x = claim y.
Ltac no_new_claim_tac :=
  idtac; lazymatch goal with |- no_new_claim _ ?x => first [left; reflexivity | right; exists x; split; [cbn [In]; auto | reflexivity]] end.

(* Each of the six operations on two Acceptance objects in the cells a and
   b, on every ending, leaves each cell as it was or holding an object that
   claims nothing or what a or b claimed, and so does the object a
   constructor returns. *)
Theorem members_make_no_claim : forall refuse a b ga gb p r v p' r' v' M n,
  lookup a M = Some (Cell ga (acceptance_object p r v)) -> lookup b M = Some (Cell gb (acceptance_object p' r' v')) ->
  a <> b -> below n M -> proposition_object p -> proposition_object p' -> copying p' = CopyOk ->
  let fresh := no_new_claim [acceptance_object p r v; acceptance_object p' r' v'] in
  ends_kept fresh M (kernel refuse (acceptance_member "Acceptance::operator=" 0) [RLoc (at_cell a); RLoc (at_cell b)]) (State M n) /\
  ends_kept fresh M (kernel refuse (acceptance_member "Acceptance::operator=" 1) [RLoc (at_cell a); RMove (at_cell b)]) (State M n) /\
  ends_kept fresh M (kernel refuse (acceptance_member "Acceptance::operator=" 0) [RLoc (at_cell a); RLoc (at_cell a)]) (State M n) /\
  ends_kept fresh M (kernel refuse (acceptance_member "Acceptance::operator=" 1) [RLoc (at_cell a); RMove (at_cell a)]) (State M n) /\
  ends_kept fresh M (kernel refuse (acceptance_member "Acceptance::constructor" 0) [RMove (at_cell b)]) (State M n) /\
  ends_kept fresh M (kernel refuse (acceptance_member "Acceptance::defaulted constructor" 0) [RLoc (at_cell b)]) (State M n).
Proof.
  intros refuse a b ga gb p r v p' r' v' M n La Lb Nab B Pp Pp' C fresh. subst fresh.
  split; [|split; [|split; [|split; [|split]]]].
  - ending (acceptance_copy_assign_other refuse a b ga gb p r v p' r' v' M n) no_new_claim_tac.
  - ending (acceptance_move_assign_other refuse a b ga gb p r v p' r' v' M n) no_new_claim_tac.
  - ending (acceptance_copy_assign_self refuse a ga p r v M n) no_new_claim_tac.
  - ending (acceptance_move_assign_self refuse a ga p r v M n) no_new_claim_tac.
  - ending (acceptance_move_construct refuse b gb p' r' v' M n) no_new_claim_tac.
  - ending (acceptance_copy_construct refuse b gb p' r' v' M n) no_new_claim_tac.
Qed.

(* x is a context with the members one of olds had, or with no definitions
   and no revision. *)
Definition context_kept (olds : list (list definition * option nat)) (x : value) : Prop :=
  exists ds r, In (ds, r) (([], None) :: olds) /\ x = enc_context ds r.
Ltac context_kept_tac :=
  idtac; lazymatch goal with |- context_kept _ (enc_context ?d ?q) => exists d, q; split; [cbn [In]; auto | reflexivity] end.

(* The same for the six operations on two Context objects. *)
Theorem context_members_make_no_claim : forall refuse a b ga gb ds r ds' r' M n,
  lookup a M = Some (Cell ga (enc_context ds r)) -> lookup b M = Some (Cell gb (enc_context ds' r')) -> a <> b ->
  below n M -> context_fits ds' ->
  let fresh := context_kept [(ds, r); (ds', r')] in
  ends_kept fresh M (kernel refuse (header "Context::operator=" 0) [RLoc (at_cell a); RLoc (at_cell b)]) (State M n) /\
  ends_kept fresh M (kernel refuse (header "Context::operator=" 1) [RLoc (at_cell a); RMove (at_cell b)]) (State M n) /\
  ends_kept fresh M (kernel refuse (header "Context::operator=" 0) [RLoc (at_cell a); RLoc (at_cell a)]) (State M n) /\
  ends_kept fresh M (kernel refuse (header "Context::operator=" 1) [RLoc (at_cell a); RMove (at_cell a)]) (State M n) /\
  ends_kept fresh M (kernel refuse (header "Context::constructor" 0) [RMove (at_cell b)]) (State M n) /\
  ends_kept fresh M (kernel refuse (header "Context::defaulted constructor" 0) [RLoc (at_cell b)]) (State M n).
Proof.
  intros refuse a b ga gb ds r ds' r' M n La Lb Nab B Hds fresh. subst fresh.
  split; [|split; [|split; [|split; [|split]]]].
  - ending (copy_assign_other refuse a b ga gb ds r ds' r' M n) context_kept_tac.
  - ending (move_assign_other refuse a b ga gb ds r ds' r' M n) context_kept_tac.
  - ending (copy_assign_self refuse a ga ds r M n) context_kept_tac.
  - ending (move_assign_self refuse a ga ds r M n) context_kept_tac.
  - ending (move_construct refuse b gb ds' r' M n) context_kept_tac.
  - ending (copy_construct refuse b gb ds' r' M n) context_kept_tac.
Qed.
