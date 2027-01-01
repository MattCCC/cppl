(* Revision tokens: the shared tokens (`VShared (Some k)`) that the store holds
   are below the counter. The machine makes a token in one place, from the
   counter, and moves the counter on; every primitive of NativeCxxMachine and
   NativeCxxOperands keeps the store so, and what it returns holds only tokens
   below the counter. NativeCxxProgramTokens lifts this to whole functions. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic.
From CppL Require NativeCxxSortedMerge.
Import ListNotations.
Local Open Scope exec_scope.

(* ------------------------------------------------------------------------ *)
(* Tokens held by values.                                                    *)

(* Whether a value holds the shared token k somewhere. *)
Fixpoint mentions (k : nat) (v : value) : bool :=
  let all := fix all (vs : list value) := match vs with [] => false | v :: vs => mentions k v || all vs end in
  let fields := fix fields (fs : list (sym * value)) := match fs with
    | [] => false | (_, v) :: fs => mentions k v || fields fs end in
  let rows := fix rows (rs : list (value * value)) := match rs with
    | [] => false | (a, b) :: rs => mentions k a || mentions k b || rows rs end in
  match v with
  | VShared (Some j) => Nat.eqb j k
  | VObj _ fs => fields fs
  | VVec _ vs | VInit vs => all vs
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v | VUniq (Some v) => mentions k v
  | VMap _ _ _ rs => rows rs
  | _ => false
  end.

(* The caller can bring shared objects through its read-only tables.
   Track them below a fixed reservation during the syntax induction.
   At every clock past it this is the ordinary strict bound. *)
Record token_basis := Reserved { initial_tokens : nat }.
Existing Class token_basis.
#[global] Instance no_imports : token_basis | 100 := Reserved 0.

Section ImportedTokens.
Context {basis : token_basis}.
Definition value_under (n : nat) (v : value) : Prop :=
  forall k, mentions k v = true -> k < Nat.max (initial_tokens basis) n.
Definition heap_under (n : nat) (M : heap) : Prop := forall a c, lookup a M = Some c -> value_under n (contents c).
Definition state_under (s : state) : Prop := heap_under (next s) (memory s).
Definition rv_under (n : nat) (r : rv) : Prop := match r with RVal v => value_under n v | _ => True end.
Definition values_under (n : nat) (vs : list value) : Prop := Forall (value_under n) vs.
Definition rvs_under (n : nat) (rs : list rv) : Prop := Forall (rv_under n) rs.
Definition rows_under (n : nat) (rs : list (value * value)) : Prop :=
  Forall (fun r => value_under n (fst r) /\ value_under n (snd r)) rs.

Lemma mentions_obj : forall k c fs, mentions k (VObj c fs) = existsb (fun f => mentions k (snd f)) fs.
Proof.
  intros k c fs. induction fs as [|[f v] fs IH]; [reflexivity|].
  change (mentions k v || mentions k (VObj c fs) = existsb (fun f => mentions k (snd f)) ((f, v) :: fs)).
  rewrite IH. reflexivity.
Qed.
Lemma mentions_vec : forall k t xs, mentions k (VVec t xs) = existsb (mentions k) xs.
Proof.
  intros k t xs. induction xs as [|x xs IH]; [reflexivity|].
  change (mentions k x || mentions k (VVec t xs) = existsb (mentions k) (x :: xs)). rewrite IH. reflexivity.
Qed.
Lemma mentions_init : forall k xs, mentions k (VInit xs) = existsb (mentions k) xs.
Proof. intros k xs. exact (mentions_vec k RAny xs). Qed.
Lemma mentions_map : forall k o a b rs, mentions k (VMap o a b rs) = existsb (fun r => mentions k (fst r) || mentions k (snd r)) rs.
Proof.
  intros k o a b rs. induction rs as [|[x y] rs IH]; [reflexivity|].
  change (mentions k x || mentions k y || mentions k (VMap o a b rs) = existsb (fun r => mentions k (fst r) || mentions k (snd r)) ((x, y) :: rs)).
  rewrite IH. reflexivity.
Qed.

Lemma under_exists : forall A (f : nat -> A -> bool) n l,
  (forall k, existsb (f k) l = true -> k < n) <-> Forall (fun x => forall k, f k x = true -> k < n) l.
Proof.
  intros A f n l. rewrite Forall_forall. split.
  - intros H x I k M. apply H, existsb_exists. exists x. split; assumption.
  - intros H k M. apply existsb_exists in M as (x & I & M). exact (H x I k M).
Qed.
Lemma under_obj : forall n c fs, value_under n (VObj c fs) <-> Forall (fun f => value_under n (snd f)) fs.
Proof.
  intros n c fs. unfold value_under. rewrite <- (under_exists _ (fun k f => mentions k (snd f))).
  split; intros H k M; apply H; [rewrite mentions_obj | rewrite mentions_obj in M]; exact M.
Qed.
Lemma under_vec : forall n t xs, value_under n (VVec t xs) <-> values_under n xs.
Proof.
  intros n t xs. unfold values_under, value_under. rewrite <- (under_exists _ mentions).
  split; intros H k M; apply H; [rewrite mentions_vec | rewrite mentions_vec in M]; exact M.
Qed.
Lemma under_init : forall n xs, value_under n (VInit xs) <-> values_under n xs.
Proof. intros n xs. exact (under_vec n RAny xs). Qed.
Lemma under_map : forall n o a b rs, value_under n (VMap o a b rs) <-> rows_under n rs.
Proof.
  intros n o a b rs. unfold rows_under, value_under.
  set (limit := Nat.max (initial_tokens basis) n).
  assert (R : Forall (fun r => (forall k, mentions k (fst r) = true -> k < limit) /\ (forall k, mentions k (snd r) = true -> k < limit)) rs <->
              Forall (fun r => forall k, mentions k (fst r) || mentions k (snd r) = true -> k < limit) rs).
  { split; intros H; eapply Forall_impl; try exact H; cbv beta.
    - intros r [H1 H2] k M. apply orb_true_iff in M as [M|M]; auto.
    - intros r H1. split; intros k M; apply H1; rewrite M; [reflexivity | apply orb_true_r]. }
  rewrite R, <- (under_exists _ (fun k r => mentions k (fst r) || mentions k (snd r))).
  split; intros H k M; apply H; [rewrite mentions_map | rewrite mentions_map in M]; exact M.
Qed.
Lemma under_shared : forall n j, value_under n (VShared (Some j)) <-> j < Nat.max (initial_tokens basis) n.
Proof.
  intros n j. unfold value_under. cbn [mentions]. split.
  - intros H. apply H, Nat.eqb_refl.
  - intros H k E. apply Nat.eqb_eq in E. subst. exact H.
Qed.
Lemma under_mono : forall n n' v, n <= n' -> value_under n v -> value_under n' v.
Proof. intros n n' v L H k M. specialize (H k M). lia. Qed.
Lemma under_free : forall n v, (forall k, mentions k v = false) -> value_under n v.
Proof. intros n v H k M. rewrite H in M. discriminate. Qed.
Lemma under_zero : forall n v, value_under 0 v -> value_under n v.
Proof. intros n v. apply under_mono. lia. Qed.

Lemma values_mono : forall n n' vs, n <= n' -> values_under n vs -> values_under n' vs.
Proof. intros n n' vs L H. eapply Forall_impl; [|exact H]. intros v. apply under_mono, L. Qed.
Lemma rv_mono : forall n n' r, n <= n' -> rv_under n r -> rv_under n' r.
Proof. intros n n' [v|p|p] L H; cbn [rv_under] in *; [eapply under_mono; eassumption | exact I | exact I]. Qed.
Lemma rvs_mono : forall n n' rs, n <= n' -> rvs_under n rs -> rvs_under n' rs.
Proof. intros n n' rs L H. eapply Forall_impl; [|exact H]. intros r. apply rv_mono, L. Qed.
Lemma rows_mono : forall n n' rs, n <= n' -> rows_under n rs -> rows_under n' rs.
Proof. intros n n' rs L H. eapply Forall_impl; [|exact H]. intros r [A B]. split; eapply under_mono; eassumption. Qed.

(* ------------------------------------------------------------------------ *)
(* Parts of values.                                                          *)

Lemma field_get_in : forall f fs u, field_get f fs = Some u -> In (f, u) fs.
Proof.
  intros f fs u. induction fs as [|[g v] fs IH]; cbn [field_get]; [discriminate|].
  destruct (Pos.eqb_spec f g) as [->|]; [intros E; injection E as ->; left; reflexivity | intros E; right; exact (IH E)].
Qed.
Lemma field_set_forall : forall (P : value -> Prop) f w fs fs', field_set f w fs = Some fs' ->
  Forall (fun x => P (snd x)) fs -> P w -> Forall (fun x => P (snd x)) fs'.
Proof.
  intros P f w fs. induction fs as [|[g v] fs IH]; intros fs' E F W; cbn [field_set] in E; [discriminate|].
  apply Forall_cons_iff in F as [F1 F2]. destruct (Pos.eqb f g).
  - injection E as <-. constructor; [exact W | exact F2].
  - destruct (field_set f w fs) as [l|] eqn:E'; cbn [option_map] in E; [|discriminate]. injection E as <-.
    constructor; [exact F1 | exact (IH l eq_refl F2 W)].
Qed.
Lemma list_set_forall : forall A (P : A -> Prop) i a l l', list_set i a l = Some l' -> Forall P l -> P a -> Forall P l'.
Proof.
  intros A P i a. induction i as [|i IH]; intros [|x l] l' E F W; cbn [list_set] in E; try discriminate.
  - injection E as <-. apply Forall_cons_iff in F as [_ F]. constructor; assumption.
  - destruct (list_set i a l) as [m|] eqn:E'; cbn [option_map] in E; [|discriminate]. injection E as <-.
    apply Forall_cons_iff in F as [F1 F2]. constructor; [exact F1 | exact (IH l m E' F2 W)].
Qed.
Lemma nth_error_forall : forall A (P : A -> Prop) l i x, nth_error l i = Some x -> Forall P l -> P x.
Proof. intros A P l i x E F. rewrite Forall_forall in F. apply F. eapply nth_error_In. exact E. Qed.

Lemma under_step_get : forall n st v u, step_get st v = Some u -> value_under n v -> value_under n u.
Proof.
  intros n st v u E H. destruct st, v; cbn [step_get] in E; try discriminate.
  - apply under_obj in H. rewrite Forall_forall in H. exact (H _ (field_get_in _ _ _ E)).
  - destruct (Nat.eqb i i0); [injection E as <-; exact H | discriminate].
  - apply under_vec in H. exact (nth_error_forall _ _ _ _ _ E H).
  - destruct o; [injection E as <-; exact H | discriminate].
  - destruct good; [injection E as <-; exact H | discriminate].
  - destruct good; [discriminate | injection E as <-; exact H].
  - destruct o; [injection E as <-; exact H | discriminate].
  - apply under_map in H. destruct (nth_error rows i) as [r|] eqn:R; cbn [option_map] in E; [|discriminate]. injection E as <-.
    destruct (nth_error_forall _ _ _ _ _ R H) as [A B]. apply under_obj. repeat constructor; assumption.
Qed.
Lemma under_path_get : forall n q v u, path_get q v = Some u -> value_under n v -> value_under n u.
Proof.
  intros n q. induction q as [|st q IH]; intros v u E H; cbn [path_get] in E; [injection E as <-; exact H|].
  destruct (step_get st v) as [w|] eqn:S; [|discriminate]. exact (IH w u E (under_step_get n st v w S H)).
Qed.
Lemma under_step_set : forall n st w v v', step_set st w v = Some v' -> value_under n v -> value_under n w -> value_under n v'.
Proof.
  intros n st w v v' E H W. destruct st, v; cbn [step_set] in E; try discriminate.
  - destruct (field_set f w fields) as [l|] eqn:F; cbn [option_map] in E; [|discriminate]. injection E as <-.
    apply under_obj. apply under_obj in H. exact (field_set_forall (value_under n) f w fields l F H W).
  - destruct (Nat.eqb i i0); [injection E as <-; exact W | discriminate].
  - destruct (list_set i w xs) as [l|] eqn:F; cbn [option_map] in E; [|discriminate]. injection E as <-.
    apply under_vec. apply under_vec in H. exact (list_set_forall _ _ _ _ _ _ F H W).
  - destruct o; [injection E as <-; exact W | discriminate].
  - destruct good; [injection E as <-; exact W | discriminate].
  - destruct good; [discriminate | injection E as <-; exact W].
  - destruct o; [injection E as <-; exact W | discriminate].
  - destruct w as [| | | c fs | | | | | | | | | | | | | | | | |]; try discriminate.
    destruct fs as [|[f1 a] [|[f2 b] [|]]]; try discriminate.
    destruct (list_set i (a, b) rows) as [l|] eqn:F; cbn [option_map] in E; [|discriminate]. injection E as <-.
    apply under_obj in W. apply Forall_cons_iff in W as [Wa W]. apply Forall_cons_iff in W as [Wb _].
    apply under_map. apply under_map in H. exact (list_set_forall _ _ _ _ _ _ F H (conj Wa Wb)).
Qed.
Lemma under_path_set : forall n q w v v', path_set q w v = Some v' -> value_under n v -> value_under n w -> value_under n v'.
Proof.
  intros n q. induction q as [|st q IH]; intros w v v' E H W; cbn [path_set] in E; [injection E as <-; exact W|].
  destruct (step_get st v) as [u|] eqn:S; [|discriminate]. destruct (path_set q w u) as [u'|] eqn:P; [|discriminate].
  exact (under_step_set n st u' v v' E H (IH w u u' P (under_step_get n st v u S H) W)).
Qed.

(* ------------------------------------------------------------------------ *)
(* The store.                                                                *)

Lemma lookup_update_any : forall x a c M, lookup x (update a c M) =
  if Nat.eqb x a then match lookup a M with Some _ => Some c | None => None end else lookup x M.
Proof.
  intros x a c M. induction M as [|[b d] M IH]; cbn [update lookup]; [destruct (Nat.eqb x a); reflexivity|].
  destruct (Nat.eqb_spec a b) as [<-|Nab]; cbn [lookup].
  - destruct (Nat.eqb_spec x a); reflexivity.
  - rewrite IH. destruct (Nat.eqb_spec a b) as [|_]; [contradiction|].
    destruct (Nat.eqb_spec x b) as [Exb|Nxb], (Nat.eqb_spec x a) as [Exa|Nxa]; try reflexivity. congruence.
Qed.
Lemma heap_mono : forall n n' M, n <= n' -> heap_under n M -> heap_under n' M.
Proof. intros n n' M L H a c E. exact (under_mono _ _ _ L (H a c E)). Qed.
Lemma heap_update : forall n a c M, heap_under n M -> value_under n (contents c) -> heap_under n (update a c M).
Proof.
  intros n a c M H C x d E. rewrite lookup_update_any in E. destruct (Nat.eqb x a).
  - destruct (lookup a M); [injection E as <-; exact C | discriminate].
  - exact (H x d E).
Qed.
Lemma heap_assign : forall n b M p w M', assign b M p w = Some M' -> heap_under n M -> value_under n w -> heap_under n M'.
Proof.
  intros n b M p w M' E H W. unfold assign in E. destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c); [|discriminate]. destruct (path_set (path p) w (contents c)) as [v|] eqn:P; [|discriminate].
  injection E as <-. apply heap_update; [exact H|]. cbn [contents]. exact (under_path_set n _ _ _ _ P (H _ _ L) W).
Qed.
Lemma fetch_under : forall n M p v, fetch M p = Some v -> heap_under n M -> value_under n v.
Proof.
  intros n M p v E H. unfold fetch in E. destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate].
  destruct (current p c); [|discriminate]. exact (under_path_get n _ _ _ E (H _ _ L)).
Qed.

(* Cells that a newer cell of the same address hides. A run changes none of
   them, so that when a cell of its own ends the one it hid is as it was. *)
Fixpoint shadows (seen : list nat) (M : heap) : list (nat * option cell) :=
  match M with
  | [] => []
  | (a, c) :: M => (a, if existsb (Nat.eqb a) seen then Some c else None) :: shadows (a :: seen) M
  end.
Definition frame (M : heap) : list (nat * option cell) := shadows [] M.

Lemma seen_iff : forall a seen, existsb (Nat.eqb a) seen = true <-> In a seen.
Proof.
  intros a seen. rewrite existsb_exists. split.
  - intros (x & I & E). apply Nat.eqb_eq in E. subst. exact I.
  - intros I. exists a. split; [exact I | apply Nat.eqb_refl].
Qed.
Lemma shadows_update : forall a c M seen, ~ In a seen -> shadows seen (update a c M) = shadows seen M.
Proof.
  intros a c M. induction M as [|[b d] M IH]; intros seen N; cbn [update]; [reflexivity|].
  destruct (Nat.eqb_spec a b) as [<-|Nab]; cbn [shadows].
  - destruct (existsb (Nat.eqb a) seen) eqn:E; [apply seen_iff in E; contradiction | reflexivity].
  - rewrite IH; [reflexivity|]. intros [E|I]; [congruence | contradiction].
Qed.
Lemma frame_assign : forall b M p w M', assign b M p w = Some M' -> frame M' = frame M.
Proof.
  intros b M p w M' E. unfold assign in E. destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (current p c); [|discriminate]. destruct (path_set (path p) w (contents c)); [|discriminate].
  injection E as <-. apply shadows_update. intros [].
Qed.
Lemma shadows_weaken : forall M M' seen seen', shadows seen' M = shadows seen' M' -> (forall x, In x seen -> In x seen') ->
  shadows seen M = shadows seen M'.
Proof.
  induction M as [|[a c] M IH]; intros [|[a' c'] M'] seen seen' E I; cbn [shadows] in *; try discriminate; [reflexivity|].
  injection E as Ea Ec Et. subst a'. rewrite (IH M' (a :: seen) (a :: seen') Et); [|intros x [<-|J]; [left; reflexivity | right; apply I, J]].
  destruct (existsb (Nat.eqb a) seen) eqn:S; [|reflexivity]. apply seen_iff, I, seen_iff in S. rewrite S in Ec.
  injection Ec as ->. reflexivity.
Qed.
Lemma shadows_lookup : forall M M' seen a, shadows seen M = shadows seen M' -> In a seen -> lookup a M = lookup a M'.
Proof.
  induction M as [|[b c] M IH]; intros [|[b' c'] M'] seen a E I; cbn [shadows lookup] in *; try discriminate; [reflexivity|].
  injection E as Eb Ec Et. subst b'. destruct (Nat.eqb_spec a b) as [->|N].
  - apply seen_iff in I. rewrite I in Ec. injection Ec as ->. reflexivity.
  - apply (IH M' (b :: seen)); [exact Et | right; exact I].
Qed.

(* ------------------------------------------------------------------------ *)
(* Values made from values.                                                  *)

Lemma under_moved_from : forall n v, value_under n v -> value_under n (moved_from v).
Proof.
  intros n v H k M. apply H. revert k M. clear H. revert v. fix self 1.
  intros [| | |c fs|t xs|t [x|]|t e g x|x|i x|[x|]|[j|]|o a b rs| | | | | |xs| | |] kk M; cbn [moved_from is_scalar] in M.
  all: lazymatch goal with
       | |- mentions _ (VOpt _ (Some ?x)) = true => exact (self x kk M)
       | |- mentions _ (VExp _ _ _ ?x) = true => exact (self x kk M)
       | |- mentions _ (VUnexpected ?x) = true => exact (self x kk M)
       | |- mentions _ (VAlt _ ?x) = true => exact (self x kk M)
       | |- mentions _ (VObj ?c ?fs) = true =>
           destruct (Pos.eqb c s_pair); [|discriminate M];
           rewrite mentions_obj in *; revert M; induction fs as [|[f x] fs IH]; [discriminate|];
           cbn [existsb snd]; intros M; apply orb_true_iff in M as [M|M]; apply orb_true_iff;
           [left; exact (self x kk M) | right; apply IH, M]
       | |- _ => first [exact M | discriminate M]
       end.
Qed.

(* The default initializers of a layout hold no token. *)
Definition default_free (d : option value) : Prop := match d with Some v => value_under 0 v | None => True end.
Definition layout_free (layout : sym -> option (list (sym * rty * option value))) : Prop :=
  forall c fs, layout c = Some fs -> Forall (fun f => default_free (snd f)) fs.

Section Layout.
Variable layout : sym -> option (list (sym * rty * option value)).
Hypothesis free : layout_free layout.

Lemma blank_free : forall fuel t v, blank layout fuel t = Some v -> value_under 0 v.
Proof.
  induction fuel as [|fuel IH]; intros t v E; cbn [blank] in E; [discriminate|].
  destruct t as [k|e| |c|a b|u|u|u e|ts|o a b| | |u| | | |]; try discriminate; try (injection E as <-; apply under_free; reflexivity).
  - destruct (layout c) as [fs|] eqn:L; [|discriminate]. pose proof (free c fs L) as F. clear L. revert v E.
    induction fs as [|[[f u] d] fs IHfs]; intros v E; cbn [option_map] in E; [injection E as <-; apply under_obj; constructor|].
    apply Forall_cons_iff in F as [Fd F]. cbn [snd default_free] in Fd.
    destruct (match d with Some v => Some v | None => blank layout fuel u end) as [x|] eqn:Ex; [|discriminate].
    destruct ((fix fields (fs : list (sym * rty * option value)) := match fs with
        | [] => Some []
        | (f, u, d) :: fs =>
            match match d with Some v => Some v | None => blank layout fuel u end, fields fs with
            | Some v, Some vs => Some ((f, v) :: vs)
            | _, _ => None
            end end) fs) as [l|] eqn:El; [|discriminate].
    injection E as <-. assert (IHl : value_under 0 (VObj c l)) by (apply IHfs; [exact F | first [rewrite El; reflexivity | reflexivity]]). clear IHfs.
    apply under_obj in IHl. apply under_obj. constructor; [|exact IHl]. cbn [snd].
    destruct d as [y|]; [injection Ex as <-; exact Fd | exact (IH u x Ex)].
  - destruct (blank layout fuel a) as [x|] eqn:Ex, (blank layout fuel b) as [y|] eqn:Ey; try discriminate.
    injection E as <-. apply under_obj. repeat constructor; [exact (IH _ _ Ex) | exact (IH _ _ Ey)].
  - destruct (blank layout fuel u) as [x|] eqn:Ex; cbn [option_map] in E; [|discriminate]. injection E as <-. exact (IH _ _ Ex).
  - destruct ts as [|u ts]; [discriminate|]. destruct (blank layout fuel u) as [x|] eqn:Ex; cbn [option_map] in E; [|discriminate].
    injection E as <-. exact (IH _ _ Ex).
Qed.
Lemma fresh_free : forall fuel t v, fresh layout fuel t = Some v -> value_under 0 v.
Proof.
  induction fuel as [|fuel IH]; intros t v E; cbn [fresh] in E; [discriminate|].
  destruct t as [k|e| |c|a b|u|u|u e|ts|o a b| | |u| | | |];
    try (injection E as <-; apply under_free; reflexivity); try exact (blank_free _ _ _ E).
  destruct (layout c) as [fs|] eqn:L; [|discriminate]. pose proof (free c fs L) as F. clear L. revert v E.
  induction fs as [|[[f u] d] fs IHfs]; intros v E; cbn [option_map] in E; [injection E as <-; apply under_obj; constructor|].
  apply Forall_cons_iff in F as [Fd F]. cbn [snd default_free] in Fd.
  destruct (match d with Some v => Some v | None => fresh layout fuel u end) as [x|] eqn:Ex; [|discriminate].
  destruct ((fix fields (fs : list (sym * rty * option value)) := match fs with
      | [] => Some []
      | (f, u, d) :: fs =>
          match match d with Some v => Some v | None => fresh layout fuel u end, fields fs with
          | Some v, Some vs => Some ((f, v) :: vs)
          | _, _ => None
          end end) fs) as [l|] eqn:El; [|discriminate].
  injection E as <-. assert (IHl : value_under 0 (VObj c l)) by (apply IHfs; [exact F | first [rewrite El; reflexivity | reflexivity]]).
  apply under_obj in IHl. apply under_obj. constructor; [|exact IHl]. cbn [snd].
  destruct d as [y|]; [injection Ex as <-; exact Fd | exact (IH u x Ex)].
Qed.

Lemma coerce_all : forall fuel n, (forall t v w, coerce layout fuel t v = Some w -> value_under n v -> value_under n w) ->
  forall u vs l, (fix all (u : rty) (vs : list value) := match vs with
        | [] => Some []
        | v :: vs => match coerce layout fuel u v, all u vs with Some x, Some xs => Some (x :: xs) | _, _ => None end end) u vs = Some l ->
  values_under n vs -> values_under n l.
Proof.
  intros fuel n C u vs. induction vs as [|v vs IH]; intros l E H; cbv beta iota zeta in E; [injection E as <-; constructor|].
  apply Forall_cons_iff in H as [H1 H2].
  destruct (coerce layout fuel u v) as [x|] eqn:Ex; [|discriminate].
  destruct ((fix all (u : rty) (vs : list value) := match vs with
        | [] => Some []
        | v :: vs => match coerce layout fuel u v, all u vs with Some x, Some xs => Some (x :: xs) | _, _ => None end end) u vs)
    as [xs|] eqn:Exs; [|discriminate].
  injection E as <-. constructor; [exact (C _ _ _ Ex H1) | first [exact (IH xs Exs H2) | exact (IH xs eq_refl H2)]].
Qed.
Lemma coerce_fields : forall fuel n, (forall t v w, coerce layout fuel t v = Some w -> value_under n v -> value_under n w) ->
  forall fs vs l, (fix fields (fs : list (sym * rty * option value)) (vs : list value) := match fs, vs with
        | [], [] => Some []
        | (f, u, _) :: fs, v :: vs =>
            match coerce layout fuel u v, fields fs vs with Some x, Some xs => Some ((f, x) :: xs) | _, _ => None end
        | (f, u, d) :: fs, [] =>
            match match d with Some v => Some v | None => blank layout 8 u end, fields fs [] with
            | Some x, Some xs => Some ((f, x) :: xs)
            | _, _ => None
            end
        | [], _ :: _ => None end) fs vs = Some l ->
  Forall (fun f => default_free (snd f)) fs -> values_under n vs -> Forall (fun f => value_under n (snd f)) l.
Proof.
  intros fuel n C fs. induction fs as [|[[f u] d] fs IH]; intros [|v vs] l E F H; cbv beta iota zeta in E; try discriminate;
    [injection E as <-; constructor| |]; apply Forall_cons_iff in F as [Fd F]; cbn [snd default_free] in Fd.
  - destruct (match d with Some v => Some v | None => blank layout 8 u end) as [x|] eqn:Ex; [|discriminate].
    match type of E with match ?r with _ => _ end = _ => destruct r as [xs|] eqn:Exs; [|discriminate] end.
    injection E as <-. constructor; [|exact (IH [] xs Exs F H)]. cbn [snd].
    destruct d as [y|]; [injection Ex as <-; apply under_zero, Fd | apply under_zero; exact (blank_free _ _ _ Ex)].
  - apply Forall_cons_iff in H as [H1 H2]. destruct (coerce layout fuel u v) as [x|] eqn:Ex; [|discriminate].
    match type of E with match ?r with _ => _ end = _ => destruct r as [xs|] eqn:Exs; [|discriminate] end.
    injection E as <-. constructor; [exact (C _ _ _ Ex H1) | exact (IH vs xs Exs F H2)].
Qed.
Ltac open_eq E :=
  repeat lazymatch type of E with
  | Some _ = Some _ => injection E as <-
  | None = Some _ => discriminate E
  | option_map _ ?o = Some _ => let X := fresh "X" in destruct o eqn:X; cbn [option_map] in E
  | (if ?b then _ else _) = Some _ => destruct b
  | match ?x with _ => _ end = Some _ => let X := fresh "X" in destruct x eqn:X
  end.
Ltac shrink :=
  repeat match goal with
  | |- value_under ?n (VOpt _ (Some ?x)) => change (value_under n x)
  | |- value_under ?n (VExp _ _ _ ?x) => change (value_under n x)
  | |- value_under ?n (VUnexpected ?x) => change (value_under n x)
  | |- value_under ?n (VAlt _ ?x) => change (value_under n x)
  | |- value_under ?n (VUniq (Some ?x)) => change (value_under n x)
  | H : value_under ?n (VOpt _ (Some ?x)) |- _ => change (value_under n x) in H
  | H : value_under ?n (VExp _ _ _ ?x) |- _ => change (value_under n x) in H
  | H : value_under ?n (VUnexpected ?x) |- _ => change (value_under n x) in H
  | H : value_under ?n (VAlt _ ?x) |- _ => change (value_under n x) in H
  | H : value_under ?n (VUniq (Some ?x)) |- _ => change (value_under n x) in H
  | H : value_under ?n (VInit (_ :: _)) |- _ => apply under_init in H
  | H : values_under ?n (_ :: _) |- _ => apply Forall_cons_iff in H as [? ?]
  | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H as [? ?]
  end.

Lemma coerce_under : forall fuel t v w n, coerce layout fuel t v = Some w -> value_under n v -> value_under n w.
Proof.
  induction fuel as [|fuel IH]; intros t v w n E H; cbn [coerce] in E; [discriminate|].
  destruct t, v; open_eq E; try exact H; try (apply under_free; reflexivity); shrink;
    try assumption; try (eapply IH; [eassumption | assumption]).
  all: try (apply under_vec; eapply coerce_all; [intros ? ? ? ? ?; eapply IH; eassumption | eassumption | first [exact (proj1 (under_init _ _) H) | unfold values_under; repeat (first [assumption | constructor])]]).
  all: try (apply under_obj; eapply coerce_fields; [intros ? ? ? ? ?; eapply IH; eassumption | eassumption | eapply free; eassumption | first [exact (proj1 (under_init _ _) H) | unfold values_under; repeat (first [assumption | constructor])]]).
  all: try (apply under_obj; repeat constructor; cbn [snd]; (eapply IH; [eassumption | assumption])).
  all: try (apply under_zero; eapply blank_free; eassumption).
  all: try (eapply IH; [eassumption | apply under_init; unfold values_under; repeat (first [assumption | constructor])]).
Qed.

Lemma adapt_under : forall old new w n, adapt layout old new = Some w -> value_under n new -> value_under n w.
Proof.
  intros old new w n E H. unfold adapt in E.
  destruct old, new; open_eq E; try exact H; try (apply under_free; reflexivity); eapply coerce_under; eassumption.
Qed.

End Layout.


Lemma forall_firstn : forall A (P : A -> Prop) i l, Forall P l -> Forall P (firstn i l).
Proof.
  intros A P i. induction i as [|i IH]; intros l H; [constructor|]. destruct l as [|x l]; [constructor|].
  cbn [firstn]. apply Forall_cons_iff in H as [H1 H2]. constructor; [exact H1 | exact (IH l H2)].
Qed.
Lemma forall_skipn : forall A (P : A -> Prop) i l, Forall P l -> Forall P (skipn i l).
Proof.
  intros A P i. induction i as [|i IH]; intros l H; [exact H|]. destruct l as [|x l]; [constructor|].
  cbn [skipn]. apply Forall_cons_iff in H as [_ H2]. exact (IH l H2).
Qed.
Lemma forall_removelast : forall A (P : A -> Prop) l, Forall P l -> Forall P (removelast l).
Proof.
  intros A P l. induction l as [|x l IH]; intros H; [constructor|]. cbn [removelast].
  apply Forall_cons_iff in H as [H1 H2]. destruct l as [|y l]; [constructor | constructor; [exact H1 | exact (IH H2)]].
Qed.
(* ------------------------------------------------------------------------ *)
(* Runs that keep the tokens of the store below the counter.                 *)

(* From s to t the counter does not go back, every token held is below it,
   and the cells that newer ones hide are as they were. *)
Definition later (s t : state) : Prop := state_under t /\ next s <= next t /\ frame (memory t) = frame (memory s).
Definition kept {A} (P : nat -> A -> Prop) (s : state) (o : outcome state A) : Prop :=
  match o with
  | Returned t a => later s t /\ P (next t) a
  | Raised t _ => later s t
  | Undefined | Terminated => True
  end.
(* m keeps tokens, from every state whose counter is at least n: what was
   handed to it holds tokens below n. *)
Definition keeps_from {A} (n : nat) (P : nat -> A -> Prop) (m : exec A) : Prop :=
  forall d s o, n <= next s -> state_under s -> m d s = Some o -> kept P s o.
Definition keeps_after {A B} (n : nat) (U : nat -> A -> Prop) (P : nat -> B -> Prop) (k : A -> exec B) : Prop :=
  forall n' a, n <= n' -> U n' a -> keeps_from n' P (k a).
Definition mono {A} (P : nat -> A -> Prop) : Prop := forall n n' a, n <= n' -> P n a -> P n' a.
Definition anything {A} (n : nat) (a : A) : Prop := True.
Definition control_under (n : nat) (c : control) : Prop := match c with CReturn r => rv_under n r | _ => True end.
Definition map_under (n : nat) (m : option sym * rty * rty * list (value * value)) : Prop := rows_under n (snd m).

Lemma control_mono : forall n n' c, n <= n' -> control_under n c -> control_under n' c.
Proof. intros n n' [| | |r] L H; cbn [control_under] in *; try exact I. exact (rv_mono _ _ _ L H). Qed.
Lemma map_mono : forall n n' m, n <= n' -> map_under n m -> map_under n' m.
Proof. intros n n' m L H. exact (rows_mono _ _ _ L H). Qed.
Lemma mono_value : mono value_under. Proof. exact under_mono. Qed.
Lemma mono_rv : mono rv_under. Proof. exact rv_mono. Qed.
Lemma mono_rvs : mono rvs_under. Proof. exact rvs_mono. Qed.
Lemma mono_values : mono values_under. Proof. exact values_mono. Qed.
Lemma mono_control : mono control_under. Proof. exact control_mono. Qed.
Lemma mono_map : mono map_under. Proof. exact map_mono. Qed.
Lemma mono_anything : forall A, mono (@anything A). Proof. intros A n n' a _ _. exact I. Qed.

(* A run that keeps tokens: from a store whose tokens are below its counter
   it ends in such a store, the counter does not go back, and what it
   returns holds only tokens below the new counter. *)
Definition keeps {A} (P : nat -> A -> Prop) (m : exec A) : Prop := forall d s o,
  state_under s -> m d s = Some o ->
  match o with
  | Returned t a => state_under t /\ next s <= next t /\ P (next t) a
  | Raised t _ => state_under t /\ next s <= next t
  | Undefined | Terminated => True
  end.
Lemma kept_ends : forall A (P : nat -> A -> Prop) s o, kept P s o ->
  match o with
  | Returned t a => state_under t /\ next s <= next t /\ P (next t) a
  | Raised t _ => state_under t /\ next s <= next t
  | Undefined | Terminated => True
  end.
Proof.
  intros A P s [t a|t e| |] K; cbn [kept] in K; try exact I.
  - destruct K as [(St & L & _) Pa]. split; [exact St | split; [exact L | exact Pa]].
  - destruct K as (St & L & _). split; [exact St | exact L].
Qed.
Lemma keeps_of_from : forall A (P : nat -> A -> Prop) m, keeps_from 0 P m -> keeps P m.
Proof. intros A P m K d s o S E. apply kept_ends. apply (K d s o); [lia | exact S | exact E]. Qed.

Lemma later_refl : forall s, state_under s -> later s s.
Proof. intros s H. split; [exact H | split; reflexivity]. Qed.
Lemma later_trans : forall s t u, later s t -> later t u -> later s u.
Proof. intros s t u (_ & L1 & F1) (S2 & L2 & F2). split; [exact S2|]. split; [lia | congruence]. Qed.
Lemma kept_later : forall A (P : nat -> A -> Prop) s t o, later s t -> kept P t o -> kept P s o.
Proof.
  intros A P s t [u a|u e| |] L K; cbn [kept] in *; try exact I.
  - destruct K as [K1 K2]. split; [exact (later_trans _ _ _ L K1) | exact K2].
  - exact (later_trans _ _ _ L K).
Qed.
Lemma keeps_weaken : forall A n n' (P : nat -> A -> Prop) m, n <= n' -> keeps_from n P m -> keeps_from n' P m.
Proof. intros A n n' P m L K d s o Ls S E. apply (K d s o); [lia | exact S | exact E]. Qed.
Lemma keeps_after_weaken : forall A B n n' (U : nat -> A -> Prop) (P : nat -> B -> Prop) k,
  n <= n' -> keeps_after n U P k -> keeps_after n' U P k.
Proof. intros A B n n' U P k L K m a Lm H. apply K; [lia | exact H]. Qed.
Lemma keeps_impl : forall A n (P Q : nat -> A -> Prop) m, (forall n a, P n a -> Q n a) -> keeps_from n P m -> keeps_from n Q m.
Proof.
  intros A n P Q m I K d s o L S E. specialize (K d s o L S E). destruct o as [t a|t e| |]; try exact K.
  destruct K as [K1 K2]. split; [exact K1 | exact (I _ _ K2)].
Qed.

Lemma keeps_ret : forall A n (P : nat -> A -> Prop) a, mono P -> P n a -> keeps_from n P (ret a).
Proof. intros A n P a M H d s o L S E. injection E as <-. split; [exact (later_refl s S) | exact (M _ _ _ L H)]. Qed.
Lemma keeps_undefined : forall A n (P : nat -> A -> Prop), keeps_from n P undefined.
Proof. intros A n P d s o L S E. injection E as <-. exact I. Qed.
Lemma keeps_diverge : forall A n (P : nat -> A -> Prop), keeps_from n P diverge.
Proof. intros A n P d s o L S E. discriminate. Qed.
Lemma keeps_raise : forall A n (P : nat -> A -> Prop) e, keeps_from n P (raise e).
Proof. intros A n P e d s o L S E. injection E as <-. exact (later_refl s S). Qed.
Lemma keeps_chain : forall A B n (U : nat -> A -> Prop) (P : nat -> B -> Prop) m k,
  keeps_from n U m -> keeps_after n U P k -> keeps_from n P (chain m k).
Proof.
  intros A B n U P m k M K d s o L S E. unfold chain in E. specialize (M d s).
  destruct (m d s) as [[t a|t e| |]|]; try discriminate; try (injection E as <-; exact I).
  - destruct (M _ L S eq_refl) as [Lt Ua]. destruct Lt as (St & Lst & Ft).
    apply (kept_later _ _ s t); [split; [exact St | split; assumption]|].
    exact (K (next t) a ltac:(lia) Ua d t o (le_n _) St E).
  - injection E as <-. exact (M _ L S eq_refl).
Qed.
Lemma keeps_of_option : forall A n (P : nat -> A -> Prop) o, mono P -> (forall a, o = Some a -> P n a) -> keeps_from n P (of_option o).
Proof. intros A n P [a|] M H; cbn [of_option]; [apply keeps_ret; [exact M | apply H; reflexivity] | apply keeps_undefined]. Qed.
Lemma keeps_catching : forall A n (P : nat -> A -> Prop) m h, keeps_from n P m ->
  (forall e k, h e = Some k -> keeps_from n P k) -> keeps_from n P (catching m h).
Proof.
  intros A n P m h M H d s o L S E. unfold catching in E. specialize (M d s).
  destruct (m d s) as [[t a|t e| |]|] eqn:R; try discriminate; try (injection E as <-; exact (M _ L S eq_refl)).
  pose proof (M _ L S eq_refl) as Lt. destruct (h e) as [k|] eqn:He; [|injection E as <-; exact Lt].
  destruct Lt as (St & Lst & Ft). apply (kept_later _ _ s t); [split; [exact St | split; assumption]|].
  exact (H e k He d t o ltac:(lia) St E).
Qed.
Lemma keeps_quiet : forall A n (P : nat -> A -> Prop) m, keeps_from n P m -> keeps_from n P (quiet m).
Proof.
  intros A n P m M d s o L S E. unfold quiet in E. specialize (M d s).
  destruct (m d s) as [[t a|t e| |]|]; try discriminate; injection E as <-; try exact I; exact (M _ L S eq_refl).
Qed.

(* A cell for the time of k: when it ends, the cell it hid, if any, is as it was. *)
Lemma release_later : forall s v t t', state_under s ->
  later (State ((next s, Cell 0 v) :: memory s) (S (next s))) t -> release (next s) t = Some t' -> later s t' /\ next t' = next t.
Proof.
  intros s v t t' S (St & Lt & Ft) R. unfold release in R. destruct (memory t) as [|[b c] M'] eqn:Mt; [discriminate|].
  destruct (Nat.eqb_spec (next s) b) as [<-|]; [|discriminate]. injection R as <-. cbn [next memory] in *.
  unfold frame in Ft. cbn [shadows existsb] in Ft. injection Ft as Ft.
  split; [|reflexivity]. unfold later, state_under. cbn [memory next]. split; [|split].
  - intros x c' Lx. destruct (Nat.eqb_spec x (next s)) as [->|N].
    + rewrite (shadows_lookup M' (memory s) [next s] (next s) Ft (or_introl eq_refl)) in Lx.
      apply (under_mono (next s)); [lia | exact (S _ _ Lx)].
    + apply (St x c'). rewrite Mt. cbn [lookup]. destruct (Nat.eqb_spec x (next s)); [contradiction | exact Lx].
  - lia.
  - exact (shadows_weaken M' (memory s) [] [next s] Ft (fun x I => match I with end)).
Qed.
Lemma keeps_cell : forall A n (P : nat -> A -> Prop) v k, value_under n v -> (forall p, keeps_from n P (k p)) ->
  keeps_from n P (with_cell v k).
Proof.
  intros A n P v k V K d s o L S E. unfold with_cell in E.
  set (s1 := State ((next s, Cell 0 v) :: memory s) (Datatypes.S (next s))) in E.
  assert (S1 : state_under s1).
  { unfold s1, state_under. cbn [memory next]. intros x c Lx. cbn [lookup] in Lx. destruct (Nat.eqb x (next s)).
    - injection Lx as <-. apply (under_mono n); [lia | exact V].
    - apply (under_mono (next s)); [lia | exact (S _ _ Lx)]. }
  specialize (K (at_cell (next s)) d s1).
  destruct (k (at_cell (next s)) d s1) as [[t x|t e| |]|]; try discriminate; try (injection E as <-; exact I).
  - destruct (K _ ltac:(cbn [s1 next]; lia) S1 eq_refl) as [Lt Px].
    destruct (release (next s) t) as [t'|] eqn:R; injection E as <-; [|exact I].
    destruct (release_later s v t t' S Lt R) as [L' N']. split; [exact L' | rewrite N'; exact Px].
  - pose proof (K _ ltac:(cbn [s1 next]; lia) S1 eq_refl) as Lt.
    destruct (release (next s) t) as [t'|] eqn:R; injection E as <-; [|exact I].
    exact (proj1 (release_later s v t t' S Lt R)).
Qed.
Lemma keeps_destroying : forall A n (P : nat -> A -> Prop) last m, mono P ->
  keeps_from n anything last -> keeps_from n P m -> keeps_from n P (destroying last m).
Proof.
  intros A n P last m Mo D M d s o L S E. unfold destroying in E. specialize (M d s).
  destruct (m d s) as [[t x|t e| |]|]; try discriminate; try (injection E as <-; exact I).
  - destruct (M _ L S eq_refl) as [Lt Px]. pose proof Lt as (St & Lst & _). specialize (D d t).
    destruct (last d t) as [[u y|u f| |]|]; try discriminate; injection E as <-; try exact I.
    destruct (D _ ltac:(lia) St eq_refl) as [Lu _]. split; [exact (later_trans _ _ _ Lt Lu) | apply (Mo _ _ _ (proj1 (proj2 Lu)) Px)].
  - pose proof (M _ L S eq_refl) as Lt. pose proof Lt as (St & Lst & _). specialize (D d t).
    destruct (last d t) as [[u y|u f| |]|]; try discriminate; injection E as <-; try exact I.
    destruct (D _ ltac:(lia) St eq_refl) as [Lu _]. exact (later_trans _ _ _ Lt Lu).
Qed.

Lemma keeps_load : forall n p, keeps_from n value_under (load p).
Proof.
  intros n p d s o L S E. unfold load in E. destruct (fetch (memory s) p) as [v|] eqn:F; [|injection E as <-; exact I].
  destruct v; injection E as <-; try exact I; (split; [exact (later_refl s S) | exact (fetch_under _ _ _ _ F S)]).
Qed.
Lemma keeps_peek : forall n p, keeps_from n value_under (peek p).
Proof.
  intros n p d s o L S E. unfold peek in E. destruct (fetch (memory s) p) as [v|] eqn:F; injection E as <-; [|exact I].
  split; [exact (later_refl s S) | exact (fetch_under _ _ _ _ F S)].
Qed.
Lemma keeps_store : forall n b p v, value_under n v -> keeps_from n anything (store b p v).
Proof.
  intros n b p v V d s o L S E. unfold store in E. destruct (assign b (memory s) p v) as [M|] eqn:A; injection E as <-; [|exact I].
  split; [|exact I]. split; [|split; [reflexivity | exact (frame_assign _ _ _ _ _ A)]].
  exact (heap_assign _ _ _ _ _ _ A S (under_mono _ _ _ L V)).
Qed.
Lemma keeps_part : forall n p st, keeps_from n anything (part p st).
Proof.
  intros n p st d s o L S E. unfold part in E. destruct (lookup (root p) (memory s)) as [c|]; [destruct (current p c)|];
    injection E as <-; try exact I; split; [exact (later_refl s S) | exact I].
Qed.
Lemma keeps_anchor : forall n p, keeps_from n anything (anchor p).
Proof.
  intros n p d s o L S E. unfold anchor in E. destruct (lookup (root p) (memory s)) as [c|]; [destruct (current p c)|];
    injection E as <-; try exact I; split; [exact (later_refl s S) | exact I].
Qed.

Section Platform.
Variable refuse : platform.

Lemma later_tick : forall s, state_under s -> later s (State (memory s) (S (next s))).
Proof. intros s S. split; [apply (heap_mono (next s)); [cbn; lia | exact S] | split; [cbn; lia | reflexivity]]. Qed.
Lemma keeps_acquire : forall n ds, keeps_from n anything (acquire refuse ds).
Proof.
  intros n ds d s o L S E. unfold acquire in E. destruct (serve refuse (next s) 0 ds); injection E as <-;
    [exact (later_tick s S) | split; [exact (later_tick s S) | exact I]].
Qed.
(* The one place where the machine makes a token: from the counter, which it
   moves on. *)
Lemma keeps_make_shared : forall n, keeps_from n value_under (make_shared refuse).
Proof.
  intros n. unfold make_shared. apply (keeps_chain _ _ n anything); [apply keeps_acquire|].
  intros n' a _ _ d s o L S E. injection E as <-. split; [exact (later_tick s S)|]. cbn [next].
  apply under_shared. lia.
Qed.
End Platform.

(* ------------------------------------------------------------------------ *)
(* Following a computation.                                                  *)

Lemma keeps_all_weaken : forall X A n n' (P : nat -> A -> Prop) (k : X -> exec A), n <= n' ->
  (forall x, keeps_from n P (k x)) -> forall x, keeps_from n' P (k x).
Proof. intros X A n n' P k L K x. exact (keeps_weaken _ _ _ _ _ L (K x)). Qed.

End ImportedTokens.

Create HintDb tokens discriminated.
#[export] Hint Constants Opaque : tokens.
#[export] Hint Resolve mono_value mono_rv mono_rvs mono_values mono_control mono_map mono_anything : tokens.
#[export] Hint Resolve keeps_load keeps_peek keeps_part keeps_anchor keeps_acquire keeps_make_shared
  keeps_undefined keeps_diverge keeps_raise : tokens.

(* The predicate a result of each type keeps. *)
Ltac pred_of A :=
  lazymatch A with
  | value => constr:(value_under)
  | rv => constr:(rv_under)
  | list rv => constr:(rvs_under)
  | list value => constr:(values_under)
  | control => constr:(control_under)
  | (option sym * rty * rty * list (value * value))%type => constr:(map_under)
  | _ => constr:(@anything A)
  end.
(* What held below n holds below every later counter n'. *)
Ltac lift L :=
  lazymatch type of L with ?n <= ?n' =>
    repeat match goal with
    | H : value_under n _ |- _ => apply (under_mono _ _ _ L) in H
    | H : rv_under n _ |- _ => apply (rv_mono _ _ _ L) in H
    | H : rvs_under n _ |- _ => apply (rvs_mono _ _ _ L) in H
    | H : values_under n _ |- _ => apply (values_mono _ _ _ L) in H
    | H : rows_under n _ |- _ => apply (rows_mono _ _ _ L) in H
    | H : map_under n _ |- _ => apply (map_mono _ _ _ L) in H
    | H : control_under n _ |- _ => apply (control_mono _ _ _ L) in H
    | H : keeps_from n _ _ |- _ => apply (keeps_weaken _ _ _ _ _ L) in H
    | H : keeps_after n _ _ _ |- _ => apply (keeps_after_weaken _ _ _ _ _ _ _ L) in H
    | H : forall _, keeps_from n _ _ |- _ => apply (keeps_all_weaken _ _ _ _ _ _ L) in H
    | H : anything _ _ |- _ => clear H
    end
  end.
Ltac under_tac :=
  repeat (first
    [ exact I
    | assumption
    | match goal with
      | |- Forall _ ?l => match goal with
          | H : value_under _ (VVec _ l) |- _ => apply under_vec in H
          | H : value_under _ (VInit l) |- _ => apply under_init in H
          | H : value_under _ (VMap _ _ _ l) |- _ => apply under_map in H
          | H : value_under _ (VObj _ l) |- _ => apply under_obj in H
          end
      end
    | lazymatch goal with
      | |- anything _ _ => exact I
      | |- rv_under _ (RVal _) => cbn [rv_under]
      | |- rv_under _ (RLoc _) => exact I
      | |- rv_under _ (RMove _) => exact I
      | |- control_under _ (CReturn _) => cbn [control_under]
      | |- control_under _ CNext => exact I
      | |- control_under _ CBreak => exact I
      | |- control_under _ CContinue => exact I
      | |- map_under _ _ => unfold map_under; cbn [snd]
      | |- layout_free _ => eassumption
      | |- value_under _ (moved_from _) => apply under_moved_from
      | |- value_under ?n (VOpt _ (Some ?x)) => change (value_under n x)
      | |- value_under ?n (VExp _ _ _ ?x) => change (value_under n x)
      | |- value_under ?n (VUnexpected ?x) => change (value_under n x)
      | |- value_under ?n (VAlt _ ?x) => change (value_under n x)
      | |- value_under ?n (VUniq (Some ?x)) => change (value_under n x)
      | |- value_under _ (VObj _ _) => apply under_obj
      | |- value_under _ (VPair _ _) => apply under_obj
      | |- value_under _ (VVec _ _) => apply under_vec
      | |- value_under _ (VInit _) => apply under_init
      | |- value_under _ (VMap _ _ _ _) => apply under_map
      | |- value_under _ ?w =>
          first [ apply under_free; intros; reflexivity
                | match goal with E : coerce _ _ _ _ = Some w |- _ => eapply coerce_under; [eassumption | exact E |] end
                | match goal with E : adapt _ _ _ = Some w |- _ => eapply adapt_under; [eassumption | exact E |] end
                | match goal with E : blank _ _ _ = Some w |- _ => apply under_zero; eapply blank_free; [eassumption | exact E] end
                | match goal with E : fresh _ _ _ = Some w |- _ => apply under_zero; eapply fresh_free; [eassumption | exact E] end
                | match goal with H : value_under ?m w |- _ => apply (under_mono m); [lia | exact H] end ]
      | |- values_under _ _ => unfold values_under
      | |- rvs_under _ _ => unfold rvs_under
      | |- rows_under _ _ => unfold rows_under
      | |- Forall _ [] => constructor
      | |- Forall _ (_ :: _) => constructor
      | |- Forall _ (_ ++ _) => apply Forall_app; split
      | |- Forall _ (insert_at _ _ _) => unfold insert_at
      | |- Forall _ (remove_at _ _) => unfold remove_at
      | |- Forall _ (firstn _ _) => apply forall_firstn
      | |- Forall _ (skipn _ _) => apply forall_skipn
      | |- Forall _ (removelast _) => apply forall_removelast
      | |- _ /\ _ => split
      | |- ?f ?x => progress cbv beta
      end ]).
Ltac unpack :=
  repeat match goal with
  | H : rvs_under ?n (_ :: ?l) |- _ => let A := fresh "H" in apply Forall_cons_iff in H as [A H]; change (rvs_under n l) in H
  | H : values_under ?n (_ :: ?l) |- _ => let A := fresh "H" in apply Forall_cons_iff in H as [A H]; change (values_under n l) in H
  | H : rv_under _ (RVal _) |- _ => cbn [rv_under] in H
  | H : rv_under _ (RLoc _) |- _ => clear H
  | H : rv_under _ (RMove _) |- _ => clear H
  end.
Ltac apply_any := fail.
Ltac destruct_x x := tryif is_var x then destruct x else (let E := fresh "E" in destruct x eqn:E).
Ltac bind_tac :=
  lazymatch goal with |- keeps_from ?n ?P (@chain ?A ?B ?m ?k) =>
    let U := pred_of A in
    apply (keeps_chain A B n U P m k);
    [ | let n' := fresh "n" in let a := fresh "a" in let L := fresh "L" in let H := fresh "H" in
        intros n' a L H; lift L ]
  end.
(* A continuation the lemma was given, at a later counter. *)
Ltac given :=
  match goal with
  | K : keeps_after ?n0 _ _ ?k |- keeps_from ?n _ (?k ?a) => apply K; [lia | under_tac]
  | K : forall _, keeps_from ?n0 _ (?k _) |- keeps_from ?n _ (?k ?a) =>
      apply (keeps_weaken _ n0 n); [lia | apply K]
  end.
Ltac keep_base :=
  lazymatch goal with
  | |- forall _, _ => intro
  | |- keeps_from _ _ (chain _ _) => bind_tac
  | |- keeps_from _ _ (with_cell _ _) => apply keeps_cell
  | |- keeps_from _ _ (ret _) => apply keeps_ret; [solve [eauto with tokens] | ]
  | |- keeps_from _ _ (of_option _) =>
      apply keeps_of_option; [solve [eauto with tokens] | let a := fresh "a" in let E := fresh "E" in intros a E]
  | |- keeps_from _ _ (store _ _ _) => apply keeps_store
  | |- keeps_from _ _ (catching _ _) => apply keeps_catching
  | |- keeps_from _ _ (quiet _) => apply keeps_quiet
  | |- keeps_from _ _ (let _ := _ in _) => cbv zeta
  | |- keeps_from _ _ (match ?x with _ => _ end) => destruct_x x
  | |- keeps_from _ _ (if ?b then _ else _) => destruct_x b
  | |- keeps_from _ _ _ => first [solve [eauto 3 with tokens] | given | apply_any]
  | |- keeps_after _ _ _ _ =>
      let n' := fresh "n" in let a := fresh "a" in let L := fresh "L" in let H := fresh "H" in intros n' a L H; lift L
  | |- _ => under_tac
  end.

Ltac keep := repeat (cbv beta iota zeta; unpack; first [assumption | keep_base]).

Section ImportedTokens.
Context {basis : token_basis}.
Lemma keeps_store_now : forall n, keeps_from n anything store_now.
Proof. intros n d s o L S E. injection E as <-. split; [exact (later_refl s S) | exact I]. Qed.
End ImportedTokens.
#[export] Hint Resolve keeps_store_now : tokens.

Section Library.
Context {basis : token_basis}.
Variable refuse : platform.
Variable layout : sym -> option (list (sym * rty * option value)).
Hypothesis free : layout_free layout.

Lemma keeps_read : forall n r, rv_under n r -> keeps_from n value_under (read r).
Proof. intros n r H. unfold read. keep. Qed.
Lemma keeps_located : forall A n (P : nat -> A -> Prop) r k, rv_under n r -> (forall p, keeps_from n P (k p)) ->
  keeps_from n P (located r k).
Proof. intros A n P r k H K. unfold located. keep. Qed.
Lemma keeps_copy : forall n v, value_under n v -> keeps_from n value_under (copy refuse v).
Proof. intros n v H. unfold copy. keep. Qed.
#[local] Hint Resolve keeps_read keeps_copy : tokens.
Lemma keeps_obtain : forall n r, rv_under n r -> keeps_from n value_under (obtain refuse r).
Proof. intros n r H. unfold obtain. keep. Qed.
#[local] Hint Resolve keeps_obtain : tokens.
Ltac apply_any ::= first [apply keeps_copy | apply keeps_obtain | apply keeps_read].

Lemma keeps_spanned : forall A n (P : nat -> A -> Prop) r k, rv_under n r -> keeps_after n rv_under P k ->
  keeps_from n P (spanned r k).
Proof. intros A n P r k H K. unfold spanned. keep. Qed.
Lemma keeps_initialize : forall n t v, value_under n v -> keeps_from n value_under (initialize refuse layout t v).
Proof.
  intros n t v H. unfold initialize. keep.
  all: apply under_map in H0; unfold rows_under, values_under in *; rewrite Forall_map;
    eapply Forall_impl; [|exact H0]; intros r [A B]; apply under_obj; repeat constructor; assumption.
Qed.
#[local] Hint Resolve keeps_initialize : tokens.
Lemma keeps_into : forall n t r, rv_under n r -> keeps_from n value_under (into refuse layout t r).
Proof. intros n t r H. unfold into. keep. Qed.
Lemma keeps_reference : forall A n (P : nat -> A -> Prop) t r k, rv_under n r -> (forall p, keeps_from n P (k p)) ->
  keeps_from n P (bind_reference refuse layout t r k).
Proof. intros A n P t r k H K. unfold bind_reference. keep. Qed.
Lemma keeps_store_converted : forall n p v, value_under n v -> keeps_from n anything (store_converted layout p v).
Proof. intros n p v H. unfold store_converted. keep. Qed.
#[local] Hint Resolve keeps_into keeps_store_converted : tokens.
Lemma keeps_assign_from : forall n p r, rv_under n r -> keeps_from n rv_under (assign_from refuse layout p r).
Proof. intros n p r H. unfold assign_from. keep. Qed.
Lemma keeps_truthy : forall n v, keeps_from n anything (truthy v).
Proof. intros n v. unfold truthy. keep. Qed.
Lemma keeps_integer : forall n o, keeps_from n value_under (integer o).
Proof. intros n o. unfold integer. keep. Qed.
Lemma keeps_order_int : forall n k x l y, keeps_from n value_under (order_int k x l y).
Proof. intros. unfold order_int. keep. Qed.
Lemma keeps_same_pointer : forall n a b, keeps_from n anything (same_pointer a b).
Proof. intros. unfold same_pointer. keep. Qed.
#[local] Hint Resolve keeps_truthy keeps_integer keeps_order_int keeps_same_pointer : tokens.
Lemma keeps_equality : forall n x y, keeps_from n anything (equality x y).
Proof. intros. unfold equality. keep. Qed.
#[local] Hint Resolve keeps_equality : tokens.
Lemma keeps_binary : forall n op x y, keeps_from n value_under (binary refuse op x y).
Proof. intros. unfold binary. destruct op; keep. Qed.
#[local] Hint Resolve keeps_binary : tokens.
Lemma keeps_compound : forall n op p r, rv_under n r -> keeps_from n rv_under (compound refuse layout op p r).
Proof. intros. unfold compound. keep. Qed.
Lemma keeps_prefix_unary : forall n op v, keeps_from n value_under (prefix_unary op v).
Proof. intros. unfold prefix_unary. keep. Qed.
Lemma keeps_cast : forall n t v, keeps_from n value_under (cast t v).
Proof. intros. unfold cast. keep. Qed.
Lemma keeps_pointee : forall n r, rv_under n r -> keeps_from n anything (pointee r).
Proof. intros. unfold pointee. keep. Qed.
Lemma keeps_subscript : forall n r i, rv_under n r -> keeps_from n rv_under (subscript r i).
Proof. intros. unfold subscript. keep. Qed.
Lemma keeps_holds : forall n t r, rv_under n r -> keeps_from n anything (holds t r).
Proof. intros. unfold holds. keep. Qed.
Lemma keeps_get_if : forall n t r, rv_under n r -> keeps_from n rv_under (get_if t r).
Proof. intros. unfold get_if. keep. Qed.
Lemma keeps_get_alternative : forall n t r, rv_under n r -> keeps_from n rv_under (get_alternative t r).
Proof. intros. unfold get_alternative. keep. Qed.
Lemma keeps_visit : forall A n (P : nat -> A -> Prop) f r, rv_under n r -> (forall p, keeps_from n P (f p)) ->
  keeps_from n P (visit f r).
Proof. intros A n P f r H K. unfold visit. apply keeps_located; [exact H|]. keep. Qed.
#[local] Hint Resolve keeps_assign_from keeps_compound keeps_prefix_unary keeps_cast keeps_pointee keeps_subscript keeps_holds
  keeps_get_if keeps_get_alternative : tokens.
Ltac apply_any ::= first [apply keeps_copy | apply keeps_obtain | apply keeps_read | apply keeps_located | apply keeps_spanned
  | apply keeps_initialize | apply keeps_into | apply keeps_reference | apply keeps_store_converted | apply keeps_assign_from
  | apply keeps_compound | apply keeps_pointee | apply keeps_subscript | apply keeps_holds | apply keeps_get_if
  | apply keeps_get_alternative | apply keeps_visit].

(* Maps, over an order that keeps tokens. *)
Definition order_keeps (less : precedes) : Prop :=
  forall n a b, value_under n a -> value_under n b -> keeps_from n anything (less a b).
Lemma natural_keeps : order_keeps natural_order.
Proof. intros n a b _ _. unfold natural_order. keep. Qed.
Lemma keeps_position : forall less key rows i n, order_keeps less -> value_under n key -> rows_under n rows ->
  keeps_from n anything (position less key rows i).
Proof.
  intros less key rows. induction rows as [|[k v] rows IH]; intros i n O K R; cbn [position]; [keep|].
  apply Forall_cons_iff in R as [[Rk _] R]. cbn [fst] in Rk. change (rows_under n rows) in R.
  apply (keeps_chain _ _ n anything); [apply O; assumption|]. intros n' b L _. lift L.
  destruct b; [apply IH; assumption|]. apply (keeps_chain _ _ n' anything); [apply O; assumption|]. intros n'' c L' _. keep.
Qed.
Lemma keeps_as_map : forall n p, keeps_from n map_under (as_map p).
Proof. intros. unfold as_map. keep. Qed.
Lemma keeps_iterator : forall n p i, keeps_from n value_under (iterator p i).
Proof. intros. unfold iterator. keep. Qed.
#[local] Hint Resolve keeps_position keeps_as_map keeps_iterator natural_keeps : tokens.
Lemma keeps_map_emplace : forall n less p key row, order_keeps less -> value_under n key -> keeps_from n value_under row ->
  keeps_from n rv_under (map_emplace refuse layout less p key row).
Proof. intros. unfold map_emplace. keep. Qed.
Lemma keeps_map_subscript : forall n less p key, order_keeps less -> value_under n key ->
  keeps_from n rv_under (map_subscript refuse layout less p key).
Proof. intros. unfold map_subscript. keep. Qed.
Lemma keeps_map_find : forall n less p key, order_keeps less -> value_under n key -> keeps_from n rv_under (map_find layout less p key).
Proof. intros. unfold map_find. keep. Qed.
Lemma keeps_map_erase : forall n less p key, order_keeps less -> value_under n key -> keeps_from n rv_under (map_erase layout less p key).
Proof. intros. unfold map_erase. keep. Qed.
(* Maps ordered by a comparison of the program, searched as the platform
   names, over a comparison that keeps tokens. *)
Definition order_keeps_at (less : precedes_at) : Prop :=
  forall n a b, rv_under n a -> rv_under n b -> keeps_from n anything (less a b).
Lemma keeps_turn_digit : forall n, keeps_from n anything (turn_digit refuse).
Proof. intros n d s o L S E. unfold turn_digit in E. injection E as <-. split; [exact (later_tick s S) | exact I]. Qed.
Lemma keeps_consult : forall rows n, keeps_from n anything (consult refuse rows).
Proof.
  intros rows. unfold consult. generalize (code_width rows) 0. intros count.
  induction count as [|count IH]; intros said n; cbn [turn_number].
  - apply keeps_ret; [apply mono_anything | exact I].
  - apply (keeps_chain _ _ n anything); [apply keeps_turn_digit|]. intros n' c L _. apply IH.
Qed.
Lemma keeps_directed : forall rows ask fuel spare b n, (forall q, keeps_from n anything (ask q)) ->
  keeps_from n anything (directed refuse rows ask fuel spare b).
Proof.
  intros rows ask fuel. induction fuel as [|fuel IH]; intros spare b n A; cbn [directed]; [apply keeps_undefined|].
  destruct (inconsistent b); [apply keeps_undefined|].
  apply (keeps_chain _ _ n anything); [apply keeps_consult|]. intros n' c L _. cbv zeta.
  assert (A' : forall q, keeps_from n' anything (ask q)) by (intros q; exact (keeps_weaken _ _ _ _ _ L (A q))).
  assert (Put : forall q spare', keeps_from n' anything (a <- ask q ; directed refuse rows ask fuel spare' (learn q a b))).
  { intros q spare'. apply (keeps_chain _ _ n' anything); [apply A'|]. intros n'' a L' _. apply IH.
    intros q'. exact (keeps_weaken _ _ _ _ _ L' (A' q')). }
  assert (Done : keeps_from n' anything (ret b)) by (apply keeps_ret; [apply mono_anything | exact I]).
  destruct (question_of rows c) as [q|].
  - destruct (unanswered q b); [apply Put|]. destruct spare as [|less]; [|apply Put]. destruct (pinned b); [exact Done | apply Put].
  - destruct (pinned b); [exact Done | apply Put].
Qed.
Lemma keeps_sought : forall rows ask n, (forall q, keeps_from n anything (ask q)) ->
  keeps_from n anything (sought refuse rows ask).
Proof.
  intros rows ask n A. unfold sought.
  destruct (Nat.eqb rows 0); [apply keeps_ret; [apply mono_anything | exact I] | apply keeps_directed, A].
Qed.
Lemma keeps_again : forall rows ask b n, (forall q, keeps_from n anything (ask q)) ->
  keeps_from n anything (again refuse rows ask b).
Proof.
  intros rows ask b n A. unfold again.
  destruct (Nat.eqb rows 0); [apply keeps_ret; [apply mono_anything | exact I] | apply keeps_directed, A].
Qed.
Lemma keeps_ask_row : forall less p key q n, order_keeps_at less -> rv_under n key -> keeps_from n anything (ask_row less p key q).
Proof.
  intros less p key q n O K. unfold ask_row. apply (keeps_chain _ _ n anything); [apply keeps_part|]. intros n' r L _.
  apply (rv_mono _ _ _ L) in K. destruct q; apply O; first [exact K | exact I].
Qed.
Lemma keeps_find_row : forall less p key rows n, order_keeps_at less -> rv_under n key ->
  keeps_from n anything (find_row refuse less p key rows).
Proof.
  intros less p key rows n O K. unfold find_row. apply (keeps_chain _ _ n anything).
  - apply keeps_sought. intros q. apply keeps_ask_row; assumption.
  - intros n' b L _. apply keeps_ret; [apply mono_anything | exact I].
Qed.
(* The body gets the key as it was given or as an object to move from: no
   value. *)
Lemma keeps_keyed : forall A n (P : nat -> A -> Prop) k a body, rv_under n a ->
  (forall r q, rv_under n r -> keeps_from n P (body r q)) -> keeps_from n P (keyed layout k a body).
Proof.
  intros A n P k a body H B. unfold keyed. destruct a as [v|q|q].
  - cbn [rv_under] in H. apply (keeps_chain _ _ n value_under).
    + apply keeps_of_option; [apply mono_value | intros w E; eapply coerce_under; [exact free | exact E | exact H]].
    + intros n' w L W. apply keeps_cell; [exact W | intros q; exact (keeps_weaken _ _ _ _ _ L (B (RMove q) q I))].
  - apply (keeps_chain _ _ n value_under); [apply keeps_load|]. intros n' v L _.
    destruct (has_type k v); [exact (keeps_weaken _ _ _ _ _ L (B (RLoc q) q I)) | apply keeps_undefined].
  - apply (keeps_chain _ _ n value_under); [apply keeps_load|]. intros n' v L _.
    destruct (has_type k v); [exact (keeps_weaken _ _ _ _ _ L (B (RMove q) q I)) | apply keeps_undefined].
Qed.
Lemma keeps_compared_find : forall n less p a, order_keeps_at less -> rv_under n a ->
  keeps_from n rv_under (compared_find refuse layout less p a).
Proof.
  intros n less p a O H. unfold compared_find. apply (keeps_chain _ _ n map_under); [apply keeps_as_map|].
  intros n' [[[o k] w] rows] L _. apply keeps_keyed; [exact (rv_mono _ _ _ L H)|]. intros _ q _.
  apply (keeps_chain _ _ n' anything); [apply keeps_find_row; [exact O | exact I]|]. intros n'' at_ L' _.
  apply (keeps_chain _ _ n'' value_under); [apply keeps_iterator|]. intros n3 it L3 It.
  apply keeps_ret; [apply mono_rv | exact It].
Qed.
Lemma keeps_compared_emplace : forall n less p a row, order_keeps_at less -> rv_under n a -> keeps_from n value_under row ->
  keeps_from n rv_under (compared_emplace refuse layout less p a row).
Proof.
  intros n less p a row O H R. unfold compared_emplace. apply (keeps_chain _ _ n map_under); [apply keeps_as_map|].
  intros n' [[[o k] w] rows] L Rows. unfold map_under in Rows. cbn [snd] in Rows.
  apply keeps_keyed; [exact (rv_mono _ _ _ L H)|]. intros key q Key.
  apply (keeps_chain _ _ n' anything); [apply keeps_find_row; [exact O | exact I]|]. intros n'' at_ L' _.
  apply (keeps_weaken _ _ _ _ _ L) in R. lift L'. keep.
  apply keeps_again. intros q'. apply keeps_ask_row; [exact O | under_tac].
Qed.
Lemma keeps_observe : forall n m v, keeps_from n value_under (observe m v).
Proof. intros. unfold observe. destruct m; keep. Qed.
#[local] Hint Resolve keeps_observe : tokens.
Lemma keeps_append : forall n p row, (forall t, keeps_from n value_under (row t)) -> keeps_from n rv_under (append refuse p row).
Proof. intros n p row R. unfold append. keep. Qed.
Ltac apply_any ::= first [apply keeps_copy | apply keeps_obtain | apply keeps_read | apply keeps_located | apply keeps_spanned
  | apply keeps_initialize | apply keeps_into | apply keeps_reference | apply keeps_store_converted | apply keeps_assign_from
  | apply keeps_compound | apply keeps_pointee | apply keeps_subscript | apply keeps_holds | apply keeps_get_if
  | apply keeps_get_alternative | apply keeps_visit | apply keeps_position | apply keeps_map_emplace | apply keeps_map_subscript
  | apply keeps_map_find | apply keeps_map_erase | apply keeps_compared_find | apply keeps_compared_emplace | apply keeps_append].
Lemma keeps_call_method : forall n m r rs, rv_under n r -> rvs_under n rs -> keeps_from n rv_under (call_method refuse layout m r rs).
Proof. intros n m r rs H Hs. unfold call_method. destruct m; destruct rs as [|a [|b [|c rs]]]; keep. Qed.
Lemma keeps_to_string : forall n v, keeps_from n value_under (to_string refuse v).
Proof. intros. unfold to_string. keep. Qed.
Lemma keeps_make_unique : forall n t r, rv_under n r -> keeps_from n value_under (make_unique refuse layout t r).
Proof. intros. unfold make_unique. keep. Qed.
Lemma keeps_ordering : forall n f v, keeps_from n value_under (ordering f v).
Proof. intros. unfold ordering. keep. Qed.
Lemma keeps_bit_width : forall n v, keeps_from n value_under (bit_width v).
Proof. intros. unfold bit_width. keep. Qed.
Lemma keeps_limit_max : forall n t, keeps_from n value_under (limit_max t).
Proof. intros. unfold limit_max. keep. Qed.
Lemma keeps_extremum : forall n l x y, keeps_from n value_under (extremum l x y).
Proof. intros. unfold extremum. keep. Qed.
Lemma keeps_overflowing : forall n o a b c, keeps_from n value_under (overflowing o a b c).
Proof. intros. unfold overflowing. keep. Qed.
Lemma keeps_swap : forall n a b, keeps_from n rv_under (swap a b).
Proof. intros. unfold swap. keep. Qed.
#[local] Hint Resolve keeps_call_method keeps_to_string keeps_ordering keeps_bit_width keeps_limit_max keeps_extremum
  keeps_overflowing keeps_swap : tokens.
Lemma keeps_merged : forall less p q fuel i j xs ys n, (forall n a b, keeps_from n anything (less a b)) ->
  values_under n xs -> values_under n ys -> keeps_from n values_under (merged fuel less p q i j xs ys).
Proof.
  intros less p q fuel. induction fuel as [|fuel IH]; intros i j xs ys n Lt X Y; cbn [merged]; [keep|].
  destruct xs as [|x xs]; [keep|]. destruct ys as [|y ys]; [keep|]. keep.
  - apply IH; [exact Lt | under_tac | under_tac].
  - apply IH; [exact Lt | under_tac | under_tac].
Qed.
Lemma keeps_push_all : forall p xs n, values_under n xs -> keeps_from n anything (push_all refuse p xs).
Proof.
  intros p xs. induction xs as [|x xs IH]; intros n H; cbn [push_all]; keep.
Qed.
(* The test of a merge ends in the state it started from: no token is made,
   whatever its comparisons do. *)
Lemma keeps_as_found : forall t n, NativeCxxSortedMerge.as_found t -> keeps_from n anything t.
Proof.
  intros t n T d s o L S E. destruct (T _ _ _ E) as [->|[->| ->]]; cbn [kept]; [|exact I | exact I].
  split; [apply later_refl, S | exact I].
Qed.
Lemma keeps_sorted_range : forall less p k n, keeps_from n anything (sorted_range less p k).
Proof. intros less p k n. apply keeps_as_found, NativeCxxSortedMerge.sorted_range_leaves. Qed.
Ltac apply_any ::= first [apply keeps_copy | apply keeps_obtain | apply keeps_read | apply keeps_located | apply keeps_spanned
  | apply keeps_initialize | apply keeps_into | apply keeps_reference | apply keeps_store_converted | apply keeps_assign_from
  | apply keeps_compound | apply keeps_pointee | apply keeps_subscript | apply keeps_holds | apply keeps_get_if
  | apply keeps_get_alternative | apply keeps_visit | apply keeps_position | apply keeps_map_emplace | apply keeps_map_subscript
  | apply keeps_map_find | apply keeps_map_erase | apply keeps_compared_find | apply keeps_compared_emplace
  | apply keeps_append | apply keeps_call_method | apply keeps_make_unique
  | apply keeps_merged | apply keeps_push_all | apply keeps_sorted_range].
Lemma keeps_merge : forall n less a b out, (forall n a b, keeps_from n anything (less a b)) ->
  keeps_from n rv_under (merge refuse less a b out).
Proof. intros n less a b out Lt. unfold merge. keep. Qed.
End Library.
#[export] Hint Resolve keeps_read keeps_copy keeps_obtain keeps_initialize keeps_into keeps_store_converted keeps_truthy
  keeps_integer keeps_order_int keeps_same_pointer keeps_equality keeps_binary keeps_assign_from keeps_compound keeps_prefix_unary
  keeps_cast keeps_pointee keeps_subscript keeps_holds keeps_get_if keeps_get_alternative keeps_position keeps_as_map
  keeps_iterator natural_keeps keeps_observe keeps_call_method keeps_to_string keeps_ordering keeps_bit_width keeps_limit_max
  keeps_extremum keeps_overflowing keeps_swap : tokens.

Section ImportedTokens.
Context {basis : token_basis}.

(* ------------------------------------------------------------------------ *)
(* Control.                                                                  *)

Lemma keeps_repeat_at : forall turns c b t n, keeps_from n anything c -> keeps_from n control_under b ->
  keeps_from n control_under t -> keeps_from n control_under (repeat_at turns c b t).
Proof.
  induction turns as [|turns IH]; intros c b t n C B T; cbn [repeat_at]; [keep|]. keep.
  all: apply IH; assumption.
Qed.
Lemma keeps_repeat : forall c b t n, keeps_from n anything c -> keeps_from n control_under b ->
  keeps_from n control_under t -> keeps_from n control_under (repeat c b t).
Proof. intros c b t n C B T d s o L S E. exact (keeps_repeat_at d c b t n C B T d s o L S E). Qed.
Lemma keeps_for_each : forall ps b n, (forall p, keeps_from n control_under (b p)) -> keeps_from n control_under (for_each ps b).
Proof. intros ps b. induction ps as [|p ps IH]; intros n B; cbn [for_each]; keep. all: apply IH; intros q; apply (keeps_weaken _ n); [assumption | apply B]. Qed.
Lemma keeps_span_places : forall n p f c, keeps_from n anything (span_places p f c).
Proof. intros. unfold span_places. keep. Qed.
End ImportedTokens.
#[export] Hint Resolve keeps_span_places : tokens.

Section ImportedTokens.
Context {basis : token_basis}.
Lemma keeps_elements : forall n r, keeps_from n anything (elements r).
Proof. intros. unfold elements. keep. Qed.
Lemma keeps_members_of : forall n p, keeps_from n anything (members_of p).
Proof. intros. unfold members_of. keep. Qed.
Lemma keeps_then : forall n m k, keeps_from n control_under m -> keeps_from n control_under k -> keeps_from n control_under (then_ m k).
Proof. intros n m k M K. unfold then_. keep. Qed.
Lemma keeps_groups : forall gs n, Forall (keeps_from n control_under) gs -> keeps_from n control_under (run_groups gs).
Proof.
  intros gs. induction gs as [|g gs IH]; intros n G; cbn [run_groups]; [keep|].
  apply Forall_cons_iff in G as [G1 G2]. keep. apply IH. eapply Forall_impl; [|exact G2]. intros m. apply keeps_weaken. lia.
Qed.
Lemma select_forall : forall (P : exec control -> Prop) v groups gs, select v groups = Some gs -> Forall P (map snd groups) -> Forall P gs.
Proof.
  intros P v groups. induction groups as [|[ls g] groups IH]; intros gs E F; cbn [select] in E; [discriminate|].
  cbn [map snd] in F. destruct (existsb _ ls); [injection E as <-; exact F|]. apply Forall_cons_iff in F as [_ F]. exact (IH gs E F).
Qed.
Lemma select_default_forall : forall (P : exec control -> Prop) groups, Forall P (map snd groups) -> Forall P (select_default groups).
Proof.
  intros P groups. induction groups as [|[ls g] groups IH]; intros F; cbn [select_default]; [constructor|].
  cbn [map snd] in F. destruct (existsb _ ls); [exact F|]. apply Forall_cons_iff in F as [_ F]. exact (IH F).
Qed.
Lemma keeps_switch : forall n v groups, Forall (keeps_from n control_under) (map snd groups) ->
  keeps_from n control_under (switch v groups).
Proof.
  intros n v groups G. unfold switch. destruct (select v groups) as [gs|] eqn:E; apply keeps_groups;
    [exact (select_forall _ _ _ _ E G) | exact (select_default_forall _ _ G)].
Qed.
End ImportedTokens.
#[export] Hint Resolve keeps_elements keeps_members_of : tokens.

(* ------------------------------------------------------------------------ *)
(* Operands.                                                                 *)

(* An operand whose evaluation and whose objects moved from keep tokens. *)
Section ImportedTokens.
Context {basis : token_basis}.
Definition keeps_always {A} (P : nat -> A -> Prop) (m : exec A) : Prop := forall n, keeps_from n P m.
Definition operand_keeps (u : operand) : Prop := keeps_always rv_under (act u) /\ Forall (keeps_always rv_under) (spent u).
Definition trial_keeps (x : list (exec rv) * operand) : Prop := Forall (keeps_always rv_under) (fst x) /\ operand_keeps (snd x).

Lemma keeps_places_named : forall ms n, Forall (keeps_always rv_under) ms -> keeps_from n anything (places_named ms).
Proof.
  intros ms. induction ms as [|m ms IH]; intros n F; cbn [places_named]; [keep|].
  apply Forall_cons_iff in F as [F1 F2]. apply (keeps_chain _ _ n rv_under); [apply F1|]. intros n' r L _. keep. all: apply IH, F2.
Qed.
Lemma without_under : forall ps M N n, without ps M = Some N -> heap_under n M -> heap_under n N /\ frame N = frame M.
Proof.
  intros ps. induction ps as [|p ps IH]; intros M N n E H; cbn [without] in E; [injection E as <-; split; [exact H | reflexivity]|].
  destruct (assign false M p VMoved) as [M1|] eqn:A; [|discriminate].
  destruct (IH M1 N n E (heap_assign _ _ _ _ _ _ A H (under_free n VMoved (fun _ => eq_refl)))) as [H1 F1].
  split; [exact H1 | rewrite F1; exact (frame_assign _ _ _ _ _ A)].
Qed.
Lemma keeps_take_away : forall n ps, keeps_from n anything (take_away ps).
Proof.
  intros n ps d s o L S E. unfold take_away in E. destruct (without ps (memory s)) as [M|] eqn:W; injection E as <-; [|exact I].
  destruct (without_under _ _ _ _ W S) as [H F]. split; [|exact I]. split; [exact H | split; [cbn; lia | exact F]].
Qed.
Lemma keeps_steady : forall n ps M, keeps_from n anything (steady ps M).
Proof.
  intros n ps M d s o L S E. unfold steady in E. injection E as <-.
  destruct (without ps M), (without ps (memory s)); try exact I. destruct (heap_same _ _); [split; [exact (later_refl s S) | exact I] | exact I].
Qed.
Lemma keeps_read_whole : forall n r, keeps_from n anything (read_whole r).
Proof.
  intros n r d s o L S E. unfold read_whole in E. injection E as <-.
  destruct (readable _ r); [split; [exact (later_refl s S) | exact I] | exact I].
Qed.
End ImportedTokens.
#[export] Hint Resolve keeps_places_named keeps_take_away keeps_steady keeps_read_whole : tokens.
Section ImportedTokens.
Context {basis : token_basis}.
Lemma keeps_watched : forall n u, operand_keeps u -> keeps_from n rv_under (watched u).
Proof. intros n u [A S]. unfold watched. keep. Qed.
End ImportedTokens.
#[export] Hint Resolve keeps_watched : tokens.
Section ImportedTokens.
Context {basis : token_basis}.
Lemma keeps_alone : forall n ms u, Forall (keeps_always rv_under) ms -> operand_keeps u -> keeps_from n anything (alone ms u).
Proof. intros n ms u F U. unfold alone. keep. Qed.
Lemma keeps_attempt : forall n ms u, Forall (keeps_always rv_under) ms -> operand_keeps u -> keeps_from n anything (attempt ms u).
Proof. intros n ms u F U. unfold attempt. pose proof (keeps_alone n ms u F U). pose proof U as [A S]. keep. Qed.
Lemma keeps_in_turn : forall A c us n (P : nat -> A -> Prop) k, Forall operand_keeps us -> keeps_after n rvs_under P k ->
  keeps_from n P (in_turn c us k).
Proof.
  intros A c us. induction us as [|u us IH]; intros n P k F K; cbn [in_turn].
  - apply K; [lia | constructor].
  - apply Forall_cons_iff in F as [[U1 U2] F]. apply (keeps_chain _ _ n rv_under).
    + destruct c; [destruct (kind u)|]; first [apply U1 | apply keeps_watched; split; assumption].
    + intros n' r L R. apply IH; [exact F|]. intros n'' rs L' Rs. apply K; [lia|]. constructor; [eapply rv_mono; [|exact R]; lia | exact Rs].
Qed.
Lemma keeps_tried : forall A E us n (P : nat -> A -> Prop) k, Forall trial_keeps us -> keeps_from n P k ->
  keeps_from n P (tried E us k).
Proof.
  intros A E us n P k F K d s o L S R. unfold tried in R. destruct (nth_error us (turn E (next s))) as [[ms u]|] eqn:N;
    [|exact (K d s o L S R)].
  destruct (nth_error_forall _ _ _ _ _ N F) as [Fm Fu]. cbn [fst snd] in Fm, Fu.
  pose proof (keeps_attempt n ms u Fm Fu d s) as T. destruct (attempt ms u d s) as [[t x|t e| |]|]; try discriminate.
  - exact (K d s o L S R).
  - injection R as <-. exact (T _ L S eq_refl).
  - injection R as <-. exact I.
  - injection R as <-. exact I.
Qed.
Lemma joined_forall : forall X (P : X -> Prop) xs ys, Forall P xs -> Forall P ys -> Forall P (joined xs ys).
Proof. intros X P xs ys F G. induction F as [|x xs H F IH]; cbn [joined]; [exact G | constructor; assumption]. Qed.
Lemma all_spent_keeps : forall us, Forall operand_keeps us -> Forall (keeps_always rv_under) (all_spent us).
Proof. intros us F. induction F as [|u us [_ S] F IH]; cbn [all_spent]; [constructor | apply joined_forall; assumption]. Qed.
Lemma trials_after_keep : forall fixed us before acted, Forall operand_keeps us -> Forall (keeps_always rv_under) before ->
  Forall trial_keeps (trials_after fixed before acted us).
Proof.
  intros fixed us. induction us as [|u us IH]; intros before acted F B; cbn [trials_after]; [constructor|].
  apply Forall_cons_iff in F as [U F]. pose proof U as [_ Su]. cbv zeta.
  assert (O : Forall (keeps_always rv_under) (joined before (if fixed then [] else all_spent us)))
    by (apply joined_forall; [exact B | destruct fixed; [constructor | apply all_spent_keeps, F]]).
  apply joined_forall; [|apply IH; [exact F | apply joined_forall; assumption]].
  revert O. generalize (joined before (if fixed then [] else all_spent us)) as l. intros l O.
  destruct (kind u), l as [|x l]; try destruct acted; try destruct fixed;
    first [solve [constructor] | constructor; [split; [first [exact O | constructor] | exact U] | constructor]].
Qed.
Lemma keeps_spread : forall A X (us : list X) n (P : nat -> A -> Prop) k rs, keeps_after n rvs_under P k -> rvs_under n rs ->
  keeps_from n P (spread us k rs).
Proof.
  intros A X us. induction us as [|u us IH]; intros n P k [|r rs] K H; cbn [spread]; try apply keeps_undefined.
  - apply K; [lia | exact H].
  - apply Forall_cons_iff in H as [H1 H2]. apply IH; [|exact H2]. intros n' qs L Q. apply K; [exact L|].
    constructor; [eapply rv_mono; [exact L | exact H1] | exact Q].
Qed.
Definition got_under (n : nat) (got : list (nat * rv)) : Prop := Forall (fun x => rv_under n (snd x)) got.
Lemma got_mono : forall n n' got, n <= n' -> got_under n got -> got_under n' got.
Proof. intros n n' got L H. eapply Forall_impl; [|exact H]. intros x. apply rv_mono, L. Qed.
Lemma keeps_each : forall A us got n (P : nat -> A -> Prop) k, Forall (fun x => operand_keeps (snd x)) us -> got_under n got ->
  keeps_after n got_under P k -> keeps_from n P (each us got k).
Proof.
  intros A us. induction us as [|[i u] us IH]; intros got n P k F G K; cbn [each]; [apply K; [lia | exact G]|].
  apply Forall_cons_iff in F as [[U1 _] F]. cbn [snd] in U1. apply (keeps_chain _ _ n rv_under); [apply U1|].
  intros n' r L R. apply IH; [exact F | constructor; [exact R | exact (got_mono _ _ _ L G)] | exact (keeps_after_weaken _ _ _ _ _ _ _ L K)].
Qed.
Lemma found_under : forall n i got r, found i got = Some r -> got_under n got -> rv_under n r.
Proof.
  intros n i got. induction got as [|[j q] got IH]; intros r E G; cbn [found] in E; [discriminate|].
  apply Forall_cons_iff in G as [G1 G2]. destruct (Nat.eqb i j); [injection E as <-; exact G1 | exact (IH r E G2)].
Qed.
Lemma gathered_under : forall n m i got rs, gathered m i got = Some rs -> got_under n got -> rvs_under n rs.
Proof.
  intros n m. induction m as [|m IH]; intros i got rs E G; cbn [gathered] in E; [injection E as <-; constructor|].
  destruct (found i got) as [r|] eqn:Fd; [|discriminate]. destruct (gathered m (S i) got) as [l|] eqn:Gl; [|discriminate].
  injection E as <-. constructor; [exact (found_under _ _ _ _ Fd G) | exact (IH _ _ _ Gl G)].
Qed.
Lemma taken_out_forall : forall X (P : X -> Prop) i xs y ys, taken_out i xs = Some (y, ys) -> Forall P xs -> P y /\ Forall P ys.
Proof.
  intros X P i. induction i as [|i IH]; intros [|x xs] y ys E F; cbn in E; try discriminate.
  - injection E as <- <-. apply Forall_cons_iff in F as [F1 F2]. split; assumption.
  - apply Forall_cons_iff in F as [F1 F2]. destruct (taken_out i xs) as [[z zs]|] eqn:T; [|discriminate].
    injection E as <- <-. destruct (IH xs z zs T F2) as [A B]. split; [exact A | constructor; assumption].
Qed.
Lemma ordered_forall : forall X (P : X -> Prop) m code xs, Forall P xs -> Forall P (ordered m code xs).
Proof.
  intros X P m. induction m as [|m IH]; intros code xs F; cbn [ordered]; [constructor|].
  destruct (taken_out _ xs) as [[y ys]|] eqn:T; [|constructor]. destruct (taken_out_forall _ _ _ _ _ _ T F) as [A B].
  constructor; [exact A | apply IH, B].
Qed.
Lemma indexed_forall : forall us i, Forall operand_keeps us -> Forall (fun x => operand_keeps (snd x)) (indexed i us).
Proof. intros us. induction us as [|u us IH]; intros i F; cbn [indexed]; [constructor|]. apply Forall_cons_iff in F as [F1 F2]. constructor; [exact F1 | apply IH, F2]. Qed.
Lemma keeps_any_order : forall A code us n (P : nat -> A -> Prop) k, Forall operand_keeps us -> keeps_after n rvs_under P k ->
  keeps_from n P (in_any_order code us k).
Proof.
  intros A code us n P k F K. unfold in_any_order. apply keeps_each; [apply ordered_forall, indexed_forall, F | constructor |].
  intros n' got L G. destruct (gathered _ _ got) as [rs|] eqn:Gt; [|apply keeps_undefined].
  apply K; [exact L | exact (gathered_under _ _ _ _ _ Gt G)].
Qed.
Lemma keeps_among : forall A E fixed us n (P : nat -> A -> Prop) k, Forall operand_keeps us -> keeps_after n rvs_under P k ->
  keeps_from n P (among E fixed us k).
Proof.
  intros A E fixed us n P k F K. unfold among. destruct (free fixed us).
  - intros d s o L S R. pose proof (later_tick s S) as T. destruct T as (St & Lt & Ft).
    apply (kept_later _ _ s (State (memory s) (Datatypes.S (next s)))); [split; [exact St | split; assumption]|].
    refine (keeps_any_order A _ us n P k F K d _ o _ St R). cbn [next]. lia.
  - apply keeps_tried; [apply trials_after_keep; [exact F | constructor] | apply keeps_in_turn; [exact F|]].
    intros n' rs L Rs. apply K; assumption.
Qed.
Lemma keeps_operands : forall A E fixed us n (P : nat -> A -> Prop) k, Forall operand_keeps us -> keeps_after n rvs_under P k ->
  keeps_from n P (operands E fixed us k).
Proof.
  intros A E fixed us n P k F K. unfold operands. destruct (interfere us); [|apply keeps_in_turn; assumption].
  apply keeps_among; [exact F|]. intros n' rs L Rs. apply keeps_spread; [|exact Rs].
  exact (keeps_after_weaken _ _ _ _ _ _ _ L K).
Qed.
Lemma unsequenced_keeps : forall u, operand_keeps u -> operand_keeps (unsequenced u).
Proof.
  intros u [A S]. unfold unsequenced. destruct (kind u); try (split; assumption).
  split; [intros n; apply keeps_watched; split; assumption | exact S].
Qed.
Lemma operator_keeps : forall calls u, operand_keeps u -> operand_keeps (operator_operand calls u).
Proof.
  intros [|] u H; [|apply unsequenced_keeps, H]. destruct H as [A S]. split; [|exact S].
  intros n. cbn [operator_operand act]. apply (keeps_chain _ _ n rv_under); [apply A|].
  intros n' r _ R. apply (keeps_chain _ _ n' value_under); [apply keeps_read, R|].
  intros n'' v _ V. apply keeps_ret; [exact mono_rv | exact V].
Qed.
End ImportedTokens.
