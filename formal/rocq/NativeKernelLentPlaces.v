(* The places of a caller around a Context that is lent to a kernel function
   (NativeKernelLent): what becomes of them, and what a place in the Context is
   for the function.

   - `carried_reads`: a place in one Context, carried into another one that
     holds the same, reads there what it read.
   - `inside_is_the_part`: an argument that is a part of the Context is the same
     part of the object lent. The function reads through it what it writes to
     the object, and when it makes the definitions grow the argument ends, as
     the reference does in C++.
   - `definitions_end`: once a Context is put back, every place into its
     definitions made before reads nothing, the vector itself included.
   - `apart_reads_as_before`, `holders_stay`: a place apart from the Context reads
     as before, and an object that holds the Context reads as it did but for it.
   - `put_back_unnamed`: no name of the program leads into the definitions of a
     Context that was put back; the kernel's functions alone reach them. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeCxxOperands NativeCxxLogic
  NativeKernelProgram NativeKernelEncoding NativeObligations NativeKernelLent.
From CppL Require NativeCxxFrames NativeKernelDefine NativeKernelProjectionApart.
Import ListNotations.

(* ------------------------------------------------------------------------ *)
(* Paths.                                                                    *)

Lemma past_app : forall a b r, past a b = Some r -> b = (a ++ r)%list.
Proof.
  intros a. induction a as [|x a IH]; intros b r H; [cbn in H; injection H as ->; reflexivity|].
  destruct b as [|y b]; [discriminate H|]. cbn [past] in H. destruct (step_same x y) eqn:E; [|discriminate H].
  apply step_same_iff in E as ->. rewrite (IH _ _ H). reflexivity.
Qed.
Lemma past_after : forall a r, past a (a ++ r) = Some r.
Proof. intros a r. induction a as [|x a IH]; [reflexivity|]. cbn [past app]. rewrite (proj2 (step_same_iff x x) eq_refl). exact IH. Qed.
Lemma part_of_it : forall from q, (exists r, root q = root from /\ path q = (path from ++ r)%list) \/
  (root q = root from -> forall rest, path q <> (path from ++ rest)%list).
Proof.
  intros from q. destruct (Nat.eq_dec (root q) (root from)) as [E|N]; [|right; intros E; destruct (N E)].
  destruct (past (path from) (path q)) as [r|] eqn:P; [left; exists r; split; [exact E | exact (past_app _ _ _ P)]|].
  right. intros _ rest Q. rewrite Q, past_after in P. discriminate P.
Qed.
Lemma extended_by : forall g r p,
  root (fold_left (extend g) r p) = root p /\ path (fold_left (extend g) r p) = (path p ++ r)%list /\
  version (fold_left (extend g) r p) =
    match version p with Some h => Some h | None => if existsb is_dynamic r then Some g else None end.
Proof.
  intros g r. induction r as [|st r IH]; intros p; cbn [fold_left existsb]; [rewrite app_nil_r; destruct (version p); auto|].
  destruct (IH (extend g p st)) as (R & P & V). split; [exact R|]. split; [rewrite P; cbn [extend path]; rewrite <- app_assoc; reflexivity|].
  rewrite V. cbn [extend version]. destruct (is_dynamic st), (version p); reflexivity.
Qed.
Lemma extended_current : forall p c r, current p c = true -> current (fold_left (extend (generation c)) r p) c = true.
Proof.
  intros p c r C. destruct (extended_by (generation c) r p) as (_ & _ & V). unfold current in *. rewrite V.
  destruct (version p); [exact C|]. destruct (existsb is_dynamic r); [apply Nat.eqb_refl | reflexivity].
Qed.
Lemma fetch_extended : forall M p c v r, lookup (root p) M = Some c -> fetch M p = Some v ->
  fetch M (fold_left (extend (generation c)) r p) = path_get r v.
Proof.
  intros M p c v r L F. destruct (extended_by (generation c) r p) as (R & P & _). unfold fetch in *. rewrite R, L in *.
  destruct (current p c) eqn:C; [|discriminate F]. rewrite (extended_current _ _ r C), P, path_get_app, F. reflexivity.
Qed.
Lemma path_read : forall M p q r v w, fetch M p = Some v -> fetch M q = Some w -> root q = root p ->
  path q = (path p ++ r)%list -> path_get r v = Some w.
Proof.
  intros M p q r v w F R E P. unfold fetch in F, R. rewrite E in R. destruct (lookup (root p) M) as [k|]; [|discriminate F].
  destruct (current p k); [|discriminate F]. destruct (current q k); [|discriminate R]. rewrite P, path_get_app, F in R. exact R.
Qed.

(* ------------------------------------------------------------------------ *)
(* A part of one Context as the same part of another.                        *)

Lemma kept_shape : forall v f, kept_under v = Some f ->
  f <> F_revision /\ exists t xs r, v = VObj C_Context [(f, VVec t xs); (F_revision, VShared r)].
Proof.
  intros v f K. unfold kept_under in K. destruct v; try discriminate K. destruct fields as [|[a x] fs]; [discriminate K|].
  destruct x; try discriminate K. destruct fs as [|[b y] fs]; [discriminate K|]. destruct y; try discriminate K.
  destruct fs; [|discriminate K]. destruct (Pos.eqb_spec c C_Context) as [->|]; [|discriminate K].
  destruct (Pos.eqb_spec b F_revision) as [->|]; [|discriminate K]. cbn [andb] in K.
  destruct (Pos.eqb_spec a F_revision) as [|N]; [discriminate K|]. cbn [negb] in K. injection K as <-. split; [exact N|].
  do 3 eexists. reflexivity.
Qed.
Lemma kept_renamed : forall v f g, kept_under v = Some f -> g <> F_revision -> kept_under (under g v) = Some g.
Proof.
  intros v f g K N. destruct (kept_shape _ _ K) as (_ & t & xs & r & ->). unfold under, kept_under. rewrite !Pos.eqb_refl.
  apply Pos.eqb_neq in N. rewrite N. reflexivity.
Qed.
Lemma kept_first : forall v f, kept_under v = Some f -> kept_under (under F_definitions v) = Some F_definitions.
Proof. intros v f K. apply (kept_renamed v f _ K). discriminate. Qed.
Lemma under_under : forall f g v, under g (under f v) = under g v.
Proof. intros f g [] ; try reflexivity. destruct fields as [|[a x] fs]; reflexivity. Qed.
Lemma under_own : forall v f, kept_under v = Some f -> under f v = v.
Proof. intros v f K. destruct (kept_shape _ _ K) as (_ & t & xs & r & ->). reflexivity. Qed.
Lemma renamed_reads : forall v f g st r w, kept_under v = Some f -> kept_under (under g v) = Some g ->
  path_get (st :: r) v = Some w -> path_get (renamed f g (st :: r)) (under g v) = Some w.
Proof.
  intros v f g st r w K G R. destruct (kept_shape _ _ G) as (Ng & _). destruct (kept_shape _ _ K) as (Nf & t & xs & s & ->).
  destruct st as [x| | | | | | |]; try discriminate R. cbn [under renamed path_get step_get field_get] in *.
  destruct (Pos.eqb_spec x f) as [->|N].
  - rewrite Pos.eqb_refl. exact R.
  - destruct (Pos.eqb_spec x g) as [->|_]; [|exact R]. apply Pos.eqb_neq in Ng. rewrite Ng in R. discriminate R.
Qed.

Lemma carried_inside : forall M from f to g q r w c, fetch M q = Some w -> root q = root from -> path q = (path from ++ r)%list ->
  lookup (root to) M = Some c -> carried M from f to g q = fold_left (extend (generation c)) (renamed f g r) to.
Proof. intros M from f to g q r w c R E P L. unfold carried. rewrite R, E, Nat.eqb_refl, P, past_after, L. reflexivity. Qed.
Lemma carried_apart : forall M from f to g q, (root q = root from -> forall rest, path q <> (path from ++ rest)%list) ->
  carried M from f to g q = q.
Proof.
  intros M from f to g q A. unfold carried. destruct (fetch M q); [|reflexivity].
  destruct (Nat.eqb_spec (root q) (root from)) as [E|_]; [|reflexivity]. destruct (past _ _) as [r|] eqn:P; [|reflexivity].
  destruct (A E r (past_app _ _ _ P)).
Qed.
Lemma carried_self : forall M p f to g v c, fetch M p = Some v -> lookup (root to) M = Some c -> carried M p f to g p = to.
Proof.
  intros M p f to g v c F L. rewrite (carried_inside M p f to g p [] v c F eq_refl (eq_sym (app_nil_r _)) L). reflexivity.
Qed.
(* A place in the one Context reads in the other what it read; the Context
   itself is the other Context. So the function reads through its arguments
   what the caller would, and the caller through a result what the function
   would. *)
Theorem carried_reads : forall M from to f g v q w,
  fetch M from = Some v -> kept_under v = Some f ->
  fetch M to = Some (under g v) -> kept_under (under g v) = Some g ->
  fetch M q = Some w ->
  fetch M (carried M from f to g q) = Some w \/ (w = v /\ carried M from f to g q = to).
Proof.
  intros M from to f g v q w F K T G R.
  assert (L : exists c, lookup (root to) M = Some c) by (unfold fetch in T; destruct (lookup (root to) M); [eexists; reflexivity | discriminate T]).
  destruct L as [c L]. destruct (part_of_it from q) as [(r & E & P)|A]; [|left; rewrite (carried_apart _ _ _ _ _ _ A); exact R].
  pose proof (path_read _ _ _ _ _ _ F R E P) as Rv. rewrite (carried_inside _ _ _ _ _ _ _ _ _ R E P L). destruct r as [|st r].
  - right. cbn [path_get] in Rv. injection Rv as <-. split; reflexivity.
  - left. rewrite (fetch_extended _ _ _ _ _ L T). exact (renamed_reads _ _ _ _ _ _ K G Rv).
Qed.

(* ------------------------------------------------------------------------ *)
(* The object lent, and an argument inside the Context.                      *)

(* The caller's store s with the object lent, which holds what v holds. *)
Definition with_loan (s : state) (v : value) : state :=
  State ((next s, Cell 0 (under F_definitions v)) :: memory s) (S (next s)).
(* An argument of the call as the function that is lent the Context v at p,
   its definitions under f, is given it. *)
Definition for_loan (s : state) (p : place) (f : sym) (v : value) (r : rv) : rv :=
  through (carried (memory (with_loan s v)) p f (at_cell (next s)) F_definitions) (first_named r).

Lemma loan_there : forall s v, lookup (next s) (memory (with_loan s v)) = Some (Cell 0 (under F_definitions v)).
Proof. intros s v. cbn [with_loan memory lookup]. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma loan_below : forall s v q w, below (next s) (memory s) -> fetch (memory s) q = Some w ->
  fetch (memory (with_loan s v)) q = Some w.
Proof.
  intros s v q w B R. pose proof (fetch_root _ _ _ _ R B) as L. cbn [with_loan memory]. rewrite fetch_there by lia. exact R.
Qed.
Lemma loan_itself : forall s p f v, below (next s) (memory s) -> fetch (memory s) p = Some v ->
  for_loan s p f v (RLoc p) = RLoc (at_cell (next s)) /\ for_loan s p f v (RMove p) = RMove (at_cell (next s)).
Proof.
  intros s p f v B F. unfold for_loan. cbn [first_named through].
  rewrite (carried_self _ p f (at_cell (next s)) _ v _ (loan_below s v _ _ B F) (loan_there s v)). split; reflexivity.
Qed.
Theorem inside_is_the_part : forall s p f v q r w,
  below (next s) (memory s) -> fetch (memory s) q = Some w -> root q = root p -> path q = (path p ++ r)%list ->
  exists q', for_loan s p f v (RLoc q) = RLoc q' /\ for_loan s p f v (RMove q) = RMove q' /\
    (forall M c, lookup (next s) M = Some c -> generation c = 0%nat ->
       fetch M q' = path_get (renamed f F_definitions r) (contents c)) /\
    (forall M c, lookup (next s) M = Some c -> generation c <> 0%nat -> existsb is_dynamic r = true -> fetch M q' = None).
Proof.
  intros s p f v q r w B R E P. set (r' := renamed f F_definitions r). exists (fold_left (extend 0) r' (at_cell (next s))).
  assert (Is : carried (memory (with_loan s v)) p f (at_cell (next s)) F_definitions q = fold_left (extend 0) r' (at_cell (next s))).
  { exact (carried_inside _ p f (at_cell (next s)) _ q r w _ (loan_below s v _ _ B R) E P (loan_there s v)). }
  unfold for_loan. cbn [first_named through]. rewrite Is. split; [reflexivity|]. split; [reflexivity|].
  destruct (extended_by 0 r' (at_cell (next s))) as (Ro & Pa & Ve). cbn [at_cell root path version app] in Ro, Pa, Ve.
  split; intros M c L G; unfold fetch, current; rewrite Ro, L, Pa, Ve.
  - rewrite G. destruct (existsb is_dynamic r'); reflexivity.
  - intros D. replace (existsb is_dynamic r') with true; [|destruct r as [|[x| | | | | | |] r]; exact (eq_sym D)].
    destruct (Nat.eqb_spec 0 (generation c)) as [Z|_]; [destruct (G (eq_sym Z)) | reflexivity].
Qed.

(* ------------------------------------------------------------------------ *)
(* What putting a Context back ends, and what it does not.                    *)

Lemma written_place : forall M M' p u w, fetch M p = Some u -> (forall x y, u <> VPair x y) ->
  assign false M p w = Some M' -> fetch M' p = Some w.
Proof.
  intros M M' p u w F N As. unfold fetch, assign in *. destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate F].
  destruct (current p c) eqn:C; [|discriminate F]. destruct (path_set (path p) w (contents c)) as [v|] eqn:Ps; [|discriminate As].
  injection As as <-. rewrite (NativeCxxFrames.update_same _ _ _ _ L). unfold current in *. cbn [generation contents] in *.
  rewrite C. exact (NativeKernelDefine.path_get_set _ _ _ _ _ F N Ps).
Qed.
(* Putting an object back leaves the generation of the cell as it was, so what
   lies apart from it reads as before. *)
Theorem apart_reads_as_before : forall M M' p q w,
  assign false M p w = Some M' -> apart q p -> fetch M' q = fetch M q.
Proof.
  intros M M' p q w As Ap. unfold fetch, assign in *. destruct (lookup (root p) M) as [c|] eqn:L; [|discriminate As].
  destruct (current p c) eqn:C; [|discriminate As]. destruct (path_set (path p) w (contents c)) as [v|] eqn:Ps; [|discriminate As].
  injection As as <-. destruct (Nat.eq_dec (root q) (root p)) as [E|N].
  - rewrite E, (NativeCxxFrames.update_same _ _ _ _ L), L. unfold current. cbn [generation contents].
    destruct (match version q with Some g => Nat.eqb g (generation c) | None => true end); [|reflexivity].
    refine (NativeKernelProjectionApart.apart_write_frame (path p) w _ _ (path q) _ Ps).
    destruct (Ap E) as [P Q]. split; [exact Q | exact P].
  - rewrite (NativeCxxFrames.update_other _ _ _ _ _ L N). reflexivity.
Qed.
(* An object that holds the Context reads as it did but for the Context. *)
Lemma holder_written : forall path rest w v u t v', path_get path v = Some u -> path_get rest u = Some t ->
  (forall x y, t <> VPair x y) -> path_set (path ++ rest) w v = Some v' ->
  exists u', path_set rest w u = Some u' /\ path_get path v' = Some u'.
Proof.
  intros path. induction path as [|st path IH]; intros rest w v u t v' G R N Ps.
  - cbn [path_get app] in *. injection G as ->. exists v'. split; [exact Ps | reflexivity].
  - cbn [path_get path_set app] in *. destruct (step_get st v) as [u0|] eqn:S0; [|discriminate G].
    destruct (path_set (path ++ rest) w u0) as [u0'|] eqn:P0; [|discriminate Ps].
    destruct (IH rest w u0 u t u0' G R N P0) as (u' & Pr & Pg). exists u'. split; [exact Pr|].
    assert (Whole : path_get (path ++ rest) u0 = Some t) by (rewrite path_get_app, G; exact R).
    rewrite (NativeKernelDefine.step_get_set st u0' v v' (NativeKernelDefine.written_row_shaped st v u0 (path ++ rest) t w u0' S0 Whole N P0) Ps).
    exact Pg.
Qed.
Theorem holders_stay : forall M M' a g path rest v f w h u,
  fetch M (Place a g (path ++ rest)) = Some v -> kept_under v = Some f ->
  assign false M (Place a g (path ++ rest)) w = Some M' -> fetch M (Place a h path) = Some u ->
  exists u', path_set rest w u = Some u' /\ fetch M' (Place a h path) = Some u'.
Proof.
  intros M M' a g path rest v f w h u F K As H. destruct (kept_shape _ _ K) as (_ & t & xs & r & ->).
  unfold fetch, assign in *. cbn [root version NativeCxxValue.path] in *. destruct (lookup a M) as [c|] eqn:L; [|discriminate F].
  unfold current in *. cbn [version] in *. destruct (match g with Some g => Nat.eqb g (generation c) | None => true end); [|discriminate F].
  destruct (path_set (path ++ rest) w (contents c)) as [v'|] eqn:Ps; [|discriminate As]. injection As as <-.
  destruct (match h with Some g => Nat.eqb g (generation c) | None => true end) eqn:C; [|discriminate H].
  rewrite path_get_app, H in F. destruct (holder_written _ _ _ _ _ _ _ H F ltac:(intros x y E; discriminate E) Ps) as (u' & Pr & Pg).
  exists u'. split; [exact Pr|]. rewrite (NativeCxxFrames.update_same _ _ _ _ L). cbn [generation contents]. rewrite C. exact Pg.
Qed.
(* What a place reads that goes from the Context through a name it does not
   have. *)
Lemma no_member : forall M M' p v w n q h rest, fetch M p = Some v -> (forall x y, v <> VPair x y) ->
  kept_under w = Some F_definitions -> assign false M p (under n w) = Some M' ->
  root q = root p -> path q = (path p ++ PField h :: rest)%list -> h <> n -> h <> F_revision -> fetch M' q = None.
Proof.
  intros M M' p v w n q h rest F N Kw As R P H Hr. pose proof (written_place _ _ _ _ _ F N As) as W.
  destruct (kept_shape _ _ Kw) as (_ & t & xs & r & ->). destruct (fetch M' q) as [u|] eqn:U; [|reflexivity].
  pose proof (path_read _ _ _ _ _ _ W U R P) as Q. cbn [under path_get step_get field_get] in Q.
  apply Pos.eqb_neq in H, Hr. rewrite H, Hr in Q. discriminate Q.
Qed.
Lemma context_no_pair : forall v f, kept_under v = Some f -> forall x y, v <> VPair x y.
Proof. intros v f K x y E. destruct (kept_shape _ _ K) as (_ & t & xs & r & ->). discriminate E. Qed.
(* Every place into the definitions made under their present name or an older
   one has ended, the one to the vector itself included. *)
Theorem definitions_end : forall beyond M M' p q f h v w rest,
  fetch M p = Some v -> kept_under v = Some f -> kept_under w = Some F_definitions ->
  assign false M p (under (renewed beyond f) w) = Some M' ->
  root q = root p -> path q = (path p ++ PField h :: rest)%list -> (h <= f)%positive -> h <> F_revision ->
  fetch M' q = None.
Proof.
  intros beyond M M' p q f h v w rest F Kv Kw As R P H N.
  exact (no_member _ _ _ _ _ _ _ _ _ F (context_no_pair _ _ Kv) Kw As R P (renewed_is_new beyond f h H) N).
Qed.
(* No name of the program leads into the definitions of a Context that was put
   back, so the text of a caller reaches them by the kernel's functions only.
   This is what the number `beyond` is for. *)
Theorem put_back_unnamed : forall N beyond x s M M' p f v w q rest,
  past_names N beyond -> look (nm_syms N) x = Some s -> s <> F_revision ->
  fetch M p = Some v -> kept_under v = Some f -> kept_under w = Some F_definitions ->
  assign false M p (under (renewed beyond f) w) = Some M' ->
  root q = root p -> path q = (path p ++ PField s :: rest)%list -> fetch M' q = None.
Proof.
  intros N beyond x s M M' p f v w q rest B X Ns F Kv Kw As R P.
  exact (no_member _ _ _ _ _ _ _ _ _ F (context_no_pair _ _ Kv) Kw As R P (renewed_is_no_name N beyond f x s B X) Ns).
Qed.
