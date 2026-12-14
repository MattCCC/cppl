(* Executable operational fragment for the five Expression/constraint helpers.
   The machine is defined independently of builder_scaled/builder_subtract,
   etc. It uses successful, ordered map traversal, checked signed-Wide
   operations, and short-circuit failure. It is not the ISO C++ abstract
   machine: the representation of std::map, its iterators, builtin overflow
   primitives, allocation failure and compilation are separate obligations.
   For distinct logical keys the input is canonicalized to the ascending
   native map view; duplicate keys are outside that representation. Only
   successful executions are transported here. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Semantics Certificate Linear NativeArithmeticCertificate
  NativeLinearSafety NativeBuilderArithmetic NativeMapOrder NativeBuilderTableLookup.
Import ListNotations.
Local Open Scope Z_scope.

(* A range-for visits the input snapshot once, in its given order. On the
   first rejected operation, the result is an error, never a partial success. *)
Fixpoint run_rows {A : Type} (step : A -> (nat * Z) -> option A)
    (rows : coeffs) (st : A) : option A :=
  match rows with
  | [] => Some st
  | row :: rest =>
      match step st row with
      | Some st' => run_rows step rest st'
      | None => None
      end
  end.

Inductive row_execution {A : Type} (step : A -> (nat * Z) -> option A)
    : coeffs -> A -> option A -> Prop :=
| RowsDone : forall st, row_execution step [] st (Some st)
| RowsRefused : forall row rest st, step st row = None ->
    row_execution step (row :: rest) st None
| RowsNext : forall row rest st st' result,
    step st row = Some st' -> row_execution step rest st' result ->
    row_execution step (row :: rest) st result.

Theorem row_execution_exact : forall A (step : A -> (nat * Z) -> option A) rows st result,
  row_execution step rows st result <-> run_rows step rows st = result.
Proof.
  intros A step rows st result. split.
  - intros E. induction E as [st|row rest st H|row rest st st' result H E IH].
    + reflexivity.
    + cbn [run_rows]. now rewrite H.
    + cbn [run_rows]. now rewrite H.
  - revert st result. induction rows as [|row rest IH]; intros st result E; cbn [run_rows] in E.
    + subst result. constructor.
    + destruct (step st row) as [st'|] eqn:S.
      * eapply RowsNext; [exact S|now apply IH].
      * subst result. apply RowsRefused. exact S.
Qed.

Lemma machine_linear_app : forall sg xs ys,
  linear sg (xs ++ ys) = linear sg xs + linear sg ys.
Proof.
  intros sg xs. induction xs as [|[v a] xs IH]; intros ys.
  - change (linear sg ys = 0 + linear sg ys). ring.
  - change (a * sg v + linear sg (xs ++ ys) =
        a * sg v + linear sg xs + linear sg ys). rewrite IH. ring.
Qed.

(* In a range-for over an ascending unique map, every output key retained by
   scaling occurs once, in the same order. Emplacing such a key is append in
   the abstract iteration sequence. The finish loop uses vector emplace_back.
   Zero is not emitted by either loop. *)
Definition emit_nonzero (acc : coeffs) (v : nat) (a : Z) : coeffs :=
  if a =? 0 then acc else acc ++ [(v,a)].
Lemma emit_nonzero_value : forall acc v a sg,
  linear sg (emit_nonzero acc v a) = linear sg acc + a * sg v.
Proof.
  intros acc v a sg. unfold emit_nonzero. destruct (a =? 0) eqn:E.
  - apply Z.eqb_eq in E. subst a. ring.
  - rewrite machine_linear_app. unfold linear. cbn [fold_right fst snd]. ring.
Qed.
Definition scale_step (k : Z) (acc : coeffs) (row : nat * Z) : option coeffs :=
  let (v,a) := row in
  match checked_wide (a*k) with
  | None => None
  | Some product => Some (emit_nonzero acc v product)
  end.
Definition finish_step (acc : coeffs) (row : nat * Z) : option coeffs :=
  Some (emit_nonzero acc (fst row) (snd row)).

(* std::map::operator[] inserts zero for a missing key, subtraction mutates
   exactly that entry, and erase removes exactly that key if it becomes zero.
   The three comparison branches preserve ascending order of the native map;
   unlike add_coeff this inserts before the first larger key. *)
Definition zero_or_entry (v : nat) (a : Z) (rest : coeffs) : coeffs :=
  if a =? 0 then rest else (v,a)::rest.
Fixpoint map_sub_entry (rows : coeffs) (v : nat) (a : Z) : option coeffs :=
  match rows with
  | [] => option_map (fun z => zero_or_entry v z []) (checked_subtract 0 a)
  | (u,b)::rest =>
      match Nat.compare v u with
      | Lt => option_map (fun z => zero_or_entry v z rows) (checked_subtract 0 a)
      | Eq => option_map (fun z => zero_or_entry u z rest) (checked_subtract b a)
      | Gt => option_map (fun tail => (u,b)::tail) (map_sub_entry rest v a)
      end
  end.
Lemma zero_or_entry_value : forall v a rest sg,
  linear sg (zero_or_entry v a rest) = a * sg v + linear sg rest.
Proof.
  intros v a rest sg. unfold zero_or_entry. destruct (a =? 0) eqn:E.
  - apply Z.eqb_eq in E. subst a. ring.
  - reflexivity.
Qed.
Theorem map_sub_entry_value : forall rows v a out sg,
  map_sub_entry rows v a = Some out ->
  linear sg out = linear sg rows - a * sg v.
Proof.
  induction rows as [|[u b] rows IH]; intros v a out sg E; cbn [map_sub_entry] in E.
  - destruct (checked_subtract 0 a) as [z|] eqn:K; cbn [option_map] in E; [|discriminate].
    inversion E; subst out. apply checked_subtract_exact in K as [K _].
    rewrite zero_or_entry_value, K. change ((0-a)*sg v+0 = 0-a*sg v). ring.
  - destruct (Nat.compare v u) eqn:C.
    + apply Nat.compare_eq_iff in C. subst u.
      destruct (checked_subtract b a) as [z|] eqn:K; cbn [option_map] in E; [|discriminate].
      inversion E; subst out. apply checked_subtract_exact in K as [K _].
      rewrite zero_or_entry_value, K. change ((b-a)*sg v+linear sg rows = b*sg v+linear sg rows-a*sg v). ring.
    + destruct (checked_subtract 0 a) as [z|] eqn:K; cbn [option_map] in E; [|discriminate].
      inversion E; subst out. apply checked_subtract_exact in K as [K _].
      rewrite zero_or_entry_value, K. ring.
    + destruct (map_sub_entry rows v a) as [tail|] eqn:K; cbn [option_map] in E; [|discriminate].
      inversion E; subst out. change (b*sg u+linear sg tail = b*sg u+linear sg rows-a*sg v).
      rewrite (IH _ _ _ _ K). ring.
Qed.
Definition subtract_step (acc : coeffs) (row : nat * Z) : option coeffs :=
  map_sub_entry acc (fst row) (snd row).

Theorem scale_rows_value : forall k rows acc out sg,
  run_rows (scale_step k) rows acc = Some out ->
  linear sg out = linear sg acc + k * linear sg rows.
Proof.
  intros k rows. induction rows as [|[v a] rows IH]; intros acc out sg E; cbn [run_rows scale_step] in E.
  - inversion E; subst out. change (linear sg acc = linear sg acc + k*0). ring.
  - destruct (checked_wide (a*k)) as [z|] eqn:K; [|discriminate].
    apply checked_wide_exact in K as [K _].
    change (run_rows (scale_step k) rows (emit_nonzero acc v z) = Some out) in E.
    rewrite (IH _ _ sg E), emit_nonzero_value, K.
    change (linear sg acc + a*k*sg v + k*linear sg rows = linear sg acc+k*(a*sg v+linear sg rows)). ring.
Qed.
Theorem subtract_rows_value : forall rows acc out sg,
  run_rows subtract_step rows acc = Some out ->
  linear sg out = linear sg acc - linear sg rows.
Proof.
  induction rows as [|[v a] rows IH]; intros acc out sg E; cbn [run_rows subtract_step fst snd] in E.
  - inversion E; subst out. change (linear sg acc = linear sg acc - 0). ring.
  - unfold subtract_step at 1 in E. cbn [fst snd] in E.
    destruct (map_sub_entry acc v a) as [next|] eqn:K; [|discriminate].
    rewrite (IH _ _ sg E), (map_sub_entry_value _ _ _ _ sg K).
    change (linear sg acc-a*sg v-linear sg rows = linear sg acc-(a*sg v+linear sg rows)). ring.
Qed.
Theorem finish_rows_value : forall rows acc out sg,
  run_rows finish_step rows acc = Some out ->
  linear sg out = linear sg acc + linear sg rows.
Proof.
  induction rows as [|[v a] rows IH]; intros acc out sg E; cbn [run_rows finish_step fst snd] in E.
  - inversion E; subst out. change (linear sg acc = linear sg acc + 0). ring.
  - rewrite (IH _ _ sg E), emit_nonzero_value.
    change (linear sg acc+a*sg v+linear sg rows = linear sg acc+(a*sg v+linear sg rows)). ring.
Qed.

(* The range loop executes the guards in the source order. The range provider
   below is derived from the native variables array and range map, not a
   producer-supplied result. Both checked multiplications precede the two
   checked additions, as in the actual short-circuit expression. *)
Definition native_range_lookup (s : state) (v : nat) : option interval :=
  match nth_error (svars s) v with
  | None => None
  | Some known =>
      match arole known with
      | RWrap => None
      | RValue =>
          match tree_find_range (sranges s) v with
          | Some r => Some r
          | None =>
              match aw known with
              | O => None
              | S _ => Some (min_int (aw known) (asg known), max_int (aw known) (asg known))
              end
          end
      end
  end.
Lemma native_range_lookup_refines : forall s v known,
  nth_error (svars s) v = Some known -> arole known = RValue ->
  native_range_lookup s v = var_range s v known.
Proof.
  intros s v known N R. unfold native_range_lookup, var_range. now rewrite N,R,tree_find_range_exact.
Qed.
Definition range_step (ranges : nat -> option interval) (acc : interval)
    (row : nat * Z) : option interval :=
  let (v,a) := row in
  let (lo,hi) := acc in
  match ranges v with
  | None => None
  | Some (l,h) =>
      match checked_wide (a*(if 0 <=? a then l else h)) with
      | None => None
      | Some first =>
          match checked_wide (a*(if 0 <=? a then h else l)) with
          | None => None
          | Some second =>
              match checked_wide (lo+first) with
              | None => None
              | Some lo' => option_map (fun hi' => (lo',hi')) (checked_wide (hi+second))
              end
          end
      end
  end.
Lemma range_step_bounds : forall ranges v a lo hi l h sg z,
  range_valid ranges sg -> lo <= z <= hi ->
  range_step ranges (lo,hi) (v,a) = Some (l,h) ->
  l <= z + a*sg v <= h.
Proof.
  intros ranges v a lo hi l h sg z V B E. cbn [range_step] in E.
  destruct (ranges v) as [[vl vh]|] eqn:R; [|discriminate].
  pose proof (V _ _ _ R) as Bounds.
  set (low_endpoint := if 0 <=? a then vl else vh) in E.
  set (high_endpoint := if 0 <=? a then vh else vl) in E.
  destruct (checked_wide (a*low_endpoint)) as [first|] eqn:F; [|discriminate].
  destruct (checked_wide (a*high_endpoint)) as [second|] eqn:G; [|discriminate].
  destruct (checked_wide (lo+first)) as [low|] eqn:L; [|discriminate].
  destruct (checked_wide (hi+second)) as [high|] eqn:H; cbn [option_map] in E; [|discriminate].
  inversion E; subst l h.
  apply checked_wide_exact in F as [F _]. apply checked_wide_exact in G as [G _].
  apply checked_wide_exact in L as [L _]. apply checked_wide_exact in H as [H _].
  unfold low_endpoint, high_endpoint in F,G. destruct (0 <=? a) eqn:S.
  - apply Z.leb_le in S. nia.
  - apply Z.leb_gt in S. nia.
Qed.
Theorem range_rows_sound : forall ranges rows lo hi l h sg z,
  range_valid ranges sg -> lo <= z <= hi ->
  run_rows (range_step ranges) rows (lo,hi) = Some (l,h) ->
  l <= z + linear sg rows <= h.
Proof.
  intros ranges rows. induction rows as [|[v a] rows IH]; intros lo hi l h sg z V B E; cbn [run_rows] in E.
  - inversion E; subst l h. change (lo <= z+0 <= hi). lia.
  - destruct (range_step ranges (lo,hi) (v,a)) as [[lo' hi']|] eqn:S; [|discriminate].
    pose proof (range_step_bounds _ _ _ _ _ _ _ _ _ V B S) as B'.
    pose proof (IH _ _ _ _ _ _ V B' E) as P.
    change (l <= z+(a*sg v+linear sg rows) <= h). lia.
Qed.

(* Method-level execution: initialize result, execute the loop, check the
   constant, return by value. These are execution definitions, not calls to
   the prior mathematical helper models. *)
Definition machine_scaled (e : expr) (k : Z) : option expr :=
  match run_rows (scale_step k) (canonical_rows (eterms e)) [] with
  | None => None
  | Some rows => option_map (mkE rows) (checked_wide (econst e*k))
  end.
Definition machine_subtract (a b : expr) : option expr :=
  match run_rows subtract_step (canonical_rows (eterms b)) (canonical_rows (eterms a)) with
  | None => None
  | Some rows => option_map (mkE rows) (checked_subtract (econst a) (econst b))
  end.
Definition machine_finish (e : expr) (k : Z) : option constraint :=
  match run_rows finish_step (canonical_rows (eterms e)) [] with
  | None => None
  | Some rows => option_map (fun c => {| terms := rows; constant := c |}) (checked_wide (econst e+k))
  end.
Definition machine_linear (a b : expr) (k : Z) : option constraint :=
  match machine_subtract a b with Some d => machine_finish d k | None => None end.
Definition machine_static_range (ranges : nat -> option interval) (e : expr) : option interval :=
  run_rows (range_step ranges) (canonical_rows (eterms e)) (econst e,econst e).

Theorem machine_scaled_refines : forall e k r,
  machine_scaled e k = Some r -> expr_equiv r (escale e k).
Proof.
  intros e k r E sg. unfold machine_scaled in E.
  destruct (run_rows (scale_step k) (canonical_rows (eterms e)) []) as [rows|] eqn:T; [|discriminate].
  destruct (checked_wide (econst e*k)) as [c|] eqn:C; cbn [option_map] in E; [|discriminate].
  inversion E; subst r. rewrite eval_escale.
  apply checked_wide_exact in C as [C _].
  unfold eval_e. cbn [eterms econst]. rewrite (scale_rows_value _ _ _ _ sg T), C, canonical_rows_linear.
  change ((0+k*linear sg (eterms e))+econst e*k = (linear sg (eterms e)+econst e)*k). ring.
Qed.
Theorem machine_subtract_refines : forall a b r,
  machine_subtract a b = Some r -> expr_equiv r (esub a b).
Proof.
  intros a b r E sg. unfold machine_subtract in E.
  destruct (run_rows subtract_step (canonical_rows (eterms b)) (canonical_rows (eterms a))) as [rows|] eqn:T; [|discriminate].
  destruct (checked_subtract (econst a) (econst b)) as [c|] eqn:C; cbn [option_map] in E; [|discriminate].
  inversion E; subst r. rewrite eval_esub. apply checked_subtract_exact in C as [C _].
  unfold eval_e. cbn [eterms econst]. rewrite (subtract_rows_value _ _ _ sg T), C, !canonical_rows_linear. ring.
Qed.
Theorem machine_finish_refines : forall e k r,
  machine_finish e k = Some r -> constraint_equiv r (finish e k).
Proof.
  intros e k r E sg. unfold machine_finish in E.
  destruct (run_rows finish_step (canonical_rows (eterms e)) []) as [rows|] eqn:T; [|discriminate].
  destruct (checked_wide (econst e+k)) as [c|] eqn:C; cbn [option_map] in E; [|discriminate].
  inversion E; subst r. apply checked_wide_exact in C as [C _].
  unfold Certificate.value, finish. cbn [terms constant]. rewrite (finish_rows_value _ _ _ sg T), C, canonical_rows_linear.
  change (0+linear sg (eterms e)+(econst e+k) = linear sg (eterms e)+(econst e+k)). ring.
Qed.
Theorem machine_linear_refines : forall a b k r,
  machine_linear a b k = Some r -> constraint_equiv r (finish (esub a b) k).
Proof.
  intros a b k r E sg. unfold machine_linear in E.
  destruct (machine_subtract a b) as [d|] eqn:D; [|discriminate].
  pose proof (machine_finish_refines _ _ _ E sg) as F.
  pose proof (machine_subtract_refines _ _ _ D sg) as S.
  rewrite F. unfold Certificate.value, finish; cbn [terms constant]. unfold eval_e in S. lia.
Qed.
Theorem machine_range_sound : forall ranges e lo hi sg,
  range_valid ranges sg -> machine_static_range ranges e = Some (lo,hi) ->
  lo <= eval_e sg e <= hi.
Proof.
  intros ranges e lo hi sg V E. unfold machine_static_range in E.
  pose proof (range_rows_sound ranges (canonical_rows (eterms e)) (econst e) (econst e)
    lo hi sg (econst e) V ltac:(lia) E) as P.
  unfold eval_e. rewrite canonical_rows_linear in P. lia.
Qed.

Example machine_subtraction_minimum :
  machine_subtract (mkE [(0%nat,-wide_limit)] 0) (mkE [(0%nat,-wide_limit)] 0) = Some (mkE [] 0).
Proof. vm_compute. reflexivity. Qed.
Example machine_scaled_minimum_refused : machine_scaled (mkE [] (-wide_limit)) (-1) = None.
Proof. vm_compute. reflexivity. Qed.
Example machine_map_inserts_in_order :
  machine_subtract (mkE [(0%nat,2);(2%nat,3)] 0) (mkE [(1%nat,5)] 0) =
    Some (mkE [(0%nat,2);(1%nat,-5);(2%nat,3)] 0).
Proof. vm_compute. reflexivity. Qed.

(* The successful native-order range traversal is a refinement of the
   existing Linear.range_terms computation, not just of an assumed range
   predicate. Intermediate overflow can refuse; it cannot change the
   result of a successful traversal. *)
Lemma range_step_exact : forall ranges v a lo hi l h,
  range_step ranges (lo,hi) (v,a) = Some (l,h) ->
  exists vl vh, ranges v = Some (vl,vh) /\
    l = lo+a*(if 0 <=? a then vl else vh) /\
    h = hi+a*(if 0 <=? a then vh else vl).
Proof.
  intros ranges v a lo hi l h E. cbn [range_step] in E.
  destruct (ranges v) as [[vl vh]|] eqn:R; [|discriminate].
  set (low_endpoint := if 0 <=? a then vl else vh) in E.
  set (high_endpoint := if 0 <=? a then vh else vl) in E.
  destruct (checked_wide (a*low_endpoint)) as [first|] eqn:F; [|discriminate].
  destruct (checked_wide (a*high_endpoint)) as [second|] eqn:G; [|discriminate].
  destruct (checked_wide (lo+first)) as [low|] eqn:L; [|discriminate].
  destruct (checked_wide (hi+second)) as [high|] eqn:H; cbn [option_map] in E; [|discriminate].
  inversion E; subst l h. exists vl,vh. split; [reflexivity|].
  apply checked_wide_exact in F as [F _]. apply checked_wide_exact in G as [G _].
  apply checked_wide_exact in L as [L _]. apply checked_wide_exact in H as [H _].
  unfold low_endpoint, high_endpoint in F,G. split; lia.
Qed.
Theorem range_rows_refines : forall s rows lo hi l h,
  run_rows (range_step (native_range_lookup s)) rows (lo,hi) = Some (l,h) ->
  range_terms s rows lo hi = Some (l,h).
Proof.
  intros s rows. induction rows as [|[v a] rows IH]; intros lo hi l h E; cbn [run_rows] in E.
  - exact E.
  - destruct (range_step (native_range_lookup s) (lo,hi) (v,a)) as [[low high]|] eqn:S; [|discriminate].
    apply range_step_exact in S as [vl [vh [R [L H]]]].
    cbn [range_terms]. unfold native_range_lookup in R.
    destruct (nth_error (svars s) v) as [known|] eqn:N; [|discriminate].
    destruct (arole known) eqn:Role; [|discriminate].
    rewrite tree_find_range_exact in R.
    change (var_range s v known = Some (vl,vh)) in R.
    rewrite R. cbn [fst snd]. rewrite <- L, <- H. now apply IH.
Qed.
Theorem machine_static_range_refines : forall s e l h,
  machine_static_range (native_range_lookup s) e = Some (l,h) ->
  static_range s e = Some (l,h).
Proof.
  intros s e l h E. unfold machine_static_range in E. unfold static_range.
  rewrite <- (canonical_range_exact s (eterms e) (econst e) (econst e)). now apply range_rows_refines.
Qed.

(* Prove the ascending-map invariant on the execution representation. This
   is the contract needed to model iteration and default uint32 comparison
   by lists. It is not a claim about a particular standard-library tree or
   its machine-memory implementation. *)
From Stdlib Require Import Sorting.Sorted.
Definition ascending_keys (rows : coeffs) := StronglySorted Nat.lt (map fst rows).
Lemma zero_or_entry_keys : forall v z rows q,
  In q (map fst (zero_or_entry v z rows)) -> q = v \/ In q (map fst rows).
Proof.
  intros v z rows q. unfold zero_or_entry. destruct (z =? 0); simpl.
  - auto.
  - intros [E|I]; [left; congruence|right; exact I].
Qed.
Lemma map_sub_entry_keys : forall rows v a out q,
  map_sub_entry rows v a = Some out -> In q (map fst out) ->
  q = v \/ In q (map fst rows).
Proof.
  induction rows as [|[u b] rows IH]; intros v a out q E I; cbn [map_sub_entry] in E.
  - destruct (checked_subtract 0 a) as [z|]; cbn [option_map] in E; [|discriminate].
    inversion E; subst out. now apply zero_or_entry_keys in I.
  - destruct (Nat.compare v u) eqn:C.
    + apply Nat.compare_eq_iff in C. subst u.
      destruct (checked_subtract b a) as [z|]; cbn [option_map] in E; [|discriminate].
      inversion E; subst out. apply zero_or_entry_keys in I as [Q|I]; [left; exact Q|right; simpl; auto].
    + destruct (checked_subtract 0 a) as [z|]; cbn [option_map] in E; [|discriminate].
      inversion E; subst out. now apply zero_or_entry_keys in I.
    + destruct (map_sub_entry rows v a) as [tail|] eqn:T; cbn [option_map] in E; [|discriminate].
      inversion E; subst out. simpl in I. destruct I as [I|I].
      * right. simpl. auto.
      * destruct (IH _ _ _ _ T I) as [Q|Q]; [left; exact Q|right; simpl; auto].
Qed.
Theorem map_sub_entry_ordered : forall rows v a out,
  ascending_keys rows -> map_sub_entry rows v a = Some out -> ascending_keys out.
Proof.
  induction rows as [|[u b] rows IH]; intros v a out O E; cbn [map_sub_entry] in E.
  - destruct (checked_subtract 0 a) as [z|]; cbn [option_map] in E; [|discriminate].
    inversion E; subst out. unfold ascending_keys, zero_or_entry. destruct (z =? 0); simpl; repeat constructor.
  - unfold ascending_keys in O. cbn [map fst] in O.
    inversion O as [|key keys Sorted Above]; subst.
    destruct (Nat.compare v u) eqn:C.
    + apply Nat.compare_eq_iff in C. subst u.
      destruct (checked_subtract b a) as [z|]; cbn [option_map] in E; [|discriminate].
      inversion E; subst out. unfold ascending_keys, zero_or_entry.
      destruct (z =? 0); cbn [map fst]; [exact Sorted|constructor; assumption].
    + apply Nat.compare_lt_iff in C.
      destruct (checked_subtract 0 a) as [z|]; cbn [option_map] in E; [|discriminate].
      inversion E; subst out. unfold ascending_keys, zero_or_entry. destruct (z =? 0); cbn [map fst].
      * exact O.
      * constructor; [exact O|]. constructor; [exact C|].
        eapply Forall_impl; [|exact Above]. intros key H. lia.
    + apply Nat.compare_gt_iff in C.
      destruct (map_sub_entry rows v a) as [tail|] eqn:T; cbn [option_map] in E; [|discriminate].
      inversion E; subst out. unfold ascending_keys. cbn [map fst]. constructor.
      * exact (IH _ _ _ Sorted T).
      * apply Forall_forall. intros key I. apply (map_sub_entry_keys _ _ _ _ _ T) in I as [K|K].
        -- subst key. exact C.
        -- rewrite Forall_forall in Above. exact (Above key K).
Qed.
Lemma ascending_drop_middle : forall prefix v suffix,
  StronglySorted Nat.lt (prefix ++ v::suffix) -> StronglySorted Nat.lt (prefix ++ suffix).
Proof.
  induction prefix as [|key prefix IH]; intros v suffix O; simpl in *.
  - inversion O; assumption.
  - inversion O as [|x xs Sorted Above]; subst. constructor.
    + now apply IH with (v:=v).
    + apply Forall_forall. intros q I. rewrite Forall_forall in Above. apply Above.
      apply in_app_iff in I as [I|I]; apply in_app_iff; [left; exact I|right; simpl; auto].
Qed.
Theorem scale_rows_ordered : forall k rows acc out,
  StronglySorted Nat.lt (map fst acc ++ map fst rows) ->
  run_rows (scale_step k) rows acc = Some out -> ascending_keys out.
Proof.
  intros k rows. induction rows as [|[v a] rows IH]; intros acc out O E; cbn [run_rows scale_step] in E.
  - inversion E; subst out. unfold ascending_keys. now rewrite app_nil_r in O.
  - destruct (checked_wide (a*k)) as [z|]; [|discriminate].
    eapply IH; [|exact E]. unfold emit_nonzero. destruct (z =? 0).
    + eapply ascending_drop_middle with (v:=v). exact O.
    + rewrite map_app, <- app_assoc. cbn [map fst app]. exact O.
Qed.
Theorem finish_rows_ordered : forall rows acc out,
  StronglySorted Nat.lt (map fst acc ++ map fst rows) ->
  run_rows finish_step rows acc = Some out -> ascending_keys out.
Proof.
  induction rows as [|[v a] rows IH]; intros acc out O E; cbn [run_rows finish_step fst snd] in E.
  - inversion E; subst out. unfold ascending_keys. now rewrite app_nil_r in O.
  - eapply IH; [|exact E]. unfold emit_nonzero. destruct (a =? 0).
    + eapply ascending_drop_middle with (v:=v). exact O.
    + rewrite map_app, <- app_assoc. cbn [map fst app]. exact O.
Qed.
Theorem subtract_rows_ordered : forall rows acc out,
  ascending_keys acc -> run_rows subtract_step rows acc = Some out -> ascending_keys out.
Proof.
  induction rows as [|[v a] rows IH]; intros acc out O E; cbn [run_rows subtract_step fst snd] in E.
  - inversion E; subst out. exact O.
  - unfold subtract_step at 1 in E. cbn [fst snd] in E.
    destruct (map_sub_entry acc v a) as [next|] eqn:T; [|discriminate].
    eapply IH; [eapply map_sub_entry_ordered; eauto|exact E].
Qed.

Example descending_map_scale :
  machine_scaled (mkE [(9%nat,2);(3%nat,7);(6%nat,-4)] 5) (-2) =
  Some (mkE [(3%nat,-14);(6%nat,8);(9%nat,-4)] (-10)).
Proof. vm_compute. reflexivity. Qed.
Example descending_map_subtract :
  machine_subtract (mkE [(9%nat,2);(3%nat,7);(6%nat,-4)] 5)
                   (mkE [(6%nat,-4);(1%nat,5);(9%nat,1)] 1) =
  Some (mkE [(1%nat,-5);(3%nat,7);(9%nat,1)] 4).
Proof. vm_compute. reflexivity. Qed.
Example descending_map_finish :
  machine_finish (mkE [(9%nat,2);(3%nat,0);(6%nat,-4)] 5) 1 =
  Some {| terms := [(6%nat,-4);(9%nat,2)]; constant := 6 |}.
Proof. vm_compute. reflexivity. Qed.
(* Only the native order succeeds: adding 1 before subtracting 1 would
   overflow the initial Wide maximum. The logical exact range is unchanged. *)
Example map_range_checks_native_order :
  machine_static_range (fun _ => Some (1,1))
    (mkE [(9%nat,1);(3%nat,-1)] (wide_limit-1)) = Some (wide_limit-1,wide_limit-1).
Proof. vm_compute. reflexivity. Qed.
