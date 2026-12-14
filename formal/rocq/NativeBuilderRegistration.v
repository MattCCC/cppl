(* The index guard, append-only variable slots, and value-cache registration
   used in linear.cpp. These are source-level data operation contracts. The
   complete Builder, including conversion/division recursion, is not proved. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Linear NativeBudget.
Import ListNotations.

(* The size is mathematical nat; the comparison is over Z to avoid allocating
   an enormous unary numeral merely to check a uint32_t boundary. *)
Definition native_variable_index (n : nat) : option nat :=
  if (Z.of_nat n <=? uint32_max)%Z then Some n else None.

Theorem native_variable_index_exact : forall n i,
  native_variable_index n = Some i -> i = n /\ (0 <= Z.of_nat i <= uint32_max)%Z.
Proof.
  intros n i E. unfold native_variable_index in E.
  destruct (Z.of_nat n <=? uint32_max)%Z eqn:B; [|discriminate].
  apply Z.leb_le in B. inversion E; subst. split; [reflexivity|lia].
Qed.
Theorem native_variable_index_complete : forall n,
  (Z.of_nat n <= uint32_max)%Z -> native_variable_index n = Some n.
Proof. intros n H. unfold native_variable_index. apply Z.leb_le in H. now rewrite H. Qed.
Theorem native_variable_index_refuses : forall n,
  (uint32_max < Z.of_nat n)%Z -> native_variable_index n = None.
Proof. intros n H. unfold native_variable_index. apply Z.leb_gt in H. now rewrite H. Qed.

Definition native_append_variable (s : state) (v : avar) : option (state * nat) :=
  match native_variable_index (length (svars s)) with
  | Some i => Some (with_var s v,i)
  | None => None
  end.

Theorem append_variable_exact : forall s v s' i,
  native_append_variable s v = Some (s',i) ->
  i = length (svars s) /\ s' = with_var s v /\
  (Z.of_nat i <= uint32_max)%Z.
Proof.
  intros s v s' i E. unfold native_append_variable in E.
  destruct (native_variable_index (length (svars s))) as [j|] eqn:J; [|discriminate].
  apply native_variable_index_exact in J as [J B]. inversion E; subst.
  split; [reflexivity|]. split; [reflexivity|lia].
Qed.
Theorem append_variable_new_slot : forall s v s' i,
  native_append_variable s v = Some (s',i) ->
  nth_error (svars s) i = None /\ nth_error (svars s') i = Some v.
Proof.
  intros s v s' i E. apply append_variable_exact in E as [-> [-> _]].
  cbn [with_var svars]. split.
  - apply nth_error_None. lia.
  - rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.
Theorem append_variable_old_slots : forall s v s' i j,
  native_append_variable s v = Some (s',i) -> (j < length (svars s))%nat ->
  nth_error (svars s') j = nth_error (svars s) j /\ j <> i.
Proof.
  intros s v s' i j E B. apply append_variable_exact in E as [-> [-> _]].
  cbn [with_var svars]. split; [now rewrite nth_error_app1|lia].
Qed.

(* Registration precedes adding bounds and recursing on the defining primitive.
   Reusing a cached key leaves the entire state unchanged. *)
Definition native_register_value (s : state) (w : nat) (signedness : bool)
    (t : term) : option (state * nat) :=
  match find_var (svarmap s) w signedness t with
  | Some i => Some (s,i)
  | None =>
      match native_append_variable s (mkV RValue w signedness t (enone 0%Z)) with
      | Some (s',i) => Some (with_varmap s' w signedness t i,i)
      | None => None
      end
  end.
Definition native_varmap_valid (s : state) : Prop :=
  forall w signedness t i, In (w,signedness,t,i) (svarmap s) ->
  exists v, nth_error (svars s) i = Some v /\
    arole v = RValue /\ aw v = w /\ asg v = signedness /\ aterm v = t.

Lemma varmap_key_found : forall m w signedness t i,
  find_var m w signedness t = Some i -> In (w,signedness,t,i) m.
Proof.
  induction m as [|[[[w' s'] t'] i'] m IH]; intros w s t i E;
    cbn [find_var] in E; [discriminate|].
  destruct (key_eqb w s t w' s' t') eqn:K.
  - unfold key_eqb in K. repeat rewrite andb_true_iff in K.
    destruct K as [[W S] T]. apply Nat.eqb_eq in W. apply Bool.eqb_prop in S.
    apply term_eqb_eq in T. inversion E; subst. left. reflexivity.
  - right. eapply IH; exact E.
Qed.
(* The existing syntax library proves the soundness direction of equality.
   Registration also needs the reflexive direction to guarantee a cache hit. *)
Lemma native_term_list_eqb_refl : forall ts,
  Forall (fun t => term_eqb t t = true) ts ->
  (fix go (l l' : list term) {struct l} : bool :=
      match l, l' with
      | [], [] => true
      | x::xs, y::ys => term_eqb x y && go xs ys
      | _,_ => false
      end) ts ts = true.
Proof.
  intros ts H. induction H as [|x xs X Xs IH]; [reflexivity|].
  change (term_eqb x x && (fix go (l l' : list term) {struct l} : bool :=
      match l,l' with [],[] => true | a::rest,b::rest' => term_eqb a b && go rest rest' | _,_ => false end) xs xs = true).
  now rewrite X, IH.
Qed.
Lemma native_term_eqb_refl : forall t, term_eqb t t = true.
Proof.
  induction t as [i|w s v|d ts H|o w s ts H|D i u Hu|D u v Hu Hv|F b|o T ts H] using term_ind'.
  - cbn [term_eqb]. apply Nat.eqb_refl.
  - cbn [term_eqb]. now rewrite Nat.eqb_refl, Bool.eqb_reflx, Z.eqb_refl.
  - cbn [term_eqb]. rewrite Nat.eqb_refl. cbn [andb]. apply native_term_list_eqb_refl. exact H.
  - cbn [term_eqb]. rewrite Nat.eqb_refl, Bool.eqb_reflx.
    destruct o; cbn [op_eqb andb]; apply native_term_list_eqb_refl; exact H.
  - cbn [term_eqb]. now rewrite ty_eqb_refl, Nat.eqb_refl, Hu.
  - cbn [term_eqb]. now rewrite ty_eqb_refl, Hu, Hv.
  - cbn [term_eqb]. rewrite Z.eqb_refl. destruct F; reflexivity.
  - cbn [term_eqb]. rewrite ty_eqb_refl. destruct o; cbn [fop_eqb andb];
      apply native_term_list_eqb_refl; exact H.
Qed.

Lemma varmap_find_append : forall m w signedness t i,
  find_var m w signedness t = None ->
  find_var (m++[(w,signedness,t,i)]) w signedness t = Some i.
Proof.
  induction m as [|[[[w' s'] t'] i'] m IH]; intros w s t i E.
  - cbn [app find_var]. unfold key_eqb. rewrite Nat.eqb_refl, Bool.eqb_reflx, native_term_eqb_refl. reflexivity.
  - cbn [app find_var] in *. destruct (key_eqb w s t w' s' t'); [discriminate|].
    eapply IH; exact E.
Qed.
Theorem native_register_value_cached : forall s w sign t i,
  find_var (svarmap s) w sign t = Some i -> native_register_value s w sign t = Some (s,i).
Proof. intros s w sign t i E. unfold native_register_value. now rewrite E. Qed.
Theorem native_register_value_stable : forall s w sign t s' i,
  native_register_value s w sign t = Some (s',i) ->
  find_var (svarmap s') w sign t = Some i.
Proof.
  intros s w sign t s' i E. unfold native_register_value in E.
  destruct (find_var (svarmap s) w sign t) as [j|] eqn:C.
  - inversion E; subst. exact C.
  - destruct (native_append_variable s (mkV RValue w sign t (enone 0%Z))) as [[u j]|] eqn:A; [|discriminate].
    apply append_variable_exact in A as [_ [-> _]]. inversion E; subst.
    cbn [with_varmap with_var svarmap]. apply varmap_find_append. exact C.
Qed.
(* Registration depends on the table view. The Builder machine uses the
   view independently of its source-level registration proofs. *)
From CppL Require Import NativeTypedTables NativeOrderedTable NativeOrderedSearch.
Definition register_variable_table s t w sign term : option (state * ordered_tree (typed_key*nat) * nat) :=
  match native_register_value s w sign term with
  | None => None
  | Some (next,i) => Some (next,typed_insert t (w,sign,term) i,i) end.
Theorem register_variable_table_exact : forall s t w sign term s' t' i,
  variable_table_agrees s t -> register_variable_table s t w sign term = Some (s',t',i) ->
  variable_table_agrees s' t' /\ native_register_value s w sign term = Some (s',i) /\
  typed_lookup t' (w,sign,term) = Some i.
Proof.
  intros s t w sign term s' t' i [O Lookup] E. unfold register_variable_table in E.
  destruct (native_register_value s w sign term) as [[next j]|] eqn:R; [|discriminate].
  inversion E; subst s' t' i; clear E. split; [|split; [reflexivity|]].
  - split; [apply typed_insert_ordered; exact O|]. intros w' sign' t'.
    unfold native_register_value in R. destruct (find_var (svarmap s) w sign term) as [old|] eqn:F.
    + inversion R; subst next j. pose proof (Lookup w sign term) as Hit. rewrite F in Hit.
      assert (Flag : snd (@tree_insert typed_key nat typed_compare (w,sign,term) old t) = false).
      { rewrite insert_flag_exact. unfold typed_lookup in Hit. now rewrite Hit. }
      unfold typed_insert. rewrite insert_hit_unchanged by exact Flag. apply Lookup.
    + destruct (native_append_variable s (mkV RValue w sign term (enone 0%Z))) as [[u idx]|] eqn:A; [|discriminate].
      apply append_variable_exact in A as [_ [-> _]]. inversion R; subst next j.
      cbn [with_varmap with_var svarmap].
      destruct (typed_compare (w',sign',t') (w,sign,term)) eqn:C.
      * apply typed_compare_equal in C. inversion C; subst w' sign' t'.
        rewrite typed_insert_same, Lookup,F by exact O. symmetry. now apply varmap_find_append.
      * assert (N : (w',sign',t')<>(w,sign,term)) by (intro H; apply typed_compare_equal in H; congruence).
        rewrite typed_insert_other by assumption. rewrite Lookup. symmetry. now apply varmap_append_other.
      * assert (N : (w',sign',t')<>(w,sign,term)) by (intro H; apply typed_compare_equal in H; congruence).
        rewrite typed_insert_other by assumption. rewrite Lookup. symmetry. now apply varmap_append_other.
  - rewrite typed_insert_same, Lookup by exact O. unfold native_register_value in R.
    destruct (find_var (svarmap s) w sign term) as [old|]; [inversion R; reflexivity|reflexivity].
Qed.

Theorem native_register_value_preserves : forall s w sign t s' i,
  native_varmap_valid s -> native_register_value s w sign t = Some (s',i) ->
  native_varmap_valid s'.
Proof.
  intros s w sign t s' i V E. unfold native_register_value in E.
  destruct (find_var (svarmap s) w sign t) as [j|] eqn:C.
  - inversion E; subst. exact V.
  - destruct (native_append_variable s (mkV RValue w sign t (enone 0%Z))) as [[u j]|] eqn:A; [|discriminate].
    apply append_variable_exact in A as [J [U _]]. subst u j. inversion E; subst s' i.
    intros w' sign' t' i' H. cbn [with_varmap with_var svarmap svars] in H |- *.
    apply in_app_or in H as [H|[H|[]]].
    + destruct (V _ _ _ _ H) as [v [N P]]. exists v. split; [|exact P].
      rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
    + inversion H; subst w' sign' t' i'. exists (mkV RValue w sign t (enone 0%Z)).
      rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. simpl. repeat split; reflexivity.
Qed.
Theorem native_register_value_slot : forall s w sign t s' i,
  native_varmap_valid s -> native_register_value s w sign t = Some (s',i) ->
  exists v, nth_error (svars s') i = Some v /\ arole v = RValue /\
      aw v = w /\ asg v = sign /\ aterm v = t.
Proof.
  intros s w sign t s' i V E.
  pose proof (native_register_value_preserves _ _ _ _ _ _ V E) as V'.
  apply V'. apply varmap_key_found. eapply native_register_value_stable. exact E.
Qed.
Corollary native_register_value_idempotent : forall s w sign t s' i,
  native_register_value s w sign t = Some (s',i) ->
  native_register_value s' w sign t = Some (s',i).
Proof. intros. apply native_register_value_cached. eapply native_register_value_stable; eauto. Qed.

(* A narrowed range is inserted only once, as in emplace/try_emplace. The
   existing range wins; successful insertion cannot replace earlier metadata. *)
Definition native_register_range (s : state) (i : nat) (r : Z*Z) : state :=
  match find_range (sranges s) i with Some _ => s | None => with_range s i r end.
Definition ranges_hold (s : state) (sg : nat -> Z) : Prop :=
  Forall (fun p : nat*(Z*Z) => (fst (snd p) <= sg (fst p) <= snd (snd p))%Z) (sranges s).
Theorem native_register_range_preserves : forall s i lo hi sg,
  ranges_hold s sg -> (lo <= sg i <= hi)%Z ->
  ranges_hold (native_register_range s i (lo,hi)) sg.
Proof.
  intros s i lo hi sg H B. unfold native_register_range.
  destruct (find_range (sranges s) i); [exact H|].
  unfold ranges_hold in *. cbn [with_range sranges]. apply Forall_app. split; [exact H|].
  constructor; [exact B|constructor].
Qed.

(* The actual Linear model already proves validity of its range metadata in
   Good. Recover a singleton range from that theorem instead of assuming
   the separate range_valid premise of the operational fragment. *)
From CppL Require Import Semantics Typing Certificate NativeBuilderArithmetic
  NativeBuilderTableLookup NativeBuilderMachine NativeBuilderSource.
Section RangeMetadata.
Variable sig : nat -> option (list ty * ty).
Hypothesis sig_ok : forall d ps R, sig d = Some (ps,R) -> ty_ok R = true.
Variable Abs : Type.
Variable I : interp Abs.
Hypothesis proj_ok : forall id obs i v T,
  ty_ok (TValue id obs) = true -> dom Abs I (TValue id obs) v ->
  nth_error obs i = Some T -> dom Abs I T (i_proj Abs I (TValue id obs) i v).
Hypothesis elem_ok : forall U k v X x,
  ty_ok (TIndexed U k) = true -> dom Abs I (TIndexed U k) v ->
  is_int X = true -> dom Abs I X x -> dom Abs I U (i_elem Abs I (TIndexed U k) v x).
Hypothesis call_ok : forall d ps R args,
  sig d = Some (ps,R) -> Forall2 (dom Abs I) ps args -> dom Abs I R (i_call Abs I d args).
Variable G : list ty.
Variable rho : list (val Abs).
Hypothesis Henv : env_ok Abs I G rho.

Theorem native_range_metadata_valid : forall s sg,
  @Good sig Abs I G rho s -> @agrees Abs I rho (svars s) sg ->
  range_valid (native_range_lookup s) sg.
Proof.
  intros s sg HG A v lo hi E.
  unfold native_range_lookup in E.
  destruct (nth_error (svars s) v) as [known|] eqn:N; [|discriminate].
  destruct (arole known) eqn:R; [|discriminate].
  rewrite tree_find_range_exact in E.
  change (var_range s v known = Some (lo,hi)) in E.
  assert (Range : range_terms s [(v,1%Z)] 0 0 = Some (lo,hi)).
  { cbn [range_terms]. rewrite N,R,E. cbn [fst snd].
    change (Some ((0+1*lo)%Z,(0+1*hi)%Z) = Some (lo,hi)).
    replace (0+1*lo)%Z with lo by ring. replace (0+1*hi)%Z with hi by ring. reflexivity. }
  assert (B : (lo <= 0 + linear sg [(v,1%Z)] <= hi)%Z).
  { eapply range_terms_sound; eauto; lia. }
  change (lo <= 0 + (1*sg v+0) <= hi)%Z in B. lia.
Qed.
Theorem source_range_sound_from_good : forall src s e lo hi sg,
  @Good sig Abs I G rho s -> @agrees Abs I rho (svars s) sg ->
  execute_builder_source src (RunStaticRange s e) = Some (RangeResult (lo,hi)) ->
  (lo <= eval_e sg e <= hi)%Z.
Proof.
  intros src s e lo hi sg HG A E.
  eapply source_range_sound; [eapply native_range_metadata_valid; eauto|exact E].
Qed.
End RangeMetadata.

Definition registration_empty : state := mkS [] [] [] [] [] [] [].
Example registration_reuses_slot :
  match native_register_value registration_empty 8 false (Var 0) with
  | Some (s,i) => native_register_value s 8 false (Var 0) = Some (s,i)
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

(* Restricted source syntax for the four identical checked index casts.
   The cast uses the modulo semantics of conversion to unsigned 32 bits;
   the size guard must make that conversion exact. This fragment ends at
   the cast, before push_back or any recursive Builder call. *)
From Stdlib Require Import String.
From CppL Require Import NativeBuilderGrammar.
Local Open Scope string_scope.
Inductive allocation_destination := AllocateIndex | AllocateWrap.
Definition allocation_guard_syntax (indent : string) (dest : allocation_destination) : list string :=
  [String.append indent "if (system_.variables.size() > std::numeric_limits<std::uint32_t>::max()) {";
   String.append indent "    return fail(""the arithmetic system has more representable variables than the core allows"");";
   String.append indent "}";
   String.append indent
     (match dest with
      | AllocateIndex => "const auto index = static_cast<std::uint32_t>(system_.variables.size());"
      | AllocateWrap => "const auto wrap = static_cast<std::uint32_t>(system_.variables.size());"
      end)].
Definition compile_allocation_guard (src : list string) : option allocation_destination :=
  match read_production [(allocation_guard_syntax "        " AllocateIndex,AllocateIndex);
                         (allocation_guard_syntax "        " AllocateWrap,AllocateWrap);
                         (allocation_guard_syntax "            " AllocateWrap,AllocateWrap)] src with
  | Some (dest,[]) => Some dest
  | _ => None
  end.
Definition execute_checked_cast (size : Z) : option Z :=
  if ((size <? 0) || (uint32_max <? size))%Z then None else Some (size mod 2^32)%Z.
Definition execute_allocation_source (src : list string) (size : Z) : option Z :=
  match compile_allocation_guard src with Some _ => execute_checked_cast size | None => None end.
Theorem checked_cast_exact : forall size result,
  execute_checked_cast size = Some result -> (0 <= size <= uint32_max)%Z /\ result = size.
Proof.
  intros size result E. unfold execute_checked_cast in E.
  destruct (size <? 0)%Z eqn:L; [discriminate|]. cbn [orb] in E.
  destruct (uint32_max <? size)%Z eqn:U; [discriminate|].
  apply Z.ltb_ge in L,U. inversion E; subst result. split; [lia|].
  apply Z.mod_small. unfold uint32_max in U. lia.
Qed.
Theorem allocation_source_exact : forall src size result,
  execute_allocation_source src size = Some result -> (0 <= size <= uint32_max)%Z /\ result = size.
Proof.
  intros src size result E. unfold execute_allocation_source in E.
  destruct (compile_allocation_guard src); [now apply checked_cast_exact in E|discriminate].
Qed.
Theorem allocation_source_refines_index : forall src n result,
  execute_allocation_source src (Z.of_nat n) = Some result ->
  native_variable_index n = Some n /\ result = Z.of_nat n.
Proof.
  intros src n result E. apply allocation_source_exact in E as [[_ H] ->].
  split; [now apply native_variable_index_complete|reflexivity].
Qed.
Example allocation_source_max :
  execute_allocation_source (allocation_guard_syntax "        " AllocateIndex) uint32_max = Some uint32_max.
Proof. vm_compute. reflexivity. Qed.
Example allocation_source_overflow :
  execute_allocation_source (allocation_guard_syntax "        " AllocateIndex) (uint32_max+1)%Z = None.
Proof. vm_compute. reflexivity. Qed.
