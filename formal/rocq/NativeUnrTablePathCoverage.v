(* A completed translation has registered a variable for every new
   division. The intermediate with_div state need not have this property.
   Its first recursive variable call supplies the missing quotient. *)
From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Sorted.
From CppL Require Import Syntax Semantics Typing Checker Normalize Certificate Linear LinearConsistency.
From CppL Require NativeKernelLinearValues NativeKernelLinearState.
Import ListNotations.
Local Open Scope nat_scope.

Definition accounts_for (A B : state) :=
  forall w s t, mem_div (sdivs B) w s t = true ->
    mem_div (sdivs A) w s t = true \/
    exists x y i, t = Prim OQuot w s [x;y] /\ find_var (svarmap B) w s t = Some i.

Lemma prior : forall A, accounts_for A A.
Proof. intros A w s t H. now left. Qed.

Lemma account_next : forall A B C,
  accounts_for A B -> grows B C -> accounts_for B C -> accounts_for A C.
Proof.
  intros A B C First More Last w s t Hit.
  destruct (Last w s t Hit) as [Known|New]; [|now right].
  destruct (First w s t Known) as [Old|(x & y & i & Key & Read)]; [now left|].
  right. exists x,y,i. split; [exact Key|now apply More].
Qed.

Definition accounted (A : state) := consistent A /\ accounts_for empty A.

Lemma accounted_empty : accounted empty.
Proof. exact (conj consistent_empty (prior empty)). Qed.

(* The model state passed to define_conversion and define_division on
   a variable miss. A binding precedes either call, but no new division
   is visible until the second call has actually inserted one. *)
Lemma variable_prefix : forall A w s k,
  let i := length (svars A) in
  let v := mkV RValue w s k (enone 0) in
  let U := bound (with_varmap (with_var A v) w s k i) (evar i) w s in
  consistent A -> consistent U /\ grows A U /\ sdivs U = sdivs A.
Proof.
  intros * C. pose proof (bound_tables (with_varmap (with_var A v) w s k i) (evar i) w s) as T.
  split.
  - apply (consistent_tables _ _ T).
    assert (At : nth_error (svars (with_var A v)) i = Some v).
    { unfold i. cbn [with_var svars].
      rewrite nth_error_app2, Nat.sub_diag by apply Nat.le_refl. reflexivity. }
    eapply consistent_varmap; [now apply consistent_var|exact At|reflexivity ..].
  - split; [|destruct w; reflexivity].
    eapply grows_trans; [|exact (grows_tables _ _ T)].
    eapply grows_trans; [apply grows_var|apply grows_varmap].
Qed.

Lemma accounted_bound : forall A w s k,
  let i := length (svars A) in
  let v := mkV RValue w s k (enone 0) in
  accounted A -> accounted (bound (with_varmap (with_var A v) w s k i) (evar i) w s).
Proof.
  intros * [OK Before].
  destruct (variable_prefix A w s k OK) as (Valid & More & Same).
  split; [exact Valid|]. refine (account_next _ _ _ Before More _).
  intros u z t Known. left. now rewrite Same in Known.
Qed.

(* Every new entry of the expression cache comes from a call to value.
   A new variable can in turn request one conversion operand or at most
   two division operands. Count those before returning to the caller. *)
Definition value_growth k A B :=
  length (svalues B) + 2 * length (svars A) <= length (svalues A) + 2 * length (svars B) + k.

Definition table_growth k A B := accounts_for A B /\ value_growth k A B.

Lemma growth_same : forall k A, table_growth k A A.
Proof. intros. split; [apply prior|unfold value_growth; lia]. Qed.

Lemma growth_next : forall k l r A B C,
  table_growth k A B -> grows B C -> table_growth l B C -> k + l <= r -> table_growth r A C.
Proof.
  intros * [P U] G [Q V] Bound. split; [exact (account_next _ _ _ P G Q)|].
  unfold value_growth in *. lia.
Qed.

Lemma growth_wrap : forall k A B v,
  table_growth k A B -> table_growth k A (with_var B v).
Proof.
  intros * [P U]. split; [exact P|].
  unfold value_growth in *. cbn [with_var svalues svars]. rewrite app_length. cbn [length]. lia.
Qed.

Lemma value_stored : forall A B w s t e,
  table_growth 0 A B -> table_growth 1 A (with_value B w s t e).
Proof.
  intros * [P U]. split; [exact P|].
  unfold value_growth in *. cbn [with_value svalues svars]. rewrite app_length. cbn [length]. lia.
Qed.

Section Translation.
Variables (sig : nat -> option (list ty * ty)) (body : nat -> option term)
  (G : list ty) (nf : nat).
Local Abbreviation normal := (norm sig body nf).
Local Abbreviation val := (value sig body G nf).
Local Abbreviation var := (variable sig body G nf).
Local Abbreviation conv := (define_conversion sig body G nf).
Local Abbreviation div := (define_division sig body G nf).

Definition value_accounts n := forall A t w s B e,
  val n A t w s = Some (B,e) -> consistent A -> table_growth 1 A B.
Definition variable_accounts n := forall A w s fs B i,
  var n A w s fs = Some (B,i) -> consistent A -> table_growth 0 A B.
Definition conversion_accounts n := forall A i w s t B,
  conv n A i w s t = Some B -> consistent A -> table_growth 1 A B.
Definition division_accounts n := forall A w s x y B,
  div n A w s x y = Some B -> consistent A -> table_growth 2 A B.

Local Ltac expose H :=
  cbn [value variable define_conversion define_division] in H;
  fold val var conv div in H.

Lemma each_accounts : forall n w s ms A B ts, variable_accounts n ->
  each_var (fun A fs => var n A w s fs) w A ms = Some (B,ts) ->
  consistent A -> table_growth 0 A B.
Proof.
  intros n w s ms. induction ms as [|[fs c] ms IH]; intros A B ts Step H C; cbn [each_var] in H.
  - injection H as <- <-. apply growth_same.
  - destruct (var n A w s fs) as [[U i]|] eqn:E; [|discriminate].
    destruct (each_var _ w U ms) as [[V entries]|] eqn:F; [|discriminate]. injection H as <- <-.
    pose proof (proj1 (proj2 (translation_keeps sig body G nf n))) as X.
    pose proof (proj1 (X _ _ _ _ _ _ E C)) as CU.
    destruct (each_var_keeps _ _ _ _ n w s ms _ _ _ X F CU) as (_ & More & _).
    exact (growth_next 0 0 0 _ _ _ (Step _ _ _ _ _ _ E C) More (IH _ _ _ Step F CU) (le_n 0)).
Qed.

Lemma value_additions : forall n, variable_accounts n -> value_accounts (S n).
Proof.
  intros n Step A t w s B e H C. expose H.
  destruct (find_value (svalues A) w s (normal t)).
  { injection H as <- <-. apply growth_same. }
  destruct (fst (read w s (normal t))) as [|m ms].
  { injection H as <- <-. apply value_stored, growth_same. }
  destruct (single (m :: ms) (snd (read w s (normal t)))) as [fs|].
  { destruct (var n A w s fs) as [[U i]|] eqn:E; [|discriminate]. injection H as <- <-.
    apply value_stored. exact (Step _ _ _ _ _ _ E C). }
  destruct (each_var (fun A fs => var n A w s fs) w A (m :: ms)) as [[U ts]|] eqn:E;
    [|discriminate].
  pose proof (each_accounts _ _ _ _ _ _ _ Step E C) as Known.
  destruct w; injection H as <- <-; apply value_stored; [exact Known|].
  exact (growth_wrap _ _ _ (mkV RWrap (S w) s (normal t)
    (mkE ts (centered (S w) (snd (read (S w) s (normal t)))))) Known).
Qed.

Lemma variable_additions : forall n,
  conversion_accounts n -> division_accounts n -> variable_accounts (S n).
Proof.
  intros n Cv Dv A w s fs B i H C. expose H. set (k := rfactors w s fs) in *.
  destruct (find_var (svarmap A) w s k) as [j|] eqn:Miss.
  { injection H as <- <-. apply growth_same. }
  set (v := mkV RValue w s k (enone 0)) in *.
  set (T := with_varmap (with_var A v) w s k (length (svars A))) in *.
  set (U := bound T (evar (length (svars A))) w s) in *.
  destruct (variable_prefix A w s k C) as (CU & _ & Same).
  fold v T U in CU, Same.
  assert (Finish : forall R l, l <= 2 -> table_growth l U R -> table_growth 0 A R).
  { intros R l Small [Prev Count]. split; [unfold accounts_for in Prev; now rewrite Same in Prev|].
    unfold value_growth in *. unfold U,T in Count. destruct w;
      cbn [bound constrain with_cons with_varmap with_var svars svalues] in Count;
      rewrite app_length in Count; cbn [length] in Count; lia. }
  assert (Plain : Some (U, length (svars A)) = Some (B,i) -> table_growth 0 A B)
    by (intros E; injection E as <- <-; apply (Finish U 2 (le_n _)), growth_same).
  clearbody U. clear T v. clearbody k.
  destruct fs as [|f [|g fs]]; try exact (Plain H).
  destruct k as [|?|?|o w' s' ts|?|?|?|?]; try exact (Plain H).
  destruct o; destruct ts as [|a [|b [|c ts]]]; try exact (Plain H).
  all: cbn [is_division andb] in H.
  all: lazymatch type of H with (if ?b then _ else _) = _ => destruct b end; try exact (Plain H).
  all: lazymatch type of H with
       | match conv _ _ _ _ _ _ with _ => _ end = _ =>
           destruct (conv _ _ _ _ _ _) as [R|] eqn:E; [|discriminate];
           injection H as <- <-; exact (Finish _ 1 (le_S _ _ (le_n _)) (Cv _ _ _ _ _ _ E CU))
       | match div _ _ _ _ _ _ with _ => _ end = _ =>
           destruct (div _ _ _ _ _ _) as [R|] eqn:E; [|discriminate];
           injection H as <- <-; exact (Finish _ 2 (le_n _) (Dv _ _ _ _ _ _ E CU))
       end.
Qed.

Lemma conversion_additions : forall n, value_accounts n -> conversion_accounts (S n).
Proof.
  intros n Step A i w s t B H C. expose H.
  destruct (type_of sig G t) as [[fw fs| | |]|]; try discriminate.
  destruct (val n A t fw fs) as [[U e]|] eqn:E; [|discriminate].
  pose proof (Step _ _ _ _ _ _ E C) as Known.
  pose proof (growth_wrap _ _ _ (mkV RWrap w s (Prim OConvert w s [t]) e) Known) as Wrapped.
  destruct fw, w; try (injection H as <-; first [exact Known|exact Wrapped]).
  lazymatch type of H with (if ?b then _ else _) = _ => destruct b end;
    injection H as <-; [exact Known|exact Wrapped].
Qed.

Lemma quotient_prefix : forall n A w s a b P q,
  let qt := Prim OQuot w s [a;b] in
  variable_accounts n -> consistent A ->
  var n (with_div A w s qt) w s [qt] = Some (P,q) ->
  consistent P /\ grows A P /\ table_growth 0 A P.
Proof.
  intros * X C E1. set (U := with_div A w s qt) in *.
  assert (CU : consistent U) by (eapply (consistent_same A); [reflexivity .. | exact C]).
  destruct (proj1 (proj2 (translation_keeps sig body G nf n)) _ _ _ _ _ _ E1 CU)
    as (CP & More & Found).
  split; [exact CP|]. split.
  - eapply grows_trans; [|exact More]. apply grows_same; reflexivity.
  - destruct (X _ _ _ _ _ _ E1 CU) as [Prev Count]. split; [|exact Count].
    intros u z t Known. destruct (Prev u z t Known) as [Member|New]; [|now right].
    cbn [U with_div sdivs] in Member. rewrite NativeKernelLinearValues.mem_div_app in Member.
    apply orb_true_iff in Member as [Prior|Fresh]; [now left|].
    cbn [mem_div] in Fresh. rewrite orb_false_r in Fresh.
    apply key_eqb_iff in Fresh as (-> & -> & ->).
    right. exists a,b,q. exact (conj eq_refl Found).
Qed.

Lemma division_additions : forall n,
  value_accounts n -> variable_accounts n -> division_accounts (S n).
Proof.
  intros n V X A w s a b B H C. expose H.
  set (qt := Prim OQuot w s [a;b]) in *.
  destruct (mem_div (sdivs A) w s qt); [injection H as <-; apply growth_same|].
  set (U := with_div A w s qt) in *.
  destruct (translation_keeps sig body G nf n) as (Vk & Xk & _).
  destruct (var n U w s _) as [[P q]|] eqn:E1; [|discriminate].
  destruct (quotient_prefix n A w s a b P q X C E1) as (CP & _ & DP).
  destruct (var n P w s _) as [[R r]|] eqn:E2; [|discriminate].
  destruct (Xk _ _ _ _ _ _ E2 CP) as (CR & GR & _).
  pose proof (growth_next 0 0 0 _ _ _ DP GR (X _ _ _ _ _ _ E2 CP) (le_n _)) as DR.
  destruct (val n R a w s) as [[T d]|] eqn:E3; [|discriminate].
  destruct (Vk _ _ _ _ _ _ E3 CR) as (CT & GT & _).
  pose proof (growth_next 0 1 1 _ _ _ DR GT (V _ _ _ _ _ _ E3 CR) (le_n _)) as DT1.
  pose proof (growth_next 0 1 2 _ _ _ DR GT (V _ _ _ _ _ _ E3 CR) (le_S _ _ (le_n _))) as DT.
  assert (K : forall c, known_divisor T s c q r d = Some B -> table_growth 2 A B).
  { intros c E. unfold known_divisor in E.
    destruct ((-1 <=? c)%Z && (c <=? 1)%Z); [injection E as <-; exact DT|].
    destruct (negb s); injection E as <-; exact DT. }
  assert (J : unknown_divisor (val n T b w s) s d (evar r) = Some B -> table_growth 2 A B).
  { intros E. destruct (val n T b w s) as [[L l]|] eqn:E4; [|discriminate].
    destruct (Vk _ _ _ _ _ _ E4 CT) as (_ & GL & _).
    pose proof (growth_next 1 1 2 _ _ _ DT1 GL (V _ _ _ _ _ _ E4 CT) (le_n _)) as DL.
    cbn [unknown_divisor] in E. destruct (negb s); injection E as <-; exact DL. }
  destruct b as [|w0 s0 v0| | | | | |]; try exact (J H).
  destruct (Nat.eqb w0 w && Bool.eqb s0 s); [exact (K _ H)|exact (J H)].
Qed.

Theorem translation_accounts : forall n,
  value_accounts n /\ variable_accounts n /\ conversion_accounts n /\ division_accounts n.
Proof.
  induction n as [|n (V & X & C & D)].
  - repeat split; intros; discriminate.
  - split; [now apply value_additions|]. split; [now apply variable_additions|].
    split; [now apply conversion_additions|now apply division_additions].
Qed.

Lemma accounted_value : forall n A t w s B e,
  val n A t w s = Some (B,e) -> accounted A -> accounted B.
Proof.
  intros * Run [OK Before].
  destruct (proj1 (translation_keeps sig body G nf n) _ _ _ _ _ _ Run OK) as (Valid & More & _).
  split; [exact Valid|]. exact (account_next _ _ _ Before More
    (proj1 (proj1 (translation_accounts n) _ _ _ _ _ _ Run OK))).
Qed.

Lemma accounted_variable : forall n A w s fs B i,
  var n A w s fs = Some (B,i) -> accounted A -> accounted B.
Proof.
  intros * Run [OK Before].
  destruct (proj1 (proj2 (translation_keeps sig body G nf n)) _ _ _ _ _ _ Run OK)
    as (Valid & More & _).
  split; [exact Valid|]. exact (account_next _ _ _ Before More
    (proj1 (proj1 (proj2 (translation_accounts n)) _ _ _ _ _ _ Run OK))).
Qed.

(* The two calls inside define_division can take different depths.
   Their returned state is ready before the dividend is read. *)
Lemma accounted_pair : forall nq nr A w s a b P q R r,
  let qt := Prim OQuot w s [a;b] in
  accounted A ->
  var nq (with_div A w s qt) w s [qt] = Some (P,q) ->
  var nr P w s [Prim ORem w s [a;b]] = Some (R,r) ->
  accounted P /\ accounted R.
Proof.
  intros * [OK Before] Eq Er.
  destruct (quotient_prefix nq A w s a b P q (proj1 (proj2 (translation_accounts nq))) OK Eq)
    as (Valid & More & New & Count).
  assert (Good : accounted P) by exact (conj Valid (account_next _ _ _ Before More New)).
  exact (conj Good (accounted_variable _ _ _ _ _ _ _ Er Good)).
Qed.

Lemma accounted_each : forall n w s ms A B ts,
  each_var (fun A fs => var n A w s fs) w A ms = Some (B,ts) ->
  accounted A -> accounted B.
Proof.
  intros * Run [OK Before].
  destruct (each_var_keeps _ _ _ _ n w s ms _ _ _
    (proj1 (proj2 (translation_keeps sig body G nf n))) Run OK) as (Valid & More & _).
  split; [exact Valid|]. exact (account_next _ _ _ Before More
    (proj1 (each_accounts _ _ _ _ _ _ _ (proj1 (proj2 (translation_accounts n))) Run OK))).
Qed.

Lemma value_count : forall n A t w s B e,
  val n A t w s = Some (B,e) -> accounted A -> accounted B /\ value_growth 1 A B.
Proof.
  intros * Run Good. split; [exact (accounted_value _ _ _ _ _ _ _ Run Good)|].
  exact (proj2 (proj1 (translation_accounts n) _ _ _ _ _ _ Run (proj1 Good))).
Qed.

(* truth can obtain the two operands of a comparison and also fall back
   to the Boolean expression. Negating the proposition changes no table. *)
Lemma truth_count : forall n A t h B,
  truth sig body G nf n A t h = Some B -> accounted A -> accounted B /\ value_growth 3 A B.
Proof.
  induction n as [|n IH]; intros A t h B H OK; [discriminate|].
  cbn [truth] in H. fold val (truth sig body G nf) in H.
  assert (Fallback : forall U, accounted U -> value_growth 2 A U ->
    match val n U t 1 false with
    | Some (V,e) => Some (equal V e (enone (if h then 1 else 0)))
    | None => None end = Some B -> accounted B /\ value_growth 3 A B).
  { intros U Good Count E. destruct (val n U t 1 false) as [[V e]|] eqn:Ev; [|discriminate].
    injection E as <-. destruct (value_count _ _ _ _ _ _ _ Ev Good) as [Done More].
    split; [exact Done|]. unfold value_growth in *. cbn [equal before constrain with_cons svars svalues]. lia. }
  assert (Start : value_growth 2 A A) by (unfold value_growth; lia).
  destruct t as [|w s v| |o w s ts| | | |]; cbn beta iota zeta in H; try exact (Fallback A OK Start H).
  - destruct (Bool.eqb _ _); injection H as <-; (split; [exact OK|unfold value_growth; cbn [constrain with_cons svars svalues]; lia]).
  - destruct ts as [|a [|b [|c ts]]]; destruct o; cbn [is_comparison is_fits] in H;
      try exact (Fallback A OK Start H); try exact (IH _ _ _ _ H OK).
    all: destruct (val n A a w s) as [[U l]|] eqn:E; [|discriminate];
      destruct (val n U b w s) as [[V r]|] eqn:F; [|discriminate];
      destruct (value_count _ _ _ _ _ _ _ E OK) as [Mid C1];
      destruct (value_count _ _ _ _ _ _ _ F Mid) as [Good C2].
    all: assert (Both : value_growth 2 A V) by (unfold value_growth in *; lia);
      assert (Done : accounted V /\ value_growth 3 A V) by (split; [exact Good|unfold value_growth in *; lia]).
    all: try solve [destruct h; injection H as <-; exact Done].
    all: destruct (Linear.exact _ l r) as [x|];
      [destruct h,w; injection H as <-; exact Done|].
    all: destruct (product_fits V l r w s);
      [destruct h; injection H as <-; exact Done|exact (Fallback V Good Both H)].
Qed.

Lemma fact_count : forall n A F B,
  fact sig body G nf n A F = Some B -> accounted A -> accounted B /\ value_growth 3 A B.
Proof.
  intros * H OK. unfold fact in H. fold normal val in H.
  destruct F as [[w s| | |] a b| | | | | |]; try discriminate.
  assert (General :
    match val n A a w s with
    | Some (U,l) => match val n U b w s with
      | Some (V,r) => Some (equal V l r) | None => None end
    | None => None end = Some B -> accounted B /\ value_growth 3 A B).
  { intros E. destruct (val n A a w s) as [[U l]|] eqn:L; [|discriminate].
    destruct (val n U b w s) as [[V r]|] eqn:R; [|discriminate]. injection E as <-.
    destruct (value_count _ _ _ _ _ _ _ L OK) as [Mid C1].
    destruct (value_count _ _ _ _ _ _ _ R Mid) as [Good C2].
    split; [exact Good|]. unfold value_growth in *. cbn [equal before constrain with_cons svars svalues]. lia. }
  destruct (Nat.eqb w 1 && negb s); [|exact (General H)].
  destruct (normal b); try exact (truth_count _ _ _ _ _ H OK);
    destruct (normal a); first [exact (General H) | exact (truth_count _ _ _ _ _ H OK)].
Qed.

Lemma facts_count : forall n Fs A B,
  facts sig body G nf n A Fs = Some B -> accounted A -> accounted B /\ value_growth (3 * length Fs) A B.
Proof.
  intros n Fs. induction Fs as [|F Fs IH]; intros A B H OK; cbn [facts] in H.
  - injection H as <-. split; [exact OK|unfold value_growth; lia].
  - destruct (fact sig body G nf n A F) as [U|] eqn:E; [|discriminate].
    destruct (fact_count _ _ _ _ E OK) as [Mid C1].
    destruct (IH _ _ H Mid) as [Done C2]. split; [exact Done|].
    unfold value_growth in *. cbn [length]. lia.
Qed.

Theorem prefix_count : forall Fs B,
  (exists depth, forall n, depth <= n -> facts sig body G nf n empty Fs = Some B) ->
  accounted B /\ length (svalues B) <= 2 * length (svars B) + 3 * length Fs.
Proof.
  intros Fs B [n Run]. destruct (facts_count _ _ _ _ (Run n (le_n n)) accounted_empty)
    as [Done Bound]. split; [exact Done|].
  unfold value_growth in Bound. cbn [svalues svars empty length] in Bound. lia.
Qed.

Lemma accounted_truth : forall n A t h B,
  truth sig body G nf n A t h = Some B -> accounted A -> accounted B.
Proof. intros. exact (proj1 (truth_count _ _ _ _ _ H H0)). Qed.

Lemma accounted_fact : forall n A F B,
  fact sig body G nf n A F = Some B -> accounted A -> accounted B.
Proof. intros. exact (proj1 (fact_count _ _ _ _ H H0)). Qed.

Lemma accounted_facts : forall n Fs A B,
  facts sig body G nf n A Fs = Some B -> accounted A -> accounted B.
Proof. intros. exact (proj1 (facts_count _ _ _ _ H H0)). Qed.

Theorem prefix_accounts : forall Fs B,
  (exists depth, forall n, depth <= n -> facts sig body G nf n empty Fs = Some B) ->
  accounted B.
Proof. intros. exact (proj1 (prefix_count _ _ H)). Qed.
End Translation.

(* Each key in the ordered cache occurs in the model's list. The latter
   may contain repetitions, so only injection in this direction is needed. *)
Lemma value_rows_bound : forall xt A, NativeKernelLinearState.value_table xt A ->
  length xt <= length (svalues A).
Proof.
  intros xt A [Sorted [Rows _]].
  assert (Unique : NoDup (map (@fst _ _) xt)).
  { clear Rows. induction Sorted as [|[[[w s] t] e] tail Less IH Later]; constructor; [|exact IH].
    intro Mem. apply in_map_iff in Mem as ([[[u z] v] r] & Same & Found).
    injection Same as -> -> ->. apply Forall_forall with (x := (w,s,t,r)) in Later; [|exact Found].
    exact (NativeKernelLinearValues.key_lt_irrefl (w,s,t) Later). }
  assert (Inside : incl (map (@fst _ _) xt) (map (@fst _ _) (svalues A))).
  { intros key Member. apply in_map_iff in Member as ([[[w s] t] [rs k]] & <- & Seen).
    destruct (Rows _ _ _ _ _ Seen) as (e & Name & _). apply in_map_iff.
    exists (w,s,t,e). split; [reflexivity|]. exact (find_value_in _ _ _ _ _ Name). }
  pose proof (NoDup_incl_length Unique Inside) as Bound. now rewrite !map_length in Bound.
Qed.

Definition cache_room (k : nat) A :=
  length (svalues A) <= 2 * length (svars A) + k.

Lemma cache_after : forall k extra A B,
  cache_room k A -> value_growth extra A B -> cache_room (k + extra) B.
Proof. unfold cache_room, value_growth. intros. lia. Qed.

Lemma cache_bound : forall k A w s t,
  let i := length (svars A) in
  let v := mkV RValue w s t (enone 0) in
  cache_room k A -> cache_room k (bound (with_varmap (with_var A v) w s t i) (evar i) w s).
Proof.
  intros * H. unfold cache_room in *. destruct w;
    cbn [bound constrain with_cons with_varmap with_var svars svalues]; rewrite app_length; lia.
Qed.

Theorem prefix_variable_room : forall sig body G nf Fs A n w s fs B i,
  (exists depth, forall r, depth <= r -> facts sig body G nf r empty Fs = Some A) ->
  variable sig body G nf n A w s fs = Some (B,i) ->
  accounted B /\ cache_room (3 * length Fs) B.
Proof.
  intros * Prior Run. destruct (prefix_count _ _ _ _ _ _ Prior) as [OK Space].
  split; [exact (accounted_variable _ _ _ _ _ _ _ _ _ _ _ Run OK)|].
  pose proof (proj2 (proj1 (proj2 (translation_accounts sig body G nf n)) _ _ _ _ _ _ Run (proj1 OK))) as Growth.
  unfold cache_room, value_growth in *. lia.
Qed.
