(* The only two explicit exchanges in the source both index the same
   by-value vector. The order of evaluating these operands is open. *)
From Stdlib Require Import List String Bool Arith ZArith Relations Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeKernelProgram
  NativeKernelEncoding NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrMarks NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferGuarded
  NativeUnrBufferUnwind NativeUnrBufferVisible NativeUnrBufferWorld NativeUnrBufferLinks
  NativeUnrBufferBindings NativeUnrBufferStatements NativeUnrBufferOrigins NativeUnrBufferDirect NativeUnrBufferEmplace NativeUnrBufferProjections.
From CppL Require NativeUnrRun NativeUnrLibrary NativeUnrSource NativeCxxOperands NativeCxxHeapLogic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation enter := (NativeUnrHost.entered captured).

Definition swaps (f : func) := filter (fun e => match e with
  | ECall (EId "std::swap" _) _ => true | _ => false end) (function_expressions f).
Definition object := EId "operands" [].
Definition item z := EIndex object (EInt z SufNone).
Definition exchange := ECall (EId "std::swap" []) [item 0;item 1].
Definition operand_type := TyName "std::vector" [TyName "Term" []].
Definition term_vector := RVec (RClass C_Term).
Definition descriptor (row : positive * func) (e : expr) :=
  let f := snd row in let sc := scope_of f in
  (fst row, e, map (fun p => (par_name p,par_type p)) (skipn 2 (fn_params f)),
    resolved kernel_names sc operand_type, declared_class marks sc "operands",
    table_here marks sc object).
Definition sites (row : positive * func) :=
  if at_heap_level (snd row) then [] else map (descriptor row) (swaps (snd row)).
Definition captured_site (id : positive) := (id, exchange, [("operands",operand_type)],Some term_vector,
  @None string,false).
Theorem exchange_sites : flat_map sites kernel_functions =
  [captured_site 305%positive; captured_site 367%positive].
Proof. vm_compute. reflexivity. Qed.

Lemma site_components : forall j e ps u d b,
  In (j,e,ps,u,d,b) [captured_site 305;captured_site 367] ->
  (j = 305%positive \/ j = 367%positive) /\ e = exchange /\
  ps = [("operands",operand_type)] /\ u = Some term_vector /\ d = None /\ b = false.
Proof.
  intros * [Eq|[Eq|[]]]; unfold captured_site in Eq.
  - injection Eq as <- <- <- <- <- <-. split; [now left|repeat split].
  - injection Eq as <- <- <- <- <- <-. split; [now right|repeat split].
Qed.
Theorem exchange_form : forall j f ts es, kernel_function j = Some f ->
  In (ECall (EId "std::swap" ts) es) (function_expressions f) ->
  (j = 305%positive \/ j = 367%positive) /\
  ECall (EId "std::swap" ts) es = exchange /\
  map (fun p => (par_name p,par_type p)) (skipn 2 (fn_params f)) = [("operands",operand_type)] /\
  resolved kernel_names (scope_of f) operand_type = Some term_vector /\
  declared_class marks (scope_of f) "operands" = None /\
  table_here marks (scope_of f) object = false.
Proof.
  intros * Found Here. unfold kernel_function in Found.
  destruct (table_lookup j kernel_functions) as [g|] eqn:Look; [|discriminate].
  destruct (at_heap_level g) eqn:Allowed; [discriminate|]. injection Found as ->.
  assert (Member : In (descriptor (j,f) (ECall (EId "std::swap" ts) es))
    (flat_map sites kernel_functions)).
  { apply in_flat_map. exists (j,f). split; [exact (lookup_in _ _ _ _ Look)|].
    unfold sites. cbn [snd]. rewrite Allowed. apply in_map. apply filter_In. now split. }
  rewrite exchange_sites in Member. exact (site_components _ _ _ _ _ _ Member).
Qed.

Definition index a n := Text.index_any kernel_layout (functors kernel_tables)
  (RLoc (at_cell a)) (RVal (VInt (KI 32) (Z.of_nat n))).
Definition arg a n := L.Operand NativeCxxOperands.Action false false (index a n).
Definition ordered_exchange a n k :=
  L.in_any_order n [arg a 0;arg a 1] (Text.library_function kernel_layout "std::swap" []) k.

Lemma eval_exchange : forall sc env a k,
  declared_class marks sc "operands" = None -> table_here marks sc object = false ->
  assoc "operands" env = Some (LObj term_vector (at_cell a)) ->
  assoc "std::swap" env = None ->
  evaluated sc env exchange k = Choose (fun n => ordered_exchange a n k).
Proof.
  intros * Unmarked NoTable Bound Std.
  unfold evaluated, exchange,item,object. cbn [Text.eval]. rewrite Std.
  cbn [Text.type_arguments Text.roles_in Text.drops_self Text.eval].
  unfold Text.object_class, Text.variable_named. rewrite Bound,Unmarked. unfold object in NoTable.
  rewrite NoTable. reflexivity.
Qed.

Fixpoint give_back (n : nat) (r : rv) : command :=
  match n with O => Return r | S m => Leave (give_back m r) end.
Definition exchange_body f kind body env n p :=
  Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks
    (scope_of f) kind body (("operands",LObj term_vector p)::env) (fun r => Leave (give_back n r)).

Lemma exchange_parameter : forall f kind body env n code r,
  map (fun p => (par_name p,par_type p)) (skipn 2 (fn_params f)) = [("operands",operand_type)] ->
  resolved kernel_names (scope_of f) operand_type = Some term_vector ->
  Text.bind_entry kernel_names kernel_layout marks (scope_of f) code 2
    (skipn 2 (fn_params f)) [r] env
    (Text.body_in kernel_names kernel_global kernel_layout kernel_tables marks
      (scope_of f) kind body) (give_back n) =
    L.into kernel_layout term_vector r
      (fun v => Begin v (exchange_body f kind body env n)).
Proof.
  intros * Params TypeOf. destruct (skipn 2 _) as [|p [|q more]]; try discriminate.
  injection Params as Name Ty. cbn [Text.bind_entry]. rewrite Name,Ty.
  unfold Text.declare_handed. rewrite TypeOf.
  destruct (spanning marks code 2), r; unfold Text.declare; rewrite TypeOf; reflexivity.
Qed.

Lemma unmarked_binding : forall j f kind body env n a,
  kernel_function j = Some f -> fn_body f = Some body ->
  scoped [] closed (exchange_body f kind body env n (at_cell a)).
Proof.
  intros * Found Body.
  unfold exchange_body. apply body_scope.
  - exact (all_bodies _ _ _ Found Body).
  - split; [intros x l L On; discriminate|intros; reflexivity].
  - intro r. change (scoped [] closed (give_back n r)). induction n; [exact I|exact IHn].
Qed.

Lemma both_orders : forall a code k,
  ordered_exchange a code k =
    index a 0 (fun x => index a 1 (fun y => L.swap x y k)) \/
  ordered_exchange a code k =
    index a 1 (fun y => index a 0 (fun x => L.swap x y k)).
Proof.
  intros *.
  assert (Order : code mod 2 = 0 \/ code mod 2 = 1).
  { pose proof (Nat.mod_upper_bound code 2 ltac:(discriminate)) as Bound.
    destruct (code mod 2) as [|[|b]]; [now left|now right|].
    lia.
  }
  unfold ordered_exchange,L.in_any_order. cbn [List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out]; rewrite Nat.mod_1_r;
    [left|right]; reflexivity.
Qed.

Definition slot a g n := Place a (Some g) [PIdx n].
Lemma operand_location : forall i G sigma K s a g t xs n k,
  checking i -> owed i -> lookup a (memory s) = Some (Cell g (VVec t xs)) ->
  led i G (sigma,Running (index a n k) K s) ->
  n < List.length xs /\ led i G (sigma,Running (k (RLoc (slot a g n))) K s).
Proof.
  intros * Check Ow Look Run.
  assert (Seen : fetch (memory s) (at_cell a) = Some (VVec t xs)).
  { unfold fetch. cbn [at_cell root]. now rewrite Look. }
  unfold index,Text.index_any,L.sequel in Run.
  pose proof (read_known _ _ _ _ _ (RLoc (at_cell a)) _ _ Check Ow Seen Run) as First.
  cbv beta iota in First. unfold L.subscript,L.given,L.read,L.done,L.sequel in First.
  assert (Number : index_value (VInt (KI 32) (Z.of_nat n)) = Some n).
  { cbn [index_value]. rewrite (proj2 (Z.leb_le _ _) (Nat2Z.is_nonneg n)),Nat2Z.id. reflexivity. }
  rewrite Number in First. unfold L.done in First.
  pose proof (read_known _ _ _ _ _ (RLoc (at_cell a)) _ _ Check Ow Seen First) as Second.
  cbv beta iota in Second. destruct (Nat.ltb n (List.length xs)) eqn:Bound;
    [|exact (False_rect _ (checking_fault _ _ _ _ _ _ Access Check Ow Second eq_refl))].
  destruct (dynamic_projection i G sigma K s (at_cell a) (PIdx n) _ Check Ow eq_refl Second)
    as (cl & Actual & _ & End).
  cbn [root at_cell] in Actual. rewrite Look in Actual. injection Actual as <-.
  exact (conj (proj1 (Nat.ltb_lt _ _) Bound) End).
Qed.

Lemma reached_exchange : forall i G sigma K s a g t xs k,
  checking i -> owed i -> lookup a (memory s) = Some (Cell g (VVec t xs)) ->
  led i G (sigma,Running (Choose (fun n => ordered_exchange a n k)) K s) ->
  forall response,
  let run := ordered_exchange a (r_turn response) k in
  led i (ghosted G (Running (Choose (fun n => ordered_exchange a n k)) K s))
    (sigma,Running run K (tick s)) /\
  1 < List.length xs /\
  led i (ghosted G (Running (Choose (fun n => ordered_exchange a n k)) K s))
    (sigma,Running (L.swap (RLoc (slot a g 0)) (RLoc (slot a g 1)) k) K (tick s)).
Proof.
  intros * Check Ow Look Run response entry.
  pose proof (LedNext i _ _ response Tick (sigma,Running entry K (tick s)) Run eq_refl) as Le.
  split; [exact Le|]. unfold entry in Le.
  destruct (both_orders a (r_turn response) k) as [Order|Order]; rewrite Order in Le.
  - destruct (operand_location i _ _ _ (tick s) _ _ _ _ 0 _ Check Ow Look Le) as [_ Right].
    exact (operand_location i _ _ _ (tick s) _ _ _ _ 1 _ Check Ow Look Right).
  - destruct (operand_location i _ _ _ (tick s) _ _ _ _ 1 _ Check Ow Look Le) as [Bound Left].
    exact (conj Bound (proj2 (operand_location i _ _ _ (tick s) _ _ _ _ 0 _ Check Ow Look Left))).
Qed.

(* Equal roots leave the generation intact for the second assignment.
   The final generation depends on the value that used to be first. *)
Definition exchanged i G sigma K s a g t xs (k : rv -> command) :=
  exists x y tail, xs = x :: y :: tail /\
    let r := k (RVal VUnit) in
    let final := if is_scalar x then g else S g in
    let second := Write (negb (is_scalar x)) (slot a g 1) x r in
    let first := Write false (slot a g 0) y second in
    let u := State (update a (Cell g (VVec t (y::y::tail))) (memory s)) (next s) in
    let z := State (update a (Cell final (VVec t (y::x::tail))) (memory s)) (next s) in
    led i G (sigma,Running first K s) /\ ~ client_target i G sigma first K s (slot a g 0) /\
    led i G (sigma,Running second K u) /\ ~ client_target i G sigma second K u (slot a g 1) /\
    led i G (sigma,Running r K z).

Lemma vector_exchange : forall i G sigma K s a g t xs k,
  checking i -> owed i -> lookup a (memory s) = Some (Cell g (VVec t xs)) ->
  1 < List.length xs -> ~ In a (O.objects G) ->
  led i G (sigma,Running (L.swap (RLoc (slot a g 0)) (RLoc (slot a g 1)) k) K s) ->
  exchanged i G sigma K s a g t xs k.
Proof.
  intros * Check Ow Look Long Local Run.
  destruct xs as [|x [|y tail]]; try solve [cbn [List.length] in Long; lia].
  destruct (read_next _ _ _ (slot a g 0) _ _ _ Check Ow Run) as (u & Get & A).
  destruct (read_next _ _ _ (slot a g 1) _ _ _ Check Ow A) as (v & Read & B).
  unfold fetch,current,slot in Get,Read. cbn [root version] in Get,Read.
  rewrite Look in Get,Read. cbn [generation] in Get,Read. rewrite Nat.eqb_refl in Get,Read.
  injection Get as <-. injection Read as <-.
  set (r := k (RVal VUnit)) in *.
  set (second := Write (negb (is_scalar x)) (slot a g 1) x r).
  change (led i G (sigma,Running (Write (negb (is_scalar y) && negb (Nat.eqb a a))
    (slot a g 0) y second) K s)) in B.
  rewrite Nat.eqb_refl, andb_false_r in B.
  destruct (write_next _ _ _ _ _ _ _ _ _ Check Ow B) as (M & Put & C).
  assert (Mid : M = update a (Cell g (VVec t (y::y::tail))) (memory s)).
  { unfold assign,slot,current in Put. cbn [root version] in Put. rewrite Look in Put.
    cbn [generation] in Put. rewrite Nat.eqb_refl in Put. now injection Put. }
  subst M. set (M := update a (Cell g (VVec t (y::y::tail))) (memory s)) in *.
  destruct (write_next _ _ _ _ _ _ _ _ _ Check Ow C) as (N & Put2 & End).
  assert (Final : N = update a (Cell (if is_scalar x then g else S g) (VVec t (y::x::tail))) (memory s)).
  { unfold assign,slot,current in Put2. cbn [root version memory] in Put2.
    unfold M in Put2. rewrite (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Look) in Put2.
    cbn [generation] in Put2. rewrite Nat.eqb_refl in Put2.
    injection Put2 as <-. rewrite NativeCxxHeapLogic.update_update.
    destruct (is_scalar x); reflexivity. }
  subst N. exists x,y,tail. split; [reflexivity|]. split; [exact B|].
  split; [intros (_ & _ & _ & _ & [Held _] & _); exact (Local Held)|].
  split; [exact C|]. split; [intros (_ & _ & _ & _ & [Held _] & _); exact (Local Held)|exact End].
Qed.

(* To escape the parameter through a span the client would first have to
   replace the vector itself. A projection cannot do that. Neither can
   ordinary conversion to the old type or moving from the vector. *)
Definition vector v := match v with VVec _ _ => True | _ => False end.
Definition vector_at (a : nat) M := forall cl, In (a,cl) M -> vector (contents cl).
Lemma vector_coerce : forall layout d t x w,
  coerce layout d (RVec t) x = Some w -> vector w.
Proof.
  intros layout [|fuel] t x w Adapt; [discriminate|].
  destruct x; cbn [coerce has_type] in Adapt; try discriminate;
    try solve [injection Adapt as <-; exact I].
  match type of Adapt with option_map _ ?vs = _ => destruct vs; [injection Adapt as <-; exact I|discriminate] end.
Qed.

Definition vector_lost i a (u : O.ghost * drawing) :=
  exists H sigma b p w k K s g t xs M,
    u = (H,(sigma,Running (Write b p w k) K s)) /\
    led i H (snd u) /\ root p = a /\ O.whole p /\
    lookup a (memory s) = Some (Cell g (VVec t xs)) /\
    assign b (memory s) p w = Some M /\ ~ vector w /\
    w <> moved_from (VVec t xs) /\
    forall layout d x, coerce layout d (RVec t) x <> Some w.

Lemma vector_change : forall i a H sigma x r e d,
  checking i -> owed i -> led i H (sigma,x) -> a < clock_of x ->
  holds_memory (vector_at a) x -> stepping i r (sigma,x) = Some (e,d) ->
  holds_memory (vector_at a) (snd d) \/ vector_lost i a (H,(sigma,x)).
Proof.
  intros * Check Ow Run Bound Before Step.
  assert (Supply : supplied_at (fun u _ => u <> a)
    (fun u route w => u = a -> route = [] -> vector w) x \/
    vector_lost i a (H,(sigma,x))).
  { destruct x as [c K s| |]; [destruct c| |]; try solve [left; exact I].
    - destruct (Nat.eq_dec (root p) a) as [Root|Apart].
      2: { left. intros N Put Eq. contradiction. }
      destruct (NativeCxxValue.path p) as [|st tail] eqn:Route.
      2: { left. intros N Put _ Bad. rewrite Route in Bad. discriminate. }
      destruct (actual_access _ _ _ _ _ _ p Check Ow Run eq_refl) as [M Put].
      assert (D : vector v \/ ~ vector v) by (destruct v; first [left; exact I|right; tauto]).
      destruct D as [Vec|Lost]; [left; intros _ _ _ _; exact Vec|right].
      assert (Old : exists g t xs, lookup a (memory s) = Some (Cell g (VVec t xs))).
      { unfold assign in Put. rewrite Root in Put.
        destruct (lookup a _) as [[g u]|] eqn:Here; [|discriminate].
        pose proof (Before _ (O.lookup_in _ _ _ Here)) as V.
        destruct u; try contradiction. do 3 eexists. reflexivity. }
      destruct Old as (g & t & xs & Here).
      eexists H,sigma,_,p,v,_,K,s,g,t,xs,M.
      refine (conj eq_refl (conj Run (conj Root (conj Route (conj Here (conj Put (conj Lost _))))))).
      split; [intros ->; apply Lost; exact I|].
      intros layout depth z Adapt. exact (Lost (vector_coerce _ _ _ _ _ Adapt)).
    - left. exact (not_eq_sym (Nat.lt_neq _ _ Bound)). }
  destruct Supply as [Supply|Lost]; [left|now right].
  unfold stepping,pace in Step. cbn [snd] in Step.
  destruct (NativeUnrMachine.step _ _ _ _ _) as [[ev y]|] eqn:One; [|discriminate].
  injection Step as <- <-.
  refine (preserve_supplied _ _ _ _ _ _ _ _ _ _ (vector_at a) _ _ _ Check Ow Run Before Supply One).
  - intros M b p w N Was Put New cl Member.
    unfold assign in Put. destruct (lookup _ _) as [old|] eqn:Look; [|discriminate].
    destruct (current _ _); [|discriminate].
    destruct (path_set _ _ _) as [out|] eqn:Made; [|discriminate]. injection Put as <-.
    destruct (update_member _ _ _ _ Member) as [Eq|Prev]; [|exact (Was _ Prev)].
    injection Eq as <- <-. destruct (NativeCxxValue.path p) as [|st rest] eqn:Path.
    + injection Made as <-. exact (New eq_refl eq_refl).
    + pose proof (Was _ (O.lookup_in _ _ _ Look)) as Vec.
      destruct old as [g u]. destruct u; try contradiction.
      destruct st; try discriminate. cbn [path_set step_get contents] in Made.
      destruct (nth_error _ _); [|discriminate]. destruct (path_set _ _ _); [|discriminate].
      cbn [step_set] in Made. destruct (list_set _ _ _); [injection Made as <-; exact I|discriminate].
  - intros s v _ Was Apart cl [New|Old]; [congruence|exact (Was _ Old)].
  - intros u [M n] t _ Was Drop cl Member. unfold release in Drop. cbn [memory] in Drop.
    destruct M as [|[a' c] M]; [discriminate|]. destruct (Nat.eqb u a'); [|discriminate].
    injection Drop as <-. exact (Was cl (or_intror Member)).
Qed.

Definition diverted i a u v := exists x y,
  follows i u x /\ vector_lost i a x /\ advances i x y /\ follows i y v.
Lemma vector_suffix : forall i a u v, checking i -> owed i -> follows i u v ->
  prefix_at i u -> a < O.bound (world_at u) ->
  holds_memory (vector_at a) (snd (snd u)) ->
  holds_memory (vector_at a) (snd (snd v)) \/ diverted i a u v.
Proof.
  intros * Check Ow Walk. induction Walk as [u v Edge|u|u w v First P Second Q].
  - destruct u as [H [sigma x]], v as [G d].
    pose proof Edge as [Eq (r & e & Step)]. cbn [fst snd] in Eq,Step. subst G.
    intros Run Bound Before.
    destruct (vector_change _ _ _ _ _ _ _ _ Check Ow Run Bound Before Step) as [Kept|Lost].
    + now left.
    + right. eexists _,_. exact (conj (rt_refl _ _ _) (conj Lost (conj Edge (rt_refl _ _ _)))).
  - intros _ _ Before. now left.
  - intros Run Bound Before. destruct (P Run Bound Before) as [Mid|(x & y & Head & Lost & One & Rest)].
    + destruct (suffix_later _ _ _ Check Ow First Run) as [Next Later].
      destruct (Q Next (Nat.lt_le_trans _ _ _ Bound (O.later_bound _ _ Later)) Mid)
        as [End|(x & y & Head & Lost & One & Rest)]; [now left|right].
      exists x,y. exact (conj (rt_trans _ _ _ _ _ First Head) (conj Lost (conj One Rest))).
    + right. exists x,y. exact (conj Head (conj Lost (conj One (rt_trans _ _ _ _ _ Rest Second)))).
Qed.

Definition conversion_before i z a v h := exists H tau J u,
  let c := Running (Begin v h) J u in
  let start := (ghosted H c,(tau,Running (h (at_cell a)) (Automatic a::J) (born v u))) in
  led i H (tau,c) /\ next u = a /\ diverted i a start z.

Lemma operand_history : forall i z a ty initial h,
  checking i -> owed i -> allocation i z a (VVec ty initial) h ->
  holds_memory (vector_at a) (snd (snd z)) \/ conversion_before i z a (VVec ty initial) h.
Proof.
  intros * Check Ow (H & tau & J & u & Beg & <- & Walk).
  set (v := VVec ty initial) in *.
  pose proof (LedNext i _ _ (reply_at (environment i) 0) (BeginCell v)
    (tau,Running (h (at_cell (next u))) (Automatic (next u)::J) (born v u)) Beg eq_refl) as Start.
  assert (Fresh : vector_at (next u) (memory (born v u))).
  { intros cl [Eq|Old]; [injection Eq as <-; exact I|].
    destruct (history_ordered _ _ _ (checking_history _ _ _ Check Ow Beg)) as [[_ [_ [Small _]]] _].
    exact (False_rect _ (Nat.lt_irrefl _ (Small _ (in_map fst _ _ Old)))). }
  destruct (vector_suffix i (next u) _ _ Check Ow Walk Start (Nat.lt_succ_diag_r _) Fresh)
    as [Good|Bad]; [now left|right].
  exists H,tau,J,u. exact (conj Beg (conj eq_refl Bad)).
Qed.

Lemma available : forall i G sigma K s a k,
  checking i -> owed i ->
  led i G (sigma,Running (Choose (fun n => ordered_exchange a n k)) K s) ->
  exists cl, lookup a (memory s) = Some cl.
Proof.
  intros * Check Ow Run.
  set (r := reply_at (environment i) 0).
  pose proof (LedNext i _ _ r Tick
    (sigma,Running (ordered_exchange a (r_turn r) k) K (tick s)) Run eq_refl) as Le.
  assert (Read : exists value, fetch (memory s) (at_cell a) = Some value).
  { destruct (both_orders a (r_turn r) k) as [Order|Order]; rewrite Order in Le.
    all: unfold index,Text.index_any,L.sequel,L.read,L.load in Le;
      destruct (read_next _ _ _ _ _ _ _ Check Ow Le) as (v & Fetch & _); now exists v. }
  destruct Read as [v Found]. unfold fetch in Found. cbn [root at_cell] in Found.
  destruct (lookup a _) as [old|]; [now exists old|discriminate].
Qed.

(* Either a whole-object replacement of the actual parameter can be
   located strictly before the exchange, or every choice of argument
   order executes both stores locally and returns the exchanged vector. *)
Theorem captured_exchange : forall i G sigma K s j f kind body env outer ts es a n ty initial k,
  let c := evaluated (scope_of f) env (ECall (EId "std::swap" ts) es) k in
  let z := (G,(sigma,Running c K s)) in
  let h := exchange_body f kind body outer n in
  kernel_function j = Some f -> fn_body f = Some body ->
  In (ECall (EId "std::swap" ts) es) (function_expressions f) ->
  assoc "operands" env = Some (LObj term_vector (at_cell a)) ->
  assoc "std::swap" env = None ->
  checking i -> owed i -> led i G (snd z) ->
  allocation i z a (VVec ty initial) h ->
  conversion_before i z a (VVec ty initial) h \/
  exists g t xs, lookup a (memory s) = Some (Cell g (VVec t xs)) /\
    forall response,
      let H := ghosted G (Running c K s) in
      led i H (sigma,Running (ordered_exchange a (r_turn response) k) K (tick s)) /\
      exchanged i H sigma K (tick s) a g t xs k.
Proof.
  intros i G sigma K s j f kind body env outer ts es a n ty initial k c z h
    Found Body Here Binding Std Check Ow Run Alloc.
  destruct (operand_history i z a ty initial h Check Ow Alloc) as [Good|Lost]; [right|now left].
  pose proof (allocation_scoped _ _ _ _ _ _ Check Ow Alloc
    (unmarked_binding _ _ _ _ _ _ _ Found Body)) as Free.
  destruct (exchange_form _ _ _ _ Found Here) as (_ & Eq & _ & _ & Plain & Ordinary).
  unfold z,c in Run,Free |- *. rewrite Eq,(eval_exchange _ _ _ _ Plain Ordinary Binding Std) in Run,Free |- *.
  destruct (available _ _ _ _ _ _ _ Check Ow Run) as ([g v] & Look).
  pose proof (Good _ (O.lookup_in _ _ _ Look)) as Vec. destruct v; try contradiction.
  exists g,t,xs. split; [exact Look|]. intro response.
  destruct (reached_exchange _ _ _ _ _ _ _ _ _ _ Check Ow Look Run response) as (Next & Long & Swap).
  split; [exact Next|].
  exact (vector_exchange _ _ _ _ (tick s) _ _ _ _ _ Check Ow Look Long Free Swap).
Qed.

(* Every successful three-argument library call stores through an
   integer pointer. The output may be uninitialized. Its peek cannot
   be a client access, and any offending store would have to be an
   interior projection of an already posted element. In particular
   such a call cannot supply the whole replacement above. *)
Definition numeric_output i G sigma K s out k :=
  exists p t v z flag,
    read_operand (memory s) out (VPtr (Some p)) /\
    fetch (memory s) p = Some v /\ (v = VUninit t \/ exists old, v = VInt t old) /\
    let r := k (RVal (VBool flag)) in
    let write := Write false p (VInt t z) r in
    led i G (sigma,Running write K s) /\
    (forall h, ~ client_target i G sigma (Peek p h) K s p) /\
    (client_target i G sigma write K s p ->
      ~ O.whole p /\ installed_element i (G,(sigma,Running write K s)) (memory s) p) /\
    (forall a, ~ vector_lost i a (G,(sigma,Running write K s))) /\
    exists M, assign false (memory s) p (VInt t z) = Some M /\
      led i G (sigma,Running r K (State M (next s))).

Lemma numeric_store : forall i G sigma K s out k p t v z flag,
  checking i -> owed i -> read_operand (memory s) out (VPtr (Some p)) ->
  fetch (memory s) p = Some v -> (v = VUninit t \/ exists old, v = VInt t old) ->
  led i G (sigma,Running (Write false p (VInt t z) (k (RVal (VBool flag)))) K s) ->
  numeric_output i G sigma K s out k.
Proof.
  intros * Check Ow Pointer Old Scalar Run.
  assert (No : O.whole p -> forall g ty xs,
    lookup (root p) (memory s) <> Some (Cell g (VVec ty xs))).
  { intros Whole g ty xs Look. unfold fetch in Old. rewrite Look in Old.
    destruct (current _ _); [|discriminate]. rewrite Whole in Old.
    injection Old as <-. destruct Scalar as [Eq|[n Eq]]; discriminate. }
  assert (Inner : forall c, client_target i G sigma c K s p -> ~ O.whole p).
  { intros c (_ & _ & Tag & _ & [Held _] & _) Whole.
    unfold fetch in Old. destruct (lookup _ _) as [[g u]|] eqn:Look; [|discriminate].
    destruct (Tag _ _ (O.lookup_in _ _ _ Look) (proj2 (listed_in _ _) Held)) as (ty & xs & Eq).
    cbn [contents] in Eq. subst u. exact (No Whole _ _ _ eq_refl). }
  exists p,t,v,z,flag. split; [exact Pointer|]. split; [exact Old|]. split; [exact Scalar|].
  split; [exact Run|]. split.
  - intros h Hit. refine (Inner _ Hit _).
    destruct Hit as (_ & _ & _ & _ & _ & [_ Whole] & _). exact Whole.
  - split.
    + intro Hit. pose proof (Inner _ Hit) as N. split; [exact N|].
      destruct Hit as (_ & _ & _ & _ & _ & _ & _ & [W|E]); [contradiction|exact E].
    + split; [|exact (write_next _ _ _ _ _ _ _ _ _ Check Ow Run)].
      intros a (H & tau & b & q & w & c & J & u & g & ty & xs & M &
        E & _ & Root & Whole & Look & _).
      injection E as <- <- <- <- <- <- <- <-. subst a. exact (No Whole _ _ _ Look).
Qed.

Lemma numeric_result : forall i G sigma K s out k op x y z,
  checking i -> owed i -> read_operand (memory s) out z ->
  led i G (sigma,Running (L.overflowing op x y z (fun w => k (RVal w))) K s) ->
  numeric_output i G sigma K s out k.
Proof.
  intros * Check Ow Pointer Run.
  destruct x; try solve [exact (False_rect _ (checking_fault _ _ _ _ _ _ Library Check Ow Run eq_refl))].
  destruct y; try solve [exact (False_rect _ (checking_fault _ _ _ _ _ _ Library Check Ow Run eq_refl))].
  destruct z; try solve [exact (False_rect _ (checking_fault _ _ _ _ _ _ Library Check Ow Run eq_refl))].
  match type of Pointer with read_operand _ _ (VPtr ?o) => destruct o as [p|] end;
    [|exact (False_rect _ (checking_fault _ _ _ _ _ _ Library Check Ow Run eq_refl))].
  unfold L.overflowing,L.sequel,L.peek in Run. cbv beta iota in Run.
  destruct (fetch (memory s) p) as [v|] eqn:Read.
  2: { exfalso. apply (checking_fault _ _ _ _ _ _ Access Check Ow Run).
       cbn [perform]. now rewrite Read. }
  match type of Run with context [Peek _ ?h] =>
    assert (Step : stepping i (reply_at (environment i) 0) (sigma,Running (Peek p h) K s) =
      Some (Action Access,(sigma,Running (h v) K s))) end.
  { unfold stepping,pace. cbn [fst snd NativeUnrMachine.step perform]. now rewrite Read. }
  pose proof (LedNext i _ _ _ _ _ Run Step) as Write.
  destruct v; try solve [exact (False_rect _ (checking_fault _ _ _ _ _ _ Library Check Ow Write eq_refl))].
  all: refine (numeric_store _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Pointer Read _ Write);
    first [now left|right; eexists; reflexivity].
Qed.

Theorem library_three : forall i G sigma K s name ts a b out k,
  checking i -> owed i ->
  led i G (sigma,Running (Text.library_function kernel_layout name ts [a;b;out] k) K s) ->
  numeric_output i G sigma K s out k.
Proof.
  intros * Check Ow Run. cbn [Text.library_function] in Run.
  destruct (String.eqb name "__builtin_add_overflow"); [|destruct (String.eqb name "__builtin_sub_overflow");
    [|destruct (String.eqb name "__builtin_mul_overflow");
       [|exact (False_rect _ (checking_fault _ _ _ _ _ _ Library Check Ow Run eq_refl))]]].
  all: unfold L.sequel,L.done in Run;
    destruct (operand_next _ _ _ _ _ a _ Check Ow Run) as (x & _ & A);
    destruct (operand_next _ _ _ _ _ b _ Check Ow A) as (y & _ & B);
    destruct (operand_next _ _ _ _ _ out _ Check Ow B) as (z & Pointer & Last);
    exact (numeric_result _ _ _ _ _ _ _ _ _ _ _ Check Ow Pointer Last).
Qed.
