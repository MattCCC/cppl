(* Independent enumeration of the VIR tree, before looking at the generated
   Program or verdicts. A path identifies an occurrence, even if its ExprId
   was copied by elaboration. An expression site is not necessarily a separate
   generated obligation: guards and repeated path conditions can combine sites.
   Coverage therefore requires a semantic witness, not a count comparison. *)
From Stdlib Require Import List String Bool Arith NArith ZArith Lia.
From CppL Require Import RefinementWire RefinementWireEquality CompilationSnapshotSchema.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Module CompilationVirInventory.
Definition path := list nat.
Record occurrence := Occurrence { address : path; observed : datum }.
Definition tag_of d := match d with DRecord tag _ => Some tag | _ => None end.
Definition children d := match d with DRecord _ xs | DList xs => xs | DSome x => [x] | _ => [] end.
Fixpoint indexed {A} (start : nat) (xs : list A) : list (nat*A) :=
  match xs with [] => [] | x::rest => (start,x)::indexed (S start) rest end.
Lemma indexed_position : forall A (xs : list A) n i x,
  In (i,x) (indexed n xs) <-> exists j, i = n+j /\ nth_error xs j = Some x.
Proof.
  intros A xs. induction xs as [|a xs IH]; intros n i x; simpl.
  - split; [contradiction|intros [j [_ H]]; destruct j; discriminate].
  - rewrite IH. split.
    + intros [E|[j [E N]]].
      * inversion E; subst. exists 0. simpl. auto with arith.
      * exists (S j). simpl. split; [lia|exact N].
    + intros [[|j] [E N]]; simpl in N.
      * left. inversion N; subst. f_equal. lia.
      * right. exists j. split; [lia|exact N].
Qed.
Fixpoint at_path p d :=
  match p with [] => Some d | i::rest =>
    match nth_error (children d) i with Some x => at_path rest x | None => None end end.
Fixpoint enumerate fuel d : list occurrence :=
  match fuel with
  | O => []
  | S k => Occurrence [] d ::
      flat_map (fun ix => map (fun o => Occurrence (fst ix :: address o) (observed o))
        (enumerate k (snd ix))) (indexed 0 (children d)) end.
Theorem enumeration_sound : forall fuel d o,
  In o (enumerate fuel d) -> at_path (address o) d = Some (observed o).
Proof.
  induction fuel as [|k IH]; intros d o E; simpl in E; [contradiction|].
  destruct E as [<-|E]; [reflexivity|]. apply in_flat_map in E as [[i x] [I M]].
  apply in_map_iff in M as [u [<- U]]. simpl.
  apply indexed_position in I as [j [E N]]. simpl in E. subst j. rewrite N. now apply IH.
Qed.
Theorem enumeration_complete : forall fuel p d x,
  List.length p < fuel -> at_path p d = Some x -> In (Occurrence p x) (enumerate fuel d).
Proof.
  induction fuel as [|k IH]; intros [|i p] d x L A; simpl in L; try lia.
  - simpl in A. inversion A; subst. simpl. auto.
  - simpl in A. destruct (nth_error (children d) i) as [child|] eqn:N; [|discriminate].
    simpl. right. apply in_flat_map. exists (i,child). split.
    + apply indexed_position. exists i. auto.
    + apply in_map_iff. exists (Occurrence p x). split; [reflexivity|eapply IH; [lia|exact A]].
Qed.
Theorem enumeration_deterministic : forall fuel d a b,
  In a (enumerate fuel d) -> In b (enumerate fuel d) -> address a = address b -> observed a = observed b.
Proof. intros. apply enumeration_sound in H,H0. congruence. Qed.
Inductive role :=
| ArithmeticDefinedness | IntegralConversion | FloatingDefinedness
| Initialization | ElementBound | RefinementMembership | CallContract | CallTermination
| LoopEntry | LoopPreservation | LoopTermination | ReturnContract
| CaseCoverage | ImpossiblePath | ExceptionalControl | UnknownEffect | UnsafeBoundary
| LawDeclaration | ProofDeclaration | RefinementDeclaration | OverrideContract
| TrustedMemory | MemoryCapability | FormalBinder | ObjectProjection | AggregateConstruction.
Definition role_code r := match r with
| ArithmeticDefinedness => 0 | IntegralConversion => 1 | FloatingDefinedness => 2
| Initialization => 3 | ElementBound => 4 | RefinementMembership => 5 | CallContract => 6
| CallTermination => 7 | LoopEntry => 8 | LoopPreservation => 9 | LoopTermination => 10
| ReturnContract => 11 | CaseCoverage => 12 | ImpossiblePath => 13 | ExceptionalControl => 14
| UnknownEffect => 15 | UnsafeBoundary => 16 | LawDeclaration => 17 | ProofDeclaration => 18
| RefinementDeclaration => 19 | OverrideContract => 20 | TrustedMemory => 21 | MemoryCapability => 22
| FormalBinder => 23 | ObjectProjection => 24 | AggregateConstruction => 25 end.
Lemma role_code_injective : forall a b, role_code a = role_code b -> a = b.
Proof. destruct a,b; simpl; congruence. Qed.
Definition node_roles (d : datum) : list role :=
  match d with
  | DRecord "VBinary" [DNat op;_;_] =>
      if existsb (N.eqb op) [0%N;1%N;2%N;11%N;12%N;13%N;14%N] then [ArithmeticDefinedness] else []
  | DRecord "VMinus" _ => [ArithmeticDefinedness]
  | DRecord "VConversion" _ => [IntegralConversion;RefinementMembership]
  | DRecord "VFloating" _ => [FloatingDefinedness]
  | DRecord "VInitializedRead" _ => [Initialization]
  | DRecord "VElement" _ | DRecord "VElementBound" _ => [ElementBound]
  | DRecord "VPlaceVersion" _ => [RefinementMembership]
  | DRecord "VCall" [_;_;_;_;_;_;_;DSome _;_] => [RefinementMembership]
  | DRecord "VCall" [_;_;_;_;_;_;_;DNone;DBool false] => [CallContract;CallTermination]
  | DRecord "VLoop" _ => [LoopEntry;LoopPreservation;LoopTermination]
  | DRecord "VIterate" _ => [LoopPreservation;LoopTermination]
  | DRecord "VReturnState" _ => [ReturnContract]
  | DRecord "VCaseSplit" _ | DRecord "VCasesStep" _ => [CaseCoverage]
  | DRecord "VPathContradiction" _ | DRecord "VContradictionStep" _ => [ImpossiblePath]
  | DRecord "VExceptionalExit" _ | DRecord "VExceptionalEdge" _ => [ExceptionalControl]
  | DRecord "VUnknownVersion" _ => [UnknownEffect]
  | DRecord "VUnsafeRegion" _ => [UnsafeBoundary]
  | DRecord "VLaw" _ => [LawDeclaration]
  | DRecord "VProof" _ => [ProofDeclaration]
  | DRecord "VRefinementDecl" _ => [RefinementDeclaration]
  | DRecord "VDispatch" _ => [OverrideContract]
  | DRecord "VMemoryAssumption" _ => [TrustedMemory]
  | DRecord "VCapability" _ => [MemoryCapability]
  | DRecord "VUniversal" _ | DRecord "VExistential" _ => [FormalBinder]
  | DRecord "VProjection" _ => [ObjectProjection]
  | DRecord "VAggregate" _ => [AggregateConstruction]
  | _ => [] end.
Record site := Site { site_path : path; site_role : role; site_node : datum }.
Definition inventory fuel module_ := flat_map (fun o => map (fun r => Site (address o) r (observed o))
  (node_roles (observed o))) (enumerate fuel module_).
Theorem inventory_sound : forall fuel module_ s,
  In s (inventory fuel module_) -> at_path (site_path s) module_ = Some (site_node s) /\
  In (site_role s) (node_roles (site_node s)).
Proof.
  intros fuel m s I. unfold inventory in I. apply in_flat_map in I as [o [O S]].
  apply in_map_iff in S as [r [<- R]]. simpl. split; [now apply enumeration_sound in O|exact R].
Qed.
Theorem inventory_complete : forall fuel m p d r,
  List.length p < fuel -> at_path p m = Some d -> In r (node_roles d) -> In (Site p r d) (inventory fuel m).
Proof.
  intros fuel m p d r L A R. unfold inventory. apply in_flat_map. exists (Occurrence p d).
  split; [eapply enumeration_complete; eauto|].
  apply in_map_iff. exists r. split; [reflexivity|exact R].
Qed.
Definition site_key s := DRecord "SiteKey" [DList (map (fun n => DNat (N.of_nat n)) (site_path s)); DNat (N.of_nat (role_code (site_role s)))].
Definition encode_site s := DRecord "SemanticSite" [site_key s;site_node s].
Definition check_site fuel m s := match at_path (site_path s) m with
  | Some node => WireEquality.equal fuel node (site_node s) &&
      existsb (Nat.eqb (role_code (site_role s))) (map role_code (node_roles node))
  | None => false end.
Theorem check_site_exact : forall fuel m s,
  check_site fuel m s = true -> at_path (site_path s) m = Some (site_node s) /\ In (site_role s) (node_roles (site_node s)).
Proof.
  intros fuel m s E. unfold check_site in E. destruct (at_path (site_path s) m) as [d|] eqn:D; [|discriminate].
  apply andb_true_iff in E as [N R]. apply WireEquality.equal_sound in N. subst d.
  split; [reflexivity|]. apply existsb_exists in R as [code [I E]].
  apply in_map_iff in I as [r [<- I]]. apply Nat.eqb_eq in E. apply role_code_injective in E. now subst.
Qed.
(* A source site can be discharged by several generated conditions or by an
   independently proved semantic simplification. A witness records exact
   occurrence identity and condition indices. Merely adding an index does not
   establish the semantic implication; that is the next layer's obligation. *)
Inductive discharge := Conditions : list nat -> discharge | StaticRule : nat -> discharge | ExplicitBoundary : nat -> discharge.
Record binding := Binding { binds_site : datum; binds_discharge : discharge }.
Definition check_binding fuel (goals : list datum) (s : site) (b : binding) :=
  WireEquality.equal fuel (encode_site s) (binds_site b) &&
  match binds_discharge b with
  | Conditions indices => negb (Nat.eqb (List.length indices) 0) && forallb (fun i => i <? List.length goals) indices
  | StaticRule _ => true
  | ExplicitBoundary _ => true end.
Fixpoint bind_inventory fuel goals sites bindings :=
  match sites,bindings with
  | [],[] => true
  | s::ss,b::bs => check_binding fuel goals s b && bind_inventory fuel goals ss bs
  | _,_ => false end.
Theorem bound_inventory_every_site : forall fuel goals sites bindings,
  bind_inventory fuel goals sites bindings = true ->
  Forall2 (fun s b => check_binding fuel goals s b = true) sites bindings.
Proof.
  intros fuel goals sites. induction sites as [|s ss IH]; intros [|b bs] E; simpl in E; try discriminate; constructor.
  - now apply andb_true_iff in E as [E _].
  - apply andb_true_iff in E as [_ E]. now apply IH.
Qed.
Theorem bound_conditions_exist : forall fuel goals s b indices i,
  check_binding fuel goals s b = true -> binds_discharge b = Conditions indices -> In i indices ->
  exists goal, nth_error goals i = Some goal.
Proof.
  intros fuel goals s b indices i E D I. unfold check_binding in E. rewrite D in E.
  apply andb_true_iff in E as [_ E]. apply andb_true_iff in E as [_ E].
  apply forallb_forall with (x:=i) in E; auto. apply Nat.ltb_lt in E.
  destruct (nth_error goals i) eqn:N; eauto. apply nth_error_None in N. lia.
Qed.
Definition all_sites_covered fuel module_ goals bindings := bind_inventory fuel goals (inventory fuel module_) bindings.
Section SemanticCoverage.
Context (meaning : datum -> Prop) (owed : site -> Prop) (static_rule : nat -> site -> Prop)
  (boundary_rule : nat -> site -> Prop).
Definition discharge_valid goals s b := match binds_discharge b with
  | Conditions indices => (forall i g, In i indices -> nth_error goals i = Some g -> meaning g) -> owed s
  | StaticRule rule => static_rule rule s -> owed s
  | ExplicitBoundary id => boundary_rule id s -> owed s end.
Definition authority_available goals s b := match binds_discharge b with
  | Conditions indices => forall i g, In i indices -> nth_error goals i = Some g -> meaning g
  | StaticRule rule => static_rule rule s
  | ExplicitBoundary id => boundary_rule id s end.
Theorem semantic_coverage : forall fuel m goals bs,
  all_sites_covered fuel m goals bs = true ->
  Forall2 (discharge_valid goals) (inventory fuel m) bs ->
  Forall2 (authority_available goals) (inventory fuel m) bs ->
  Forall owed (inventory fuel m).
Proof.
  intros fuel m goals bs _ Valid Available. induction Valid as [|s b ss bs V T IH].
  - constructor.
  - inversion Available; subst. constructor.
    + unfold discharge_valid in V. unfold authority_available in H2. destruct (binds_discharge b); auto.
    + now apply IH.
Qed.
End SemanticCoverage.
End CompilationVirInventory.
