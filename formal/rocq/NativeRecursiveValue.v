(* Recursive value representation for the native kernel's owning fields.
   Allocation identities are logical lifetime identities, not machine addresses.
   This model covers the shape and deep-copy obligations. A source refinement
   must still show that each actual field access realizes this representation. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import Syntax Checker Certificate Normalize NativeOwnedStorage.
From CppL Require Import EvidenceArguments.
Import ListNotations.
Local Open Scope nat_scope.

Inductive atom := ANat : nat -> atom | AInt : Z -> atom | ABool : bool -> atom | AString : string -> atom.
Inductive value_tree :=
| VAtom : atom -> value_tree
| VNil : value_tree
| VPair : value_tree -> value_tree -> value_tree
| VVariant : nat -> value_tree -> value_tree
| VVector : value_tree -> value_tree
| VBox : value_tree -> value_tree.
Inductive owned_tree :=
| OAtom : atom -> owned_tree
| ONil : owned_tree
| OPair : owned_tree -> owned_tree -> owned_tree
| OVariant : nat -> owned_tree -> owned_tree
| OVector : nat -> owned_tree -> owned_tree
| OBox : nat -> owned_tree -> owned_tree
| ONullBox : owned_tree
| OValueless : owned_tree.

Fixpoint read_tree (t : owned_tree) : option value_tree :=
  match t with
  | OAtom a => Some (VAtom a)
  | ONil => Some VNil
  | OPair a b => match read_tree a, read_tree b with
                 | Some x, Some y => Some (VPair x y) | _,_ => None end
  | OVariant k x => option_map (VVariant k) (read_tree x)
  | OVector _ x => option_map VVector (read_tree x)
  | OBox _ x => option_map VBox (read_tree x)
  | ONullBox | OValueless => None
  end.
Fixpoint tree_addresses (t : owned_tree) : list nat :=
  match t with
  | OPair a b => tree_addresses a ++ tree_addresses b
  | OVariant _ x => tree_addresses x
  | OVector a x | OBox a x => a :: tree_addresses x
  | _ => []
  end.
Definition tree_wf t := NoDup (tree_addresses t).
Definition tree_below n t := Forall (fun a => a < n) (tree_addresses t).
Definition trees_disjoint a b := forall x, In x (tree_addresses a) -> ~ In x (tree_addresses b).

(* Copy with fresh abstract allocations. Renumbering leaves every scalar,
   tag and field position unchanged; the fresh base belongs to the caller. *)
Fixpoint relocate_tree (base : nat) (t : owned_tree) : owned_tree :=
  match t with
  | OPair a b => OPair (relocate_tree base a) (relocate_tree base b)
  | OVariant k x => OVariant k (relocate_tree base x)
  | OVector a x => OVector (base+a) (relocate_tree base x)
  | OBox a x => OBox (base+a) (relocate_tree base x)
  | _ => t
  end.
Lemma relocate_read : forall t base, read_tree (relocate_tree base t) = read_tree t.
Proof.
  induction t as [a| |a IHa b IHb|k x IH|a x IH|a x IH| |]; intros base; simpl;
    try reflexivity; try (now rewrite IH); now rewrite IHa, IHb.
Qed.
Lemma relocate_addresses : forall t base,
  tree_addresses (relocate_tree base t) = map (Nat.add base) (tree_addresses t).
Proof.
  induction t as [a| |a IHa b IHb|k x IH|a x IH|a x IH| |]; intros base; simpl;
    try reflexivity; try (now rewrite IH); now rewrite IHa, IHb, map_app.
Qed.
Lemma relocate_nodup : forall xs base, NoDup xs -> NoDup (map (Nat.add base) xs).
Proof.
  intros xs base H. induction H as [|x xs N D IH]; simpl; constructor; auto.
  intro E. apply in_map_iff in E as [y [E I]]. apply N.
  assert (y=x) by lia. now subst y.
Qed.
Theorem relocate_wf : forall t base, tree_wf t -> tree_wf (relocate_tree base t).
Proof. intros. unfold tree_wf in *. rewrite relocate_addresses. now apply relocate_nodup. Qed.
Theorem relocate_disjoint : forall t base,
  tree_below base t -> trees_disjoint t (relocate_tree base t).
Proof.
  intros t base H x X Y. unfold tree_below in H. rewrite Forall_forall in H.
  specialize (H x X). rewrite relocate_addresses in Y.
  apply in_map_iff in Y as [y [E _]]. lia.
Qed.
Theorem relocate_below : forall t bound base,
  tree_below bound t -> tree_below (base+bound) (relocate_tree base t).
Proof.
  intros t bound base H. unfold tree_below in *. rewrite relocate_addresses.
  rewrite Forall_forall in *. intros a I. apply in_map_iff in I as [x [E X]].
  specialize (H x X). lia.
Qed.
Definition deep_copy (base : nat) (t : owned_tree) : option owned_tree :=
  match read_tree t with Some _ => Some (relocate_tree base t) | None => None end.
Theorem deep_copy_contract : forall t base u,
  tree_wf t -> tree_below base t -> deep_copy base t = Some u ->
  tree_wf u /\ trees_disjoint t u /\ tree_below (base+base) u /\
  exists v, read_tree t = Some v /\ read_tree u = Some v.
Proof.
  intros t base u W B E. unfold deep_copy in E. destruct (read_tree t) as [v|] eqn:R; [|discriminate].
  inversion E; subst u. split; [now apply relocate_wf|]. split; [now apply relocate_disjoint|].
  split; [now apply relocate_below|]. exists v. split; [reflexivity|now rewrite relocate_read].
Qed.
Theorem invalid_payload_not_copied : forall t base,
  read_tree t = None -> deep_copy base t = None.
Proof. intros. unfold deep_copy. now rewrite H. Qed.

(* Layout of each actual variant alternative. VPair chains represent ordered
   record fields and vector elements. The variant tag is the declaration order
   of the C++ std::variant, not the Coq inductive's constructor order. *)
Definition vn n := VAtom (ANat n).
Definition vz z := VAtom (AInt z).
Definition vb b := VAtom (ABool b).
Definition vs s := VAtom (AString s).
Definition fields (xs : list value_tree) := fold_right VPair VNil xs.
Definition vector_field (xs : list value_tree) := VVector (fields xs).
Definition tagged k xs := VVariant k (fields xs).
Definition signed_tag (s : bool) := if s then 0 else 1.
Definition int_fields w s := fields [vn w; vn (signed_tag s)].

Fixpoint type_layout (T : ty) : value_tree :=
  match T with
  | TInt w s => VVariant 0 (int_fields w s)
  | TValue name ts => tagged 1 [vs name; VVector
      ((fix go l := match l with [] => VNil | x::xs => VPair (type_layout x) (go xs) end) ts)]
  | TIndexed t n => tagged 2 [vector_field [type_layout t]; vz (Z.of_nat n)]
  | TFloat F => tagged 3 [vn (fmt_rank F)]
  end.
Fixpoint term_layout (t : term) : value_tree :=
  match t with
  | Var n => tagged 0 [vn n]
  | Lit w s z => tagged 1 [int_fields w s; vz z]
  | Call d ts => tagged 2 [vn d; VVector
      ((fix go l := match l with [] => VNil | x::xs => VPair (term_layout x) (go xs) end) ts)]
  | Prim o w s ts => tagged 3 [vn (op_rank o); int_fields w s; VVector
      ((fix go l := match l with [] => VNil | x::xs => VPair (term_layout x) (go xs) end) ts)]
  | Proj D i u => tagged 4 [type_layout D; vn i; vector_field [term_layout u]]
  | Elem D u x => tagged 5 [type_layout D; vector_field [term_layout u; term_layout x]]
  | FLit F b => tagged 6 [vn (fmt_rank F); vz b]
  | FPrim o T ts => tagged 7 [vn (fop_rank o); type_layout T; VVector
      ((fix go l := match l with [] => VNil | x::xs => VPair (term_layout x) (go xs) end) ts)]
  end.
Fixpoint prop_layout (P : prop) : value_tree :=
  match P with
  | PEq T a b => tagged 0 [type_layout T; term_layout a; term_layout b]
  | PAll T Q => tagged 1 [type_layout T; VBox (prop_layout Q)]
  | PImp A B => tagged 2 [VBox (prop_layout A); VBox (prop_layout B)]
  | PAnd A B => tagged 3 [VBox (prop_layout A); VBox (prop_layout B)]
  | POr A B => tagged 4 [VBox (prop_layout A); VBox (prop_layout B)]
  | PFalse => tagged 5 []
  | PEx T Q => tagged 6 [type_layout T; VBox (prop_layout Q)]
  end.
Definition coefficients_layout (xs : list (nat*Z)) :=
  vector_field (map (fun p => fields [vn (fst p); vz (snd p)]) xs).
Fixpoint cert_layout (k : certificate) : value_tree :=
  match k with
  | FarkasSum ms => tagged 0 [coefficients_layout ms]
  | IntegerSplit ts z low high => tagged 1 [coefficients_layout ts; vz z; VBox (cert_layout low); VBox (cert_layout high)]
  | DisjunctionCases d first second => tagged 2 [vn d; VBox (cert_layout first); VBox (cert_layout second)]
  end.
Fixpoint evid_layout (e : evid certificate) : value_tree :=
  match e with
  | ERefl => tagged 0 []
  | EAllI T p => tagged 1 [type_layout T; VBox (evid_layout p)]
  | EAllE P p t => tagged 2 [VBox (prop_layout P); VBox (evid_layout p); term_layout t]
  | EHyp k => tagged 3 [vn k]
  | EImpI P p => tagged 4 [VBox (prop_layout P); VBox (evid_layout p)]
  | EImpE P p q => tagged 5 [VBox (prop_layout P); VBox (evid_layout p); VBox (evid_layout q)]
  | EEqE T a b P p q => tagged 6 [type_layout T; term_layout a; term_layout b; VBox (prop_layout P); VBox (evid_layout p); VBox (evid_layout q)]
  | ECond T c t f P p q => tagged 7 [type_layout T; term_layout c; term_layout t; term_layout f; VBox (prop_layout P); VBox (evid_layout p); VBox (evid_layout q)]
  | ELin fs k => tagged 8 [VVector
      ((fix go l := match l with [] => VNil | (P,p)::xs =>
        VPair (fields [prop_layout P; VBox (evid_layout p)]) (go xs) end) fs); cert_layout k]
  | EAndI p q => tagged 9 [VBox (evid_layout p); VBox (evid_layout q)]
  | EAndE P p b => tagged 10 [VBox (prop_layout P); VBox (evid_layout p); vb b]
  | EOrI p b => tagged 11 [VBox (evid_layout p); vb b]
  | EOrE P p q r => tagged 12 [VBox (prop_layout P); VBox (evid_layout p); VBox (evid_layout q); VBox (evid_layout r)]
  | EFalseE p => tagged 13 [VBox (evid_layout p)]
  | EInd T p q => tagged 14 [type_layout T; VBox (evid_layout p); VBox (evid_layout q)]
  | EExI T t P p => tagged 15 [type_layout T; term_layout t; VBox (prop_layout P); VBox (evid_layout p)]
  | EExE P p q => tagged 16 [VBox (prop_layout P); VBox (evid_layout p); VBox (evid_layout q)]
  | EFloat k ts => tagged 17 [vn k; vector_field (map type_layout ts)]
  | EInt k ts => tagged 18 [vn k; vector_field (map type_layout ts)]
  end.

Definition represents {A} (layout : A -> value_tree) (t : owned_tree) (a : A) :=
  tree_wf t /\ read_tree t = Some (layout a).
Theorem copy_preserves_representation : forall A (layout : A -> value_tree) t a base u,
  represents layout t a -> tree_below base t -> deep_copy base t = Some u ->
  represents layout u a /\ trees_disjoint t u.
Proof.
  intros A layout t a base u [W R] B E.
  destruct (deep_copy_contract t base u W B E) as [U [D [_ [v [V V']]]]].
  rewrite R in V. inversion V; subst v. split; [split; assumption|assumption].
Qed.

(* These instantiations refer to all the logical payload types, not a second
   datatype of proof terms. They do not prove that the C++ copy constructor
   performs this abstract deep-copy transition. *)
Corollary copy_type : forall t T base u,
  represents type_layout t T -> tree_below base t -> deep_copy base t = Some u ->
  represents type_layout u T /\ trees_disjoint t u.
Proof. intros; eapply copy_preserves_representation; eauto. Qed.
Corollary copy_term : forall t T base u,
  represents term_layout t T -> tree_below base t -> deep_copy base t = Some u ->
  represents term_layout u T /\ trees_disjoint t u.
Proof. intros; eapply copy_preserves_representation; eauto. Qed.
Corollary copy_prop : forall t P base u,
  represents prop_layout t P -> tree_below base t -> deep_copy base t = Some u ->
  represents prop_layout u P /\ trees_disjoint t u.
Proof. intros; eapply copy_preserves_representation; eauto. Qed.
Corollary copy_certificate : forall t k base u,
  represents cert_layout t k -> tree_below base t -> deep_copy base t = Some u ->
  represents cert_layout u k /\ trees_disjoint t u.
Proof. intros; eapply copy_preserves_representation; eauto. Qed.
Corollary copy_evidence : forall t e base u,
  represents evid_layout t e -> tree_below base t -> deep_copy base t = Some u ->
  represents evid_layout u e /\ trees_disjoint t u.
Proof. intros; eapply copy_preserves_representation; eauto. Qed.

Example nested_copy_has_fresh_cells :
  deep_copy 3 (OBox 0 (OVector 1 (OPair (OBox 2 (OAtom (ANat 42))) ONil))) =
  Some (OBox 3 (OVector 4 (OPair (OBox 5 (OAtom (ANat 42))) ONil))).
Proof. reflexivity. Qed.
Example nested_null_copy_refused : deep_copy 3 (OBox 0 (OPair ONullBox ONil)) = None.
Proof. reflexivity. Qed.
