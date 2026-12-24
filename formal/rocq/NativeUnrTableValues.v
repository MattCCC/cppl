(* Keys and mapped values that hold no table, on the table machine: what a copy
   of one asks for, what a move leaves, and that the end of one frees no node.

   `whole v` says that v holds no table, no owner of a node, no moved-from
   object and no box without an object. Of such a value
   - the end frees nothing of the storage (`whole_inert`), which is the
     premise of remove, delete and clone on the rows of a tree;
   - the copy asks what NativeCxxMachine.copy_needs lists, one need after the
     other as the requests of one operation, up to the first that is refused
     (`duplicate_whole`, `copy_whole`), and copyability, storage and the value
     a move leaves are the library's (`whole_copies`, `whole_stores`,
     `whole_vacated`);
   - the object made from it as a key or a mapped value is it, by copy, by
     move or as a prvalue (`into_value`, `into_object`, `into_moved`).
   `row_made` puts the two halves of a row together: the key, the mapped
   value, and the end of the key where the mapped value throws.

   The requests are said with NativeCxxPlatform.serve of single needs. The
   library asks the whole list at once: `serve_each` is the equation between
   the two, so the record of the text is the library's request asked piece by
   piece at the same clock.

   Place under the M7 theorem: NativeUnrTableStored shows `whole` of what the
   kernel stores in its tables, and NativeUnrTableSites makes the row of every
   call with the rules here. No premise is made about the platform. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope tprog_scope.

(* ------------------------------------------------------------------------ *)
(* Values. *)

Fixpoint whole (v : value) : bool :=
  let all := fix all (vs : list value) := match vs with [] => true | v :: vs => whole v && all vs end in
  let fields := fix fields (fs : list (sym * value)) := match fs with [] => true | (_, v) :: fs => whole v && fields fs end in
  match v with
  | VObj _ fs => fields fs
  | VVec _ vs | VInit vs => all vs
  | VOpt _ (Some v) | VExp _ _ _ v | VUnexpected v | VAlt _ v => whole v
  | VUniq None | VUniq (Some (VPtr _)) | VMap _ _ _ _ | VMoved | VUninit _ => false
  | VUniq (Some v) => whole v
  | _ => true
  end.

(* Induction over every part of a value. *)
Lemma value_all : forall P : value -> Prop,
  (forall c fs, Forall (fun f => P (snd f)) fs -> P (VObj c fs)) ->
  (forall t vs, Forall P vs -> P (VVec t vs)) -> (forall vs, Forall P vs -> P (VInit vs)) ->
  (forall t v, P v -> P (VOpt t (Some v))) -> (forall t e g v, P v -> P (VExp t e g v)) ->
  (forall v, P v -> P (VUnexpected v)) -> (forall i v, P v -> P (VAlt i v)) -> (forall v, P v -> P (VUniq (Some v))) ->
  (forall v, match v with
     | VObj _ _ | VVec _ _ | VInit _ | VOpt _ (Some _) | VExp _ _ _ _ | VUnexpected _ | VAlt _ _ | VUniq (Some _) => True
     | _ => P v end) -> forall v, P v.
Proof.
  intros P HO HV HI HOpt HE HX HA HU H. fix self 1. intros v. destruct v; match goal with |- P ?x => try exact (H x) end.
  - apply HO. induction fields as [|[f w] fs IH]; constructor; [exact (self w) | exact IH].
  - apply HV. induction xs as [|w ws IH]; constructor; [exact (self w) | exact IH].
  - destruct o as [w|]; [exact (HOpt _ w (self w)) | exact (H (VOpt t None))].
  - apply HE, self.
  - apply HX, self.
  - apply HA, self.
  - destruct o as [w|]; [exact (HU w (self w)) | exact (H (VUniq None))].
  - apply HI. induction xs as [|w ws IH]; constructor; [exact (self w) | exact IH].
Qed.

Lemma whole_object : forall c fs, whole (VObj c fs) = forallb (fun f => whole (snd f)) fs.
Proof.
  intros c fs. change (whole (VObj c fs)) with
    ((fix fields (fs : list (sym * value)) := match fs with [] => true | (_, v) :: fs => whole v && fields fs end) fs).
  induction fs as [|[f v] fs IH]; [reflexivity|]. cbn [forallb snd]. rewrite <- IH. reflexivity.
Qed.
Lemma whole_vector : forall t vs, whole (VVec t vs) = forallb whole vs.
Proof. reflexivity. Qed.
Lemma whole_list : forall vs, whole (VInit vs) = forallb whole vs.
Proof. reflexivity. Qed.
Lemma whole_box : forall v, whole (VUniq (Some v)) = true -> whole v = true /\ forall p, v <> VPtr p.
Proof. intros v H. destruct v; try (split; [exact H | discriminate]). discriminate H. Qed.
Lemma whole_proper : forall v, whole v = true -> proper v = true.
Proof. intros v H. destruct v; try reflexivity; discriminate H. Qed.

(* What the library knows of the value from its text alone is what the machine reads off it. *)
Lemma whole_copies : forall v, whole v = true -> copying v = CopyOk /\ duplicable v = CopyOk.
Proof.
  apply (value_all (fun v => whole v = true -> copying v = CopyOk /\ duplicable v = CopyOk)).
  - intros c fs H W. rewrite whole_object in W. induction H as [|[f v] fs Hv _ IH]; [split; reflexivity|].
    cbn [forallb snd] in W, Hv. apply andb_prop in W as [Wv Ws]. destruct (Hv Wv) as [C1 D1]. destruct (IH Ws) as [C2 D2].
    cbn [copying duplicable] in *. rewrite C1, D1. split; assumption.
  - intros t vs H W. rewrite whole_vector in W. induction H as [|v vs Hv _ IH]; [split; reflexivity|].
    cbn [forallb] in W. apply andb_prop in W as [Wv Ws]. destruct (Hv Wv) as [C1 D1]. destruct (IH Ws) as [C2 D2].
    cbn [copying duplicable] in *. rewrite C1, D1. split; assumption.
  - intros vs H W. rewrite whole_list in W. induction H as [|v vs Hv _ IH]; [split; reflexivity|].
    cbn [forallb] in W. apply andb_prop in W as [Wv Ws]. destruct (Hv Wv) as [C1 D1]. destruct (IH Ws) as [C2 D2].
    cbn [copying duplicable] in *. rewrite C1, D1. split; assumption.
  - intros t v H. exact H.
  - intros t e g v H. exact H.
  - intros v H. exact H.
  - intros i v H. exact H.
  - intros v H W. destruct (whole_box v W) as [Wv N]. destruct (H Wv) as [C D].
    destruct v; try (split; [exact C | exact D]). contradiction (N p eq_refl).
  - intros v. destruct v; try exact I; try (intros _; split; reflexivity); try discriminate;
      destruct o; try exact I; try (intros _; split; reflexivity); discriminate.
Qed.
Lemma whole_stores : forall v, whole v = true -> stores v = owns_storage v.
Proof.
  apply (value_all (fun v => whole v = true -> stores v = owns_storage v)).
  - intros c fs H W. rewrite whole_object in W. induction H as [|[f v] fs Hv _ IH]; [reflexivity|].
    cbn [forallb snd] in W, Hv. apply andb_prop in W as [Wv Ws]. specialize (Hv Wv). specialize (IH Ws).
    cbn [stores owns_storage] in *. rewrite Hv, IH. reflexivity.
  - intros t vs _ _. reflexivity.
  - intros vs H W. rewrite whole_list in W. induction H as [|v vs Hv _ IH]; [reflexivity|].
    cbn [forallb] in W. apply andb_prop in W as [Wv Ws]. specialize (Hv Wv). specialize (IH Ws).
    cbn [stores owns_storage] in *. rewrite Hv, IH. reflexivity.
  - intros t v H. exact H.
  - intros t e g v H. exact H.
  - intros v H. exact H.
  - intros i v H. exact H.
  - intros v _ _. reflexivity.
  - intros v. destruct v; try exact I; try (intros _; reflexivity); try discriminate; destruct o; try exact I; intros _; reflexivity.
Qed.
Lemma whole_vacated : forall v, whole v = true -> vacated v = moved_from v.
Proof.
  apply (value_all (fun v => whole v = true -> vacated v = moved_from v)).
  - intros c fs H W. rewrite whole_object in W. cbn [vacated moved_from]. destruct (Pos.eqb c s_pair); [|reflexivity]. f_equal.
    induction H as [|[f v] fs Hv _ IH]; [reflexivity|]. cbn [forallb snd] in W, Hv. apply andb_prop in W as [Wv Ws].
    rewrite (Hv Wv), (IH Ws). reflexivity.
  - reflexivity.
  - reflexivity.
  - intros t v H W. cbn [vacated moved_from option_map]. rewrite (H W). reflexivity.
  - intros t e g v H W. cbn [vacated moved_from]. rewrite (H W). reflexivity.
  - intros v H W. cbn [vacated moved_from]. rewrite (H W). reflexivity.
  - intros i v H W. cbn [vacated moved_from]. rewrite (H W). reflexivity.
  - reflexivity.
  - intros v. destruct v; try exact I; try (intros _; reflexivity); try discriminate; destruct o; try exact I; intros _; reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* What a copy of the value asks for. *)
Fixpoint demand_fields (fs : list (sym * value)) : list need * bool :=
  match fs with [] => ([], true) | (_, v) :: fs => and_then (copy_demands v) (demand_fields fs) end.
Fixpoint demand_all (vs : list value) : list need * bool :=
  match vs with [] => ([], true) | v :: vs => and_then (copy_demands v) (demand_all vs) end.
Lemma demands_object : forall c fs, copy_demands (VObj c fs) = demand_fields fs.
Proof. reflexivity. Qed.
Lemma demands_vector : forall t vs, copy_demands (VVec t vs) = and_then ([Elements t (List.length vs)], true) (demand_all vs).
Proof. reflexivity. Qed.
Lemma demands_list : forall vs, copy_demands (VInit vs) = demand_all vs.
Proof. reflexivity. Qed.
(* The copy of a whole value goes on to its end, so the list is that of all its parts. *)
Lemma whole_demands : forall v, whole v = true -> snd (copy_demands v) = true.
Proof.
  apply (value_all (fun v => whole v = true -> snd (copy_demands v) = true)).
  - intros c fs H W. rewrite whole_object in W. rewrite demands_object. induction H as [|[f v] fs Hv _ IH]; [reflexivity|].
    cbn [forallb snd] in W, Hv. apply andb_prop in W as [Wv Ws]. cbn [demand_fields]. unfold and_then.
    rewrite (Hv Wv). exact (IH Ws).
  - intros t vs H W. rewrite whole_vector in W. rewrite demands_vector. unfold and_then at 1. cbn [snd].
    induction H as [|v vs Hv _ IH]; [reflexivity|]. cbn [forallb] in W. apply andb_prop in W as [Wv Ws].
    cbn [demand_all]. unfold and_then. rewrite (Hv Wv). exact (IH Ws).
  - intros vs H W. rewrite whole_list in W. rewrite demands_list. induction H as [|v vs Hv _ IH]; [reflexivity|].
    cbn [forallb] in W. apply andb_prop in W as [Wv Ws]. cbn [demand_all]. unfold and_then. rewrite (Hv Wv). exact (IH Ws).
  - intros t v H. exact H.
  - intros t e g v H. exact H.
  - intros v H. exact H.
  - intros i v H. exact H.
  - intros v H W. destruct (whole_box v W) as [Wv _]. cbn [copy_demands]. unfold and_then. cbn [snd]. exact (H Wv).
  - intros v. destruct v; try exact I; try (intros _; reflexivity); try discriminate;
      destruct o; try exact I; try (intros _; reflexivity); discriminate.
Qed.
Lemma needs_fields_cons : forall f v fs, whole v = true ->
  fst (demand_fields ((f, v) :: fs)) = copy_needs v ++ fst (demand_fields fs).
Proof. intros f v fs W. cbn [demand_fields]. unfold and_then. rewrite (whole_demands v W). reflexivity. Qed.
Lemma needs_all_cons : forall v vs, whole v = true -> fst (demand_all (v :: vs)) = copy_needs v ++ fst (demand_all vs).
Proof. intros v vs W. cbn [demand_all]. unfold and_then. rewrite (whole_demands v W). reflexivity. Qed.

(* The loops of `duplicate`, by name. *)
Fixpoint duplicate_fields (fs : list (sym * value)) : tprog (list (sym * value)) :=
  match fs with
  | [] => done []
  | (f, v) :: fs => x <- duplicate kernel_shape v ; xs <- duplicate_fields fs ; done ((f, x) :: xs)
  end.
Fixpoint duplicate_all (vs : list value) : tprog (list value) :=
  match vs with
  | [] => done []
  | v :: vs => x <- duplicate kernel_shape v ; xs <- duplicate_all vs ; done (x :: xs)
  end.
Lemma duplicate_object : forall c fs,
  duplicate kernel_shape (VObj c fs) = (gs <- duplicate_fields fs ; done (VObj c gs)).
Proof. reflexivity. Qed.
Lemma duplicate_vector : forall t vs, duplicate kernel_shape (VVec t vs)
  = (acquire true [Elements t (List.length vs)] ;; xs <- duplicate_all vs ; done (VVec t xs)).
Proof. reflexivity. Qed.
Lemma duplicate_list : forall vs, duplicate kernel_shape (VInit vs) = (xs <- duplicate_all vs ; done (VInit xs)).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
Section Values.
Variable E : platform.
Local Abbreviation does := (twp E kernel_table).

(* Programs, composed. *)
Lemma twp_mono : forall A (m : tprog A) h (Q Q' : list note -> hstore -> ending A -> Prop), does m h Q ->
  (forall ns h' r, Q ns h' r -> Q' ns h' r) -> does m h Q'.
Proof.
  intros A m h Q Q' W Imp k K. apply (reach_mono _ _ _ _ _ (W k K)). intros ns y (h' & r & -> & HQ). exists h', r. auto.
Qed.
Lemma twp_done : forall A (a : A) h (Q : list note -> hstore -> ending A -> Prop), Q [] h (Normal a) -> does (done a) h Q.
Proof. intros A a h Q H k K. apply reach_here. exists h, (Normal a). split; [reflexivity | exact H]. Qed.
Lemma twp_sequel : forall A B (m : tprog A) (f : A -> tprog B) h Q1 (Q : list note -> hstore -> ending B -> Prop),
  does m h Q1 ->
  (forall ns h1 a, Q1 ns h1 (Normal a) -> does (f a) h1 (fun ns' h2 r => Q (ns ++ ns') h2 r)) ->
  (forall ns h1 e, Q1 ns h1 (Thrown e) -> Q ns h1 (Thrown e)) -> does (sequel m f) h Q.
Proof.
  intros A B m f h Q1 Q W Next Thw k K. unfold sequel.
  apply (reach_twp E kernel_table _ m h Q1 (fun a => f a k) K _ W). intros ns h1 [a|e] H1; cbn [lands].
  - apply (reach_mono _ _ _ _ _ (Next ns h1 a H1 k K)). intros ns' y (h2 & r & -> & HQ). exists h2, r. auto.
  - apply reach_here. exists h1, (Thrown e). split; [reflexivity|]. rewrite app_nil_r. exact (Thw ns h1 e H1).
Qed.

(* ------------------------------------------------------------------------ *)
(* Needs asked one after the other. *)
Lemma asks_app : forall op a b, asks E op (a ++ b) = asks E op a + asks E op b.
Proof.
  intros op a b. induction a as [|d a IH]; [reflexivity|]. cbn [app asks]. rewrite IH. destruct (demand_of E op d); reflexivity.
Qed.
Lemma serve_app : forall op a b q, serve E op q (a ++ b) =
  match serve E op q a with Some e => Some e | None => serve E op (q + asks E op a) b end.
Proof.
  intros op a b. induction a as [|d a IH]; intros q; [cbn [app serve asks]; rewrite Nat.add_0_r; reflexivity|].
  cbn [app serve asks]. destruct (demand_of E op d) as [x l| |r]; [reflexivity | apply IH |].
  destruct (Z.ltb difference_max (bytes r)); [reflexivity|]. destruct (refuses E op q r); [reflexivity|].
  rewrite IH, Nat.add_succ_comm. reflexivity.
Qed.

(* The record of the needs ds asked one by one as the requests of the
   operation op from its q-th on, up to the first that is refused, and how
   many requests that makes. *)
Fixpoint each_asked (op q : nat) (ds : list need) : list note :=
  match ds with
  | [] => []
  | d :: ds => Claimed op q [d] (serve E op q [d]) ::
      match serve E op q [d] with Some _ => [] | None => each_asked op (q + asks E op [d]) ds end
  end.
Fixpoint each_counts (op q : nat) (ds : list need) : nat :=
  match ds with
  | [] => 0
  | d :: ds => asks E op [d] + match serve E op q [d] with Some _ => 0 | None => each_counts op (q + asks E op [d]) ds end
  end.
(* A program that asks them and gives a. *)
Definition served {A} (ds : list need) (h : hstore) (a : A) (ns : list note) (h' : hstore) (r : ending A) : Prop :=
  ns = each_asked (operation h) (asked h) ds /\ h' = more (each_counts (operation h) (asked h) ds) h /\
  r = match serve E (operation h) (asked h) ds with None => Normal a | Some e => Thrown e end.

(* The library's one request of the list is refused where the first of the single ones is, with the same exception. *)
Theorem serve_each : forall op ds q,
  serve E op q ds = fold_right (fun n (o : option exception_kind) =>
    match n with Claimed _ _ _ (Some e) => Some e | _ => o end) None (each_asked op q ds).
Proof.
  intros op ds. induction ds as [|d ds IH]; intros q; [reflexivity|].
  change (d :: ds) with ([d] ++ ds). rewrite serve_app. cbn [app each_asked fold_right].
  destruct (serve E op q [d]); [reflexivity | apply IH].
Qed.
Lemma each_counts_all : forall op ds q, serve E op q ds = None -> each_counts op q ds = asks E op ds.
Proof.
  intros op ds. induction ds as [|d ds IH]; intros q H; [reflexivity|].
  change (d :: ds) with ([d] ++ ds) in H |- *. rewrite serve_app in H. rewrite asks_app. cbn [app each_counts].
  destruct (serve E op q [d]); [discriminate H|]. rewrite (IH _ H). reflexivity.
Qed.
Lemma each_asked_app : forall op a b q, each_asked op q (a ++ b) =
  each_asked op q a ++ match serve E op q a with Some _ => [] | None => each_asked op (q + asks E op a) b end.
Proof.
  intros op a b. induction a as [|d a IH]; intros q; [cbn [app each_asked serve asks]; rewrite Nat.add_0_r; reflexivity|].
  cbn [app each_asked]. f_equal. change (d :: a) with ([d] ++ a). rewrite serve_app, asks_app.
  destruct (serve E op q [d]); [reflexivity|]. rewrite IH, Nat.add_assoc. reflexivity.
Qed.
Lemma each_counts_app : forall op a b q, each_counts op q (a ++ b) =
  each_counts op q a + match serve E op q a with Some _ => 0 | None => each_counts op (q + asks E op a) b end.
Proof.
  intros op a b. induction a as [|d a IH]; intros q; [cbn [app each_counts serve asks]; rewrite Nat.add_0_r; reflexivity|].
  cbn [app each_counts]. change (d :: a) with ([d] ++ a). rewrite serve_app, asks_app.
  destruct (serve E op q [d]); [rewrite !Nat.add_0_r; reflexivity|]. rewrite IH, !Nat.add_assoc. reflexivity.
Qed.

Lemma more_none : forall h, more 0 h = h.
Proof. intros [C A B op q]. unfold more. cbn. rewrite Nat.add_0_r. reflexivity. Qed.
Lemma more_more : forall a b h, more a (more b h) = more (b + a) h.
Proof. intros a b [C A B op q]. unfold more. cbn. rewrite Nat.add_assoc. reflexivity. Qed.

Lemma served_nothing : forall A (a : A) h, does (done a) h (served [] h a).
Proof. intros A a h. apply twp_done. split; [reflexivity|]. split; [symmetry; apply more_none | reflexivity]. Qed.
Lemma served_need : forall d h, does (acquire true [d]) h (served [d] h tt).
Proof.
  intros d h k K. unfold acquire. apply reach_request_in.
  - intros e S. apply reach_here. exists (more (asks E (operation h) [d]) h), (Thrown e). split; [reflexivity|].
    unfold served. cbn [each_asked each_counts]. rewrite S, Nat.add_0_r. auto.
  - intros S. apply reach_here. exists (more (asks E (operation h) [d]) h), (Normal tt). split; [reflexivity|].
    unfold served. cbn [each_asked each_counts]. rewrite S, Nat.add_0_r. auto.
Qed.
Lemma served_sequel : forall A B (m : tprog A) (f : A -> tprog B) h ds es a b, does m h (served ds h a) ->
  (forall h1, does (f a) h1 (served es h1 b)) -> does (sequel m f) h (served (ds ++ es) h b).
Proof.
  intros A B m f h ds es a b W Next. apply (twp_sequel _ _ m f h _ _ W).
  - intros ns h1 a' (-> & -> & Er). destruct (serve E (operation h) (asked h) ds) as [e|] eqn:S; [discriminate Er|].
    injection Er as ->. apply (twp_mono _ _ _ _ _ (Next _)). intros ns h2 r (-> & -> & ->).
    unfold served. cbn [more operation asked]. rewrite each_asked_app, each_counts_app, serve_app, S, (each_counts_all _ _ _ S).
    split; [reflexivity|]. split; [apply more_more | reflexivity].
  - intros ns h1 e (-> & -> & Er). destruct (serve E (operation h) (asked h) ds) as [e'|] eqn:S; [|discriminate Er].
    injection Er as ->. unfold served. rewrite each_asked_app, each_counts_app, serve_app, S, app_nil_r, Nat.add_0_r. auto.
Qed.

(* ------------------------------------------------------------------------ *)
(* The copy, inside a copy in progress and at the client's clock. *)
Definition repeats (v : value) : Prop := whole v = true -> forall h, does (duplicate kernel_shape v) h (served (copy_needs v) h v).
Lemma repeats_fields : forall fs, Forall (fun f => repeats (snd f)) fs -> forallb (fun f => whole (snd f)) fs = true ->
  forall h, does (duplicate_fields fs) h (served (fst (demand_fields fs)) h fs).
Proof.
  intros fs H. induction H as [|[f v] fs Hv _ IH]; intros W h; [apply served_nothing|].
  cbn [forallb snd] in W, Hv. apply andb_prop in W as [Wv Ws]. rewrite (needs_fields_cons f v fs Wv).
  cbn [duplicate_fields]. apply (served_sequel _ _ _ _ _ _ _ v _ (Hv Wv h)). intros h1.
  rewrite <- (app_nil_r (fst (demand_fields fs))). apply (served_sequel _ _ _ _ _ _ _ fs _ (IH Ws h1)). intros h2. apply served_nothing.
Qed.
Lemma repeats_all : forall vs, Forall repeats vs -> forallb whole vs = true ->
  forall h, does (duplicate_all vs) h (served (fst (demand_all vs)) h vs).
Proof.
  intros vs H. induction H as [|v vs Hv _ IH]; intros W h; [apply served_nothing|].
  cbn [forallb] in W. apply andb_prop in W as [Wv Ws]. rewrite (needs_all_cons v vs Wv).
  cbn [duplicate_all]. apply (served_sequel _ _ _ _ _ _ _ v _ (Hv Wv h)). intros h1.
  rewrite <- (app_nil_r (fst (demand_all vs))). apply (served_sequel _ _ _ _ _ _ _ vs _ (IH Ws h1)). intros h2. apply served_nothing.
Qed.
Lemma repeats_within : forall v w (f : value -> value), repeats v -> whole v = true -> copy_needs w = copy_needs v ->
  duplicate kernel_shape w = (x <- duplicate kernel_shape v ; done (f x)) -> f v = w ->
  forall h, does (duplicate kernel_shape w) h (served (copy_needs w) h w).
Proof.
  intros v w f R W En Ed Ef h. rewrite Ed, En, <- (app_nil_r (copy_needs v)), <- Ef.
  apply (served_sequel _ _ _ _ _ _ _ v _ (R W h)). intros h1. apply served_nothing.
Qed.
Theorem duplicate_whole : forall v, repeats v.
Proof.
  apply value_all.
  - intros c fs H W h. rewrite whole_object in W. rewrite duplicate_object. unfold copy_needs. rewrite demands_object.
    rewrite <- (app_nil_r (fst (demand_fields fs))). apply (served_sequel _ _ _ _ _ _ _ fs _ (repeats_fields fs H W h)).
    intros h1. apply served_nothing.
  - intros t vs H W h. rewrite whole_vector in W. rewrite duplicate_vector. unfold copy_needs. rewrite demands_vector.
    unfold and_then. cbn [fst snd]. apply (served_sequel _ _ _ _ _ _ _ tt _ (served_need _ h)). intros h1.
    rewrite <- (app_nil_r (fst (demand_all vs))). apply (served_sequel _ _ _ _ _ _ _ vs _ (repeats_all vs H W h1)).
    intros h2. apply served_nothing.
  - intros vs H W h. rewrite whole_list in W. rewrite duplicate_list. unfold copy_needs. rewrite demands_list.
    rewrite <- (app_nil_r (fst (demand_all vs))). apply (served_sequel _ _ _ _ _ _ _ vs _ (repeats_all vs H W h)).
    intros h1. apply served_nothing.
  - intros t v H W. apply (repeats_within v (VOpt t (Some v)) (fun x => VOpt t (Some x)) H W); reflexivity.
  - intros t e g v H W. apply (repeats_within v (VExp t e g v) (VExp t e g) H W); reflexivity.
  - intros v H W. apply (repeats_within v (VUnexpected v) VUnexpected H W); reflexivity.
  - intros i v H W. apply (repeats_within v (VAlt i v) (VAlt i) H W); reflexivity.
  - intros v H W h. destruct (whole_box v W) as [Wv N].
    replace (duplicate kernel_shape (VUniq (Some v))) with
      (acquire true [Object (object_type v)] ;; x <- duplicate kernel_shape v ; done (VUniq (Some x)))
      by (destruct v; try reflexivity; contradiction (N p eq_refl)).
    change (copy_needs (VUniq (Some v))) with ([Object (object_type v)] ++ copy_needs v).
    apply (served_sequel _ _ _ _ _ _ _ tt _ (served_need _ h)). intros h1. rewrite <- (app_nil_r (copy_needs v)).
    apply (served_sequel _ _ _ _ _ _ _ v _ (H Wv h1)). intros h2. apply served_nothing.
  - intros v. destruct v; try exact I; try discriminate; try (intros _ h; apply served_nothing).
    + intros _ h. change (duplicate kernel_shape (VStr s)) with (acquire true [Text (String.length s)] ;; done (VStr s)).
      change (copy_needs (VStr s)) with ([Text (String.length s)] ++ []).
      apply (served_sequel _ _ _ _ _ _ _ tt _ (served_need _ h)). intros h1. apply served_nothing.
    + destruct o; [exact I|]. intros _ h. apply served_nothing.
    + destruct o; [exact I | discriminate].
Qed.

(* A copy of v at the client's clock: it asks nothing for a value that owns
   no storage; otherwise the operation begins at the clock, which moves, and
   the needs are asked one after the other. *)
Definition copied (v : value) (h : hstore) (ns : list note) (h' : hstore) (r : ending value) : Prop :=
  if owns_storage v then
    exists ns', ns = Acquired (next (client h)) [] None :: ns' /\ served (copy_needs v) (started h) v ns' h' r
  else ns = [] /\ h' = h /\ r = Normal v.
Theorem copy_whole : forall v h, whole v = true -> does (copy kernel_shape false v) h (copied v h).
Proof.
  intros v h W k K. unfold copy, copied. rewrite (proj2 (whole_copies v W)), (whole_stores v W). destruct (owns_storage v).
  - eapply reach_step; [reflexivity | exact I |]. cbn [tnoted app].
    apply (reach_mono _ _ _ _ _ (duplicate_whole v W (started h) k K)). intros ns y (h' & r & -> & S).
    exists h', r. split; [reflexivity|]. exists ns. auto.
  - apply reach_here. exists h, (Normal v). auto.
Qed.
(* What it leaves of the store: everything but the clock and the operation. *)
Lemma copied_keeps : forall v h ns h' r, copied v h ns h' r ->
  autos h' = autos h /\ blocks h' = blocks h /\ memory (client h') = memory (client h) /\
  next (client h') = (if owns_storage v then S (next (client h)) else next (client h)) /\
  r = match (if owns_storage v then serve E (next (client h)) 0 (copy_needs v) else None) with
      | None => Normal v | Some e => Thrown e end.
Proof.
  intros v h ns h' r H. unfold copied in H. destruct (owns_storage v).
  - destruct H as (ns' & -> & (_ & -> & ->)). repeat split.
  - destruct H as (-> & -> & ->). repeat split.
Qed.

(* ------------------------------------------------------------------------ *)
(* The end of a value. *)
Lemma delete_all_inert : forall vs k K h (R : list note -> tconfig -> Prop), Forall (inert E) vs ->
  reach E kernel_table (TRunning k K h) R -> reach E kernel_table (TRunning (delete_all vs k) K h) R.
Proof.
  intros vs k K h R H. induction H as [|v vs Hv _ IH]; intros G; [exact G|]. cbn [delete_all]. apply Hv. exact (IH G).
Qed.
Lemma inert_parts : forall (I : value -> Prop) fs, Forall (fun f : sym * value => I (snd f)) fs -> Forall I (parts fs).
Proof. intros I fs H. unfold parts. apply Forall_rev. apply Forall_map. exact H. Qed.
Theorem whole_inert : forall v, whole v = true -> inert E v.
Proof.
  apply (value_all (fun v => whole v = true -> inert E v)); unfold inert.
  - intros c fs H W k K h R G. rewrite whole_object, forallb_forall in W.
    eapply reach_step; [reflexivity | exact I |]. apply delete_all_inert; [|exact G]. apply inert_parts.
    rewrite Forall_forall in H |- *. intros f Hf. exact (H f Hf (W f Hf)).
  - intros t vs H W k K h R G. rewrite whole_vector, forallb_forall in W.
    eapply reach_step; [reflexivity | exact I |]. apply delete_all_inert; [|exact G]. apply Forall_rev.
    rewrite Forall_forall in H |- *. intros v Hv. exact (H v Hv (W v Hv)).
  - intros vs _ _ k K h R G. eapply reach_step; [reflexivity | exact I | exact G].
  - intros t v H W k K h R G. eapply reach_step; [reflexivity | exact I |]. exact (H W k K h R G).
  - intros t e g v H W k K h R G. eapply reach_step; [reflexivity | exact I |]. exact (H W k K h R G).
  - intros v H W k K h R G. eapply reach_step; [reflexivity | exact I |]. exact (H W k K h R G).
  - intros i v H W k K h R G. eapply reach_step; [reflexivity | exact I |]. exact (H W k K h R G).
  - intros v H W k K h R G. destruct (whole_box v W) as [Wv N].
    apply (reach_step E kernel_table _ (Action Destroy) (TRunning (TDelete v k) K h)); [|exact I | exact (H Wv k K h R G)].
    destruct v; try reflexivity. contradiction (N p eq_refl).
  - intros v. destruct v as [| | | | |t [v|]| | | |[v|]| | | | | | | | | | |]; try exact I; try discriminate;
      intros _ next K h R G; (eapply reach_step; [reflexivity | exact I | exact G]).
Qed.

(* ------------------------------------------------------------------------ *)
(* An object of type t made from an expression whose value has that type. *)
Definition typed (t : rty) (v : value) : Prop :=
  t <> RSpan /\ forall batch (k : value -> tcommand), initialize kernel_shape kernel_layout batch t v k = k v.
Lemma into_is_obtain : forall t r, t <> RSpan -> into kernel_shape kernel_layout false t r
  = (v <- obtain kernel_shape false r ; initialize kernel_shape kernel_layout false t v).
Proof. intros t r N. destruct t; try reflexivity. contradiction (N eq_refl). Qed.
Lemma typed_goes_on : forall t v (m : tprog value) h (Q : list note -> hstore -> ending value -> Prop), typed t v ->
  does m h (fun ns h' r => (forall w, r = Normal w -> w = v) /\ Q ns h' r) ->
  does (x <- m ; initialize kernel_shape kernel_layout false t x) h Q.
Proof.
  intros t v m h Q [_ T] W. apply (twp_sequel _ _ _ _ _ _ _ W).
  - intros ns h1 a [Ev HQ] k K. rewrite (Ev a eq_refl) in HQ |- *. rewrite T. apply reach_here.
    exists h1, (Normal v). split; [reflexivity|]. rewrite app_nil_r. exact HQ.
  - intros ns h1 e [_ HQ]. exact HQ.
Qed.

Theorem into_value : forall t v h, typed t v ->
  does (into kernel_shape kernel_layout false t (HVal v)) h (fun ns h' r => ns = [] /\ h' = h /\ r = Normal v).
Proof.
  intros t v h T. rewrite (into_is_obtain t _ (proj1 T)). apply (typed_goes_on t v _ h _ T).
  apply twp_done. split; [intros w Ew; injection Ew as <-; reflexivity | auto].
Qed.
(* From an lvalue: a copy. *)
Theorem into_object : forall t v l h, typed t v -> whole v = true -> spot_fetch h l = Some v ->
  does (into kernel_shape kernel_layout false t (HLoc l)) h
    (fun ns h' r => exists ns', ns = looked l v ++ ns' /\ copied v h ns' h' r).
Proof.
  intros t v l h T W Fe. rewrite (into_is_obtain t _ (proj1 T)). apply (typed_goes_on t v _ h _ T). intros k K.
  unfold obtain, sequel, load. apply (reach_load _ _ _ _ _ _ _ _ Fe (whole_proper v W)).
  apply (reach_mono _ _ _ _ _ (copy_whole v h W k K)). intros ns y (h' & r & -> & C). exists h', r. split; [reflexivity|].
  split; [|exists ns; auto]. intros w ->. destruct (copied_keeps _ _ _ _ _ C) as (_ & _ & _ & _ & Er).
  destruct (if owns_storage v then serve E (next (client h)) 0 (copy_needs v) else None); [discriminate Er|].
  injection Er as ->. reflexivity.
Qed.
(* From an xvalue: a scalar is read, any other value leaves behind what a move leaves. *)
Definition moved_out (l : spot) (v : value) (h : hstore) (ns : list note) (h' : hstore) (r : ending value) : Prop :=
  r = Normal v /\
  if is_scalar v then ns = looked l v /\ h' = h
  else ns = looked l v ++ wrote false l (moved_from v) /\ spot_assign false h l (moved_from v) = Some h'.
Theorem into_moved : forall t v l h, typed t v -> whole v = true -> spot_fetch h l = Some v ->
  (is_scalar v = false -> exists h', spot_assign false h l (moved_from v) = Some h') ->
  does (into kernel_shape kernel_layout false t (HMove l)) h (moved_out l v h).
Proof.
  intros t v l h T W Fe As. rewrite (into_is_obtain t _ (proj1 T)). apply (typed_goes_on t v _ h _ T). intros k K.
  unfold obtain, sequel, load, moved_out. apply (reach_load _ _ _ _ _ _ _ _ Fe (whole_proper v W)).
  destruct (is_scalar v) eqn:Sc.
  - apply reach_here. exists h, (Normal v). split; [reflexivity|]. split; [intros w Ew; injection Ew as <-; reflexivity|].
    rewrite app_nil_r. auto.
  - destruct (As eq_refl) as [h' Eh]. unfold store. rewrite (whole_vacated v W). apply (reach_write _ _ _ _ _ _ _ _ h' _ Eh).
    apply reach_here. exists h', (Normal v). split; [reflexivity|]. split; [intros w Ew; injection Ew as <-; reflexivity|].
    rewrite app_nil_r. auto.
Qed.

(* ------------------------------------------------------------------------ *)
(* The row: the key, then the mapped value; where that throws, the key ends. *)
Theorem row_made : forall T key rest h Qk (Q : list note -> hstore -> ending value -> Prop),
  does (into kernel_shape kernel_layout false (i_key T) key) h Qk ->
  (forall ns h1 x, Qk ns h1 (Normal x) -> inert E x /\
     does (mapped false T rest) h1 (fun ns2 h2 r =>
       Q (ns ++ ns2) h2 match r with Normal y => Normal (VPair x y) | Thrown e => Thrown e end)) ->
  (forall ns h1 e, Qk ns h1 (Thrown e) -> Q ns h1 (Thrown e)) ->
  does (row_of false T key rest) h Q.
Proof.
  intros T key rest h Qk Q W Next Thw. unfold row_of. apply (twp_sequel _ _ _ _ _ _ _ W); [|exact Thw].
  intros ns h1 x Hx. destruct (Next ns h1 x Hx) as [In Wm]. intros k K. unfold sequel, unwinding, delete.
  apply reach_enter.
  apply (reach_twp E kernel_table _ (mapped false T rest) h1 _ _ _ _ Wm). intros ns2 h2 [y|e] HQ; cbn [lands].
  - apply reach_leave_cleanup. apply reach_here. exists h2, (Normal (VPair x y)). split; [reflexivity|]. rewrite app_nil_r. exact HQ.
  - apply reach_unwind_cleanup. apply In. apply reach_resume. apply reach_here. exists h2, (Thrown e). split; [reflexivity|].
    rewrite app_nil_r. exact HQ.
Qed.
End Values.
