(* The opacity of a class, first stage: what a run never does to an object.

   NativeUnrMachine keeps a FrameBuffer as a library sequence in a cell. A
   second machine holds such a cell as an object of the class and runs the
   functions of the class from their text. It has no step where code outside
   the class reads or writes the whole place of a cell it holds, writes
   anywhere inside one, or calls a constructor of the class on anything but
   the whole place of a cell it does not hold yet. This module shows that a
   run of the first machine never asks for such a step, given what the second
   stage has to show of the bodies of functions and lambdas. It shows two more
   facts of every state of such a run, for the premises of others: the
   contents of every cell are good, a predicate the second stage chooses, and
   every call is one its function admits.

   The marks are calls. A cell becomes held when a constructor of the class is
   invoked on its whole place straight after the cell begins:
   Begin v (fun p => Invoke c [RLoc p] k). A member of the class invoked on the
   whole place of a cell is granted that cell for the time of its body. All
   other code may name the whole place of a held cell only to pass it on, and
   may read inside a held cell but not write there.

   The text of a function is judged without knowing where its values came
   from, so the values say it. A cell is lax when it may keep places into held
   cells; which cells are lax is fixed where they begin, by the rule the text
   of the Begin meets, and the ghost does not record it. A place is tight when
   its cell is not lax. A value is ok when it is good and every place it keeps
   is tight and, but for the base of a span, not the whole of a held cell. It
   is strict when, but for the base of a span again, it keeps no place of a
   held cell at all. A cell keeps a strict value unless it is lax. So what is
   read through a place out of a value is strict, and a pointer, a reference
   or an iterator read out of a cell that is not lax may be written through.

   A span is a view. Its base may be the whole place of a held cell in a
   strict value too, so a cell that is not lax may keep a span over an object
   of the class. Nothing is written through the span for that: the base is
   only followed to an element, a write through an element is a write inside
   the cell of the base, and the rule for a write asks the grant of a held
   cell whatever the place came from (part_write_refused).

   An argument and a result have a mode: Whole, the whole place of a held
   cell, to be passed on; Shared, an ok value or a place to read through, of a
   lax cell too; Strict, a strict value or a tight place to read through;
   Owned, a strict value or a tight place outside the held cells, to be
   written through and moved from.

   ok_cmd W g m c says that the text of c keeps to this in the world W, the
   addresses given out so far with the held and the lax ones among them, under
   the grant g, in a function whose result has the mode m. What follows an
   operation is judged in every later world, on everything the machine may
   hand it. clean G x says it of a configuration, with a ghost G that the
   function `after` moves on with the machine. Then:

     clean_step    every step keeps a clean configuration clean;
     clean_runs    so does every run, the ghost folded by `after`;
     clean_sane    a clean configuration is not astray, where astray is what
                   the second machine cannot follow;
     clean_good    the contents of every cell of a clean configuration are good;
     clean_admits  a call in a clean configuration is admitted, and its
                   arguments have the modes of the function;
     clean_starts  the call a run starts with is clean.

   Left to the second stage are the hypotheses of the section, for the
   translation of the kernel's text: the body of every function and of every
   lambda is ok on the arguments a call may pass it, and good is kept by taking
   a part of a value and by replacing one. With them goes the choice of begins,
   member, takes, gives, admits, good and of fine, accepts and yields for the
   lambdas. Module Instance meets the hypotheses with a constructor, a member
   and a caller that keeps a pointer into its object in a lax cell and reads
   through it, so they can be met. Module Builder meets them with an object
   of a second class that keeps a span over an object of the class beside a
   count, in a cell that is not lax: a member of the second class reads
   through the span and writes the count, and the caller keeps a place of the
   count. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeUnrMachine.
From CppL Require NativeCxxLogic NativeUnrTarget.
Import ListNotations.
Local Open Scope list_scope.

(* What a run has done so far: the addresses below bound were given out, those
   in held are of cells constructed as objects of the class, and those in lax
   are of cells that may keep places into held cells. A cell stays in held and
   in lax when it ends, for no address is given out twice. *)
Record world := World { bound : nat; held : list nat; lax : list nat }.

(* Only an address that was given out is held or lax, and no held one is lax. *)
Definition sound (W : world) : Prop :=
  (forall a, In a (held W) -> a < bound W) /\ (forall a, In a (lax W) -> a < bound W) /\
  forall a, In a (held W) -> ~ In a (lax W).

(* W' is a sound world some steps on from W. Nothing held or lax is forgotten,
   and no address W had given out becomes held or lax: a cell is the one or the
   other from its beginning. *)
Definition later (W W' : world) : Prop :=
  sound W' /\ bound W <= bound W' /\ incl (held W) (held W') /\ incl (lax W) (lax W') /\
  forall a, a < bound W -> (In a (held W') -> In a (held W)) /\ (In a (lax W') -> In a (lax W)).

Lemma later_sound : forall W W', later W W' -> sound W'.
Proof. intros W W' L. exact (proj1 L). Qed.
Lemma later_bound : forall W W', later W W' -> bound W <= bound W'.
Proof. intros W W' (_ & B & _). exact B. Qed.
Lemma later_held : forall W W' a, later W W' -> In a (held W) -> In a (held W').
Proof. intros W W' a (_ & _ & H & _). exact (H a). Qed.
Lemma later_lax : forall W W' a, later W W' -> In a (lax W) -> In a (lax W').
Proof. intros W W' a (_ & _ & _ & X & _). exact (X a). Qed.
Lemma later_old : forall W W' a, later W W' -> a < bound W ->
  (In a (held W') -> In a (held W)) /\ (In a (lax W') -> In a (lax W)).
Proof. intros W W' a (_ & _ & _ & _ & O). exact (O a). Qed.
Lemma later_refl : forall W, sound W -> later W W.
Proof.
  intros W Sd. split; [exact Sd|]. split; [lia|]. split; [apply incl_refl|]. split; [apply incl_refl|].
  intros a _. split; intros J; exact J.
Qed.
Lemma later_trans : forall W X Y, later W X -> later X Y -> later W Y.
Proof.
  intros W X Y (_ & B & H & L & O) (Sd & B' & H' & L' & O'). split; [exact Sd|]. split; [lia|].
  split; [exact (incl_tran H H')|]. split; [exact (incl_tran L L')|].
  intros a A. assert (A' : a < bound X) by lia. destruct (O a A) as [Oh Ol]. destruct (O' a A') as [Oh' Ol'].
  split; intros J; [exact (Oh (Oh' J)) | exact (Ol (Ol' J))].
Qed.

(* One more address given out: for nothing in particular, for a lax cell, and
   for a cell held at once. *)
Definition grow (W : world) : world := World (S (bound W)) (held W) (lax W).
Definition loose (W : world) : world := World (S (bound W)) (held W) (bound W :: lax W).
Definition built (W : world) : world := World (S (bound W)) (bound W :: held W) (lax W).

Lemma sound_grow : forall W, sound W -> sound (grow W).
Proof.
  intros W (H & L & D). split; [|split]; cbn [grow bound held lax].
  - intros a J. apply H in J. lia.
  - intros a J. apply L in J. lia.
  - exact D.
Qed.
Lemma sound_loose : forall W, sound W -> sound (loose W).
Proof.
  intros W (H & L & D). split; [|split]; cbn [loose bound held lax].
  - intros a J. apply H in J. lia.
  - intros a [<-|J]; [lia | apply L in J; lia].
  - intros a J [<-|J']; [apply H in J; lia | exact (D _ J J')].
Qed.
Lemma sound_built : forall W, sound W -> sound (built W).
Proof.
  intros W (H & L & D). split; [|split]; cbn [built bound held lax].
  - intros a [<-|J]; [lia | apply H in J; lia].
  - intros a J. apply L in J. lia.
  - intros a [<-|J] J'; [apply L in J'; lia | exact (D _ J J')].
Qed.
Lemma later_grow : forall W, sound W -> later W (grow W).
Proof.
  intros W Sd. split; [exact (sound_grow _ Sd)|]. split; [cbn; lia|]. split; [apply incl_refl|].
  split; [apply incl_refl|]. intros a _. split; intros J; exact J.
Qed.
Lemma later_loose : forall W, sound W -> later W (loose W).
Proof.
  intros W Sd. split; [exact (sound_loose _ Sd)|]. split; [cbn; lia|]. split; [apply incl_refl|].
  split; [intros a J; right; exact J|].
  intros a A. split; intros J; [exact J|]. cbn in J. destruct J as [<-|J]; [lia | exact J].
Qed.
Lemma later_built : forall W, sound W -> later W (built W).
Proof.
  intros W Sd. split; [exact (sound_built _ Sd)|]. split; [cbn; lia|]. split; [intros a J; right; exact J|].
  split; [apply incl_refl|].
  intros a A. split; intros J; [|exact J]. cbn in J. destruct J as [<-|J]; [lia | exact J].
Qed.
(* What a cell is at its beginning it is in every later world: neither held nor
   lax, lax, or held. *)
Lemma grown_plain : forall W X, sound W -> later (grow W) X -> ~ In (bound W) (held X) /\ ~ In (bound W) (lax X).
Proof.
  intros W X (H & L & _) LX. assert (A : bound W < bound (grow W)) by (cbn; lia).
  destruct (later_old _ _ _ LX A) as [Oh Ol]. split; intros J; [apply Oh, H in J | apply Ol, L in J]; lia.
Qed.
Lemma loosed_lax : forall W X, later (loose W) X -> In (bound W) (lax X).
Proof. intros W X LX. apply (later_lax _ _ _ LX). left. reflexivity. Qed.
Lemma built_held : forall W X, later (built W) X -> In (bound W) (held X).
Proof. intros W X LX. apply (later_held _ _ _ LX). left. reflexivity. Qed.

(* The place of a whole cell, and not of a part of its object. *)
Definition whole (p : place) : Prop := path p = [].
Definition wholeb (p : place) : bool := match path p with [] => true | _ :: _ => false end.
Lemma wholeb_whole : forall p, wholeb p = true <-> whole p.
Proof. intros p. unfold wholeb, whole. destruct (path p); split; congruence. Qed.

(* The cell an argument is the whole place of, where it is one. *)
Definition cell_of (r : rv) : option nat :=
  match r with RLoc p => if wholeb p then Some (root p) else None | _ => None end.

(* A place of a cell given out that is not lax: what is read through it is strict. *)
Definition tight (W : world) (p : place) : Prop := root p < bound W /\ ~ In (root p) (lax W).
(* A place a value may keep: tight, and not the whole of a held cell. *)
Definition ok_ref (W : world) (p : place) : Prop := tight W p /\ (whole p -> ~ In (root p) (held W)).
(* A place that may be written through: tight, and of no held cell. *)
Definition free (W : world) (p : place) : Prop := tight W p /\ ~ In (root p) (held W).
(* A place that may be handed on to be read, of a lax cell too: of a cell
   given out, and not the whole of a held one. *)
Definition readable (W : world) (p : place) : Prop :=
  root p < bound W /\ (whole p -> ~ In (root p) (held W)).
(* A place a command reads under the grant g: of a cell given out, and the
   whole of a held one only when it is the granted one. *)
Definition ok_place (W : world) (g : option nat) (p : place) : Prop :=
  root p < bound W /\ (whole p -> In (root p) (held W) -> g = Some (root p)).

Lemma tight_later : forall W W' p, later W W' -> tight W p -> tight W' p.
Proof.
  intros W W' p L (B & N). split; [pose proof (later_bound _ _ L); lia|].
  intros J. exact (N (proj2 (later_old _ _ _ L B) J)).
Qed.
Lemma ok_ref_later : forall W W' p, later W W' -> ok_ref W p -> ok_ref W' p.
Proof.
  intros W W' p L (T & N). split; [exact (tight_later _ _ _ L T)|].
  intros Wh J. exact (N Wh (proj1 (later_old _ _ _ L (proj1 T)) J)).
Qed.
Lemma free_later : forall W W' p, later W W' -> free W p -> free W' p.
Proof.
  intros W W' p L (T & N). split; [exact (tight_later _ _ _ L T)|].
  intros J. exact (N (proj1 (later_old _ _ _ L (proj1 T)) J)).
Qed.
Lemma readable_later : forall W W' p, later W W' -> readable W p -> readable W' p.
Proof.
  intros W W' p L (B & N). split; [pose proof (later_bound _ _ L); lia|].
  intros Wh J. exact (N Wh (proj1 (later_old _ _ _ L B) J)).
Qed.
Lemma ok_place_later : forall W W' g p, later W W' -> ok_place W g p -> ok_place W' g p.
Proof.
  intros W W' g p L (B & N). split; [pose proof (later_bound _ _ L); lia|].
  intros Wh J. exact (N Wh (proj1 (later_old _ _ _ L B) J)).
Qed.
Lemma free_ref : forall W p, free W p -> ok_ref W p.
Proof. intros W p (T & N). split; [exact T | intros _; exact N]. Qed.
Lemma ok_ref_readable : forall W p, ok_ref W p -> readable W p.
Proof. intros W p ((B & _) & N). split; [exact B | exact N]. Qed.
(* A place handed on to be read may be read under every grant. *)
Lemma readable_place : forall W g p, readable W p -> ok_place W g p.
Proof. intros W g p (B & N). split; [exact B|]. intros Wh J. destruct (N Wh J). Qed.
(* A part of a tight place may be kept, of a held cell too. *)
Lemma ok_ref_extend : forall W n p st, tight W p -> ok_ref W (extend n p st).
Proof.
  intros W n p st T. split; [exact T|]. unfold whole. cbn [extend path]. intros Wh.
  apply app_eq_nil in Wh. destruct Wh as [_ Wh]. discriminate Wh.
Qed.
(* A held cell is not lax, so every place of it is tight. *)
Lemma held_tight : forall W p, sound W -> In (root p) (held W) -> tight W p.
Proof. intros W p (H & _ & D) J. split; [exact (H _ J) | exact (D _ J)]. Qed.
(* A place with a step is no whole place, so it may be read under every grant
   once its cell is given out: a field, and an element a span is followed to. *)
Lemma inner_place : forall a v l st, ~ whole (Place a v (l ++ [st])).
Proof.
  intros a v l st Wh. unfold whole in Wh. cbn [path] in Wh.
  apply app_eq_nil in Wh. destruct Wh as [_ Wh]. discriminate Wh.
Qed.
Lemma inner_read : forall W g a v l st, a < bound W -> ok_place W g (Place a v (l ++ [st])).
Proof. intros W g a v l st B. split; [exact B|]. intros Wh. destruct (inner_place _ _ _ _ Wh). Qed.

(* A value and all the values inside it. *)
Fixpoint nodes (v : value) : list value :=
  v :: match v with
       | VObj _ fs => flat_map (fun x => nodes (snd x)) fs
       | VVec _ xs | VInit xs => flat_map nodes xs
       | VOpt _ (Some w) | VExp _ _ _ w | VUnexpected w | VAlt _ w | VUniq (Some w) => nodes w
       | VMap _ _ _ rs => flat_map (fun x => nodes (fst x) ++ nodes (snd x)) rs
       | _ => []
       end.
(* P holds of a value and of every value inside it. *)
Definition every (P : value -> Prop) (v : value) : Prop := forall x, In x (nodes v) -> P x.

Lemma nodes_self : forall v, In v (nodes v).
Proof. intros v. destruct v; left; reflexivity. Qed.
Lemma flat_nth : forall A B (h : A -> list B) xs i x, nth_error xs i = Some x -> incl (h x) (flat_map h xs).
Proof. intros A B h xs i x N q Q. apply in_flat_map. exists x. split; [exact (nth_error_In _ _ N) | exact Q]. Qed.
Lemma flat_list_set : forall A B (h : A -> list B) i x xs ys,
  list_set i x xs = Some ys -> incl (flat_map h ys) (h x ++ flat_map h xs).
Proof.
  intros A B h i x. induction i as [|i IH]; intros [|y xs] ys L; cbn [list_set] in L; try discriminate L.
  - injection L as <-. cbn [flat_map]. intros q. rewrite !in_app_iff. tauto.
  - destruct (list_set i x xs) as [zs|] eqn:Z; cbn [option_map] in L; [|discriminate L]. injection L as <-.
    cbn [flat_map]. intros q. specialize (IH _ _ Z q). rewrite !in_app_iff in *. tauto.
Qed.
Lemma list_set_length : forall A i (x : A) xs ys, list_set i x xs = Some ys -> List.length ys = List.length xs.
Proof.
  intros A i x. induction i as [|i IH]; intros [|y xs] ys L; cbn [list_set] in L; try discriminate L.
  - injection L as <-. reflexivity.
  - destruct (list_set i x xs) as [zs|] eqn:Z; cbn [option_map] in L; [|discriminate L]. injection L as <-.
    cbn [List.length]. f_equal. exact (IH _ _ Z).
Qed.
Lemma nodes_field_get : forall f fs w, field_get f fs = Some w ->
  incl (nodes w) (flat_map (fun x => nodes (snd x)) fs).
Proof.
  intros f fs w. induction fs as [|[g v] fs IH]; cbn [field_get]; [discriminate|].
  intros G q Q. cbn [flat_map snd]. apply in_app_iff. destruct (Pos.eqb f g).
  - injection G as <-. left. exact Q.
  - right. exact (IH G q Q).
Qed.
Lemma nodes_field_set : forall f w fs gs, field_set f w fs = Some gs ->
  incl (flat_map (fun x => nodes (snd x)) gs) (nodes w ++ flat_map (fun x => nodes (snd x)) fs).
Proof.
  intros f w fs. induction fs as [|[g v] fs IH]; intros gs; cbn [field_set]; [discriminate|].
  destruct (Pos.eqb f g).
  - intros G. injection G as <-. cbn [flat_map snd]. intros q. rewrite !in_app_iff. tauto.
  - destruct (field_set f w fs) as [hs|]; cbn [option_map]; [|discriminate]. intros G. injection G as <-.
    cbn [flat_map snd]. intros q. specialize (IH _ eq_refl q). rewrite !in_app_iff in *. tauto.
Qed.

(* A value inside a part is inside the whole, or is the pair an entry of a map
   is taken out as. *)
Lemma nodes_step_get : forall st v w, step_get st v = Some w ->
  forall x, In x (nodes w) -> In x (nodes v) \/ exists a b, x = VPair a b.
Proof.
  intros st v w G x X. destruct st as [f|i|i| | | |i|];
    destruct v as [k z|e z|s|c fs|t xs|t o|t e ok u|u|j u|o|o|ord kt vt rows|q|q|q fi co|q j|c|xs| | |k];
    cbn [step_get] in G; try discriminate G.
  - left. right. exact (nodes_field_get _ _ _ G x X).
  - destruct (Nat.eqb i j); [|discriminate G]. injection G as <-. left. right. exact X.
  - left. right. exact (flat_nth _ _ nodes _ _ _ G x X).
  - destruct o as [u|]; [|discriminate G]. injection G as <-. left. right. exact X.
  - destruct ok; [|discriminate G]. injection G as <-. left. right. exact X.
  - destruct ok; [discriminate G|]. injection G as <-. left. right. exact X.
  - destruct o as [u|]; [|discriminate G]. injection G as <-. left. right. exact X.
  - destruct (nth_error rows i) as [r|] eqn:N; cbn [option_map] in G; [|discriminate G]. injection G as <-.
    change (In x (VPair (fst r) (snd r) :: (nodes (fst r) ++ nodes (snd r) ++ []))) in X.
    destruct X as [<-|X]; [right; exists (fst r), (snd r); reflexivity|].
    left. right. rewrite app_nil_r in X.
    exact (flat_nth _ _ (fun y => nodes (fst y) ++ nodes (snd y)) _ _ _ N x X).
Qed.

(* A whole with a part replaced is like the old whole: no place itself, and a
   sequence only of the type and the length of the old one. *)
Definition alike (v u : value) : Prop :=
  match u with
  | VVec t ys => exists xs, v = VVec t xs /\ List.length ys = List.length xs
  | VPtr _ | VRef _ | VIter _ _ | VSpan _ _ _ => False
  | _ => True
  end.

Lemma incl_step : forall (u v : value) (us ws vs : list value),
  incl us (ws ++ vs) -> incl (u :: us) (u :: ws ++ v :: vs).
Proof.
  intros u v us ws vs H q [<-|Q]; [left; reflexivity|]. right. apply H in Q. apply in_app_iff in Q.
  apply in_app_iff. destruct Q as [Q|Q]; [left; exact Q | right; right; exact Q].
Qed.
Lemma incl_one : forall (u v : value) (ws vs : list value), incl (u :: ws) (u :: ws ++ v :: vs).
Proof. intros u v ws vs q [<-|Q]; [left; reflexivity | right; apply in_or_app; left; exact Q]. Qed.

(* And a value inside it is the new whole, or inside the new part or the old whole. *)
Lemma step_set_nodes : forall st w v u, step_set st w v = Some u ->
  alike v u /\ incl (nodes u) (u :: nodes w ++ nodes v).
Proof.
  intros st w v u G. destruct st as [f|i|i| | | |i|];
    destruct v as [k z|e z|s|c fs|t xs|t o|t e ok x|x|j x|o|o|ord kt vt rows|q|q|q fi co|q j|c|xs| | |k];
    cbn [step_set] in G; try discriminate G.
  - destruct (field_set f w fs) as [gs|] eqn:F; cbn [option_map] in G; [|discriminate G]. injection G as <-.
    split; [exact I|]. exact (incl_step (VObj c gs) (VObj c fs) _ _ _ (nodes_field_set _ _ _ _ F)).
  - destruct (Nat.eqb i j); [|discriminate G]. injection G as <-.
    split; [exact I|]. exact (incl_one (VAlt j w) (VAlt j x) (nodes w) (nodes x)).
  - destruct (list_set i w xs) as [ys|] eqn:L; cbn [option_map] in G; [|discriminate G]. injection G as <-.
    split; [exists xs; split; [reflexivity | exact (list_set_length _ _ _ _ _ L)]|].
    exact (incl_step (VVec t ys) (VVec t xs) _ _ _ (flat_list_set _ _ nodes _ _ _ _ L)).
  - destruct o as [x|]; [|discriminate G]. injection G as <-.
    split; [exact I|]. exact (incl_one (VOpt t (Some w)) (VOpt t (Some x)) (nodes w) (nodes x)).
  - destruct ok; [|discriminate G]. injection G as <-.
    split; [exact I|]. exact (incl_one (VExp t e true w) (VExp t e true x) (nodes w) (nodes x)).
  - destruct ok; [discriminate G|]. injection G as <-.
    split; [exact I|]. exact (incl_one (VExp t e false w) (VExp t e false x) (nodes w) (nodes x)).
  - destruct o as [x|]; [|discriminate G]. injection G as <-.
    split; [exact I|]. exact (incl_one (VUniq (Some w)) (VUniq (Some x)) (nodes w) (nodes x)).
  - destruct w as [k z|e z|s|c fs|t xs|t o|t e ok x|x|j x|o|o|ord' kt' vt' rows'|q|q|q fi co|q j|c|xs| | |k];
      try discriminate G.
    destruct fs as [|[x1 a] [|[y1 b] [|z fs]]]; try discriminate G.
    destruct (list_set i (a, b) rows) as [ys|] eqn:L; cbn [option_map] in G; [|discriminate G]. injection G as <-.
    split; [exact I|]. set (h := fun y : value * value => nodes (fst y) ++ nodes (snd y)).
    apply (incl_step (VMap ord kt vt ys) (VMap ord kt vt rows) (flat_map h ys)
             (nodes (VObj c [(x1, a); (y1, b)])) (flat_map h rows)).
    intros q Q. apply (flat_list_set _ _ h _ _ _ _ L) in Q. apply in_app_iff in Q. apply in_app_iff.
    destruct Q as [Q|Q]; [left | right; exact Q]. right.
    change (In q (nodes a ++ nodes b ++ [])). rewrite app_nil_r. exact Q.
Qed.

Section Every.
Variable P : value -> Prop.
(* P holds of every pair, and of a whole with a part replaced where it held of
   the old whole. *)
Hypothesis of_pair : forall a b, P (VPair a b).
Hypothesis of_set : forall st w v u, step_set st w v = Some u -> P v -> P u.

(* Then it holds inside a part of a value where it held inside the value, and
   inside a value with a part replaced where it held inside both. *)
Lemma every_step_get : forall st v w, step_get st v = Some w -> every P v -> every P w.
Proof.
  intros st v w G V x X. destruct (nodes_step_get _ _ _ G x X) as [J|(a & b & ->)]; [exact (V _ J) | apply of_pair].
Qed.
Lemma every_step_set : forall st w v u, step_set st w v = Some u -> every P w -> every P v -> every P u.
Proof.
  intros st w v u G Hw Hv x X. apply (proj2 (step_set_nodes _ _ _ _ G)) in X. destruct X as [<-|X].
  - exact (of_set _ _ _ _ G (Hv _ (nodes_self v))).
  - apply in_app_iff in X. destruct X as [X|X]; [exact (Hw _ X) | exact (Hv _ X)].
Qed.
Lemma every_path_get : forall p v w, path_get p v = Some w -> every P v -> every P w.
Proof.
  induction p as [|st p IH]; intros v w G V; cbn [path_get] in G.
  - injection G as <-. exact V.
  - destruct (step_get st v) as [u|] eqn:S1; [|discriminate G]. exact (IH _ _ G (every_step_get _ _ _ S1 V)).
Qed.
Lemma every_path_set : forall p w v u, path_set p w v = Some u -> every P w -> every P v -> every P u.
Proof.
  induction p as [|st p IH]; intros w v u G Hw Hv; cbn [path_set] in G.
  - injection G as <-. exact Hw.
  - destruct (step_get st v) as [x|] eqn:S1; [|discriminate G].
    destruct (path_set p w x) as [y|] eqn:S2; [|discriminate G].
    exact (every_step_set _ _ _ _ G (IH _ _ _ S2 Hw (every_step_get _ _ _ S1 Hv)) Hv).
Qed.
End Every.

Lemma every_impl : forall (P Q : value -> Prop) v, (forall x, P x -> Q x) -> every P v -> every Q v.
Proof. intros P Q v H V x X. exact (H _ (V _ X)). Qed.
(* Of a value with nothing inside, and of a sequence. *)
Lemma every_leaf : forall (P : value -> Prop) v, nodes v = [v] -> P v -> every P v.
Proof. intros P v N H x X. rewrite N in X. destruct X as [<-|[]]. exact H. Qed.
Lemma every_vec : forall (P : value -> Prop) t xs, P (VVec t xs) -> Forall (every P) xs -> every P (VVec t xs).
Proof.
  intros P t xs H F x X. change (In x (VVec t xs :: flat_map nodes xs)) in X. destruct X as [<-|X]; [exact H|].
  apply in_flat_map in X. destruct X as (y & Y & X). rewrite Forall_forall in F. exact (F _ Y _ X).
Qed.
(* And of an object, by its fields. *)
Lemma every_obj : forall (P : value -> Prop) c fs,
  P (VObj c fs) -> Forall (fun x => every P (snd x)) fs -> every P (VObj c fs).
Proof.
  intros P c fs H F x X. change (In x (VObj c fs :: flat_map (fun y => nodes (snd y)) fs)) in X.
  destruct X as [<-|X]; [exact H|].
  apply in_flat_map in X. destruct X as (y & Y & X). rewrite Forall_forall in F. exact (F _ Y _ X).
Qed.

(* What a value says of the place it keeps itself. A pointer, a reference
   member and an iterator keep a tight place that is not the whole of a held
   cell. The base of a span is tight and may be the whole of a held cell: it
   is only followed to an element, by a part of it, and the machine makes no
   iterator of a span. *)
Definition refs (W : world) (x : value) : Prop :=
  match x with
  | VPtr (Some p) | VRef p | VIter p _ => ok_ref W p
  | VSpan p _ _ => tight W p
  | _ => True
  end.
(* The same of a value that a cell keeps unless it is lax. A pointer, a
   reference member and an iterator keep a place of no held cell: such a place
   may be written through. The base of a span is tight and no more, as refs
   has it: a span is read through, and a write through an element of it is
   judged where it is made, by the cell of the element. *)
Definition frees (W : world) (x : value) : Prop :=
  match x with
  | VPtr (Some p) | VRef p | VIter p _ => free W p
  | VSpan p _ _ => tight W p
  | _ => True
  end.
(* So frees asks nothing of a span that refs does not. *)
Lemma span_frees : forall W p f c, refs W (VSpan p f c) -> frees W (VSpan p f c).
Proof. intros W p f c. cbn [refs frees]. tauto. Qed.
(* A value all of whose places may be kept, and one that is apart from the
   held cells but for the bases of its spans. *)
Definition kept (W : world) (v : value) : Prop := every (refs W) v.
Definition apart (W : world) (v : value) : Prop := every (frees W) v.
(* What apart says of a span itself: the clause of frees, and nothing more. *)
Lemma apart_span_tight : forall W p f c, apart W (VSpan p f c) -> tight W p.
Proof. intros W p f c A. exact (A _ (nodes_self _)). Qed.

Lemma refs_later : forall W W' x, later W W' -> refs W x -> refs W' x.
Proof.
  intros W W' x L.
  destruct x as [k z|e z|s|c fs|t xs|t o|t e ok u|u|j u|o|o|ord kt vt rows|[q|]|q|q fi co|q j|c|xs| | |k];
    first [exact (fun r => r) | exact (ok_ref_later _ _ _ L) | exact (tight_later _ _ _ L)].
Qed.
Lemma frees_later : forall W W' x, later W W' -> frees W x -> frees W' x.
Proof.
  intros W W' x L.
  destruct x as [k z|e z|s|c fs|t xs|t o|t e ok u|u|j u|o|o|ord kt vt rows|[q|]|q|q fi co|q j|c|xs| | |k];
    first [exact (fun r => r) | exact (free_later _ _ _ L) | exact (tight_later _ _ _ L)].
Qed.
Lemma refs_set : forall W st w v u, step_set st w v = Some u -> refs W v -> refs W u.
Proof.
  intros W st w v u G _. pose proof (proj1 (step_set_nodes _ _ _ _ G)) as A.
  destruct u; first [exact I | exact (match A with end)].
Qed.
Lemma frees_set : forall W st w v u, step_set st w v = Some u -> frees W v -> frees W u.
Proof.
  intros W st w v u G _. pose proof (proj1 (step_set_nodes _ _ _ _ G)) as A.
  destruct u; first [exact I | exact (match A with end)].
Qed.

Lemma kept_later : forall W W' v, later W W' -> kept W v -> kept W' v.
Proof. intros W W' v L. exact (every_impl (refs W) (refs W') v (fun x => refs_later W W' x L)). Qed.
Lemma apart_later : forall W W' v, later W W' -> apart W v -> apart W' v.
Proof. intros W W' v L. exact (every_impl (frees W) (frees W') v (fun x => frees_later W W' x L)). Qed.
Lemma kept_get : forall W p v w, path_get p v = Some w -> kept W v -> kept W w.
Proof. intros W. exact (every_path_get (refs W) (fun _ _ => I)). Qed.
Lemma kept_set : forall W p w v u, path_set p w v = Some u -> kept W w -> kept W v -> kept W u.
Proof. intros W. exact (every_path_set (refs W) (fun _ _ => I) (refs_set W)). Qed.
Lemma apart_get : forall W p v w, path_get p v = Some w -> apart W v -> apart W w.
Proof. intros W. exact (every_path_get (frees W) (fun _ _ => I)). Qed.
Lemma apart_set : forall W p w v u, path_set p w v = Some u -> apart W w -> apart W v -> apart W u.
Proof. intros W. exact (every_path_set (frees W) (fun _ _ => I) (frees_set W)). Qed.

(* Every sequence inside a value has a length its type allows. A predicate of
   this kind meets what the section below asks of good. *)
Definition fitting (ok : rty -> nat -> Prop) (x : value) : Prop :=
  match x with VVec t xs => ok t (List.length xs) | _ => True end.
Definition sized (ok : rty -> nat -> Prop) (v : value) : Prop := every (fitting ok) v.

Lemma fitting_set : forall ok st w v u, step_set st w v = Some u -> fitting ok v -> fitting ok u.
Proof.
  intros ok st w v u G V. pose proof (proj1 (step_set_nodes _ _ _ _ G)) as A. destruct u; try exact I.
  destruct A as (zs & -> & El). cbn [fitting] in V |- *. rewrite El. exact V.
Qed.
Lemma sized_step_get : forall ok st v w, sized ok v -> step_get st v = Some w -> sized ok w.
Proof. intros ok st v w V G. exact (every_step_get (fitting ok) (fun _ _ => I) _ _ _ G V). Qed.
Lemma sized_step_set : forall ok st w v u, sized ok w -> sized ok v -> step_set st w v = Some u -> sized ok u.
Proof. intros ok st w v u Hw Hv G. exact (every_step_set (fitting ok) (fitting_set ok) _ _ _ _ G Hw Hv). Qed.

Lemma lookup_in : forall a M c, lookup a M = Some c -> In (a, c) M.
Proof.
  intros a M c. induction M as [|[b d] M IH]; cbn [lookup]; [discriminate|].
  destruct (Nat.eqb_spec a b) as [->|_]; intros L; [injection L as <-; left; reflexivity | right; exact (IH L)].
Qed.
Lemma lookup_update : forall a b c M d, lookup a (update b c M) = Some d -> exists d', lookup a M = Some d'.
Proof.
  intros a b c M d. induction M as [|[x y] M IH]; cbn [update lookup]; [discriminate|].
  destruct (Nat.eqb b x); cbn [lookup]; destruct (Nat.eqb a x); eauto.
Qed.
Lemma below_born : forall s v, NativeCxxLogic.below (next s) (memory s) ->
  NativeCxxLogic.below (next (born v s)) (memory (born v s)).
Proof.
  intros s v B. cbn [born memory next].
  apply NativeCxxLogic.below_cons; [exact (NativeCxxLogic.below_later _ _ _ B (Nat.le_succ_diag_r _)) | lia].
Qed.

(* How an argument or a result is used: passed on to the class only; read,
   for values that may keep places into held cells; read, for strict values;
   or written through and moved from. *)
Inductive mode := Whole | Shared | Strict | Owned.

Section Opaque.
Variable E : platform.
(* The body of a function and of a lambda, on arguments. *)
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
(* The constructors and the members of the class. A constructor is no member:
   the rule for a member call asks for one that begins nothing. *)
Variables begins member : positive -> bool.
(* takes i n: the mode of the argument n of the function i. gives i: the mode
   of its result. *)
Variable takes : positive -> nat -> mode.
Variable gives : positive -> mode.
(* admits i args: what else a call of i on args has to meet. *)
Variable admits : positive -> list rv -> Prop.
(* A lambda whose text and captures are ok in a world, and stay so, with the
   modes of its arguments and of its result. *)
Variable fine : world -> lambda -> Prop.
Variable accepts : lambda -> nat -> mode.
Variable yields : lambda -> mode.
(* What holds of every value a cell keeps: it is kept by taking a part of a
   value and by replacing one. *)
Variable good : value -> Prop.
Hypothesis fine_later : forall W W' f, later W W' -> fine W f -> fine W' f.
Hypothesis good_get : forall st v w, good v -> step_get st v = Some w -> good w.
Hypothesis good_set : forall st w v u, good w -> good v -> step_set st w v = Some u -> good u.

Lemma good_path_get : forall p v w, good v -> path_get p v = Some w -> good w.
Proof.
  induction p as [|st p IH]; intros v w V G; cbn [path_get] in G.
  - injection G as <-. exact V.
  - destruct (step_get st v) as [u|] eqn:S1; [|discriminate G]. exact (IH _ _ (good_get _ _ _ V S1) G).
Qed.
Lemma good_path_set : forall p w v u, good w -> good v -> path_set p w v = Some u -> good u.
Proof.
  induction p as [|st p IH]; intros w v u Hw Hv G; cbn [path_set] in G.
  - injection G as <-. exact Hw.
  - destruct (step_get st v) as [x|] eqn:S1; [|discriminate G].
    destruct (path_set p w x) as [y|] eqn:S2; [|discriminate G].
    exact (good_set _ _ _ _ (IH _ _ _ Hw (good_get _ _ _ Hv S1) S2) Hv G).
Qed.

(* A value that may be read, and one that may be written through as well. *)
Definition ok_val (W : world) (v : value) : Prop := kept W v /\ good v.
Definition strict_val (W : world) (v : value) : Prop := ok_val W v /\ apart W v.
(* What the cell a may keep: a strict value, or an ok one if the cell is lax. *)
Definition fits (W : world) (a : nat) (v : value) : Prop := ok_val W v /\ (In a (lax W) \/ apart W v).

Lemma ok_val_later : forall W W' v, later W W' -> ok_val W v -> ok_val W' v.
Proof. intros W W' v L (K & G). split; [exact (kept_later _ _ _ L K) | exact G]. Qed.
Lemma strict_val_later : forall W W' v, later W W' -> strict_val W v -> strict_val W' v.
Proof. intros W W' v L (V & A). split; [exact (ok_val_later _ _ _ L V) | exact (apart_later _ _ _ L A)]. Qed.
Lemma fits_later : forall W W' a v, later W W' -> fits W a v -> fits W' a v.
Proof.
  intros W W' a v L (V & D). split; [exact (ok_val_later _ _ _ L V)|].
  destruct D as [D|D]; [left; exact (later_lax _ _ _ L D) | right; exact (apart_later _ _ _ L D)].
Qed.
Lemma strict_fits : forall W a v, strict_val W v -> fits W a v.
Proof. intros W a v (V & A). split; [exact V | right; exact A]. Qed.
Lemma lax_fits : forall W a v, In a (lax W) -> ok_val W v -> fits W a v.
Proof. intros W a v X V. split; [exact V | left; exact X]. Qed.
(* A cell that is not lax keeps a strict value, a held cell among them. *)
Lemma fits_strict : forall W a v, ~ In a (lax W) -> fits W a v -> strict_val W v.
Proof. intros W a v N (V & [X|X]); [destruct (N X) | exact (conj V X)]. Qed.
Lemma held_strict : forall W a v, sound W -> In a (held W) -> fits W a v -> strict_val W v.
Proof. intros W a v (_ & _ & D) H. exact (fits_strict _ _ _ (D _ H)). Qed.
(* What is read through a tight place is strict, in every later world. *)
Lemma tight_reads : forall W W' p v, later W W' -> tight W p -> fits W' (root p) v -> strict_val W' v.
Proof. intros W W' p v L T. exact (fits_strict _ _ _ (proj2 (tight_later _ _ _ L T))). Qed.
(* So is what is read through an element of a span that an ok value keeps,
   whatever cell the base is of: the base is tight. *)
Lemma span_reads : forall W W' p f c x,
  later W W' -> ok_val W (VSpan p f c) -> fits W' (root p) x -> strict_val W' x.
Proof.
  intros W W' p f c x L (K & _). pose proof (K _ (nodes_self _)) as T. cbn [refs] in T.
  exact (tight_reads _ _ _ _ L T).
Qed.
(* A span that is ok is strict, over a held cell too: its base is the one
   place it keeps. *)
Lemma span_strict : forall W p f c, ok_val W (VSpan p f c) -> strict_val W (VSpan p f c).
Proof.
  intros W p f c V. split; [exact V|]. apply every_leaf; [reflexivity|].
  exact (span_frees _ _ _ _ (proj1 V _ (nodes_self _))).
Qed.
Lemma fits_get : forall W a p v w, path_get p v = Some w -> fits W a v -> fits W a w.
Proof.
  intros W a p v w G ((K & Gd) & D). split; [split; [exact (kept_get _ _ _ _ G K) | exact (good_path_get _ _ _ Gd G)]|].
  destruct D as [D|D]; [left; exact D | right; exact (apart_get _ _ _ _ G D)].
Qed.
Lemma fits_set : forall W a p w v u, path_set p w v = Some u -> fits W a w -> fits W a v -> fits W a u.
Proof.
  intros W a p w v u G ((Kw & Gw) & Dw) ((Kv & Gv) & Dv).
  split; [split; [exact (kept_set _ _ _ _ _ G Kw Kv) | exact (good_path_set _ _ _ _ Gw Gv G)]|].
  destruct Dw as [Dw|Dw]; [left; exact Dw|]. destruct Dv as [Dv|Dv]; [left; exact Dv|].
  right. exact (apart_set _ _ _ _ _ G Dw Dv).
Qed.

(* The result of an expression in a mode. Whole: the whole place of a held
   cell. Shared: an ok value, or a place to read ok values through. Strict: a
   strict value, or a tight place to read strict values through. Owned: a
   strict value, or a place that may be written through. A place is moved from
   only where it may be written. *)
Definition ok_at (W : world) (m : mode) (r : rv) : Prop :=
  match m, r with
  | Whole, RLoc p => whole p /\ root p < bound W /\ In (root p) (held W)
  | Shared, RVal v => ok_val W v
  | Shared, RLoc p => readable W p
  | Strict, RVal v | Owned, RVal v => strict_val W v
  | Strict, RLoc p => ok_ref W p
  | Strict, RMove p | Owned, RLoc p | Owned, RMove p => free W p
  | _, _ => False
  end.
(* The arguments of a call from the position n on, in the modes t gives them. *)
Fixpoint ok_args (W : world) (t : nat -> mode) (n : nat) (rs : list rv) : Prop :=
  match rs with [] => True | r :: rs => ok_at W (t n) r /\ ok_args W t (S n) rs end.
(* The object of a call of the member i: the whole place of a cell that is not
   lax, which the member is granted, or what the mode of the member's object
   allows that is no whole place. *)
Definition ok_object (W : world) (i : positive) (r : rv) : Prop :=
  (exists p, r = RLoc p /\ whole p /\ tight W p) \/ (cell_of r = None /\ ok_at W (takes i 0) r).

Lemma ok_at_later : forall W W' m r, later W W' -> ok_at W m r -> ok_at W' m r.
Proof.
  intros W W' m r L. destruct m, r as [v|p|p]; cbn [ok_at];
    first [exact (fun x => x) | exact (ok_val_later _ _ _ L) | exact (readable_later _ _ _ L)
          | exact (strict_val_later _ _ _ L) | exact (ok_ref_later _ _ _ L) | exact (free_later _ _ _ L) | idtac].
  intros (Wh & B & H). split; [exact Wh|].
  split; [pose proof (later_bound _ _ L); lia | exact (later_held _ _ _ L H)].
Qed.
Lemma ok_args_later : forall W W' t rs n, later W W' -> ok_args W t n rs -> ok_args W' t n rs.
Proof.
  intros W W' t rs. induction rs as [|r rs IH]; intros n L; cbn [ok_args]; [exact (fun x => x)|].
  intros (A & R). split; [exact (ok_at_later _ _ _ _ L A) | exact (IH _ L R)].
Qed.
Lemma ok_object_later : forall W W' i r, later W W' -> ok_object W i r -> ok_object W' i r.
Proof.
  intros W W' i r L [(p & -> & Wh & T)|(Rc & A)]; [|right; split; [exact Rc | exact (ok_at_later _ _ _ _ L A)]].
  left. exists p. split; [reflexivity|]. split; [exact Wh | exact (tight_later _ _ _ L T)].
Qed.

(* A way to leave a loop carries what a return statement returns. *)
Definition ok_ctl (W : world) (m : mode) (c : control) : Prop :=
  match c with CReturn r => ok_at W m r | _ => True end.
Definition ok_leaving (W : world) (m : mode) (leaving : option control) : Prop :=
  match leaving with Some c => ok_ctl W m c | None => True end.
Lemma ok_ctl_later : forall W W' m c, later W W' -> ok_ctl W m c -> ok_ctl W' m c.
Proof. intros W W' m [| | |r] L; cbn [ok_ctl]; [exact (fun x => x) ..|exact (ok_at_later _ _ _ _ L)]. Qed.
Lemma ok_leaving_later : forall W W' m l, later W W' -> ok_leaving W m l -> ok_leaving W' m l.
Proof. intros W W' m [c|] L; cbn [ok_leaving]; [exact (ok_ctl_later _ _ _ _ L) | exact (fun x => x)]. Qed.

(* Every cell of a store keeps what it may. *)
Definition ok_cells (W : world) (M : list (nat * cell)) : Prop :=
  Forall (fun x => fits W (fst x) (contents (snd x))) M.
(* A store at W: its next address is the bound, no cell lies at or above it,
   and the cells are ok. *)
Definition ok_store (W : world) (s : state) : Prop :=
  next s = bound W /\ NativeCxxLogic.below (next s) (memory s) /\ ok_cells W (memory s).

Lemma ok_cells_later : forall W W' M, later W W' -> ok_cells W M -> ok_cells W' M.
Proof. intros W W' M L. unfold ok_cells. apply Forall_impl. intros x. exact (fits_later _ _ _ _ L). Qed.
Lemma ok_cells_lookup : forall W M a c, ok_cells W M -> lookup a M = Some c -> fits W a (contents c).
Proof.
  intros W M a c C L. apply lookup_in in L. unfold ok_cells in C. rewrite Forall_forall in C. exact (C _ L).
Qed.
Lemma ok_cells_update : forall W a c M, ok_cells W M -> fits W a (contents c) -> ok_cells W (update a c M).
Proof.
  intros W a c M C V. induction M as [|[b d] M IH]; cbn [update]; [constructor|].
  inversion_clear C as [|? ? D C']. destruct (Nat.eqb_spec a b) as [<-|_].
  - constructor; [exact V | exact C'].
  - constructor; [exact D | exact (IH C')].
Qed.

Lemma ok_store_fetch : forall W s p v, ok_store W s -> fetch (memory s) p = Some v -> fits W (root p) v.
Proof.
  intros W s p v (_ & _ & C) F. unfold fetch in F.
  destruct (lookup (root p) (memory s)) as [c|] eqn:L; [|discriminate F]. destruct (current p c); [|discriminate F].
  exact (fits_get _ _ _ _ _ F (ok_cells_lookup _ _ _ _ C L)).
Qed.
Lemma ok_store_lookup : forall W s a c, ok_store W s -> lookup a (memory s) = Some c -> a < bound W.
Proof. intros W s a c (N & B & _) L. rewrite <- N. exact (B _ _ L). Qed.
Lemma ok_store_assign : forall W s b p v M, ok_store W s -> fits W (root p) v ->
  assign b (memory s) p v = Some M -> ok_store W (State M (next s)).
Proof.
  intros W s b p v M (N & B & C) V A. unfold assign in A.
  destruct (lookup (root p) (memory s)) as [c|] eqn:L; [|discriminate A]. destruct (current p c); [|discriminate A].
  destruct (path_set (path p) v (contents c)) as [u|] eqn:P; [|discriminate A]. injection A as <-.
  split; [exact N|]. split; cbn [memory next].
  - intros a d U. destruct (lookup_update _ _ _ _ _ U) as [d' U']. exact (B _ _ U').
  - apply ok_cells_update; [exact C|]. cbn [contents].
    exact (fits_set _ _ _ _ _ _ P V (ok_cells_lookup _ _ _ _ C L)).
Qed.
Lemma ok_store_tick : forall W s, sound W -> ok_store W s -> ok_store (grow W) (tick s).
Proof.
  intros W s Sd (N & B & C). split; [cbn; f_equal; exact N|]. split; cbn [tick memory next].
  - exact (NativeCxxLogic.below_later _ _ _ B (Nat.le_succ_diag_r _)).
  - exact (ok_cells_later _ _ _ (later_grow _ Sd) C).
Qed.
Lemma ok_store_born : forall W s v, sound W -> ok_store W s -> strict_val W v -> ok_store (grow W) (born v s).
Proof.
  intros W s v Sd (N & B & C) V. split; [cbn; f_equal; exact N|]. split; [exact (below_born _ _ B)|].
  cbn [born memory]. constructor; [|exact (ok_cells_later _ _ _ (later_grow _ Sd) C)].
  exact (fits_later _ _ _ _ (later_grow _ Sd) (strict_fits _ _ _ V)).
Qed.
Lemma ok_store_born_lax : forall W s v, sound W -> ok_store W s -> ok_val W v -> ok_store (loose W) (born v s).
Proof.
  intros W s v Sd (N & B & C) V. split; [cbn; f_equal; exact N|]. split; [exact (below_born _ _ B)|].
  cbn [born memory]. constructor; [|exact (ok_cells_later _ _ _ (later_loose _ Sd) C)].
  apply lax_fits; [left; symmetry; exact N | exact (ok_val_later _ _ _ (later_loose _ Sd) V)].
Qed.
Lemma ok_store_release : forall W s a t, ok_store W s -> release a s = Some t -> ok_store W t.
Proof.
  intros W [M n] a t (N & B & C). unfold release. cbn [memory next] in *.
  destruct M as [|[b d] M]; [intros R; discriminate R|]. destruct (Nat.eqb a b); [|intros R; discriminate R].
  intros R. injection R as <-. split; [exact N|]. split; cbn [memory next].
  - intros x c L. destruct (Nat.eqb_spec x b) as [->|Nb].
    + apply (B b d). cbn [lookup]. rewrite Nat.eqb_refl. reflexivity.
    + apply (B x c). cbn [lookup]. destruct (Nat.eqb_spec x b); [contradiction | exact L].
  - exact (Forall_inv_tail C).
Qed.

(* The text of a command keeps to the rule in W under the grant g, in a
   function whose result has the mode m. What follows an operation is ok in
   every later world, on what the machine may give it there. No rule lets a
   constructor be invoked but the third for Begin, and none lets a frame of a
   caller be entered. *)
Inductive ok_cmd (W : world) (g : option nat) (m : mode) : command -> Prop :=
(* What is read out of a cell is what the cell may keep. *)
| OkLoad p k : ok_place W g p ->
    (forall W' v, later W W' -> fits W' (root p) v -> ok_cmd W' g m (k v)) -> ok_cmd W g m (Load p k)
| OkPeek p k : ok_place W g p ->
    (forall W' v, later W W' -> fits W' (root p) v -> ok_cmd W' g m (k v)) -> ok_cmd W g m (Peek p k)
(* A held cell is written, whole or inside, under its grant only. *)
| OkWrite b p v k : root p < bound W -> (In (root p) (held W) -> g = Some (root p)) -> fits W (root p) v ->
    (forall W', later W W' -> ok_cmd W' g m k) -> ok_cmd W g m (Write b p v k)
(* A part of any place, and any place anchored: the machine takes the step
   only where the cell exists, so what follows may rely on that. *)
| OkPart p st k :
    (forall W' n, later W W' -> root p < bound W' -> ok_cmd W' g m (k (extend n p st))) -> ok_cmd W g m (Part p st k)
| OkAnchor p k :
    (forall W' n, later W W' -> root p < bound W' -> ok_cmd W' g m (k (Place (root p) (Some n) (path p)))) ->
    ok_cmd W g m (Anchor p k)
| OkAcquire ds k : (forall W', later W W' -> ok_cmd W' g m k) -> ok_cmd W g m (Acquire ds k)
| OkIssue k : (forall W' n, later W W' -> ok_cmd W' g m (k n)) -> ok_cmd W g m (Issue k)
| OkChoose k : (forall W' n, later W W' -> ok_cmd W' g m (k n)) -> ok_cmd W g m (Choose k)
| OkArrange k : (forall W' n, later W W' -> ok_cmd W' g m (k n)) -> ok_cmd W g m (Arrange k)
| OkRemember k : (forall W' M, later W W' -> ok_cmd W' g m (k M)) -> ok_cmd W g m (Remember k)
| OkUnchanged M k : (forall W', later W W' -> ok_cmd W' g m k) -> ok_cmd W g m (Unchanged M k)
(* An object that is none of the class, in a cell that is not lax. *)
| OkBegin v k : strict_val W v ->
    (forall W', later W W' -> ok_cmd (grow W') g m (k (at_cell (bound W')))) -> ok_cmd W g m (Begin v k)
(* The same in a lax cell. *)
| OkBeginLax v k : ok_val W v ->
    (forall W', later W W' -> ok_cmd (loose W') g m (k (at_cell (bound W')))) -> ok_cmd W g m (Begin v k)
(* An object of the class: its constructor is invoked on the new place at
   once, and what follows the constructor finds the cell held. *)
| OkConstruct v c k k' : strict_val W v -> begins c = true -> (forall p, k p = Invoke c [RLoc p] (k' p)) ->
    (forall p, admits c [RLoc p]) ->
    (forall W' X r, later W W' -> later (built W') X -> ok_at X (gives c) r ->
       ok_cmd X g m (k' (at_cell (bound W')) r)) ->
    ok_cmd W g m (Begin v k)
| OkEnter f k : ok_frame W g m f -> (forall W', later W W' -> ok_cmd W' g m k) -> ok_cmd W g m (Enter f k)
| OkLeave k : (forall W', later W W' -> ok_cmd W' g m k) -> ok_cmd W g m (Leave k)
| OkCleaned : ok_cmd W g m Cleaned
| OkLoop turn k : (forall W', later W W' -> ok_cmd W' g m turn) ->
    (forall W' c, later W W' -> ok_ctl W' m c -> ok_cmd W' g m (k c)) -> ok_cmd W g m (Loop turn k)
| OkTurn leaving : ok_leaving W m leaving -> ok_cmd W g m (Turn leaving)
(* A function that is none of the class. *)
| OkInvoke i args k : begins i = false -> member i = false -> admits i args -> ok_args W (takes i) 0 args ->
    (forall W' r, later W W' -> ok_at W' (gives i) r -> ok_cmd W' g m (k r)) -> ok_cmd W g m (Invoke i args k)
(* A member of the class, on its object. *)
| OkMember i r rest k : begins i = false -> member i = true -> admits i (r :: rest) -> ok_object W i r ->
    ok_args W (takes i) 1 rest ->
    (forall W' x, later W W' -> ok_at W' (gives i) x -> ok_cmd W' g m (k x)) -> ok_cmd W g m (Invoke i (r :: rest) k)
| OkApply f args k : fine W f -> ok_args W (accepts f) 0 args ->
    (forall W' r, later W W' -> ok_at W' (yields f) r -> ok_cmd W' g m (k r)) -> ok_cmd W g m (Apply f args k)
| OkReturn r : ok_at W m r -> ok_cmd W g m (Return r)
| OkRaise e : ok_cmd W g m (Raise e)
| OkStuck op : ok_cmd W g m (Stuck op)
(* A frame a function enters for itself holds ok commands. *)
with ok_frame (W : world) (g : option nat) (m : mode) : frame -> Prop :=
| OkAutomatic a : ok_frame W g m (Automatic a)
| OkHandler h : (forall W' e c, later W W' -> h e = Some c -> ok_cmd W' g m c) -> ok_frame W g m (Handler h)
| OkNoexcept : ok_frame W g m Noexcept
| OkDestructor last : (forall W', later W W' -> ok_cmd W' g m last) -> ok_frame W g m (Destructor last)
| OkUnwinding e : ok_frame W g m (Unwinding e)
| OkTurns turn k : (forall W', later W W' -> ok_cmd W' g m turn) ->
    (forall W' c, later W W' -> ok_ctl W' m c -> ok_cmd W' g m (k c)) -> ok_frame W g m (Turns turn k).

(* The stack with the grants and the modes of the results: the first pair is
   that of the running function, and each frame of a caller has the pair of
   that caller after it. A caller goes on with a result in the mode of the
   function it called. *)
Inductive ok_frames (W : world) : list (option nat * mode) -> list frame -> Prop :=
| OkBottom g m : ok_frames W [(g, m)] []
| OkInner g m gs f K : ok_frame W g m f -> ok_frames W ((g, m) :: gs) K -> ok_frames W ((g, m) :: gs) (f :: K)
| OkCaller g m h n gs k K : (forall W' r, later W W' -> ok_at W' m r -> ok_cmd W' h n (k r)) ->
    ok_frames W ((h, n) :: gs) K -> ok_frames W ((g, m) :: (h, n) :: gs) (Caller k :: K).

(* What follows an operation, taken on from a world to a later one. *)
Ltac onward Hk := intros; eapply Hk; eauto using later_trans.

Lemma ok_frame_later : forall W W' g m f, later W W' -> ok_frame W g m f -> ok_frame W' g m f.
Proof.
  intros W W' g m f L F. destruct F as [a|h Hh| |last Hl|e|turn k Ht Hk].
  - apply OkAutomatic.
  - apply OkHandler. onward Hh.
  - apply OkNoexcept.
  - apply OkDestructor. onward Hl.
  - apply OkUnwinding.
  - apply OkTurns; [onward Ht | onward Hk].
Qed.
Lemma ok_cmd_later : forall W W' g m c, later W W' -> ok_cmd W g m c -> ok_cmd W' g m c.
Proof.
  intros W W' g m c L C.
  destruct C as [p k Hp Hk|p k Hp Hk|b p v k Hb Hg Hv Hk|p st k Hk|p k Hk|ds k Hk|k Hk|k Hk|k Hk|k Hk
    |M k Hk|v k Hv Hk|v k Hv Hk|v c k k' Hv Hb He Ha Hk|f k Hf Hk|k Hk| |turn k Ht Hk|leaving Hl
    |i args k Hb Hm Hd Ha Hk|i r rest k Hb Hm Hd Ho Ha Hk|f args k Hf Ha Hk|r Hr|e|op].
  - apply OkLoad; [exact (ok_place_later _ _ _ _ L Hp) | onward Hk].
  - apply OkPeek; [exact (ok_place_later _ _ _ _ L Hp) | onward Hk].
  - apply OkWrite; [pose proof (later_bound _ _ L); lia | | exact (fits_later _ _ _ _ L Hv) | onward Hk].
    intros J. exact (Hg (proj1 (later_old _ _ _ L Hb) J)).
  - apply OkPart. onward Hk.
  - apply OkAnchor. onward Hk.
  - apply OkAcquire. onward Hk.
  - apply OkIssue. onward Hk.
  - apply OkChoose. onward Hk.
  - apply OkArrange. onward Hk.
  - apply OkRemember. onward Hk.
  - apply OkUnchanged. onward Hk.
  - apply OkBegin; [exact (strict_val_later _ _ _ L Hv) | onward Hk].
  - apply OkBeginLax; [exact (ok_val_later _ _ _ L Hv) | onward Hk].
  - apply (OkConstruct _ _ _ v c k k'); [exact (strict_val_later _ _ _ L Hv) | exact Hb | exact He | exact Ha | onward Hk].
  - apply OkEnter; [exact (ok_frame_later _ _ _ _ _ L Hf) | onward Hk].
  - apply OkLeave. onward Hk.
  - apply OkCleaned.
  - apply OkLoop; [onward Ht | onward Hk].
  - apply OkTurn. exact (ok_leaving_later _ _ _ _ L Hl).
  - apply OkInvoke; [exact Hb | exact Hm | exact Hd | exact (ok_args_later _ _ _ _ _ L Ha) | onward Hk].
  - apply OkMember; [exact Hb | exact Hm | exact Hd | exact (ok_object_later _ _ _ _ L Ho)
                    | exact (ok_args_later _ _ _ _ _ L Ha) | onward Hk].
  - apply OkApply; [exact (fine_later _ _ _ L Hf) | exact (ok_args_later _ _ _ _ _ L Ha) | onward Hk].
  - apply OkReturn. exact (ok_at_later _ _ _ _ L Hr).
  - apply OkRaise.
  - apply OkStuck.
Qed.
Lemma ok_frames_later : forall W W' gs K, later W W' -> ok_frames W gs K -> ok_frames W' gs K.
Proof.
  intros W W' gs K L F. induction F as [g m|g m gs f K Hf F IH|g m h n gs k K Hk F IH].
  - apply OkBottom.
  - apply OkInner; [exact (ok_frame_later _ _ _ _ _ L Hf) | exact IH].
  - apply OkCaller; [onward Hk | exact IH].
Qed.

(* What the rules for a read, a write and a call ask. *)
Lemma ok_load_place : forall W g m p k, ok_cmd W g m (Load p k) -> ok_place W g p.
Proof. intros W g m p k C. inversion C. assumption. Qed.
Lemma ok_peek_place : forall W g m p k, ok_cmd W g m (Peek p k) -> ok_place W g p.
Proof. intros W g m p k C. inversion C. assumption. Qed.
Lemma ok_write_held : forall W g m b p v k, ok_cmd W g m (Write b p v k) ->
  In (root p) (held W) -> g = Some (root p).
Proof. intros W g m b p v k C. inversion C. assumption. Qed.
Lemma ok_invoke : forall W g m i args k, ok_cmd W g m (Invoke i args k) ->
  begins i = false /\ admits i args /\
  if member i then exists r rest, args = r :: rest /\ ok_object W i r /\ ok_args W (takes i) 1 rest
  else ok_args W (takes i) 0 args.
Proof.
  intros W g m i args k C. inversion C; subst.
  - split; [assumption|]. split; [assumption|].
    match goal with H : member i = false |- _ => rewrite H end. assumption.
  - split; [assumption|]. split; [assumption|].
    match goal with H : member i = true |- _ => rewrite H end.
    eexists. eexists. split; [reflexivity|]. split; assumption.
Qed.
(* And what follows a read and a part is ok in every later world. *)
Lemma ok_load_next : forall W g m p k, ok_cmd W g m (Load p k) ->
  forall W' v, later W W' -> fits W' (root p) v -> ok_cmd W' g m (k v).
Proof. intros W g m p k C. inversion C. assumption. Qed.
Lemma ok_peek_next : forall W g m p k, ok_cmd W g m (Peek p k) ->
  forall W' v, later W W' -> fits W' (root p) v -> ok_cmd W' g m (k v).
Proof. intros W g m p k C. inversion C. assumption. Qed.
Lemma ok_part_next : forall W g m p st k, ok_cmd W g m (Part p st k) ->
  forall W' n, later W W' -> root p < bound W' -> ok_cmd W' g m (k (extend n p st)).
Proof. intros W g m p st k C. inversion C. assumption. Qed.

(* No grant, no write through a part of a place of a held cell, however the
   place was come by. The base of a span over an object of the class is such a
   place, and an element is reached by a part of it: a span opens a held cell
   to reading only. *)
Theorem part_write_refused : forall W g m p st b v k,
  sound W -> In (root p) (held W) -> g <> Some (root p) ->
  ~ ok_cmd W g m (Part p st (fun q => Write b q v (k q))).
Proof.
  intros W g m p st b v k Sd H N C.
  pose proof (ok_part_next _ _ _ _ _ _ C W 0 (later_refl _ Sd) (proj1 Sd _ H)) as Cw. cbv beta in Cw.
  exact (N (ok_write_held _ _ _ _ _ _ _ Cw H)).
Qed.

(* What is under a frame of the stack. *)
Lemma ok_frames_cons : forall W g m gs f K, ok_frames W ((g, m) :: gs) (f :: K) ->
  match f with
  | Caller k => match gs with
                | (h, n) :: _ => (forall W' r, later W W' -> ok_at W' m r -> ok_cmd W' h n (k r)) /\ ok_frames W gs K
                | [] => False
                end
  | _ => ok_frame W g m f /\ ok_frames W ((g, m) :: gs) K
  end.
Proof.
  intros W g m gs f K F. inversion F as [g0 m0|g0 m0 gs0 f0 K0 Hf HK|g0 m0 h n hs k K0 Hk HK]; subst.
  - destruct f; try (split; assumption). inversion Hf.
  - split; assumption.
Qed.
Lemma ok_frame_handler : forall W g m h, ok_frame W g m (Handler h) ->
  forall W' e c, later W W' -> h e = Some c -> ok_cmd W' g m c.
Proof. intros W g m h F. inversion F. assumption. Qed.
Lemma ok_frame_destructor : forall W g m last, ok_frame W g m (Destructor last) ->
  forall W', later W W' -> ok_cmd W' g m last.
Proof. intros W g m last F. inversion F. assumption. Qed.
Lemma ok_frame_turns : forall W g m turn k, ok_frame W g m (Turns turn k) ->
  (forall W', later W W' -> ok_cmd W' g m turn) /\ (forall W' c, later W W' -> ok_ctl W' m c -> ok_cmd W' g m (k c)).
Proof. intros W g m turn k F. inversion F. split; assumption. Qed.

(* The ghost of a configuration: how many addresses were given out, the cells
   held as objects, and the grant and the mode of the result of the running
   function and of each of its callers, innermost first. Which cells are lax
   the ghost does not say: no step of the machine shows it. *)
Record ghost := Ghost { given : nat; objects : list nat; grants : list (option nat * mode) }.
Definition grant_of (gs : list (option nat * mode)) : option nat := fst (hd (None, Shared) gs).
Definition mode_of (gs : list (option nat * mode)) : mode := snd (hd (None, Shared) gs).
Definition grant (G : ghost) : option nat := grant_of (grants G).

(* The cell a member call grants: that of its object, where the object is a whole cell. *)
Definition receiver (args : list rv) : option nat :=
  match args with r :: _ => cell_of r | [] => None end.

(* The ghost of the next configuration. A step that gives out an address
   counts it. A constructor invoked on a place holds the cell and is granted
   it, a member invoked on a whole cell is granted it, every other call is
   granted nothing, and a return or an exception gives the grant back. *)
Definition after (G : ghost) (x : config) : ghost :=
  match x with
  | Running c K _ =>
      match c with
      | Acquire _ _ | Issue _ | Choose _ | Begin _ _ => Ghost (S (given G)) (objects G) (grants G)
      | Invoke i args _ =>
          if begins i then
            match args with
            | [RLoc p] => Ghost (given G) (root p :: objects G) ((Some (root p), gives i) :: grants G)
            | _ => Ghost (given G) (objects G) ((None, gives i) :: grants G)
            end
          else Ghost (given G) (objects G) ((if member i then receiver args else None, gives i) :: grants G)
      | Apply f _ _ => Ghost (given G) (objects G) ((None, yields f) :: grants G)
      | Return _ => match K with Caller _ :: _ => Ghost (given G) (objects G) (tl (grants G)) | _ => G end
      | _ => G
      end
  | Unwound _ K _ => match K with Caller _ :: _ => Ghost (given G) (objects G) (tl (grants G)) | _ => G end
  | Stopped _ => G
  end.

(* A cell becomes held at the call of a constructor and nowhere else, and one
   address at most is given out. *)
Lemma after_held : forall G x,
  objects (after G x) = objects G \/
  exists i p k K s, x = Running (Invoke i [RLoc p] k) K s /\ begins i = true /\
    objects (after G x) = root p :: objects G.
Proof.
  intros G [c K s|e K s|o]; [|destruct K as [|[] K]; left; reflexivity | left; reflexivity].
  destruct c; cbn [after]; try (left; reflexivity).
  - destruct (begins i) eqn:B; [|left; reflexivity].
    destruct args as [|[v|p|p] [|r rest]]; try (left; reflexivity).
    right. exists i, p, k, K, s. split; [reflexivity|]. split; [exact B | reflexivity].
  - destruct K as [|[] K]; left; reflexivity.
Qed.
Lemma after_bound : forall G x, given G <= given (after G x) <= S (given G).
Proof.
  intros G [c K s|e K s|o]; [|destruct K as [|[] K]; cbn; lia | cbn; lia].
  destruct c; cbn [after given]; try lia.
  - destruct (begins i); [destruct args as [|[v|p|p] [|r rest]]|]; cbn; lia.
  - destruct K as [|[] K]; cbn; lia.
Qed.

(* The store a run ends with is ok. *)
Definition settled (W : world) (o : outcome state rv) : Prop :=
  match o with Returned s _ | Raised s _ => ok_store W s | _ => True end.

(* A configuration that keeps to the rule in a world, with the grants: its
   command or the exception it unwinds, its stack and its store are ok. The
   last case is the one step between the beginning of an object of the class
   and the call of its constructor: the cell a is the newest and as it began,
   it is not held yet, the rest is ok in the world before it began, and what
   follows the constructor is ok once it is held. *)
Inductive tidy (W : world) (gs : list (option nat * mode)) : config -> Prop :=
| TidyRunning c K s : sound W -> ok_cmd W (grant_of gs) (mode_of gs) c -> ok_frames W gs K -> ok_store W s ->
    tidy W gs (Running c K s)
| TidyUnwound e K s : sound W -> ok_frames W gs K -> ok_store W s -> tidy W gs (Unwound e K s)
| TidyStopped o : settled W o -> tidy W gs (Stopped o)
| TidyWindow c a v M k K s : begins c = true -> bound W = S a -> next s = S a ->
    memory s = (a, Cell 0 v) :: M -> sound (World a (held W) (lax W)) ->
    ok_frames (World a (held W) (lax W)) gs K ->
    NativeCxxLogic.below (next s) (memory s) -> ok_cells (World a (held W) (lax W)) (memory s) ->
    admits c [RLoc (at_cell a)] ->
    (forall X r, later (World (S a) (a :: held W) (lax W)) X -> ok_at X (gives c) r ->
       ok_cmd X (grant_of gs) (mode_of gs) (k r)) ->
    tidy W gs (Running (Invoke c [RLoc (at_cell a)] k) (Automatic a :: K) s).

(* A clean configuration: tidy in the world of the ghost, for some choice of
   the lax cells. *)
Definition clean (G : ghost) (x : config) : Prop :=
  exists L, tidy (World (given G) (objects G) L) (grants G) x.

(* What the second machine cannot follow: a read of the whole place of a held
   cell and a write anywhere in a held cell by a function that is not granted
   it, and a constructor invoked on anything but the whole place of a cell that
   is not held. *)
Definition stray (G : ghost) (p : place) : Prop :=
  whole p /\ In (root p) (objects G) /\ grant G <> Some (root p).
Inductive astray (G : ghost) : config -> Prop :=
| AstrayLoad p k K s : stray G p -> astray G (Running (Load p k) K s)
| AstrayPeek p k K s : stray G p -> astray G (Running (Peek p k) K s)
| AstrayWrite b p v k K s : In (root p) (objects G) -> grant G <> Some (root p) ->
    astray G (Running (Write b p v k) K s)
| AstrayInvoke i args k K s : begins i = true ->
    ~ (exists p, args = [RLoc p] /\ whole p /\ ~ In (root p) (objects G)) ->
    astray G (Running (Invoke i args k) K s).

(* A clean configuration is one the second machine can follow. *)
Theorem clean_sane : forall G x, clean G x -> ~ astray G x.
Proof.
  intros G x [L C] A.
  destruct A as [p k K s St|p k K s St|b p v k K s Hi Hg|i args k K s Hb Hn];
    inversion C as [c' K' s' Sd Hc Hf Hs| | |c' a v' M k' K' s' Hb' Bd Nx Mm Sd Hf Hl Hcs Had Hk]; subst.
  - destruct St as (Wh & J & D). exact (D (proj2 (ok_load_place _ _ _ _ _ Hc) Wh J)).
  - destruct St as (Wh & J & D). exact (D (proj2 (ok_peek_place _ _ _ _ _ Hc) Wh J)).
  - exact (Hg (ok_write_held _ _ _ _ _ _ _ Hc Hi)).
  - destruct (ok_invoke _ _ _ _ _ _ Hc) as (Hb0 & _). congruence.
  - apply Hn. exists (at_cell a). split; [reflexivity|]. split; [reflexivity|].
    intros J. apply (proj1 Sd) in J. cbn in J. lia.
Qed.
(* In the words of the second machine: code that is granted nothing neither
   reads nor writes the whole place of a held cell, and writes nowhere in one. *)
Theorem clean_client : forall G c K s, clean G (Running c K s) -> grant G = None ->
  match c with
  | Load p _ | Peek p _ => whole p -> ~ In (root p) (objects G)
  | Write _ p _ _ => ~ In (root p) (objects G)
  | _ => True
  end.
Proof.
  intros G c K s C N. destruct c; try exact I.
  - intros Wh J. apply (clean_sane _ _ C). apply AstrayLoad.
    split; [exact Wh|]. split; [exact J | rewrite N; discriminate].
  - intros Wh J. apply (clean_sane _ _ C). apply AstrayPeek.
    split; [exact Wh|]. split; [exact J | rewrite N; discriminate].
  - intros J. apply (clean_sane _ _ C). apply AstrayWrite; [exact J | rewrite N; discriminate].
Qed.

(* The store of a configuration, where it has one. *)
Definition store_of (x : config) : option state :=
  match x with
  | Running _ _ s | Unwound _ _ s => Some s
  | Stopped (Returned s _) | Stopped (Raised s _) => Some s
  | Stopped _ => None
  end.
(* The contents of every cell of a clean configuration are good. *)
Theorem clean_good : forall G x s a d,
  clean G x -> store_of x = Some s -> lookup a (memory s) = Some d -> good (contents d).
Proof.
  intros G x s a d [L C] Sx Lk.
  assert (H : exists W, ok_cells W (memory s)).
  { destruct C as [c K s0 Sd Hc Hf Hs|e K s0 Sd Hf Hs|o Ho|c a0 v M k K s0 Hb Bd Nx Mm Sd Hf Hl Hcs Had Hk].
    - injection Sx as ->. eexists. exact (proj2 (proj2 Hs)).
    - injection Sx as ->. eexists. exact (proj2 (proj2 Hs)).
    - destruct o as [s0 r|s0 e| |]; cbn [store_of settled] in Sx, Ho; try discriminate Sx;
        injection Sx as ->; eexists; exact (proj2 (proj2 Ho)).
    - injection Sx as ->. eexists. exact Hcs. }
  destruct H as [W H]. exact (proj2 (proj1 (ok_cells_lookup _ _ _ _ H Lk))).
Qed.

(* What a call in a clean configuration meets: a constructor is on the whole
   place of a cell that is not held, a member on its object, and the arguments
   are in the modes of the function. *)
Definition ok_call (W : world) (i : positive) (args : list rv) : Prop :=
  if begins i then exists p, args = [RLoc p] /\ whole p /\ root p < bound W /\ ~ In (root p) (held W)
  else if member i then exists r rest, args = r :: rest /\ ok_object W i r /\ ok_args W (takes i) 1 rest
  else ok_args W (takes i) 0 args.
Theorem clean_admits : forall G i args k K s, clean G (Running (Invoke i args k) K s) ->
  admits i args /\ exists L, ok_call (World (given G) (objects G) L) i args.
Proof.
  intros G i args k K s [L C].
  inversion C as [c' K' s' Sd Hc Hf Hs| | |c' a v' M k' K' s' Hb' Bd Nx Mm Sd Hf Hl Hcs Had Hk]; subst.
  - destruct (ok_invoke _ _ _ _ _ _ Hc) as (Hb & Ha & Hm). split; [exact Ha|]. exists L.
    unfold ok_call. rewrite Hb. exact Hm.
  - split; [exact Had|]. exists L. unfold ok_call. rewrite Hb'. exists (at_cell a).
    split; [reflexivity|]. split; [reflexivity|]. cbn [bound] in Bd. split; [cbn; lia|].
    intros J. apply (proj1 Sd) in J. cbn in J. lia.
Qed.

(* The start of a run: a function that is none of the class, called from
   nowhere with arguments in its modes, in an ok store, nothing held. *)
Theorem clean_starts : forall f args s L, begins f = false -> member f = false -> admits f args ->
  sound (World (next s) [] L) -> ok_store (World (next s) [] L) s ->
  ok_args (World (next s) [] L) (takes f) 0 args ->
  clean (Ghost (next s) [] [(None, gives f)]) (Running (Invoke f args Return) [] s).
Proof.
  intros f args s L Hb Hm Had Sd Hs Ha. exists L. apply TidyRunning; [exact Sd | | apply OkBottom | exact Hs].
  apply OkInvoke; [exact Hb | exact Hm | exact Had | exact Ha|]. intros W' r _ Hr. apply OkReturn. exact Hr.
Qed.

(* What the second stage shows of the translation, in every sound world: the
   body of a function that is none of the class is ok under no grant on
   arguments in its modes; that of a member under the grant of its object
   where that is the whole of a cell that is not lax, and under none on any
   other object its mode allows; that of a constructor under the grant of the
   held cell it is invoked on; and that of a fine lambda under none. Each
   returns in its mode. *)
Hypothesis enter_free : forall W i args, sound W -> begins i = false -> member i = false -> admits i args ->
  ok_args W (takes i) 0 args -> ok_cmd W None (gives i) (enter i args).
Hypothesis enter_member_object : forall W i p rest, sound W -> begins i = false -> member i = true ->
  admits i (RLoc p :: rest) -> whole p -> tight W p -> ok_args W (takes i) 1 rest ->
  ok_cmd W (Some (root p)) (gives i) (enter i (RLoc p :: rest)).
Hypothesis enter_member_other : forall W i r rest, sound W -> begins i = false -> member i = true ->
  admits i (r :: rest) -> cell_of r = None -> ok_at W (takes i 0) r -> ok_args W (takes i) 1 rest ->
  ok_cmd W None (gives i) (enter i (r :: rest)).
Hypothesis enter_constructor : forall W c p, sound W -> begins c = true -> admits c [RLoc p] ->
  whole p -> In (root p) (held W) -> ok_cmd W (Some (root p)) (gives c) (enter c [RLoc p]).
Hypothesis open_fine : forall W f args, sound W -> fine W f -> ok_args W (accepts f) 0 args ->
  ok_cmd W None (yields f) (open f args).

(* The body of a member is ok under the grant its call is given. *)
Lemma member_enters : forall W i r rest, sound W -> begins i = false -> member i = true -> admits i (r :: rest) ->
  ok_object W i r -> ok_args W (takes i) 1 rest ->
  ok_cmd W (receiver (r :: rest)) (gives i) (enter i (r :: rest)).
Proof.
  intros W i r rest Sd Hb Hm Had Ho Ha. destruct Ho as [(p & -> & Wh & T)|(Rc & Ho)]; cbn [receiver].
  - cbn [cell_of]. rewrite (proj2 (wholeb_whole p) Wh). exact (enter_member_object _ _ _ _ Sd Hb Hm Had Wh T Ha).
  - rewrite Rc. exact (enter_member_other _ _ _ _ Sd Hb Hm Had Rc Ho Ha).
Qed.

(* The step ends the run in no outcome. *)
Ltac stop St L :=
  solve [cbv beta iota in St; try unfold wrong in St; injection St as <- <-; exists L; apply TidyStopped; exact I].
(* The step goes on with a command, or with an exception, the lax cells being L. *)
Ltac running L := exists L; apply TidyRunning; cbn [after given objects grants grant_of mode_of hd tl fst snd].
Ltac unwinding L := exists L; apply TidyUnwound; cbn [after given objects grants grant_of mode_of hd tl fst snd].

(* Every step keeps a clean configuration clean. *)
Theorem clean_step : forall G x pick e y,
  clean G x -> NativeUnrMachine.step E enter open pick x = Some (e, y) -> clean (after G x) y.
Proof.
  intros [n hs gs] x pick e y [L C] St. cbn [given objects grants] in C.
  destruct C as [c K s Sd Hc Hf Hs|e0 K s Sd Hf Hs|o Ho|c a v M k K s Hb Bd Nx Mm Sd Hf Hl Hcs Had Hk];
    cbn [bound held lax] in *; cbn [NativeUnrMachine.step] in St.
  - (* a command *)
    destruct gs as [|[g m] gs]; [inversion Hf|]. cbn [grant_of mode_of hd fst snd] in Hc.
    injection St as St. revert St.
    destruct Hc as [p k Hp Hk|p k Hp Hk|b p v k Hpb Hpg Hv Hk|p st k Hk|p k Hk|ds k Hk|k Hk|k Hk|k Hk|k Hk
      |M k Hk|v k Hv Hk|v k Hv Hk|v c k k' Hv Hb Hke Had Hk|f k Hf' Hk|k Hk| |turn k Ht Hk|leaving Hl
      |i args k Hb Hm Had Ha Hk|i r rest k Hb Hm Had Ho Ha Hk|f args k Hfi Ha Hk|r Hr|e0|op];
      cbn [perform]; intros St.
    + (* Load *)
      destruct (fetch (memory s) p) as [v|] eqn:F; [|stop St L].
      assert (R : clean (Ghost n hs ((g, m) :: gs)) (Running (k v) K s)).
      { running L; [exact Sd | | exact Hf | exact Hs].
        apply Hk; [exact (later_refl _ Sd) | exact (ok_store_fetch _ _ _ _ Hs F)]. }
      destruct v; first [stop St L | injection St as <- <-; exact R].
    + (* Peek *)
      destruct (fetch (memory s) p) as [v|] eqn:F; [|stop St L]. injection St as <- <-.
      running L; [exact Sd | | exact Hf | exact Hs].
      apply Hk; [exact (later_refl _ Sd) | exact (ok_store_fetch _ _ _ _ Hs F)].
    + (* Write *)
      destruct (assign b (memory s) p v) as [M|] eqn:A; [|stop St L]. injection St as <- <-.
      running L; [exact Sd | exact (Hk _ (later_refl _ Sd)) | exact Hf | exact (ok_store_assign _ _ _ _ _ _ Hs Hv A)].
    + (* Part *)
      destruct (lookup (root p) (memory s)) as [d|] eqn:Lk; [|stop St L]. destruct (current p d); [|stop St L].
      injection St as <- <-. running L; [exact Sd | | exact Hf | exact Hs].
      exact (Hk _ _ (later_refl _ Sd) (ok_store_lookup _ _ _ _ Hs Lk)).
    + (* Anchor *)
      destruct (lookup (root p) (memory s)) as [d|] eqn:Lk; [|stop St L]. destruct (current p d); [|stop St L].
      injection St as <- <-. running L; [exact Sd | | exact Hf | exact Hs].
      exact (Hk _ _ (later_refl _ Sd) (ok_store_lookup _ _ _ _ Hs Lk)).
    + (* Acquire *)
      injection St as <- <-. destruct (serve E (next s) 0 ds).
      * unwinding L; [exact (sound_grow _ Sd) | exact (ok_frames_later _ _ _ _ (later_grow _ Sd) Hf)
                     | exact (ok_store_tick _ _ Sd Hs)].
      * running L; [exact (sound_grow _ Sd) | exact (Hk _ (later_grow _ Sd))
                   | exact (ok_frames_later _ _ _ _ (later_grow _ Sd) Hf) | exact (ok_store_tick _ _ Sd Hs)].
    + (* Issue *)
      injection St as <- <-.
      running L; [exact (sound_grow _ Sd) | exact (Hk _ _ (later_grow _ Sd))
                 | exact (ok_frames_later _ _ _ _ (later_grow _ Sd) Hf) | exact (ok_store_tick _ _ Sd Hs)].
    + (* Choose *)
      injection St as <- <-.
      running L; [exact (sound_grow _ Sd) | exact (Hk _ _ (later_grow _ Sd))
                 | exact (ok_frames_later _ _ _ _ (later_grow _ Sd) Hf) | exact (ok_store_tick _ _ Sd Hs)].
    + (* Arrange *)
      injection St as <- <-. running L; [exact Sd | exact (Hk _ _ (later_refl _ Sd)) | exact Hf | exact Hs].
    + (* Remember *)
      injection St as <- <-. running L; [exact Sd | exact (Hk _ _ (later_refl _ Sd)) | exact Hf | exact Hs].
    + (* Unchanged *)
      match type of St with context [if ?t then _ else _] => destruct t end; [|stop St L].
      injection St as <- <-. running L; [exact Sd | exact (Hk _ (later_refl _ Sd)) | exact Hf | exact Hs].
    + (* Begin, of an object that is none of the class *)
      injection St as <- <-. pose proof (proj1 Hs) as N. cbn [bound] in N. rewrite N.
      running L; [exact (sound_grow _ Sd) | exact (Hk _ (later_refl _ Sd)) | | exact (ok_store_born _ _ _ Sd Hs Hv)].
      apply OkInner; [apply OkAutomatic | exact (ok_frames_later _ _ _ _ (later_grow _ Sd) Hf)].
    + (* Begin, of the same in a lax cell *)
      injection St as <- <-. pose proof (proj1 Hs) as N. cbn [bound] in N. rewrite N.
      running (n :: L); [exact (sound_loose _ Sd) | exact (Hk _ (later_refl _ Sd)) |
                        | exact (ok_store_born_lax _ _ _ Sd Hs Hv)].
      apply OkInner; [apply OkAutomatic | exact (ok_frames_later _ _ _ _ (later_loose _ Sd) Hf)].
    + (* Begin, of an object of the class: the window opens *)
      injection St as <- <-. rewrite Hke. destruct Hs as (N & B & Cs). cbn [bound] in N.
      exists L. eapply TidyWindow; cbn [after given objects grants grant_of mode_of hd fst snd bound held lax].
      * exact Hb.
      * rewrite N. reflexivity.
      * reflexivity.
      * reflexivity.
      * rewrite N. exact Sd.
      * rewrite N. exact Hf.
      * exact (below_born _ _ B).
      * rewrite N. cbn [born memory]. constructor; [exact (strict_fits _ _ _ Hv) | exact Cs].
      * apply Had.
      * rewrite N. intros X r LX Hr. exact (Hk _ X r (later_refl _ Sd) LX Hr).
    + (* Enter *)
      injection St as <- <-.
      running L; [exact Sd | exact (Hk _ (later_refl _ Sd)) | apply OkInner; [exact Hf' | exact Hf] | exact Hs].
    + (* Leave *)
      destruct K as [|f K]; [stop St L|]. pose proof (ok_frames_cons _ _ _ _ _ _ Hf) as T.
      destruct f as [a|h| |last|e0|turn k0|k0]; cbv beta iota in St, T; try stop St L; destruct T as [_ TK].
      * destruct (release a s) as [t|] eqn:R; [|stop St L]. injection St as <- <-.
        running L; [exact Sd | exact (Hk _ (later_refl _ Sd)) | exact TK | exact (ok_store_release _ _ _ _ Hs R)].
      * injection St as <- <-. running L; [exact Sd | exact (Hk _ (later_refl _ Sd)) | exact TK | exact Hs].
      * injection St as <- <-. running L; [exact Sd | exact (Hk _ (later_refl _ Sd)) | exact TK | exact Hs].
      * injection St as <- <-. running L; [exact Sd | exact (Hk _ (later_refl _ Sd)) | exact TK | exact Hs].
    + (* Cleaned *)
      destruct K as [|f K]; [stop St L|]. pose proof (ok_frames_cons _ _ _ _ _ _ Hf) as T.
      destruct f as [a|h| |last|e0|turn k0|k0]; cbv beta iota in St, T; try stop St L. destruct T as [_ TK].
      injection St as <- <-. unwinding L; [exact Sd | exact TK | exact Hs].
    + (* Loop *)
      injection St as <- <-.
      running L; [exact Sd | exact (Ht _ (later_refl _ Sd)) | apply OkInner; [apply OkTurns; assumption | exact Hf]
                 | exact Hs].
    + (* Turn *)
      destruct K as [|f K]; [stop St L|]. pose proof (ok_frames_cons _ _ _ _ _ _ Hf) as T.
      destruct f as [a|h| |last|e0|turn k0|k0]; cbv beta iota in St, T; try stop St L. destruct T as [Tf TK].
      destruct (ok_frame_turns _ _ _ _ _ Tf) as [Ht Hk]. injection St as <- <-. destruct leaving as [c|].
      * running L; [exact Sd | exact (Hk _ _ (later_refl _ Sd) Hl) | exact TK | exact Hs].
      * running L; [exact Sd | exact (Ht _ (later_refl _ Sd)) | exact Hf | exact Hs].
    + (* Invoke, of a function that is none of the class *)
      injection St as <- <-. cbn [after]. rewrite Hb, Hm.
      running L; [exact Sd | exact (enter_free _ _ _ Sd Hb Hm Had Ha) | apply OkCaller; [exact Hk | exact Hf]
                 | exact Hs].
    + (* Invoke, of a member *)
      injection St as <- <-. cbn [after]. rewrite Hb, Hm.
      running L; [exact Sd | exact (member_enters _ _ _ _ Sd Hb Hm Had Ho Ha)
                 | apply OkCaller; [exact Hk | exact Hf] | exact Hs].
    + (* Apply *)
      injection St as <- <-.
      running L; [exact Sd | exact (open_fine _ _ _ Sd Hfi Ha) | apply OkCaller; [exact Hk | exact Hf] | exact Hs].
    + (* Return *)
      destruct K as [|f K].
      * cbv beta iota in St. injection St as <- <-. exists L. apply TidyStopped. exact Hs.
      * pose proof (ok_frames_cons _ _ _ _ _ _ Hf) as T.
        destruct f as [a|h| |last|e0|turn k0|k0]; cbv beta iota in St, T; try stop St L.
        destruct gs as [|[g' m'] gs']; [destruct T|]. destruct T as [Tk TK]. injection St as <- <-.
        running L; [exact Sd | exact (Tk _ _ (later_refl _ Sd) Hr) | exact TK | exact Hs].
    + (* Raise *)
      injection St as <- <-. unwinding L; [exact Sd | exact Hf | exact Hs].
    + (* Stuck *)
      stop St L.
  - (* an exception on its way out *)
    injection St as St. destruct K as [|f K].
    + cbn [unwind] in St. injection St as <- <-. exists L. apply TidyStopped. exact Hs.
    + destruct gs as [|[g m] gs]; [inversion Hf|]. pose proof (ok_frames_cons _ _ _ _ _ _ Hf) as T.
      destruct f as [a|h| |last|e1|turn k0|k0]; cbn [unwind] in St; cbv beta iota in T.
      * destruct T as [_ TK]. destruct (release a s) as [t|] eqn:R; [|stop St L]. injection St as <- <-.
        unwinding L; [exact Sd | exact TK | exact (ok_store_release _ _ _ _ Hs R)].
      * destruct T as [Tf TK]. destruct (h e0) as [c|] eqn:Hh; injection St as <- <-.
        -- running L; [exact Sd | exact (ok_frame_handler _ _ _ _ Tf _ _ _ (later_refl _ Sd) Hh) | exact TK
                      | exact Hs].
        -- unwinding L; [exact Sd | exact TK | exact Hs].
      * stop St L.
      * destruct T as [Tf TK]. injection St as <- <-.
        running L; [exact Sd | exact (ok_frame_destructor _ _ _ _ Tf _ (later_refl _ Sd)) | | exact Hs].
        apply OkInner; [apply OkUnwinding | exact TK].
      * stop St L.
      * destruct T as [_ TK]. injection St as <- <-. unwinding L; [exact Sd | exact TK | exact Hs].
      * destruct gs as [|[g' m'] gs']; [destruct T|]. destruct T as [_ TK]. injection St as <- <-.
        unwinding L; [exact Sd | exact TK | exact Hs].
  - discriminate St.
  - (* the window closes: the constructor is entered and its cell is held *)
    cbn [perform] in St. injection St as <- <-. subst n.
    destruct gs as [|[g m] gs]; [inversion Hf|]. cbn [grant_of mode_of hd fst snd] in Hk. cbn [after]. rewrite Hb.
    assert (Sd' : sound (World (S a) (a :: hs) L)) by exact (sound_built _ Sd).
    running L.
    + exact Sd'.
    + apply enter_constructor; [exact Sd' | exact Hb | exact Had | reflexivity | left; reflexivity].
    + apply OkCaller; [exact Hk|]. apply OkInner; [apply OkAutomatic|].
      exact (ok_frames_later _ _ _ _ (later_built _ Sd) Hf).
    + split; [exact Nx|]. split; [exact Hl | exact (ok_cells_later _ _ _ (later_built _ Sd) Hcs)].
Qed.

(* A run with the ghost of each of its configurations. *)
Inductive follows : ghost -> config -> list NativeUnrTarget.event -> ghost -> config -> Prop :=
| FollowsRest G x : follows G x [] G x
| FollowsNext pick G x e y es G' z : NativeUnrMachine.step E enter open pick x = Some (e, y) ->
    follows (after G x) y es G' z -> follows G x (e :: es) G' z.

Lemma follows_runs : forall G x es G' y, follows G x es G' y -> runs E enter open x es y.
Proof. intros G x es G' y F. induction F; [apply Rest | eapply Next; eassumption]. Qed.

(* Every run from a clean configuration ends in one, at the ghost `after` makes. *)
Theorem clean_runs : forall x es y, runs E enter open x es y -> forall G, clean G x ->
  exists G', follows G x es G' y /\ clean G' y.
Proof.
  intros x es y R. induction R as [x|pick x e y es z St R IH]; intros G C.
  - exists G. split; [apply FollowsRest | exact C].
  - destruct (IH _ (clean_step _ _ _ _ _ C St)) as (G' & F & C').
    exists G'. split; [exact (FollowsNext _ _ _ _ _ _ _ _ St F) | exact C'].
Qed.
(* So no run from a clean configuration goes astray. *)
Theorem runs_sane : forall x es y, runs E enter open x es y -> forall G, clean G x ->
  exists G', follows G x es G' y /\ ~ astray G' y.
Proof.
  intros x es y R G C. destruct (clean_runs _ _ _ R _ C) as (G' & F & C').
  exists G'. split; [exact F | exact (clean_sane _ _ C')].
Qed.
(* In particular none that starts with a call from nowhere. *)
Theorem starts_sane : forall f args s L es y, begins f = false -> member f = false -> admits f args ->
  sound (World (next s) [] L) -> ok_store (World (next s) [] L) s ->
  ok_args (World (next s) [] L) (takes f) 0 args ->
  runs E enter open (Running (Invoke f args Return) [] s) es y ->
  exists G, follows (Ghost (next s) [] [(None, gives f)]) (Running (Invoke f args Return) [] s) es G y /\
            ~ astray G y.
Proof.
  intros f args s L es y Hb Hm Had Sd Hs Ha R.
  exact (runs_sane _ _ _ R _ (clean_starts _ _ _ _ Hb Hm Had Sd Hs Ha)).
Qed.
End Opaque.

(* The hypotheses can be met. A constructor makes the object a sequence of one
   element, a member gives a pointer to that element, a function that takes an
   object calls the member on it, and a caller declares an object, keeps the
   pointer in a cell, which has to be a lax one, reads the element through it
   and returns it as a strict value. A good value has no sequence of more than
   one element inside. *)
Module Instance.
Definition begins (i : positive) : bool := Pos.eqb i 1.
Definition member (i : positive) : bool := Pos.eqb i 2.
Definition takes (i : positive) (n : nat) : mode :=
  if Pos.eqb i 4 then Whole else if Pos.eqb i 2 then Strict else Shared.
Definition gives (i : positive) : mode := if Pos.eqb i 3 then Strict else Shared.
Definition admits (i : positive) (args : list rv) : Prop := True.
Definition fine (W : world) (f : lambda) : Prop := True.
Definition accepts (f : lambda) (n : nat) : mode := Shared.
Definition yields (f : lambda) : mode := Shared.
Definition good : value -> Prop := sized (fun _ n => n <= 1).

Definition construct (p : place) : command := Write true p (VVec RAny [VUnit]) (Return (RVal VUnit)).
Definition front (p : place) : command := Part p (PIdx 0) (fun q => Return (RVal (VPtr (Some q)))).
(* Reads the pointer the cell c keeps, and then the element it points to. *)
Definition through (c : place) : command :=
  Load c (fun w => match w with
                   | VPtr (Some q) => Load q (fun x => Leave (Leave (Return (RVal x))))
                   | _ => Stuck NativeUnrTarget.Library
                   end).
Definition keep (r : rv) : command :=
  match r with RVal v => Begin v through | _ => Stuck NativeUnrTarget.Library end.
Definition caller : command :=
  Begin VMoved (fun p => Invoke 1 [RLoc p] (fun _ => Invoke 4 [RLoc p] keep)).
Definition enter (i : positive) (args : list rv) : command :=
  if Pos.eqb i 1 then match args with [RLoc p] => construct p | _ => Stuck NativeUnrTarget.Control end
  else if Pos.eqb i 2 then match args with RLoc p :: _ => front p | _ => Stuck NativeUnrTarget.Control end
  else if Pos.eqb i 3 then caller
  else if Pos.eqb i 4 then match args with [RLoc p] => Invoke 2 [RLoc p] Return | _ => Stuck NativeUnrTarget.Control end
  else Stuck NativeUnrTarget.Control.
Definition open (f : lambda) (args : list rv) : command := Return (RVal VUnit).

Local Abbreviation ok_cmd := (ok_cmd begins member takes gives admits fine accepts yields good).

Lemma fine_later : forall W W' f, later W W' -> fine W f -> fine W' f.
Proof. intros W W' f _ F. exact F. Qed.
Lemma good_get : forall st v w, good v -> step_get st v = Some w -> good w.
Proof. exact (sized_step_get _). Qed.
Lemma good_set : forall st w v u, good w -> good v -> step_set st w v = Some u -> good u.
Proof. exact (sized_step_set _). Qed.
Lemma ok_later : forall W W' g m c, later W W' -> ok_cmd W g m c -> ok_cmd W' g m c.
Proof. exact (ok_cmd_later begins member takes gives admits fine accepts yields good fine_later). Qed.

Lemma unit_strict : forall W, strict_val good W VUnit.
Proof. intros W. split; [split|]; apply every_leaf; first [reflexivity | exact I]. Qed.
Lemma moved_strict : forall W, strict_val good W VMoved.
Proof. intros W. split; [split|]; apply every_leaf; first [reflexivity | exact I]. Qed.
Lemma one_strict : forall W, strict_val good W (VVec RAny [VUnit]).
Proof.
  intros W. split; [split|];
    (apply every_vec; [first [exact I | cbn; lia]
                      | apply Forall_cons; [apply every_leaf; first [reflexivity | exact I] | apply Forall_nil]]).
Qed.
Lemma pointer_ok : forall W q, ok_ref W q -> ok_val good W (VPtr (Some q)).
Proof. intros W q R. split; apply every_leaf; first [reflexivity | exact R | exact I]. Qed.

Lemma construct_ok : forall W p, root p < bound W -> ok_cmd W (Some (root p)) Shared (construct p).
Proof.
  intros W p B. apply OkWrite; [exact B | intros _; reflexivity | exact (strict_fits _ _ _ _ (one_strict W))|].
  intros W' _. apply OkReturn. exact (proj1 (unit_strict W')).
Qed.
(* The member gives a place inside its object, which is tight. *)
Lemma front_ok : forall W g p, tight W p -> ok_cmd W g Shared (front p).
Proof.
  intros W g p T. apply OkPart. intros W' n LW _. apply OkReturn.
  exact (pointer_ok _ _ (ok_ref_extend _ _ _ _ (tight_later _ _ _ LW T))).
Qed.
(* What is read through the pointer out of the lax cell is strict. *)
Lemma through_ok : forall W g c, ok_place W g c -> ok_cmd W g Strict (through c).
Proof.
  intros W g c P. apply OkLoad; [exact P|]. intros W' w _ F.
  destruct w as [k z|e z|s|c0 fs|t xs|t o|t e ok u|u|j u|o|o|ord kt vt rows|[q|]|q|q fi co|q j|c0|xs| | |k];
    try apply OkStuck.
  destruct F as ((Kp & _) & _). pose proof (Kp _ (nodes_self _)) as R.
  apply OkLoad; [exact (readable_place _ _ _ (ok_ref_readable _ _ R))|].
  intros X x LX Fx. apply OkLeave. intros Y LY. apply OkLeave. intros Z LZ. apply OkReturn.
  exact (strict_val_later _ _ _ _ (later_trans _ _ _ LY LZ) (tight_reads _ _ _ _ _ LX (proj1 R) Fx)).
Qed.
Lemma keep_ok : forall W g r, ok_at good W Shared r -> ok_cmd W g Strict (keep r).
Proof.
  intros W g [v|p|p] Hr; try apply OkStuck. apply OkBeginLax; [exact Hr|]. intros W' LW.
  apply through_ok. split; [cbn; lia|]. intros _ Hin. cbn in Hin.
  apply (proj1 (later_sound _ _ LW)) in Hin. lia.
Qed.
Lemma caller_ok : forall W g, ok_cmd W g Strict caller.
Proof.
  intros W g.
  apply (OkConstruct begins member takes gives admits fine accepts yields good W g Strict VMoved 1%positive _
           (fun p _ => Invoke 4 [RLoc p] keep)).
  - exact (moved_strict W).
  - reflexivity.
  - intros p. reflexivity.
  - intros p. exact I.
  - intros W' X r _ LX _. apply OkInvoke; [reflexivity | reflexivity | exact I | |].
    + split; [|exact I]. split; [reflexivity|]. split.
      * pose proof (later_bound _ _ LX) as B. cbn in B |- *. lia.
      * exact (built_held _ _ LX).
    + intros Y x _ Hx. apply keep_ok. exact Hx.
Qed.

Lemma enter_free : forall W i args, sound W -> begins i = false -> member i = false -> admits i args ->
  ok_args good W (takes i) 0 args -> ok_cmd W None (gives i) (enter i args).
Proof.
  intros W i args Sd Hb Hm _ Ha. unfold enter, gives. unfold begins in Hb. unfold member in Hm. rewrite Hb, Hm.
  destruct (Pos.eqb_spec i 3) as [->|_]; [apply caller_ok|].
  destruct (Pos.eqb_spec i 4) as [->|_]; [|apply OkStuck].
  destruct args as [|[v|p|p] [|r rest]]; try apply OkStuck. destruct Ha as ((Wh & B & Hh) & _).
  apply OkMember; [reflexivity | reflexivity | exact I | | exact I|].
  - left. exists p. split; [reflexivity|]. split; [exact Wh | exact (held_tight _ _ Sd Hh)].
  - intros W' x _ Hx. apply OkReturn. exact Hx.
Qed.
Lemma enter_member_object : forall W i p rest, sound W -> begins i = false -> member i = true ->
  admits i (RLoc p :: rest) -> whole p -> tight W p -> ok_args good W (takes i) 1 rest ->
  ok_cmd W (Some (root p)) (gives i) (enter i (RLoc p :: rest)).
Proof.
  intros W i p rest _ _ Hm _ _ T _. unfold member in Hm. apply Pos.eqb_eq in Hm. subst i.
  exact (front_ok _ _ _ T).
Qed.
Lemma enter_member_other : forall W i r rest, sound W -> begins i = false -> member i = true ->
  admits i (r :: rest) -> cell_of r = None -> ok_at good W (takes i 0) r ->
  ok_args good W (takes i) 1 rest -> ok_cmd W None (gives i) (enter i (r :: rest)).
Proof.
  intros W i r rest _ _ Hm _ _ Ho _. unfold member in Hm. apply Pos.eqb_eq in Hm. subst i.
  destruct r as [v|p|p]; [apply OkStuck | exact (front_ok _ _ _ (proj1 Ho)) | apply OkStuck].
Qed.
Lemma enter_constructor : forall W c p, sound W -> begins c = true -> admits c [RLoc p] ->
  whole p -> In (root p) (held W) -> ok_cmd W (Some (root p)) (gives c) (enter c [RLoc p]).
Proof.
  intros W c p Sd Hb _ _ Hin. unfold begins in Hb. apply Pos.eqb_eq in Hb. subst c.
  exact (construct_ok _ _ (proj1 Sd _ Hin)).
Qed.
Lemma open_fine : forall W f args, sound W -> fine W f -> ok_args good W (accepts f) 0 args ->
  ok_cmd W None (yields f) (open f args).
Proof. intros W f args _ _ _. apply OkReturn. exact (proj1 (unit_strict W)). Qed.

(* No run of the caller goes astray, from any ok store. *)
Theorem caller_sane : forall E s L es y, sound (World (next s) [] L) -> ok_store good (World (next s) [] L) s ->
  runs E enter open (Running (Invoke 3 [] Return) [] s) es y ->
  exists G, follows E enter open begins member gives yields (Ghost (next s) [] [(None, Strict)])
              (Running (Invoke 3 [] Return) [] s) es G y /\ ~ astray begins G y.
Proof.
  intros E s L es y Sd Hs R.
  exact (starts_sane E enter open begins member takes gives admits fine accepts yields good good_get good_set
           enter_free enter_member_object enter_member_other enter_constructor open_fine
           3 [] s L es y eq_refl eq_refl I Sd Hs I R).
Qed.
(* And every cell of every state of such a run keeps a good value. *)
Theorem caller_good : forall E s L es y t a d, sound (World (next s) [] L) ->
  ok_store good (World (next s) [] L) s -> runs E enter open (Running (Invoke 3 [] Return) [] s) es y ->
  store_of y = Some t -> lookup a (memory t) = Some d -> good (contents d).
Proof.
  intros E s L es y t a d Sd Hs R St Lk.
  destruct (clean_runs E enter open begins member takes gives admits fine accepts yields good good_get good_set
              enter_free enter_member_object enter_member_other enter_constructor open_fine _ _ _ R _
              (clean_starts begins member takes gives admits fine accepts yields good
                 3 [] s L eq_refl eq_refl I Sd Hs I)) as (G & _ & C).
  exact (clean_good begins member takes gives admits fine accepts yields good _ _ _ _ _ C St Lk).
Qed.

(* The rule is no empty one: a function granted nothing that loads a held cell
   or writes inside one is astray, and a sequence of two elements is not good. *)
Example load_astray : forall k K s,
  astray begins (Ghost 1 [0] [(None, Shared)]) (Running (Load (at_cell 0) k) K s).
Proof. intros k K s. apply AstrayLoad. split; [reflexivity|]. split; [left; reflexivity | discriminate]. Qed.
Example write_astray : forall b v k K s,
  astray begins (Ghost 1 [0] [(None, Shared)]) (Running (Write b (Place 0 None [PIdx 0]) v k) K s).
Proof. intros b v k K s. apply AstrayWrite; [left; reflexivity | discriminate]. Qed.
Example two_not_good : ~ good (VVec RAny [VUnit; VUnit]).
Proof. intros H. specialize (H _ (nodes_self _)). cbn in H. lia. Qed.
(* Nor is the lax cell of the caller one by choice: a pointer into a held cell is not strict. *)
Example pointer_not_strict : ~ strict_val good (World 1 [0] []) (VPtr (Some (Place 0 None [PIdx 0]))).
Proof. intros (_ & A). destruct (A _ (nodes_self _)) as (_ & N). exact (N (or_introl eq_refl)). Qed.
(* And the place of a lax cell may be handed on to be read, but not as one
   that strict values are read through. *)
Example lax_place : ok_at good (World 1 [] [0]) Shared (RLoc (at_cell 0)) /\
  ~ ok_at good (World 1 [] [0]) Strict (RLoc (at_cell 0)).
Proof.
  split.
  - split; [cbn; lia | intros _ []].
  - intros ((_ & N) & _). exact (N (or_introl eq_refl)).
Qed.

(* And the caller has a run through the constructor, the member and the lax
   cell to the element of its object, whose cell the ghost holds at the end. *)
Example caller_returns : forall E, exists es G t,
  follows E enter open begins member gives yields (Ghost 0 [] [(None, Strict)])
    (Running (Invoke 3 [] Return) [] (State [] 0)) es G (Stopped (Returned t (RVal VUnit))) /\ objects G = [0].
Proof.
  intros E. eexists. eexists. eexists. split.
  - repeat (eapply (FollowsNext _ _ _ _ _ _ _ 0); [reflexivity|]). apply FollowsRest.
  - reflexivity.
Qed.
End Instance.

(* The hypotheses can be met where a cell that is not lax keeps a span over an
   object of the class: the shape of the kernel's Builder. The constructor
   makes a buffer a sequence of one number, and the member of the class gives
   a span over its object as the library makes one of a sequence: the base is
   the whole place of the held cell. A caller declares a buffer and takes the
   span of it. It declares an object of a second class with the span in one
   field and a count in the other, in a cell that is not lax, and keeps a
   pointer to the count in another cell that is not lax. A member of the
   second class, handed its object as a place to write through, reads the
   first element through the span and writes it to the count. The caller reads
   the count through its pointer and returns it as a strict value. *)
Module Builder.
Definition begins (i : positive) : bool := Pos.eqb i 1.
Definition member (i : positive) : bool := Pos.eqb i 2.
Definition takes (i : positive) (n : nat) : mode := if Pos.eqb i 4 then Owned else Strict.
Definition gives (i : positive) : mode := Strict.
Definition admits (i : positive) (args : list rv) : Prop := True.
Definition fine (W : world) (f : lambda) : Prop := True.
Definition accepts (f : lambda) (n : nat) : mode := Shared.
Definition yields (f : lambda) : mode := Shared.
Definition good : value -> Prop := sized (fun _ n => n <= 1).

(* The fields of an object of the second class: the span and the count. *)
Definition views (o : place) : place := NativeCxxValue.member o 1%positive.
Definition count (o : place) : place := NativeCxxValue.member o 2%positive.
Definition object (s : value) : value := VObj 1%positive [(1%positive, s); (2%positive, VSize 0)].

Definition construct (p : place) : command := Write true p (VVec RAny [VSize 7]) (Return (RVal VUnit)).
(* The conversion of a buffer to a span. *)
Definition view (p : place) : command :=
  Load p (fun v => match v with
                   | VVec _ xs => Part p (PIdx 0) (fun q =>
                       Return (RVal (VSpan (Place (root p) (version q) (path p)) 0 (List.length xs))))
                   | VSpan _ _ _ => Return (RVal v)
                   | _ => Stuck NativeUnrTarget.Construct
                   end).
(* The member of the second class: the first element of the span to the count. *)
Definition bump (o : place) : command :=
  Load (views o) (fun s => match s with
                           | VSpan b f _ => Part b (PIdx (f + 0)) (fun q =>
                               Load q (fun x => Write false (count o) x (Return (RVal VUnit))))
                           | _ => Stuck NativeUnrTarget.Library
                           end).
(* Reads the pointer the cell c keeps, and then the count it points to. *)
Definition reads (c : place) : command :=
  Load c (fun w => match w with
                   | VPtr (Some q) => Load q (fun x => Leave (Leave (Leave (Return (RVal x)))))
                   | _ => Stuck NativeUnrTarget.Library
                   end).
Definition keeps (o : place) : command :=
  Begin (VPtr (Some (count o))) (fun c => Invoke 4 [RLoc o] (fun _ => reads c)).
Definition holds (r : rv) : command :=
  match r with RVal s => Begin (object s) keeps | _ => Stuck NativeUnrTarget.Library end.
Definition caller : command :=
  Begin VMoved (fun b => Invoke 1 [RLoc b] (fun _ => Invoke 2 [RLoc b] holds)).
Definition enter (i : positive) (args : list rv) : command :=
  if Pos.eqb i 1 then match args with [RLoc p] => construct p | _ => Stuck NativeUnrTarget.Control end
  else if Pos.eqb i 2 then match args with RLoc p :: _ => view p | _ => Stuck NativeUnrTarget.Control end
  else if Pos.eqb i 3 then caller
  else if Pos.eqb i 4 then match args with [RLoc o] => bump o | _ => Stuck NativeUnrTarget.Control end
  else Stuck NativeUnrTarget.Control.
Definition open (f : lambda) (args : list rv) : command := Return (RVal VUnit).

Local Abbreviation ok_cmd := (ok_cmd begins member takes gives admits fine accepts yields good).

Lemma fine_later : forall W W' f, later W W' -> fine W f -> fine W' f.
Proof. intros W W' f _ F. exact F. Qed.
Lemma good_get : forall st v w, good v -> step_get st v = Some w -> good w.
Proof. exact (sized_step_get _). Qed.
Lemma good_set : forall st w v u, good w -> good v -> step_set st w v = Some u -> good u.
Proof. exact (sized_step_set _). Qed.

Lemma unit_strict : forall W, strict_val good W VUnit.
Proof. intros W. split; [split|]; apply every_leaf; first [reflexivity | exact I]. Qed.
Lemma moved_strict : forall W, strict_val good W VMoved.
Proof. intros W. split; [split|]; apply every_leaf; first [reflexivity | exact I]. Qed.
Lemma buffer_strict : forall W, strict_val good W (VVec RAny [VSize 7]).
Proof.
  intros W. split; [split|];
    (apply every_vec; [first [exact I | cbn; lia]
                      | apply Forall_cons; [apply every_leaf; first [reflexivity | exact I] | apply Forall_nil]]).
Qed.
(* A span over a tight place is strict, over a held cell too. *)
Lemma span_tight : forall W p f c, tight W p -> strict_val good W (VSpan p f c).
Proof.
  intros W p f c T. apply span_strict. split; apply every_leaf; first [reflexivity | exact T | exact I].
Qed.
Lemma pointer_strict : forall W q, free W q -> strict_val good W (VPtr (Some q)).
Proof.
  intros W q F. split; [split|]; apply every_leaf; first [reflexivity | exact (free_ref _ _ F) | exact F | exact I].
Qed.
(* An object of the second class is strict where the span it keeps is. *)
Lemma object_strict : forall W s, strict_val good W s -> strict_val good W (object s).
Proof.
  intros W s ((K & G) & A). split; [split|];
    (apply every_obj; [exact I|]; apply Forall_cons; [first [exact K | exact G | exact A]|];
     apply Forall_cons; [apply every_leaf; first [reflexivity | exact I] | apply Forall_nil]).
Qed.

Lemma construct_ok : forall W p, root p < bound W -> ok_cmd W (Some (root p)) Strict (construct p).
Proof.
  intros W p B. apply OkWrite; [exact B | intros _; reflexivity | exact (strict_fits _ _ _ _ (buffer_strict W))|].
  intros W' _. apply OkReturn. exact (unit_strict W').
Qed.
(* The member gives a span whose base is the place of its object: strict, for
   the base is tight, though it is the whole of a held cell under the grant. *)
Lemma view_ok : forall W g p, ok_place W g p -> tight W p -> ok_cmd W g Strict (view p).
Proof.
  intros W g p P T. apply OkLoad; [exact P|]. intros W' v LW F.
  destruct v as [k z|e z|s|c0 fs|t xs|t o|t e ok u|u|j u|o|o|ord kt vt rows|q|q|q fi co|q j|c0|xs| | |k];
    try apply OkStuck.
  - apply OkPart. intros X n LX _. apply OkReturn. apply span_tight.
    exact (tight_later _ _ _ (later_trans _ _ _ LW LX) T).
  - apply OkReturn. exact (tight_reads _ _ _ _ _ LW T F).
Qed.
(* The member of the second class reads an element through the span its
   object keeps and writes the count: its object is no held cell, and what it
   reads through the span is strict. *)
Lemma bump_ok : forall W o, free W o -> ok_cmd W None Strict (bump o).
Proof.
  intros W o (T & N). apply OkLoad; [exact (inner_read _ _ _ _ _ _ (proj1 T))|]. intros W' s LW F.
  pose proof (tight_reads _ _ _ _ _ LW T F) as S.
  destruct s as [k z|e z|s|c0 fs|t xs|t o'|t e ok u|u|j u|o'|o'|ord kt vt rows|q|q|q fi co|q j|c0|xs| | |k];
    try apply OkStuck.
  apply OkPart. intros X n LX B. apply OkLoad; [exact (inner_read _ _ _ _ _ _ B)|]. intros Y x LY Fx.
  pose proof (span_reads good _ _ _ _ _ _ (later_trans _ _ _ LX LY) (proj1 S) Fx) as Sx.
  pose proof (free_later _ _ _ (later_trans _ _ _ LW (later_trans _ _ _ LX LY)) (conj T N)) as ((Bo & _) & No).
  apply OkWrite; [exact Bo | intros J; destruct (No J) | exact (strict_fits _ _ _ _ Sx)|].
  intros Z _. apply OkReturn. exact (unit_strict Z).
Qed.
(* What is read through the pointer out of a cell that is not lax is strict. *)
Lemma reads_ok : forall W g c, ok_place W g c -> tight W c -> ok_cmd W g Strict (reads c).
Proof.
  intros W g c P T. apply OkLoad; [exact P|]. intros W' w LW F.
  destruct w as [k z|e z|s|c0 fs|t xs|t o|t e ok u|u|j u|o|o|ord kt vt rows|[q|]|q|q fi co|q j|c0|xs| | |k];
    try apply OkStuck.
  destruct (tight_reads _ _ _ _ _ LW T F) as (_ & A). pose proof (A _ (nodes_self _)) as Fq. cbn [frees] in Fq.
  apply OkLoad; [exact (readable_place _ _ _ (ok_ref_readable _ _ (free_ref _ _ Fq)))|].
  intros X x LX Fx. apply OkLeave. intros Y LY. apply OkLeave. intros Z LZ. apply OkLeave. intros U LU.
  apply OkReturn.
  exact (strict_val_later _ _ _ _ (later_trans _ _ _ LY (later_trans _ _ _ LZ LU))
           (tight_reads _ _ _ _ _ LX (proj1 Fq) Fx)).
Qed.
(* The pointer to the count is kept in a cell that is not lax, and the object
   is handed to the member as a place to write through. *)
Lemma keeps_ok : forall W g o, free W o -> ok_cmd W g Strict (keeps o).
Proof.
  intros W g o Fo. apply OkBegin; [exact (pointer_strict W (count o) Fo)|]. intros W' LW.
  pose proof (later_sound _ _ LW) as Sd.
  apply OkInvoke; [reflexivity | reflexivity | exact I | |].
  - split; [|exact I]. exact (free_later _ _ _ (later_trans _ _ _ LW (later_grow _ Sd)) Fo).
  - intros X r LX _. pose proof (later_bound _ _ LX) as B. cbn in B.
    destruct (grown_plain _ _ Sd LX) as (Nh & Nl).
    apply reads_ok; (split; [cbn; lia|]); [intros _ J; destruct (Nh J) | exact Nl].
Qed.
(* The object keeps the span in a cell that is not lax. *)
Lemma holds_ok : forall W g r, ok_at good W Strict r -> ok_cmd W g Strict (holds r).
Proof.
  intros W g [s|p|p] Hr; try apply OkStuck. apply OkBegin; [exact (object_strict _ _ Hr)|]. intros W' LW.
  pose proof (later_sound _ _ LW) as Sd.
  destruct (grown_plain _ _ Sd (later_refl _ (sound_grow _ Sd))) as (Nh & Nl).
  apply keeps_ok. split; [split; [cbn; lia | exact Nl] | exact Nh].
Qed.
Lemma caller_ok : forall W g, ok_cmd W g Strict caller.
Proof.
  intros W g.
  apply (OkConstruct begins member takes gives admits fine accepts yields good W g Strict VMoved 1%positive _
           (fun b _ => Invoke 2 [RLoc b] holds)).
  - exact (moved_strict W).
  - reflexivity.
  - intros p. reflexivity.
  - intros p. exact I.
  - intros W' X r _ LX _. apply OkMember; [reflexivity | reflexivity | exact I | | exact I|].
    + left. exists (at_cell (bound W')). split; [reflexivity|]. split; [reflexivity|].
      exact (held_tight X (at_cell (bound W')) (later_sound _ _ LX) (built_held _ _ LX)).
    + intros Y x _ Hx. apply holds_ok. exact Hx.
Qed.

Lemma enter_free : forall W i args, sound W -> begins i = false -> member i = false -> admits i args ->
  ok_args good W (takes i) 0 args -> ok_cmd W None (gives i) (enter i args).
Proof.
  intros W i args Sd Hb Hm _ Ha. unfold enter, gives. unfold begins in Hb. unfold member in Hm. rewrite Hb, Hm.
  destruct (Pos.eqb_spec i 3) as [->|_]; [apply caller_ok|].
  destruct (Pos.eqb_spec i 4) as [->|_]; [|apply OkStuck].
  destruct args as [|[v|p|p] [|r rest]]; try apply OkStuck. destruct Ha as (Ho & _).
  exact (bump_ok _ _ Ho).
Qed.
Lemma enter_member_object : forall W i p rest, sound W -> begins i = false -> member i = true ->
  admits i (RLoc p :: rest) -> whole p -> tight W p -> ok_args good W (takes i) 1 rest ->
  ok_cmd W (Some (root p)) (gives i) (enter i (RLoc p :: rest)).
Proof.
  intros W i p rest _ _ Hm _ _ T _. unfold member in Hm. apply Pos.eqb_eq in Hm. subst i.
  exact (view_ok _ _ _ (conj (proj1 T) (fun _ _ => eq_refl)) T).
Qed.
Lemma enter_member_other : forall W i r rest, sound W -> begins i = false -> member i = true ->
  admits i (r :: rest) -> cell_of r = None -> ok_at good W (takes i 0) r ->
  ok_args good W (takes i) 1 rest -> ok_cmd W None (gives i) (enter i (r :: rest)).
Proof.
  intros W i r rest _ _ Hm _ _ Ho _. unfold member in Hm. apply Pos.eqb_eq in Hm. subst i.
  destruct r as [v|p|p]; [apply OkStuck | | apply OkStuck].
  exact (view_ok _ _ _ (readable_place _ _ _ (ok_ref_readable _ _ Ho)) (proj1 Ho)).
Qed.
Lemma enter_constructor : forall W c p, sound W -> begins c = true -> admits c [RLoc p] ->
  whole p -> In (root p) (held W) -> ok_cmd W (Some (root p)) (gives c) (enter c [RLoc p]).
Proof.
  intros W c p Sd Hb _ _ Hin. unfold begins in Hb. apply Pos.eqb_eq in Hb. subst c.
  exact (construct_ok _ _ (proj1 Sd _ Hin)).
Qed.
Lemma open_fine : forall W f args, sound W -> fine W f -> ok_args good W (accepts f) 0 args ->
  ok_cmd W None (yields f) (open f args).
Proof. intros W f args _ _ _. apply OkReturn. exact (proj1 (unit_strict W)). Qed.

(* No run of the caller goes astray, from any ok store. *)
Theorem caller_sane : forall E s L es y, sound (World (next s) [] L) -> ok_store good (World (next s) [] L) s ->
  runs E enter open (Running (Invoke 3 [] Return) [] s) es y ->
  exists G, follows E enter open begins member gives yields (Ghost (next s) [] [(None, Strict)])
              (Running (Invoke 3 [] Return) [] s) es G y /\ ~ astray begins G y.
Proof.
  intros E s L es y Sd Hs R.
  exact (starts_sane E enter open begins member takes gives admits fine accepts yields good good_get good_set
           enter_free enter_member_object enter_member_other enter_constructor open_fine
           3 [] s L es y eq_refl eq_refl I Sd Hs I R).
Qed.
(* And every cell of every state of such a run keeps a good value. *)
Theorem caller_good : forall E s L es y t a d, sound (World (next s) [] L) ->
  ok_store good (World (next s) [] L) s -> runs E enter open (Running (Invoke 3 [] Return) [] s) es y ->
  store_of y = Some t -> lookup a (memory t) = Some d -> good (contents d).
Proof.
  intros E s L es y t a d Sd Hs R St Lk.
  destruct (clean_runs E enter open begins member takes gives admits fine accepts yields good good_get good_set
              enter_free enter_member_object enter_member_other enter_constructor open_fine _ _ _ R _
              (clean_starts begins member takes gives admits fine accepts yields good
                 3 [] s L eq_refl eq_refl I Sd Hs I)) as (G & _ & C).
  exact (clean_good begins member takes gives admits fine accepts yields good _ _ _ _ _ C St Lk).
Qed.

(* The object is strict although the base of its span is the whole place of a
   held cell, which is no place to write through. *)
Example object_kept : strict_val good (World 1 [0] []) (object (VSpan (at_cell 0) 0 1)) /\
  ~ free (World 1 [0] []) (at_cell 0).
Proof.
  split.
  - apply object_strict, span_tight. split; [cbn; lia | intros []].
  - intros (_ & N). exact (N (or_introl eq_refl)).
Qed.
(* An iterator at the base of that span would keep the whole place of the held
   cell, which no value may. The machine makes no iterator of a span; one of
   the buffer itself is made by a load of its whole place, so under the grant
   only, and is a result or an argument in no mode. *)
Example iterator_refused : forall i m, ~ ok_at good (World 1 [0] []) m (RVal (VIter (at_cell 0) i)).
Proof.
  intros i m H. assert (K : kept (World 1 [0] []) (VIter (at_cell 0) i)).
  { destruct m; [destruct H | exact (proj1 H) | exact (proj1 (proj1 H)) | exact (proj1 (proj1 H))]. }
  destruct (K _ (nodes_self _)) as (_ & N). exact (N eq_refl (or_introl eq_refl)).
Qed.
(* The member may read through the span and may not write through it: with
   the element written in place of the count it is refused, in a world where
   its object keeps a span over a held cell. *)
Definition scribble (o : place) : command :=
  Load (views o) (fun s => match s with
                           | VSpan b f _ => Part b (PIdx (f + 0)) (fun q => Write false q VUnit (Return (RVal VUnit)))
                           | _ => Stuck NativeUnrTarget.Library
                           end).
Example scribble_refused : ~ ok_cmd (World 2 [0] []) None Strict (scribble (at_cell 1)).
Proof.
  assert (Sd : sound (World 2 [0] [])).
  { split; [|split]; cbn; [intros a [<-|[]]; lia | intros a [] | intros a _ []]. }
  intros C.
  assert (F : fits good (World 2 [0] []) 1 (VSpan (at_cell 0) 0 1)).
  { apply strict_fits, span_tight. split; [cbn; lia | intros []]. }
  pose proof (ok_load_next begins member takes gives admits fine accepts yields good _ _ _ _ _ C _ _
                (later_refl _ Sd) F) as Cp. cbv beta iota in Cp.
  exact (part_write_refused begins member takes gives admits fine accepts yields good
           (World 2 [0] []) None Strict (at_cell 0) (PIdx (0 + 0)) false VUnit (fun _ => Return (RVal VUnit))
           Sd (or_introl eq_refl) (fun e => ltac:(discriminate e)) Cp).
Qed.

(* And the caller has a run to the end: the member of the second class has
   written the element of the buffer to the count, which the caller reads
   through the pointer it kept. *)
Example caller_returns : forall E, exists es G t,
  follows E enter open begins member gives yields (Ghost 0 [] [(None, Strict)])
    (Running (Invoke 3 [] Return) [] (State [] 0)) es G (Stopped (Returned t (RVal (VSize 7)))) /\ objects G = [0].
Proof.
  intros E. eexists. eexists. eexists. split.
  - repeat (eapply (FollowsNext _ _ _ _ _ _ _ 0); [reflexivity|]). apply FollowsRest.
  - reflexivity.
Qed.
End Builder.
