(* The members of ordered_table.hpp that put a row into a table or take one
   out, run from the text on the table machine: try_emplace (136), emplace
   (137), operator[] (138) and erase (139).

   The first three call insert (NativeUnrTableInsert.insert_walk) on the root
   and make their answer of its answer, so each is said as insert is said
   (`puts`): the key is there, a comparison threw, the storage of the row was
   refused, or the run stands where the row is made and the caller is given
   the way from every end of that to the end of the member (`ascends`, with
   the tree grown by the row). Nothing else is asked of the caller than
   insert asks.

   A key or a mapped value that is a prvalue is a temporary of the member,
   begun before anything else and ended last: `code_136_value`,
   `code_137_key_value` and `code_137_value` say so as equations of programs,
   and the theorems are for arguments that are objects. The temporary is then
   an automatic object of the caller's part of the store (A, below n).

   erase(key) is remove on the root with its answer made a bool
   (`erase_as_remove`); `erase_does` is that with what remove leaves
   (NativeUnrTableRemove.remove_holds). It says of the storage after it that
   its names are those before without the first cell of the node's name; where
   the names are apart (NativeUnrTableNames.numbered) the node is gone
   (NativeUnrTableRemove.spine_gone).

   The key's place. Under std::less a member reads the key at every
   comparison and nothing runs between the reads: client code's part of the
   store is the one the member began with, but for its clock when a row is
   asked (`fetch_clock`). So the place may be the caller's own object as it
   lies, passed without a mark, and the statements ask what it holds only
   for that part. Under an order of the program they ask it for every part,
   since a comparison is client code.

   Place under the M7 theorem: these and NativeUnrTableRead are what a host
   runs for the map operations of NativeUnrLibrary (emplace, try_emplace, [],
   erase, find, iteration). Where the program orders the map, the library asks
   for the row after the search and before the row is made (compared_emplace),
   as the text does. Under std::less two forms differ: map_emplace makes the
   key and the mapped value before it asks for the row, and map_erase gives
   the number of the rows it took out where the text gives a bool. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals
  NativeUnrTableRead NativeUnrTableHeights NativeUnrTableRotate NativeUnrTableRebalance NativeUnrTableInsert.
From CppL Require NativeUnrBufferLogic NativeUnrTableRemove.
Import ListNotations.
Local Open Scope list_scope.

Local Abbreviation tshape := NativeKernelOrderedTableHeights.shape.
Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).

(* ------------------------------------------------------------------------ *)
(* The answers. *)

(* What try_emplace and emplace return: the iterator at the node of the key and whether the node is new. *)
Definition emplaced (p : option place) (z : Z) : value :=
  VObj s_pair [(s_first, iterator_at p); (s_second, VInt KBool z)].
(* What operator[] returns: the mapped value in the row of the key. *)
Definition mapped_spot (c : nat) : spot := Slot (member (member (at_cell c) s_row) s_second).

Lemma initialize_emplaced : forall batch p z (k : value -> tcommand), (z = 0 \/ z = 1)%Z ->
  initialize kernel_shape kernel_layout batch (RPair (RClass 26%positive) (RInt KBool))
    (VInit [iterator_at p; VInt KBool z]) k = k (emplaced p z).
Proof. intros batch p z k [-> | ->]; reflexivity. Qed.
Lemma into_own_emplaced : forall batch p z (k : value -> tcommand), (z = 0 \/ z = 1)%Z ->
  into_own kernel_shape kernel_layout batch (RPair (RClass 26%positive) (RInt KBool)) (HVal (emplaced p z)) k
  = k (emplaced p z).
Proof. intros batch p z k [-> | ->]; reflexivity. Qed.
(* A flag read from an object: its copy asks for nothing. *)
Lemma reach_obtain_own_flag : forall (E : platform) enter batch l z k K h (R : list note -> tconfig -> Prop),
  spot_fetch h l = Some (VInt KBool z) ->
  reach E enter (TRunning (k (VInt KBool z)) K h) (fun ns => R (looked l (VInt KBool z) ++ ns)) ->
  reach E enter (TRunning (obtain_own kernel_shape batch (HLoc l) k) K h) R.
Proof.
  intros E enter batch l z k K h R Fe H. cbv beta iota delta [obtain_own sequel load].
  eapply reach_load; [exact Fe | reflexivity |]. destruct batch; exact H.
Qed.

(* A prvalue argument is a temporary of the member. *)
Lemma code_136_value : forall batch T o l v rest k,
  code_136 batch T o l (HVal v) rest k
  = TBegin v (fun p => code_136 batch T o l (HMove (Auto p)) rest (fun a => TLeave (k a))).
Proof. reflexivity. Qed.
Lemma code_137_key_value : forall batch T o l kv v k,
  code_137 batch T o l (HVal kv) v k
  = TBegin kv (fun p => code_137 batch T o l (HMove (Auto p)) v (fun a => TLeave (k a))).
Proof. intros batch T o l kv v k. destruct v; reflexivity. Qed.
Lemma code_137_value : forall batch T o l key ks vv k, key = HLoc ks \/ key = HMove ks ->
  code_137 batch T o l key (HVal vv) k
  = TBegin vv (fun p => code_137 batch T o l key (HMove (Auto p)) (fun a => TLeave (k a))).
Proof. intros batch T o l key ks vv k [-> | ->]; reflexivity. Qed.
(* emplace with both arguments objects: try_emplace of them. *)
Lemma code_137_located : forall batch T o l key v k ks vs,
  key = HLoc ks \/ key = HMove ks -> v = HLoc vs \/ v = HMove vs ->
  code_137 batch T o l key v k =
  TPeek l (fun a =>
    match a with
    | VObj d _ => if same_class 24%positive d then TCall batch T 136 [HLoc l; key; v]
                  else fun _ : hrv -> tcommand => TStuck Access
    | _ => fun _ : hrv -> tcommand => TStuck Access
    end (fun a0 => o_into o (RPair (RClass 26%positive) (RInt KBool)) a0 (fun a1 => k (HVal a1)))).
Proof. intros batch T o l key v k ks vs [-> | ->] [-> | ->]; reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(* Tactics. *)
Ltac mine2 :=
  lazymatch goal with
  | |- reach _ _ (TRunning ?c _ _) _ =>
      lazymatch c with
      | obtain_own _ _ (HLoc _) _ => eapply reach_obtain_own_flag; [fetches2 |]
      | initialize _ _ _ (RPair (RClass _) (RInt KBool)) (VInit [_; VInt KBool 0%Z]) _ =>
          rewrite (initialize_emplaced _ _ 0%Z _ (or_introl eq_refl))
      | initialize _ _ _ (RPair (RClass _) (RInt KBool)) (VInit [_; VInt KBool 1%Z]) _ =>
          rewrite (initialize_emplaced _ _ 1%Z _ (or_intror eq_refl))
      | into_own _ _ _ (RPair (RClass _) (RInt KBool)) (HVal (emplaced _ 0%Z)) _ =>
          rewrite (into_own_emplaced _ _ 0%Z _ (or_introl eq_refl))
      | into_own _ _ _ (RPair (RClass _) (RInt KBool)) (HVal (emplaced _ 1%Z)) _ =>
          rewrite (into_own_emplaced _ _ 1%Z _ (or_intror eq_refl))
      end
  end; tidy.
Ltac step2 := first [mine2 | step1].
Ltac ostep2 := first
  [ eapply opens_quiet; [let R0 := fresh "R0" in let H0 := fresh "H0" in intros R0 H0; step2; exact H0 |]
  | eapply opens_onward; [let R0 := fresh "R0" in let H0 := fresh "H0" in intros R0 H0; step2; exact H0 |] ]; tidy.
Ltac osteps2 := repeat ostep2.
(* The call of the iterator's constructor on a member of an automatic object. *)
Ltac iterates :=
  eapply opens_called_twp;
    [ apply enters_121
    | apply iterator_does; right; eexists; split; [reflexivity|]; split; [cbn; lia|]; split; [reflexivity|]; fetches2
    | ];
  let ns := fresh "ns" in let h' := fresh "h'" in let x := fresh "x" in let Ag := fresh "Ag" in
  intros ns h' x (-> & Ag & ->);
  let n' := fresh "n'" in let Le := fresh "Le" in
  destruct (aged_inv _ _ _ _ _ _ _ Ag) as (n' & Le & ->); clear Ag; tidy.
(* try_emplace after insert has returned: the iterator and the flag. *)
Ltac emplaces := tidy; osteps2; iterates; osteps2.
(* operator[] after insert has returned: the mapped value of the node. *)
Ltac subscripts := tidy; osteps2; cbv beta iota delta [flagged field_get s_first s_second Pos.eqb]; tidy.

(* What a place holds does not depend on the clock of client code. *)
Lemma fetch_clock : forall C n' A B op q l,
  spot_fetch (HStore (State (memory C) n') A B op q) l = spot_fetch (HStore C A B op q) l.
Proof. intros C n' A B op q l. induction l as [p|p|p|l IH]; cbn [spot_fetch autos blocks client memory]; auto. Qed.

Section Members.
Variable E : platform.
Variable T : instance.

(* What a member does that looks for a key from the root and puts a row where
   it finds none, said for its caller as insert_walk says it of insert:
   `found a` is what the member gives where the key is in node a, `made b`
   where the new node is b, and `row` is the program that makes the row. *)
Definition puts (C : state) (A : list (nat * cell)) (n : nat) (B : list (nat * cell)) (m op q : nat)
    (ks : spot) (X : option value -> Prop) (cq gq : nat) (cc : sym) (pre post : list (sym * value)) (f : sym)
    (p : option nat) (t : tree) (found made : nat -> hrv) (row : tprog value) (prog : tprog hrv) : Prop :=
  forall C1 J n1 k K (R : list mark -> tconfig -> Prop),
  (i_order T = None -> C1 = C) -> Forall (fun x : nat * cell => n <= fst x) J -> n <= n1 ->
  (forall ms i a C2 n2, descent ks X t ms i (Some a) -> (i_order T = None -> C2 = C) -> n1 <= n2 ->
     opens E kernel_table T (TRunning (k (found a)) K (HStore C2 (State (J ++ A) n2) (State B m) op q))
       (fun ms' => R (ms ++ ms'))) ->
  (forall ms e C2 n2, refused ks X t ms e -> i_order T <> None -> n1 <= n2 ->
     opens E kernel_table T (TUnwound e K (HStore C2 (State (J ++ A) n2) (State B m) op q))
       (fun ms' => R (ms ++ ms'))) ->
  (forall ms i C2 n2 e, descent ks X t ms i None -> (i_order T = None -> C2 = C) -> n1 <= n2 ->
     serve E (next C2) 0 (row_need T) = Some e ->
     opens E kernel_table T
       (TUnwound e K (HStore (State (memory C2) (S (next C2))) (State (J ++ A) n2) (State B m) op q))
       (fun ms' => R ((ms ++ [Note (Acquired (next C2) (row_need T) (Some e))]) ++ ms'))) ->
  (forall ms i C2 J1 n2 k1 K1, descent ks X t ms i None -> (i_order T = None -> C2 = C) ->
     serve E (next C2) 0 (row_need T) = None -> Forall (fun x : nat * cell => n <= fst x) J1 -> n <= n2 ->
     ascends E T made B cq gq cc pre post f p t J n1 i k K J1 n2 k1 K1 ->
     R (ms ++ [Note (Acquired (next C2) (row_need T) None)])
       (TRunning (row k1) K1 (HStore (State (memory C2) (S (next C2))) (State (J1 ++ A) n2) (State B m) op q))) ->
  opens E kernel_table T (TRunning (prog k) K (HStore C1 (State (J ++ A) n1) (State B m) op q)) R.

(* The way to the end of a function, carried to the end of its caller: the
   caller goes on from the answer without a record and with the store as it
   was but for names of automatic objects, and lets an exception pass. *)
Lemma ascends_onward : forall ans0 ans B cq gq cc pre post f p t J n1 i k0 K0 k K J1 n2 k1 K1,
  ascends E T ans0 B cq gq cc pre post f p t J n1 i k0 K0 J1 n2 k1 K1 ->
  (forall b C' Au n' Bs op' q', n1 <= n' ->
     opens E kernel_table T (TRunning (k0 (ans0 b)) K0 (HStore C' (State Au n') Bs op' q'))
       (fun ms y => ms = [] /\ exists n'', n' <= n'' /\
          y = TRunning (k (ans b)) K (HStore C' (State Au n'') Bs op' q'))) ->
  (forall e h, opens E kernel_table T (TUnwound e K0 h) (fun ms y => ms = [] /\ y = TUnwound e K h)) ->
  ascends E T ans B cq gq cc pre post f p t J n1 i k K J1 n2 k1 K1.
Proof.
  intros ans0 ans B cq gq cc pre post f p t J n1 i k0 K0 k K J1 n2 k1 K1 G Nrm Thw h2 A2 x Ea Hn Fr Bl.
  eapply opens_then; [exact (G h2 A2 x Ea Hn Fr Bl)|].
  intros ms y (-> & h' & r & -> & Gr). cbn [app]. unfold grown in Gr.
  destruct Gr as (Ec & Eo & Eq & Em & Le & Gr). destruct h' as [C' [Au n'] Bs op' q'].
  cbn [client operation asked autos memory next blocks] in Ec, Eo, Eq, Em, Le, Gr.
  destruct x as [row|e].
  - destruct Gr as (-> & Rest). cbn [lands].
    eapply opens_mono; [exact (Nrm _ C' Au n' Bs op' q' Le)|].
    intros ms y (-> & n'' & Le2 & ->). split; [reflexivity|]. eexists _, (Normal _). split; [reflexivity|].
    unfold grown. cbn [client operation asked autos memory next blocks].
    split; [exact Ec|]. split; [exact Eo|]. split; [exact Eq|]. split; [exact Em|]. split; [lia|].
    split; [reflexivity | exact Rest].
  - destruct Gr as (-> & Eb). cbn [lands].
    eapply opens_mono; [exact (Thw e _)|].
    intros ms y (-> & ->). split; [reflexivity|]. eexists _, (Thrown e). split; [reflexivity|].
    unfold grown. cbn [client operation asked autos memory next blocks].
    repeat split; first [assumption | reflexivity].
Qed.

(* How the caller goes on from where the row is made: it runs the row by what
   it knows of it there (W), shows of each end that the automatic objects
   begun since are as they were, that the holder and the nodes of the tree
   are, and that new names are fresh, and takes the member's end with the
   tree grown. A row that is made is a pair of a key and a mapped value. *)
Lemma ascends_row : forall ans B cq gq cc pre post f p t J n1 i k K J1 n2 k1 K1 (row : tprog value) h1
    (Q : list mark -> hstore -> ending value -> Prop) (R : list mark -> tconfig -> Prop),
  ascends E T ans B cq gq cc pre post f p t J n1 i k K J1 n2 k1 K1 ->
  otwp E kernel_table T row h1 Q ->
  (forall ms h2 r, Q ms h2 r -> exists A2 (x : ending (value * value)),
     r = match x with Normal e => Normal (VPair (fst e) (snd e)) | Thrown e => Thrown e end /\
     memory (autos h2) = J1 ++ A2 /\ n2 <= next (autos h2) /\
     (forall a, In a (cq :: cells t) -> lookup a (memory (blocks h2)) = lookup a B) /\
     below (next (blocks h2)) (memory (blocks h2)) /\
     forall h' r', grown ans cq gq cc pre post f p t J n1 i h2 A2 x h' r' ->
       opens E kernel_table T (lands k K h' r') (fun ms' => R (ms ++ ms'))) ->
  opens E kernel_table T (TRunning (row k1) K1 h1) R.
Proof.
  intros ans B cq gq cc pre post f p t J n1 i k K J1 n2 k1 K1 row h1 Q R G W Post.
  eapply opens_otwp; [exact W|]. intros ms h2 r HQ.
  destruct (Post ms h2 r HQ) as (A2 & x & -> & Ea & Hn & Fr & Bl & Next).
  apply (opens_then E kernel_table T _
           (fun ms' y' => ms' = [] /\ exists h' r',
              y' = lands k K h' r' /\ grown ans cq gq cc pre post f p t J n1 i h2 A2 x h' r')).
  - destruct x as [e|e]; [exact (G h2 A2 (Normal e) Ea Hn Fr Bl) | exact (G h2 A2 (Thrown e) Ea Hn Fr Bl)].
  - intros ms' y (-> & h' & r' & -> & Gr). exact (Next h' r' Gr).
Qed.

(* insert, in these words. *)
Theorem insert_puts : forall C A n B m op q ks key rest (X : option value -> Prop) c z,
  (key = HLoc ks \/ key = HMove ks) -> outer n ks ->
  (forall C', (i_order T = None -> C' = C) -> X (spot_fetch (HStore C' (State A n) (State B m) op q) ks)) ->
  (i_order T = None ->
     spot_fetch (HStore C (State A n) (State B m) op q) ks = Some (VInt c z) /\ is_seen ks = false) ->
  forall u cq gq cc pre post f p,
  lookup cq B = Some (Cell gq (holder cc pre post f (owner_of u))) -> apart f pre ->
  nodes_in B p u -> NoDup (cq :: cells u) -> heights_ok u -> avl_balanced (tshape u) -> (depth u < 2 ^ 28)%Z ->
  (i_order T = None -> kinded c u) ->
  puts C A n B m op q ks X cq gq cc pre post f p u
    (fun a => HVal (answer_pair a false)) (fun b => HVal (answer_pair b true)) (row_of false T key rest)
    (code_117 false T (kernel_ops false T) (Slot (member (at_cell cq) f)) (HVal (VPtr (option_map at_cell p)))
       key rest).
Proof.
  intros C A n B m op q ks key rest X c z Hkey Out HX NatK u cq gq cc pre post f p Lq Ap Nu ND Hh Av Dp Ku.
  unfold puts.
  exact (insert_walk E T C A n B m op q ks key rest X c z Hkey Out HX NatK u cq gq cc pre post f p
           Lq Ap Nu ND Hh Av Dp Ku).
Qed.

(* try_emplace(key, args...): insert at the root; the answer is the iterator
   at the node and whether it is new. *)
Theorem try_emplace_puts : forall C A n B m op q ks key rest (X : option value -> Prop) c z,
  (key = HLoc ks \/ key = HMove ks) -> outer n ks ->
  (forall C', (i_order T = None -> C' = C) -> X (spot_fetch (HStore C' (State A n) (State B m) op q) ks)) ->
  (i_order T = None ->
     spot_fetch (HStore C (State A n) (State B m) op q) ks = Some (VInt c z) /\ is_seen ks = false) ->
  forall t cq gq,
  lookup cq B = Some (Cell gq (table_object t)) -> nodes_in B None t -> NoDup (cq :: cells t) ->
  heights_ok t -> avl_balanced (tshape t) -> (depth t < 2 ^ 28)%Z -> (i_order T = None -> kinded c t) ->
  puts C A n B m op q ks X cq gq s_table [] [] s_root None t
    (fun a => HVal (emplaced (Some (at_cell a)) 0)) (fun b => HVal (emplaced (Some (at_cell b)) 1))
    (row_of false T key rest) (code_136 false T (kernel_ops false T) (Slot (at_cell cq)) key rest).
Proof.
  intros C A n B m op q ks key rest X c z Hkey Out HX NatK t cq gq Lq Nt ND Hh Av Dp Ku
    C1 J n1 k K R HC HJ Hn Fin Thr Deny Park.
  (* The two programs differ in how the name `key` is bound, which the rest does not read: each is run. *)
  assert (Hk : key = HLoc ks \/ key = HMove ks) by exact Hkey.
  destruct Hkey as [Ek | Ek]; subst key;
    (unfold code_136; open; cbn [member_spot]; rewrite ?splice_nil;
     (eapply opens_quiet; [intros R0 H0; apply reach_call; exact H0|]); rewrite enters_117;
     apply (insert_walk E T C A n B m op q ks _ rest X c z Hk Out HX NatK t cq gq s_table [] [] s_root None
              Lq (Forall_nil _) Nt ND Hh Av Dp Ku C1 J n1 TReturn (TCaller _ :: K) R HC HJ Hn);
     [ intros ms i a C2 n2 D HC2 Le; emplaces; apply (Fin ms i a C2 _ D HC2); lia
     | intros ms e C2 n2 Rf Hn0 Le; tidy; osteps2; exact (Thr ms e C2 n2 Rf Hn0 Le)
     | intros ms i C2 n2 e D HC2 Le Sv; tidy; osteps2; exact (Deny ms i C2 n2 e D HC2 Le Sv)
     | intros ms i C2 J1 n2 k1 K1 D HC2 Sv HJ1 Hn2 G; apply (Park ms i C2 J1 n2 k1 K1 D HC2 Sv HJ1 Hn2);
       apply (ascends_onward _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G);
       [ intros b C' Au n' Bs op' q' Le; emplaces;
         apply OHere; split; [reflexivity|]; eexists; split; [|reflexivity]; lia
       | intros e h; tidy; osteps2; apply OHere; split; reflexivity ] ]).
Qed.

(* emplace(key, value): try_emplace of them. *)
Theorem emplace_puts : forall C A n B m op q ks key vs v (X : option value -> Prop) c z,
  (key = HLoc ks \/ key = HMove ks) -> (v = HLoc vs \/ v = HMove vs) -> outer n ks ->
  (forall C', (i_order T = None -> C' = C) -> X (spot_fetch (HStore C' (State A n) (State B m) op q) ks)) ->
  (i_order T = None ->
     spot_fetch (HStore C (State A n) (State B m) op q) ks = Some (VInt c z) /\ is_seen ks = false) ->
  forall t cq gq,
  lookup cq B = Some (Cell gq (table_object t)) -> nodes_in B None t -> NoDup (cq :: cells t) ->
  heights_ok t -> avl_balanced (tshape t) -> (depth t < 2 ^ 28)%Z -> (i_order T = None -> kinded c t) ->
  puts C A n B m op q ks X cq gq s_table [] [] s_root None t
    (fun a => HVal (emplaced (Some (at_cell a)) 0)) (fun b => HVal (emplaced (Some (at_cell b)) 1))
    (row_of false T key [v]) (code_137 false T (kernel_ops false T) (Slot (at_cell cq)) key v).
Proof.
  intros C A n B m op q ks key vs v X c z Hkey Hv Out HX NatK t cq gq Lq Nt ND Hh Av Dp Ku
    C1 J n1 k K R HC HJ Hn Fin Thr Deny Park.
  rewrite (code_137_located false T (kernel_ops false T) (Slot (at_cell cq)) key v k ks vs Hkey Hv). open.
  ogo1.
  eapply opens_quiet; [intros R0 H0; apply reach_call; exact H0|]. rewrite enters_136.
  apply (try_emplace_puts C A n B m op q ks key [v] X c z Hkey Out HX NatK t cq gq Lq Nt ND Hh Av Dp Ku
           C1 J n1 TReturn (TCaller _ :: K) R HC HJ Hn).
  - intros ms i a C2 n2 D HC2 Le. tidy. osteps2. exact (Fin ms i a C2 n2 D HC2 Le).
  - intros ms e C2 n2 Rf Hn0 Le. tidy. osteps2. exact (Thr ms e C2 n2 Rf Hn0 Le).
  - intros ms i C2 n2 e D HC2 Le Sv. tidy. osteps2. exact (Deny ms i C2 n2 e D HC2 Le Sv).
  - intros ms i C2 J1 n2 k1 K1 D HC2 Sv HJ1 Hn2 G. apply (Park ms i C2 J1 n2 k1 K1 D HC2 Sv HJ1 Hn2).
    apply (ascends_onward _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G).
    + intros b C' Au n' Bs op' q' Le. tidy. osteps2.
      apply OHere. split; [reflexivity|]. eexists. split; [|reflexivity]. lia.
    + intros e h. tidy. osteps2. apply OHere. split; reflexivity.
Qed.

(* table[key]: insert at the root with no argument for the mapped value; the
   answer is the mapped value of the node, there before or new. *)
Theorem subscript_puts : forall C A n B m op q ks (X : option value -> Prop) c z,
  outer n ks ->
  (forall C', (i_order T = None -> C' = C) -> X (spot_fetch (HStore C' (State A n) (State B m) op q) ks)) ->
  (i_order T = None ->
     spot_fetch (HStore C (State A n) (State B m) op q) ks = Some (VInt c z) /\ is_seen ks = false) ->
  forall t cq gq,
  lookup cq B = Some (Cell gq (table_object t)) -> nodes_in B None t -> NoDup (cq :: cells t) ->
  heights_ok t -> avl_balanced (tshape t) -> (depth t < 2 ^ 28)%Z -> (i_order T = None -> kinded c t) ->
  puts C A n B m op q ks X cq gq s_table [] [] s_root None t
    (fun a => HLoc (mapped_spot a)) (fun b => HLoc (mapped_spot b))
    (row_of false T (HLoc ks) []) (code_138 false T (kernel_ops false T) (Slot (at_cell cq)) ks).
Proof.
  intros C A n B m op q ks X c z Out HX NatK t cq gq Lq Nt ND Hh Av Dp Ku
    C1 J n1 k K R HC HJ Hn Fin Thr Deny Park.
  unfold code_138. cbn [member_spot].
  eapply opens_quiet; [intros R0 H0; apply reach_call; exact H0|]. rewrite enters_117.
  apply (insert_walk E T C A n B m op q ks (HLoc ks) [] X c z (or_introl eq_refl) Out HX NatK
           t cq gq s_table [] [] s_root None
           Lq (Forall_nil _) Nt ND Hh Av Dp Ku C1 J n1 TReturn (TCaller _ :: K) R HC HJ Hn).
  - intros ms i a C2 n2 D HC2 Le. subscripts. exact (Fin ms i a C2 n2 D HC2 Le).
  - intros ms e C2 n2 Rf Hn0 Le. tidy. osteps2. exact (Thr ms e C2 n2 Rf Hn0 Le).
  - intros ms i C2 n2 e D HC2 Le Sv. tidy. osteps2. exact (Deny ms i C2 n2 e D HC2 Le Sv).
  - intros ms i C2 J1 n2 k1 K1 D HC2 Sv HJ1 Hn2 G. apply (Park ms i C2 J1 n2 k1 K1 D HC2 Sv HJ1 Hn2).
    apply (ascends_onward _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G).
    + intros b C' Au n' Bs op' q' Le. subscripts.
      apply OHere. split; [reflexivity|]. eexists. split; [|reflexivity]. lia.
    + intros e h. tidy. osteps2. apply OHere. split; reflexivity.
Qed.

(* erase(key): remove on the root, with its answer made a bool. *)
Theorem erase_as_remove : forall batch h cq key (Q : list mark -> hstore -> ending hrv -> Prop),
  otwp E kernel_table T (code_119 batch T (kernel_ops batch T) (Slot (member (at_cell cq) s_root)) key) h
    (fun ms h' x => match x with
                    | Normal r => exists b, r = HVal (VBool b) /\ Q ms h' (Normal (HVal (VBool b)))
                    | Thrown e => Q ms h' (Thrown e)
                    end) ->
  otwp E kernel_table T (code_139 batch T (kernel_ops batch T) (Slot (at_cell cq)) key) h Q.
Proof.
  intros batch h cq key Q W k K. unfold code_139. open. cbn [member_spot].
  eapply opens_called; [apply enters_119 | exact W |].
  intros ms h' r HQ. destruct r as [r|e]; cbn [lands].
  - destruct HQ as (b & -> & HQ). tidy. ogo1.
    apply OHere. exists h', (Normal (HVal (VBool b))). split; [destruct b; reflexivity|].
    rewrite app_nil_r. exact HQ.
  - apply OHere. exists h', (Thrown e). split; [reflexivity|]. rewrite app_nil_r. exact HQ.
Qed.

(* erase(key), from what remove does. *)
Theorem erase_does : forall batch C A n B m op q cq gq t key (X : option value -> Prop),
  lookup cq B = Some (Cell gq (table_object t)) -> nodes_in B None t -> NoDup (cq :: cells t) ->
  heights_ok t -> avl_balanced (tshape t) -> (depth t < 2 ^ 28)%Z ->
  (forall C', (i_order T = None -> C' = C) -> X (spot_fetch (HStore C' (State A n) (State B m) op q) key)) ->
  (i_order T = None -> exists c z,
     spot_fetch (HStore C (State A n) (State B m) op q) key = Some (VInt c z) /\
     is_seen key = false /\ kinded c t) ->
  Forall (fun row => inert E (fst row) /\ inert E (snd row)) (rows t) ->
  otwp E kernel_table T (code_139 batch T (kernel_ops batch T) (Slot (at_cell cq)) key)
    (HStore C (State A n) (State B m) op q)
    (fun ms h' x =>
       memory (autos h') = A /\ n <= next (autos h') /\ operation h' = op /\ asked h' = q /\
       (i_order T = None -> client h' = C) /\ next (blocks h') = m /\
       match x with
       | Normal r => exists i found, descent key X t ms i found /\
           match found with
           | None => r = HVal (VBool false) /\ memory (blocks h') = B
           | Some a => r = HVal (VBool true) /\ exists t',
               lookup cq (memory (blocks h')) = Some (Cell gq (table_object t')) /\
               nodes_in (memory (blocks h')) None t' /\
               rows t' = firstn i (rows t) ++ skipn (S i) (rows t) /\
               Permutation (a :: cells t') (cells t) /\ map fst (memory (blocks h')) = map fst (drop a B) /\
               touches (cq :: cells t) B (memory (blocks h')) /\
               heights_ok t' /\ avl_balanced (tshape t') /\ (depth t - 1 <= depth t' <= depth t)%Z
           end
       | Thrown e => refused key X t ms e /\ memory (blocks h') = B
       end).
Proof.
  intros batch C A n B m op q cq gq t key X Lq Nt ND Hh Av Dp HX NatK In.
  apply erase_as_remove.
  eapply otwp_mono;
    [exact (NativeUnrTableRemove.remove_holds E batch T A n B m op q key X t C cq gq s_table [] [] s_root None
              Lq (Forall_nil _) Nt ND Hh Av Dp HX NatK In)|].
  intros ms h' x (Ea & Le & Eo & Eq & Ec & Em & Hx). destruct x as [r|e].
  - destruct Hx as (i & found & D & Hf). destruct found as [a|].
    + destruct Hf as (-> & Ht). exists true. split; [reflexivity|].
      repeat (split; [assumption|]). exists i, (Some a). split; [exact D|]. split; [reflexivity | exact Ht].
    + destruct Hf as (-> & Eb). exists false. split; [reflexivity|].
      repeat (split; [assumption|]). exists i, None. split; [exact D|]. split; [reflexivity | exact Eb].
  - repeat (split; [assumption|]). exact Hx.
Qed.

(* ------------------------------------------------------------------------ *)
(* One member whole, for a table under std::less: table[key] where the key
   is an integer in an object that is read without a record (the caller's
   own object as it lies: nothing runs between the reads) and the mapped
   type has a value to begin with. The row is made without a record,
   so the way from where the row is made (`ascends_row`) is taken here and
   the member is said as a contract. It shows that the four cases of `puts`
   close to one statement where the row is known. *)
Lemma row_blank : forall h ks c z v0, i_key T = RInt c -> in_kind c z = true ->
  blank kernel_layout 8 (i_value T) = Some v0 -> is_seen ks = false ->
  spot_fetch h ks = Some (VInt c z) ->
  twp E kernel_table (row_of false T (HLoc ks) []) h
    (fun ns h' r => ns = [] /\ h' = h /\ r = Normal (VPair (VInt c z) v0)).
Proof.
  intros h ks c z v0 Ek In Bk Unseen Fe k K. unfold row_of, mapped. rewrite Ek, Bk.
  cbv beta iota delta [sequel into initialize given done unwinding delete].
  eapply reach_obtain_int; [exact Fe|]. unfold looked. rewrite Unseen. cbn [app].
  change (coerce kernel_layout conversion_depth (RInt c) (VInt c z)) with (Some (VInt c (convert c z))).
  rewrite (convert_in_kind _ _ In). cbv beta iota. go.
  returns. repeat split.
Qed.

Theorem subscript_natural : forall C A n B m op q ks c z v0 t cq gq,
  i_order T = None -> i_key T = RInt c -> in_kind c z = true ->
  blank kernel_layout 8 (i_value T) = Some v0 ->
  outer n ks -> is_seen ks = false ->
  spot_fetch (HStore C (State A n) (State B m) op q) ks = Some (VInt c z) ->
  lookup cq B = Some (Cell gq (table_object t)) -> nodes_in B None t -> NoDup (cq :: cells t) ->
  heights_ok t -> avl_balanced (tshape t) -> (depth t < 2 ^ 28)%Z -> kinded c t -> below m B ->
  otwp E kernel_table T (code_138 false T (kernel_ops false T) (Slot (at_cell cq)) ks)
    (HStore C (State A n) (State B m) op q)
    (fun ms h' x =>
       operation h' = op /\ asked h' = q /\ memory (autos h') = A /\ n <= next (autos h') /\
       exists ms0 i f, descent ks (fun o => o = Some (VInt c z)) t ms0 i f /\
       match f with
       | Some a => ms = ms0 /\ client h' = C /\ blocks h' = State B m /\ x = Normal (HLoc (mapped_spot a))
       | None => exists answer,
           ms = ms0 ++ [Note (Acquired (next C) (row_need T) answer)] /\
           client h' = State (memory C) (S (next C)) /\
           match answer with
           | Some e => x = Thrown e /\ blocks h' = State B m
           | None =>
               x = Normal (HLoc (mapped_spot m)) /\ next (blocks h') = S m /\
               map fst (memory (blocks h')) = m :: map fst B /\
               touches (m :: cq :: cells t) B (memory (blocks h')) /\
               exists t', lookup cq (memory (blocks h')) = Some (Cell gq (table_object t')) /\
                 nodes_in (memory (blocks h')) None t' /\
                 rows t' = insert_at i (VInt c z, v0) (rows t) /\ Permutation (cells t') (m :: cells t) /\
                 heights_ok t' /\ avl_balanced (tshape t') /\ height_gap (tshape t) (tshape t') 1
           end
       end).
Proof.
  intros C A n B m op q ks c z v0 t cq gq Nat Ek In Bk Out Unseen Fk Lq Nt ND Hh Av Dp Ku Bl k K.
  lazymatch goal with |- opens _ _ _ _ ?Rfin =>
    apply (opens_then E kernel_table T _
             (fun ms y => opens E kernel_table T y (fun ms' => Rfin (ms ++ ms'))));
      [|intros ms y H; exact H] end.
  apply (subscript_puts C A n B m op q ks (fun o => o = Some (VInt c z)) c z Out
           (fun C' HC' => eq_trans (f_equal (fun Cx => spot_fetch (HStore Cx (State A n) (State B m) op q) ks)
                                      (HC' Nat)) Fk)
           (fun _ => conj Fk Unseen)
           t cq gq Lq Nt ND Hh Av Dp (fun _ => Ku) C [] n k K _ (fun _ => eq_refl) (Forall_nil _) (le_n n)).
  - intros ms i a C2 n2 D HC2 Le. pose proof (HC2 Nat) as EC. subst C2.
    apply OHere. cbv beta. apply OHere. cbv beta. rewrite !app_nil_r.
    eexists _, (Normal _). split; [reflexivity|]. cbn [operation asked autos memory next client blocks app].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Le|].
    exists ms, i, (Some a). split; [exact D|]. repeat split.
  - intros ms e C2 n2 Rf Hn0 Le. exfalso. exact (Hn0 Nat).
  - intros ms i C2 n2 e D HC2 Le Sv. pose proof (HC2 Nat) as EC. subst C2.
    apply OHere. cbv beta. apply OHere. cbv beta. rewrite !app_nil_r.
    eexists _, (Thrown e). split; [reflexivity|]. cbn [operation asked autos memory next client blocks app].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Le|].
    exists ms, i, None. split; [exact D|]. exists (Some e). repeat split.
  - intros ms i C2 J1 n2 k1 K1 D HC2 Sv HJ1 Hn2 G. pose proof (HC2 Nat) as EC. subst C2. cbv beta.
    eapply ascends_row; [exact G | apply twp_otwp; apply (row_blank _ ks c z v0 Ek In Bk Unseen) |].
    + rewrite (fetch_outer_over _ A (State B m) op q n J1 n2 ks Out HJ1), fetch_clock. exact Fk.
    + intros ms' h2 r (ns & -> & -> & -> & ->). exists A, (Normal (VInt c z, v0)).
      split; [reflexivity|]. split; [reflexivity|]. split; [apply le_n|]. split; [intros; reflexivity|].
      split; [exact Bl|]. intros h' r' Gr. unfold grown in Gr.
      cbn [client operation asked autos memory next blocks app] in Gr.
      destruct Gr as (Ec & Eo & Eq & Em & Le & -> & Nx & Sp & To & t' & Lq' & Nt' & Rw & Pm & Hh' & Av' & Gp).
      apply OHere. cbv beta. cbn [noting]. rewrite !app_nil_r.
      exists h', (Normal (HLoc (mapped_spot m))). split; [reflexivity|].
      split; [exact Eo|]. split; [exact Eq|]. split; [exact Em|]. split; [exact Le|].
      exists ms, i, None. split; [exact D|]. exists None. split; [reflexivity|]. split; [exact Ec|].
      split; [reflexivity|]. split; [exact Nx|]. split; [exact Sp|]. split; [exact To|].
      exists t'. repeat (split; [assumption|]). assumption.
Qed.
End Members.
