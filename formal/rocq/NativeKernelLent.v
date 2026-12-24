(* A caller's call of a kernel function for a Context in an element, an optional
   or an owned object.

   Trusted, by reading `lent` below and not by a proof: the function runs on
   such a Context as on an object of its own, a Context it wrote to is put back
   in its place, its definitions under a name not used before, and that ends
   every place which C++ ends.

   A place through an element, an optional or an owning pointer carries the
   generation of its cell, and a cell has one. define writes twice through
   `this`, and the first write moves the generation on, so the machine has no
   run of it for a Context at such a place, though C++ has. Nothing here
   changes the machine: `lent` stands where a caller calls the kernel, and the
   kernel function it runs is given a place without a version, as
   NativeKernelDefine.define_refines asks.

   What lies in the cell beside the Context keeps its generation, so places to
   the Context, to what holds it and to its neighbours stay. A place into its
   definitions has to end, and no store ends it alone while the cell keeps its
   generation. So the definitions of a Context that was put back have another
   member name: a place into them goes through the name they had when it was
   made, and under that one there is nothing any more. The names grow, so none
   comes back. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From Stdlib Require Import FSets.FMapPositive.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSemantics NativeCxxOperands
  NativeCxxLogic NativeKernelProgram NativeKernelEncoding NativeObligations.
Import ListNotations.
Local Open Scope exec_scope.

(* A number past every name of a program: its classes, its enumerations and
   their members. The first one, and the kernel's. *)
Definition past_names (N : names) (beyond : sym) : Prop :=
  forall x s, look (nm_syms N) x = Some s -> (s < beyond)%positive.
Definition first_free (N : names) : sym := Pos.succ (PositiveMap.fold (fun _ s n => Pos.max s n) (nm_syms N) 1%positive).
Definition kernel_beyond : sym := Eval vm_compute in first_free kernel_names.

(* The name under which an object of class Context keeps its definitions. The
   source gives the first one, F_definitions. *)
Definition kept_under (v : value) : option sym :=
  match v with
  | VObj c [(f, VVec _ _); (r, VShared _)] =>
      if Pos.eqb c C_Context && Pos.eqb r F_revision && negb (Pos.eqb f F_revision) then Some f else None
  | _ => None
  end.
Definition under (f : sym) (v : value) : value :=
  match v with VObj c ((_, ds) :: fs) => VObj c ((f, ds) :: fs) | _ => v end.

(* The Contexts among the arguments that are lent: those at a place with a
   version, and those whose definitions have a later name. A Context that is an
   object of the caller or a member of one is given as it is. *)
Definition is_lent (p : place) (v : value) : bool :=
  match kept_under v with
  | Some f => negb (Pos.eqb f F_definitions) || match version p with Some _ => true | None => false end
  | None => false
  end.
Fixpoint loans (M : heap) (args : list rv) : list (place * value) :=
  match args with
  | [] => []
  | RVal _ :: args => loans M args
  | (RLoc p | RMove p) :: args =>
      let ls := loans M args in
      match fetch M p with
      | Some v => if is_lent p v && negb (existsb (fun l => place_same p (fst l)) ls) then (p, v) :: ls else ls
      | None => ls
      end
  end.

(* A place in the Context at `from` that reads, as the same part of the Context
   at `to`; f and g are the names of the definitions in the one and the other.
   Every other place is left as it is. *)
Fixpoint past (a b : list step) : option (list step) :=
  match a, b with
  | [], _ => Some b
  | x :: a, y :: b => if step_same x y then past a b else None
  | _ :: _, [] => None
  end.
Definition renamed (f g : sym) (r : list step) : list step :=
  match r with PField x :: r => PField (if Pos.eqb x f then g else x) :: r | _ => r end.
Definition carried (M : heap) (from : place) (f : sym) (to : place) (g : sym) (q : place) : place :=
  match fetch M q, (if Nat.eqb (root q) (root from) then past (path from) (path q) else None), lookup (root to) M with
  | Some _, Some r, Some c => fold_left (extend (generation c)) (renamed f g r) to
  | _, _, _ => q
  end.
Definition through (t : place -> place) (r : rv) : rv :=
  match r with
  | RLoc q => RLoc (t q)
  | RMove q => RMove (t q)
  | RVal (VPtr (Some q)) => RVal (VPtr (Some (t q)))
  | RVal v => RVal v
  end.
(* A Context given by value is an object of its own already. *)
Definition first_named (r : rv) : rv :=
  match r with RVal v => RVal match kept_under v with Some _ => under F_definitions v | None => v end | _ => r end.

Section Lent.

(* Past every name of the program. *)
Variable beyond : sym.

(* Each time a Context is put back its definitions get a later name than they
   had, as each growth of a vector may give its elements another address. *)
Definition renewed (f : sym) : sym := Pos.max (Pos.succ f) beyond.

(* The Context v at p, its definitions under the name f, lent to k as the
   object c. If k has written to c, on either way out, the object is put back
   at p under a new name, which this returns. *)
Definition give_back (p : place) (f : sym) (v : value) (c : place) : exec sym := fun d s =>
  match lookup (root c) (memory s) with
  | Some k =>
      if Nat.eqb (generation k) 0 && value_same (contents k) (under F_definitions v) then Some (Returned s f)
      else (store false p (under (renewed f) (contents k)) ;; ret (renewed f)) d s
  | None => Some Undefined
  end.
Definition lend (p : place) (v : value) (k : sym -> place -> exec rv) : exec rv :=
  match kept_under v with
  | None => undefined
  | Some f =>
      with_cell (under F_definitions v) (fun c d s =>
        match k f c d s with
        | Some (Returned t r) =>
            (g <- give_back p f v c ; fun _ s => Some (Returned s (through (carried (memory s) c F_definitions p g) r))) d t
        | Some (Raised t e) => (_ <- give_back p f v c ; raise e) d t
        | o => o
        end)
  end.

(* All of them lent, one in the other: an argument that is one of them, or a
   part of one, is the object lent or the same part of it. *)
Fixpoint lend_all (ls : list (place * value)) (args : list rv) (k : list rv -> exec rv) : exec rv :=
  match ls with
  | [] => k args
  | (p, v) :: ls => lend p v (fun f c d s => lend_all ls (map (through (carried (memory s) p f c F_definitions)) args) k d s)
  end.
Definition lent (call : positive -> list rv -> exec rv) (i : positive) (args : list rv) : exec rv := fun d s =>
  lend_all (loans (memory s) args) (map first_named args) (call i) d s.

End Lent.

(* The names. A program has a number past them all, and a name given to the
   definitions of a Context that is put back is none of them. *)
Lemma greatest : forall l n x (s : sym), In (x, s) l ->
  (s <= fold_left (fun n (e : positive * sym) => Pos.max (snd e) n) l n)%positive.
Proof.
  assert (Up : forall l n, (n <= fold_left (fun n (e : positive * sym) => Pos.max (snd e) n) l n)%positive).
  { intros l. induction l as [|e l IH]; intros n; [apply Pos.le_refl|]. cbn [fold_left]. specialize (IH (Pos.max (snd e) n)). lia. }
  intros l. induction l as [|e l IH]; intros n x s H; [destruct H|]. cbn [fold_left]. destruct H as [->|H]; [|exact (IH _ _ _ H)].
  cbn [snd]. specialize (Up l (Pos.max s n)). lia.
Qed.
Theorem first_free_past : forall N, past_names N (first_free N).
Proof.
  intros N x s H. unfold first_free. rewrite PositiveMap.fold_1. apply Pos.lt_succ_r.
  exact (greatest _ 1%positive _ _ (PositiveMap.elements_correct _ _ H)).
Qed.
Theorem kernel_beyond_past : past_names kernel_names kernel_beyond.
Proof. assert (E : kernel_beyond = first_free kernel_names) by (vm_compute; reflexivity). rewrite E. apply first_free_past. Qed.
Theorem renewed_is_no_name : forall N beyond f x s, past_names N beyond -> look (nm_syms N) x = Some s -> s <> renewed beyond f.
Proof. intros N beyond f x s P H E. specialize (P x s H). unfold renewed in E. lia. Qed.
Lemma renewed_is_new : forall beyond f h, (h <= f)%positive -> h <> renewed beyond f.
Proof. intros beyond f h H E. unfold renewed in E. lia. Qed.
Lemma renewed_not_first : forall beyond f, past_names kernel_names beyond ->
  renewed beyond f <> F_definitions /\ renewed beyond f <> F_revision.
Proof.
  intros beyond f P. split; intros E.
  - exact (renewed_is_no_name _ beyond f "definitions_" F_definitions P eq_refl (eq_sym E)).
  - exact (renewed_is_no_name _ beyond f "revision_" F_revision P eq_refl (eq_sym E)).
Qed.
