(* The one lambda of the kernel that is given to itself: `valid` of
   is_supported(const Type&), in kernel/src/types.cpp. Its run on the kernel's
   text with as many unrollings as the evaluator has is its run with as many as
   the literal of its guard allows (turns), in every store and for every
   platform (valid_turns).

   The second run also calls other functions: those of the kernel without
   is_supported(const Type&) itself (kernel_without). `valid` calls five
   functions, and none of those reaches it again, so a bound for the calls
   below it does not count its own turns once more. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxSemantics NativeCxxEquations NativeKernelProgram NativeUnrTurns.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope list_scope.
Local Open Scope string_scope.

(* The functions, by name, and their texts, read off the kernel's table. *)
Definition no_function : func := Func "" "" false "" false false false [] [] [] (TyName "void" []) [] None.
Definition text_of (i : positive) : func := match kernel_function i with Some f => f | None => no_function end.
Definition types_function (name : string) (nth : nat) : positive := kernel_named "kernel/src/types.cpp" name nth.
Definition types_member (name : string) : positive := kernel_named "kernel/include/cppl/kernel/types.hpp" name 0.
Definition valid_at : positive := Eval vm_compute in types_function "is_supported" 1.
Definition valid_text : func := Eval vm_compute in text_of valid_at.
Lemma valid_function : kernel_function valid_at = Some valid_text.
Proof. vm_compute. reflexivity. Qed.

(* The kernel without one of its functions. *)
Fixpoint kernel_without (skip : positive) (refuse : platform) (depth : nat) (i : positive) (args : list rv) : exec rv :=
  match depth with
  | O => diverge
  | S depth => if Pos.eqb i skip then undefined else kernel_body refuse (kernel_without skip refuse depth) i args
  end.

(* ------------------------------------------------------------------------ *)
(* Following a text with the rules of NativeUnrTurns.                        *)

Create HintDb called discriminated.
Ltac names := first [reflexivity | exact I | eassumption].
Ltac deep := solve [auto with called nocore].
Ltac counted := first [solve [eapply alike_literal; names] | eapply alike_plus_one; [names | names | names | names | names | left; reflexivity | lia]].
Ltac again := match goal with H : forall P' r', firm r' -> alike _ _ P' _ _ _ |- _ => apply H; assumption end.
Ltac follow :=
  lazymatch goal with
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (EBin BLogOr _ _)) _ => apply alike_or; follow
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (EBin BLogAnd _ _)) _ => apply alike_and; follow
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (EBin _ _ _)) _ => apply alike_compare; [names | names | seen | seen]
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (EUn UNot _)) _ => apply alike_not; follow
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (EUn UPreInc _)) _ => eapply alike_count; names
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (EMember _ _)) _ => apply alike_member; follow
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (EIndex _ _)) _ => eapply alike_element; [names | follow]
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (EInt _ _)) _ => eapply alike_weaken; [eapply alike_literal; names | intros ? <-; exact I]
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (EBool _)) _ => apply alike_ret; exact I
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (EId _ _)) _ =>
      first [eapply alike_weaken; [eapply alike_object; names | intros ? <-; exact I] | apply alike_free; names]
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (ECall (EFunction _) [_])) _ =>
      apply alike_function with (Q := fun _ => True); [names | names | seen | intros; deep]
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (ECall (EMethod _ false _ _) [])) _ =>
      apply alike_member_function with (Q := fun _ => True); [seen | intros; deep]
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (ECall (EMember _ _) _)) _ =>
      eapply alike_measure with (Q := firm); [names | first [left; names | right; names] | names | follow]
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (ECall (EId "std::get" _) _)) _ => apply alike_alternative; [names | names | names | names | names | names | follow]
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (ECall (EId "std::holds_alternative" _) _)) _ =>
      apply alike_asked; [names | names | names | names | names | names | follow]
  | |- alike _ _ _ _ (eval _ _ _ _ _ _ _ _ (ECall (EId _ _) [_; _; _])) _ =>
      eapply alike_itself; [names | names | names | names | names | names | names | names | follow | counted | intros; again]
  end
with seen := first [solve [eapply alike_weaken with (Q := numeric); [follow | trivial]] | solve [eapply alike_weaken with (Q := firm); [follow | trivial]]].
Ltac proceed :=
  cbv beta;
  lazymatch goal with
  | |- alike _ _ _ _ (ret CNext) _ => apply alike_ret; exact I
  | |- alike _ _ _ _ (exec_stmt _ _ _ _ _ _ _ _ _ _ (SSeq _ _) _) _ => apply alike_seq; proceed
  | |- alike _ _ _ _ (exec_stmt _ _ _ _ _ _ _ _ _ _ (SBlock _) _) _ => apply alike_block; proceed
  | |- alike _ _ _ _ (exec_stmt _ _ _ _ _ _ _ _ _ _ (SIf _ _ _ _ _) _) _ => apply alike_if; [follow | proceed | proceed]
  | |- alike _ _ _ _ (exec_stmt _ _ _ _ _ _ _ _ _ _ (SForRange _ [_] _ _) _) _ => apply alike_range; [reflexivity | names | follow | intros; proceed | proceed]
  | |- alike _ _ _ _ (exec_stmt _ _ _ _ _ _ _ (ByValue _) _ _ (SReturn _) _) _ => eapply alike_return; [names | discriminate | follow]
  | |- alike _ _ _ _ (exec_stmt _ _ _ _ _ _ _ ByReference _ _ (SReturn _) _) _ => apply alike_return_place; [names | follow]
  | |- alike _ _ _ _ (exec_stmt _ _ _ _ _ _ _ _ _ _ (SDecl (TyRef _) _ _) _) _ => apply alike_declare_place; [names | names | follow | intros; proceed]
  | |- alike _ _ _ _ (exec_stmt _ _ _ _ _ _ _ _ _ _ (SDecl _ _ _) _) _ =>
      eapply alike_declare_value; [names | names | names | names | names | follow | intros; proceed]
  end.

(* ------------------------------------------------------------------------ *)
(* The functions that `valid` calls, and those that they call.               *)

(* What function i does with one argument is what it does without
   is_supported(const Type&), and what it returns is Q. *)
Definition same_without (Q : rv -> Prop) (i : positive) : Prop := forall refuse near counter P r depth,
  alike near counter P Q (kernel_at refuse depth i [r]) (kernel_without valid_at refuse depth i [r]).
Lemma called_without : forall refuse near counter P (Q : rv -> Prop) i f args, Pos.eqb i valid_at = false -> kernel_function i = Some f ->
  (forall depth, alike near counter P Q
    (run_function kernel_names kernel_global kernel_layout refuse kernel_tables (kernel_at refuse depth) f args)
    (run_function kernel_names kernel_global kernel_layout refuse kernel_tables (kernel_without valid_at refuse depth) f args)) ->
  forall depth, alike near counter P Q (kernel_at refuse depth i args) (kernel_without valid_at refuse depth i args).
Proof.
  intros refuse near counter P Q i f args Ne F H [|depth]; [apply alike_diverge|].
  cbn [kernel_at kernel_without]. rewrite Ne. unfold kernel_body. rewrite F. apply H.
Qed.
Ltac text i := let f := eval vm_compute in (text_of i) in
  intros refuse near counter P r; apply (called_without _ _ _ _ _ i f); [reflexivity | vm_compute; reflexivity | intros depth].
Ltac free := eapply alike_called; [names | names | names | names | names | names | names | names |]; intros ? ?; proceed.
Ltac belonging := eapply alike_member_called; [names | names | names | names | names | names | names | names |]; intros ?; proceed.

Definition width_at : positive := Eval vm_compute in types_function "is_supported_width" 0.
Definition machine_at : positive := Eval vm_compute in types_function "is_machine" 0.
Definition unbounded_at : positive := Eval vm_compute in types_function "is_unbounded" 0.
Definition integer_supported_at : positive := Eval vm_compute in types_function "is_supported" 0.
Definition is_integer_at : positive := Eval vm_compute in types_member "Type::is_integer".
Definition is_float_at : positive := Eval vm_compute in types_member "Type::is_float".
Definition is_indexed_at : positive := Eval vm_compute in types_member "Type::is_indexed".
Definition integer_type_at : positive := Eval vm_compute in types_member "Type::integer_type".

Lemma width_without : same_without numeric width_at.
Proof. text width_at. free. Qed.
Hint Extern 1 (alike _ _ _ _ (kernel_at _ _ _ _) _) => apply width_without : called.
Lemma machine_without : same_without numeric machine_at.
Proof. text machine_at. free. Qed.
Hint Extern 1 (alike _ _ _ _ (kernel_at _ _ _ _) _) => apply machine_without : called.
Lemma unbounded_without : same_without numeric unbounded_at.
Proof. text unbounded_at. free. Qed.
Hint Extern 1 (alike _ _ _ _ (kernel_at _ _ _ _) _) => apply unbounded_without : called.
Lemma integer_supported_without : same_without numeric integer_supported_at.
Proof. text integer_supported_at. free. Qed.
Hint Extern 1 (alike _ _ _ _ (kernel_at _ _ _ _) _) => apply integer_supported_without : called.
Lemma is_integer_without : same_without numeric is_integer_at.
Proof. text is_integer_at. belonging. Qed.
Hint Extern 1 (alike _ _ _ _ (kernel_at _ _ _ _) _) => apply is_integer_without : called.
Lemma is_float_without : same_without numeric is_float_at.
Proof. text is_float_at. belonging. Qed.
Hint Extern 1 (alike _ _ _ _ (kernel_at _ _ _ _) _) => apply is_float_without : called.
Lemma is_indexed_without : same_without numeric is_indexed_at.
Proof. text is_indexed_at. belonging. Qed.
Hint Extern 1 (alike _ _ _ _ (kernel_at _ _ _ _) _) => apply is_indexed_without : called.
Lemma integer_type_without : same_without firm integer_type_at.
Proof.
  text integer_type_at. eapply alike_weaken with (Q := placed); [belonging | intros [v|p|p] H; first [contradiction H | exact I]].
Qed.
Hint Extern 1 (alike _ _ _ _ (kernel_at _ _ _ _) _) => apply integer_type_without : called.

(* ------------------------------------------------------------------------ *)
(* One turn of `valid`, and the whole of is_supported(const Type&).          *)

(* The lambda, and the last depth it is given: the literal of
   `if (... || depth > L) return false;` plus one. Where it is given that, it
   returns at once; so it is unrolled once more than the last depth at most. *)
Definition lambda_of (f : func) : list param * stmt := match fn_body f with
  | Some (SBlock (SSeq _ (SSeq (SDecl _ _ (IEq (ELambda _ (_ :: ps) _ body))) _))) => (ps, body) | _ => ([], SSkip) end.
Definition guard_of (body : stmt) : Z := match body with
  | SSeq (SIf _ _ (CExpr (EBin BLogOr _ (EBin BGt _ (EInt l _)))) _ _) _ => l | _ => 0%Z end.
Definition valid_parameters : list param := Eval vm_compute in fst (lambda_of valid_text).
Definition valid_body : stmt := Eval vm_compute in snd (lambda_of valid_text).
Definition last_depth : Z := Eval vm_compute in (guard_of valid_body + 1)%Z.
Definition turns : nat := Eval vm_compute in Z.to_nat (last_depth + 1).

Local Abbreviation turn_of refuse call env g := (closure kernel_names kernel_global kernel_layout refuse kernel_tables call (scope_of valid_text)
  (ByValue (RInt KBool)) valid_parameters valid_body (("self", BFun g) :: env)).
Lemma valid_turn : forall refuse near counter depth u q g g' P r d z, firm r -> counts_as d z -> (0 <= z <= last_depth)%Z ->
  ((z < last_depth)%Z -> forall P' r', firm r' ->
    alike near counter P' numeric (g [r'; RVal (VInt (KU 32) (z + 1))]) (g' [r'; RVal (VInt (KU 32) (z + 1))])) ->
  let env := [("nodes", BObj (RInt (KU 64)) (at_cell counter)); ("type", BRef u q)] in
  alike near counter P numeric (turn_of refuse (kernel_at refuse depth) env g [r; RVal d])
                               (turn_of refuse (kernel_without valid_at refuse depth) env g' [r; RVal d]).
Proof.
  intros refuse near counter depth u q g g' P r d z F D Z Next env. subst env. unfold last_depth in Z, Next. unfold valid_parameters, valid_body.
  eapply alike_closure; [names | names | names | names | exact D |]. intros a v p.
  match type of Next with (z < ?l)%Z -> _ => destruct (Z.eq_dec z l) as [->|Ne] end.
  - clear Next. apply alike_seq, alike_if_taken.
    + apply alike_or_last; [follow|]. eapply alike_exceeds; [names | names | names | names | names | left; reflexivity | lia | lia].
    + eapply alike_return_given; [names | discriminate | follow].
  - specialize (Next ltac:(lia)). proceed.
Qed.

Local Abbreviation run_kernel refuse call f args := (run_function kernel_names kernel_global kernel_layout refuse kernel_tables call f args).
Local Abbreviation given_kernel refuse times call f args := (run_given kernel_names kernel_global kernel_layout kernel_tables refuse times call f args).
Lemma valid_given : forall refuse call args, run_kernel refuse call valid_text args = given_kernel refuse recursive call valid_text args.
Proof. reflexivity. Qed.
(* The function on one argument: a reference, the object `nodes`, the lambda,
   and its call with the reference and the depth zero. *)
Definition valid_type : rty := Eval vm_compute in match resolved kernel_names (scope_of valid_text) (par_type (nth 0 (fn_params valid_text) (Param TyAuto ""))) with
  | Some t => t | None => RUnit end.
Definition valid_last : stmt := Eval vm_compute in match fn_body valid_text with Some (SBlock (SSeq _ (SSeq _ last))) => last | _ => SSkip end.
Local Abbreviation counting p q := [("nodes", BObj (RInt (KU 64)) p); ("type", BRef valid_type q)].
Definition from_nodes (refuse : platform) (times : ((list rv -> exec rv) -> list rv -> exec rv) -> list rv -> exec rv)
    (call : positive -> list rv -> exec rv) (q p : place) : exec control :=
  exec_stmt kernel_names kernel_global kernel_layout refuse kernel_tables call (scope_of valid_text) (ByValue (RInt KBool)) None
    (("valid", BFun (times (fun self => turn_of refuse call (counting p q) self))) :: counting p q) valid_last (fun _ => ret CNext).
Lemma given_one : forall refuse times call r near s, given_kernel refuse times call valid_text [r] near s =
  bind_reference refuse kernel_layout valid_type r (fun q =>
    c <- then_ (with_cell (VInt (KU 64) 0) (from_nodes refuse times call q)) (ret CNext) ; returned (ByValue (RInt KBool)) c) near s.
Proof. reflexivity. Qed.

(* A reference bound the same way in both, and what comes after it. *)
Lemma bound_at : forall refuse A t r near (k k' : place -> exec A), (forall p s, k p near s = k' p near s) ->
  forall s, bind_reference refuse kernel_layout t r k near s = bind_reference refuse kernel_layout t r k' near s.
Proof.
  assert (Ch : forall A B (m : exec A) near (f f' : A -> exec B), (forall a s, f a near s = f' a near s) ->
    forall s, chain m f near s = chain m f' near s).
  { intros A B m near f f' F s. unfold chain. destruct (m near s) as [[t a|t e| |]|]; [apply F | reflexivity..]. }
  assert (Ce : forall A v near (k k' : place -> exec A), (forall p s, k p near s = k' p near s) ->
    forall s, with_cell v k near s = with_cell v k' near s).
  { intros A v near k k' K s. unfold with_cell. rewrite K. reflexivity. }
  intros refuse A t [v|p|p] near k k' K; unfold bind_reference.
  - apply Ch. intros w s. apply Ce, K.
  - destruct t; try (intros s; apply K); (apply Ch; intros v s; destruct (_ || _); [apply K | reflexivity]).
  - destruct t; try (intros s; apply K); (apply Ch; intros v s; destruct (_ || _); [apply K | reflexivity]).
Qed.

(* For every platform, every depth of the evaluator, all arguments and every
   store: is_supported(const Type&) does what it does with at most `turns`
   unrollings of its lambda, calling the kernel's functions without itself. *)
Theorem valid_turns : forall refuse near depth args s,
  run_kernel refuse (kernel_at refuse depth) valid_text args near s =
  given_kernel refuse (unrolled (Nat.min near turns)) (kernel_without valid_at refuse depth) valid_text args near s.
Proof.
  intros refuse near depth args s. rewrite valid_given. destruct args as [|r [|r' args]]; [reflexivity | | reflexivity].
  rewrite !given_one. apply bound_at. clear s. intros q s.
  assert (E : with_cell (VInt (KU 64) 0) (from_nodes refuse recursive (kernel_at refuse depth) q) near s =
    with_cell (VInt (KU 64) 0) (from_nodes refuse (unrolled (Nat.min near turns)) (kernel_without valid_at refuse depth) q) near s);
    [|unfold chain, then_ in *; unfold chain; rewrite E; reflexivity].
  unfold with_cell.
  assert (A : alike near (next s) [] (leaves numeric) (from_nodes refuse recursive (kernel_at refuse depth) q (at_cell (next s)))
    (from_nodes refuse (unrolled (Nat.min near turns)) (kernel_without valid_at refuse depth) q (at_cell (next s)))).
  { unfold from_nodes, valid_last. eapply alike_return; [names | discriminate |].
    eapply alike_itself; [names | names | names | names | names | names | names | names | follow | counted |].
    intros r' F. apply alike_recursive, alike_unrolled with (last := last_depth) (z := 0%Z).
    - unfold last_depth. lia.
    - intros g g' P r0 d z. apply valid_turn.
    - exact F.
    - reflexivity.
    - unfold last_depth. lia.
    - unfold last_depth, turns. lia. }
  rewrite (proj1 (A (State ((next s, Cell 0 (VInt (KU 64) 0)) :: memory s) (S (next s))) (conj (Nat.lt_succ_diag_r _) (Forall_nil _)))).
  reflexivity.
Qed.
