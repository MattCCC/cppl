(* A mutable element redirected to the held cell immediately after the
   local copy requires the original operand to contain that same span. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrMarks NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferReview NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDecl
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferControl NativeUnrBufferDispatch
  NativeUnrBufferStatements NativeUnrBufferAccessPrograms NativeUnrBufferAccessBinding
  NativeUnrBufferAccessFlow NativeUnrBufferAccessDispatch NativeUnrBufferAccessOperands
  NativeUnrBufferAccessLibrary NativeUnrBufferAccessRange
  NativeUnrBufferAccessSteps NativeUnrBufferAccessSpecial NativeUnrBufferAccessRangeWrite
  NativeUnrBufferEndpoint NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferOrigins NativeUnrBufferProjections
  NativeUnrBufferAccessRangeSpan NativeUnrBufferAccessRangeCopy.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute :=
  (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation regular := (@respects stack_only unobserved _).

Definition source_monomial z i a src :=
  exists s v w q f count c y,
    source_at z i a (site_class PolynomialResult) src s v w /\
    original_field PolynomialResult v q f (S count) /\ root q = a /\
    lookup a (memory s) = Some c /\
    (version q = None \/ version q = Some (generation c)) /\
    fetch (memory s) (first_at q f (generation c)) = Some y /\ accepted y.

Lemma original_monomial : forall z i a src s v w,
  source_at z i a (site_class PolynomialResult) src s v w ->
  let t := after_copy s v in
  write_place i a (at_cell (next t)) ->
  borrowed_at z i a (at_cell (next t)) (born w t) -> source_monomial z i a src.
Proof.
  intros * Source t Right (_ & _ & _ & _ & q & f & count & c & _ & y & _ &
    _ & _ & Get & Same & At & Gen & _ & Seen & Valid).
  pose proof (copied_projection PolynomialResult _ _ _ _ _ _ _ _ _ _ Source Get) as Field.
  pose proof (copied_lookup i a s v w Right) as Old. fold t in Old.
  rewrite Same,Old in At.
  exists s,v,w,q,f,count,c,y. refine (conj Source (conj Field (conj Same
    (conj At (conj Gen (conj _ Valid)))))).
  unfold fetch in Seen |- *. cbn [first_at root] in Seen |- *.
  rewrite Same,Old in Seen. now rewrite Same.
Qed.

Section Read.
Context {refs : reference_policy} {track : route}.
Variable z : O.ghost * drawing.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation writes := (write_place i a).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation loop x s := (SForRange monomial_ref [x] result_monomials s).
Local Abbreviation result p env := (result_env PolynomialResult env p).

Lemma first_monomials : forall f kind cur env x s k P src u v w,
  kernel_function 301 = Some f ->
  source_at z i a (site_class PolynomialResult) src u v w ->
  ~ source_monomial z i a src ->
  let t := after_copy u v in let p := at_cell (next t) in
  binding_at env "result" p -> writes p ->
  (forall ls, binds_names [x] env ls -> regular (inner (scope_of f) kind cur ls s)) ->
  (forall q ls, writes q -> range_binding i a monomial_ref [x] q env ls ->
    checked (inner (scope_of f) kind cur ls s) (accepts P)) ->
  regular (k env) -> checked (k env) (accepts P) ->
  initially z i a n (execute (scope_of f) kind cur env (loop x s) k) (accepts P) (born w t).
Proof.
  intros * Found Source No t p Bind Right Scope Body EndScope End.
  destruct (monomial_capture f Found) as [Ty Plain].
  cbn [Text.exec_stmt on_reversed]. apply initially_then; [|exact EndScope|exact End].
  rewrite (result_range _ _ _ Bind). cbn [L.sequel L.done].
  unfold Text.range_from. rewrite Plain.
  intros K k' Catch Return Tail G sigma Try. apply No.
  apply (original_monomial _ _ _ _ _ _ _ Source Right).
  exact (loop_alias z i a n p (scope_of f) kind cur env x s P Right Ty Scope Body K k' Catch
    Return Tail (born w t) G sigma Try).
Qed.

Theorem polynomial_iteration : forall f kind cur env src x s tail k P,
  kernel_function 301 = Some f -> assoc "Polynomial" env = None ->
  binding_at env "polynomial" src -> reads src -> ~ source_monomial z i a src ->
  (forall p, regular (execute (scope_of f) kind cur (result p env) (SSeq (loop x s) tail) k)) ->
  (forall b, writes (at_cell b) ->
    let local := result (at_cell b) env in
    (forall ls, binds_names [x] local ls -> regular (inner (scope_of f) kind cur ls s)) /\
    (forall q ls, writes q -> range_binding i a monomial_ref [x] q local ls ->
      checked (inner (scope_of f) kind cur ls s) (accepts P)) /\
    regular (execute (scope_of f) kind cur local tail k) /\
    checked (execute (scope_of f) kind cur local tail k) (accepts P)) ->
  checked (execute (scope_of f) kind cur env
    (SSeq (site_decl PolynomialResult) (SSeq (loop x s) tail)) k) (accepts P).
Proof.
  intros * Found Fresh Bind Read No Scope Body.
  apply (copied_declaration z i a n PolynomialResult f env src kind cur
    (fun ls => execute (scope_of f) kind cur ls (SSeq (loop x s) tail) k)
    (accepts P) Found Fresh Bind Read Scope).
  intros u v w Source _ t Right _.
  destruct (Body (next t) Right) as (Scoped & Step & EndScope & End).
  refine (first_monomials f kind cur (result (at_cell (next t)) env) x s
    (fun ls => execute (scope_of f) kind cur ls tail k) P src u v w Found Source No
    _ Right Scoped Step EndScope End).
  exists (RClass (site_class PolynomialResult)). left. reflexivity.
Qed.
End Read.
