From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxPlatform NativeCxxOperands
  NativeCxxOperandSelection NativeCxxOrderedReads NativeKernelProgram NativeKernelLogic NativeKernelInterface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.

Abbreviation typing_id := (context_function "type_of_impl" 0) (only parsing).

(* In recursive calls using node.arguments, the indexed read and
   depth + 1 are the two actions. The other three inputs are names. *)
Definition typing_order (order : option selection) E us (k : list rv -> exec rv) :=
  match order with
  | None => among E false us k
  | Some pick => selected pick us k
  end.

Definition indexed_typing (us : list operand) :=
  match us with
  | [Operand Name _ []; Operand Name _ []; Operand Action _ [];
     Operand Name _ []; Operand Action _ []] => true
  | _ => false
  end.

Definition typing_group order :=
  match order with
  | None => @among rv
  | Some pick => fun E (fixed : bool) us k =>
      if fixed then among E true us k else
      if indexed_typing us then selected pick us k else among E false us k
  end.

Lemma dispatch_typing : forall order E fixed us k,
  typing_group order E fixed us k =
    if fixed then among E true us k else
    if indexed_typing us then typing_order order E us k else among E false us k.
Proof. intros [pick|] E [] us k; try reflexivity. destruct (indexed_typing us); reflexivity. Qed.

Lemma typing_reads : forall order E a b c d e k Q X s,
  let us := [Operand Name a []; Operand Name b []; Operand Action c [];
             Operand Name d []; Operand Action e []] in
  feed_reads us k Q X s -> wp (typing_order order E us k) Q X s.
Proof.
  intros [pick|] E a b c d e k Q X s us H; [apply read_orders; exact H|].
  destruct (fed_reads _ _ _ _ _ H) as [Reads (o & (h & Run) & Post)].
  apply Forall_forall with (x := Operand Action e []) in Reads;
    [|unfold us; cbn [In]; tauto].
  destruct Reads as ([t r|t err| |] & (j & Read) & Eq); try contradiction.
  subst t. exists o. split; [|exact Post]. exists (Nat.max j h).
  intros n L. specialize (Read n ltac:(lia)). specialize (Run n ltac:(lia)).
  cbn [act] in Read. unfold typing_order, among, tried.
  destruct (turn E (next s)) as [|[|i]]; [|exact Run|exact Run].
  change (match chain e (fun _ => NativeCxxMachine.ret tt) n s with
    | Some (Returned _ _) => in_turn false us k n s
    | Some (Raised t x) => Some (Raised t x)
    | Some Undefined => Some Undefined | Some Terminated => Some Terminated | None => None end = Some o).
  unfold chain. rewrite Read. exact Run.
Qed.

Definition typing_body (E : platform) :
    (platform -> bool -> list operand -> (list rv -> exec rv) -> exec rv) ->
    (list rv -> exec rv) -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c d e => kernel_body E (kernel E) typing_id [a;b;c;d;e]) in
        let body := eval residual in src in
        let self := constr:(kernel E typing_id) in
        let lifted := eval pattern (@among rv), self in body in
        lazymatch lifted with ?f _ _ => exact f end).

Definition typing_frame E order child args :=
  match args with
  | [a;b;c;d;e] => typing_body E (typing_group order) child a b c d e
  | _ => undefined
  end.

Lemma captured_typing : forall E a b c d e,
  typing_frame E None (kernel E typing_id) [a;b;c;d;e] =
    kernel_body E (kernel E) typing_id [a;b;c;d;e].
Proof.
  intros. let source := constr:(fun x y z u v => kernel_body E (kernel E) typing_id [x;y;z;u;v]) in
  let body := eval residual in source in
  let call := eval cbv beta in (body a b c d e) in
  exact (@eq_refl _ call).
Qed.

Fixpoint typing_frames E pick h : list rv -> exec rv :=
  match h with
  | O => fun _ => diverge
  | S k => typing_frame E (Some pick) (typing_frames E pick k)
  end.

Example missing_depth : forall E pick h a b c d,
  typing_frames E pick (S h) [a;b;c;d] = undefined.
Proof. reflexivity. Qed.

Example no_typing_budget : forall E pick args Q X s,
  ~ wp (typing_frames E pick 0 args) Q X s.
Proof.
  intros E pick args Q X s (o & (n & Run) & Post).
  specialize (Run n (le_n n)). discriminate.
Qed.
