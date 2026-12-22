(* The contexts Context::define builds (kernel/src/context.cpp). A definition
   is admitted when its identifier is new, its types are supported and its
   body has the declared type over the definitions already there, so it calls
   neither itself nor a later one. Nothing else puts a definition into a
   Context, so these are the contexts a caller can hold. *)
From Stdlib Require Import List.
From CppL Require Import Syntax Typing EvidenceReplay.
Import ListNotations.

Definition admits (ds : list replay_definition) (d : replay_definition) : Prop :=
  match d with
  | ReplayDefinition id ps R b =>
      replay_lookup ds id = None /\ Forall (fun T => ty_ok T = true) ps /\ ty_ok R = true /\
      type_of (replay_sig ds) (rev ps) b = Some R
  end.

Inductive admitted : list replay_definition -> Prop :=
| admitted_none : admitted []
| admitted_more : forall ds d, admitted ds -> admits ds d -> admitted (ds ++ [d]).
