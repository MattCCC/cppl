(* Independently decode the hex dump. No C++ string escape convention
   or source line boundaries are supplied by the dump. *)
From Stdlib Require Import Ascii String List NArith.
From CppL Require Import NativeSourceOctets NativeKernelText NativeCxxSyntax
  NativeCxxLexer NativeCxxParser NativeCxxElaboration NativeKernelProgram.
Import ListNotations.
Local Open Scope N_scope.

Fixpoint unpack_word (fuel : nat) (w : N) (tail : string) : option string :=
  if N.eqb w 1 then Some tail else
  match fuel with
  | O => None
  | S k => unpack_word k (N.shiftr w 8) (String (ascii_of_N (N.land w 255)) tail)
  end.

Fixpoint unpack (ws : list N) : option string :=
  match ws with
  | [] => Some EmptyString
  | w :: rest =>
      if N.ltb w 256 then None else
      match unpack rest with
      | Some tail => unpack_word 32 w tail
      | None => None
      end
  end.

(* A nonempty file ends in LF. Each other LF starts a new line in
   the backward traversal, including adjacent and initial empty lines. *)
Fixpoint split_source (s : string) : option (string * list string) :=
  match s with
  | EmptyString => None
  | String c rest =>
      let n := N_of_ascii c in
      match rest with
      | EmptyString => if N.eqb n 10 then Some (EmptyString,[]) else None
      | _ =>
          match split_source rest with
          | None => None
          | Some (line,lines) =>
              if N.eqb n 10 then Some (EmptyString,line::lines)
              else if (N.leb 32 n && N.leb n 126)%bool then Some (String c line,lines)
              else None
          end
      end
  end.

Definition read_lines ws :=
  match unpack ws with
  | Some s => match split_source s with
              | Some (line,lines) => Some (line::lines)
              | None => None
              end
  | None => None
  end.

(* Split a quoted line across two chunks. A leading zero in the next
   chunk must survive unpacking and invalidate the source. *)
Example byte_boundaries :
  read_lines [0x122;0x15c220a0a] =
    Some [String (ascii_of_N 34) (String (ascii_of_N 92) (String (ascii_of_N 34) EmptyString));
          EmptyString] /\
  read_lines [0x122;0x1005c220a0a] = None /\
  read_lines [0x122;0x15c22] = None /\
  read_lines [0x1220d0a] = None /\ read_lines [0x1090a] = None /\
  read_lines [0x1ff0a] = None /\ read_lines [0x20a] = None /\
  read_lines [1;0x10a] = None.
Proof. vm_compute. repeat split;reflexivity. Qed.

Fixpoint read_sources (files : list (list N * list N)) :=
  match files with
  | [] => Some []
  | (path,body)::rest =>
      match read_lines path,read_lines body,read_sources rest with
      | Some [name],Some lines,Some tail => Some ((name,lines)::tail)
      | _,_,_ => None
      end
  end.

Theorem source_bytes_exact : read_sources source_octets = Some kernel_sources.
Proof. vm_compute. reflexivity. Qed.

Theorem program_from_bytes : exists files,
  read_sources source_octets = Some files /\ source_program files = Fine kernel_program.
Proof. exists kernel_sources. exact (conj source_bytes_exact kernel_program_is_source). Qed.
