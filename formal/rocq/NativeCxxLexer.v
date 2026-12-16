(* Tokens of the production kernel's C++ sources.

   The input is the captured text of one file, one string per line, exactly as
   pinned. Comments and preprocessor lines produce no token: the kernel's only
   macro is assert, which is an ordinary call here, and its headers carry only
   #pragma once and #include. A character outside the subset is an error. *)
From Stdlib Require Import ZArith NArith List String Ascii Bool.
From CppL Require Import NativeCxxSyntax.
Import ListNotations.
Local Open Scope string_scope.

Inductive token : Type :=
| TId : string -> token
| TNum : Z -> lit_suffix -> token
| TStr : string -> token
| TChr : Z -> token
| TP : string -> token.

Definition code (c : ascii) : N := N_of_ascii c.
Definition between (lo hi : N) (c : ascii) : bool := (lo <=? code c)%N && (code c <=? hi)%N.
Definition is_digit (c : ascii) : bool := between 48 57 c.
Definition is_space (c : ascii) : bool := ((code c =? 32) || (code c =? 9))%N.
Definition is_id_start (c : ascii) : bool :=
  between 65 90 c || between 97 122 c || (code c =? 95)%N.
Definition is_id_char (c : ascii) : bool := is_id_start c || is_digit c.

Definition digit_value (c : ascii) : option Z :=
  if is_digit c then Some (Z.of_N (code c - 48))
  else if between 97 102 c then Some (Z.of_N (code c - 87))
  else if between 65 70 c then Some (Z.of_N (code c - 55))
  else None.

Fixpoint take_id (s : string) : string * string :=
  match s with
  | String c r => if is_id_char c
      then let (a, b) := take_id r in (String c a, b) else (EmptyString, s)
  | EmptyString => (EmptyString, EmptyString)
  end.

(* Digits of the given base, with ' as the digit separator. *)
Fixpoint take_number (base : Z) (acc : Z) (s : string) : Z * string :=
  match s with
  | String c r =>
      if (code c =? 39)%N then take_number base acc r
      else match digit_value c with
      | Some d => if (d <? base)%Z then take_number base (acc * base + d)%Z r else (acc, s)
      | None => (acc, s)
      end
  | EmptyString => (acc, EmptyString)
  end.

Definition take_suffix (s : string) : option (lit_suffix * string) :=
  let (w, r) := take_id s in
  if String.eqb w "" then Some (SufNone, r)
  else if String.eqb w "u" || String.eqb w "U" then Some (SufU, r)
  else if String.eqb w "L" || String.eqb w "LL" then Some (SufL, r)
  else if String.eqb w "UL" || String.eqb w "ULL" then Some (SufUL, r)
  else None.

Definition escape (c : ascii) : option ascii :=
  if (code c =? 110)%N then Some (ascii_of_N 10)
  else if (code c =? 116)%N then Some (ascii_of_N 9)
  else if ((code c =? 92) || (code c =? 34) || (code c =? 39))%N then Some c
  else None.

Definition quote : ascii := ascii_of_N 34.

Fixpoint take_string (s : string) : option (string * string) :=
  match s with
  | EmptyString => None
  | String c r =>
      if Ascii.eqb c quote then Some (EmptyString, r)
      else if (code c =? 92)%N then
        match r with
        | String d r' =>
            match escape d, take_string r' with
            | Some e, Some (a, b) => Some (String e a, b)
            | _, _ => None
            end
        | EmptyString => None
        end
      else match take_string r with
      | Some (a, b) => Some (String c a, b)
      | None => None
      end
  end.

(* Longest first. *)
Definition punctuators : list string :=
  ["<=>"; "..."; "<<="; ">>=";
   "::"; "->"; "++"; "--"; "<<"; ">>"; "<="; ">="; "=="; "!="; "&&"; "||";
   "+="; "-="; "*="; "/="; "%="; "&="; "|="; "^=";
   "{"; "}"; "("; ")"; "["; "]"; ";"; ","; "."; ":"; "?"; "<"; ">"; "=";
   "+"; "-"; "*"; "/"; "%"; "&"; "|"; "^"; "!"; "~"].

Fixpoint strip_prefix (p s : string) : option string :=
  match p, s with
  | EmptyString, _ => Some s
  | String a p', String b s' => if Ascii.eqb a b then strip_prefix p' s' else None
  | String _ _, EmptyString => None
  end.

Fixpoint take_punctuator (ps : list string) (s : string) : option (string * string) :=
  match ps with
  | [] => None
  | p :: ps' => match strip_prefix p s with
      | Some r => Some (p, r)
      | None => take_punctuator ps' s
      end
  end.

Fixpoint lex_line (fuel : nat) (s : string) : option (list token) :=
  match fuel with
  | O => None
  | S fuel =>
      let next t r := option_map (cons t) (lex_line fuel r) in
      match s with
      | EmptyString => Some []
      | String c r =>
          if is_space c then lex_line fuel r
          else match strip_prefix "//" s with
          | Some _ => Some []
          | None =>
          if is_id_start c then let (w, r') := take_id s in next (TId w) r'
          else if is_digit c then
            let (v, r') := match strip_prefix "0x" s with
                           | Some h => take_number 16 0 h
                           | None => take_number 10 0 s
                           end in
            match take_suffix r' with
            | Some (suffix, r'') => next (TNum v suffix) r''
            | None => None
            end
          else if Ascii.eqb c quote then
            match take_string r with
            | Some (w, r') => next (TStr w) r'
            | None => None
            end
          else if (code c =? 39)%N then
            match r with
            | String d (String e r') =>
                if (code e =? 39)%N then next (TChr (Z.of_N (code d))) r' else None
            | _ => None
            end
          else match take_punctuator punctuators s with
          | Some (p, r') => next (TP p) r'
          | None => None
          end
          end
      end
  end.

Fixpoint skip_spaces (s : string) : string :=
  match s with
  | String c r => if is_space c then skip_spaces r else s
  | EmptyString => EmptyString
  end.

Definition is_directive (s : string) : bool :=
  match skip_spaces s with
  | String c _ => (code c =? 35)%N
  | EmptyString => false
  end.

Fixpoint lex_lines (lines : list string) : option (list token) :=
  match lines with
  | [] => Some []
  | s :: rest =>
      if is_directive s then lex_lines rest
      else match lex_line (S (String.length s)) s, lex_lines rest with
      | Some a, Some b => Some (a ++ b)%list
      | _, _ => None
      end
  end.

(* Adjacent string literals are one literal. *)
Fixpoint join_strings (ts : list token) : list token :=
  match ts with
  | TStr a :: rest =>
      match join_strings rest with
      | TStr b :: rest' => TStr (a ++ b) :: rest'
      | rest' => TStr a :: rest'
      end
  | t :: rest => t :: join_strings rest
  | [] => []
  end.

Definition lex (lines : list string) : option (list token) :=
  option_map join_strings (lex_lines lines).
