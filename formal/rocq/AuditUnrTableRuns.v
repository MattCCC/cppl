(* The assumptions of the search of an OrderedTable against the search of the
   library map of source_host. Kept apart from AuditUnrTable, whose modules
   do not depend on that library. Every answer must be "Closed under the
   global context". *)
From CppL Require Import NativeUnrTablePosition.

(* Under std::less the library's position of a key in the rows is the rank at
   which the search of the text ends, with the same answer. *)
Print Assumptions NativeUnrTablePosition.position_natural.
Print Assumptions NativeUnrTablePosition.descent_position.
