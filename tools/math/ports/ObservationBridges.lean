import Init

/- SCHEMA-068 and SCHEMA-069. Fix a list of the subterm values for each
   abstract sort. The same list is used at every occurrence of that sort. -/
namespace CPPLObservations
variable {A B : Type} [DecidableEq A]

def index (x : A) : List A → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else (index x ys).succ

def readAt (f : A → B) : List A → Nat → Option B
  | [], _ => none
  | x :: _, 0 => some (f x)
  | _ :: xs, n+1 => readAt f xs n

theorem hit (f : A → B) {x : A} {xs : List A} (h : x ∈ xs) :
    readAt f xs (index x xs) = some (f x) := by
  induction h with
  | head => rw [index, if_pos rfl, readAt]
  | @tail y ys _ ih =>
    rw [index]
    by_cases eq : x = y
    · rw [if_pos eq, eq, readAt]
    · rw [if_neg eq, readAt]
      exact ih

omit [DecidableEq A] in
theorem outside (f : A → B) (xs : List A) (n : Nat) (h : xs.length ≤ n) :
    readAt f xs n = none := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n => exact ih n (Nat.le_of_succ_le_succ h)

def label (xs : List A) (x : A) : Int := Int.ofNat (index x xs)

theorem faithful {xs : List A} {x y : A} (hx : x ∈ xs) (hy : y ∈ xs) :
    label xs x = label xs y ↔ x = y := by
  constructor
  · intro eq
    have same := hit id hx
    rw [Int.ofNat.inj eq, hit id hy] at same
    exact (Option.some.inj same).symm
  · exact congrArg (label xs)

-- Lookup on the nonnegative integer codes, undefined at every negative
-- integer. readAt supplies at most xs.length keys even for infinite A.
def graph (xs : List A) (f : A → B) (encode : B → Int) : Int → Option Int
  | .ofNat n => readAt (fun x => encode (f x)) xs n
  | .negSucc _ => none

theorem lookup (xs : List A) (f : A → B) (encode : B → Int) (x : A)
    (hx : x ∈ xs) :
    graph xs f encode (label xs x) = some (encode (f x)) :=
  hit (fun a => encode (f a)) hx

-- This is an existence result per valuation, with a bound on the
-- support of the witness. There is no global bound on source domains.
theorem transfer (xs : List A) (f : A → B) (encode : B → Int)
    (P : Prop) (checked : ∀ g : Int → Option Int,
      (∀ n, g (.negSucc n) = none) →
      (∀ n, xs.length ≤ n → g (.ofNat n) = none) →
      (∀ x ∈ xs, g (label xs x) = some (encode (f x))) → P) : P :=
  checked (graph xs f encode) (fun _ => rfl)
    (outside (fun a => encode (f a)) xs) (lookup xs f encode)

#print axioms faithful
#print axioms lookup
#print axioms transfer

end CPPLObservations
