import Mathlib.Data.Nat.Bitwise

namespace FractionalPlanar

/-- Encode a finite list of natural indices as the set of bits it occupies. -/
def indexMask : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) ||| indexMask xs

theorem testBit_indexMask (xs : List Nat) (i : Nat) :
    (indexMask xs).testBit i = xs.contains i := by
  induction xs with
  | nil => simp [indexMask]
  | cons x xs ih =>
    simp [indexMask, Nat.shiftLeft_eq, Nat.testBit_two_pow, ih, eq_comm]

end FractionalPlanar
