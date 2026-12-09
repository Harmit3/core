import Mersenne31
open Mersenne31

def samples : List (Nat × Nat) :=
  [(0, 0), (0, 1), (1, 0), (1, 1),
   (p - 1, 1), (1, p - 1), (p - 1, p - 1), (p - 2, p - 3),
   (123456789, 987654321), (1073741823, 1073741824),
   (p, p + 1), (2^32 - 1, 2^32 - 1)]

def vectorLine (ab : Nat × Nat) : String :=
  let (a, b) := ab
  s!"    \{\"a\": {a}, \"b\": {b}, \"add\": {add a b}, \"sub\": {sub a b}, \"mul\": {mul a b}, \"fast_mul\": {fastMul a b}}"

def main : IO Unit := do
  IO.println (String.intercalate "\n" ["{", "  \"vectors\": [", String.intercalate ",\n" (samples.map vectorLine), "  ]", "}"])
