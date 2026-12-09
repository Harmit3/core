import Lean

namespace Mersenne31

def p : Nat := 2147483647

def add (a b : Nat) : Nat := (a + b) % p
def sub (a b : Nat) : Nat := (a % p + p - b % p) % p
def mul (a b : Nat) : Nat := (a * b) % p

/-- Fold high bits into the low 31 bits. -/
def fold (x : Nat) : Nat := (x &&& p) + (x >>> 31)

/-- One conditional subtraction suffices for products of canonical residues.
The final branch preserves correctness on arbitrary natural inputs. -/
def fastReduce (x : Nat) : Nat :=
  let y := fold x
  if y < p then y else if y < 2 * p then y - p else y % p

def fastMul (a b : Nat) : Nat := fastReduce (a * b)

def ClosureStmt : Prop := ∀ a b : Nat, add a b < p ∧ sub a b < p ∧ mul a b < p
def AddCommStmt : Prop := ∀ a b : Nat, add a b = add b a
def MulCommStmt : Prop := ∀ a b : Nat, mul a b = mul b a
def AddAssocStmt : Prop := ∀ a b c : Nat, add (add a b) c = add a (add b c)
def MulAssocStmt : Prop := ∀ a b c : Nat, mul (mul a b) c = mul a (mul b c)
def DistribStmt : Prop := ∀ a b c : Nat, mul a (add b c) = add (mul a b) (mul a c)
def FoldStmt : Prop := ∀ x : Nat, fold x % p = x % p
def FastReduceStmt : Prop := ∀ x : Nat, fastReduce x = x % p
def FastMulStmt : Prop := ∀ a b : Nat, fastMul a b = mul a b
def SubCancelStmt : Prop := ∀ a b : Nat, add (sub a b) b = a % p
def ProductFoldBoundStmt : Prop := ∀ x : Nat, x < p * p → fold x < 2 * p

end Mersenne31
