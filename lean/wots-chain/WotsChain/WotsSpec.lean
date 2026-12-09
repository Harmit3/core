import Lean

namespace WotsChain

/-- Abstract single-digit, fixed-step hash chain. H abstracts the hash transform. -/
def chain {α : Type} (H : α → α) (x : α) : Nat → α
  | 0 => x
  | n + 1 => H (chain H x n)

/-- The public endpoint is the chain at the largest permitted digit. -/
def publicKey {α : Type} (H : α → α) (secret : α) (limit : Nat) : α :=
  chain H secret limit

/-- The signature component at a digit is its chain value. -/
def sign {α : Type} (H : α → α) (secret : α) (digit : Nat) : α :=
  chain H secret digit

/-- Reject out-of-range digits; otherwise hash the signature to the public endpoint. -/
def verify {α : Type} [DecidableEq α] (H : α → α)
    (pk candidate : α) (limit digit : Nat) : Bool :=
  decide (digit ≤ limit ∧ chain H candidate (limit - digit) = pk)

/-- A collision is an explicit pair of distinct inputs with equal outputs. -/
def HasCollision {α : Type} (H : α → α) : Prop :=
  ∃ a b, a ≠ b ∧ H a = H b

/-- Candidate models values available to a particular adversary, not all values. -/
def HashClosed {α : Type} (H : α → α) (Candidate : α → Prop) : Prop :=
  ∀ x, Candidate x → Candidate (H x)

/-- No adversary-available value is a preimage of the observed signature. -/
def NoKnownPreimage {α : Type} (H : α → α) (Candidate : α → Prop)
    (observed : α) : Prop :=
  ∀ x, Candidate x → H x ≠ observed

end WotsChain
