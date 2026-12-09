import WotsChain.WotsSpec

namespace WotsChain

theorem chain_add {α : Type} (H : α → α) (x : α) (a b : Nat) :
    chain H (chain H x a) b = chain H x (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [Nat.add_succ, chain, ih]

theorem verify_sign {α : Type} [DecidableEq α] (H : α → α)
    (secret : α) (limit digit : Nat) (hBound : digit ≤ limit) :
    verify H (publicKey H secret limit) (sign H secret digit) limit digit = true := by
  have hSteps : digit + (limit - digit) = limit := by omega
  simp [verify, publicKey, sign, hBound, chain_add, hSteps]

theorem verify_out_of_range {α : Type} [DecidableEq α] (H : α → α)
    (pk candidate : α) (limit digit : Nat) (hBound : limit < digit) :
    verify H pk candidate limit digit = false := by
  have hn : ¬ digit ≤ limit := by omega
  simp [verify, hn]

/-- Equal endpoints of equal-length chains imply equal starting points
    or an actual collision somewhere along those chains. -/
theorem chain_eq_or_collision {α : Type} (H : α → α)
    (x y : α) (n : Nat) (heq : chain H x n = chain H y n) :
    x = y ∨ HasCollision H := by
  classical
  induction n with
  | zero => exact Or.inl heq
  | succ n ih =>
    change H (chain H x n) = H (chain H y n) at heq
    by_cases hs : chain H x n = chain H y n
    · exact ih hs
    · exact Or.inr ⟨chain H x n, chain H y n, hs, heq⟩

theorem chain_candidate {α : Type} (H : α → α) (Candidate : α → Prop)
    (hc : HashClosed H Candidate) (x : α) (hx : Candidate x) (n : Nat) :
    Candidate (chain H x n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact hc (chain H x n) ih

/-- A valid strictly smaller digit yields a collision or a reachable
    preimage of the previously observed signature component. -/
theorem smaller_digit_forgery_reduction {α : Type} [DecidableEq α]
    (H : α → α) (Candidate : α → Prop) (pk observed forged : α)
    (limit signedDigit forgedDigit : Nat)
    (hc : HashClosed H Candidate) (hf : Candidate forged)
    (hLess : forgedDigit < signedDigit)
    (hObserved : verify H pk observed limit signedDigit = true)
    (hForged : verify H pk forged limit forgedDigit = true) :
    HasCollision H ∨ ∃ x, Candidate x ∧ H x = observed := by
  have ho : signedDigit ≤ limit ∧ chain H observed (limit - signedDigit) = pk :=
    of_decide_eq_true hObserved
  have hv : forgedDigit ≤ limit ∧ chain H forged (limit - forgedDigit) = pk :=
    of_decide_eq_true hForged
  let k := signedDigit - forgedDigit - 1
  have hSteps : (k + 1) + (limit - signedDigit) = limit - forgedDigit := by
    dsimp [k]
    have hb := ho.1
    omega
  have heq : chain H (chain H forged (k + 1)) (limit - signedDigit) =
      chain H observed (limit - signedDigit) := by
    rw [chain_add, hSteps, hv.2, ho.2]
  rcases chain_eq_or_collision H (chain H forged (k + 1)) observed
      (limit - signedDigit) heq with hs | hCollision
  · exact Or.inr ⟨chain H forged k, chain_candidate H Candidate hc forged hf k, hs⟩
  · exact Or.inl hCollision

/-- Conditional single-component soundness. No unconditional cryptographic
    security claim is made for a concrete hash function. -/
theorem no_smaller_digit_forgery {α : Type} [DecidableEq α]
    (H : α → α) (Candidate : α → Prop) (pk observed forged : α)
    (limit signedDigit forgedDigit : Nat)
    (hc : HashClosed H Candidate) (hf : Candidate forged)
    (hNoCollision : ¬ HasCollision H)
    (hNoPreimage : NoKnownPreimage H Candidate observed)
    (hLess : forgedDigit < signedDigit)
    (hObserved : verify H pk observed limit signedDigit = true) :
    verify H pk forged limit forgedDigit ≠ true := by
  intro hForged
  rcases smaller_digit_forgery_reduction H Candidate pk observed forged
      limit signedDigit forgedDigit hc hf hLess hObserved hForged with h | h
  · exact hNoCollision h
  · rcases h with ⟨x, hx, hEq⟩
    exact hNoPreimage x hx hEq

-- Executable sanity checks on a toy transform; not a cryptographic hash.
example : verify (fun x : Nat => x + 1) 15 12 5 2 = true := by decide
example : verify (fun x : Nat => x + 1) 15 12 5 6 = false := by decide
example : verify (fun x : Nat => x + 1) 15 13 5 2 = false := by decide

end WotsChain
