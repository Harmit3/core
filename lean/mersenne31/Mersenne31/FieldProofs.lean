import Mersenne31.FieldSpec

namespace Mersenne31

private theorem p_pos : 0 < p := by decide

private theorem mul_mod_right (a b : Nat) : (a * (b % p)) % p = (a * b) % p := by
  rw [Nat.mul_comm a (b % p), Nat.mod_mul_mod, Nat.mul_comm b a]

theorem closure : ClosureStmt := by
  intro a b
  exact ⟨Nat.mod_lt _ p_pos, Nat.mod_lt _ p_pos, Nat.mod_lt _ p_pos⟩

theorem add_comm : AddCommStmt := by
  intro a b
  unfold add
  rw [Nat.add_comm a b]

theorem mul_comm : MulCommStmt := by
  intro a b
  unfold mul
  rw [Nat.mul_comm a b]

theorem add_assoc : AddAssocStmt := by
  intro a b c
  unfold add
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem mul_assoc : MulAssocStmt := by
  intro a b c
  unfold mul
  rw [Nat.mod_mul_mod, mul_mod_right, Nat.mul_assoc]

theorem distributive : DistribStmt := by
  intro a b c
  unfold mul add
  rw [mul_mod_right, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]

theorem fold_mod : FoldStmt := by
  intro x
  have hm : (x &&& p) = x % (2^31) := by
    change (x &&& (2^31 - 1)) = x % (2^31)
    exact Nat.and_pow_two_sub_one_eq_mod x 31
  have hs : (x >>> 31) = x / (2^31) := Nat.shiftRight_eq_div_pow x 31
  unfold fold
  rw [hm, hs]
  have hx : x = p * (x / (2^31)) + (x % (2^31) + x / (2^31)) := by
    unfold p
    omega
  calc
    (x % (2^31) + x / (2^31)) % p =
        (p * (x / (2^31)) + (x % (2^31) + x / (2^31))) % p := by
          rw [Nat.mul_add_mod]
    _ = x % p := congrArg (fun y : Nat => y % p) hx.symm

theorem fast_reduce_eq_mod : FastReduceStmt := by
  intro x
  have h := fold_mod x
  unfold fastReduce
  dsimp only
  split
  next hlt => exact (Nat.mod_eq_of_lt hlt).symm.trans h
  next hge =>
    split
    next hlt =>
      have he : fold x = p * 1 + (fold x - p) := by omega
      have hb : fold x - p < p := by omega
      calc
        fold x - p = (fold x - p) % p := (Nat.mod_eq_of_lt hb).symm
        _ = (p * 1 + (fold x - p)) % p := by rw [Nat.mul_add_mod]
        _ = fold x % p := congrArg (fun y : Nat => y % p) he.symm
        _ = x % p := h
    next _ => exact h

theorem fast_mul_eq_mul : FastMulStmt := by
  intro a b
  exact fast_reduce_eq_mod (a * b)

theorem sub_cancel : SubCancelStmt := by
  intro a b
  have ha := Nat.mod_lt a p_pos
  have hb := Nat.mod_lt b p_pos
  unfold add sub
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod _ b p]
  have he : a % p + p - b % p + b % p = p * 1 + a % p := by omega
  rw [he, Nat.mul_add_mod, Nat.mod_mod]

theorem product_fold_bound : ProductFoldBoundStmt := by
  intro x hx
  unfold fold
  have hm : (x &&& p) = x % (2^31) := by
    change (x &&& (2^31 - 1)) = x % (2^31)
    exact Nat.and_pow_two_sub_one_eq_mod x 31
  rw [hm, Nat.shiftRight_eq_div_pow]
  unfold p at *
  omega

end Mersenne31
