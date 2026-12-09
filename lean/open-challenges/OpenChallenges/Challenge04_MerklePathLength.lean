import MonetaryInvariants

namespace OpenChallenges

/--
Challenge 04 (Tier T1 — Est. ~30k tokens):
Prove that any Merkle inclusion proof extracted by `MonetaryInvariants.extractProof` has length equal to the root-to-leaf path length.
Do NOT modify the theorem signature; replace `sorry` with a complete proof using only standard axioms.
-/
theorem extract_proof_length_eq_path
    (H : Nat → Nat → Nat)
    (tree : MonetaryInvariants.MerkleTree)
    (path : List MonetaryInvariants.Direction)
    (val : Nat)
    (proof : MonetaryInvariants.MerkleProof)
    (hExt : MonetaryInvariants.extractProof H tree path = some (val, proof)) :
    proof.length = path.length := by
  induction path generalizing tree val proof with
  | nil =>
    cases tree with
    | leaf v =>
      simp only [MonetaryInvariants.extractProof, Option.some.injEq, Prod.mk.injEq] at hExt
      rw [← hExt.2]
      rfl
    | node l r =>
      simp [MonetaryInvariants.extractProof] at hExt
  | cons d ds ih =>
    cases tree with
    | leaf v =>
      simp [MonetaryInvariants.extractProof] at hExt
    | node l r =>
      cases d with
      | left =>
        cases hSub : MonetaryInvariants.extractProof H l ds with
        | none =>
          simp [MonetaryInvariants.extractProof, hSub] at hExt
        | some vp =>
          rcases vp with ⟨v, p⟩
          simp only [MonetaryInvariants.extractProof, hSub, Option.some.injEq, Prod.mk.injEq] at hExt
          rw [← hExt.2]
          simp [List.length_append, ih l v p hSub]
      | right =>
        cases hSub : MonetaryInvariants.extractProof H r ds with
        | none =>
          simp [MonetaryInvariants.extractProof, hSub] at hExt
        | some vp =>
          rcases vp with ⟨v, p⟩
          simp only [MonetaryInvariants.extractProof, hSub, Option.some.injEq, Prod.mk.injEq] at hExt
          rw [← hExt.2]
          simp [List.length_append, ih r v p hSub]

end OpenChallenges

#print axioms OpenChallenges.extract_proof_length_eq_path
