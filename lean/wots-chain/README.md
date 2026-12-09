# WOTS+ abstract single-digit hash-chain verification

This package addresses Option B of issue #12. It models a single fixed-transform hash chain, not a production WOTS+ implementation. In real WOTS+, the hash transform depends on public parameters, addresses and step indices; full multi-digit signing also requires the checksum. No concrete hash security, probability bound, or full-signature EUF-CMA theorem is claimed.

## Results

- Composition of chain iterations and completeness for every digit in range.
- Rejection of out-of-range digits.
- Equal-length chain endpoints imply equal starts or a collision.
- A valid smaller-digit candidate for the same public endpoint yields either a collision or a preimage of the observed signature that is in the adversary's candidate set.
- Conditional impossibility follows when collisions are excluded and no candidate is a preimage of the observed signature.

The last theorem is an idealized conditional statement. The witness reduction is the substantive result and does not assume global injectivity. Global absence of collisions is stronger than computational collision resistance; the abstract candidate predicate models available values and closure under forward hashing, not a complexity-bounded adversary. Extending the proof to indexed WOTS+ transforms and computational security is future work.

## Verification

```sh
cd lean/wots-chain
lake build
lake exe axioms
```

The axiom checker rejects non-standard dependencies and prints the dependencies of all seven theorems. Toy examples in the proofs module cover acceptance, out-of-range rejection and incorrect signature rejection; the toy transform is not a cryptographic hash.
