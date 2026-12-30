# Unconditional subcases of McEachen's conjecture for OEIS A135508

Formal verification overview: https://alchemist2014.github.io/verification.html (no manuscript page yet)

Lean 4 proofs of unconditional subcases of McEachen's conjecture (Sep 2025) for the
sequence of OEIS A135508: x(1) = 1, x(n) = 2 x(n-1) + lcm(x(n-1), n), a(n) = x(n+1)/x(n) - 2.
The conjecture is: for every prime p with p - 2 not prime, a(p-1) = p.

- `case_mod_three`: a(p-1) = p for every prime p = 2 mod 3, p != 5.
- `twin`: for twin primes (p, p+2) with p > 5, a(p-1) = p and a(p+1) = 1.
- `prime_enters`: every prime divides x N for some N.
- `eventually_mod`: for each prime l there is M such that a(p-1) = p for every prime p > M with l | p - 2.

The full conjecture stays open.

## Prior work

The p = 2 mod 3 case was formalized first on Left to Solve by @harshshah1618 (reduction R1,
2026-11-26) and is reproved here as a building block. Under hypothesis C1, Cloitre
(arXiv:2510.18891, "Primes in LCM recurrences") proves the conjecture for primes p with
p - 2 composite (Cor 6.6) and the twin cases (Prop 6.3, Cor 6.4); the statements here are
unconditional, and the paper does not treat `prime_enters`.

The relative-density consequence (McEachen's conjecture holds for a set of primes of relative
density 1; see the source repository README) is informal and not formalized here.

## Files

- `Challenge.lean` - definitions (x, a) and the four statements (with deliberate `sorry`).
- `Solution.lean` - the proofs.
- `comparator.json`, `formalization.yaml`, `lean-toolchain`, `lakefile.toml`,
  `lake-manifest.json`, `LICENSE` (Apache-2.0).

## How to check

    lake build Challenge Solution

`#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`.

## Authorship and disclosure

The proofs and their Lean formalization were produced by Claude Opus 5.5 (`claude-opus-5-5`)
running in Claude Code, directed by Jamar Johnson (GitHub alchemist2014), on 2026-11-28.
An independent written-proof review was done by Kimi K3.1 Pro (Moonshot AI).
The author directed the work; the Lean build and the axioms were checked by automated tools.
Correctness rests on the Lean kernel check, not on the model.
